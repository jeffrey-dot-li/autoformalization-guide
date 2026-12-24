// Runs one survey inside a Vercel Sandbox. Bundled into sandbox-dist/runner.mjs
// (scripts/build-runner.mjs) and copied into the sandbox by lib/sandbox.ts.
//
// It runs pi with OpenRouter pointed at the site's /api/llm (so the sandbox has no
// API key: the job's token is its only credential), sends pi's events to the site in
// batches, and posts the report, or the error, at the end.
//
// SURVEY_ROOT (default /opt/survey) lets it be tried outside a sandbox.

import { chmodSync, copyFileSync, existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { join } from "node:path";
import type { SurveyEvent } from "../lib/events";
import { linksTo, prepareWorkspace, runPi } from "../lib/agent-pi";
import { paperId } from "../lib/arxiv";
import { paperNumbering } from "./numbering";
import { refreshSources, sourceVersions } from "./refresh";

const ROOT = process.env.SURVEY_ROOT ?? "/opt/survey";
const JOB = join(ROOT, "job");
const job = JSON.parse(readFileSync(join(JOB, "job.json"), "utf8")) as {
  id: string;
  query: string;
  model: string;
  capUsd: number;
  api: string;
  deadline: number;
  upload?: { kind: "pdf" | "tex"; name: string } | null;
};
const token = process.env.SURVEY_JOB_TOKEN ?? "";

async function post(path: string, body: unknown): Promise<void> {
  for (let attempt = 0; ; attempt++) {
    try {
      const res = await fetch(`${job.api}${path}`, {
        method: "POST",
        headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
        body: JSON.stringify(body),
      });
      if (res.ok || (res.status >= 400 && res.status < 500)) return; // a 4xx will not improve
      throw new Error(`HTTP ${res.status}`);
    } catch (e) {
      if (attempt >= 4) {
        console.error(`post ${path} failed: ${(e as Error).message}`);
        return;
      }
      await new Promise((r) => setTimeout(r, 1000 * 2 ** attempt));
    }
  }
}

// Events go out in order, in batches, at most one request at a time.
let queue: SurveyEvent[] = [];
let sending: Promise<void> = Promise.resolve();
const flush = () => {
  sending = sending.then(async () => {
    if (queue.length === 0) return;
    const batch = queue;
    queue = [];
    await post(`/api/jobs/${job.id}/events`, { events: batch });
  });
  return sending;
};
const timer = setInterval(flush, 1000);

// pi's own configuration: OpenRouter at the site's proxy, with the job token as key.
const agentDir = join(ROOT, "pi-agent");
mkdirSync(agentDir, { recursive: true });
// Every model a level uses is described here. The site's proxy speaks only OpenAI-style
// chat completions, and pi's catalog sends OpenRouter's Claude models in Anthropic's
// format (to /messages, which the proxy does not have), so the Claude entries are
// redeclared as openai-completions, with Anthropic cache markers for prompt caching.
const claude = (id: string, name: string, cost: { input: number; output: number; cacheRead: number; cacheWrite: number }) => ({
  id,
  name,
  api: "openai-completions",
  reasoning: true,
  thinkingLevelMap: { off: null, minimal: null, low: "low", medium: "medium", high: "high", xhigh: "xhigh", max: "max" },
  input: ["text", "image"],
  cost, // dollars per million tokens
  contextWindow: 1000000,
  maxTokens: 128000,
  compat: { thinkingFormat: "openrouter", cacheControlFormat: "anthropic", supportsTemperature: false, sendSessionAffinityHeaders: true },
});
const NEW_MODELS = [
  claude("anthropic/claude-sonnet-5.5", "Claude Sonnet 5.5", { input: 2, output: 10, cacheRead: 0.1, cacheWrite: 2.5 }),
  claude("anthropic/claude-opus-5.5", "Claude Opus 5.5", { input: 4, output: 20, cacheRead: 0.2, cacheWrite: 5 }),
  {
    id: "deepseek/deepseek-v4.1-flash-1214",
    name: "DeepSeek V4.1 Flash 1214",
    api: "openai-completions",
    reasoning: true,
    thinkingLevelMap: { off: "none", minimal: null, low: "low", medium: null, high: "high", xhigh: null, max: "max" },
    input: ["text", "image"],
    cost: { input: 0.15, output: 0.6, cacheRead: 0.003, cacheWrite: 0 }, // dollars per million tokens, off-peak
    contextWindow: 1048576,
    maxTokens: 384000,
    compat: { thinkingFormat: "openrouter", supportsStrictMode: true, sendSessionAffinityHeaders: true, requiresReasoningContentOnAssistantMessages: true },
  },
];
writeFileSync(
  join(agentDir, "models.json"),
  JSON.stringify({ providers: { openrouter: { baseUrl: `${job.api}/api/llm/v1`, apiKey: "$SURVEY_JOB_TOKEN", models: NEW_MODELS } } }),
);

// `ghapi <path>`: the GitHub REST API through the site, which adds its token.
const bin = join(ROOT, "bin");
mkdirSync(bin, { recursive: true });
writeFileSync(
  join(bin, "ghapi"),
  '#!/bin/sh\n# GitHub REST API (GET only), e.g. ghapi "search/code?q=foo+language:lean"\nexec curl -sS -H "Authorization: Bearer $SURVEY_JOB_TOKEN" "$SURVEY_API/api/github/${1#/}"\n',
  { mode: 0o755 },
);

// Only in a sandbox: elsewhere the checkouts are somebody's working copies.
const SOURCES = join(ROOT, "sources");
if (ROOT === "/opt/survey") {
  queue.push({ type: "status", message: "Updating Mathlib and the other libraries to their newest versions." });
  await refreshSources(SOURCES, job.api, token);
}
const sources = await sourceVersions(SOURCES);

const cwd = prepareWorkspace(ROOT, linksTo(join(ROOT, "sources")));
const paper = paperId(job.query);
const numbering = paper ? await paperNumbering(paper) : null;
if (numbering) writeFileSync(join(cwd, "scratch", "numbering.txt"), numbering.join("\n") + "\n");
const env: NodeJS.ProcessEnv = {
  ...process.env,
  PATH: `${bin}:${process.env.PATH}`,
  PI_CODING_AGENT_DIR: agentDir,
  PI_OFFLINE: "1",
  SURVEY_API: job.api,
};

const query = job.upload ? `${job.query}\n\n${attachUpload(job.upload.kind, cwd)}` : job.query;

try {
  const r = await runPi({
    query,
    emit: (e) => queue.push(e),
    model: job.model,
    capUsd: job.capUsd,
    cwd,
    env,
    // Stop a minute before the sandbox does, so that the failure can still be reported.
    timeoutMs: Math.max(60_000, job.deadline - Date.now() - 60_000),
    prompts: ["SKILL.md", "report-template.md", "environment.md"].map((f) => join(JOB, f)),
  });
  clearInterval(timer);
  await flush();
  await post(`/api/jobs/${job.id}/finish`, { report: r.report, graph: r.graph ?? null, sources });
} catch (e) {
  clearInterval(timer);
  await flush();
  await post(`/api/jobs/${job.id}/finish`, { error: (e as Error).message });
}
process.exit(0);

// An uploaded paper: copied, read-only, to scratch/paper.pdf or scratch/paper.tex. A PDF
// is turned into text here, before the agent starts, by pdftotext under limits on CPU
// time, memory, output size and pages, so that a malformed or hostile PDF can only make
// the extraction fail. TeX is never compiled. Returns the note for the agent's request.
function attachUpload(kind: "pdf" | "tex", cwd: string): string {
  const scratch = join(cwd, "scratch");
  const src = join(JOB, `upload.${kind}`);
  const dest = join(scratch, `paper.${kind}`);
  copyFileSync(src, dest);
  chmodSync(dest, 0o444);
  if (kind === "tex") {
    return [
      "The paper was uploaded as TeX source: `scratch/paper.tex`. It is not on arXiv; do not look for it there unless the source names an arXiv identifier.",
      "Read it as text and cite it as `paper.tex:<line>`. Do not run TeX, or any other program, on it.",
    ].join(" ");
  }
  queue.push({ type: "status", message: "Extracting the text of the uploaded PDF." });
  const txt = join(scratch, "paper.txt");
  const args = ["-layout", "-enc", "UTF-8", "-l", "300", dest, txt];
  const limited = spawnSync("prlimit", ["--version"]).status === 0;
  const r = limited
    ? spawnSync("prlimit", ["--cpu=60", "--as=1073741824", "--fsize=52428800", "--", "pdftotext", ...args], { timeout: 90_000, stdio: "ignore" })
    : spawnSync("pdftotext", args, { timeout: 90_000, stdio: "ignore" });
  const ok = r.status === 0 && existsSync(txt) && statSync(txt).size > 200;
  if (ok) chmodSync(txt, 0o444);
  return [
    "The paper was uploaded as a PDF: `scratch/paper.pdf`. It is not on arXiv; do not look for it there unless the text names an arXiv identifier.",
    ok
      ? "Its text, extracted with `pdftotext -layout` (first 300 pages), is `scratch/paper.txt`; pages are separated by form feeds. Read that file, and do not run other programs on the PDF. Cite it by page (`paper.pdf, p. 5`) and take theorem numbers from the text as printed."
      : "Its text could not be extracted (it may be scanned images, or damaged). Do not try other programs on it. Say so at the top of the report, and survey from the rest of the request if it says enough; otherwise write a short report that explains the problem.",
  ].join(" ");
}
