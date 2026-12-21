// Runs one survey inside a Vercel Sandbox. Bundled into sandbox-dist/runner.mjs
// (scripts/build-runner.mjs) and copied into the sandbox by lib/sandbox.ts.
//
// It runs pi with OpenRouter pointed at the site's /api/llm (so the sandbox has no
// API key: the job's token is its only credential), sends pi's events to the site in
// batches, and posts the report, or the error, at the end.
//
// SURVEY_ROOT (default /opt/survey) lets it be tried outside a sandbox.

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import type { SurveyEvent } from "../lib/events";
import { linksTo, prepareWorkspace, runPi } from "../lib/agent-pi";
import { arxivId } from "../lib/query";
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
const paper = job.query.length < 120 ? arxivId(job.query) : null;
const numbering = paper ? await paperNumbering(paper) : null;
if (numbering) writeFileSync(join(cwd, "scratch", "numbering.txt"), numbering.join("\n") + "\n");
const env: NodeJS.ProcessEnv = {
  ...process.env,
  PATH: `${bin}:${process.env.PATH}`,
  PI_CODING_AGENT_DIR: agentDir,
  PI_OFFLINE: "1",
  SURVEY_API: job.api,
};

try {
  const r = await runPi({
    query: job.query,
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
