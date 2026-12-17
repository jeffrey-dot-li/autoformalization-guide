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
writeFileSync(
  join(agentDir, "models.json"),
  JSON.stringify({ providers: { openrouter: { baseUrl: `${job.api}/api/llm/v1`, apiKey: "$SURVEY_JOB_TOKEN" } } }),
);

// `ghapi <path>`: the GitHub REST API through the site, which adds its token.
const bin = join(ROOT, "bin");
mkdirSync(bin, { recursive: true });
writeFileSync(
  join(bin, "ghapi"),
  '#!/bin/sh\n# GitHub REST API (GET only), e.g. ghapi "search/code?q=foo+language:lean"\nexec curl -sS -H "Authorization: Bearer $SURVEY_JOB_TOKEN" "$SURVEY_API/api/github/${1#/}"\n',
  { mode: 0o755 },
);

const cwd = prepareWorkspace(ROOT, linksTo(join(ROOT, "sources")));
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
  await post(`/api/jobs/${job.id}/finish`, { report: r.report, graph: r.graph ?? null });
} catch (e) {
  clearInterval(timer);
  await flush();
  await post(`/api/jobs/${job.id}/finish`, { error: (e as Error).message });
}
process.exit(0);
