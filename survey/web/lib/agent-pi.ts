// The survey agent through the `pi` coding agent, run headless as a subprocess
// (`pi -p --mode json`), with a shell in a workspace of local checkouts. Its JSON
// events are translated into the page's events.
//
// runPi is used in two places: in a Vercel Sandbox, by sandbox/runner.ts (the
// deployed site), and on this machine by runSurveyPi (SURVEY_AGENT=pi, for local
// development only: there the agent's shell is a real shell on this machine).

import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, rmSync, symlinkSync } from "node:fs";
import { join } from "node:path";
import { homedir } from "node:os";
import type { SurveyEvent } from "./events";
import type { SurveyResult } from "./agent-shared";
import { linkRef, linkify, readCheckouts } from "./links";
import { extractGraph } from "./graph";

export const PI_MODEL = process.env.PI_MODEL ?? "openrouter/deepseek/deepseek-v4.1-flash-1214";
const HARD_TIMEOUT_MS = Number(process.env.PI_TIMEOUT_SECONDS ?? 900) * 1000;

// A new directory under `root` with an empty scratch/ and a link to each checkout.
export function prepareWorkspace(root: string, links: [name: string, target: string][]): string {
  const dir = join(root, "runs", `${Date.now()}-${randomUUID().slice(0, 8)}`);
  mkdirSync(join(dir, "scratch"), { recursive: true });
  for (const [name, target] of links) if (existsSync(target)) symlinkSync(target, join(dir, name));
  return dir;
}

// Every entry of a directory, as links for prepareWorkspace.
export const linksTo = (dir: string): [string, string][] => (existsSync(dir) ? readdirSync(dir).map((n) => [n, join(dir, n)]) : []);

// Local development: survey/web -> repository root, whose .lake/packages holds Mathlib,
// Tau Ceti and Lean Pool; the other checkouts are in .sources (scripts/fetch-sources.sh).
const REPO = join(/* turbopackIgnore: true */ process.cwd(), "..", "..");

export function runSurveyPi(query: string, emit: (e: SurveyEvent) => void, model: string = PI_MODEL, capUsd = 1): Promise<SurveyResult> {
  const cwd = prepareWorkspace(join(/* turbopackIgnore: true */ process.cwd(), ".workspace"), [
    ...["mathlib", "TauCeti", "lean-pool"].map((n): [string, string] => [n, join(REPO, ".lake", "packages", n)]),
    ...linksTo(join(/* turbopackIgnore: true */ process.cwd(), ".sources")),
  ]);
  const prompts = [join("skill", "SKILL.md"), join("skill", "report-template.md"), join("prompt", "pi-environment.md")].map((f) => join(/* turbopackIgnore: true */ process.cwd(), f));
  return runPi({ query, emit, model, capUsd, cwd, prompts, removeWorkspace: true });
}

const short = (s: string, n = 160) => (s.length > n ? s.slice(0, n) + "…" : s);

// The page shows these lines, so the run directory (and anything else under the
// user's home directory) is written as relative or elided.
function hidePaths(s: string, cwd: string): string {
  return s
    .replaceAll(`cd ${cwd} && `, "")
    .replaceAll(cwd + "/", "")
    .replaceAll(cwd, ".")
    .replaceAll(REPO + "/", "")
    .replace(new RegExp(homedir().replace(/[.*+?^${}()|[\]\\]/g, "\\$&"), "g"), "~");
}

function describe(tool: string, args: any, cwd: string): string {
  if (tool === "bash") return short(hidePaths(String(args?.command ?? ""), cwd));
  if (tool === "read") return hidePaths(String(args?.path ?? args?.file_path ?? JSON.stringify(args)), cwd);
  return short(hidePaths(JSON.stringify(args), cwd));
}

export interface PiOptions {
  query: string;
  emit: (e: SurveyEvent) => void;
  model: string;
  capUsd: number;
  cwd: string; // the workspace, from prepareWorkspace
  prompts: string[]; // files appended to the system prompt
  env?: NodeJS.ProcessEnv;
  removeWorkspace?: boolean;
  timeoutMs?: number;
}

export function runPi({ query, emit, model, capUsd, cwd, prompts, env, removeWorkspace, timeoutMs = HARD_TIMEOUT_MS }: PiOptions): Promise<SurveyResult> {
  const args = [
    "-p",
    "--mode", "json",
    "--no-session",
    "--no-context-files",
    "--no-skills",
    "--no-extensions",
    "--no-mcp",
    "--tools", "bash,read",
    "--model", model,
    ...prompts.flatMap((f) => ["--append-system-prompt", f]),
    "--",
    `Today's date is ${new Date().toISOString().slice(0, 10)}. Survey the following for formalization in Lean 4 with Mathlib:\n\n${query}`,
  ];

  return new Promise((resolve, reject) => {
    const child = spawn("pi", args, { cwd, env: env ?? process.env, stdio: ["ignore", "pipe", "pipe"] });
    let costUsd = 0;
    let lastText = "";
    let lastError = "";
    let stderr = "";
    let buf = "";
    let killedFor: string | null = null;
    let turn = 0;

    const kill = (why: string) => {
      if (killedFor) return;
      killedFor = why;
      child.kill("SIGTERM");
    };
    const timer = setTimeout(() => kill(`the run passed ${Math.round(timeoutMs / 1000)} s`), timeoutMs);

    const handle = (ev: any) => {
      switch (ev.type) {
        case "turn_start":
          emit({ type: "turn", n: ++turn });
          break;
        case "message_update":
          if (ev.assistantMessageEvent?.type === "text_delta") emit({ type: "text", delta: ev.assistantMessageEvent.delta });
          break;
        case "message_end":
          if (ev.message?.role === "assistant") {
            costUsd += ev.message.usage?.cost?.total ?? 0;
            emit({ type: "cost", usd: costUsd });
            const text = (ev.message.content ?? [])
              .filter((b: any) => b.type === "text")
              .map((b: any) => b.text)
              .join("");
            if (text.trim()) lastText = text;
            if (ev.message.stopReason === "error" && ev.message.errorMessage) lastError = String(ev.message.errorMessage);
            if (costUsd > capUsd) kill(`the run passed its cost cap of $${capUsd}`);
          }
          break;
        case "auto_retry_start":
          emit({ type: "status", message: `The model call failed (${short(String(ev.errorMessage ?? "error"), 200)}); retrying.` });
          break;
        case "tool_execution_start":
          emit({ type: "tool", name: ev.toolName, detail: describe(ev.toolName, ev.args, cwd) });
          break;
        case "tool_execution_end": {
          const out = (ev.result?.content ?? []).map((b: any) => b.text ?? "").join("");
          const firstLine = out.split("\n").find((l: string) => l.trim()) ?? "(no output)";
          emit({ type: "tool_result", name: ev.toolName, ok: !ev.isError, detail: short(hidePaths(firstLine, cwd)) });
          break;
        }
      }
    };

    child.stdout.setEncoding("utf8");
    child.stdout.on("data", (chunk: string) => {
      buf += chunk;
      const lines = buf.split("\n");
      buf = lines.pop() ?? "";
      for (const line of lines) {
        if (!line.trim()) continue;
        try {
          handle(JSON.parse(line));
        } catch {
          // pi prints a few non-JSON lines (warnings); they are not events.
        }
      }
    });
    child.stderr.setEncoding("utf8");
    child.stderr.on("data", (c: string) => (stderr = (stderr + c).slice(-4000)));
    // Delete this run's directory. rmSync does not follow symbolic links, so only the
    // links to the checkouts are removed, never the checkouts themselves.
    const cleanup = () => {
      if (!removeWorkspace) return;
      try {
        rmSync(cwd, { recursive: true, force: true });
      } catch {}
    };
    child.on("error", (e) => {
      clearTimeout(timer);
      cleanup();
      reject(new Error(`could not start pi: ${e.message}`));
    });
    child.on("close", (code) => {
      clearTimeout(timer);
      // Paths are linked (below) before the directory goes, since linking reads the checkouts' git data.
      const done = <T,>(f: () => T): T => {
        try {
          return f();
        } finally {
          cleanup();
        }
      };
      return done(() => {
      if (killedFor) return reject(new Error(`pi was stopped because ${killedFor}. Cost so far: $${costUsd.toFixed(2)}.`));
      if (code !== 0 || !lastText.trim()) {
        const why = lastError || stderr.trim();
        return reject(new Error(lastError ? `The model call failed: ${short(lastError, 500)}` : `pi exited with code ${code}${why ? `: ${short(why, 500)}` : ""}`));
      }
      // Take out the dependency graph first, so that link rewriting cannot touch its
      // JSON; then turn local paths, in the report and in the graph's evidence, into
      // GitHub links pinned to each checkout's commit.
      const { report: body, graph, problem } = extractGraph(lastText);
      if (problem) emit({ type: "status", message: `No dependency graph: ${problem}` });
      let report = body;
      try {
        const checkouts = readCheckouts(cwd);
        report = linkify(body, cwd, checkouts);
        for (const n of graph?.nodes ?? []) {
          for (const e of n.evidence) {
            if (e.ref && /^https?:\/\//.test(e.ref)) e.url = e.ref;
            else if (e.ref) e.url = linkRef(e.ref, cwd, checkouts)?.url;
          }
          if (n.source) n.source = n.source.replace(/^.*\/(?=[^/]+$)/, ""); // scratch/tex/main.tex:174 -> main.tex:174
        }
      } catch (e) {
        emit({ type: "status", message: `Could not turn file paths into links: ${(e as Error).message}` });
      }
      resolve({ report, costUsd, graph });
      });
    });
  });
}
