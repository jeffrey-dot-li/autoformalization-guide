// The survey agent through the local `pi` coding agent, run headless as a
// subprocess (`pi -p --mode json`). For local use only: the agent gets a real shell
// on this machine, with local checkouts of Mathlib, Tau Ceti and Lean Pool and the
// `gh` command line. Its JSON events are translated into the page's events.

import { spawn } from "node:child_process";
import { randomUUID } from "node:crypto";
import { existsSync, mkdirSync, rmSync, symlinkSync } from "node:fs";
import { join } from "node:path";
import type { SurveyEvent } from "./events";
import { config } from "./limits";
import type { SurveyResult } from "./agent-shared";
import { linkRef, linkify, readCheckouts } from "./links";
import { extractGraph } from "./graph";

export const PI_MODEL = process.env.PI_MODEL ?? "openrouter/anthropic/claude-haiku-5.5";
const HARD_TIMEOUT_MS = Number(process.env.PI_TIMEOUT_SECONDS ?? 900) * 1000;

// survey/web -> repository root, whose .lake/packages holds the Lean checkouts.
const REPO = join(process.cwd(), "..", "..");
const WORKSPACE = join(process.cwd(), ".workspace");

// Each run gets its own directory, with links to the checkouts and an empty scratch/,
// so that no run sees another run's downloads. It is deleted when the run ends.
function prepareWorkspace(): string {
  const dir = join(WORKSPACE, "runs", `${Date.now()}-${randomUUID().slice(0, 8)}`);
  mkdirSync(join(dir, "scratch"), { recursive: true });
  for (const name of ["mathlib", "TauCeti", "lean-pool"]) {
    const target = join(REPO, ".lake", "packages", name);
    if (existsSync(target)) symlinkSync(target, join(dir, name));
  }
  return dir;
}

const short = (s: string, n = 160) => (s.length > n ? s.slice(0, n) + "…" : s);

function describe(tool: string, args: any): string {
  if (tool === "bash") return short(String(args?.command ?? ""));
  if (tool === "read") return String(args?.path ?? args?.file_path ?? JSON.stringify(args));
  return short(JSON.stringify(args));
}

export function runSurveyPi(query: string, emit: (e: SurveyEvent) => void, model: string = PI_MODEL): Promise<SurveyResult> {
  const cwd = prepareWorkspace();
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
    "--append-system-prompt", join(process.cwd(), "skill", "SKILL.md"),
    "--append-system-prompt", join(process.cwd(), "skill", "report-template.md"),
    "--append-system-prompt", join(process.cwd(), "prompt", "pi-environment.md"),
    "--",
    `Today's date is ${new Date().toISOString().slice(0, 10)}. Survey the following for formalization in Lean 4 with Mathlib:\n\n${query}`,
  ];

  return new Promise((resolve, reject) => {
    const child = spawn("pi", args, { cwd, stdio: ["ignore", "pipe", "pipe"] });
    let costUsd = 0;
    let lastText = "";
    let stderr = "";
    let buf = "";
    let killedFor: string | null = null;
    let turn = 0;

    const kill = (why: string) => {
      if (killedFor) return;
      killedFor = why;
      child.kill("SIGTERM");
    };
    const timer = setTimeout(() => kill(`the run passed ${HARD_TIMEOUT_MS / 1000} s`), HARD_TIMEOUT_MS);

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
            if (costUsd > config.runCapUsd) kill(`the run passed its cost cap of $${config.runCapUsd}`);
          }
          break;
        case "tool_execution_start":
          emit({ type: "tool", name: ev.toolName, detail: describe(ev.toolName, ev.args) });
          break;
        case "tool_execution_end": {
          const out = (ev.result?.content ?? []).map((b: any) => b.text ?? "").join("");
          const firstLine = out.split("\n").find((l: string) => l.trim()) ?? "(no output)";
          emit({ type: "tool_result", name: ev.toolName, ok: !ev.isError, detail: short(firstLine) });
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
        return reject(new Error(`pi exited with code ${code}${stderr.trim() ? `: ${short(stderr.trim(), 500)}` : ""}`));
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
