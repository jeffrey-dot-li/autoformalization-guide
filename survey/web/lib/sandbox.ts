// Starts a survey job in a Vercel Sandbox: a microVM made from a snapshot that holds
// the checkouts, pi, git and ripgrep (scripts/build-snapshot.mjs). The sandbox holds
// no secret but the job's token. It can reach only this site (for the model, GitHub,
// and to report back) and a short list of public sites, and it is stopped when the
// job ends or its time is up.

import { Sandbox } from "@vercel/sandbox";
import { spawn } from "node:child_process";
import { mkdirSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import type { Job } from "./jobs";
import type { Upload } from "./upload";

// Layout inside the sandbox (made by scripts/build-snapshot.mjs):
//   /opt/survey/sources/<checkout>   mathlib, TauCeti, lean-pool, formal-papers, ...
//   /opt/survey/job/                 written per run: runner.mjs, job.json, prompts
export const ROOT = "/opt/survey";

// Hosts the agent may reach besides this site. Domain rules match on TLS SNI, and
// "*.x" does not match "x" itself, so each host is listed.
const ALLOWED = [
  "github.com", // git fetches of formal-papers files, web pages
  "codeload.github.com",
  "raw.githubusercontent.com",
  "objects.githubusercontent.com",
  "arxiv.org", // the paper
  "export.arxiv.org",
  "tac.mta.ca", // Theory and Applications of Categories, whose papers are not on arXiv
  "data.palomar-registry.org",
  "palomar-registry.org",
  "leanprover.zulipchat.com",
  "ncatlab.org",
  "mathoverflow.net",
  "api.stackexchange.com", // search over MathOverflow
];

// The site's public origin, which the sandbox calls back.
export function publicUrl(): string {
  const u = process.env.SURVEY_PUBLIC_URL ?? (process.env.VERCEL_PROJECT_PRODUCTION_URL && `https://${process.env.VERCEL_PROJECT_PRODUCTION_URL}`);
  if (!u) throw new Error("SURVEY_PUBLIC_URL is not set.");
  return u.replace(/\/$/, "");
}

const file = (...p: string[]) => readFileSync(join(/* turbopackIgnore: true */ process.cwd(), ...p));

// An uploaded paper is written into the job folder under a fixed name (upload.pdf or
// upload.tex), never under the visitor's file name. The runner reads it there.
export async function startSandbox(job: Job, token: string, upload: Upload | null = null): Promise<string> {
  if (process.env.SURVEY_SANDBOX_LOCAL) return startLocal(job, token, upload);
  const snapshotId = process.env.SURVEY_SNAPSHOT_ID;
  if (!snapshotId) throw new Error("SURVEY_SNAPSHOT_ID is not set.");
  const api = publicUrl();
  const sandbox = await Sandbox.create({
    source: { type: "snapshot", snapshotId },
    resources: { vcpus: 2 },
    timeout: Math.max(60_000, job.deadline - Date.now()),
    networkPolicy: { allow: [new URL(api).host, ...ALLOWED] },
    persistent: false, // nothing is kept when it stops
    tags: { app: "formalization-survey", job: job.id },
  });
  try {
    await sandbox.mkDir(`${ROOT}/job`).catch(() => {});
    await sandbox.writeFiles([
      { path: `${ROOT}/job/runner.mjs`, content: file("sandbox-dist", "runner.mjs") },
      { path: `${ROOT}/job/SKILL.md`, content: file("skill", "SKILL.md") },
      { path: `${ROOT}/job/report-template.md`, content: file("skill", "report-template.md") },
      { path: `${ROOT}/job/environment.md`, content: file("prompt", "sandbox-environment.md") },
      {
        path: `${ROOT}/job/job.json`,
        content: Buffer.from(JSON.stringify(jobFile(job, api, upload))),
      },
      ...(upload ? [{ path: `${ROOT}/job/upload.${upload.kind}`, content: upload.bytes }] : []),
    ]);
    await sandbox.runCommand({
      cmd: "node",
      args: [`${ROOT}/job/runner.mjs`],
      cwd: ROOT,
      env: { SURVEY_JOB_TOKEN: token },
      detached: true,
    });
  } catch (e) {
    await sandbox.stop().catch(() => {});
    throw e;
  }
  return sandbox.name;
}

function jobFile(job: Job, api: string, upload: Upload | null) {
  return { id: job.id, query: job.query, model: job.model, capUsd: job.capUsd, api, deadline: job.deadline, upload: upload && { kind: upload.kind, name: upload.name } };
}

export async function stopSandbox(name: string | undefined): Promise<void> {
  if (!name) return;
  if (name.startsWith("local-")) {
    try {
      process.kill(-Number(name.slice(6)), "SIGTERM");
    } catch {}
    return;
  }
  try {
    const s = await Sandbox.get({ name });
    await s.stop();
  } catch {
    // Already stopped, or gone.
  }
}

// Development only (SURVEY_SANDBOX_LOCAL=1): the same runner and the same calls back
// to the site, but as a process on this machine, with no isolation at all. It tests
// the job plumbing and the proxies without Vercel.
function startLocal(job: Job, token: string, upload: Upload | null): string {
  const root = join(/* turbopackIgnore: true */ process.cwd(), ".workspace", `local-${job.id}`);
  const repo = join(/* turbopackIgnore: true */ process.cwd(), "..", "..");
  mkdirSync(join(root, "job"), { recursive: true });
  mkdirSync(join(root, "sources"), { recursive: true });
  for (const n of ["mathlib", "TauCeti", "lean-pool"]) symlinkSync(join(repo, ".lake", "packages", n), join(root, "sources", n));
  for (const [n, t] of linksToSources()) symlinkSync(t, join(root, "sources", n));
  writeFileSync(join(root, "job", "runner.mjs"), file("sandbox-dist", "runner.mjs"));
  writeFileSync(join(root, "job", "SKILL.md"), file("skill", "SKILL.md"));
  writeFileSync(join(root, "job", "report-template.md"), file("skill", "report-template.md"));
  writeFileSync(join(root, "job", "environment.md"), file("prompt", "sandbox-environment.md"));
  writeFileSync(join(root, "job", "job.json"), JSON.stringify(jobFile(job, publicUrl(), upload)));
  if (upload) writeFileSync(join(root, "job", `upload.${upload.kind}`), upload.bytes);
  const child = spawn(/* turbopackIgnore: true */ "node", [join(root, "job", "runner.mjs")], {
    cwd: root,
    detached: true,
    stdio: "ignore",
    // No secrets: like the sandbox, the runner gets only the job token.
    env: { NODE_ENV: "production", PATH: process.env.PATH ?? "", HOME: process.env.HOME ?? "", SURVEY_ROOT: root, SURVEY_JOB_TOKEN: token },
  });
  child.on("exit", () => rmSync(root, { recursive: true, force: true }));
  child.unref();
  return `local-${child.pid}`;
}

function linksToSources(): [string, string][] {
  const dir = join(/* turbopackIgnore: true */ process.cwd(), ".sources");
  try {
    return readdirSync(dir).map((n) => [n, join(dir, n)]);
  } catch {
    return [];
  }
}
