// Brings the snapshot's checkouts up to date at the start of a survey, so that a survey
// run today searches today's libraries, and says which versions were searched. A
// checkout that cannot be updated stays as it is, and its date says so.

import { execFile } from "node:child_process";
import { existsSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { promisify } from "node:util";
import type { SourceVersion } from "../lib/events";

const run = promisify(execFile);
const git = async (dir: string, args: string[], timeout = 90_000) =>
  (await run("git", ["-C", dir, ...args], { timeout, maxBuffer: 16 << 20, env: { ...process.env, GIT_TERMINAL_PROMPT: "0" } })).stdout.trim();

async function update(dir: string): Promise<void> {
  try {
    await git(dir, ["fetch", "-q", "--depth", "1", "origin", "HEAD"]);
    await git(dir, ["reset", "-q", "--hard", "FETCH_HEAD"]);
  } catch (e) {
    console.error(`update ${dir}: ${(e as Error).message}`);
  }
}

// Formal Papers adds a repository per period; clone the ones newer than the snapshot.
async function newPeriods(sources: string, api: string, token: string): Promise<void> {
  try {
    const res = await fetch(`${api}/api/github/search/repositories?q=org:google-deepmind+formal-papers-+in:name&per_page=100`, {
      headers: { Authorization: `Bearer ${token}` },
      signal: AbortSignal.timeout(20_000),
    });
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    const { items } = (await res.json()) as { items: { name: string; full_name: string }[] };
    for (const r of items) {
      if (!/^formal-papers-[\w-]+$/.test(r.name) || r.full_name !== `google-deepmind/${r.name}` || existsSync(join(sources, r.name))) continue;
      await git(sources, ["clone", "-q", "--depth", "1", "--filter=blob:none", "--no-checkout", `https://github.com/${r.full_name}`, r.name]);
      await git(join(sources, r.name), ["sparse-checkout", "set", "--no-cone", "formalization.yaml", "README.md"]);
      await git(join(sources, r.name), ["checkout", "-q"]);
    }
  } catch (e) {
    console.error(`new periods: ${(e as Error).message}`);
  }
}

export async function refreshSources(sources: string, api: string, token: string): Promise<void> {
  const dirs = readdirSync(sources);
  const next = async () => {
    for (let d = dirs.shift(); d; d = dirs.shift()) await update(join(sources, d));
  };
  await Promise.all([newPeriods(sources, api, token), ...Array.from({ length: 8 }, next)]);
}

const SHOWN: [dir: string, name: string][] = [
  ["mathlib", "Mathlib"],
  ["TauCeti", "Tau Ceti"],
  ["lean-pool", "Lean Pool"],
  ["formal-papers", "Formal Papers"],
];

// The commit and commit date of the main libraries.
export async function sourceVersions(sources: string): Promise<SourceVersion[]> {
  const out: SourceVersion[] = [];
  for (const [dir, name] of SHOWN) {
    try {
      const [sha, date] = (await git(join(sources, dir), ["log", "-1", "--format=%H %cI"])).split(" ");
      const repo = (await git(join(sources, dir), ["remote", "get-url", "origin"])).match(/github\.com[:/]([^/]+\/[^/]+?)(?:\.git)?$/)?.[1];
      if (repo) out.push({ name, repo, sha, date: new Date(date).toISOString() });
    } catch {
      // Not there: not listed.
    }
  }
  return out;
}
