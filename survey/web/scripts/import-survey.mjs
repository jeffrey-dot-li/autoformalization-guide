#!/usr/bin/env node
// Saves a hand-written survey on the live site, using your Vercel CLI login.
//
//   node scripts/import-survey.mjs report.md --query <arXiv link or statement> [--level <label>] [--id <saved id>] [--url <preview URL>]
//
// report.md is a report in the agent's format, ending in a ```survey-graph block.
// --id replaces an earlier hand-written survey instead of making a new one.
// Without --url this first deploys a preview (the import route answers only there, behind
// Vercel's login); pass --url to reuse one. The survey is readable at
// https://formalization-survey.vercel.app/survey/<id>, since previews share the store.

import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const args = process.argv.slice(2);
const file = args.find((a, i) => !a.startsWith("--") && !args[i - 1]?.startsWith("--"));
const opt = (name) => {
  const i = args.indexOf(`--${name}`);
  return i >= 0 ? args[i + 1] : undefined;
};
const query = opt("query");
if (!file || !query) {
  console.error("usage: node scripts/import-survey.mjs report.md --query <query> [--level <label>] [--id <id>] [--url <preview URL>]");
  process.exit(2);
}

const vercel = (argv, opts = {}) => execFileSync("npx", ["--yes", "vercel", ...argv], { encoding: "utf8", ...opts });

let url = opt("url");
if (!url) {
  console.error("Deploying a preview…");
  const d = JSON.parse(vercel(["deploy", "--yes"], { stdio: ["ignore", "pipe", "ignore"] })).deployment;
  if (d.environment !== "preview" || !d.deploymentProtection?.includes("vercel_authentication")) {
    console.error("The preview is not behind Vercel Authentication; not sending anything.");
    process.exit(1);
  }
  url = d.url;
}
url = url.replace(/\/$/, "");

const dir = mkdtempSync(join(tmpdir(), "survey-import-"));
try {
  const body = join(dir, "body.json");
  writeFileSync(body, JSON.stringify({ report: readFileSync(file, "utf8"), query, level: opt("level"), id: opt("id") }));
  const out = vercel(["curl", `${url}/api/admin/import`, "--", "-sS", "-X", "POST", "-H", "content-type: application/json", "--data-binary", `@${body}`]);
  let res;
  try {
    res = JSON.parse(out);
  } catch {
    console.error(`Unexpected response from ${url}:\n${out.slice(0, 2000)}`);
    process.exit(1);
  }
  if (!res.id) {
    console.error(res.error ?? res);
    process.exit(1);
  }
  console.log(`Saved (${res.nodes} nodes, ${res.edges} edges): https://formalization-survey.vercel.app/survey/${res.id}`);
} finally {
  rmSync(dir, { recursive: true, force: true });
}
