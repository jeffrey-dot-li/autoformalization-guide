// A survey is a job. POST /api/survey creates it and starts it (in a Vercel Sandbox,
// or in this process for the local and demo backends); the page then polls
// GET /api/jobs/<id> for its events. The sandbox reports back through
// /api/jobs/<id>/events and /api/jobs/<id>/finish, and reaches the model and GitHub
// only through /api/llm and /api/github, authorized by the job's token. The token
// grants nothing beyond this job: its own events, and model calls up to its cost cap.

import { createHash, randomBytes, randomUUID, timingSafeEqual } from "node:crypto";
import * as store from "./store";
import type { SourceVersion, StoredReport, SurveyEvent } from "./events";
import type { SurveyGraph } from "./graph";
import { addSpend } from "./limits";

export interface Job {
  id: string;
  key: string; // report cache key, e.g. arxiv-2407.14091--light
  query: string;
  level: string; // "Light", ...: what the page shows
  model: string; // backend model id, never shown
  capUsd: number;
  tokenHash: string;
  state: "running" | "done" | "failed";
  createdAt: string;
  deadline: number; // ms since the epoch; a job still running after it is lost
  sandbox?: string; // the sandbox's name, to stop it
  saved?: string; // id of the saved survey (lib/saved.ts), once the visitor saves it
}

const TTL = 2 * 24 * 3600;
const jobKey = (id: string) => `job:${id}`;
const evKey = (id: string) => `job:${id}:ev`;
const costKey = (id: string) => `job:${id}:cost`;
const hash = (s: string) => createHash("sha256").update(s).digest("hex");

export async function createJob(p: Pick<Job, "key" | "query" | "level" | "model" | "capUsd"> & { durationMs: number }): Promise<{ job: Job; token: string }> {
  const id = randomUUID();
  const secret = randomBytes(24).toString("base64url");
  const job: Job = {
    id,
    key: p.key,
    query: p.query,
    level: p.level,
    model: p.model,
    capUsd: p.capUsd,
    tokenHash: hash(secret),
    state: "running",
    createdAt: new Date().toISOString(),
    deadline: Date.now() + p.durationMs,
  };
  await saveJob(job);
  return { job, token: `${id}.${secret}` };
}

export async function getJob(id: string): Promise<Job | null> {
  if (!/^[0-9a-f-]{36}$/.test(id)) return null;
  const raw = await store.get(jobKey(id));
  return raw ? (JSON.parse(raw) as Job) : null;
}

export const saveJob = (job: Job) => store.set(jobKey(job.id), JSON.stringify(job), TTL);

// The running job whose token is in the request's Authorization header (Bearer), or
// null. If `id` is given, the token must belong to that job.
export async function authJob(req: Request, id?: string): Promise<Job | null> {
  const m = (req.headers.get("authorization") ?? "").match(/^Bearer ([0-9a-f-]{36})\.([\w-]+)$/);
  if (!m || (id && m[1] !== id)) return null;
  const job = await getJob(m[1]);
  if (!job || job.state !== "running") return null;
  const a = Buffer.from(hash(m[2]));
  const b = Buffer.from(job.tokenHash);
  return a.length === b.length && timingSafeEqual(a, b) ? job : null;
}

export async function appendEvents(id: string, events: SurveyEvent[]): Promise<void> {
  await store.rpush(evKey(id), events.map((e) => JSON.stringify(e)), TTL);
}

export async function readEvents(id: string, from: number): Promise<SurveyEvent[]> {
  return (await store.lrangeFrom(evKey(id), from)).map((s) => JSON.parse(s) as SurveyEvent);
}

// Adds to the job's measured cost and to today's spend; returns the job's total.
export async function addJobCost(id: string, usd: number): Promise<number> {
  if (!(usd > 0)) return jobCost(id);
  await addSpend(usd);
  return store.incrBy(costKey(id), usd, TTL);
}

export async function jobCost(id: string): Promise<number> {
  return Number((await store.get(costKey(id))) ?? 0);
}

// Stores the report under its cache key and ends the job. `costUsd` is for backends
// whose model calls do not go through /api/llm (the local ones); a sandbox job's cost
// is already counted there.
export async function finishJob(job: Job, r: { report: string; graph: SurveyGraph | null; costUsd?: number; sources?: SourceVersion[] }): Promise<void> {
  if (job.state !== "running") return;
  const cost = r.costUsd !== undefined ? await addJobCost(job.id, r.costUsd) : await jobCost(job.id);
  const stored: StoredReport = {
    key: job.key,
    query: job.query,
    report: r.report,
    graph: r.graph,
    createdAt: new Date().toISOString(),
    sources: r.sources,
    costUsd: cost,
    model: job.model,
    level: job.level,
  };
  await store.set(`report:${job.key}`, JSON.stringify(stored), 90 * 24 * 3600);
  job.state = "done";
  await saveJob(job);
  await appendEvents(job.id, [
    { type: "cost", usd: cost },
    { type: "done", key: job.key, report: r.report, graph: r.graph, costUsd: cost, cached: false, createdAt: stored.createdAt, sources: r.sources },
  ]);
}

// A job that is over before it starts: the same paper was surveyed recently, and its
// report is shown again.
export async function createCachedJob(r: StoredReport): Promise<Job> {
  const { job } = await createJob({ key: r.key, query: r.query, level: r.level ?? "", model: r.model, capUsd: 0, durationMs: 0 });
  job.state = "done";
  await saveJob(job);
  await appendEvents(job.id, [{ type: "done", key: r.key, report: r.report, graph: r.graph ?? null, costUsd: r.costUsd, cached: true, createdAt: r.createdAt, sources: r.sources }]);
  return job;
}

export async function failJob(job: Job, message: string, costUsd?: number): Promise<void> {
  if (job.state !== "running") return;
  if (costUsd !== undefined) await addJobCost(job.id, costUsd);
  job.state = "failed";
  await saveJob(job);
  await appendEvents(job.id, [{ type: "error", message }]);
}
