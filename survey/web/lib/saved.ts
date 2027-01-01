// Surveys that a visitor chose to save: kept without expiry at /survey/<id>.

import { randomBytes } from "node:crypto";
import * as store from "./store";
import type { StoredReport } from "./events";
import { readEvents, saveJob, type Job } from "./jobs";

const ID = /^[\w-]{12}$/;

export async function getSaved(id: string): Promise<StoredReport | null> {
  const raw = ID.test(id) ? await store.get(`saved:${id}`) : null;
  return raw ? (JSON.parse(raw) as StoredReport) : null;
}

// Stores a survey written by hand rather than by an agent (see app/api/admin/import).
// With an id, replaces that survey, but only if it was itself written by hand.
export const HAND_EDITED = "hand-edited";

export async function putHandEdited(r: StoredReport, id?: string): Promise<string | { error: string }> {
  if (id !== undefined) {
    const old = await getSaved(id);
    if (!old) return { error: "There is no saved survey with this id." };
    if (old.model !== HAND_EDITED) return { error: "Only a hand-edited survey can be replaced." };
  }
  const key = id ?? randomBytes(9).toString("base64url");
  await store.set(`saved:${key}`, JSON.stringify({ ...r, model: HAND_EDITED }));
  return key;
}

// Saves the report that this job showed, which a later survey of the same paper does not
// change. Saving again gives the same id. Null if the job has no report.
export async function saveSurvey(job: Job): Promise<string | null> {
  if (job.saved) return job.saved;
  const done = (await readEvents(job.id, 0)).find((e) => e.type === "done");
  if (!done || done.type !== "done") return null;
  const id = randomBytes(9).toString("base64url"); // 12 characters; not guessable
  const r: StoredReport = {
    key: done.key,
    query: job.query,
    report: done.report,
    graph: done.graph,
    createdAt: done.createdAt,
    sources: done.sources,
    costUsd: done.costUsd,
    model: job.model,
    level: job.level,
  };
  await store.set(`saved:${id}`, JSON.stringify(r));
  job.saved = id;
  await saveJob(job);
  return id;
}
