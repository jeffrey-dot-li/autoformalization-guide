import { after, type NextRequest } from "next/server";
import type { StoredReport, SurveyEvent } from "@/lib/events";
import { cacheKey } from "@/lib/query";
import * as store from "@/lib/store";
import { checkAccessCode, config, spentToday, takeRun } from "@/lib/limits";
import { provider, runSurvey } from "@/lib/agent";
import { runDemo } from "@/lib/demo";
import { extractGraph } from "@/lib/graph";
import { pickLevel } from "@/lib/models";
import { appendEvents, createCachedJob, createJob, failJob, finishJob, saveJob, type Job } from "@/lib/jobs";
import { startSandbox } from "@/lib/sandbox";

// Starting a sandbox takes seconds. The local backends run inside after(), which the
// platform allows as long as maxDuration: they are for development, not for Vercel.
export const maxDuration = 300;
export const dynamic = "force-dynamic";

const json = (status: number, message: string) => Response.json({ error: message }, { status });

// Starts a survey and returns { job }, to poll at GET /api/jobs/<job>. If the paper was
// surveyed recently, the job is already done and holds that report.
export async function POST(req: NextRequest) {
  let body: { query?: unknown; code?: unknown; fresh?: unknown; level?: unknown };
  try {
    body = await req.json();
  } catch {
    return json(400, "Request body must be JSON.");
  }
  const query = typeof body.query === "string" ? body.query.trim() : "";
  if (query.length < 4) return json(400, "Enter an arXiv identifier, a link, or a statement.");
  if (query.length > 20_000) return json(400, "The input is too long (20,000 characters at most).");
  if (!checkAccessCode(body.code)) return json(401, "The access code is not correct.");

  // Reports are cached per investigation level, so that a light report is never served
  // for a heavy request.
  const level = pickLevel(body.level);
  const key = `${cacheKey(query)}--${level.id}`;
  const backend = provider();

  if (backend !== "demo" && body.fresh !== true) {
    const cached = await store.get(`report:${key}`);
    if (cached) {
      const job = await createCachedJob(JSON.parse(cached) as StoredReport);
      return Response.json({ job: job.id });
    }
  }
  if (backend !== "demo") {
    const ip = req.headers.get("x-forwarded-for")?.split(",")[0].trim() ?? "local";
    if (!(await takeRun(ip))) return json(429, `The limit is ${config.ratePerDay} surveys per day. Try again tomorrow.`);
    if ((await spentToday()) >= config.dailyCapUsd) return json(503, "Today's budget for the site is spent. Try again tomorrow.");
  }

  const { job, token } = await createJob({ key, query, level: level.label, model: level.model, capUsd: level.capUsd, durationMs: level.durationMs });
  await appendEvents(job.id, [{ type: "status", message: "Starting the survey." }]);

  if (backend === "sandbox") {
    // After the response, so that the visitor sees the survey's page at once.
    after(async () => {
      try {
        job.sandbox = await startSandbox(job, token);
        await saveJob(job);
      } catch (e) {
        console.error("sandbox start failed:", e);
        await failJob(job, "The survey could not be started. Try again in a minute.");
      }
    });
  } else {
    after(() => runLocal(job, backend === "demo"));
  }
  return Response.json({ job: job.id });
}

// The local and demo backends: the run happens in this process.
async function runLocal(job: Job, demo: boolean) {
  let buffer: SurveyEvent[] = [];
  const flush = async () => {
    const b = buffer;
    buffer = [];
    await appendEvents(job.id, b);
  };
  const timer = setInterval(flush, 500);
  const emit = (e: SurveyEvent) => buffer.push(e);
  let cost = 0;
  try {
    if (demo) {
      const report = await runDemo(emit);
      await flush();
      await finishJob(job, { report, graph: null, costUsd: 0 });
      return;
    }
    const result = await runSurvey(
      job.query,
      (e) => {
        if (e.type === "cost") cost = e.usd;
        emit(e);
      },
      job.model,
      job.capUsd,
    );
    cost = result.costUsd;
    let { report, graph } = result;
    if (graph === undefined) {
      // Backends that do not extract the graph themselves: URLs only, no local paths.
      const x = extractGraph(report);
      report = x.report;
      graph = x.graph;
      for (const n of graph?.nodes ?? []) for (const ev of n.evidence) if (ev.ref && /^https?:\/\//.test(ev.ref)) ev.url = ev.ref;
    }
    await flush();
    await finishJob(job, { report, graph: graph ?? null, costUsd: cost });
  } catch (e) {
    await flush();
    await failJob(job, (e as Error).message, cost);
  } finally {
    clearInterval(timer);
  }
}
