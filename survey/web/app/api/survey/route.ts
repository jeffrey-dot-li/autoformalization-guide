import type { NextRequest } from "next/server";
import type { StoredReport, SurveyEvent } from "@/lib/events";
import { cacheKey } from "@/lib/query";
import * as store from "@/lib/store";
import { addSpend, checkAccessCode, config, spentToday, takeRun } from "@/lib/limits";
import { modelName, provider, runSurvey } from "@/lib/agent";
import { runDemo } from "@/lib/demo";
import { extractGraph } from "@/lib/graph";
import { pickModel } from "@/lib/models";

// A survey takes minutes. 300 s is the most a Vercel Hobby function may run; on Pro
// it can be raised to 800. Keep SOFT_DEADLINE_SECONDS well below this value.
export const maxDuration = 300;
export const dynamic = "force-dynamic";

const json = (status: number, message: string) => Response.json({ error: message }, { status });

export async function POST(req: NextRequest) {
  let body: { query?: unknown; code?: unknown; fresh?: unknown; model?: unknown };
  try {
    body = await req.json();
  } catch {
    return json(400, "Request body must be JSON.");
  }
  const query = typeof body.query === "string" ? body.query.trim() : "";
  if (query.length < 4) return json(400, "Enter an arXiv identifier, a link, or a statement.");
  if (query.length > 20_000) return json(400, "The input is too long (20,000 characters at most).");
  if (!checkAccessCode(body.code)) return json(401, "The access code is not correct.");

  // Reports are cached per model, so that one model's report is never served for another.
  const model = pickModel(body.model);
  const key = `${cacheKey(query)}--${model.replace(/^.*\//, "").replace(/[^\w.-]/g, "-")}`;
  const demo = provider() === "demo";

  const cachedRaw = demo || body.fresh === true ? null : await store.get(`report:${key}`);
  if (!demo && !cachedRaw) {
    const ip = req.headers.get("x-forwarded-for")?.split(",")[0].trim() ?? "local";
    if (!(await takeRun(ip))) return json(429, `The limit is ${config.ratePerDay} surveys per day. Try again tomorrow.`);
    if ((await spentToday()) >= config.dailyCapUsd) return json(503, "Today's budget for the site is spent. Try again tomorrow.");
  }

  // If the reader closes the page, the run is not aborted: it finishes, is paid for
  // anyway, and its report is cached for the next request.
  const encoder = new TextEncoder();

  const stream = new ReadableStream<Uint8Array>({
    async start(controller) {
      const emit = (e: SurveyEvent) => {
        try {
          controller.enqueue(encoder.encode(JSON.stringify(e) + "\n"));
        } catch {
          // The client has gone; the run continues so that its report is cached.
        }
      };
      try {
        if (cachedRaw) {
          const r = JSON.parse(cachedRaw) as StoredReport;
          emit({ type: "done", key, report: r.report, graph: r.graph ?? null, costUsd: 0, cached: true, createdAt: r.createdAt });
        } else if (demo) {
          const report = await runDemo(emit);
          emit({ type: "done", key: "demo", report, graph: null, costUsd: 0, cached: false, createdAt: new Date().toISOString() });
        } else {
          emit({ type: "status", message: "Starting the survey." });
          let cost = 0;
          try {
            const result = await runSurvey(
              query,
              (e) => {
                if (e.type === "cost") cost = e.usd;
                emit(e);
              },
              model,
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
            const stored: StoredReport = { key, query, report, graph, createdAt: new Date().toISOString(), costUsd: cost, model: modelName(model) };
            await store.set(`report:${key}`, JSON.stringify(stored), 90 * 24 * 3600);
            emit({ type: "done", key, report, graph: graph ?? null, costUsd: cost, cached: false, createdAt: stored.createdAt });
          } finally {
            await addSpend(cost);
          }
        }
      } catch (e) {
        emit({ type: "error", message: (e as Error).message });
      } finally {
        try {
          controller.close();
        } catch {}
      }
    },
  });

  return new Response(stream, {
    headers: { "Content-Type": "application/x-ndjson; charset=utf-8", "Cache-Control": "no-store" },
  });
}
