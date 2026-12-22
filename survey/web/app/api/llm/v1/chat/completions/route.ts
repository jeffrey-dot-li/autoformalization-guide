import { addJobCost, appendEvents, authJob, jobCost } from "@/lib/jobs";
import { config, spentToday } from "@/lib/limits";
import { publicUrl } from "@/lib/sandbox";

// One model call can stream for minutes.
export const maxDuration = 300;
export const dynamic = "force-dynamic";

const OPENROUTER = "https://openrouter.ai/api/v1/chat/completions";

const refuse = (status: number, message: string) => Response.json({ error: { message, code: status } }, { status });

// The sandbox's only way to a model: an OpenAI-style chat completions endpoint that
// forwards to OpenRouter with the site's key. It allows only the job's model, stops
// at the job's cost cap and the site's daily cap, and counts what each call cost
// (OpenRouter reports it in the response's usage).
export async function POST(req: Request) {
  const job = await authJob(req);
  if (!job) return refuse(401, "unauthorized");
  const key = process.env.OPENROUTER_API_KEY;
  if (!key) return refuse(500, "The site has no OpenRouter key.");
  if ((await jobCost(job.id)) >= job.capUsd) return refuse(402, `This survey has spent its budget of $${job.capUsd}.`);
  if ((await spentToday()) >= config.dailyCapUsd) return refuse(402, "The site's budget for today is spent.");

  const body = (await req.json().catch(() => null)) as Record<string, unknown> | null;
  if (!body) return refuse(400, "Request body must be JSON.");
  if (body.model !== job.model.replace(/^openrouter\//, "").replace(/:[a-z]+$/, "")) return refuse(400, "This survey may not use that model.");
  // No fallback models and no paid plugins (web search) through this key.
  delete body.models;
  delete body.plugins;
  delete body.web_search_options;
  body.usage = { include: true };

  const upstream = await fetch(OPENROUTER, {
    method: "POST",
    headers: {
      Authorization: `Bearer ${key}`,
      "Content-Type": "application/json",
      "HTTP-Referer": publicUrl(),
      "X-Title": "Formalization survey",
    },
    body: JSON.stringify(body),
    signal: req.signal,
  });

  const record = async (usd: number) => {
    if (!(usd > 0)) return;
    const total = await addJobCost(job.id, usd);
    await appendEvents(job.id, [{ type: "cost", usd: total }]);
  };
  const costIn = (json: string): number | undefined => {
    try {
      const c = JSON.parse(json)?.usage?.cost;
      return typeof c === "number" ? c : undefined;
    } catch {
      return undefined;
    }
  };

  const headers = { "Content-Type": upstream.headers.get("content-type") ?? "application/json", "Cache-Control": "no-store" };
  if (!body.stream || !upstream.body) {
    const text = await upstream.text();
    await record(costIn(text) ?? 0);
    return new Response(text, { status: upstream.status, headers });
  }

  // Server-sent events: pass every byte through, and read the usage on the way.
  const decoder = new TextDecoder();
  let tail = "";
  let cost = 0;
  const scan = (line: string) => {
    if (line.startsWith("data: ") && line.includes('"usage"')) cost = costIn(line.slice(6)) ?? cost;
  };
  const tap = new TransformStream<Uint8Array, Uint8Array>({
    transform(chunk, ctl) {
      ctl.enqueue(chunk);
      tail += decoder.decode(chunk, { stream: true });
      const lines = tail.split("\n");
      tail = lines.pop() ?? "";
      lines.forEach(scan);
    },
    async flush() {
      scan(tail);
      await record(cost);
    },
  });
  return new Response(upstream.body.pipeThrough(tap), { status: upstream.status, headers });
}
