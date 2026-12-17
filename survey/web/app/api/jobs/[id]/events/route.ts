import { appendEvents, authJob } from "@/lib/jobs";
import type { SurveyEvent } from "@/lib/events";

export const dynamic = "force-dynamic";

const TYPES = new Set(["status", "turn", "text", "tool", "tool_result", "cost"]);
const MAX_BATCH = 500;
const clip = (s: unknown, n: number) => String(s ?? "").slice(0, n);

// From the sandbox: a batch of progress events. Only progress events are taken
// (the report comes through /finish), and their fields are clipped, since the
// sandbox runs what an untrusted paper may have asked for.
export async function POST(req: Request, ctx: { params: Promise<{ id: string }> }) {
  const { id } = await ctx.params;
  const job = await authJob(req, id);
  if (!job) return Response.json({ error: "unauthorized" }, { status: 401 });
  const body = (await req.json().catch(() => null)) as { events?: unknown } | null;
  if (!body || !Array.isArray(body.events) || body.events.length > MAX_BATCH) return Response.json({ error: "bad batch" }, { status: 400 });
  const events: SurveyEvent[] = [];
  for (const e of body.events as Record<string, unknown>[]) {
    if (!e || !TYPES.has(e.type as string)) continue;
    switch (e.type) {
      case "status":
        events.push({ type: "status", message: clip(e.message, 500) });
        break;
      case "turn":
        events.push({ type: "turn", n: Number(e.n) || 0 });
        break;
      case "text":
        events.push({ type: "text", delta: clip(e.delta, 20_000) });
        break;
      case "tool":
        events.push({ type: "tool", name: clip(e.name, 40), detail: clip(e.detail, 300) });
        break;
      case "tool_result":
        events.push({ type: "tool_result", name: clip(e.name, 40), ok: Boolean(e.ok), detail: clip(e.detail, 300) });
        break;
      // "cost" from the sandbox is pi's own estimate; the page gets the measured cost
      // from /api/llm instead.
    }
  }
  await appendEvents(id, mergeText(events));
  return Response.json({ ok: true });
}

// Joins consecutive text deltas, so that the log holds fewer, larger items.
function mergeText(events: SurveyEvent[]): SurveyEvent[] {
  const out: SurveyEvent[] = [];
  for (const e of events) {
    const last = out[out.length - 1];
    if (e.type === "text" && last?.type === "text") last.delta += e.delta;
    else out.push(e);
  }
  return out;
}
