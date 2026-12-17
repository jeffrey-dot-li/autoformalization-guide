import * as store from "@/lib/store";
import type { StoredReport } from "@/lib/events";
import { formalizationPlan } from "@/lib/plan";

export const dynamic = "force-dynamic";

// The survey as a briefing for the agent that will formalize the paper. Plain Markdown
// at a fixed address, so that it can be downloaded or given to an agent as a link.
export async function GET(req: Request, { params }: { params: Promise<{ key: string }> }) {
  const { key } = await params;
  const raw = /^[\w.-]{1,80}$/.test(key) ? await store.get(`report:${key}`) : null;
  if (!raw) return new Response("No such survey.\n", { status: 404 });
  const url = new URL(`/r/${key}`, req.url).href;
  return new Response(formalizationPlan(JSON.parse(raw) as StoredReport, url), {
    headers: {
      "Content-Type": "text/markdown; charset=utf-8",
      "Content-Disposition": `inline; filename="formalization-plan-${key}.md"`,
      "X-Content-Type-Options": "nosniff",
    },
  });
}
