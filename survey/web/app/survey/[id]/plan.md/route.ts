import { getSaved } from "@/lib/saved";
import { formalizationPlan } from "@/lib/plan";

export const dynamic = "force-dynamic";

// A saved survey as a briefing for the agent that will formalize the paper. Plain
// Markdown at a fixed address, so that it can be given to an agent as a link.
export async function GET(req: Request, { params }: { params: Promise<{ id: string }> }) {
  const { id } = await params;
  const r = await getSaved(id);
  if (!r) return new Response("No such survey.\n", { status: 404 });
  return new Response(formalizationPlan(r, new URL(`/survey/${id}`, req.url).href), {
    headers: {
      "Content-Type": "text/markdown; charset=utf-8",
      "Content-Disposition": `inline; filename="formalization-plan-${r.key}.md"`,
      "X-Content-Type-Options": "nosniff",
    },
  });
}
