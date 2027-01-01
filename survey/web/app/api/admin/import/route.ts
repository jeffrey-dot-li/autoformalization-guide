import { extractGraph } from "@/lib/graph";
import { putHandEdited } from "@/lib/saved";
import { persistent } from "@/lib/store";

export const dynamic = "force-dynamic";

// Saves a survey written by hand: a report in the agent's Markdown format, ending in a
// survey-graph block. It answers only on preview deployments, which Vercel Deployment
// Protection keeps behind a Vercel login; production returns 404. Call it with the
// Vercel CLI, which signs the request: scripts/import-survey.mjs.
export async function POST(req: Request) {
  if (process.env.VERCEL_ENV !== "preview") return new Response("Not found", { status: 404 });
  if (!persistent) return Response.json({ error: "The store is not configured." }, { status: 500 });
  let body: { report?: unknown; query?: unknown; level?: unknown; id?: unknown };
  try {
    body = await req.json();
  } catch {
    return Response.json({ error: "Request body must be JSON." }, { status: 400 });
  }
  if (typeof body.report !== "string" || body.report.length > 500_000) return Response.json({ error: "report must be a string of at most 500,000 characters." }, { status: 400 });
  if (typeof body.query !== "string" || !body.query.trim()) return Response.json({ error: "query must be a nonempty string." }, { status: 400 });
  if (body.id !== undefined && (typeof body.id !== "string" || !/^[\w-]{12}$/.test(body.id))) return Response.json({ error: "id must be a saved survey's 12-character id." }, { status: 400 });
  const { report, graph, problem } = extractGraph(body.report);
  if (!graph) return Response.json({ error: problem }, { status: 400 });
  const id = await putHandEdited(
    {
      key: "hand-edited",
      query: body.query.trim(),
      report,
      graph,
      createdAt: new Date().toISOString(),
      costUsd: 0,
      model: "",
      level: typeof body.level === "string" && body.level.trim() ? body.level.trim().slice(0, 40) : "Hand-edited",
    },
    body.id as string | undefined,
  );
  if (typeof id !== "string") return Response.json(id, { status: 409 });
  return Response.json({ id, nodes: graph.nodes.length, edges: graph.edges.length });
}
