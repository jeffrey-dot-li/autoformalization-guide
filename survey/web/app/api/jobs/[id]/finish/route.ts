import { authJob, failJob, finishJob } from "@/lib/jobs";
import { stopSandbox } from "@/lib/sandbox";
import type { SourceVersion } from "@/lib/events";
import type { SurveyGraph } from "@/lib/graph";

export const dynamic = "force-dynamic";

// From the sandbox: the report and its dependency graph, or the error. Ends the job
// and stops the sandbox.
export async function POST(req: Request, ctx: { params: Promise<{ id: string }> }) {
  const { id } = await ctx.params;
  const job = await authJob(req, id);
  if (!job) return Response.json({ error: "unauthorized" }, { status: 401 });
  const body = (await req.json().catch(() => null)) as { report?: unknown; graph?: unknown; sources?: unknown; error?: unknown } | null;
  if (body && typeof body.report === "string" && body.report.trim()) {
    await finishJob(job, { report: body.report.slice(0, 400_000), graph: validGraph(body.graph), sources: validSources(body.sources) });
  } else {
    await failJob(job, typeof body?.error === "string" ? body.error.slice(0, 1000) : "The survey ended without a report.");
  }
  await stopSandbox(job.sandbox);
  return Response.json({ ok: true });
}

// Shown on the page with links to GitHub, so each field must look like what it is.
function validSources(s: unknown): SourceVersion[] | undefined {
  if (!Array.isArray(s)) return undefined;
  const ok = (s as SourceVersion[]).filter(
    (x) => typeof x?.name === "string" && x.name.length < 60 && /^[\w.-]+\/[\w.-]+$/.test(x.repo) && /^[0-9a-f]{40}$/.test(x.sha) && !Number.isNaN(Date.parse(x.date)),
  );
  return ok.slice(0, 10).map(({ name, repo, sha, date }) => ({ name, repo, sha, date }));
}

// The graph is drawn by the page; keep it only if it has the expected shape.
function validGraph(g: unknown): SurveyGraph | null {
  const x = g as SurveyGraph | null;
  if (!x || !Array.isArray(x.nodes) || !Array.isArray(x.edges)) return null;
  if (x.nodes.length > 500 || x.edges.length > 2000) return null;
  for (const n of x.nodes) {
    if (typeof n?.id !== "string" || !Array.isArray(n.evidence)) return null;
    // Links on the page must be web links, never javascript: or the like.
    for (const e of n.evidence) if (e?.url && !/^https:\/\//.test(e.url)) e.url = undefined;
  }
  return x;
}
