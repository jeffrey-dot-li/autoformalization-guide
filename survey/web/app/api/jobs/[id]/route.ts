import { NextRequest } from "next/server";
import { failJob, getJob, readEvents } from "@/lib/jobs";
import { stopSandbox } from "@/lib/sandbox";

export const dynamic = "force-dynamic";

// The page polls this: the job's events from index `from` on, and its state.
export async function GET(req: NextRequest, ctx: { params: Promise<{ id: string }> }) {
  const { id } = await ctx.params;
  const job = await getJob(id);
  if (!job) return Response.json({ error: "No such survey (it may have expired)." }, { status: 404 });
  // A job that outlived its deadline lost its sandbox without reporting.
  if (job.state === "running" && Date.now() > job.deadline + 60_000) {
    await failJob(job, "The survey ran out of time without writing a report.");
    await stopSandbox(job.sandbox);
  }
  const from = Math.max(0, Number(req.nextUrl.searchParams.get("from")) || 0);
  const events = await readEvents(id, from);
  return Response.json({ events, next: from + events.length }, { headers: { "Cache-Control": "no-store" } });
}
