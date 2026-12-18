import { getJob } from "@/lib/jobs";
import { saveSurvey } from "@/lib/saved";

export const dynamic = "force-dynamic";

// The Save button: stores the job's report for good and returns its id. The job id is
// known only to the browser that started the survey.
export async function POST(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  const job = await getJob((await ctx.params).id);
  if (!job) return Response.json({ error: "This survey has expired and can no longer be saved." }, { status: 404 });
  const saved = await saveSurvey(job);
  if (!saved) return Response.json({ error: "This survey has no report to save." }, { status: 409 });
  return Response.json({ id: saved });
}
