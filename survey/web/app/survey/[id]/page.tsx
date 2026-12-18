import type { Metadata } from "next";
import { cache } from "react";
import { notFound } from "next/navigation";
import { getSaved } from "@/lib/saved";
import { publicLevels } from "@/lib/models";
import { planTitle } from "@/lib/plan";
import Markdown from "@/app/components/Markdown";
import ProofGraph from "@/app/components/ProofGraph";
import ReportActions from "@/app/components/ReportActions";
import Resurvey from "@/app/components/Resurvey";
import SurveyDate from "@/app/components/SurveyDate";

export const dynamic = "force-dynamic";

const load = cache(getSaved);
type Props = { params: Promise<{ id: string }> };

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const r = await load((await params).id);
  return { title: r ? `Survey: ${planTitle(r)}` : "Survey not found" };
}

export default async function SavedSurvey({ params }: Props) {
  const { id } = await params;
  const r = await load(id);
  if (!r) notFound();
  const { query, report, graph, createdAt, level, sources } = r;
  return (
    <>
      <div className="survey-top">
        <SurveyDate createdAt={createdAt} level={level} sources={sources} />
        <Resurvey query={query} level={level} levels={publicLevels()} needsCode={Boolean(process.env.ACCESS_CODE)} />
      </div>
      <p className="hint">
        Saved survey of <em>{query.length > 160 ? `${query.slice(0, 160)}…` : query}</em>. Anyone with this page&apos;s address can read it.
      </p>
      <ReportActions survey={{ query, report, graph, createdAt, level, sources }} name={r.key} saved={id} />
      {graph && <ProofGraph graph={graph} />}
      <Markdown>{report}</Markdown>
    </>
  );
}
