import { notFound } from "next/navigation";
import { list, page } from "@/lib/content";
import type { SourceVersion } from "@/lib/events";
import { extractGraph } from "@/lib/graph";
import Markdown from "@/app/components/Markdown";
import ProofGraph from "@/app/components/ProofGraph";
import ReportActions from "@/app/components/ReportActions";
import SurveyDate from "@/app/components/SurveyDate";

export function generateStaticParams() {
  return list("examples").map((p) => ({ slug: p.slug }));
}

export default async function Example({ params }: { params: Promise<{ slug: string }> }) {
  const { slug } = await params;
  const p = page("examples", slug);
  if (!p) notFound();
  // An example stores its dependency graph as the survey-graph block the agent writes,
  // with evidence references already turned into GitHub links.
  const { report, graph } = extractGraph(p.body);
  for (const n of graph?.nodes ?? []) for (const e of n.evidence) if (e.ref && /^https?:\/\//.test(e.ref)) e.url = e.ref;
  // `sources` is the JSON that a survey stores: the libraries as they were searched.
  const sources = p.sources ? (JSON.parse(String(p.sources)) as SourceVersion[]) : undefined;
  const level = p.level ? String(p.level) : undefined;
  return (
    <>
      {p.date && (
        <div className="survey-top">
          <SurveyDate createdAt={String(p.date)} level={level} sources={sources} />
        </div>
      )}
      {p.note && <p className="banner">{p.note}</p>}
      {p.date && p.query && <ReportActions survey={{ query: String(p.query), report, graph, createdAt: String(p.date), level, sources }} name={slug} />}
      {graph && <ProofGraph graph={graph} />}
      <Markdown>{report}</Markdown>
    </>
  );
}
