import { notFound } from "next/navigation";
import { list, page } from "@/lib/content";
import { extractGraph } from "@/lib/graph";
import Markdown from "@/app/components/Markdown";
import ProofGraph from "@/app/components/ProofGraph";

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
  return (
    <>
      {p.note && <p className="banner">{p.note}</p>}
      {graph && <ProofGraph graph={graph} />}
      <Markdown>{report}</Markdown>
    </>
  );
}
