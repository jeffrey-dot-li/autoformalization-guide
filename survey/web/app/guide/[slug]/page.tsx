import Link from "next/link";
import { notFound } from "next/navigation";
import { list, page } from "@/lib/content";
import Markdown from "@/app/components/Markdown";

export function generateStaticParams() {
  return list("guide").map((p) => ({ slug: p.slug }));
}

export default async function GuidePage({ params }: { params: Promise<{ slug: string }> }) {
  const { slug } = await params;
  const p = page("guide", slug);
  if (!p) notFound();
  const pages = list("guide");
  const i = pages.findIndex((x) => x.slug === slug);
  const prev = pages[i - 1];
  const next = pages[i + 1];
  return (
    <>
      <Markdown>{`# ${p.title}\n\n${p.body}`}</Markdown>
      <nav className="report-actions" style={{ justifyContent: "space-between", marginTop: "3rem" }}>
        {prev ? <Link href={`/guide/${prev.slug}`}>← {prev.title}</Link> : <span />}
        {next ? <Link href={`/guide/${next.slug}`}>{next.title} →</Link> : <Link href="/">Survey a paper →</Link>}
      </nav>
    </>
  );
}
