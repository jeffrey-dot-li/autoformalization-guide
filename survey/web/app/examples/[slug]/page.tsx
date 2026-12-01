import { notFound } from "next/navigation";
import { list, page } from "@/lib/content";
import Markdown from "@/app/components/Markdown";

export function generateStaticParams() {
  return list("examples").map((p) => ({ slug: p.slug }));
}

export default async function Example({ params }: { params: Promise<{ slug: string }> }) {
  const { slug } = await params;
  const p = page("examples", slug);
  if (!p) notFound();
  return (
    <>
      {p.note && <p className="banner">{p.note}</p>}
      <Markdown>{p.body}</Markdown>
    </>
  );
}
