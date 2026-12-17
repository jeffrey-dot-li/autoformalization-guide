import { notFound } from "next/navigation";
import Link from "next/link";
import * as store from "@/lib/store";
import type { StoredReport } from "@/lib/events";
import Markdown from "@/app/components/Markdown";
import ProofGraph from "@/app/components/ProofGraph";
import { ReportActions } from "@/app/components/SurveyForm";

export const dynamic = "force-dynamic";

export default async function ReportPage({ params }: { params: Promise<{ key: string }> }) {
  const { key } = await params;
  if (!/^[\w.-]{1,80}$/.test(key)) notFound();
  const raw = await store.get(`report:${key}`);
  if (!raw) notFound();
  const r = JSON.parse(raw) as StoredReport;
  return (
    <>
      <p className="banner">
        Survey of <em>{r.query.length > 160 ? r.query.slice(0, 160) + "…" : r.query}</em>, run on{" "}
        {r.createdAt.slice(0, 10)}
        {r.level ? ` (${r.level.toLowerCase()} investigation)` : ""}. Lean libraries change quickly; a report older than a few
        months may miss new work. <Link href="/">Run a new survey</Link>.
      </p>
      <ReportActions report={r.report} reportKey={key} />
      {r.graph && <ProofGraph graph={r.graph} />}
      <Markdown>{r.report}</Markdown>
    </>
  );
}
