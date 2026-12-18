"use client";

import Link from "next/link";
import { useState } from "react";
import { formalizationPlan, type PlanSource } from "@/lib/plan";
import Markdown from "./Markdown";

function download(text: string, filename: string) {
  const url = URL.createObjectURL(new Blob([text], { type: "text/markdown" }));
  const a = Object.assign(document.createElement("a"), { href: url, download: filename });
  a.click();
  URL.revokeObjectURL(url);
}

// What can be done with a finished survey. `name` goes into the file names; `saved` is
// the survey's id if it has an address of its own.
export default function ReportActions({ survey, name, saved }: { survey: PlanSource; name: string; saved?: string }) {
  const [copied, setCopied] = useState<"plan" | "link" | "report" | null>(null);
  const copy = (what: "plan" | "link" | "report", text: string) =>
    navigator.clipboard.writeText(text).then(() => {
      setCopied(what);
      setTimeout(() => setCopied(null), 1500);
    });
  const address = () => `${window.location.origin}/survey/${saved}`;
  const plan = () => formalizationPlan(survey, saved && address());
  // Made when the reader opens it: the text holds the page's address, which the server
  // does not know, and it is as long as the report.
  const [shown, setShown] = useState<string | null>(null);
  return (
    <>
    <div className="report-actions">
      <button type="button" title="To paste into the AI agent that will formalize this" onClick={() => copy("plan", plan())}>
        {copied === "plan" ? "Copied" : "Copy plan"}
      </button>
      <button
        type="button"
        title="A Markdown file to give to the AI agent that will formalize this"
        onClick={() => download(plan(), `formalization-plan-${name}.md`)}
      >
        Download plan
      </button>
      {saved && (
        <button type="button" onClick={() => copy("link", address())}>
          {copied === "link" ? "Copied" : "Copy link"}
        </button>
      )}
      <button type="button" onClick={() => copy("report", survey.report)}>
        {copied === "report" ? "Copied" : "Copy report"}
      </button>
      <button type="button" onClick={() => download(survey.report, `survey-${name}.md`)}>
        Download report
      </button>
      <Link href="/start">New to Lean? Start here</Link>
    </div>
    <details className="plan-view" onToggle={(e) => e.currentTarget.open && setShown(plan())}>
      <summary>Read the formalization plan</summary>
      <p className="hint">This is the text that <em>Copy plan</em> copies, to paste into the AI agent that will do the formalization.</p>
      {shown && (
        <div className="plan-text" tabIndex={0} role="region" aria-label="Formalization plan">
          <Markdown>{shown}</Markdown>
        </div>
      )}
    </details>
    </>
  );
}
