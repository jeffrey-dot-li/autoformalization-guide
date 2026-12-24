"use client";

import Link from "next/link";
import { useRouter } from "next/navigation";
import { useEffect, useRef, useState } from "react";
import type { SurveyEvent } from "@/lib/events";
import { currentSurvey, forgetSurvey } from "@/lib/current";
import type { LevelOption } from "@/lib/models";
import Markdown from "./Markdown";
import ProofGraph from "./ProofGraph";
import ReportActions from "./ReportActions";
import Resurvey from "./Resurvey";
import SurveyDate from "./SurveyDate";
import { isUploadQuery } from "@/lib/upload-limits";

type LogLine = { kind: "tool" | "ok" | "bad" | "status" | "note"; tag: string; text: string };
type Done = Extract<SurveyEvent, { type: "done" }>;
interface About {
  query: string;
  level: string;
  startedAt: number;
  arxiv: string | null;
  title: string | null;
  saved: string | null;
}

// The survey this browser started last: its progress, then its report and a button to
// save it. Until it is saved it has no address of its own.
export default function CurrentSurvey({ levels, needsCode }: { levels: LevelOption[]; needsCode: boolean }) {
  const router = useRouter();
  const [job, setJob] = useState<string | null | undefined>(undefined); // undefined: not looked up yet
  const [about, setAbout] = useState<About | null>(null);
  const [log, setLog] = useState<LogLine[]>([]);
  const [live, setLive] = useState("");
  const [cost, setCost] = useState(0);
  const [error, setError] = useState<string | null>(null);
  const [done, setDone] = useState<Done | null>(null);
  const [now, setNow] = useState(0);
  const [saving, setSaving] = useState(false);
  const [saveError, setSaveError] = useState<string | null>(null);
  const logRef = useRef<HTMLOListElement>(null);
  const running = Boolean(job) && !error && !done;

  useEffect(() => setJob(currentSurvey()), []);
  useEffect(() => {
    if (!running) return;
    setNow(Date.now());
    const t = setInterval(() => setNow(Date.now()), 1000);
    return () => clearInterval(t);
  }, [running]);
  useEffect(() => {
    logRef.current?.scrollTo({ top: logRef.current.scrollHeight });
  }, [log]);
  useEffect(() => {
    if (!job) return;
    let stopped = false;
    setLog([]);
    follow(job, () => stopped).catch((e) => !stopped && setError((e as Error).message));
    return () => {
      stopped = true;
    };
  }, [job]);

  // Polls the job's events until it is done or has failed.
  async function follow(job: string, stopped: () => boolean) {
    let liveText = "";
    const push = (l: LogLine) => setLog((xs) => [...xs, l]);
    const handle = (ev: SurveyEvent): boolean => {
      switch (ev.type) {
        case "status":
          push({ kind: "status", tag: "", text: ev.message });
          break;
        case "turn":
          // Text written before a tool call is the agent thinking aloud; move it to
          // the log so that only the final turn's text stays on screen.
          if (liveText.trim()) push({ kind: "note", tag: "note", text: liveText.trim().slice(0, 300) });
          liveText = "";
          setLive("");
          break;
        case "text":
          liveText += ev.delta;
          setLive(liveText);
          break;
        case "tool":
          push({ kind: "tool", tag: ev.name, text: ev.detail });
          break;
        case "tool_result":
          push({ kind: ev.ok ? "ok" : "bad", tag: "  →", text: ev.detail });
          break;
        case "cost":
          setCost(ev.usd);
          break;
        case "done":
          setDone(ev);
          return true;
        case "error":
          throw new Error(ev.message);
      }
      return false;
    };
    let from = 0;
    let misses = 0;
    for (let first = true; ; first = false) {
      if (!first) await new Promise((r) => setTimeout(r, 1200));
      if (stopped()) return;
      let r: Response;
      try {
        r = await fetch(`/api/jobs/${job}?from=${from}`, { cache: "no-store" });
      } catch {
        if (++misses > 30) throw new Error("Lost the connection to the site. Reload the page to pick the survey up again.");
        continue; // a network blip: try again
      }
      if (stopped()) return;
      if (r.status === 404) {
        // Expired: there is nothing to show, now or on the next visit.
        forgetSurvey(job);
        setJob(null);
        return;
      }
      if (!r.ok) {
        if (++misses > 30) throw new Error(`The server returned ${r.status}.`);
        continue;
      }
      misses = 0;
      const { events, next, survey } = (await r.json()) as { events: SurveyEvent[]; next: number; survey?: About };
      if (stopped()) return;
      if (survey) {
        setAbout(survey);
        if (survey.saved) {
          router.replace(`/survey/${survey.saved}`);
          return;
        }
      }
      from = next;
      for (const ev of events) if (handle(ev)) return;
    }
  }

  async function save() {
    if (!job) return;
    setSaving(true);
    setSaveError(null);
    try {
      const res = await fetch(`/api/jobs/${job}/save`, { method: "POST" });
      const body = await res.json().catch(() => ({}));
      if (!res.ok) throw new Error(body.error ?? `The server returned ${res.status}.`);
      forgetSurvey(job);
      router.replace(`/survey/${body.id}`);
    } catch (e) {
      setSaveError((e as Error).message);
      setSaving(false);
    }
  }

  if (job === null) {
    return (
      <section className="survey-head">
        <h1>No survey here yet</h1>
        <p>
          This page shows the survey you started last in this browser. If you were sent this address, ask for the link to the saved
          survey instead. <Link href="/">Start a survey</Link>.
        </p>
      </section>
    );
  }
  if (!about && !error) return <p className="hint survey-head">Loading the survey…</p>;

  if (done && about) {
    return (
      <>
        <div className="survey-top">
          <SurveyDate createdAt={done.createdAt} level={about.level} sources={done.sources} />
          {/* A run that just ended is as new as it gets; an earlier report may not be. */}
          {done.cached && <Resurvey query={about.query} level={about.level} levels={levels} needsCode={needsCode} />}
        </div>
        <div className="save-bar">
          <p>
            <strong>This survey is not saved.</strong> Save it to keep it and get a link that you can share.
            {done.cached && " It is the last survey of the same paper, and was not run again."}
          </p>
          <button className="primary" type="button" onClick={save} disabled={saving}>
            {saving ? "Saving…" : "Save"}
          </button>
        </div>
        {saveError && (
          <p className="error" role="alert">
            {saveError}
          </p>
        )}
        <ReportActions survey={{ query: about.query, report: done.report, graph: done.graph, createdAt: done.createdAt, level: about.level, sources: done.sources }} name={done.key} />
        {done.graph && <ProofGraph graph={done.graph} />}
        <Markdown>{done.report}</Markdown>
        {log.length > 0 && <Log log={log} />}
      </>
    );
  }

  const elapsed = about ? Math.max(0, Math.round((now - about.startedAt) / 1000)) : 0;
  const searches = log.filter((l) => l.kind === "tool").length;
  // The report starts with its title; anything else on screen is a passing remark.
  const writing = /^\s*#\s/.test(live);
  const stage = writing ? "Writing the report" : searches > 0 ? "Reading the paper and searching the libraries" : "Starting";
  return (
    <>
      {about && (
        <section className="survey-head">
          <p className="eyebrow">{about.level} survey</p>
          {about.arxiv ? (
            <>
              <h1>{about.title ? <Markdown inline>{about.title}</Markdown> : `arXiv:${about.arxiv}`}</h1>
              <p className="sub">
                <a href={`https://arxiv.org/abs/${about.arxiv}`}>arXiv:{about.arxiv}</a>
              </p>
            </>
          ) : (
            <>
              <h1>{isUploadQuery(about.query) ? "Your uploaded paper" : "Your statement"}</h1>
              <blockquote>{about.query.length > 600 ? `${about.query.slice(0, 600)}…` : about.query}</blockquote>
            </>
          )}
        </section>
      )}
      <section className="run">
        {error ? (
          <div role="alert">
            <p className="error">{error}</p>
            <p>
              <Link href={about && about.query.length < 1500 && !isUploadQuery(about.query) ? `/?q=${encodeURIComponent(about.query)}` : "/"}>Try again</Link>
            </p>
          </div>
        ) : (
          <>
            <div className="run-head">
              <h2 aria-live="polite">
                <span className="pulse" aria-hidden="true" /> {stage}
              </h2>
              <span className="run-meta">
                {Math.floor(elapsed / 60)}:{String(elapsed % 60).padStart(2, "0")}
                {searches > 0 && ` · ${searches} ${searches === 1 ? "step" : "steps"}`}
                {cost > 0 && ` · $${cost.toFixed(2)}`}
              </span>
            </div>
            <p className="hint">
              The report appears here when it is ready, and you can save it then. The survey keeps running if you leave; come back to this
              page in the same browser to see it.
            </p>
          </>
        )}
        {log.length > 0 && <Log log={log} open listRef={logRef} />}
        {writing && !error && (
          <div className="report-box">
            <Markdown>{live}</Markdown>
          </div>
        )}
      </section>
    </>
  );
}

function Log({ log, open, listRef }: { log: LogLine[]; open?: boolean; listRef?: React.Ref<HTMLOListElement> }) {
  return (
    <details className="log-wrap" open={open}>
      <summary>What the agent did ({log.filter((l) => l.kind === "tool").length} steps)</summary>
      <ol className="log" ref={listRef}>
        {log.map((l, i) => (
          <li key={i}>
            <span className="tag">{l.tag}</span>
            <span className={l.kind === "ok" ? "ok" : l.kind === "bad" ? "bad" : l.kind === "status" ? "status" : ""}>{l.text}</span>
          </li>
        ))}
      </ol>
    </details>
  );
}
