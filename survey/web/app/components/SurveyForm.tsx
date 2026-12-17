"use client";

import { useEffect, useRef, useState } from "react";
import type { SurveyEvent } from "@/lib/events";
import Markdown from "./Markdown";
import ProofGraph from "./ProofGraph";
import type { LevelOption } from "@/lib/models";

type LogLine = { kind: "tool" | "ok" | "bad" | "status" | "note"; tag: string; text: string };

const EXAMPLES = [
  { label: "arXiv:2212.13320", value: "https://arxiv.org/abs/2212.13320" },
  { label: "a single theorem", value: "Schinzel (1973): if α is a totally real algebraic integer, α ≠ 0, ±1, then the Mahler measure of its minimal polynomial is at least ((1+√5)/2)^(d/2), where d is the degree." },
];

const CODE_KEY = "survey-access-code";
const LEVEL_KEY = "survey-level";

export default function SurveyForm({ needsCode, demo, levels }: { needsCode: boolean; demo: boolean; levels: LevelOption[] }) {
  const [query, setQuery] = useState("");
  const [level, setLevel] = useState<string>(levels[0]?.id ?? "light");
  const [code, setCode] = useState("");
  const [running, setRunning] = useState(false);
  const [error, setError] = useState<string | null>(null);
  const [log, setLog] = useState<LogLine[]>([]);
  const [live, setLive] = useState("");
  const [done, setDone] = useState<Extract<SurveyEvent, { type: "done" }> | null>(null);
  const [cost, setCost] = useState(0);
  const [started, setStarted] = useState<number | null>(null);
  const [now, setNow] = useState(Date.now());
  const logRef = useRef<HTMLOListElement>(null);

  useEffect(() => {
    try {
      setCode(localStorage.getItem(CODE_KEY) ?? "");
      const l = localStorage.getItem(LEVEL_KEY);
      if (l && levels.some((x) => x.id === l)) setLevel(l);
    } catch {}
    // /?q=2212.13320 fills the form (it does not start a run), so a link can be shared.
    const params = new URLSearchParams(window.location.search);
    const q = params.get("q");
    if (q) setQuery(q);
    // ?job=<id>: a survey started earlier in this tab; follow it again.
    const job = params.get("job");
    if (job) {
      reset();
      follow(job)
        .catch((err) => setError((err as Error).message))
        .finally(() => setRunning(false));
    }
  }, []);
  useEffect(() => {
    if (!running) return;
    const t = setInterval(() => setNow(Date.now()), 1000);
    return () => clearInterval(t);
  }, [running]);
  useEffect(() => {
    logRef.current?.scrollTo({ top: logRef.current.scrollHeight });
  }, [log]);

  function reset() {
    setError(null);
    setLog([]);
    setLive("");
    setDone(null);
    setCost(0);
    setRunning(true);
    setStarted(Date.now());
  }

  async function submit(e: React.FormEvent) {
    e.preventDefault();
    reset();
    try {
      localStorage.setItem(CODE_KEY, code);
      localStorage.setItem(LEVEL_KEY, level);
    } catch {}
    try {
      const res = await fetch("/api/survey", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ query, code, level }),
      });
      const body = await res.json().catch(() => ({}));
      if (!res.ok) throw new Error(body.error ?? `The server returned ${res.status}.`);
      if (body.done) {
        setDone(body.done);
        return;
      }
      // The job id goes in the address, so that a reload picks the survey up again.
      const url = new URL(window.location.href);
      url.searchParams.set("job", body.job);
      window.history.replaceState(null, "", url);
      await follow(body.job);
    } catch (err) {
      setError((err as Error).message);
    } finally {
      setRunning(false);
    }
  }

  // Polls the job's events until it is done or has failed.
  async function follow(job: string) {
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
          setLive("");
          return true;
        case "error":
          throw new Error(ev.message);
      }
      return false;
    };
    let from = 0;
    let misses = 0;
    for (;;) {
      await new Promise((r) => setTimeout(r, from === 0 ? 300 : 1200));
      let r: Response;
      try {
        r = await fetch(`/api/jobs/${job}?from=${from}`, { cache: "no-store" });
      } catch {
        if (++misses > 30) throw new Error("Lost the connection to the site.");
        continue; // a network blip: try again
      }
      if (r.status === 404) throw new Error("This survey is no longer available.");
      if (!r.ok) {
        if (++misses > 30) throw new Error(`The server returned ${r.status}.`);
        continue;
      }
      misses = 0;
      const { events, next } = (await r.json()) as { events: SurveyEvent[]; next: number };
      from = next;
      for (const ev of events) if (handle(ev)) return;
    }
  }

  const elapsed = started ? Math.round(((running ? now : Date.now()) - started) / 1000) : 0;
  const showRun = running || log.length > 0 || done;

  return (
    <>
      <form className="survey" onSubmit={submit}>
        <textarea
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          placeholder="An arXiv link or identifier, or paste a theorem statement or an abstract"
          aria-label="Paper or statement"
          required
        />
        <div className="row">
          {levels.length > 1 && (
            <label className="model-pick">
              <span>Investigation</span>
              <select value={level} onChange={(e) => setLevel(e.target.value)} disabled={running}>
                {levels.map((l) => (
                  <option key={l.id} value={l.id}>
                    {l.label}: {l.blurb}
                  </option>
                ))}
              </select>
            </label>
          )}
          {needsCode && (
            <input
              type="password"
              value={code}
              onChange={(e) => setCode(e.target.value)}
              placeholder="Access code"
              aria-label="Access code"
              autoComplete="off"
            />
          )}
          <button className="primary" type="submit" disabled={running || query.trim().length < 4}>
            {running ? "Surveying…" : "Survey"}
          </button>
        </div>
        <p className="hint">
          Try{" "}
          {EXAMPLES.map((ex, i) => (
            <span key={ex.label}>
              {i > 0 && " or "}
              <button type="button" className="link" onClick={() => setQuery(ex.value)}>
                {ex.label}
              </button>
            </span>
          ))}
          . A survey takes three to five minutes.{demo && " The site is in demo mode and replays an example."}
        </p>
      </form>

      {error && <p className="error">{error}</p>}

      {showRun && (
        <section className="run" aria-live="polite">
          <div className="run-head">
            <h2>{done ? (done.cached ? "Report (from the cache)" : "Report") : "Searching"}</h2>
            <span className="run-meta">
              {done?.cached
                ? `surveyed ${done.createdAt.slice(0, 10)}`
                : `${Math.floor(elapsed / 60)}:${String(elapsed % 60).padStart(2, "0")}${cost ? ` · $${cost.toFixed(2)}` : ""}`}
            </span>
          </div>

          {log.length > 0 && (
            <details className="log-wrap" open={!done}>
              <summary>Search log ({log.filter((l) => l.kind === "tool").length} searches)</summary>
              <ol className="log" ref={logRef}>
                {log.map((l, i) => (
                  <li key={i}>
                    <span className="tag">{l.tag}</span>
                    <span className={l.kind === "ok" ? "ok" : l.kind === "bad" ? "bad" : l.kind === "status" ? "status" : ""}>{l.text}</span>
                  </li>
                ))}
              </ol>
            </details>
          )}

          {live && !done && (
            <div className="report-box">
              <Markdown>{live}</Markdown>
            </div>
          )}

          {done && (
            <div className="report-box">
              <ReportActions report={done.report} reportKey={done.key} />
              {done.graph && <ProofGraph graph={done.graph} />}
              <Markdown>{done.report}</Markdown>
            </div>
          )}
        </section>
      )}
    </>
  );
}

export function ReportActions({ report, reportKey }: { report: string; reportKey: string }) {
  const [copied, setCopied] = useState(false);
  const download = () => {
    const url = URL.createObjectURL(new Blob([report], { type: "text/markdown" }));
    const a = Object.assign(document.createElement("a"), { href: url, download: `survey-${reportKey}.md` });
    a.click();
    URL.revokeObjectURL(url);
  };
  return (
    <div className="report-actions">
      {reportKey !== "demo" && (
        <>
          <a href={`/r/${reportKey}/plan.md`} download={`formalization-plan-${reportKey}.md`} title="A Markdown file to give to the AI agent that will formalize this">
            Export formalization plan
          </a>
          <a href={`/r/${reportKey}`}>Permanent link</a>
        </>
      )}
      <button
        type="button"
        onClick={() =>
          navigator.clipboard.writeText(report).then(() => {
            setCopied(true);
            setTimeout(() => setCopied(false), 1500);
          })
        }
      >
        {copied ? "Copied" : "Copy report"}
      </button>
      <button type="button" onClick={download}>
        Download report
      </button>
    </div>
  );
}
