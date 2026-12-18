"use client";

import { useEffect, useState } from "react";
import type { LevelOption } from "@/lib/models";
import { useStartSurvey } from "./useStartSurvey";

const EXAMPLES = [
  { label: "arXiv:2212.13320", value: "https://arxiv.org/abs/2212.13320" },
  { label: "a single theorem", value: "Schinzel (1973): if α is a totally real algebraic integer, α ≠ 0, ±1, then the Mahler measure of its minimal polynomial is at least ((1+√5)/2)^(d/2), where d is the degree." },
];

// Starts a survey and goes to /survey, which shows it.
export default function SurveyForm({ needsCode, demo, levels }: { needsCode: boolean; demo: boolean; levels: LevelOption[] }) {
  const [query, setQuery] = useState("");
  const { start, starting, fields, alert } = useStartSurvey(levels, needsCode);

  useEffect(() => {
    // /?q=2212.13320 fills the form (it does not start a run), so a link can be shared.
    const q = new URLSearchParams(window.location.search).get("q");
    if (q) setQuery(q);
  }, []);

  return (
    <>
      <form className="survey" onSubmit={(e) => {
          e.preventDefault();
          start(query);
        }}>
        <textarea
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          placeholder="An arXiv link or identifier, or paste a theorem statement or an abstract"
          aria-label="Paper or statement"
          required
        />
        <div className="row">
          {fields}
          <button className="primary" type="submit" disabled={starting || query.trim().length < 4}>
            {starting ? "Starting…" : "Survey"}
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
          . A light survey takes about five minutes.{demo && " The site is in demo mode and replays an example."}
        </p>
      </form>
      {alert}
    </>
  );
}
