"use client";

import { useEffect, useRef, useState } from "react";
import type { LevelOption } from "@/lib/models";
import { UPLOAD_ACCEPT, UPLOAD_LIMITS, uploadKind } from "@/lib/upload-limits";
import { useStartSurvey } from "./useStartSurvey";

const EXAMPLES = [
  { label: "arXiv:2212.13320", value: "https://arxiv.org/abs/2212.13320" },
  { label: "a single theorem", value: "Schinzel (1973): if α is a totally real algebraic integer, α ≠ 0, ±1, then the Mahler measure of its minimal polynomial is at least ((1+√5)/2)^(d/2), where d is the degree." },
];

// Starts a survey and goes to /survey, which shows it.
export default function SurveyForm({ needsCode, demo, levels }: { needsCode: boolean; demo: boolean; levels: LevelOption[] }) {
  const [query, setQuery] = useState("");
  const [file, setFile] = useState<File | null>(null);
  const [fileError, setFileError] = useState<string | null>(null);
  const picker = useRef<HTMLInputElement>(null);
  const { start, starting, fields, alert } = useStartSurvey(levels, needsCode);

  function pick(f: File | undefined) {
    setFileError(null);
    setFile(null);
    if (!f) return;
    const kind = uploadKind(f.name);
    if (!kind) setFileError("Choose a .pdf or a .tex file.");
    else if (f.size > UPLOAD_LIMITS[kind].bytes) setFileError(`A .${kind} file can be ${UPLOAD_LIMITS[kind].label} at most.`);
    else return setFile(f);
    if (picker.current) picker.current.value = "";
  }

  function clearFile() {
    setFile(null);
    setFileError(null);
    if (picker.current) picker.current.value = "";
  }

  useEffect(() => {
    // /?q=2212.13320 fills the form (it does not start a run), so a link can be shared.
    const q = new URLSearchParams(window.location.search).get("q");
    if (q) setQuery(q);
  }, []);

  return (
    <>
      <form className="survey" onSubmit={(e) => {
          e.preventDefault();
          start(query, false, file);
        }}>
        <textarea
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          placeholder={file ? "Optional: what to focus on, or the paper's title and authors" : "An arXiv link or identifier, or paste a theorem statement or an abstract"}
          aria-label="Paper or statement"
          required={!file}
        />
        <div className="row upload">
          <label className="file-pick">
            <input ref={picker} type="file" accept={UPLOAD_ACCEPT} disabled={starting} onChange={(e) => pick(e.target.files?.[0])} />
            <span aria-hidden="true">⇪</span>
            <span>{file ? "Choose another file" : "Upload a paper"}</span>
          </label>
          {!file && <span className="hint">PDF up to {UPLOAD_LIMITS.pdf.label} or TeX source up to {UPLOAD_LIMITS.tex.label}</span>}
          {file && (
            <span className="file-name">
              {file.name}{" "}
              <button type="button" className="link" onClick={clearFile} disabled={starting}>
                Remove
              </button>
            </span>
          )}
        </div>
        {fileError && (
          <p className="error" role="alert">
            {fileError}
          </p>
        )}
        <div className="row">
          {fields}
          <button className="primary" type="submit" disabled={starting || (!file && query.trim().length < 4)}>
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
          . For a paper in several .tex files, upload the main one. A light survey takes about five minutes.{demo && " The site is in demo mode and replays an example."}
        </p>
      </form>
      {alert}
    </>
  );
}
