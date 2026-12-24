"use client";

import { useEffect, useState } from "react";
import { useRouter } from "next/navigation";
import type { LevelOption } from "@/lib/models";
import { rememberSurvey } from "@/lib/current";

const CODE_KEY = "survey-access-code";
const LEVEL_KEY = "survey-level";

// Starting a survey, for the home page's form and for "Resurvey": the investigation menu,
// the access code, and the request, after which /survey shows the run. `initial` is the
// level to start from; without it, the one this browser used last.
export function useStartSurvey(levels: LevelOption[], needsCode: boolean, initial?: string) {
  const router = useRouter();
  const preset = levels.find((l) => l.label === initial)?.id;
  const [level, setLevel] = useState<string>(preset ?? levels[0]?.id ?? "light");
  const [code, setCode] = useState("");
  const [starting, setStarting] = useState(false);
  const [error, setError] = useState<string | null>(null);

  useEffect(() => {
    try {
      setCode(localStorage.getItem(CODE_KEY) ?? "");
      const l = localStorage.getItem(LEVEL_KEY);
      if (!preset && l && levels.some((x) => x.id === l)) setLevel(l);
    } catch {}
  }, []);

  // `fresh`: run even if the same paper was surveyed recently. `file`: an uploaded paper
  // (.pdf or .tex), sent as multipart/form-data.
  async function start(query: string, fresh = false, file: File | null = null): Promise<void> {
    setError(null);
    setStarting(true);
    try {
      localStorage.setItem(CODE_KEY, code);
      localStorage.setItem(LEVEL_KEY, level);
    } catch {}
    try {
      let res: Response;
      if (file) {
        const form = new FormData();
        form.set("query", query);
        form.set("code", code);
        form.set("level", level);
        form.set("fresh", String(fresh));
        form.set("file", file);
        res = await fetch("/api/survey", { method: "POST", body: form });
      } else {
        res = await fetch("/api/survey", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ query, code, level, fresh }),
        });
      }
      const body = await res.json().catch(() => ({}));
      if (res.status === 413) throw new Error("The file is too large to upload (4 MB at most).");
      if (!res.ok) throw new Error(body.error ?? `The server returned ${res.status}.`);
      // The button stays in its "Starting" state until the new page is shown.
      rememberSurvey(body.job);
      if (window.location.pathname === "/survey") window.location.reload();
      else router.push("/survey");
    } catch (err) {
      setError((err as Error).message);
      setStarting(false);
    }
  }

  const fields = (
    <>
      {levels.length > 1 && (
        <label className="model-pick">
          <span>Investigation</span>
          <select value={level} onChange={(e) => setLevel(e.target.value)} disabled={starting}>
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
    </>
  );
  const alert = error && (
    <p className="error" role="alert">
      {error}
    </p>
  );
  return { start, starting, fields, alert };
}
