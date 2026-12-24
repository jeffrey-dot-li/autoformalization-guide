"use client";

import { useState } from "react";
import type { LevelOption } from "@/lib/models";
import { isUploadQuery } from "@/lib/upload-limits";
import { useStartSurvey } from "./useStartSurvey";

// Runs the survey of the same paper again, against the libraries as they are now. The
// survey on this page stays as it is; the new one is saved separately.
export default function Resurvey({ query, level, levels, needsCode }: { query: string; level?: string; levels: LevelOption[]; needsCode: boolean }) {
  const [open, setOpen] = useState(false);
  const { start, starting, fields, alert } = useStartSurvey(levels, needsCode, level);
  // The uploaded file is not kept, so its survey cannot be run again from here.
  if (isUploadQuery(query)) return null;
  if (!open) {
    return (
      <button className="primary" type="button" onClick={() => setOpen(true)}>
        Resurvey
      </button>
    );
  }
  return (
    <form
      className="survey resurvey"
      onSubmit={(e) => {
        e.preventDefault();
        start(query, true);
      }}
    >
      <div className="row">
        {fields}
        <button className="primary" type="submit" disabled={starting}>
          {starting ? "Starting…" : "Start"}
        </button>
        <button className="link" type="button" disabled={starting} onClick={() => setOpen(false)}>
          Cancel
        </button>
      </div>
      <p className="hint">Searches the newest Lean code for the same paper. This report is kept; the new one gets its own link when you save it.</p>
      {alert}
    </form>
  );
}
