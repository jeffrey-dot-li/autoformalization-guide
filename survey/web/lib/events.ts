// Events streamed from /api/survey to the page, one JSON object per line.

import type { SurveyGraph } from "./graph";

export type SurveyEvent =
  | { type: "status"; message: string }
  | { type: "turn"; n: number }
  | { type: "text"; delta: string }
  | { type: "tool"; name: string; detail: string }
  | { type: "tool_result"; name: string; ok: boolean; detail: string }
  | { type: "cost"; usd: number }
  | { type: "done"; key: string; report: string; graph: SurveyGraph | null; costUsd: number; cached: boolean; createdAt: string; sources?: SourceVersion[] }
  | { type: "error"; message: string };

// A library as it was when the survey searched it.
export interface SourceVersion {
  name: string; // "Mathlib"
  repo: string; // "owner/repo" on GitHub
  sha: string;
  date: string; // of the commit, ISO
}

export interface StoredReport {
  key: string;
  query: string;
  report: string;
  graph?: SurveyGraph | null;
  createdAt: string;
  sources?: SourceVersion[]; // the main libraries; absent in surveys before 17 December 2026
  costUsd: number;
  model: string; // backend model id, kept for the operator; never shown on the page
  level?: string; // "Light", "Medium", "Heavy": what the page shows
}
