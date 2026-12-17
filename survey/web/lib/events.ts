// Events streamed from /api/survey to the page, one JSON object per line.

import type { SurveyGraph } from "./graph";

export type SurveyEvent =
  | { type: "status"; message: string }
  | { type: "turn"; n: number }
  | { type: "text"; delta: string }
  | { type: "tool"; name: string; detail: string }
  | { type: "tool_result"; name: string; ok: boolean; detail: string }
  | { type: "cost"; usd: number }
  | { type: "done"; key: string; report: string; graph: SurveyGraph | null; costUsd: number; cached: boolean; createdAt: string }
  | { type: "error"; message: string };

export interface StoredReport {
  key: string;
  query: string;
  report: string;
  graph?: SurveyGraph | null;
  createdAt: string;
  costUsd: number;
  model: string; // backend model id, kept for the operator; never shown on the page
  level?: string; // "Light", "Medium", "Heavy": what the page shows
}
