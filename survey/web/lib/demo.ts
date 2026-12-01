// Demo mode: replays an example report with a scripted search, so the page can be
// tried without an API key and without spending anything.

import type { SurveyEvent } from "./events";
import { list } from "./content";

const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));

const script: SurveyEvent[] = [
  { type: "status", message: "Demo mode: no API key is configured, so this replays an example report." },
  { type: "turn", n: 1 },
  { type: "tool", name: "arxiv_source", detail: "arXiv:2212.13320" },
  { type: "tool_result", name: "arxiv_source", ok: true, detail: "arXiv:2212.13320" },
  { type: "tool", name: "mathlib_search", detail: '"MahlerMeasure"' },
  { type: "tool_result", name: "mathlib_search", ok: true, detail: "12 hits" },
  { type: "tool", name: "mathlib_search", detail: '"Teichmuller"' },
  { type: "tool_result", name: "mathlib_search", ok: true, detail: "hits are Witt vectors and characters, not Teichmüller spaces" },
  { type: "tool", name: "github_search", detail: "pseudo-Anosov (LeanPool/lean-pool)" },
  { type: "tool_result", name: "github_search", ok: true, detail: "0 results" },
  { type: "tool", name: "github_search", detail: "Thurston norm (leanprover-community/mathlib4)" },
  { type: "tool_result", name: "github_search", ok: true, detail: "0 results" },
  { type: "tool", name: "web_search", detail: "Veech group Lean formalization" },
];

export async function runDemo(emit: (e: SurveyEvent) => void): Promise<string> {
  for (const e of script) {
    emit(e);
    await sleep(500);
  }
  const example = list("examples")[0];
  emit({ type: "turn", n: 2 });
  for (const chunk of example.body.match(/[\s\S]{1,400}/g) ?? []) {
    emit({ type: "text", delta: chunk });
    await sleep(40);
  }
  return example.body;
}
