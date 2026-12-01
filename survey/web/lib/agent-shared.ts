import { readFileSync } from "node:fs";
import { join } from "node:path";
import type { SurveyGraph } from "./graph";

export const MAX_TURNS = 60;

export const WRAP_UP =
  "The time or cost budget for this survey is spent. Stop searching now and write the final report " +
  "with what you have. In the search log, mark every search you planned but did not finish.";

export interface SurveyResult {
  report: string;
  costUsd: number;
  graph?: SurveyGraph | null; // set by backends that extract it themselves (pi)
}

export function systemPrompt(): string {
  // Literal path segments, so that the bundler traces only these files.
  const skill = readFileSync(join(process.cwd(), "skill", "SKILL.md"), "utf8");
  const template = readFileSync(join(process.cwd(), "skill", "report-template.md"), "utf8");
  const web = readFileSync(join(process.cwd(), "prompt", "web-environment.md"), "utf8");
  return [
    skill,
    "# Report template (referred to above as report-template.md)\n\n" + template,
    web,
    `Today's date is ${new Date().toISOString().slice(0, 10)}.`,
  ].join("\n\n---\n\n");
}
