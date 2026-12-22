// Investigation levels: what a visitor chooses instead of a model. Each level is a
// model and a cost cap per run. The page never names the model.
//
//   light   DeepSeek V4.1 Flash   (the default)
//   medium  Claude Sonnet 5.5
//   heavy   Claude Opus 5.5
//
// Override a level's model with SURVEY_MODEL_LIGHT / _MEDIUM / _HEAVY and its cap with
// RUN_SPEND_CAP_LIGHT / _MEDIUM / _HEAVY (dollars).

import { provider } from "./agent";

export type LevelId = "light" | "medium" | "heavy";

export interface Level {
  id: LevelId;
  label: string; // "Light"
  blurb: string; // shown in the menu
  model: string; // backend model id; server side only
  capUsd: number;
  durationMs: number; // the most a run may take, after which its sandbox is stopped
}

// pi takes the reasoning effort as a ":<level>" suffix. Claude models read effort as
// how much work to do: at pi's default ("medium") a survey made 7 tool calls and
// stopped, against 64 for the light level, so the Claude levels ask for more.
const PI_MODELS = {
  light: "openrouter/deepseek/deepseek-v4.1-flash-1214",
  medium: "openrouter/anthropic/claude-sonnet-5.5:high",
  heavy: "openrouter/anthropic/claude-opus-5.5:xhigh",
};

const MODELS: Record<"sandbox" | "pi" | "openrouter" | "anthropic", Record<LevelId, string | null>> = {
  // pi model ids. In the sandbox, pi's OpenRouter provider is pointed at /api/llm.
  sandbox: PI_MODELS,
  pi: PI_MODELS,
  openrouter: {
    light: "deepseek/deepseek-v4.1-flash-1214",
    medium: "anthropic/claude-sonnet-5.5",
    heavy: "anthropic/claude-opus-5.5",
  },
  // The Anthropic API has no DeepSeek, so this backend has no light level.
  anthropic: { light: null, medium: "claude-sonnet-5-5", heavy: "claude-opus-5-5" },
};

// minutes: the hard limit on a run (a Hobby plan allows sandboxes of 45 minutes at most).
const META: Record<LevelId, { label: string; blurb: string; cap: number; minutes: number }> = {
  light: { label: "Light", blurb: "quick and inexpensive", cap: 1, minutes: 20 },
  medium: { label: "Medium", blurb: "more careful, slower", cap: 5, minutes: 30 },
  heavy: { label: "Heavy", blurb: "most thorough, slowest", cap: 10, minutes: 40 },
};

const num = (name: string, fallback: number) => {
  const v = Number(process.env[name]);
  return Number.isFinite(v) && v > 0 ? v : fallback;
};

export function levels(): Level[] {
  const p = provider();
  if (p === "demo") return [{ id: "light", label: "Demo", blurb: "replays an example", model: "demo", capUsd: 0, durationMs: 60_000 }];
  return (Object.keys(META) as LevelId[]).flatMap((id) => {
    const model = process.env[`SURVEY_MODEL_${id.toUpperCase()}`] || MODELS[p][id];
    if (!model) return [];
    const m = META[id];
    return [{ id, label: m.label, blurb: m.blurb, model, capUsd: num(`RUN_SPEND_CAP_${id.toUpperCase()}`, m.cap), durationMs: m.minutes * 60_000 }];
  });
}

// The level asked for, or the first (lightest) one available.
export function pickLevel(requested: unknown): Level {
  const list = levels();
  return list.find((l) => l.id === requested) ?? list[0];
}

// What the page may see of the levels: no model ids.
export interface LevelOption {
  id: LevelId;
  label: string;
  blurb: string;
}
export const publicLevels = (): LevelOption[] => levels().map(({ id, label, blurb }) => ({ id, label, blurb }));
