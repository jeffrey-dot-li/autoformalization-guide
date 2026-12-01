// The models a visitor can choose from. The server accepts only these. For the pi
// backend they are pi model ids (provider/model). Override the list with
// SURVEY_MODELS="id=Label,id=Label"; the first entry is the default.

import { provider, ANTHROPIC_MODEL } from "./agent";
import { OPENROUTER_MODEL } from "./agent-openrouter";
import { PI_MODEL } from "./agent-pi";

export interface ModelOption {
  id: string;
  label: string;
  price?: string; // "$0.10 / $0.50 per M tokens", from OpenRouter when available
}

const PI_DEFAULTS: ModelOption[] = [
  { id: "openrouter/anthropic/claude-haiku-5.5", label: "Claude Haiku 5.5" },
  { id: "openrouter/anthropic/claude-sonnet-5.5", label: "Claude Sonnet 5.5" },
  { id: "openrouter/anthropic/claude-opus-5.5", label: "Claude Opus 5.5" },
  { id: "openrouter/anthropic/claude-fable-5.2", label: "Claude Fable 5.2" },
  { id: "openrouter/deepseek/deepseek-v4.1-flash-1017", label: "DeepSeek V4.1 Flash" },
];

function configured(): ModelOption[] {
  const env = process.env.SURVEY_MODELS;
  if (env) {
    return env.split(",").map((s) => {
      const [id, label] = s.split("=").map((x) => x.trim());
      return { id, label: label || id };
    });
  }
  switch (provider()) {
    case "pi": {
      // The configured default goes first, even if it is not in the list.
      const list = PI_DEFAULTS.filter((m) => m.id !== PI_MODEL);
      return [PI_DEFAULTS.find((m) => m.id === PI_MODEL) ?? { id: PI_MODEL, label: PI_MODEL }, ...list];
    }
    case "openrouter":
      return [{ id: OPENROUTER_MODEL, label: OPENROUTER_MODEL }];
    case "anthropic":
      return [{ id: ANTHROPIC_MODEL, label: ANTHROPIC_MODEL }];
    default:
      return [{ id: "demo", label: "Demo (replays an example)" }];
  }
}

export function allowedModels(): ModelOption[] {
  return configured();
}

export function pickModel(requested: unknown): string {
  const list = configured();
  return typeof requested === "string" && list.some((m) => m.id === requested) ? requested : list[0].id;
}

// Prices from OpenRouter's public model list, refreshed at most once a day. A failure
// only means that the menu shows no prices.
export async function withPrices(models: ModelOption[]): Promise<ModelOption[]> {
  try {
    const res = await fetch("https://openrouter.ai/api/v1/models", { next: { revalidate: 86400 } });
    const body = (await res.json()) as { data: { id: string; pricing: { prompt: string; completion: string } }[] };
    const byId = new Map(body.data.map((m) => [m.id, m.pricing]));
    const fmt = (x: string) => {
      const v = Number(x) * 1e6;
      return v >= 1 ? `$${v.toFixed(v % 1 ? 2 : 0)}` : `$${v.toFixed(2)}`;
    };
    return models.map((m) => {
      const p = byId.get(m.id.replace(/^openrouter\//, ""));
      return p ? { ...m, price: `${fmt(p.prompt)} / ${fmt(p.completion)} per M tokens` } : m;
    });
  } catch {
    return models;
  }
}
