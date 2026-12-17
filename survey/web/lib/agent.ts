// The survey agent: the skill in survey/SKILL.md as system prompt, a manual tool
// loop, and a time and cost budget after which the model must write the report.
// Provider: OpenRouter (default model DeepSeek) if OPENROUTER_API_KEY is set
// (agent-openrouter.ts), else Anthropic if ANTHROPIC_API_KEY is set, else demo mode.

import Anthropic from "@anthropic-ai/sdk";
import type { SurveyEvent } from "./events";
import { clientTools, describeInput, runTool } from "./tools";
import { config, costOf } from "./limits";
import { MAX_TURNS, WRAP_UP, systemPrompt, type SurveyResult } from "./agent-shared";
import { OPENROUTER_MODEL, runSurveyOpenRouter } from "./agent-openrouter";
import { PI_MODEL, runSurveyPi } from "./agent-pi";

export const ANTHROPIC_MODEL = process.env.SURVEY_MODEL ?? "claude-opus-5-5";

// sandbox: pi in a Vercel Sandbox (lib/sandbox.ts), the deployed site's backend; the
// default when SURVEY_SNAPSHOT_ID is set. SURVEY_AGENT=pi runs pi as a subprocess on
// this machine (agent-pi.ts), for local development only.
export function provider(): "sandbox" | "pi" | "anthropic" | "openrouter" | "demo" {
  const a = process.env.SURVEY_AGENT;
  if (a === "sandbox" || (!a && process.env.SURVEY_SNAPSHOT_ID)) return "sandbox";
  if (a === "pi") return "pi";
  if (process.env.OPENROUTER_API_KEY) return "openrouter";
  if (process.env.ANTHROPIC_API_KEY) return "anthropic";
  return "demo";
}

export function modelName(model?: string): string {
  const p = provider();
  return p === "pi" || p === "sandbox" ? `pi (${model ?? PI_MODEL})` : p === "openrouter" ? (model ?? OPENROUTER_MODEL) : (model ?? ANTHROPIC_MODEL);
}

// `model` and `capUsd` come from the investigation level (lib/models.ts).
export function runSurvey(query: string, emit: (e: SurveyEvent) => void, model?: string, capUsd: number = config.runCapUsd): Promise<SurveyResult> {
  const p = provider();
  if (p === "sandbox") throw new Error("Sandbox jobs are started by lib/sandbox.ts.");
  if (p === "pi") return runSurveyPi(query, emit, model ?? PI_MODEL, capUsd);
  return p === "openrouter"
    ? runSurveyOpenRouter(query, emit, model ?? OPENROUTER_MODEL, capUsd)
    : runSurveyAnthropic(query, emit, model ?? ANTHROPIC_MODEL, capUsd);
}

// The newer web tool versions (dynamic filtering) are not available on Haiku models.
const toolsFor = (model: string): Anthropic.ToolUnion[] => {
  const basicWebTools = /haiku/.test(model);
  return [
  ...clientTools.map((t) => ({ ...t, eager_input_streaming: true })),
  basicWebTools
    ? { type: "web_search_20250305", name: "web_search", max_uses: 15 }
    : { type: "web_search_20260209", name: "web_search", max_uses: 15 },
  basicWebTools
    ? { type: "web_fetch_20250910", name: "web_fetch", max_uses: 15 }
    : { type: "web_fetch_20260209", name: "web_fetch", max_uses: 15 },
  ];
};

async function runSurveyAnthropic(query: string, emit: (e: SurveyEvent) => void, model: string, capUsd: number): Promise<SurveyResult> {
  const tools = toolsFor(model);
  const client = new Anthropic();
  const started = Date.now();
  const system: Anthropic.TextBlockParam[] = [{ type: "text", text: systemPrompt(), cache_control: { type: "ephemeral" } }];
  const messages: Anthropic.MessageParam[] = [
    { role: "user", content: `Survey the following for formalization in Lean 4 with Mathlib:\n\n${query}` },
  ];
  let costUsd = 0;
  let wrapping = false;

  for (let turn = 1; turn <= MAX_TURNS; turn++) {
    emit({ type: "turn", n: turn });
    const stream = client.messages.stream({
      model,
      max_tokens: 32_000,
      thinking: { type: "adaptive" },
      system,
      tools,
      tool_choice: wrapping ? { type: "none" } : { type: "auto" },
      messages,
    });
    stream.on("text", (delta) => emit({ type: "text", delta }));
    stream.on("contentBlock", (block) => {
      if (block.type === "server_tool_use") emit({ type: "tool", name: block.name, detail: describeInput(block.name, block.input) });
      if (block.type === "web_search_tool_result") {
        const c = block.content;
        emit(
          Array.isArray(c)
            ? { type: "tool_result", name: "web_search", ok: true, detail: `${c.length} results` + (c[0] ? `, first: ${c[0].title}` : "") }
            : { type: "tool_result", name: "web_search", ok: false, detail: `search failed: ${c.error_code}` },
        );
      }
      if (block.type === "web_fetch_tool_result") {
        const c = block.content;
        emit(
          c.type === "web_fetch_result"
            ? { type: "tool_result", name: "web_fetch", ok: true, detail: c.url }
            : { type: "tool_result", name: "web_fetch", ok: false, detail: `fetch failed: ${c.error_code}` },
        );
      }
    });
    const msg = await stream.finalMessage();
    costUsd += costOf(msg.usage);
    emit({ type: "cost", usd: costUsd });
    messages.push({ role: "assistant", content: msg.content });

    if (msg.stop_reason === "pause_turn") continue;
    if (msg.stop_reason !== "tool_use") {
      const report = msg.content
        .filter((b): b is Anthropic.TextBlock => b.type === "text")
        .map((b) => b.text)
        .join("");
      if (msg.stop_reason === "max_tokens") emit({ type: "status", message: "The report hit the output limit and may be cut off." });
      if (msg.stop_reason === "refusal") throw new Error("The model declined this request.");
      return { report, costUsd };
    }

    const calls = msg.content.filter((b): b is Anthropic.ToolUseBlock => b.type === "tool_use");
    for (const c of calls) emit({ type: "tool", name: c.name, detail: describeInput(c.name, c.input) });
    const results = await Promise.all(
      calls.map(async (c) => {
        const r = await runTool(c.name, c.input);
        emit({ type: "tool_result", name: c.name, ok: r.ok, detail: r.text.split("\n")[0].slice(0, 160) });
        return { type: "tool_result" as const, tool_use_id: c.id, content: r.text, is_error: !r.ok };
      }),
    );

    const overTime = Date.now() - started > config.softDeadlineMs;
    const overCost = costUsd > capUsd;
    const content: Anthropic.ContentBlockParam[] = [...results];
    if (!wrapping && (overTime || overCost || turn >= MAX_TURNS - 1)) {
      wrapping = true;
      emit({ type: "status", message: overCost ? "Cost budget reached; writing the report." : "Time budget reached; writing the report." });
      content.push({ type: "text", text: WRAP_UP });
    }
    messages.push({ role: "user", content });
  }
  throw new Error("The agent did not finish within the turn limit.");
}
