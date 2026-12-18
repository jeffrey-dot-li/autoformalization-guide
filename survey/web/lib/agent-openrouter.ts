// The survey agent through OpenRouter (OpenAI-style chat completions), for cheap
// local runs with non-Anthropic models. Same skill, tools and budget as agent.ts;
// web search and fetch are client tools here, since there are no server tools.

import type { SurveyEvent } from "./events";
import { clientTools, describeInput, runTool, webTools } from "./tools";
import { config } from "./limits";
import { MAX_TURNS, WRAP_UP, systemPrompt, type SurveyResult } from "./agent-shared";

export const OPENROUTER_MODEL = process.env.OPENROUTER_MODEL ?? "deepseek/deepseek-v4.1-flash-1214";

type Msg =
  | { role: "system" | "user"; content: string }
  | { role: "assistant"; content: string | null; tool_calls?: ToolCall[] }
  | { role: "tool"; tool_call_id: string; content: string };
interface ToolCall {
  id: string;
  type: "function";
  function: { name: string; arguments: string };
}

const tools = [...clientTools, ...webTools].map((t) => ({
  type: "function" as const,
  function: { name: t.name, description: t.description, parameters: t.input_schema },
}));

export async function runSurveyOpenRouter(query: string, emit: (e: SurveyEvent) => void, model: string = OPENROUTER_MODEL, capUsd: number = config.runCapUsd): Promise<SurveyResult> {
  const started = Date.now();
  const messages: Msg[] = [
    { role: "system", content: systemPrompt() },
    { role: "user", content: `Survey the following for formalization in Lean 4 with Mathlib:\n\n${query}` },
  ];
  let costUsd = 0;
  let wrapping = false;

  for (let turn = 1; turn <= MAX_TURNS; turn++) {
    emit({ type: "turn", n: turn });
    const res = await fetch("https://openrouter.ai/api/v1/chat/completions", {
      method: "POST",
      headers: {
        Authorization: `Bearer ${process.env.OPENROUTER_API_KEY}`,
        "Content-Type": "application/json",
        "X-Title": "Formalization survey (local)",
      },
      body: JSON.stringify({
        model,
        messages,
        tools,
        tool_choice: wrapping ? "none" : "auto",
        max_tokens: 32_000,
        usage: { include: true },
      }),
    });
    if (!res.ok) throw new Error(`OpenRouter returned ${res.status}: ${(await res.text()).slice(0, 500)}`);
    const body = (await res.json()) as {
      error?: { message: string };
      choices: { finish_reason: string; message: { content: string | null; tool_calls?: ToolCall[] } }[];
      usage?: { cost?: number; prompt_tokens: number; completion_tokens: number };
    };
    if (body.error) throw new Error(`OpenRouter: ${body.error.message}`);
    costUsd += body.usage?.cost ?? 0;
    emit({ type: "cost", usd: costUsd });

    const { message, finish_reason } = body.choices[0];
    if (message.content) emit({ type: "text", delta: message.content });
    const calls = message.tool_calls ?? [];
    messages.push({ role: "assistant", content: message.content ?? "", ...(calls.length ? { tool_calls: calls } : {}) });

    if (calls.length === 0) {
      if (finish_reason === "length") emit({ type: "status", message: "The report hit the output limit and may be cut off." });
      return { report: message.content ?? "", costUsd };
    }

    const results = await Promise.all(
      calls.map(async (c) => {
        let input: unknown;
        try {
          input = JSON.parse(c.function.arguments || "{}");
        } catch {
          input = null;
        }
        emit({ type: "tool", name: c.function.name, detail: describeInput(c.function.name, input) });
        const r = await runTool(c.function.name, input);
        emit({ type: "tool_result", name: c.function.name, ok: r.ok, detail: r.text.split("\n")[0].slice(0, 160) });
        return { role: "tool" as const, tool_call_id: c.id, content: r.text };
      }),
    );
    messages.push(...results);

    const overTime = Date.now() - started > config.softDeadlineMs;
    const overCost = costUsd > capUsd;
    if (!wrapping && (overTime || overCost || turn >= MAX_TURNS - 1)) {
      wrapping = true;
      emit({ type: "status", message: overCost ? "Cost budget reached; writing the report." : "Time budget reached; writing the report." });
      messages.push({ role: "user", content: WRAP_UP });
    }
  }
  throw new Error("The agent did not finish within the turn limit.");
}
