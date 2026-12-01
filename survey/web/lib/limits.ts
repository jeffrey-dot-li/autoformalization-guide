import * as store from "./store";

const num = (name: string, dflt: number) => {
  const v = Number(process.env[name]);
  return Number.isFinite(v) && v > 0 ? v : dflt;
};

export const config = {
  ratePerDay: num("RATE_LIMIT_PER_DAY", 5),
  dailyCapUsd: num("DAILY_SPEND_CAP_USD", 20),
  runCapUsd: num("RUN_SPEND_CAP_USD", 3),
  softDeadlineMs: num("SOFT_DEADLINE_SECONDS", 240) * 1000,
  price: {
    inputPerMtok: num("PRICE_INPUT_PER_MTOK", 4),
    outputPerMtok: num("PRICE_OUTPUT_PER_MTOK", 20),
    webSearchPer1k: num("PRICE_WEB_SEARCH_PER_1K", 10),
  },
};

const DAY = 24 * 3600;
const today = () => new Date().toISOString().slice(0, 10);

export function checkAccessCode(code: unknown): boolean {
  const expected = process.env.ACCESS_CODE;
  if (!expected) return true;
  return typeof code === "string" && code.trim() === expected;
}

// Counts the run against the caller's daily allowance. Returns false if it is used up.
export async function takeRun(ip: string): Promise<boolean> {
  const n = await store.incrBy(`rl:${today()}:${ip}`, 1, DAY);
  return n <= config.ratePerDay;
}

export async function spentToday(): Promise<number> {
  return Number((await store.get(`spend:${today()}`)) ?? 0);
}

export async function addSpend(usd: number): Promise<void> {
  if (usd > 0) await store.incrBy(`spend:${today()}`, usd, 2 * DAY);
}

interface UsageLike {
  input_tokens: number;
  output_tokens: number;
  cache_creation_input_tokens?: number | null;
  cache_read_input_tokens?: number | null;
  server_tool_use?: { web_search_requests?: number | null } | null;
}

// Cost of one API response at list prices: cache writes at 1.25x and cache reads at
// 0.1x the input price.
export function costOf(u: UsageLike): number {
  const p = config.price;
  const inUsd =
    (u.input_tokens + 1.25 * (u.cache_creation_input_tokens ?? 0) + 0.1 * (u.cache_read_input_tokens ?? 0)) *
    (p.inputPerMtok / 1e6);
  const outUsd = u.output_tokens * (p.outputPerMtok / 1e6);
  const searchUsd = (u.server_tool_use?.web_search_requests ?? 0) * (p.webSearchPer1k / 1000);
  return inUsd + outUsd + searchUsd;
}
