// Key-value store for the report cache, rate limits and the spend counter.
// Upstash Redis over its REST API when configured (Vercel Marketplace sets
// KV_REST_API_URL and KV_REST_API_TOKEN), otherwise an in-memory map that does not
// survive between serverless invocations and is only good for development.

type Cmd = (string | number)[];

const url = process.env.KV_REST_API_URL ?? process.env.UPSTASH_REDIS_REST_URL;
const token = process.env.KV_REST_API_TOKEN ?? process.env.UPSTASH_REDIS_REST_TOKEN;

async function redis<T>(cmd: Cmd): Promise<T> {
  const res = await fetch(url!, {
    method: "POST",
    headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
    body: JSON.stringify(cmd),
    cache: "no-store",
  });
  const body = (await res.json()) as { result?: T; error?: string };
  if (!res.ok || body.error) throw new Error(`store: ${body.error ?? res.status}`);
  return body.result as T;
}

const g = globalThis as unknown as { __mem?: Map<string, { v: string; exp?: number }> };
const mem = (g.__mem ??= new Map());

function memGet(k: string): string | null {
  const e = mem.get(k);
  if (!e) return null;
  if (e.exp && e.exp < Date.now()) {
    mem.delete(k);
    return null;
  }
  return e.v;
}

export const persistent = Boolean(url && token);

export async function get(k: string): Promise<string | null> {
  return persistent ? redis<string | null>(["GET", k]) : memGet(k);
}

export async function set(k: string, v: string, ttlSeconds?: number): Promise<void> {
  if (persistent) {
    await redis(ttlSeconds ? ["SET", k, v, "EX", ttlSeconds] : ["SET", k, v]);
  } else {
    mem.set(k, { v, exp: ttlSeconds ? Date.now() + ttlSeconds * 1000 : undefined });
  }
}

// Increments a counter and returns the new value. The expiry is set on first write.
export async function incrBy(k: string, by: number, ttlSeconds: number): Promise<number> {
  if (persistent) {
    const v = Number(await redis<string>(["INCRBYFLOAT", k, by]));
    if (v === by) await redis(["EXPIRE", k, ttlSeconds]);
    return v;
  }
  const v = Number(memGet(k) ?? 0) + by;
  const exp = mem.get(k)?.exp ?? Date.now() + ttlSeconds * 1000;
  mem.set(k, { v: String(v), exp });
  return v;
}

// Lists, for a job's event log.
export async function rpush(k: string, values: string[], ttlSeconds: number): Promise<number> {
  if (values.length === 0) return 0;
  if (persistent) {
    const n = await redis<number>(["RPUSH", k, ...values]);
    await redis(["EXPIRE", k, ttlSeconds]);
    return n;
  }
  const cur: string[] = JSON.parse(memGet(k) ?? "[]");
  cur.push(...values);
  mem.set(k, { v: JSON.stringify(cur), exp: Date.now() + ttlSeconds * 1000 });
  return cur.length;
}

// Items from index `from` to the end.
export async function lrangeFrom(k: string, from: number): Promise<string[]> {
  if (persistent) return redis<string[]>(["LRANGE", k, from, -1]);
  return (JSON.parse(memGet(k) ?? "[]") as string[]).slice(from);
}
