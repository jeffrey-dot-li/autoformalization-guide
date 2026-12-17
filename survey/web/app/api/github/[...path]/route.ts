import type { NextRequest } from "next/server";
import { authJob } from "@/lib/jobs";
import * as store from "@/lib/store";

export const dynamic = "force-dynamic";

const MAX_CALLS = 300; // per survey
const MAX_BYTES = 4 << 20;

// The sandbox's way to the GitHub REST API (`ghapi` in the sandbox): GET requests
// for search and for reading repositories, with the site's read-only token, which
// the sandbox never sees.
export async function GET(req: NextRequest, ctx: { params: Promise<{ path: string[] }> }) {
  const job = await authJob(req);
  if (!job) return Response.json({ message: "unauthorized" }, { status: 401 });
  const { path } = await ctx.params;
  const p = path.join("/");
  if (!/^(search\/(code|issues|repositories|commits)|repos\/[\w.-]+\/[\w.-]+(\/.*)?)$/.test(p)) {
    return Response.json({ message: "Only search/... and repos/<owner>/<repo>/... are available." }, { status: 403 });
  }
  if ((await store.incrBy(`job:${job.id}:gh`, 1, 2 * 24 * 3600)) > MAX_CALLS) {
    return Response.json({ message: "This survey has used its GitHub requests." }, { status: 429 });
  }
  const res = await fetch(`https://api.github.com/${p}${req.nextUrl.search}`, {
    headers: {
      Accept: req.headers.get("accept") ?? "application/vnd.github+json",
      "X-GitHub-Api-Version": "2022-11-28",
      "User-Agent": "formalization-survey",
      ...(process.env.GITHUB_TOKEN ? { Authorization: `Bearer ${process.env.GITHUB_TOKEN}` } : {}),
    },
  });
  const buf = await res.arrayBuffer();
  if (buf.byteLength > MAX_BYTES) return Response.json({ message: "The response is too large." }, { status: 413 });
  return new Response(buf, { status: res.status, headers: { "Content-Type": res.headers.get("content-type") ?? "application/json" } });
}
