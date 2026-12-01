// Markdown content in content/guide and content/examples. Each file starts with a
// block of "key: value" lines, a line "---", and then the Markdown body.

import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

export interface Page {
  slug: string;
  title: string;
  summary: string;
  order: number;
  body: string;
  [key: string]: string | number;
}

function parse(slug: string, raw: string): Page {
  const [head, ...rest] = raw.split(/\n---\n/);
  const meta: Record<string, string> = {};
  for (const line of head.split("\n")) {
    const m = line.match(/^(\w+):\s*(.*)$/);
    if (m) meta[m[1]] = m[2];
  }
  return { ...meta, slug, title: meta.title ?? slug, summary: meta.summary ?? "", order: Number(meta.order ?? 99), body: rest.join("\n---\n") };
}

export function list(dir: "guide" | "examples"): Page[] {
  const root = join(process.cwd(), "content", dir);
  return readdirSync(root)
    .filter((f) => f.endsWith(".md"))
    .map((f) => parse(f.slice(0, -3), readFileSync(join(root, f), "utf8")))
    .sort((a, b) => a.order - b.order);
}

export function page(dir: "guide" | "examples", slug: string): Page | null {
  return list(dir).find((p) => p.slug === slug) ?? null;
}
