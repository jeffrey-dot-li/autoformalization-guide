// Client-side tools for the survey agent. Each returns plain text for the model.
// Outputs are capped, because a tool result is re-sent with every later request.

import { gunzipSync } from "node:zlib";
import type Anthropic from "@anthropic-ai/sdk";

const MAX_CHARS = 20_000;
const UA = "formalization-survey (research tool)";

const cap = (s: string) =>
  s.length > MAX_CHARS ? s.slice(0, MAX_CHARS) + `\n[... truncated at ${MAX_CHARS} characters]` : s;

const numbered = (text: string, start = 1, count = 800) => {
  const lines = text.split("\n");
  const from = Math.max(1, start);
  const to = Math.min(lines.length, from + count - 1);
  const body = lines
    .slice(from - 1, to)
    .map((l, i) => `${String(from + i).padStart(5)}  ${l}`)
    .join("\n");
  return { body, from, to, total: lines.length };
};

// Lines matching a pattern (case-insensitive regular expression, or plain text if
// it is not a valid one), with `context` lines around each match.
function grepLines(text: string, pattern: string, context = 1, maxMatches = 150) {
  let re: RegExp;
  try {
    re = new RegExp(pattern, "i");
  } catch {
    re = new RegExp(pattern.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"), "i");
  }
  const lines = text.split("\n");
  const hits = lines.flatMap((l, i) => (re.test(l) ? [i] : []));
  const shown = new Set<number>();
  for (const i of hits.slice(0, maxMatches)) {
    for (let j = Math.max(0, i - context); j <= Math.min(lines.length - 1, i + context); j++) shown.add(j);
  }
  let prev = -2;
  const out: string[] = [];
  for (const j of [...shown].sort((a, b) => a - b)) {
    if (j !== prev + 1) out.push("   --");
    out.push(`${String(j + 1).padStart(5)}${hits.includes(j) ? ": " : "  "}${lines[j]}`);
    prev = j;
  }
  const more = hits.length > maxMatches ? ` (showing the first ${maxMatches})` : "";
  return { body: out.join("\n"), count: hits.length, total: lines.length, more };
}

// ---------- arXiv ----------

// Minimal ustar reader: 512-byte headers, size in octal, data padded to 512.
function untar(buf: Buffer): Map<string, Buffer> {
  const files = new Map<string, Buffer>();
  let off = 0;
  while (off + 512 <= buf.length) {
    const name = buf.subarray(off, off + 100).toString("utf8").replace(/\0.*$/s, "");
    if (!name) break;
    const size = parseInt(buf.subarray(off + 124, off + 136).toString("utf8").replace(/\0.*$/s, "").trim() || "0", 8);
    const kind = String.fromCharCode(buf[off + 156] || 48);
    const prefix = buf.subarray(off + 345, off + 500).toString("utf8").replace(/\0.*$/s, "");
    const full = prefix ? `${prefix}/${name}` : name;
    if (kind === "0" || kind === "\0") files.set(full, buf.subarray(off + 512, off + 512 + size));
    off += 512 + Math.ceil(size / 512) * 512;
  }
  return files;
}

interface ArxivSource {
  meta: string;
  files: Map<string, string>;
  main: string;
}

const sourceCache = new Map<string, Promise<ArxivSource>>();

async function loadArxiv(id: string): Promise<ArxivSource> {
  const metaRes = await fetch(`https://export.arxiv.org/api/query?id_list=${encodeURIComponent(id)}`, {
    headers: { "User-Agent": UA },
  });
  const xml = await metaRes.text();
  const entry = xml.split("<entry>")[1] ?? "";
  const pick = (tag: string) => [...entry.matchAll(new RegExp(`<${tag}>([\\s\\S]*?)</${tag}>`, "g"))].map((m) => m[1].trim());
  const title = pick("title")[0]?.replace(/\s+/g, " ") ?? "(title not found)";
  const authors = [...entry.matchAll(/<name>([\s\S]*?)<\/name>/g)].map((m) => m[1].trim());
  const published = pick("published")[0] ?? "";
  const meta = `arXiv:${id}\nTitle: ${title}\nAuthors: ${authors.join(", ")}\nFirst version: ${published}`;

  const res = await fetch(`https://arxiv.org/e-print/${encodeURIComponent(id)}`, { headers: { "User-Agent": UA } });
  if (!res.ok) throw new Error(`arXiv e-print returned HTTP ${res.status}`);
  let buf = Buffer.from(await res.arrayBuffer());
  if (buf[0] === 0x1f && buf[1] === 0x8b) buf = gunzipSync(buf);
  if (buf.subarray(0, 4).toString() === "%PDF") throw new Error("arXiv has no TeX source for this paper (PDF only)");

  const files = new Map<string, string>();
  if (buf.subarray(257, 262).toString() === "ustar") {
    for (const [name, data] of untar(buf)) {
      if (/\.(tex|bbl|sty|bib)$/i.test(name)) files.set(name, data.toString("utf8"));
    }
  } else {
    files.set("main.tex", buf.toString("utf8"));
  }
  const texs = [...files.keys()].filter((f) => f.endsWith(".tex"));
  const main =
    texs.find((f) => /\\documentclass/.test(files.get(f)!)) ??
    texs.sort((a, b) => files.get(b)!.length - files.get(a)!.length)[0] ??
    [...files.keys()][0];
  if (!main) throw new Error("no TeX files in the source archive");
  return { meta, files, main };
}

async function arxivSource(input: { id: string; file?: string; start_line?: number; max_lines?: number; pattern?: string }) {
  const id = input.id.replace(/^arxiv:/i, "").replace(/v\d+$/, "");
  if (!sourceCache.has(id)) sourceCache.set(id, loadArxiv(id));
  let src: ArxivSource;
  try {
    src = await sourceCache.get(id)!;
  } catch (e) {
    sourceCache.delete(id);
    throw e;
  }
  const file = input.file ?? src.main;
  const text = src.files.get(file);
  if (text === undefined) throw new Error(`no file ${file}; files: ${[...src.files.keys()].join(", ")}`);
  const list = [...src.files.entries()].map(([f, t]) => `${f} (${t.split("\n").length} lines)`).join("\n");
  if (input.pattern) {
    const g = grepLines(text, input.pattern);
    return `${src.meta}\n\nFiles in the source:\n${list}\n\n${file}: ${g.count} lines of ${g.total} match /${input.pattern}/i${g.more}:\n${g.body}`;
  }
  const { body, from, to, total } = numbered(text, input.start_line ?? 1, Math.min(input.max_lines ?? 800, 1500));
  return `${src.meta}\n\nFiles in the source:\n${list}\n\n${file}, lines ${from}-${to} of ${total}:\n${body}`;
}

// ---------- Mathlib (Loogle) ----------

async function mathlibSearch(input: { query: string }) {
  const res = await fetch(`https://loogle.lean-lang.org/json?q=${encodeURIComponent(input.query)}`, {
    headers: { "User-Agent": UA },
  });
  if (!res.ok) throw new Error(`Loogle returned HTTP ${res.status}`);
  const body = (await res.json()) as {
    error?: string;
    count?: number;
    header?: string;
    hits?: { name: string; type: string; module: string; doc?: string | null }[];
  };
  if (body.error) return `Loogle error: ${body.error}`;
  const hits = (body.hits ?? []).slice(0, 25);
  const lines = hits.map((h) => `${h.name} : ${h.type.replace(/\s+/g, " ")}\n  module ${h.module}`);
  return `${body.header ?? ""}\n${body.count ?? hits.length} hits, first ${hits.length}:\n\n${lines.join("\n")}`;
}

// ---------- GitHub ----------

const gh = (path: string) =>
  fetch(`https://api.github.com${path}`, {
    headers: {
      "User-Agent": UA,
      Accept: "application/vnd.github+json",
      ...(process.env.GITHUB_TOKEN ? { Authorization: `Bearer ${process.env.GITHUB_TOKEN}` } : {}),
    },
  });

async function githubSearch(input: { kind: "code" | "issues"; query: string; repo?: string }) {
  const q = input.repo ? `${input.query} repo:${input.repo}` : input.query;
  const lang = input.kind === "code" && !input.repo ? " language:Lean" : "";
  const res = await gh(`/search/${input.kind}?per_page=20&q=${encodeURIComponent(q + lang)}`);
  if (res.status === 403 || res.status === 429) {
    return `GitHub search rate limit reached (HTTP ${res.status}). Record this search as not finished.`;
  }
  if (res.status === 401 && input.kind === "code") return "GitHub code search needs a token; none is configured. Record this search as not run.";
  if (!res.ok) throw new Error(`GitHub returned HTTP ${res.status}: ${await res.text()}`);
  const body = (await res.json()) as { total_count: number; incomplete_results: boolean; items: Record<string, any>[] };
  const items =
    input.kind === "code"
      ? body.items.map((i) => `${i.repository.full_name}  ${i.path}\n  ${i.html_url}`)
      : body.items.map(
          (i) =>
            `#${i.number} [${i.pull_request ? "PR" : "issue"}, ${i.state}${i.pull_request?.merged_at ? ", merged" : ""}] ${i.title}\n  ${i.html_url}`,
        );
  return `${body.total_count} results${body.incomplete_results ? " (GitHub says incomplete)" : ""}, first ${items.length}:\n\n${items.join("\n")}`;
}

async function githubFile(input: { repo: string; path: string; ref?: string; start_line?: number; max_lines?: number; pattern?: string }) {
  const ref = input.ref ?? "HEAD";
  const res = await fetch(`https://raw.githubusercontent.com/${input.repo}/${ref}/${input.path}`, {
    headers: { "User-Agent": UA },
  });
  if (!res.ok) {
    const hint = res.status === 404 ? " (wrong path, or the default branch is not where you think: list the repository with web_fetch on its GitHub page)" : "";
    throw new Error(`HTTP ${res.status} for ${input.repo}/${input.path}@${ref}${hint}`);
  }
  const text = await res.text();
  if (input.pattern) {
    const g = grepLines(text, input.pattern);
    return `${input.repo}/${input.path} @ ${ref}: ${g.count} lines of ${g.total} match /${input.pattern}/i${g.more}:\n${g.body}`;
  }
  const { body, from, to, total } = numbered(text, input.start_line ?? 1, Math.min(input.max_lines ?? 400, 1500));
  return `${input.repo}/${input.path} @ ${ref}, lines ${from}-${to} of ${total}:\n${body}`;
}

// ---------- Web (for providers without server-side web tools) ----------

function htmlToText(html: string) {
  return html
    .replace(/<(script|style|noscript)[\s\S]*?<\/\1>/gi, "")
    .replace(/<br\s*\/?>|<\/(p|div|li|h\d|tr)>/gi, "\n")
    .replace(/<[^>]+>/g, "")
    .replace(/&nbsp;/g, " ").replace(/&amp;/g, "&").replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&#39;/g, "'")
    .replace(/[ \t]+/g, " ")
    .replace(/\n\s*\n+/g, "\n\n")
    .trim();
}

async function webFetch(input: { url: string }) {
  const res = await fetch(input.url, { headers: { "User-Agent": UA }, redirect: "follow" });
  if (!res.ok) throw new Error(`HTTP ${res.status} for ${input.url}`);
  const type = res.headers.get("content-type") ?? "";
  if (!/text|json|xml/.test(type)) return `${input.url} returned ${type}, which this tool cannot read.`;
  const body = await res.text();
  return `${input.url}\n\n${/html/.test(type) ? htmlToText(body) : body}`;
}

// Best effort: DuckDuckGo's HTML endpoint. It may refuse automated requests; the
// error then goes to the search log.
async function webSearch(input: { query: string }) {
  const res = await fetch(`https://html.duckduckgo.com/html/?q=${encodeURIComponent(input.query)}`, {
    headers: { "User-Agent": "Mozilla/5.0 (X11; Linux x86_64)" },
  });
  if (!res.ok) throw new Error(`search returned HTTP ${res.status}`);
  const html = await res.text();
  const out: string[] = [];
  for (const m of html.matchAll(/<a[^>]*class="result__a"[^>]*href="([^"]+)"[^>]*>([\s\S]*?)<\/a>[\s\S]*?class="result__snippet"[^>]*>([\s\S]*?)<\/a>/g)) {
    let href = m[1].replace(/&amp;/g, "&");
    const u = href.match(/uddg=([^&]+)/);
    if (u) href = decodeURIComponent(u[1]);
    out.push(`${htmlToText(m[2])}\n  ${href}\n  ${htmlToText(m[3])}`);
    if (out.length >= 10) break;
  }
  if (!out.length) throw new Error("web search unavailable (the search page refused the request or returned nothing parseable)");
  return out.join("\n");
}

export const webTools: Anthropic.Tool[] = [
  {
    name: "web_search",
    description: "Search the web. Returns titles, URLs and snippets.",
    input_schema: { type: "object", properties: { query: { type: "string" } }, required: ["query"] },
  },
  {
    name: "web_fetch",
    description: "Fetch a web page and return its text.",
    input_schema: { type: "object", properties: { url: { type: "string" } }, required: ["url"] },
  },
];

// ---------- Registry ----------

export const clientTools: Anthropic.Tool[] = [
  {
    name: "arxiv_source",
    description:
      "Fetch an arXiv paper's metadata (title, full author list) and its TeX source with line numbers. Returns the list of source files and a slice of one file (the main file by default). Call again with start_line to read further, or use pattern to find labels, theorems and citations anywhere in the file.",
    input_schema: {
      type: "object",
      properties: {
        id: { type: "string", description: "arXiv identifier, e.g. 2212.13320 or math/0601001" },
        file: { type: "string", description: "File inside the source archive; defaults to the main .tex file" },
        start_line: { type: "integer", minimum: 1 },
        max_lines: { type: "integer", minimum: 1, maximum: 1500 },
        pattern: { type: "string", description: "Return only the lines matching this case-insensitive regular expression, with line numbers and one line of context. Use it on long files instead of paging through them." },
      },
      required: ["id"],
    },
  },
  {
    name: "mathlib_search",
    description:
      'Search current Mathlib with Loogle. Accepts a quoted name substring ("MahlerMeasure"), a constant (Polynomial.roots), or a type pattern (?a * ?b = ?b * ?a). Bare unquoted words return nothing; quote them.',
    input_schema: {
      type: "object",
      properties: { query: { type: "string" } },
      required: ["query"],
    },
  },
  {
    name: "github_search",
    description:
      "GitHub search. kind=code searches file contents (Lean files unless repo is given); kind=issues searches issues and pull requests. Use repo to restrict, e.g. leanprover-community/mathlib4 or LeanPool/lean-pool.",
    input_schema: {
      type: "object",
      properties: {
        kind: { type: "string", enum: ["code", "issues"] },
        query: { type: "string" },
        repo: { type: "string", description: "owner/name" },
      },
      required: ["kind", "query"],
    },
  },
  {
    name: "github_file",
    description: "Read a file from a public GitHub repository, with line numbers, or (with pattern) only its matching lines.",
    input_schema: {
      type: "object",
      properties: {
        repo: { type: "string", description: "owner/name" },
        path: { type: "string" },
        ref: { type: "string", description: "branch, tag or commit; default HEAD" },
        start_line: { type: "integer", minimum: 1 },
        max_lines: { type: "integer", minimum: 1, maximum: 1500 },
        pattern: { type: "string", description: "Return only the lines matching this case-insensitive regular expression, with line numbers and one line of context. Use it on long files instead of paging through them." },
      },
      required: ["repo", "path"],
    },
  },
];

const handlers: Record<string, (input: any) => Promise<string>> = {
  arxiv_source: arxivSource,
  mathlib_search: mathlibSearch,
  github_search: githubSearch,
  github_file: githubFile,
  web_search: webSearch,
  web_fetch: webFetch,
};

// Checks the required fields, since streamed tool input can arrive truncated.
function validate(name: string, input: unknown): string | null {
  const tool = [...clientTools, ...webTools].find((t) => t.name === name);
  if (!tool) return `unknown tool ${name}`;
  if (typeof input !== "object" || input === null) return "input is not an object";
  for (const k of (tool.input_schema.required as string[]) ?? []) {
    if (!(k in input)) return `missing required field ${k}`;
  }
  return null;
}

export async function runTool(name: string, input: unknown): Promise<{ ok: boolean; text: string }> {
  const bad = validate(name, input);
  if (bad) return { ok: false, text: `Invalid input: ${bad}. Call the tool again with valid input.` };
  try {
    return { ok: true, text: cap(await handlers[name](input)) };
  } catch (e) {
    return { ok: false, text: `Tool failed: ${(e as Error).message}. Record this in the search log.` };
  }
}

export function describeInput(name: string, input: any): string {
  if (!input || typeof input !== "object") return "";
  return (
    input.query ?? input.url ?? (input.repo && input.path ? `${input.repo}/${input.path}` : undefined) ??
    (input.id ? `arXiv:${input.id}${input.start_line ? ` from line ${input.start_line}` : ""}` : JSON.stringify(input))
  );
}
