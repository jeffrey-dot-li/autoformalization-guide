// Turns local file references in a report into GitHub links pinned to the commit of
// each checkout, so that no local path reaches the reader. Handled forms:
//   mathlib/Mathlib/X.lean:81      TauCeti/TauCeti/Y.lean:10-20    lean-pool/LeanPool/Z/
//   Mathlib/X.lean:107,122         Analysis/Polynomial/MahlerMeasure.lean (bare path)
//   lehmer-e10.yaml (bare name, if unique)   /abs/path/.workspace/mathlib/...
//   lean-pool/LeanPool/Foo/...     (elided path: linked as the folder)
// References that resolve to nothing stay as they are; references into scratch/ (the
// paper's downloaded source) lose their directory.

import { execFileSync } from "node:child_process";
import { existsSync, readdirSync, statSync } from "node:fs";
import { join } from "node:path";

export interface Checkout {
  dir: string; // name in the workspace, e.g. "mathlib"
  path: string; // absolute path on disk
  github: string; // "owner/repo"
  sha: string;
  roots: string[]; // subdirectories that bare paths may be relative to, e.g. "Mathlib"
  byName: Map<string, string[]>; // file name -> repository-relative paths
  files: Set<string>; // tracked files, including ones a sparse checkout leaves out
  dirs: Set<string>; // their folders
}

const ROOTS: Record<string, string[]> = {
  mathlib: ["Mathlib"],
  TauCeti: ["TauCeti"],
  "lean-pool": ["LeanPool"],
  "formal-papers": ["PaperLib"],
  "formal-conjectures": ["FormalConjectures"],
};

export function readCheckouts(workspace: string): Checkout[] {
  const out: Checkout[] = [];
  // The formal-papers period repositories (formal-papers-2024, ...) have no common root.
  const periods = existsSync(workspace) ? readdirSync(workspace).filter((d) => /^formal-papers-/.test(d)) : [];
  for (const dir of [...Object.keys(ROOTS), ...periods]) {
    const path = join(workspace, dir);
    if (!existsSync(path)) continue;
    try {
      const git = (...a: string[]) => execFileSync("git", ["-C", path, ...a], { encoding: "utf8", maxBuffer: 64 << 20 }).trim();
      const m = git("remote", "get-url", "origin").match(/github\.com[:/]([^/]+\/[^/.]+?)(?:\.git)?$/);
      if (!m) continue;
      const byName = new Map<string, string[]>();
      const files = new Set<string>();
      const dirs = new Set<string>();
      for (const f of git("ls-files").split("\n")) {
        if (!f) continue;
        files.add(f);
        const name = f.slice(f.lastIndexOf("/") + 1);
        byName.set(name, [...(byName.get(name) ?? []), f]);
        for (let i = f.indexOf("/"); i !== -1; i = f.indexOf("/", i + 1)) dirs.add(f.slice(0, i));
      }
      out.push({ dir, path, github: m[1], sha: git("rev-parse", "HEAD"), roots: ROOTS[dir] ?? [], byName, files, dirs });
    } catch {
      // Not a git checkout: its references stay unlinked.
    }
  }
  return out;
}

const SEG = "[\\w.@+-]+";
const LINES = "(?::~?\\d+(?:\\s?[–-]\\s?~?\\d+)?(?:,\\s?~?\\d+(?:[–-]\\d+)?)*)?";
const EXT = "(?:lean|yaml|yml|jsonl|json|md|toml|tex)";

function refRegex(checkouts: Checkout[], workspace: string): RegExp {
  const esc = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  // Longest names first, so that formal-papers-2019 is not read as formal-papers.
  const dirs = checkouts.map((c) => c.dir).sort((a, b) => b.length - a.length);
  const prefixes = [...dirs.map(esc), "scratch", esc(workspace).slice(1)];
  // (a) a path that starts at a workspace directory, file or folder, possibly elided with /... ;
  //     not a pattern such as formal-papers-*/ or a Lean name such as TauCeti.Foo ;
  // (b) any path or bare name ending in a known extension.
  const a = `/?(?:${prefixes.join("|")})(?![\\w*-]|\\.\\w)(?:/${SEG})*/?(?:\\.\\.\\.|…)?`;
  const b = `(?:/?${SEG}/)*${SEG}\\.${EXT}`;
  return new RegExp(`(?<![\\w/.:-])(${a}|${b})(${LINES})`, "g");
}

interface Target {
  url?: string;
  shown: string;
}

function resolve(raw: string, workspace: string, checkouts: Checkout[]): Target | null {
  let p = raw.replace(/\/?(?:\.\.\.|…)$/, "");
  if (p.startsWith(workspace + "/")) p = p.slice(workspace.length + 1);
  else if (p.startsWith(workspace.slice(1) + "/")) p = p.slice(workspace.length);
  p = p.replace(/^\.\//, "").replace(/\/$/, "");
  if (p === "scratch" || p.startsWith("scratch/")) return { shown: p.split("/").pop() === "scratch" ? "the paper's source" : p.split("/").pop()! };

  const link = (c: Checkout, rel: string): Target => {
    const kind = rel === "" || c.dirs.has(rel) || (!c.files.has(rel) && statSync(join(c.path, rel)).isDirectory()) ? "tree" : "blob";
    return {
      url: `https://github.com/${c.github}/${kind}/${c.sha}${rel ? "/" + rel : ""}`,
      shown: rel === "" ? `${c.github}@${c.sha.slice(0, 9)}` : rel + (kind === "tree" ? "/" : ""),
    };
  };

  if (!p.includes("/")) {
    const c = checkouts.find((c) => c.dir === p);
    if (c) return link(c, "");
    // A bare file name: link it only if exactly one checkout file has that name.
    const hits = checkouts.flatMap((c) => (c.byName.get(p) ?? []).map((rel) => ({ c, rel })));
    return hits.length === 1 ? link(hits[0].c, hits[0].rel) : null;
  }
  for (const c of checkouts) {
    const candidates = p.startsWith(c.dir + "/")
      ? [p.slice(c.dir.length + 1)]
      : p.startsWith("/")
        ? []
        : [p, ...c.roots.map((r) => `${r}/${p}`)];
    for (const rel of candidates) if (c.files.has(rel) || c.dirs.has(rel) || existsSync(join(c.path, rel))) return link(c, rel);
  }
  return null;
}

// One reference as written by the agent ("mathlib/Mathlib/X.lean:81", a bare name, a
// folder) -> its GitHub URL and the repository path to show, or null.
export function linkRef(ref: string, workspace: string, checkouts: Checkout[]): { url: string; shown: string } | null {
  const m = [...ref.trim().matchAll(refRegex(checkouts, workspace))][0];
  if (!m) return null;
  const t = resolve(m[1], workspace, checkouts);
  return t?.url ? { url: t.url + anchor(m[2]), shown: t.shown + m[2] } : null;
}

// "107,122" -> anchor #L107 ; "10-20" -> #L10-L20
function anchor(lines: string): string {
  const m = lines.match(/^:~?(\d+)(?:\s?[–-]\s?~?(\d+))?/);
  return m ? `#L${m[1]}${m[2] ? `-L${m[2]}` : ""}` : "";
}

function render(path: string, lines: string, workspace: string, checkouts: Checkout[]): string | null {
  const t = resolve(path, workspace, checkouts);
  if (!t) return null;
  if (!t.url) return `${t.shown}${lines}`;
  return `[\`${t.shown}${lines}\`](${t.url}${anchor(lines)})`;
}

export function linkify(report: string, workspace: string, checkouts: Checkout[]): string {
  const ref = () => refRegex(checkouts, workspace);

  // 1. Markdown links whose target is local: keep the text, fix the target.
  report = report.replace(/\[([^\]]+)\]\(((?!https?:)[^)\s]+)\)/g, (whole, text: string, target: string) => {
    const m = [...target.matchAll(ref())][0];
    const t = m && resolve(m[1], workspace, checkouts);
    if (!t) return whole;
    return t.url ? `[${text}](${t.url}${anchor(m[2])})` : text;
  });

  // 2. Code spans. A span that is just a reference becomes a link; a span with code
  //    and one reference keeps the code and gets the link after it.
  report = report.replace(/(?<!\[)`([^`\n]+)`(?!\]\()/g, (whole, inner: string) => {
    if (inner.includes("://")) return whole;
    const ms = [...inner.matchAll(ref())];
    if (ms.length === 0) return whole;
    if (ms.length === 1 && ms[0][0].length >= inner.trim().length - 1) {
      return render(ms[0][1], ms[0][2], workspace, checkouts) ?? whole;
    }
    // Show repository paths inside the code, and the links after it.
    let code = inner;
    const links: string[] = [];
    for (const m of ms) {
      const t = resolve(m[1], workspace, checkouts);
      if (!t) continue;
      code = code.replace(m[1], t.shown);
      if (t.url) links.push(`[\`${t.shown}${m[2]}\`](${t.url}${anchor(m[2])})`);
    }
    return `\`${code}\`` + (links.length ? ` (${links.join(", ")})` : "");
  });

  // 3. Bare references in text, outside links, code spans and URLs. A checkout's name on
  //    its own ("TauCeti has mapping tori") names the library and is left alone.
  const isName = (path: string) => checkouts.some((c) => c.dir === path);
  return report
    .split(/(\[[^\]]*\]\([^)]*\)|`[^`\n]*`|https?:\/\/[^\s)>\]]+)/g)
    .map((part, i) => (i % 2 === 1 ? part : part.replace(ref(), (whole, path: string, lines: string) => (isName(path) ? whole : render(path, lines, workspace, checkouts) ?? whole))))
    .join("");
}
