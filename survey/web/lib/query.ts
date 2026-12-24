import { createHash } from "node:crypto";

// New-style (2212.13320) and old-style (math/0601001) arXiv identifiers, with an
// optional version, anywhere in the input (so a pasted URL works).
const NEW_ID = /(\d{4}\.\d{4,5})(v\d+)?/;
const OLD_ID = /([a-z-]+(?:\.[A-Z]{2})?\/\d{7})(v\d+)?/;

export function arxivId(query: string): string | null {
  const q = query.trim();
  const m = q.match(NEW_ID) ?? q.match(OLD_ID);
  return m ? m[1] : null;
}

// Cache key. Reports on the same arXiv paper share a key regardless of version or
// URL form; free-text queries are keyed by a hash of their normalized text.
export function cacheKey(query: string): string {
  const id = arxivId(query);
  if (id && query.trim().length < 120) return "arxiv-" + id.replace("/", "_");
  const norm = query.trim().replace(/\s+/g, " ").toLowerCase();
  return "q-" + createHash("sha256").update(norm).digest("hex").slice(0, 16);
}

// Cache key for an uploaded paper: the file's hash and the text sent with it.
export function cacheKeyForUpload(sha256: string, text: string): string {
  const norm = text.trim().replace(/\s+/g, " ").toLowerCase();
  return "file-" + createHash("sha256").update(`${sha256}\0${norm}`).digest("hex").slice(0, 16);
}
