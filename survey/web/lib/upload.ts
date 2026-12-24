// Server-side checks of an uploaded paper. The server never parses the file: it checks
// the name, the size and the first bytes, and passes the bytes to the job's sandbox,
// which is the only place they are read (sandbox/runner.ts). Nothing is stored.

import { createHash } from "node:crypto";
import { UPLOAD_LIMITS, uploadKind, type UploadKind } from "./upload-limits";

export interface Upload {
  kind: UploadKind;
  name: string; // shown on the page; never used as a path
  bytes: Buffer;
  sha256: string;
}

// Letters, digits, dot, dash and underscore, at most 80 characters.
function safeName(name: string, kind: UploadKind): string {
  const base = name.split(/[\\/]/).pop() ?? "";
  const clean = base.replace(/[^A-Za-z0-9._-]+/g, "_").replace(/^[._]+/, "").slice(0, 80);
  return /\.(pdf|tex)$/i.test(clean) ? clean : `paper.${kind}`;
}

export async function readUpload(file: File): Promise<Upload | string> {
  const kind = uploadKind(file.name);
  if (!kind) return "Upload a .pdf or a .tex file.";
  const limit = UPLOAD_LIMITS[kind];
  if (file.size === 0) return "The file is empty.";
  if (file.size > limit.bytes) return `A .${kind} file can be ${limit.label} at most.`;
  const bytes = Buffer.from(await file.arrayBuffer());
  if (bytes.length > limit.bytes) return `A .${kind} file can be ${limit.label} at most.`;

  if (kind === "pdf") {
    // A PDF starts with "%PDF-" (readers allow it within the first 1024 bytes).
    if (!bytes.subarray(0, 1024).includes("%PDF-")) return "The file is not a PDF.";
  } else {
    // TeX source is UTF-8 text without NUL bytes.
    if (bytes.includes(0)) return "The .tex file is not a text file.";
    try {
      new TextDecoder("utf-8", { fatal: true }).decode(bytes);
    } catch {
      return "The .tex file is not UTF-8 text.";
    }
  }
  return { kind, name: safeName(file.name, kind), bytes, sha256: createHash("sha256").update(bytes).digest("hex") };
}

export function formatSize(n: number): string {
  return n >= 1024 * 1024 ? `${(n / 1024 / 1024).toFixed(1)} MB` : `${Math.max(1, Math.round(n / 1024))} KB`;
}
