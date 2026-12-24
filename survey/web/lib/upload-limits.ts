// Limits for a paper uploaded with a survey request. Shared by the form (to refuse a
// file before sending it) and the server (which enforces them).
//
// The size limits sit under Vercel's 4.5 MB limit on a function's request body.

export type UploadKind = "pdf" | "tex";

export const UPLOAD_LIMITS: Record<UploadKind, { bytes: number; label: string }> = {
  pdf: { bytes: 4 * 1024 * 1024, label: "4 MB" },
  tex: { bytes: 1024 * 1024, label: "1 MB" },
};

// For the file picker.
export const UPLOAD_ACCEPT = ".pdf,.tex,application/pdf";

export function uploadKind(name: string): UploadKind | null {
  const m = name.toLowerCase().match(/\.(pdf|tex)$/);
  return m ? (m[1] as UploadKind) : null;
}

// Jobs for an uploaded paper carry this first line in their query. The file itself is
// not kept, so such a survey cannot be run again from its query.
export const UPLOAD_PREFIX = "Uploaded file: ";

export const isUploadQuery = (query: string) => query.startsWith(UPLOAD_PREFIX);
