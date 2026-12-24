import { arxivId } from "./query";
import { isUploadQuery } from "./upload-limits";

// The arXiv paper that a request names; null for a pasted statement, even one that
// mentions a paper, and for an uploaded file, even one named after an arXiv number.
export const paperId = (query: string): string | null =>
  query.trim().length < 120 && !isUploadQuery(query) ? arxivId(query) : null;

// The title of the arXiv paper that a request names, for page headings. Null if it
// names none, or if arXiv does not answer quickly: a heading is not worth waiting for.
export async function paperTitle(query: string): Promise<string | null> {
  const id = paperId(query);
  if (!id) return null;
  try {
    const res = await fetch(`https://export.arxiv.org/api/query?id_list=${encodeURIComponent(id)}`, {
      signal: AbortSignal.timeout(2500),
      next: { revalidate: 7 * 24 * 3600 },
    });
    if (!res.ok) return null;
    const title = (await res.text()).match(/<entry>[\s\S]*?<title>([\s\S]*?)<\/title>/)?.[1];
    if (!title) return null;
    const text = title.replace(/\s+/g, " ").replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&amp;/g, "&").trim();
    return text && text !== "Error" ? text : null;
  } catch {
    return null;
  }
}
