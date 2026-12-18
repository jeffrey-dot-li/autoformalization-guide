// The printed numbers of a paper's statements ("Theorem 2.9"), from arXiv's HTML version.
// The TeX source has only labels, and models guess the numbers wrong, because remarks and
// definitions often share the theorems' counter. Null if arXiv has no HTML for the paper.

const ENTITIES: Record<string, string> = { amp: "&", lt: "<", gt: ">", quot: '"', nbsp: " " };
const text = (html: string) =>
  html
    .replace(/<math\b[^>]*\balttext="([^"]*)"[\s\S]*?<\/math>/g, (_, tex: string) => `$${tex}$`)
    .replace(/<[^>]+>/g, "")
    .replace(/&#(x?)([0-9a-f]+);/gi, (_, x: string, n: string) => String.fromCodePoint(parseInt(n, x ? 16 : 10)))
    .replace(/&(\w+);/g, (m, e: string) => ENTITIES[e] ?? m)
    .replace(/\s+/g, " ")
    .trim();

export function parseNumbering(html: string): string[] {
  const parts = html.split(/<div\b[^>]*class="ltx_theorem\b[^"]*"[^>]*>/).slice(1);
  return parts.flatMap((p) => {
    const tag = p.match(/class="ltx_tag ltx_tag_theorem">([\s\S]*?)<\/h6>/);
    if (!tag) return [];
    const head = text(tag[1]).replace(/\.$/, "");
    if (!/\d/.test(head)) return [];
    const body = text(p.slice(tag.index! + tag[0].length, tag.index! + 30_000).split("</div>")[0]);
    return [`${head}: ${body.slice(0, 220)}`];
  });
}

export async function paperNumbering(arxivId: string): Promise<string[] | null> {
  try {
    const res = await fetch(`https://arxiv.org/html/${arxivId}`, { signal: AbortSignal.timeout(20_000), headers: { "User-Agent": "formalization-survey" } });
    if (!res.ok) return null;
    const lines = parseNumbering(await res.text());
    return lines.length ? lines : null;
  } catch {
    return null;
  }
}
