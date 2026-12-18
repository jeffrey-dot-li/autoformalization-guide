// The dependency graph of a survey: the agent ends its report with a fenced
// ```survey-graph block (format in ../../report-template.md); the server takes it out
// of the Markdown, checks it, and stores it next to the report.

export type Status = "A" | "B" | "C" | "D" | "E";

export interface Evidence {
  text: string;
  url?: string; // filled in by the server for local references
  ref?: string; // as written by the agent: a URL or a local path with a line
}

export interface GraphNode {
  id: string;
  label: string;
  kind: string; // theorem | lemma | proposition | corollary | definition | conjecture | cited
  statement: string;
  status: Status;
  provedInPaper: boolean;
  statable?: string; // now | after definitions | needs a theory; shown with statability()
  source?: string; // e.g. main.tex:174
  evidence: Evidence[];
  note?: string;
}

// Whether the statement can be written in Lean, in words for the reader.
const STATABILITY: Record<string, string> = {
  now: "Can be stated today",
  "after definitions": "Needs a few definitions first",
  "needs a theory": "Needs a whole theory built first",
};
export const statability = (s: string): string => STATABILITY[s.trim().toLowerCase()] ?? s;

export interface SurveyGraph {
  nodes: GraphNode[];
  edges: { from: string; to: string }[]; // `from` uses `to`
}

const FENCE = /```survey-graph\s*\n([\s\S]*?)\n```\s*/;

const str = (v: unknown, max = 600) => (typeof v === "string" ? v.slice(0, max) : "");

function normalize(raw: any): SurveyGraph | null {
  if (!raw || !Array.isArray(raw.nodes)) return null;
  const nodes: GraphNode[] = [];
  const seen = new Set<string>();
  for (const n of raw.nodes) {
    const id = str(n?.id, 120);
    if (!id || seen.has(id)) continue;
    seen.add(id);
    const status = String(n.status ?? "E").trim().toUpperCase().charAt(0);
    nodes.push({
      id,
      label: str(n.label, 80) || id,
      kind: str(n.kind, 30) || "lemma",
      statement: str(n.statement),
      status: (["A", "B", "C", "D", "E"].includes(status) ? status : "E") as Status,
      provedInPaper: n.proved_in_paper === true || n.provedInPaper === true,
      statable: str(n.statable, 40) || undefined,
      source: str(n.source, 80) || undefined,
      note: str(n.note) || undefined,
      evidence: (Array.isArray(n.evidence) ? n.evidence : [])
        .slice(0, 8)
        .map((e: any) => (typeof e === "string" ? { text: e, ref: e } : { text: str(e?.text, 200) || str(e?.ref, 200), ref: str(e?.ref ?? e?.url, 400) || undefined }))
        .filter((e: Evidence) => e.text),
    });
  }
  const edges = (Array.isArray(raw.edges) ? raw.edges : [])
    .map((e: any) => ({ from: str(e?.from, 120), to: str(e?.to, 120) }))
    .filter((e: { from: string; to: string }) => seen.has(e.from) && seen.has(e.to) && e.from !== e.to);
  return nodes.length ? { nodes, edges } : null;
}

// Splits the report into its Markdown and its graph. A missing or malformed block
// leaves the report unchanged and gives no graph.
export function extractGraph(report: string): { report: string; graph: SurveyGraph | null; problem?: string } {
  const m = report.match(FENCE);
  if (!m) return { report, graph: null, problem: "The report has no survey-graph block." };
  try {
    const graph = normalize(JSON.parse(m[1]));
    if (!graph) return { report, graph: null, problem: "The survey-graph block has no nodes." };
    return { report: report.replace(FENCE, "").trimEnd() + "\n", graph };
  } catch (e) {
    return { report, graph: null, problem: `The survey-graph block is not valid JSON: ${(e as Error).message}` };
  }
}
