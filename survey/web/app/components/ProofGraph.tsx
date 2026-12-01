"use client";

import { useEffect, useMemo, useRef, useState } from "react";
import dagre from "@dagrejs/dagre";
import type { GraphNode, Status, SurveyGraph } from "@/lib/graph";
import Markdown from "./Markdown";

const W = 196;
const H = 52;

const STATUS: Record<Status, string> = {
  A: "In Mathlib",
  B: "Elsewhere in Lean",
  C: "Other proof assistant",
  D: "Not found",
};

// Top to bottom suits deep graphs; a shallow, wide graph (typical for a paper: a few
// main results resting on many cited facts) reads better left to right.
function layout(g: SurveyGraph) {
  const tb = layoutDir(g, "TB");
  return tb.width > 900 && tb.width > 1.6 * tb.height ? layoutDir(g, "LR") : tb;
}

function layoutDir(g: SurveyGraph, rankdir: "TB" | "LR") {
  const d = new dagre.graphlib.Graph();
  d.setGraph({ rankdir, nodesep: rankdir === "TB" ? 18 : 12, ranksep: rankdir === "TB" ? 46 : 64, marginx: 8, marginy: 8 });
  d.setDefaultEdgeLabel(() => ({}));
  for (const n of g.nodes) d.setNode(n.id, { width: W, height: H });
  // Arrows run from a prerequisite to the result that uses it, as in Lean blueprints,
  // so the layout gets the edges reversed: `to` (the prerequisite) -> `from`.
  for (const e of g.edges) d.setEdge(e.to, e.from);
  dagre.layout(d);
  const pos = new Map(g.nodes.map((n) => [n.id, d.node(n.id) as { x: number; y: number }]));
  const edges = g.edges.map((e) => ({ ...e, points: (d.edge(e.to, e.from)?.points ?? []) as { x: number; y: number }[] }));

  // Dagre's own width and height cover the nodes only; an edge that skips ranks can be
  // routed outside them (it was, at y = -8), and would be clipped. Size the drawing
  // from the nodes and every edge point.
  const PAD = 12;
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (const p of pos.values()) {
    minX = Math.min(minX, p.x - W / 2); maxX = Math.max(maxX, p.x + W / 2);
    minY = Math.min(minY, p.y - H / 2); maxY = Math.max(maxY, p.y + H / 2);
  }
  for (const e of edges) for (const p of e.points) {
    minX = Math.min(minX, p.x); maxX = Math.max(maxX, p.x);
    minY = Math.min(minY, p.y); maxY = Math.max(maxY, p.y);
  }
  return {
    rankdir,
    x: minX - PAD,
    y: minY - PAD,
    width: maxX - minX + 2 * PAD,
    height: maxY - minY + 2 * PAD,
    pos,
    edges,
  };
}

// A smooth curve through the edge's points (uniform cubic B-spline, as d3's
// curveBasis), ending exactly at the last point so that the arrowhead sits on the node.
function curve(pts: { x: number; y: number }[]): string {
  if (pts.length < 3) return pts.map((p, i) => `${i ? "L" : "M"}${p.x},${p.y}`).join(" ");
  const f = (n: number) => n.toFixed(1);
  let d = `M${f(pts[0].x)},${f(pts[0].y)} L${f((5 * pts[0].x + pts[1].x) / 6)},${f((5 * pts[0].y + pts[1].y) / 6)}`;
  for (let i = 1; i < pts.length - 1; i++) {
    const [a, b, c] = [pts[i - 1], pts[i], pts[i + 1]];
    d += ` C${f((2 * a.x + b.x) / 3)},${f((2 * a.y + b.y) / 3)} ${f((a.x + 2 * b.x) / 3)},${f((a.y + 2 * b.y) / 3)} ${f((a.x + 4 * b.x + c.x) / 6)},${f((a.y + 4 * b.y + c.y) / 6)}`;
  }
  const [a, b] = [pts[pts.length - 2], pts[pts.length - 1]];
  d += ` C${f((2 * a.x + b.x) / 3)},${f((2 * a.y + b.y) / 3)} ${f((a.x + 2 * b.x) / 3)},${f((a.y + 2 * b.y) / 3)} ${f(b.x)},${f(b.y)}`;
  return d;
}

// Everything `id` depends on, directly or indirectly.
function closure(g: SurveyGraph, id: string): Set<string> {
  const out = new Set<string>([id]);
  const stack = [id];
  while (stack.length) {
    const cur = stack.pop()!;
    for (const e of g.edges) if (e.from === cur && !out.has(e.to)) out.add(e.to), stack.push(e.to);
  }
  return out;
}

const clip = (s: string, n: number) => (s.length > n ? s.slice(0, n - 1) + "…" : s);

export default function ProofGraph({ graph }: { graph: SurveyGraph }) {
  const L = useMemo(() => layout(graph), [graph]);
  const [sel, setSel] = useState<string | null>(null);
  // "Fit" scales the whole graph to the page width (down to a legible minimum, then
  // it scrolls); "actual size" draws it at full size and scrolls both ways.
  const [fit, setFit] = useState(true);
  // The details panel sits under the graph, often below the fold: bring it into view.
  const detailsRef = useRef<HTMLDivElement>(null);
  useEffect(() => {
    if (sel) detailsRef.current?.scrollIntoView({ behavior: "smooth", block: "nearest" });
  }, [sel]);
  const reach = useMemo(() => (sel ? closure(graph, sel) : null), [graph, sel]);
  const byId = useMemo(() => new Map(graph.nodes.map((n) => [n.id, n])), [graph]);
  const counts = (["A", "B", "C", "D"] as Status[]).map((s) => [s, graph.nodes.filter((n) => n.status === s).length] as const);
  const node = sel ? byId.get(sel) : undefined;

  return (
    <section className="graph">
      <div className="graph-head">
        <h2>Dependency graph</h2>
        <div className="graph-legend">
          {counts.map(([s, c]) => (
            <span key={s}>
              <span className={`badge ${s.toLowerCase()}`}>{s}</span> {STATUS[s]} ({c})
            </span>
          ))}
        </div>
      </div>
      <p className="hint">
        Arrows go from a statement to the results that use it, so the main results are {L.rankdir === "TB" ? "at the bottom" : "on the right"}. Click a node for its
        evidence and to highlight everything it depends on.{" "}
        <button type="button" className="link" onClick={() => setFit(!fit)}>
          {fit ? "Show at actual size" : "Fit to width"}
        </button>
      </p>
      <div className="graph-scroll">
        <svg
          {...(fit ? { width: "100%", style: { minWidth: Math.min(L.width, 620), height: "auto" } } : { width: L.width, height: L.height })}
          viewBox={`${L.x} ${L.y} ${L.width} ${L.height}`}
          role="img"
          aria-label="Dependency graph of the paper"
        >
          <defs>
            <marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
              <path d="M0,0 L10,5 L0,10 z" fill="var(--muted)" />
            </marker>
          </defs>
          {L.edges.map((e, i) => {
            const on = !reach || (reach.has(e.from) && reach.has(e.to));
            const d = curve(e.points);
            return <path key={i} d={d} fill="none" stroke="var(--muted)" strokeWidth={on && reach ? 1.6 : 1} opacity={on ? 0.75 : 0.15} markerEnd="url(#arrow)" />;
          })}
          {graph.nodes.map((n) => {
            const p = L.pos.get(n.id)!;
            const on = !reach || reach.has(n.id);
            return (
              <g
                key={n.id}
                transform={`translate(${p.x - W / 2},${p.y - H / 2})`}
                opacity={on ? 1 : 0.25}
                className="graph-node"
                onClick={() => setSel(sel === n.id ? null : n.id)}
                tabIndex={0}
                role="button"
                aria-label={`${n.label}: ${STATUS[n.status]}`}
                onKeyDown={(ev) => (ev.key === "Enter" || ev.key === " ") && setSel(sel === n.id ? null : n.id)}
              >
                <title>{n.statement}</title>
                <rect width={W} height={H} rx={7} fill="var(--panel)" stroke={sel === n.id ? "var(--fg)" : "var(--rule)"} strokeWidth={sel === n.id ? 2 : 1} />
                <rect width={6} height={H} rx={3} fill={`var(--class-${n.status.toLowerCase()})`} />
                <text x={14} y={21} className="graph-label">
                  {clip(n.label, 26)}
                </text>
                <text x={14} y={39} className="graph-sub">
                  {n.kind}
                  {n.provedInPaper || n.kind === "cited" ? "" : " · cited"}
                  {n.evidence.some((e) => e.url) ? " · linked" : ""}
                </text>
                <g transform={`translate(${W - 26},8)`}>
                  <rect width={18} height={18} rx={4} fill={`var(--class-${n.status.toLowerCase()})`} />
                  <text x={9} y={13} textAnchor="middle" className="graph-badge">
                    {n.status}
                  </text>
                </g>
              </g>
            );
          })}
        </svg>
      </div>

      <div ref={detailsRef} className="graph-details-slot">
        {node ? (
          <NodeDetails node={node} graph={graph} byId={byId} onSelect={setSel} onClose={() => setSel(null)} />
        ) : (
          <p className="graph-placeholder">Click a node to see its statement and where it is in Lean.</p>
        )}
      </div>
    </section>
  );
}

// "https://github.com/owner/repo/blob/<sha>/Dir/File.lean#L16-L20" -> "owner/repo · File.lean:16–20"
function describeUrl(url: string): string {
  const m = url.match(/^https:\/\/github\.com\/([^/]+\/[^/]+)\/(?:blob|tree)\/[^/]+\/(.+?)(?:#L(\d+)(?:-L(\d+))?)?$/);
  if (m) return `${m[1]} · ${m[2].split("/").pop()}${m[3] ? `:${m[3]}${m[4] ? `–${m[4]}` : ""}` : ""}`;
  const pr = url.match(/^https:\/\/github\.com\/([^/]+\/[^/]+)\/(pull|issues)\/(\d+)/);
  if (pr) return `${pr[1]} #${pr[3]}`;
  try {
    return new URL(url).hostname;
  } catch {
    return url;
  }
}

function NodeDetails({
  node,
  graph,
  byId,
  onSelect,
  onClose,
}: {
  node: GraphNode;
  graph: SurveyGraph;
  byId: Map<string, GraphNode>;
  onSelect: (id: string) => void;
  onClose: () => void;
}) {
  const linked = node.evidence.filter((e) => e.url);
  const unlinked = node.evidence.filter((e) => !e.url);
  const where =
    node.status === "A" ? "Where it is in Mathlib" : node.status === "B" ? "Where it is in Lean" : node.status === "C" ? "Where it is formalized" : "Related Lean code";
  const uses = graph.edges.filter((e) => e.from === node.id).map((e) => byId.get(e.to)!);
  const usedBy = graph.edges.filter((e) => e.to === node.id).map((e) => byId.get(e.from)!);
  const nodeList = (xs: GraphNode[]) =>
    xs.map((x, i) => (
      <span key={x.id}>
        {i > 0 && ", "}
        <button type="button" className="link" onClick={() => onSelect(x.id)}>
          {x.label}
        </button>{" "}
        <span className={`badge ${x.status.toLowerCase()}`}>{x.status}</span>
      </span>
    ));
  return (
    <div className="graph-details">
      <button type="button" className="graph-close" onClick={onClose} aria-label="Close">
        ×
      </button>
      <h3>
        <span className={`badge ${node.status.toLowerCase()}`}>{node.status}</span> {node.label}
      </h3>
      <p className="graph-meta">
        {node.kind} · {node.provedInPaper ? "proved in the paper" : "cited or assumed"} · {STATUS[node.status]}
        {node.statable && <> · statable: {node.statable}</>}
        {node.source && <> · {node.source}</>}
      </p>
      {node.statement && <Markdown>{node.statement}</Markdown>}
      {linked.length > 0 && (
        <>
          <h4>{where}</h4>
          <ul className="graph-evidence">
            {linked.map((e, i) => (
              <li key={i}>
                <a href={e.url} target="_blank" rel="noreferrer">
                  {e.text}
                </a>{" "}
                <span className="graph-where">{describeUrl(e.url!)}</span>
              </li>
            ))}
          </ul>
        </>
      )}
      {(node.status === "A" || node.status === "B") && linked.length === 0 && (
        <p className="graph-note">The report gives no link for this; see the prior-art table below.</p>
      )}
      {node.note && <p className="graph-note">{node.note}</p>}
      {unlinked.length > 0 && (
        <p className="graph-meta">
          In the paper or elsewhere: {unlinked.map((e) => (e.ref && e.ref !== e.text ? `${e.text} (${e.ref})` : e.text)).join("; ")}
        </p>
      )}
      {uses.length > 0 && <p className="graph-meta">Uses: {nodeList(uses)}</p>}
      {usedBy.length > 0 && <p className="graph-meta">Used by: {nodeList(usedBy)}</p>}
    </div>
  );
}
