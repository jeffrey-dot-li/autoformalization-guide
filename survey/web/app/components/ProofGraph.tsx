"use client";

import { useEffect, useMemo, useRef, useState } from "react";
import dagre from "@dagrejs/dagre";
import { statability } from "@/lib/graph";
import type { GraphNode, Status, SurveyGraph } from "@/lib/graph";
import Markdown from "./Markdown";

const W = 196;
const H = 52;

const STATUS: Record<Status, string> = {
  A: "In Mathlib",
  B: "In a core library",
  C: "Elsewhere in Lean",
  D: "Other proof assistant",
  E: "Not found",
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

// For each result that is in Lean (A, B or C), the nearest results it depends on that
// are not (D or E). A class describes a result's own statement; this says what the step
// still rests on. The search goes through formalized results and stops at the first
// unformalized one on each path.
const formalized = (s: Status) => s === "A" || s === "B" || s === "C";
function restsOn(g: SurveyGraph, byId: Map<string, GraphNode>): Map<string, GraphNode[]> {
  const deps = new Map<string, string[]>();
  for (const e of g.edges) deps.set(e.from, [...(deps.get(e.from) ?? []), e.to]);
  const out = new Map<string, GraphNode[]>();
  for (const n of g.nodes) {
    if (!formalized(n.status)) continue;
    const seen = new Set<string>([n.id]);
    const found: GraphNode[] = [];
    const stack = [...(deps.get(n.id) ?? [])];
    while (stack.length) {
      const id = stack.pop()!;
      if (seen.has(id)) continue;
      seen.add(id);
      const d = byId.get(id);
      if (!d) continue;
      if (formalized(d.status)) stack.push(...(deps.get(id) ?? []));
      else found.push(d);
    }
    if (found.length) out.set(n.id, found);
  }
  return out;
}

const clip = (s: string, n: number) => (s.length > n ? s.slice(0, n - 1) + "…" : s);

export default function ProofGraph({ graph }: { graph: SurveyGraph }) {
  const L = useMemo(() => layout(graph), [graph]);
  const [sel, setSel] = useState<string | null>(null);
  // Pan and zoom: the graph is drawn inside <g transform="translate(x y) scale(k)">, in
  // the coordinates of the SVG's viewBox, which shows the whole graph when k = 1.
  const svgRef = useRef<SVGSVGElement>(null);
  const [view, setView] = useState({ k: 1, x: 0, y: 0 });
  const reset = () => setView({ k: 1, x: 0, y: 0 });
  // A client (screen) point -> viewBox coordinates, and screen pixels per viewBox unit.
  const toSvg = (cx: number, cy: number) => {
    const m = svgRef.current?.getScreenCTM();
    if (!m) return null;
    const inv = m.inverse();
    return { x: inv.a * cx + inv.c * cy + inv.e, y: inv.b * cx + inv.d * cy + inv.f, px: m.a };
  };
  // Zoom by `factor` keeping the point under (cx, cy) in place.
  const zoomAt = (cx: number, cy: number, factor: number) => {
    const p = toSvg(cx, cy);
    if (!p) return;
    setView((v) => {
      const k = Math.min(8, Math.max(0.5, v.k * factor));
      const f = k / v.k;
      return { k, x: p.x - (p.x - v.x) * f, y: p.y - (p.y - v.y) * f };
    });
  };
  const zoomCenter = (factor: number) => {
    const r = svgRef.current?.getBoundingClientRect();
    if (r) zoomAt(r.left + r.width / 2, r.top + r.height / 2, factor);
  };
  // Ctrl/Cmd + wheel, and trackpad pinch (which arrives as Ctrl + wheel), zoom. A plain
  // wheel scrolls the page as usual. React's wheel handler is passive, hence addEventListener.
  useEffect(() => {
    const svg = svgRef.current;
    if (!svg) return;
    const onWheel = (e: WheelEvent) => {
      if (!e.ctrlKey && !e.metaKey) return;
      e.preventDefault();
      // A mouse wheel sends steps of about 100 (or lines); a trackpad pinch sends many
      // small deltas. About 1.25x per wheel notch, and a smooth pinch.
      const dy = e.deltaMode === 1 ? e.deltaY * 40 : e.deltaY;
      const rate = Math.abs(dy) >= 40 ? 0.002 : 0.01;
      zoomAt(e.clientX, e.clientY, Math.exp(-Math.max(-150, Math.min(150, dy)) * rate));
    };
    svg.addEventListener("wheel", onWheel, { passive: false });
    return () => svg.removeEventListener("wheel", onWheel);
  });
  // Dragging moves the graph; two fingers pinch. A drag of more than a few pixels is
  // not a click, so it does not select the node it started on.
  const pointers = useRef(new Map<number, { x: number; y: number }>());
  const dragged = useRef(false);
  const onPointerDown = (e: React.PointerEvent<SVGSVGElement>) => {
    if (e.pointerType === "mouse" && e.button !== 0) return;
    pointers.current.set(e.pointerId, { x: e.clientX, y: e.clientY });
    dragged.current = false;
  };
  const onPointerMove = (e: React.PointerEvent<SVGSVGElement>) => {
    const ps = pointers.current;
    const prev = ps.get(e.pointerId);
    if (!prev) return;
    const m = svgRef.current?.getScreenCTM();
    if (!m) return;
    if (ps.size === 1) {
      const dx = e.clientX - prev.x;
      const dy = e.clientY - prev.y;
      if (!dragged.current && Math.hypot(dx, dy) < 4) return;
      if (!dragged.current) {
        dragged.current = true;
        svgRef.current?.setPointerCapture(e.pointerId);
        setHover(null);
      }
      ps.set(e.pointerId, { x: e.clientX, y: e.clientY });
      setView((v) => ({ ...v, x: v.x + dx / m.a, y: v.y + dy / m.d }));
    } else if (ps.size === 2) {
      const [a, b] = [...ps.entries()];
      const other = a[0] === e.pointerId ? b[1] : a[1];
      const before = Math.hypot(prev.x - other.x, prev.y - other.y);
      const after = Math.hypot(e.clientX - other.x, e.clientY - other.y);
      ps.set(e.pointerId, { x: e.clientX, y: e.clientY });
      dragged.current = true;
      if (before > 0) zoomAt((e.clientX + other.x) / 2, (e.clientY + other.y) / 2, after / before);
    }
  };
  const onPointerUp = (e: React.PointerEvent<SVGSVGElement>) => {
    pointers.current.delete(e.pointerId);
  };
  const toggle = (id: string) => {
    if (dragged.current) return;
    setSel(sel === id ? null : id);
  };
  // The details panel sits under the graph, often below the fold: bring it into view.
  const detailsRef = useRef<HTMLDivElement>(null);
  useEffect(() => {
    if (sel) detailsRef.current?.scrollIntoView({ behavior: "smooth", block: "nearest" });
  }, [sel]);
  const reach = useMemo(() => (sel ? closure(graph, sel) : null), [graph, sel]);
  const byId = useMemo(() => new Map(graph.nodes.map((n) => [n.id, n])), [graph]);
  const blocked = useMemo(() => restsOn(graph, byId), [graph, byId]);
  const counts = (["A", "B", "C", "D", "E"] as Status[]).map((s) => [s, graph.nodes.filter((n) => n.status === s).length] as const);
  const node = sel ? byId.get(sel) : undefined;
  // Hover card: the node under the pointer and where to draw the card, in pixels from
  // the top left of the graph frame.
  const wrapRef = useRef<HTMLDivElement>(null);
  const [hover, setHover] = useState<{ id: string; x: number; y: number } | null>(null);
  // Mouse only: on a touch screen a tap selects the node and opens the panel instead.
  const track = (id: string) => (ev: React.PointerEvent) => {
    if (ev.pointerType !== "mouse") return;
    const r = wrapRef.current?.getBoundingClientRect();
    if (r) setHover({ id, x: ev.clientX - r.left, y: ev.clientY - r.top });
  };
  const hovered = hover ? byId.get(hover.id) : undefined;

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
          {blocked.size > 0 && (
            <span>
              <span className="badge rests" aria-hidden="true" /> In Lean, but rests on results that are not ({blocked.size})
            </span>
          )}
        </div>
      </div>
      <p className="hint">
        The letters say whether a result&apos;s own statement is already in Lean, not whether everything it depends on is. A
        result with a dashed outline is in Lean but rests on results that are not, so using it still needs those. Each result also says whether its statement can be written in Lean:{" "}
        <em>can be stated today</em>, <em>needs a few definitions first</em>, or <em>needs a whole theory built first</em>. You can
        save work by assuming a cited result only if its statement can be written, so assuming one of the last kind saves little.
      </p>
      <p className="hint">
        Arrows go from a statement to the results that use it, so the main results are {L.rankdir === "TB" ? "at the bottom" : "on the right"}. Hover over a node for a
        summary; click it for its links and to highlight everything it depends on. Drag to
        move the graph; pinch, or hold Ctrl (⌘ on a Mac) and scroll, to zoom.
      </p>
      <div className="graph-frame" ref={wrapRef} onPointerLeave={() => setHover(null)}>
      <div className="graph-tools">
        <button type="button" onClick={() => zoomCenter(1.4)} aria-label="Zoom in" title="Zoom in">+</button>
        <button type="button" onClick={() => zoomCenter(1 / 1.4)} aria-label="Zoom out" title="Zoom out">−</button>
        <button type="button" onClick={reset} disabled={view.k === 1 && view.x === 0 && view.y === 0}>Reset view</button>
      </div>
      <div className="graph-scroll" style={{ aspectRatio: `${L.width} / ${L.height}` }}>
        <svg
          ref={svgRef}
          width="100%"
          height="100%"
          viewBox={`${L.x} ${L.y} ${L.width} ${L.height}`}
          role="img"
          aria-label="Dependency graph of the paper"
          className={dragged.current && pointers.current.size > 0 ? "dragging" : undefined}
          onPointerDown={onPointerDown}
          onPointerMove={onPointerMove}
          onPointerUp={onPointerUp}
          onPointerCancel={onPointerUp}
        >
          <defs>
            <marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
              <path d="M0,0 L10,5 L0,10 z" fill="var(--muted)" />
            </marker>
          </defs>
          <g transform={`translate(${view.x} ${view.y}) scale(${view.k})`}>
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
                onClick={() => toggle(n.id)}
                tabIndex={0}
                role="button"
                aria-label={`${n.label}: ${STATUS[n.status]}`}
                onKeyDown={(ev) => (ev.key === "Enter" || ev.key === " ") && setSel(sel === n.id ? null : n.id)}
                onPointerEnter={track(n.id)}
                onPointerMove={track(n.id)}
                onPointerLeave={() => setHover(null)}
              >
                <rect
                  width={W}
                  height={H}
                  rx={7}
                  fill="var(--panel)"
                  stroke={sel === n.id ? "var(--fg)" : blocked.has(n.id) ? "var(--muted)" : "var(--rule)"}
                  strokeWidth={sel === n.id ? 2 : blocked.has(n.id) ? 1.5 : 1}
                  strokeDasharray={blocked.has(n.id) ? "5 3" : undefined}
                />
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
          </g>
        </svg>
      </div>
      {hovered && hover && <HoverCard node={hovered} restsOn={blocked.get(hovered.id)} x={hover.x} y={hover.y} frame={wrapRef.current} />}
      </div>

      <div ref={detailsRef} className="graph-details-slot">
        {node ? (
          <NodeDetails node={node} graph={graph} byId={byId} restsOn={blocked.get(node.id)} onSelect={setSel} onClose={() => setSel(null)} />
        ) : (
          <p className="graph-placeholder">Click a node to see its statement and where it is in Lean.</p>
        )}
      </div>
    </section>
  );
}

// A summary of a node next to the pointer: what it says, its class, where it is.
function HoverCard({ node, restsOn, x, y, frame }: { node: GraphNode; restsOn?: GraphNode[]; x: number; y: number; frame: HTMLDivElement | null }) {
  const width = 340;
  const fw = frame?.clientWidth ?? 800;
  const fh = frame?.clientHeight ?? 600;
  // Right of the pointer if there is room, else left; below it in the upper half of the
  // frame, else above.
  const left = x + 16 + width < fw ? x + 16 : Math.max(4, x - 16 - width);
  const style: React.CSSProperties = y < fh / 2 ? { left, top: y + 16, width } : { left, bottom: fh - y + 16, width };
  const linked = node.evidence.filter((e) => e.url);
  return (
    <div className="graph-hover" style={style} role="tooltip">
      <div className="graph-hover-head">
        <span className={`badge ${node.status.toLowerCase()}`}>{node.status}</span> <strong>{node.label}</strong>
      </div>
      <div className="graph-meta">
        {STATUS[node.status]} · {node.kind}
        {node.provedInPaper ? " · proved in the paper" : " · cited or assumed"}
      </div>
      {node.statable && <div className="graph-meta">{statability(node.statable)}</div>}
      {restsOn && <div className="graph-meta graph-rests">Rests on {restsOn.length === 1 ? "a result" : `${restsOn.length} results`} not in Lean: {restsOn.map((x) => x.label).join(", ")}</div>}
      {node.statement && (
        <div className="prose">
          <Markdown>{clip(node.statement, 400)}</Markdown>
        </div>
      )}
      {linked.length > 0 && (
        <ul className="graph-evidence">
          {linked.slice(0, 3).map((e, i) => (
            <li key={i}>{describeUrl(e.url!)}</li>
          ))}
          {linked.length > 3 && <li>and {linked.length - 3} more</li>}
        </ul>
      )}
      {node.note && <p className="graph-note">{clip(node.note, 240)}</p>}
      <p className="graph-hover-foot">Click for the links and dependencies.</p>
    </div>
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
  restsOn,
  onSelect,
  onClose,
}: {
  node: GraphNode;
  graph: SurveyGraph;
  byId: Map<string, GraphNode>;
  restsOn?: GraphNode[];
  onSelect: (id: string) => void;
  onClose: () => void;
}) {
  const linked = node.evidence.filter((e) => e.url);
  const unlinked = node.evidence.filter((e) => !e.url);
  const where =
    node.status === "A"
      ? "Where it is in Mathlib"
      : node.status === "B" || node.status === "C"
        ? "Where it is in Lean"
        : node.status === "D"
          ? "Where it is formalized"
          : "Related Lean code";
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
        {node.source && <> · {node.source}</>}
      </p>
      {node.statable && <p className="graph-meta">Statement: {statability(node.statable).toLowerCase()}</p>}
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
      {(node.status === "A" || node.status === "B" || node.status === "C") && linked.length === 0 && (
        <p className="graph-note">The report gives no link for this; see the prior-art table below.</p>
      )}
      {restsOn && (
        <p className="graph-meta graph-rests">
          This statement is in Lean, but in the paper it rests on {restsOn.length === 1 ? "a result" : "results"} that {restsOn.length === 1 ? "is" : "are"} not:{" "}
          {nodeList(restsOn)}. Using it for the paper still needs {restsOn.length === 1 ? "that result" : "those"}.
        </p>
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
