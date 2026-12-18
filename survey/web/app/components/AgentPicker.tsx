"use client";

import { useState } from "react";

const AGENTS = [
  { id: "claude", label: "Claude Code" },
  { id: "codex", label: "Codex" },
  { id: "antigravity", label: "Antigravity" },
] as const;

// Shows only the parts for one agent: elements with data-agent-for="codex" and so on
// (see .agent-page in globals.css).
export default function AgentPicker({ children }: { children: React.ReactNode }) {
  const [agent, setAgent] = useState<(typeof AGENTS)[number]["id"]>("claude");
  return (
    <div className="agent-page" data-agent={agent}>
      <div className="picker" role="group" aria-label="Your agent">
        <span>Your agent:</span>
        {AGENTS.map((a) => (
          <button key={a.id} type="button" aria-pressed={agent === a.id} onClick={() => setAgent(a.id)}>
            {a.label}
          </button>
        ))}
      </div>
      {children}
    </div>
  );
}
