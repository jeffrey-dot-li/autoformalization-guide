"use client";

import { useEffect, useState } from "react";

const SYSTEMS = [
  { id: "windows", label: "Windows" },
  { id: "mac", label: "macOS" },
  { id: "linux", label: "Linux" },
] as const;
type Os = (typeof SYSTEMS)[number]["id"];

// Shows only the parts of the page for one system: elements with data-for="mac" and so
// on (see .os-page in globals.css). It starts from the visitor's own system; until then,
// and without JavaScript, all parts show.
export default function OsPicker({ children }: { children: React.ReactNode }) {
  const [os, setOs] = useState<Os | "all">("all");
  useEffect(() => {
    const ua = navigator.userAgent;
    setOs(/Mac|iPhone|iPad/.test(ua) ? "mac" : /Linux|X11|CrOS/.test(ua) && !/Android/.test(ua) ? "linux" : "windows");
  }, []);
  return (
    <div className="os-page" data-os={os}>
      <div className="picker os-picker" role="group" aria-label="Your computer">
        <span>Your computer:</span>
        {SYSTEMS.map((s) => (
          <button key={s.id} type="button" aria-pressed={os === s.id} onClick={() => setOs(s.id)}>
            {s.label}
          </button>
        ))}
      </div>
      {children}
    </div>
  );
}
