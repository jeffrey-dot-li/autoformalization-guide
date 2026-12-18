import type { Metadata } from "next";
import Link from "next/link";
import "katex/dist/katex.min.css";
import "./globals.css";

export const metadata: Metadata = {
  title: "Formalization survey",
  description:
    "How much of a paper is already formalized in Lean? An agent searches Mathlib, Lean Pool, Tau Ceti, Formal Papers, Palomar and open pull requests and reports what exists and what is left.",
};

export default function RootLayout({ children }: { children: React.ReactNode }) {
  return (
    <html lang="en">
      <body>
        <header className="site">
          <Link href="/" className="brand">
            Formalization survey
          </Link>
          <nav>
            <Link href="/">Survey a paper</Link>
            <Link href="/examples">Examples</Link>
            <Link href="/guide">Guide</Link>
            <Link href="/start">Install</Link>
          </nav>
        </header>
        <main>{children}</main>
        <footer className="site">
          Reports are written by an AI agent and can be wrong. Every claim in a report
          cites a file, a line or a link; check the ones you rely on.
          <p className="credit">Built by Jeffrey Li and Chris Kapulkin.</p>
        </footer>
      </body>
    </html>
  );
}
