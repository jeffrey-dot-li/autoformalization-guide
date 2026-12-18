import Link from "next/link";
import { list } from "@/lib/content";

export default function GuideIndex() {
  return (
    <div className="prose">
      <h1>Formalizing a paper with an AI agent</h1>
      <p>
        Short pages for a mathematician who has not used Lean. They follow one finished
        formalization, of Grandis and Mauri&apos;s <em>Cubical sets and their site</em>, and say what
        worked and what did not. The full text is also available as a{" "}
        <a href="/guide.pdf">PDF</a>.
      </p>
      <p>
        Nothing installed yet? <Link href="/start">Start from nothing</Link> sets up Lean and an agent on Windows, macOS or
        Linux.
      </p>
      <ol className="links">
        {list("guide").map((g) => (
          <li key={g.slug}>
            <Link href={`/guide/${g.slug}`}>{g.title}</Link>
            <span className="sub">{g.summary}</span>
          </li>
        ))}
      </ol>
    </div>
  );
}
