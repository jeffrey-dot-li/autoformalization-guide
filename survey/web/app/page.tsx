import Link from "next/link";
import SurveyForm from "./components/SurveyForm";
import { list } from "@/lib/content";
import { provider } from "@/lib/agent";
import { publicLevels } from "@/lib/models";

export const dynamic = "force-dynamic";

export default async function Home() {
  const levels = publicLevels();
  const guide = list("guide");
  const examples = list("examples");
  return (
    <>
      <section className="hero">
        <h1>How much of your paper is already formalized?</h1>
        <p>
          Paste an arXiv link or a theorem, or upload the PDF or TeX source. An agent reads the source, searches Mathlib,
          Lean Pool, Tau Ceti, Formal Papers, the Palomar registry and open Mathlib pull
          requests, and tells you what exists in
          Lean, what does not, and roughly how much work the rest would be. No account,
          nothing to install.
        </p>
      </section>

      <SurveyForm needsCode={Boolean(process.env.ACCESS_CODE)} demo={provider() === "demo"} levels={levels} />

      <section className="home">
        <div className="cards">
          <div className="card">
            <h3>What is already there</h3>
            <p>Each definition, lemma and cited result of the paper, matched to a Lean declaration with a link to the line, or marked as missing.</p>
          </div>
          <div className="card">
            <h3>Whether it can even be stated</h3>
            <p>Some hypotheses are about objects Lean does not have yet. The report says which, because assuming them does not avoid building them.</p>
          </div>
          <div className="card">
            <h3>A rough estimate</h3>
            <p>Lines of Lean and days of work with an AI agent, split by scope, with the decisions that would change the number.</p>
          </div>
        </div>

        <h2>Reading the prior-art table</h2>
        <p>Every row of the paper gets one of five classes.</p>
        <div className="classes">
          <div><span className="badge a">A</span><span>In Mathlib, with the declaration and its line.</span></div>
          <div><span className="badge b">B</span><span>In a core library outside Mathlib (Tau Ceti, Lean Pool, Formal Papers, Palomar), with its Mathlib version and any gaps: <code>sorry</code>s or results assumed as axioms.</span></div>
          <div><span className="badge c">C</span><span>Elsewhere in Lean: another project on GitHub or an open Mathlib pull request, unreviewed, with the same details.</span></div>
          <div><span className="badge d">D</span><span>Only in another proof assistant.</span></div>
          <div><span className="badge e">E</span><span>Not found, with the list of places searched.</span></div>
        </div>
        <p>
          An <span className="badge e">E</span> is only as good as the search behind it, so every report ends with
          a search log that says which searches finished. <Link href="/guide/reading-a-survey">More on reading a report</Link>.
        </p>

        {examples.length > 0 && (
          <>
            <h2>Example reports</h2>
            <ul className="links">
              {examples.map((e) => (
                <li key={e.slug}>
                  <Link href={`/examples/${e.slug}`}>{e.title}</Link>
                  <span className="sub">{e.summary}</span>
                </li>
              ))}
            </ul>
          </>
        )}

        <h2>Formalizing it yourself</h2>
        <p>
          The survey is the first step. If you have never used Lean,{" "}
          <Link href="/start">start from nothing</Link>: it takes a new computer to an agent working on
          your paper in about half an hour. The guide then describes a workflow for turning a paper
          into checked Lean, with a worked case study.
        </p>
        <ul className="links">
          {guide.map((g) => (
            <li key={g.slug}>
              <Link href={`/guide/${g.slug}`}>{g.title}</Link>
              <span className="sub">{g.summary}</span>
            </li>
          ))}
        </ul>

        <h2>Limits</h2>
        <p>
          The estimate of effort rests on very few finished formalizations and should be read as an
          order of magnitude. The agent can miss prior art that is not on GitHub or is named
          differently, and it can misread a paper. Every claim in a report comes with a link, so that
          you can check it.
        </p>
      </section>
    </>
  );
}
