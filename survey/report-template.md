# Formalization survey: <paper title>

Source: <arXiv ID, authors from the source>. Text used: <TeX source | PDF | HTML>.
Date of survey: <date>. Mathlib version surveyed: <tag and commit>.

## 1. What the paper proves

One sentence per main result, with the TeX label and line number.

## 2. Verdict

Three sentences at most: how much exists, what is missing, and the estimate for each
scope. Written last, and it must agree with the sections below.

## 3. Prior-art table

| Label (file:line) | Statement | Depends on | Proved or cited | Class (A–E) | Can it be stated in Lean? | Evidence |
| --- | --- | --- | --- | --- | --- | --- |

Can it be stated in Lean: *can be stated today*, *needs a few definitions first* (with a
cost), or *needs a whole theory built first*. This is about the statement, not the proof.

## 4. Estimate

| Scope | Lean lines | Files | Days | Agent cost | Confidence |
| --- | --- | --- | --- | --- | --- |

Rows that drive the estimate. Risky rows. The reference point and how far the paper is
from it.

## 5. Decisions for the researcher

Each decision with what it changes in the estimate.

## 6. Starting points for the formalization

Half a page at most, for the person or agent who will do the work. These are leads and
not a plan to follow: they may find a better route.

- **Where to start**: the few definitions or lemmas that everything else waits for.
- **Possible shortcuts**: a different proof, a more general statement, or an existing
  library development that would avoid part of the paper's argument. Cite what was
  found; mark an idea that was not checked as "unchecked".
- **Least certain**: the claims of this report most likely to be wrong, and what would
  settle each (a search that did not finish, a declaration whose hypotheses were not
  compared, a step of the paper that was not read closely).
- **Gaps in the paper**: steps that the paper skips or that looked wrong, with line
  numbers.

## 7. Search log

Every place searched, the query, the result, and whether the search finished.
Truncated or failed searches are marked as such.

## 8. Verification

Which cited paths, lines, URLs and pull requests were re-opened, and which claims were
removed or marked unverified.

## Dependency graph (machine-readable, at the very end)

End the report with the rows of the prior-art table as a graph, in a fenced block
whose language is `survey-graph`, holding one JSON object. The web page draws it; it is
not shown as text. Every row of the table is a node, and an edge goes from a statement
to each statement that it uses ("Depends on"). The main results have no incoming
edges. Use the same classes and evidence as the table, and do not add claims that the
table does not make.

```survey-graph
{
  "nodes": [
    {
      "id": "T:lonely-leaves",
      "label": "Thm 1.2 (lonely leaves)",
      "kind": "theorem",
      "statement": "One sentence, as in the table; LaTeX between $...$ is allowed.",
      "status": "E",
      "proved_in_paper": true,
      "statable": "needs a theory",
      "source": "main.tex:174",
      "evidence": [
        { "text": "Polynomial.mahlerMeasure", "ref": "mathlib/Mathlib/Analysis/Polynomial/MahlerMeasure.lean:81" },
        { "text": "Mathlib PR #33336", "ref": "https://github.com/leanprover-community/mathlib4/pull/33336" }
      ],
      "note": "Optional: what is missing, or why a match is a false friend."
    }
  ],
  "edges": [ { "from": "T:lonely-leaves", "to": "P:constant-subsequences" } ]
}
```

`kind` is one of theorem, proposition, lemma, corollary, definition, conjecture,
cited. `status` is A, B, C, D or E (the classes of step 4 of the skill). `statable` is "now" (can
be stated today), "after definitions" (needs a few definitions first) or "needs a theory"
(needs a whole theory built first); write exactly one of these three values. An evidence `ref` is a URL or a path in a local checkout with its line.
