---
name: formalization-survey
description: Estimate how hard it would be to formalize a paper, theorem or result in Lean 4 with Mathlib, by surveying existing formalized prior art. Read-only survey; writes no Lean.
---

# Formalization survey

Input: a paper (arXiv ID, URL, DOI, or title), a theorem statement, or a pasted abstract.
Output: a report in the format of `report-template.md`, with evidence for every claim.

This skill writes no Lean and changes no files in the project. Its job is to say what
already exists, what does not, and what the remaining work looks like. It is not a
proof attempt and it does not decide scope. Scope decisions (which results to
formalize, which cited results to assume) belong to the researcher, and the report
should present them as decisions with their consequences.

## Rules that apply to every step

1. **Every claim has evidence**: a file path with a line number, a URL, or a pull
   request number. Without evidence, write "not found" and list where you looked.
2. **Check, do not recall.** Do not state that a Mathlib declaration exists from
   memory. Search for it, open the file, and cite the line.
3. **Log failed and truncated searches.** A rate limit, a timeout or an unreachable
   page is recorded in the search log. "Nothing found" and "the search did not
   finish" are different results, and the reader needs to be able to tell them apart.
4. **Beware of false friends.** A name that matches (for example `dilatations`,
   `Veech`, `Teichmüller`) often refers to a different concept. Open the declaration
   and compare its statement with the paper's before counting it.
5. **Prefer the TeX source** (`https://arxiv.org/e-print/<id>`) over the PDF or HTML
   when they disagree, and say which source you used. Cite theorem labels and line
   numbers from the source.

## Procedure

### 1. Read the paper

Identify the paper and report the arXiv ID and the full author list from the source,
not from the request. List the main results in one sentence each.

### 2. Inventory

Make a table with one row per numbered definition, lemma, proposition and theorem that
the main results depend on: label, one-sentence statement, dependencies, and whether
the paper proves the statement or cites it. **Cited results are rows.** Each of them
has to be found in a library, formalized, or assumed.

### 3. Search for prior art

Search in this order and record each place in the search log.

1. **Mathlib** (local checkout or index). Search for the concept names and their
   synonyms. Open each hit.
2. **Lean Pool**: accepted projects (`LeanPool/projects/*.yaml`) and the candidate
   list (`candidates/decisions.jsonl` at the repository root).
3. **Tau Ceti** repositories.
4. **Open and recently merged Mathlib pull requests** and issues
   (`gh search prs --repo leanprover-community/mathlib4 "<concept>"`). Work in
   progress is often the most relevant result in an active area.
5. **Lean Zulip** and GitHub code search for `<concept> Lean 4`.
6. **Announcements by AI labs** and other recent formalization projects.
7. Another formalization of the paper itself, or of its main theorem. This is the
   most important find, so search for it by title, by author names, and by the main
   theorem's name.

For every candidate found outside Mathlib, record the Lean and Mathlib versions it
pins and whether it has `sorry`s. A result that does not build against current Mathlib
is a lead and not a dependency.

### 4. Classify each row

- **A**: in Mathlib (cite the declaration).
- **B**: elsewhere in Lean (cite the repository, the file, its Mathlib pin and its
  `sorry` count).
- **C**: in another proof assistant only.
- **D**: not found.

### 5. Definability of the statements

For every row that is cited or that the researcher might want to assume, answer the
question: *can the statement be written down in Lean using what exists?* Three cases:

- **Statable now**: every object in the statement exists in Mathlib (for example a
  statement about the Mahler measure of integer polynomials).
- **Statable after definitions**: the objects are definable with moderate work
  (category-theoretic notions usually are). Estimate the cost of the definitions.
- **Not statable without a theory**: the statement is about objects that Mathlib lacks
  and whose definition is itself a large project (for example the Thurston norm or
  Teichmüller spaces). Assuming such a result as a hypothesis does not avoid the cost,
  and an abstract interface only proves a lemma about the interface. Say so.

### 6. Estimate

Give a range for Lean lines, files and calendar days for a researcher working with an
AI coding agent. Split the estimate by scope (for example "conditional core" and
"full paper") when the paper has parts of very different difficulty. State which rows
drive the estimate and which are risky. Say whether the main proof is mostly
combinatorial and algebraic, or relies on geometry or analysis that Mathlib lacks.

Reference point, a single data point: formalizing Grandis–Mauri, *Cubical sets and
their site*, produced about 7,300 lines in 13 files over 12 days with about $40 of
agent usage at list prices, of which about 5,100 lines came from an earlier project
whose cost is not included. Do not scale linearly from this number without saying so.
Give a confidence level and say what would change it.

### 7. Verify before reporting

Re-open every cited path, line number, URL and pull request. Remove a claim that does
not check out, or mark it "unverified". Do this yourself; do not rely on the claim
having been checked earlier.

## What the researcher decides

End the report with the decisions that only the researcher can make: which results are
in scope, whether cited theorems are assumed or formalized, which conventions to use
where the paper is ambiguous. For each, say what it changes in the estimate.
