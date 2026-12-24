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
   numbers from the source. Printed numbers ("Theorem 2.9") are not in the source: take
   them from the PDF or from `https://arxiv.org/html/<id>`, and never work them out or
   guess. If you cannot look one up, use the label alone.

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
2. **Lean Pool**: accepted projects (`LeanPool/projects/*.yaml`) and the
   repositories proposed for it, which are issues of `LeanPool/lean-pool` on GitHub.
3. **Tau Ceti** repositories.
4. **Formal Papers** (Google DeepMind): PaperLib, the shared library
   (`google-deepmind/formal-papers`), and the formalized papers themselves, one
   repository per period (`google-deepmind/formal-papers-2024`, ...), each work under
   `arxiv/<id>/` or `{journals,books,other}/<slug>/` with a `formalization.yaml`. Look
   up the paper's own arXiv id there first. These formalizations are AI-generated and
   unreviewed. Some rest on **megatheorems**: well-known results stated as axioms
   (`@[megatheorem]`). A work's `formalization.yaml` lists them under `status.axioms`.
5. **Palomar** (palomar-registry.org), the Lean FRO's registry of machine-checked
   formalizations, searchable through
   `https://data.palomar-registry.org/api/v1/results?q=<words>` (title, abstract,
   authors, theorem names). Each entry pins a repository and commit and has a trust
   level.
6. **Formal Conjectures** (`google-deepmind/formal-conjectures`): Lean statements of
   open problems, and of some solved ones, tagged `@[category research open]` or
   `@[category research solved]`. **It contains no proofs**: every statement ends in
   `sorry`, including the solved ones. Use it only as evidence that a statement can be
   written in Lean (step 5), never as evidence that anything is proved.
7. **Open and recently merged Mathlib pull requests** and issues
   (`gh search prs --repo leanprover-community/mathlib4 "<concept>"`). Work in
   progress is often the most relevant result in an active area.
8. **Lean Zulip** and GitHub code search for `<concept> Lean 4`.
9. **Announcements by AI labs** and other recent formalization projects.
10. Another formalization of the paper itself, or of its main theorem. This is the
   most important find, so search for it by title, by author names, and by the main
   theorem's name, in Formal Papers and Palomar above and on GitHub.

For every candidate found outside Mathlib, record the Lean and Mathlib versions it
pins and whether it has `sorry`s. A result that does not build against current Mathlib
is a lead and not a dependency.

### 4. Classify each row

- **A**: in Mathlib (cite the declaration).
- **B**: in one of the core libraries outside Mathlib: Tau Ceti, Lean Pool, Formal
  Papers (PaperLib or a formalized paper) or an entry registered in Palomar (cite the
  repository, the file, its Mathlib pin and its `sorry` count). A result that depends on
  a Formal Papers megatheorem is B only if the megatheorem is itself the cited result or
  is assumed anyway; otherwise name the megatheorem in the note, since the proof is not
  complete without it.
- **C**: elsewhere in Lean: any other repository on GitHub, or an open Mathlib pull
  request (cite the repository or pull request, the file, its Mathlib pin and its
  `sorry` count). These are unreviewed and often unmaintained.
- **D**: in another proof assistant only.
- **E**: not found.

The evidence for A, B or C must prove the row's own statement: the same objects and
the same formula, or a generalization that specializes to it. A result about a
different object, or with a different formula, is a lead and not evidence, however
close it looks (a stationary mean for another queue does not prove this queue's mean).
Mention it in the note, and classify the row by what does prove it. Before citing a
specialized library for a step that is a general calculation (a series sum, an
inequality, an algebraic identity), look for the general lemma in Mathlib: if it is
there, the row is A.

The class describes the row's own statement, not what it rests on. A row can be A while
a result it depends on is E. When that happens, say so in the row's note ("in the paper
this rests on <label>, which is E"), so that the reader does not take the step as done.

A result in several places gets the best class, and the evidence lists the others.
A statement in Formal Conjectures never raises the class, since it has no proof: a row
found only there is E, with the Formal Conjectures statement cited under step 5.

### 5. Whether the statements can be written in Lean

For every row that is cited or that the researcher might want to assume, answer the
question: *can the statement be written down in Lean using what exists?* Three cases:

- **Can be stated today**: every object in the statement exists in Mathlib (for example a
  statement about the Mahler measure of integer polynomials). A statement already
  written in Formal Conjectures settles this case: cite it, and check that it is the
  paper's statement and not a variant.
- **Needs a few definitions first**: the objects are definable with moderate work
  (category-theoretic notions usually are). Estimate the cost of the definitions.
- **Needs a whole theory built first**: the statement is about objects that Mathlib lacks
  and whose definition is itself a large project (for example the Thurston norm or
  Teichmüller spaces). Assuming such a result as a hypothesis does not avoid the cost,
  and an abstract interface only proves a lemma about the interface. Say so.

This is about writing the statement, not proving it, and is separate from the class: a
result can be E (not found) and still be one that can be stated today. Use these three
phrases in the report, and no others.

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

### 7. Starting points for whoever formalizes it

The survey is often handed to another agent, usually a stronger one, that does the
formalization. Write down what you learned that it would otherwise have to find out
again: where to start, possible shortcuts, and which of your own claims are least
certain. Offer these as leads. The reader is free to take another route, so do not write
step-by-step instructions, and do not present an idea that you have not checked as a fact.

### 8. Verify before reporting

Re-open every cited path, line number, URL and pull request. Remove a claim that does
not check out, or mark it "unverified". Do this yourself; do not rely on the claim
having been checked earlier. For every row classed A, B or C, read the cited
declaration's statement next to the row's statement and check that it proves that
statement and not a neighbouring one. If it does not, lower the class.

## What the researcher decides

End the report with the decisions that only the researcher can make: which results are
in scope, whether cited theorems are assumed or formalized, which conventions to use
where the paper is ambiguous. For each, say what it changes in the estimate.
