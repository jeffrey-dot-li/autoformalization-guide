title: Where formalized mathematics lives
summary: Mathlib, Lean Pool, Tau Ceti, Formal Papers, Palomar, Formal Conjectures, open pull requests, and new work from AI labs, and what it takes to depend on each.
order: 2
---
Formalized mathematics in Lean is not in one place, and the places change quickly. A survey that was correct six months ago may now miss half of the relevant work. This page lists where the survey looks and what each source means for a project that wants to use it.

## Mathlib

Mathlib is the main library of mathematics for Lean. It contains a large part of undergraduate mathematics and a substantial part of graduate mathematics, and every addition goes through human review. A result in Mathlib can be used directly. Mathlib changes every day, so a project fixes one version of it, and the survey reports which version it searched.

The names of results in Mathlib are hard to guess. Loogle finds a lemma from the shape of its statement, and LeanSearch finds one from a description in English. The survey agent uses Loogle and then opens the file, because a name that matches can mean something else: in Mathlib, "Teichmüller" refers to roots of unity in the Witt vectors and not to Teichmüller spaces.

## Open pull requests

Much of the newest work is in pull requests to Mathlib that are not yet merged. In an active area this is often the most relevant result of a search, since it shows both what exists and who is working on it. Such code may still change before it is merged.

## Lean Pool

Lean Pool is an archive of independent formalization projects. Automatic checks reject a project with gaps, additional axioms or warnings, so what is there is complete. Each project depends on one version of Mathlib, and a project that uses it should use the same version.

## Tau Ceti

Tau Ceti is a library written by AI contributors from roadmaps written by humans, incubated by the Lean FRO and the Mathlib Initiative. It tracks the newest Mathlib and grows quickly, so a search of it is out of date sooner than a search of Mathlib.

## Formal Papers

Formal Papers, published by Google DeepMind, is a collection of AI-generated formalizations of research papers, one standalone Lean project per paper, together with PaperLib, the library of definitions and theorems they share. The papers are sorted into repositories by year, so the survey looks up a paper by its arXiv identifier before it searches by title. Nobody reviews these formalizations, and a definition or statement can differ from the paper's. Some proofs also rest on *megatheorems*: well-known results that PaperLib states as axioms because proving them would need theory that does not exist yet. Each paper lists the megatheorems it uses, and the survey reports them next to the result. A proof that uses one is complete only once the megatheorem is proved or assumed.

## Palomar

Palomar is a public registry of Lean formalizations, incubated by the Lean FRO. Every entry fixes a repository and a commit whose proofs have been checked by two independent kernels, together with an automated review of whether the formal statement matches its informal description. The registry gives each entry a trust level. It is not a journal, and the review does not read the mathematics as a referee would. Its search covers titles, abstracts, authors and theorem names.

## Formal Conjectures

Formal Conjectures, also from Google DeepMind, is a collection of open problems stated in Lean, together with some problems that have since been solved. It contains statements and no proofs: every theorem in it ends in `sorry`. The survey therefore uses it for one question only, whether a statement can be written down in Lean with what exists, and never counts it as a proof. A conjecture that the paper assumes, such as Lehmer's, is often already stated there, and the statement can be imported as a hypothesis.

## Results from AI labs and other projects

AI labs and individual researchers now publish formal proofs of research results, often as a repository on GitHub with an announcement. These are found by code search and by web search. Their quality varies: some are complete, some contain gaps marked `sorry`, and some state a different theorem from the one in the title. The survey records the Mathlib version and the number of `sorry`s of every such project, and it opens the statement before counting it. Such results get class C, below the core libraries' class B, because nobody maintains them.

## Other proof assistants

A result formalized in Isabelle, Coq or another system cannot be imported into Lean, but its proof has already been made precise, which helps. The survey marks such rows with class D.
