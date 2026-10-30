/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Data.Nat.Basic

/-!
# Case study

Running example for the guide. Replace this placeholder with the development
once the source paper is fixed: definitions first, then `sorry`-free theorems.

Placeholder only — it exists so that `lake build` exercises the toolchain,
Mathlib pin and module-system setup before any real mathematics is written.

Note the import style: a specific module, never `import Mathlib` (broad imports
are banned in archive content files, and they cost elaboration time). A file
with no imports at all does not even have the numeral instances, which is the
first thing that bites: `(2 : ℕ) + 2 = 4` fails to elaborate without one.

TODO(case-study): state the source (title, DOI/arXiv, section numbers) and the
inventory of statements to formalize, mirroring the checklist in
`guide/sections/03-source-inventory.tex`.
-/

@[expose] public section

/-- Sanity check that the project builds against the pinned Mathlib.

Deliberately a `rfl` proof: if this fails, the failure is about toolchain and
dependency configuration, not about mathematics. -/
theorem caseStudy_toolchain_sanity : (2 : ℕ) + 2 = 4 := rfl
