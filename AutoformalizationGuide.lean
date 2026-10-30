/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.Basic
public import AutoformalizationGuide.CaseStudy.CubicalSites.Imports
public import AutoformalizationGuide.Pool

/-!
# Autoformalization Guide — formalization companion

Lean sources backing the autoformalization guide in `guide/`. The guide
documents, step by step, how one goes from an informal mathematical source
(paper, book chapter, lecture notes) to a checked Lean development suitable for
an archive like [Lean Pool](https://github.com/LeanPool/lean-pool).

The directory is laid out so that the case study can later be lifted into Lean
Pool with minimal surgery — see `README.md` for the mapping.

## Contents

* `AutoformalizationGuide.CaseStudy.CubicalSites` — the case study proper: the
  cubical sites of Grandis–Mauri, *Cubical sets and their site* (TAC 11(8), 2003),
  moved from `lean-homology` and ported to this project's pins. Aggregate:
  `AutoformalizationGuide.CaseStudy.CubicalSites.Imports`.
* `AutoformalizationGuide.CaseStudy.Basic` — a one-line sanity check that the
  toolchain and dependency pins are wired up (quoted in the guide as the
  smallest possible excerpt).
* `AutoformalizationGuide.Pool` — imports an accepted Lean Pool project, as a
  check that the archive's pins are wired up correctly.

## Pins

This project tracks Lean Pool's own pins (Lean and Mathlib `v4.35.0-rc3`), not
the newest stable Mathlib, because that is the only configuration the archive
tests. See `lakefile.toml` for the reasoning and for what breaks at stable
Mathlib.

## Note on file layout

The module docstring comes *after* the imports on purpose: Lean's module system
rejects any command, including a module docstring, that precedes an `import`.

(Related trap: Lean block comments nest, so mentioning the module-docstring
open marker literally inside a comment opens a nested comment, and the file ends
with an `unterminated comment` error at EOF. Describe it, don't write it.)
-/
