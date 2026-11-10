/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.CubicalSites.AbsoluteLimits
public import AutoformalizationGuide.CaseStudy.CubicalSites.CubicalSite
public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedCanonicalForm
public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedCanonicalFormCounterexample
public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedMinimalCanonicalForm
public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedSite
public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedWeakCanonicalForm
public import AutoformalizationGuide.CaseStudy.CubicalSites.GeneralizedReedyCategory
public import AutoformalizationGuide.CaseStudy.CubicalSites.GeneratedSite
public import AutoformalizationGuide.CaseStudy.CubicalSites.IntermediateSite
public import AutoformalizationGuide.CaseStudy.CubicalSites.StrictConnectionWord
public import AutoformalizationGuide.CaseStudy.CubicalSites.WideSubcategory

/-!
# Cubical sites — project aggregate

Publicly imports every source module of the Grandis–Mauri cubical-sites
formalization, exactly once and in sorted order.

This mirrors the file Lean Pool generates per project (`LeanPool/<Project>/Imports.lean`)
via `lake exe mk_all --module`, so that lifting this directory into the pool is a
move rather than a restructure. Keep it import-only: declarations belong in the
source modules.

(Ordering note: imports must come immediately after `module`. A docstring placed
before them is rejected with `invalid 'import' command, it must be used in the
beginning of the file` — a docstring is an ordinary command in module mode.)
-/
