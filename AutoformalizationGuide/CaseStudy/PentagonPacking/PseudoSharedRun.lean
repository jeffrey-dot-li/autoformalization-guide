/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part0
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part1
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part2
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part3
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part4
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part5
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part6
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part7
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoSharedRun.Part8
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PairSearch

/-!
# The field `pseudo_shared`, by `native_decide`

The search `PairGoal.search` succeeds for all pairs of states. It is divided into 1,024 parts of
very different size, and the 9 files in `PseudoSharedRun/` check consecutive ranges of them.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 9 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** This search and those for `pseudo_egressive` and `not_large` together take about 10.4
hours of processor time. The root file of the library does not import this file, so `lake build`
does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the two edges. -/
theorem PairGoal.pseudoShared_checkParts_all (i : ℕ) (hi : i < 2 ^ 10) :
    PairGoal.pseudoShared.checkParts 10 60 i 1 = true := by
  obtain h | h := lt_or_ge i 32
  · exact PairGoal.checkParts_one pseudoSharedRun0 (by omega) (by omega)
  obtain h | h := lt_or_ge i 68
  · exact PairGoal.checkParts_one pseudoSharedRun1 (by omega) (by omega)
  obtain h | h := lt_or_ge i 256
  · exact PairGoal.checkParts_one pseudoSharedRun2 (by omega) (by omega)
  obtain h | h := lt_or_ge i 288
  · exact PairGoal.checkParts_one pseudoSharedRun3 (by omega) (by omega)
  obtain h | h := lt_or_ge i 448
  · exact PairGoal.checkParts_one pseudoSharedRun4 (by omega) (by omega)
  obtain h | h := lt_or_ge i 618
  · exact PairGoal.checkParts_one pseudoSharedRun5 (by omega) (by omega)
  obtain h | h := lt_or_ge i 800
  · exact PairGoal.checkParts_one pseudoSharedRun6 (by omega) (by omega)
  obtain h | h := lt_or_ge i 933
  · exact PairGoal.checkParts_one pseudoSharedRun7 (by omega) (by omega)
  exact PairGoal.checkParts_one pseudoSharedRun8 (by omega) (by omega)

/-- The field `pseudo_shared` of `SeparatedCalculations`, proved with `native_decide`. -/
theorem pseudo_shared_native (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3)
    (hp : IsPseudoDimer T₁ i T₀ j) (c : T₁.OuterContact i) : T₁.len i < 1.8 :=
  pseudo_shared_of_search PairGoal.pseudoShared_checkParts_all T₁ i T₀ j hp c

end PentagonPacking
