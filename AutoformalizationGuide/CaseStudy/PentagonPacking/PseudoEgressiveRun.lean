/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part0
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part1
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part2
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part3
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part4
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part5
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part6
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoEgressiveRun.Part7
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PairSearch

/-!
# The field `pseudo_egressive`, by `native_decide`

The search `PairGoal.search` succeeds for all pairs of states. It is divided into 1,024 parts of
very different size, and the 8 files in `PseudoEgressiveRun/` check consecutive ranges of them.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 8 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** This search and those for `pseudo_shared` and `not_large` together take about 10.4 hours
of processor time. The file `Part5.lean` alone takes 86 minutes. The root file of the library does
not import this file, so `lake build` does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the two edges. -/
theorem PairGoal.pseudoEgressive_checkParts_all (i : ℕ) (hi : i < 2 ^ 10) :
    PairGoal.pseudoEgressive.checkParts 10 60 i 1 = true := by
  obtain h | h := lt_or_ge i 32
  · exact PairGoal.checkParts_one pseudoEgressiveRun0 (by omega) (by omega)
  obtain h | h := lt_or_ge i 33
  · exact PairGoal.checkParts_one pseudoEgressiveRun1 (by omega) (by omega)
  obtain h | h := lt_or_ge i 289
  · exact PairGoal.checkParts_one pseudoEgressiveRun2 (by omega) (by omega)
  obtain h | h := lt_or_ge i 613
  · exact PairGoal.checkParts_one pseudoEgressiveRun3 (by omega) (by omega)
  obtain h | h := lt_or_ge i 618
  · exact PairGoal.checkParts_one pseudoEgressiveRun4 (by omega) (by omega)
  obtain h | h := lt_or_ge i 619
  · exact PairGoal.checkParts_one pseudoEgressiveRun5 (by omega) (by omega)
  obtain h | h := lt_or_ge i 874
  · exact PairGoal.checkParts_one pseudoEgressiveRun6 (by omega) (by omega)
  exact PairGoal.checkParts_one pseudoEgressiveRun7 (by omega) (by omega)

/-- The field `pseudo_egressive` of `SeparatedCalculations`, proved with `native_decide`. -/
theorem pseudo_egressive_native (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3)
    (hp : IsPseudoDimer T₁ i T₀ j) (c : T₁.OuterContact i) : ∃ k, 1.8 < T₀.len k :=
  pseudo_egressive_of_search PairGoal.pseudoEgressive_checkParts_all T₁ i T₀ j hp c

end PentagonPacking
