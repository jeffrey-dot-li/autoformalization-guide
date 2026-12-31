/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part0
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part1
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part2
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part3
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part4
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part5
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part6
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part7
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part8
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part9
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NotLargeRun.Part10
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PairSearch

/-!
# The field `not_large`, by `native_decide`

The search `PairGoal.search` succeeds for all pairs of states. It is divided into 1,024 parts of
very different size, and the 11 files in `NotLargeRun/` check consecutive ranges of them.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 11 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** This search and those for `pseudo_shared` and `pseudo_egressive` together take about 10.4
hours of processor time. The root file of the library does not import this file, so `lake build`
does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the two edges. -/
theorem PairGoal.notLargeAngle_checkParts_all (i : ℕ) (hi : i < 2 ^ 10) :
    PairGoal.notLargeAngle.checkParts 10 60 i 1 = true := by
  obtain h | h := lt_or_ge i 1
  · exact PairGoal.checkParts_one notLargeAngleRun0 (by omega) (by omega)
  obtain h | h := lt_or_ge i 101
  · exact PairGoal.checkParts_one notLargeAngleRun1 (by omega) (by omega)
  obtain h | h := lt_or_ge i 256
  · exact PairGoal.checkParts_one notLargeAngleRun2 (by omega) (by omega)
  obtain h | h := lt_or_ge i 293
  · exact PairGoal.checkParts_one notLargeAngleRun3 (by omega) (by omega)
  obtain h | h := lt_or_ge i 384
  · exact PairGoal.checkParts_one notLargeAngleRun4 (by omega) (by omega)
  obtain h | h := lt_or_ge i 512
  · exact PairGoal.checkParts_one notLargeAngleRun5 (by omega) (by omega)
  obtain h | h := lt_or_ge i 602
  · exact PairGoal.checkParts_one notLargeAngleRun6 (by omega) (by omega)
  obtain h | h := lt_or_ge i 772
  · exact PairGoal.checkParts_one notLargeAngleRun7 (by omega) (by omega)
  obtain h | h := lt_or_ge i 896
  · exact PairGoal.checkParts_one notLargeAngleRun8 (by omega) (by omega)
  obtain h | h := lt_or_ge i 1012
  · exact PairGoal.checkParts_one notLargeAngleRun9 (by omega) (by omega)
  exact PairGoal.checkParts_one notLargeAngleRun10 (by omega) (by omega)

/-- The field `not_large` of `SeparatedCalculations`, proved with `native_decide`. -/
theorem not_large_native (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j k : Fin 3)
    (o₀ : ¬ T₀.IsObtuse) (o₁ : ¬ T₁.IsObtuse) (h1 : T₁.Attaches i T₀ j) (ha : T₁.area ≤ acrit)
    (hk : k ≠ j) (hlen : 1.8 ≤ T₀.len k) (hl : ¬ T₀.Large k) (c : T₁.OuterContact i) :
    2 * acrit + epsM < T₁.area + T₀.area :=
  not_large_of_search PairGoal.notLargeAngle_checkParts_all T₁ i T₀ j k o₀ o₁ h1 ha hk hlen hl c

end PentagonPacking
