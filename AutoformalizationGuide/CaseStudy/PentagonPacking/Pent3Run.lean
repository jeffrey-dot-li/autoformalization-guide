/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part0
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part1
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part2
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part3
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part4
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part5
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part6
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent3Run.Part7
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentSearch

/-!
# The field `pent3`, by `native_decide`

The search `HingeGoal.search` succeeds for all pairs of states. It is divided into 1,024 parts of
very different size, and the 8 files in `Pent3Run/` check consecutive ranges of them. Each file
computes the bounds for the attached triangles again, so many small files would repeat this work.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 8 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** The whole search takes about 7.2 hours of processor time, or 72 minutes on 8 cores. The
root file of the library does not import this file, so `lake build` does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the two edges. -/
theorem HingeGoal.pent3_checkParts_all (i : ℕ) (hi : i < 2 ^ 10) :
    HingeGoal.pent3.checkParts 10 60 i 1 = true := by
  obtain h | h := lt_or_ge i 15
  · exact HingeGoal.checkParts_one pent3Run0 (by omega) (by omega)
  obtain h | h := lt_or_ge i 60
  · exact HingeGoal.checkParts_one pent3Run1 (by omega) (by omega)
  obtain h | h := lt_or_ge i 207
  · exact HingeGoal.checkParts_one pent3Run2 (by omega) (by omega)
  obtain h | h := lt_or_ge i 298
  · exact HingeGoal.checkParts_one pent3Run3 (by omega) (by omega)
  obtain h | h := lt_or_ge i 363
  · exact HingeGoal.checkParts_one pent3Run4 (by omega) (by omega)
  obtain h | h := lt_or_ge i 576
  · exact HingeGoal.checkParts_one pent3Run5 (by omega) (by omega)
  obtain h | h := lt_or_ge i 806
  · exact HingeGoal.checkParts_one pent3Run6 (by omega) (by omega)
  exact HingeGoal.checkParts_one pent3Run7 (by omega) (by omega)

/-- The field `pent3` of `SeparatedCalculations`, proved with `native_decide`. -/
theorem pent3_native (T₀ T : PTriangle) (i j : Fin 3) (T' : PTriangle) (i' j' : Fin 3)
    (o₀ : ¬ T₀.IsObtuse) (o : ¬ T.IsObtuse) (o' : ¬ T'.IsObtuse) (h1 : T.Attaches i T₀ j)
    (h2 : T'.Attaches i' T₀ j') (hj : j ≠ j') (ha : T.area ≤ acrit) (ha' : T'.area ≤ acrit)
    (c : T.OuterContact i) (c' : T'.OuterContact i') :
    3 * acrit + epsM < T₀.area + T.area + T'.area :=
  pent3_of_search HingeGoal.pent3_checkParts_all T₀ T i j T' i' j' o₀ o o' h1 h2 hj ha ha' c c'

end PentagonPacking
