/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part0
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part1
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part2
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part3
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part4
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part5
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part6
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoArea3Run.Part7
public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeSearch

/-!
# The field `pseudo_area3`, by `native_decide`

The search `HingeBox.search` succeeds for all pairs of states. It is divided into 1,024 parts of
very different size, and the 8 files in `PseudoArea3Run/` check consecutive ranges of them. Each
file computes the bounds for the second edge again, so many small files would repeat this work.

**Trust.** Each of these files uses `native_decide` once, and this adds one axiom which says that
the compiled code returned `true`. So the theorems of this file depend on 8 axioms besides the
three standard ones. No other file imports this one. This is an intermediate step, see `HANDOFF.md`.

**Time.** The whole search takes about 6 hours of processor time. The root file of the library does
not import this file, so `lake build` does not run it.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The search succeeds for all states of the two edges. -/
theorem HingeBox.checkParts_all (i : ℕ) (hi : i < 2 ^ 10) :
    HingeBox.checkParts 10 60 i 1 = true := by
  obtain h | h := lt_or_ge i 11
  · exact HingeBox.checkParts_one pseudoArea3Run0 (by omega) (by omega)
  obtain h | h := lt_or_ge i 38
  · exact HingeBox.checkParts_one pseudoArea3Run1 (by omega) (by omega)
  obtain h | h := lt_or_ge i 74
  · exact HingeBox.checkParts_one pseudoArea3Run2 (by omega) (by omega)
  obtain h | h := lt_or_ge i 171
  · exact HingeBox.checkParts_one pseudoArea3Run3 (by omega) (by omega)
  obtain h | h := lt_or_ge i 294
  · exact HingeBox.checkParts_one pseudoArea3Run4 (by omega) (by omega)
  obtain h | h := lt_or_ge i 391
  · exact HingeBox.checkParts_one pseudoArea3Run5 (by omega) (by omega)
  obtain h | h := lt_or_ge i 624
  · exact HingeBox.checkParts_one pseudoArea3Run6 (by omega) (by omega)
  exact HingeBox.checkParts_one pseudoArea3Run7 (by omega) (by omega)

/-- The field `pseudo_area3` of `SeparatedCalculations` (Lemma 5.5), proved with
`native_decide`. -/
theorem pseudo_area3_native (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3)
    (T₂ : PTriangle) (k l : Fin 3) (hp : IsPseudoDimer T₁ i T₀ j) (hk : k ≠ j)
    (h2 : T₀.Attaches k T₂ l) (o2 : ¬ T₂.IsObtuse) (c1 : T₁.OuterContact i)
    (c2 : T₂.OuterContact l) (h18 : 1.8 < T₀.len k) (ha : T₂.area ≤ acrit + 2 * epsM) :
    3 * acrit + epsM < T₁.area + T₀.area + T₂.area :=
  pseudo_area3_of_search HingeBox.checkParts_all T₁ i T₀ j T₂ k l hp hk h2 o2 c1 c2 h18 ha

end PentagonPacking
