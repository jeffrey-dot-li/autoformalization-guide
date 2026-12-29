/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Pent4Box
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentSearch

/-!
# The search for `pent4_hinge`

The triangles are those of `pent3`, and all edges of `T₀` are at least `1.72`. So the states of
`PentSearch.lean` can be used with `t = 1.72`, and `HingeGoal.le_of_checkParts` says that the search
is correct.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The field `pent4_hinge` of `SeparatedCalculations`, if the search succeeds for all parts. -/
theorem pent4_hinge_of_search {m n : ℕ}
    (h : ∀ i < 2 ^ m, HingeGoal.pent4Hinge.checkParts m n i 1 = true)
    (T₀ T : PTriangle) (i j : Fin 3) (T' : PTriangle) (i' j' : Fin 3) (o₀ : ¬ T₀.IsObtuse)
    (o : ¬ T.IsObtuse) (o' : ¬ T'.IsObtuse) (h1 : T.Attaches i T₀ j) (h2 : T'.Attaches i' T₀ j')
    (hj : j ≠ j') (ha : T.area ≤ acrit) (ha' : T'.area ≤ acrit) (c : T.OuterContact i)
    (c' : T'.OuterContact i') (hlen : ∀ k, 1.72 ≤ T₀.len k) :
    8 / 3 * acrit < 2 / 3 * T₀.area + T.area + T'.area := by
  obtain ⟨d, a, c, w, e, a', c', w', b, b', k, H, e1, e0⟩ :=
    PTriangle.exists_attachedState₂ o₀ o o' h1 h2 hj ha ha' c c' (by norm_num) hlen
  have hG : (HingeGoal.pent4Hinge.third : ℝ) ≤ 1.72 ^ 2 * scale ^ 2 := by
    norm_num [HingeGoal.pent4Hinge, scale_cast]
  have key := HingeGoal.le_of_checkParts h hG (by decide) H
  have hc := acrit_bounds.2
  simp only [HingeGoal.pent4Hinge, scale_cast] at key
  push_cast at key
  linarith

end PentagonPacking
