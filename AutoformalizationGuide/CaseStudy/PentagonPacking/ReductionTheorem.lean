/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoDimerArea
public import AutoformalizationGuide.CaseStudy.PentagonPacking.ThreeTriangles

/-!
# The calculations imply the computer-assisted lemmas

* `Calculations.computerResults`: the calculations for pentagons in contact imply the
  inequalities of Sections 4 and 5 of Hales–Kusner (v010), as stated in `ComputerResults.lean`.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The calculations for pentagons in contact imply the general inequalities. -/
theorem Calculations.computerResults (H : Calculations) : ComputerResults := by
  have K := H.toDimerComputations
  refine ⟨PTriangle.acrit_lt_area_of_short, PTriangle.aZero_lt_area, H.pseudo_shared',
    H.pseudo_egressive', H.pseudo_area', ?_, H.pent3', ?_, H.not_large'⟩
  · intro T₁ i T₀ j T₂ k l h hk h2 ho
    by_contra! hle
    have h3 := H.pseudo_area' _ _ _ _ h
    obtain ⟨T, h', c, -, ha⟩ := h.exists_outerContact K
    obtain ⟨T₂', o, b, c', ha'⟩ := PTriangle.exists_outerContact' ho h2 (by
      have := acrit_bounds.2
      have := four_kappa_sq_gt
      unfold epsM at *; linarith)
    linarith [H.pseudo_area3 _ _ _ _ _ _ _ h' hk b o c c']
  · intro T₀ T i o0 h
    choose S b1 b2 b3 _ b5 using fun j ↦
      PTriangle.exists_outerContact K (h j).1 (h j).2.1 (h j).2.2
    linarith [H.pent4 T₀ S i o0 fun j ↦ ⟨b1 j, b2 j, (b5 j).trans (h j).2.2, b3 j⟩,
      b5 0, b5 1, b5 2]

end PentagonPacking
