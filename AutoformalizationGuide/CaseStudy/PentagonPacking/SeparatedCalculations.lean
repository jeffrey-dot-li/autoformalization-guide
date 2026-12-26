/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ReductionTheorem
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IsoscelesContact

/-!
# DRAFT: fields which are only computations

DRAFT for review (second version, 2026-12-24). The definitions and statements are final only after
the review, and the proofs are missing. No other file imports this one.

`SeparatedCalculations` is meant to replace `Calculations`. It has 8 fields instead of 10. They are
chosen for the search which is described in `HANDOFF.md`, and not for the one in the paper. For
that search we do not need the contacts which the paper uses to have fewer parameters.

* `near_ice_ray` replaces `near_gamma`. It does not assume that the shared pentagons touch. Because
  of this, `squeeze` and `dimer_isosceles` are not needed any more: they were used only to show that
  the shared pentagons of a pair of least area touch, and in similar steps for other fields.
* `pseudo_area` and `pent3` do not assume a contact or a second longest edge.
* `pseudo_area3` has the additional assumptions `T₂.area ≤ a_crit + 2 ε_M` and `1.8 < T₀.len k`. If
  the first one fails, then the claim follows from `pseudo_area`. The second one is Lemma 5.2.
* `pent4_hinge` replaces `pent4`. It is a statement about three triangles. The sum of three such
  inequalities gives `pent4`.
* `pseudo_shared`, `pseudo_egressive` and `not_large` do not change.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

/-! ### Pairs of triangles close to the ice-ray dimer -/

/-- The shared pentagon `C`, if `A` has its centre at `0` and points towards `C` with its vertex `1`.
For `g = 0` the pentagons touch, with the coordinates `x = σ + t` and `α = π/5 + δ`, and `g` is the
distance by which `C` is moved away. For `δ = g = 0` this is the pentagon `C` on the curve `Γ`. -/
noncomputable def nearC (t δ g : ℝ) : Placed :=
  ⟨contactCenter (sigma + t) (Real.pi / 5 + δ) + g, Circle.exp δ⟩

/-- An outer pentagon with centre `b`. For `ω = 0` it has the same rotation as on the curve `Γ`. -/
noncomputable def nearB (b : ℂ) (ω : ℝ) : Placed := ⟨b, halfTurn * Circle.exp ω⟩

/-- The size of the neighbourhood. The paper uses `0.01`. -/
noncomputable def nearRadius : ℝ := 1 / 20

/-- The two triangles, with common edges `i` and `j`, are close to the ice-ray dimer, up to an
isometry of the plane. Compare `PTriangle.IsGammaPair`, which is the case `δ = g = ω = ω' = 0` with
`b` and `d` on the curve `Γ`. -/
def PTriangle.IsNearIceRay (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) : Prop :=
  ∃ (f : ℂ ≃ᵢ ℂ) (t δ g ω ω' : ℝ) (b d : ℂ),
    |t| ≤ nearRadius ∧ |δ| ≤ nearRadius ∧ 0 ≤ g ∧ g ≤ nearRadius ∧
    |ω| ≤ 2 * nearRadius ∧ |ω'| ≤ 2 * nearRadius ∧
    ‖b - gammaB t‖ ≤ 1 / 4 ∧ ‖d - gammaD t‖ ≤ 1 / 4 ∧
    (T₁.P i).toSet = f '' (nearB b ω).toSet ∧ (T₀.P j).toSet = f '' (nearB d ω').toSet ∧
    (((T₁.P (i + 1)).toSet = f '' (Placed.mk 0 1).toSet ∧
        (T₁.P (i + 2)).toSet = f '' (nearC t δ g).toSet) ∨
      ((T₁.P (i + 1)).toSet = f '' (nearC t δ g).toSet ∧
        (T₁.P (i + 2)).toSet = f '' (Placed.mk 0 1).toSet))

/-! ### The computations -/

/-- The calculations. In each field the outer pentagons of the attached triangles have double
contact. -/
structure SeparatedCalculations : Prop where
  /-- A dimer pair with outside double contact on both sides is close to the ice-ray dimer. -/
  near_ice_ray : ∀ T₁ i T₀ j, IsDimerPair T₁ i T₀ j → T₁.OuterContact i → T₀.OuterContact j →
    T₁.IsNearIceRay i T₀ j
  /-- Lemma 5.1, as in `Calculations`. -/
  pseudo_shared : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i →
    (T₀.OuterContact j ∨ (T₀.MidContact j ∧ T₀.IsLongest j)) → T₁.len i < 1.8
  /-- Lemma 5.2, as in `Calculations`. -/
  pseudo_egressive : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i →
    (T₀.OuterContact j ∨
      (T₀.MidContact j ∧ (T₀.IsLongest j ∨ ∃ k, k ≠ j ∧ T₀.len k = 1.8))) →
    ∃ k, 1.8 < T₀.len k
  /-- Lemma 5.4. -/
  pseudo_area : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i → T₀.OuterContact j →
    2 * acrit - epsM < T₁.area + T₀.area
  /-- Lemma 5.5, for `T₂` of small area. By Lemma 5.2 the longest edge of `T₀` is longer than
  `1.8`. -/
  pseudo_area3 : ∀ T₁ i T₀ j T₂ k l, IsPseudoDimer T₁ i T₀ j → k ≠ j → T₀.Attaches k T₂ l →
    ¬ T₂.IsObtuse → T₁.OuterContact i → T₂.OuterContact l → 1.8 < T₀.len k →
    T₂.area ≤ acrit + 2 * epsM → 3 * acrit + epsM < T₁.area + T₀.area + T₂.area
  /-- `pent3`: two subcritical triangles attached to `T₀`. -/
  pent3 : ∀ (T₀ T : PTriangle) i j (T' : PTriangle) i' j', ¬ T₀.IsObtuse →
    ¬ T.IsObtuse → ¬ T'.IsObtuse →
    T.Attaches i T₀ j → T'.Attaches i' T₀ j' → j ≠ j' → T.area ≤ acrit → T'.area ≤ acrit →
    T.OuterContact i → T'.OuterContact i' → 3 * acrit + epsM < T₀.area + T.area + T'.area
  /-- The same three triangles, with the weight `2/3` for `T₀`, if all edges of `T₀` are at least
  `1.72`. -/
  pent4_hinge : ∀ (T₀ T : PTriangle) i j (T' : PTriangle) i' j', ¬ T₀.IsObtuse →
    ¬ T.IsObtuse → ¬ T'.IsObtuse →
    T.Attaches i T₀ j → T'.Attaches i' T₀ j' → j ≠ j' → T.area ≤ acrit → T'.area ≤ acrit →
    T.OuterContact i → T'.OuterContact i' → (∀ k, 1.72 ≤ T₀.len k) →
    8 / 3 * acrit < 2 / 3 * T₀.area + T.area + T'.area
  /-- The calculation `large`, as in `Calculations`. -/
  not_large : ∀ (T₁ : PTriangle) i (T₀ : PTriangle) j k,
    ¬ T₀.IsObtuse → ¬ T₁.IsObtuse → T₁.Attaches i T₀ j →
    T₁.area ≤ acrit → k ≠ j → 1.8 ≤ T₀.len k → ¬ T₀.Large k → T₁.OuterContact i →
    (T₀.OuterContact j ∨
      ((Touch (T₀.P (j + 1)) (T₀.P j) ∨ Touch (T₀.P (j + 2)) (T₀.P j)) ∧ T₀.len k = 1.8)) →
    2 * acrit + epsM < T₁.area + T₀.area

/-! ### The neighbourhood of the ice-ray -/

/-- The main inequality, for the triangle with the outer pentagon `B`. It does not assume contact.
The angle `δ` enters the bounds for the two triangles with opposite signs, so it cancels in the
sum. This replaces the path of stage 6 and the motion of stage 3. -/
theorem gammaAreaB_add_le {t δ g ω : ℝ} {b : ℂ} (ht : |t| ≤ nearRadius) (hδ : |δ| ≤ nearRadius)
    (hg : 0 ≤ g) (hg' : g ≤ nearRadius) (hω : |ω| ≤ 2 * nearRadius)
    (hb : ‖b - gammaB t‖ ≤ 1 / 4) (hA : NonOverlap (Placed.mk 0 1) (nearB b ω))
    (hC : NonOverlap (nearC t δ g) (nearB b ω)) :
    gammaAreaB t - 4 / 25 * δ + 1 / 100 * (|δ| + |ω| + g) ≤
      cross 0 (nearC t δ g).center b / 2 := by
  sorry

/-- The inequality for the triangle with the outer pentagon `D`, by reflection. -/
theorem gammaAreaD_add_le {t δ g ω : ℝ} {d : ℂ} (ht : |t| ≤ nearRadius) (hδ : |δ| ≤ nearRadius)
    (hg : 0 ≤ g) (hg' : g ≤ nearRadius) (hω : |ω| ≤ 2 * nearRadius)
    (hd : ‖d - gammaD t‖ ≤ 1 / 4) (hA : NonOverlap (Placed.mk 0 1) (nearB d ω))
    (hC : NonOverlap (nearC t δ g) (nearB d ω)) :
    gammaAreaD t + 4 / 25 * δ + 1 / 100 * (|δ| + |ω| + g) ≤
      cross 0 d (nearC t δ g).center / 2 := by
  sorry

/-- If the rotations are those of the curve `Γ`, then the contacts determine the centre of `B`. -/
lemma eq_gammaB {t : ℝ} {b : ℂ} (ht : |t| ≤ nearRadius) (hb : ‖b - gammaB t‖ ≤ 1 / 4)
    (hA : NonOverlap (Placed.mk 0 1) (nearB b 0)) (hC : NonOverlap (nearC t 0 0) (nearB b 0))
    (tA : Touch (Placed.mk 0 1) (nearB b 0)) (tC : Touch (nearC t 0 0) (nearB b 0)) :
    b = gammaB t := by
  sorry

/-- The same for `D`, by reflection. -/
lemma eq_gammaD {t : ℝ} {d : ℂ} (ht : |t| ≤ nearRadius) (hd : ‖d - gammaD t‖ ≤ 1 / 4)
    (hA : NonOverlap (Placed.mk 0 1) (nearB d 0)) (hC : NonOverlap (nearC t 0 0) (nearB d 0))
    (tA : Touch (Placed.mk 0 1) (nearB d 0)) (tC : Touch (nearC t 0 0) (nearB d 0)) :
    d = gammaD t := by
  sorry

/-- If a pair close to the ice-ray dimer has total area at most `2 a_crit` and outside double contact
on both sides, then it is the ice-ray dimer. -/
theorem PTriangle.IsNearIceRay.isGammaPair {T₁ T₀ : PTriangle} {i j : Fin 3}
    (h : T₁.IsNearIceRay i T₀ j) (hadj : T₁.Adj i T₀ j) (h1 : T₁.OuterContact i)
    (h0 : T₀.OuterContact j) (htot : T₁.area + T₀.area ≤ 2 * acrit) : T₁.IsGammaPair i T₀ j 0 := by
  sorry

/-! ### What follows from the computations -/

namespace SeparatedCalculations

/-- The calculation `pent4`. All edges of `T₀` are at least `1.72` by Lemma 4.9, and the sum of the
three inequalities `pent4_hinge` is twice the claim. -/
theorem pent4 (S : SeparatedCalculations) (T₀ : PTriangle) (T : Fin 3 → PTriangle)
    (i : Fin 3 → Fin 3) (o : ¬ T₀.IsObtuse)
    (h : ∀ j, ¬ (T j).IsObtuse ∧ (T j).Attaches (i j) T₀ j ∧ (T j).area ≤ acrit ∧
      (T j).OuterContact (i j)) :
    4 * acrit < T₀.area + (T 0).area + (T 1).area + (T 2).area := by
  sorry

/-- The results of Section 5 of the paper. This replaces `Calculations.computerResults`. -/
theorem computerResults (S : SeparatedCalculations) : ComputerResults := by
  sorry

/-- Theorem 6.1. This replaces the present theorem `isGammaPair_of_isDimerPair`. The outer pentagons
move until they have double contact, and the area does not increase. The new pair is the ice-ray
dimer, so the area did not decrease, and the given pair has double contact as well. -/
theorem isGammaPair_of_isDimerPair (S : SeparatedCalculations) {T₁ : PTriangle} {i : Fin 3}
    {T₀ : PTriangle} {j : Fin 3} (h : IsDimerPair T₁ i T₀ j) : T₁.IsGammaPair i T₀ j 0 := by
  sorry

end SeparatedCalculations

end PentagonPacking
