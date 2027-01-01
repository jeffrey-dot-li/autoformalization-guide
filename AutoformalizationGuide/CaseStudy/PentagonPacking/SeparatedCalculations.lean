/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRay

/-!
# The hypothesis of the main theorems

`SeparatedCalculations` is the only hypothesis of the main theorems. Each of its 8 fields is a
statement about at most three triangles, and each one is only a computation.
`NativeCalculations.lean` proves all of them with `native_decide`. `SeparatedReduction.lean` proves
what the main theorems need from this structure.

Until 2026-12-31 the main theorems used the hypothesis `Calculations`, which has 10 fields and is
closer to the paper. The fields here are chosen for the search which is described in `HANDOFF.md`,
and not for the one in the paper. For that search we do not need the contacts which the paper uses
to have fewer parameters. The differences are:

* `near_ice_ray` replaces `near_gamma`. It does not assume that the shared pentagons touch. Because
  of this, `squeeze` and `dimer_isosceles` are not needed any more: they were used only to show that
  the shared pentagons of a pair of least area touch, and in similar steps for other fields.
* `pseudo_area` and `pent3` do not assume a contact or a second longest edge.
* `pseudo_area3` has the additional assumptions `T₂.area ≤ a_crit + 2 ε_M` and `1.8 < T₀.len k`. If
  the first one fails, then the claim follows from `pseudo_area`. The second one is Lemma 5.2.
* `pent4_hinge` replaces `pent4`. It is a statement about three triangles. The sum of three such
  inequalities gives `pent4`.
* `pseudo_shared`, `pseudo_egressive` and `not_large` do not assume that pentagons of `T₀` touch
  (decided 2026-12-30). Only `T₁` has outside double contact.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-- The calculations. In each field the outer pentagons of the attached triangles have double
contact. -/
structure SeparatedCalculations : Prop where
  /-- A dimer pair with outside double contact on both sides is close to the ice-ray dimer. -/
  near_ice_ray : ∀ T₁ i T₀ j, IsDimerPair T₁ i T₀ j → T₁.OuterContact i → T₀.OuterContact j →
    T₁.IsNearIceRay i T₀ j
  /-- Lemma 5.1, without contact of the pentagons of `T₀`. -/
  pseudo_shared : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i → T₁.len i < 1.8
  /-- Lemma 5.2, without contact of the pentagons of `T₀`. -/
  pseudo_egressive : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i →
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
  /-- The calculation `large`, without contact of the pentagons of `T₀`. -/
  not_large : ∀ (T₁ : PTriangle) i (T₀ : PTriangle) j k,
    ¬ T₀.IsObtuse → ¬ T₁.IsObtuse → T₁.Attaches i T₀ j →
    T₁.area ≤ acrit → k ≠ j → 1.8 ≤ T₀.len k → ¬ T₀.Large k → T₁.OuterContact i →
    2 * acrit + epsM < T₁.area + T₀.area

end PentagonPacking
