/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ApexTriangle

/-!
# The calculations, for pentagons in contact

The paper proves the inequalities in `ComputerResults` in two steps. First the pentagons are moved,
without increasing the area, until some of them touch. Then a computer checks the remaining
configurations, which depend on fewer parameters. The structure `Calculations` states the
inequalities for the remaining configurations. It is the only hypothesis of the main theorem. The
first step is proved in `ReductionTheorem.lean`.

TODO(guide): the first version of the main theorem assumed the lemmas of the paper as they are
printed. This hid the arguments by hand which reduce them to the computed configurations. They were
found only by comparing each hypothesis with Appendix B of the paper.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

namespace PTriangle

/-- An edge of the pentagon `j` lies on a line which separates it from one of the other two
pentagons, and this pentagon contains the midpoint of the edge. If this fails, then a small
rotation separates the pentagon `j` from the others. -/
def MidContact (T : PTriangle) (j : Fin 3) : Prop :=
  (∃ n, LockedBy n (T.P (j + 1)) (T.P j)) ∨ ∃ n, LockedBy n (T.P (j + 2)) (T.P j)

/-- The edge `i` is not the only longest edge (long isosceles). -/
def IsTied (T : PTriangle) (i : Fin 3) : Prop := ∃ k, k ≠ i ∧ T.len i ≤ T.len k

/-- Two of the pentagons touch. -/
def HasContact (T : PTriangle) : Prop := ∃ m, Touch (T.P (m + 1)) (T.P (m + 2))

end PTriangle

/-- The calculations of Hales–Kusner, v010, for pentagons in contact. The fields have the same
names as in `ComputerResults`, with additional assumptions on contact. The fields for the dimer
theorem are those of `DimerComputations`. -/
structure Calculations : Prop extends DimerComputations where
  /-- Lemma 4.9 for triple contact. -/
  acrit_lt_of_short : ∀ T : PTriangle, T.TripleContact → (∀ i, T.len i ≤ 1.72) → acrit < T.area
  /-- Lemma 4.11 for triple contact. -/
  aZero_lt : ∀ T : PTriangle, T.TripleContact → ¬ T.IsObtuse → aZero < T.area
  /-- Lemma 5.1. The triangle `T₁` has outside double contact. The outer pentagon of `T₀` has
  double contact, or the shared edge is a longest edge of `T₀`. -/
  pseudo_shared : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i →
    (T₀.OuterContact j ∨ (T₀.MidContact j ∧ T₀.IsLongest j)) → T₁.len i < 1.8
  /-- Lemma 5.2. The same cases as in Lemma 5.1, and the case that an edge has length `1.8`. -/
  pseudo_egressive : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i →
    (T₀.OuterContact j ∨
      (T₀.MidContact j ∧ (T₀.IsLongest j ∨ ∃ k, k ≠ j ∧ T₀.len k = 1.8))) →
    ∃ k, 1.8 < T₀.len k
  /-- Lemma 5.4. Both triangles have outside double contact. Moreover, the shared pentagons touch,
  or `T₁` has a second longest edge. -/
  pseudo_area : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.OuterContact i → T₀.OuterContact j →
    (Touch (T₁.P (i + 1)) (T₁.P (i + 2)) ∨ T₁.IsTied i) → 2 * acrit - epsM < T₁.area + T₀.area
  /-- Lemma 5.5, where `T₁` and `T₂` have outside double contact. -/
  pseudo_area3 : ∀ T₁ i T₀ j T₂ k l, IsPseudoDimer T₁ i T₀ j → k ≠ j → T₀.Attaches k T₂ l →
    ¬ T₂.IsObtuse → T₁.OuterContact i → T₂.OuterContact l →
    3 * acrit + epsM < T₁.area + T₀.area + T₂.area
  /-- `pent3`. The subcritical triangles have outside double contact. Moreover, two pentagons of
  `T₀` touch, or both subcritical triangles have a second longest edge. -/
  pent3 : ∀ (T₀ T : PTriangle) i j (T' : PTriangle) i' j', ¬ T₀.IsObtuse →
    ¬ T.IsObtuse → ¬ T'.IsObtuse →
    T.Attaches i T₀ j → T'.Attaches i' T₀ j' → j ≠ j' → T.area ≤ acrit → T'.area ≤ acrit →
    T.OuterContact i → T'.OuterContact i' → (T₀.HasContact ∨ (T.IsTied i ∧ T'.IsTied i')) →
    3 * acrit + epsM < T₀.area + T.area + T'.area
  /-- `pent4`, where the subcritical triangles have outside double contact. -/
  pent4 : ∀ (T₀ : PTriangle) (T : Fin 3 → PTriangle) (i : Fin 3 → Fin 3), ¬ T₀.IsObtuse →
    (∀ j, ¬ (T j).IsObtuse ∧ (T j).Attaches (i j) T₀ j ∧ (T j).area ≤ acrit ∧
      (T j).OuterContact (i j)) →
    4 * acrit < T₀.area + (T 0).area + (T 1).area + (T 2).area
  /-- The calculation `large`. The triangle `T₁` has outside double contact. The outer pentagon of
  `T₀` has double contact, or it has contact and the edge `k` has length `1.8`. -/
  not_large : ∀ (T₁ : PTriangle) i (T₀ : PTriangle) j k,
    ¬ T₀.IsObtuse → ¬ T₁.IsObtuse → T₁.Attaches i T₀ j →
    T₁.area ≤ acrit → k ≠ j → 1.8 ≤ T₀.len k → ¬ T₀.Large k → T₁.OuterContact i →
    (T₀.OuterContact j ∨
      ((Touch (T₀.P (j + 1)) (T₀.P j) ∨ Touch (T₀.P (j + 2)) (T₀.P j)) ∧ T₀.len k = 1.8)) →
    2 * acrit + epsM < T₁.area + T₀.area

end PentagonPacking
