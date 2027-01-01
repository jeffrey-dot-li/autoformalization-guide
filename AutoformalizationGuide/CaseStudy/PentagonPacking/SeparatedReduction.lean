/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerTheorem
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRayPair
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Reduction
public import AutoformalizationGuide.CaseStudy.PentagonPacking.SeparatedCalculations

/-!
# What follows from the separated calculations

`SeparatedCalculations` implies the results of Section 5 of the paper and Theorem 6.1. The main
theorems use the calculations only through this file.

* `SeparatedCalculations.computerResults`: the inequalities in `ComputerResults.lean`.
* `SeparatedCalculations.isGammaPair_of_isDimerPair`: Theorem 6.1.
* `SeparatedCalculations.dimerTheorem`: Theorem 6.1 for the areas.

The proofs are shorter than those from `Calculations`, because the fields do not assume that the
shared pentagons touch. The squeezing motion (stage 3 of the paper) and Lemma 5.9 are not needed.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

namespace SeparatedCalculations

/-- The calculation `pent4`. All edges of `T₀` are at least `1.72` by Lemma 4.9, and the sum of the
three inequalities `pent4_hinge` is twice the claim. -/
theorem pent4 (S : SeparatedCalculations) (T₀ : PTriangle) (T : Fin 3 → PTriangle)
    (i : Fin 3 → Fin 3) (o : ¬ T₀.IsObtuse)
    (h : ∀ j, ¬ (T j).IsObtuse ∧ (T j).Attaches (i j) T₀ j ∧ (T j).area ≤ acrit ∧
      (T j).OuterContact (i j)) :
    4 * acrit < T₀.area + (T 0).area + (T 1).area + (T 2).area := by
  have hl (j : Fin 3) : 1.72 ≤ T₀.len j := by
    obtain ⟨-, ⟨⟨a1, a2⟩, l⟩, ha, -⟩ := h j
    by_contra! hlt
    have e : T₀.len j = (T j).len (i j) := by unfold len; rw [a1, a2, dist_comm]
    exact absurd ((T j).acrit_lt_area_of_short fun k ↦ (l k).trans (e ▸ hlt.le)) ha.not_gt
  have key (j k : Fin 3) (hjk : j ≠ k) :
      8 / 3 * acrit < 2 / 3 * T₀.area + (T j).area + (T k).area :=
    S.pent4_hinge T₀ (T j) (i j) j (T k) (i k) k o (h j).1 (h k).1 (h j).2.1 (h k).2.1 hjk
      (h j).2.2.1 (h k).2.2.1 (h j).2.2.2 (h k).2.2.2 hl
  linarith [key 0 1 (by decide), key 1 2 (by decide), key 0 2 (by decide)]

/-- Theorem 6.1 for a pair with outside double contact on both sides. -/
lemma isGammaPair_of_outerContact (S : SeparatedCalculations) {T₁ : PTriangle} {i : Fin 3}
    {T₀ : PTriangle} {j : Fin 3} (h : IsDimerPair T₁ i T₀ j) (h1 : T₁.OuterContact i)
    (h0 : T₀.OuterContact j) : T₁.IsGammaPair i T₀ j 0 :=
  (S.near_ice_ray _ _ _ _ h h1 h0).isGammaPair h.2.2.1.1 h1 h0 h.2.2.2.2.2

/-- Lemma 5.4. We move the outer pentagon of `T₀`, as in Appendix B of the paper. It stops with
double contact, because by Lemmas 5.1 and 5.2 the shared edge is never a longest edge of `T₀`. -/
lemma pseudo_area' (S : SeparatedCalculations) (T₁ i T₀ j) (h : IsPseudoDimer T₁ i T₀ j) :
    2 * acrit - epsM < T₁.area + T₀.area := by
  obtain ⟨T, h', c, -, hT⟩ := h.exists_outerContact
  -- All edges are shorter than `10`, so the upper bound in `exists_central` has no effect.
  obtain ⟨U, hU, hU'⟩ : ∃ U : ℝ, 100 ≤ U ∧ ∀ k, k ≠ j → T₀.len k ^ 2 ≤ U :=
    ⟨max 100 (max (T₀.len (j + 1) ^ 2) (T₀.len (j + 2) ^ 2)), le_max_left _ _, fun k hk ↦ by
      rcases index_cases j k hk with rfl | rfl <;> simp⟩
  obtain ⟨T', b1, -, -, b4, b5⟩ := h'.exists_central hU'
  have key : T'.OuterContact j := by
    rcases b4 with b4 | ⟨-, hl | ⟨k, hk, he⟩⟩
    · exact b4
    · obtain ⟨k, hk⟩ := S.pseudo_egressive _ _ _ _ b1 c
      obtain ⟨a1, a2⟩ := b1.2.2.1.1
      have e : T'.len j = T.len i := by unfold len; rw [a1, a2, dist_comm]
      linarith [S.pseudo_shared _ _ _ _ b1 c, hl k]
    · obtain ⟨o0, o1, a, g1, -, g2⟩ := b1
      have hS := PTriangle.Attaches.small o1 a g1 (by unfold epsM; linarith)
      have hk4 := kappa_bounds
      have h1 := (T'.apex j o0).dot_le' hS.area_lt.le
      have h2 := (T'.apex j o0).symm.dot_le' hS.symm.area_lt.le
      have h3 := hS.len_lt
      have h4 := hS.symm.len_lt
      rcases index_cases j k hk with rfl | rfl
      · rw [len_add_one, dist_sq_eq_dot, dot_sub_comm] at he
        nlinarith
      · rw [len_add_two, dist_sq_eq_dot] at he
        nlinarith
  linarith [S.pseudo_area _ _ _ _ b1 c key]

/-- The results of Section 5 of the paper. This replaces `Calculations.computerResults`. -/
theorem computerResults (S : SeparatedCalculations) : ComputerResults := by
  have egressive (T₁ i T₀ j) (h : IsPseudoDimer T₁ i T₀ j) : ∃ k, 1.8 < T₀.len k := by
    obtain ⟨T, h', c, -, -⟩ := h.exists_outerContact
    exact S.pseudo_egressive _ _ _ _ h' c
  refine ⟨PTriangle.acrit_lt_area_of_short, PTriangle.aZero_lt_area, ?_, egressive,
    S.pseudo_area', ?_, ?_, ?_, ?_⟩
  · intro T₁ i T₀ j h
    obtain ⟨T, h', c, hl, -⟩ := h.exists_outerContact
    exact hl ▸ S.pseudo_shared _ _ _ _ h' c
  · intro T₁ i T₀ j T₂ k l h hk h2 ho
    have h3 := S.pseudo_area' _ _ _ _ h
    by_cases hs : T₂.area ≤ acrit + 2 * epsM
    · obtain ⟨m, hm⟩ := egressive _ _ _ _ h
      obtain ⟨T, h', c, -, ha⟩ := h.exists_outerContact
      obtain ⟨T₂', o, b, c', ha'⟩ := PTriangle.exists_outerContact' ho h2 (by
        have := acrit_bounds.2
        have := four_kappa_sq_gt
        unfold epsM at *; linarith)
      linarith [S.pseudo_area3 _ _ _ _ _ _ _ h' hk b o c c' (hm.trans_le (h2.2 m))
        (ha'.trans hs)]
    · linarith
  · intro T₀ T i j T' i' j' o0 o o' a a' hj h h'
    obtain ⟨R, b1, b2, b3, -, b5⟩ := PTriangle.exists_outerContact o a h
    obtain ⟨R', c1, c2, c3, -, c5⟩ := PTriangle.exists_outerContact o' a' h'
    linarith [S.pent3 T₀ R i j R' i' j' o0 b1 c1 b2 c2 hj (b5.trans h) (c5.trans h') b3 c3]
  · intro T₀ T i o0 h
    choose R b1 b2 b3 _ b5 using fun j ↦
      PTriangle.exists_outerContact (h j).1 (h j).2.1 (h j).2.2
    linarith [S.pent4 T₀ R i o0 fun j ↦ ⟨b1 j, b2 j, (b5 j).trans (h j).2.2, b3 j⟩,
      b5 0, b5 1, b5 2]
  · intro T₁ i T₀ j k o0 o1 a h1 hk hl hL
    obtain ⟨R, b1, b2, b3, -, b5⟩ := PTriangle.exists_outerContact o1 a h1
    linarith [S.not_large R i T₀ j k o0 b1 b2 (b5.trans h1) hk hl.le hL b3]

/-- **Theorem 6.1**, assuming the calculations. Every dimer pair is the ice-ray dimer, up to
congruence. For the proof, the outer pentagons move until they have double contact, and the area
does not increase. The new pair is the ice-ray dimer, so the area did not decrease, and the given
pair has double contact as well. -/
theorem isGammaPair_of_isDimerPair (S : SeparatedCalculations) {T₁ : PTriangle} {i : Fin 3}
    {T₀ : PTriangle} {j : Fin 3} (h : IsDimerPair T₁ i T₀ j) : T₁.IsGammaPair i T₀ j 0 := by
  have hD := Dimer.of_isDimerPair h
  obtain ⟨B', C', D', h', hm'⟩ := exists_min_dimer hD
  obtain ⟨t1, t2⟩ := h'.outer_touch S.computerResults hm'
  obtain ⟨a1, a2⟩ := (S.isGammaPair_of_outerContact h'.isDimerPair t1 t2).area_eq_acrit
    h'.isDimerPair.2.2.1.1
  rw [Outer.toPTriangle_area] at a1 a2
  -- The given pair has least area as well.
  have hm : Dimer.IsMin (T₁.P (i + 1)) (T₁.P i) (T₁.P (i + 2)) (T₀.P j) := fun B'' C'' D'' h'' ↦
    hD.total.trans (le_trans (by linarith) (hm' _ _ _ h''))
  obtain ⟨t1, t2⟩ := hD.outer_touch S.computerResults hm
  refine S.isGammaPair_of_outerContact h t1 ?_
  obtain ⟨e1, e2⟩ := h.2.2.1.1
  unfold PTriangle.OuterContact
  rw [e1, e2]; exact t2

/-- **Theorem 6.1**, for the areas, assuming the calculations. The triangles of a dimer pair have
area `a_crit`. -/
theorem dimerTheorem (S : SeparatedCalculations) : DimerTheorem :=
  fun _ _ _ _ h ↦ (S.isGammaPair_of_isDimerPair h).area_eq_acrit h.2.2.1.1

end SeparatedCalculations

end PentagonPacking
