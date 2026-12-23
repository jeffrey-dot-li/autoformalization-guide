/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Dimers

/-!
# Clusters of nonobtuse triangles

Section 10 of Hales–Kusner (v010): the main inequality for a cluster
`{T₀} ∪ {T | T ⇒_b T₀}` of nonobtuse triangles. The triangles attached to `T₀` are indexed
by the edges of `T₀`.
-/

@[expose] public section

namespace PentagonPacking

namespace EdgeData

variable {ι : Type*} {E : EdgeData ι}

open TriangleData

local notation "𝐃" => E.toTriangleData

namespace ClusterHyps

variable (H : E.ClusterHyps)
include H

/-- Lemma 10.1, combined with the classification into regular and exceptional
triangles: a nonobtuse `T ⇒_b T₀` has no correction, or two incoming pairs in `ℳ`. -/
lemma peripheral_cases {T₀ T : ι} (hT : ¬ 𝐃.IsObtuse T) (h : 𝐃.ArrowB T T₀) :
    (𝐃.b T = 𝐃.area T ∧ ∀ T', ¬ 𝐃.M T' T) ∨
      (𝐃.b T = 𝐃.area T - 2 * epsM ∧ acrit + epsM < 𝐃.area T ∧ 𝐃.M T₀ T) := by
  classical
  have h1 (T') : ¬ 𝐃.N T T' := fun hN ↦ absurd (H.N_source_b hN) (not_lt.2 h.2)
  have h2 := H.not_N_target_of_b hT h.2
  have h3 (T') : ¬ 𝐃.M T T' := fun hM ↦ absurd (H.M_source_b hM) (not_lt.2 h.2)
  by_cases hex : ∃ T', 𝐃.M T' T
  swap
  · push Not at hex
    exact .inl ⟨b_eq_area h1 h2 h3 hex, hex⟩
  right
  obtain ⟨T', hT'⟩ := hex
  have harea := H.M_target_area hT'
  obtain ⟨i, j, e1, e2, e3⟩ := exists_enum (E.long T)
  have key := b_ge_sum (E := E) T e1 e2 e3
  have hNO := E.nonobtuse_enum hT e1 e2 e3
  have ha := area_enum (E := E) T e1 e2 e3
  rw [nPlus_eq_zero h1, nPlus_eq_zero h3] at key
  simp only [h2, ite_false] at key
  have eM : epsM = 0.008 := rfl
  have ac := acrit_bounds.2
  have hb := h.2
  -- The edge shared with `T₀` is the longest edge of `T`.
  have hnb : E.nb T (E.long T) = T₀ := h.1
  rw [hnb] at key
  have hl (k) : E.len T k ≤ E.len T (E.long T) := E.len_le_long T k
  by_cases hi : 𝐃.M (E.nb T i) T <;> by_cases hj : 𝐃.M (E.nb T j) T
  · -- Two sources other than `T₀`: all edges are longer than `1.8`.
    exfalso
    have l1 := H.len_of_M hi
    have := area_18_18_18 hNO (by linarith [hl i]) l1.le (H.len_of_M hj).le
    rw [← ha] at this
    split_ifs at key <;> push_cast at key <;> linarith
  all_goals
    by_cases h0 : 𝐃.M T₀ T
    · simp only [hi, hj, h0, ite_true, ite_false] at key
      push_cast at key
      exact ⟨by linarith, harea, h0⟩
    · exfalso
      simp only [hi, hj, h0, ite_true, ite_false] at key
      push_cast at key; linarith

/-- Lemma 10.2: an exceptional triangle attached to `T₀` comes with a pseudo-dimer
`(T₁, T₀)`, and determines `b(T₀)`. -/
lemma exceptional {T₀ T : ι} (hM : 𝐃.M T₀ T) :
    ∃ T₁, 𝐃.IsPseudoDimer T₁ T₀ ∧ 𝐃.ArrowB T₁ T₀ ∧ T₁ ≠ T ∧ 𝐃.b T₁ = 𝐃.area T₁ ∧
      𝐃.b T₀ = 𝐃.area T₀ + epsM := by
  classical
  obtain ⟨T₁, hPD, -⟩ := hM.2.2.2
  obtain ⟨a1, a2, a3, a4⟩ := H.pd_source hPD
  have hb : 𝐃.b T₁ = 𝐃.area T₁ := b_eq_area a1 a2 a3 a4
  refine ⟨T₁, hPD, ⟨hPD.2.2.1, hb ▸ hPD.2.2.2.1⟩, ?_, hb, ?_⟩
  · rintro rfl; exact a4 _ hM
  · have hN (T') : ¬ 𝐃.N T₀ T' := fun hN ↦ hM.1 (by
      rwa [← hM.2.1, hN.attach_eq])
    rw [b, nPlus_eq_zero hN, nMinus_eq_zero (H.pd_not_N_target hPD),
      nMinus_eq_zero (H.pd_not_M_target hPD), nPlus_M, ite_eq_left (by rwa [hM.2.1])]
    simp

omit H in
/-- In a nonobtuse cluster `T₀` has no incoming pair in `𝒩` (Lemma 10.3). -/
lemma center_not_N_target {T₀ : ι} (hall : ∀ T, 𝐃.ArrowB T T₀ → ¬ 𝐃.IsObtuse T)
    (h₀ : ¬ 𝐃.IsObtuse T₀) (T : ι) : ¬ 𝐃.N T T₀ := by
  intro h
  obtain ⟨S, hS, hat⟩ := 𝐃.exists_arrowB_of_NNonobtuse (h.resolve_left fun h ↦ h₀ h.1)
  exact hall S hat hS

/-- A triangle with an arrow `⇒_b` is not the source of a pair in `ℳ`. -/
lemma arrow_not_M {T T₀ T' : ι} (h : 𝐃.ArrowB T T₀) : ¬ 𝐃.M T T' :=
  fun hM ↦ absurd (H.M_source_b hM) (not_lt.2 h.2)

omit H in
/-- `b(T₀) ≥ area(T₀) - ε_M m₋(T₀)` for the centre of a nonobtuse cluster. -/
lemma center_b_ge [∀ a b, Decidable (𝐃.M a b)] {T₀ : ι}
    (hall : ∀ T, 𝐃.ArrowB T T₀ → ¬ 𝐃.IsObtuse T) (h₀ : ¬ 𝐃.IsObtuse T₀) {s i j : Fin 3}
    (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) :
    𝐃.area T₀ - epsM * ((if 𝐃.M (E.nb T₀ s) T₀ then 1 else 0) +
      (if 𝐃.M (E.nb T₀ i) T₀ then 1 else 0) + (if 𝐃.M (E.nb T₀ j) T₀ then 1 else 0)) ≤ 𝐃.b T₀ := by
  classical
  have key := b_ge_sum (E := E) T₀ h1 h2 h3
  simp only [center_not_N_target (E := E) hall h₀, ite_false] at key
  have p1 : (0 : ℝ) ≤ epsN * nPlus 𝐃.N T₀ := by
    have : (0 : ℝ) ≤ nPlus 𝐃.N T₀ := Nat.cast_nonneg _
    nlinarith [epsN_bounds.1]
  have p2 : (0 : ℝ) ≤ epsM * nPlus 𝐃.M T₀ := by
    have : (0 : ℝ) ≤ nPlus 𝐃.M T₀ := Nat.cast_nonneg _
    have eM : epsM = 0.008 := rfl
    rw [eM]; linarith
  linarith

section

variable {T₀ : ι} (h₀ : ¬ E.toTriangleData.IsObtuse T₀)
  (hall : ∀ T, E.toTriangleData.ArrowB T T₀ → ¬ E.toTriangleData.IsObtuse T)
  {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j)
include h₀ hall h1 h2 h3

/-- Lemma 10.5: clusters of four nonobtuse triangles. -/
lemma nonobtuse_four (as : 𝐃.ArrowB (E.nb T₀ s) T₀) (ai : 𝐃.ArrowB (E.nb T₀ i) T₀)
    (aj : 𝐃.ArrowB (E.nb T₀ j) T₀) :
    4 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) + 𝐃.b (E.nb T₀ i) + 𝐃.b (E.nb T₀ j) := by
  classical
  have eM : epsM = 0.008 := rfl
  -- The exceptional case, with the exceptional triangle at `x`.
  have exc : ∀ {x y z : Fin 3}, x ≠ y → x ≠ z → y ≠ z → 𝐃.ArrowB (E.nb T₀ x) T₀ →
      𝐃.ArrowB (E.nb T₀ y) T₀ → 𝐃.ArrowB (E.nb T₀ z) T₀ → 𝐃.M T₀ (E.nb T₀ x) →
      𝐃.b (E.nb T₀ x) = 𝐃.area (E.nb T₀ x) - 2 * epsM → acrit + epsM < 𝐃.area (E.nb T₀ x) →
      4 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ x) + 𝐃.b (E.nb T₀ y) + 𝐃.b (E.nb T₀ z) := by
    intro x y z hxy hxz hyz ax ay az hM hb harea
    obtain ⟨T₁, -, -, -, -, hb0⟩ := H.exceptional hM
    have reg : ∀ {k}, x ≠ k → 𝐃.ArrowB (E.nb T₀ k) T₀ →
        𝐃.b (E.nb T₀ k) = 𝐃.area (E.nb T₀ k) := by
      intro k hk ak
      rcases H.peripheral_cases (hall _ ak) ak with h | h
      · exact h.1
      · exact absurd (E.nb_injective _ (hM.2.1.symm.trans h.2.2.2.1)) hk
    have ry := reg hxy ay
    have rz := reg hxz az
    have := H.pent3 T₀ (E.nb T₀ y) (E.nb T₀ z) (fun h ↦ hyz (E.nb_injective _ h)) h₀
      (hall _ ay) (hall _ az) ay.1 az.1 (ry.symm.trans_le ay.2)
      (rz.symm.trans_le az.2)
    linarith
  rcases H.peripheral_cases (hall _ as) as with hs | ⟨hs, hs', hsM⟩
  swap; · exact exc h1.symm h2.symm h3 as ai aj hsM hs hs'
  rcases H.peripheral_cases (hall _ ai) ai with hi | ⟨hi, hi', hiM⟩
  swap; · linarith [exc h1 h3 h2.symm ai as aj hiM hi hi']
  rcases H.peripheral_cases (hall _ aj) aj with hj | ⟨hj, hj', hjM⟩
  swap; · linarith [exc h2 h3.symm h1.symm aj as ai hjM hj hj']
  -- All three are regular.
  have hb := center_b_ge (E := E) hall h₀ h1 h2 h3
  simp only [H.arrow_not_M as, H.arrow_not_M ai, H.arrow_not_M aj, ite_false] at hb
  have hp := H.pent4 T₀ h₀ fun k ↦ by
    rcases enum_cases h1 h2 h3 k with rfl | rfl | rfl
    · exact ⟨hall _ as, as.1, hs.1.symm.trans_le as.2⟩
    · exact ⟨hall _ ai, ai.1, hi.1.symm.trans_le ai.2⟩
    · exact ⟨hall _ aj, aj.1, hj.1.symm.trans_le aj.2⟩
  have hsum := sum_enum h1 h2 h3 fun k ↦ 𝐃.area (E.nb T₀ k)
  rw [Fin.sum_univ_three] at hsum
  rw [hs.1, hi.1, hj.1]
  linarith

/-- Lemma 10.6: clusters of three nonobtuse triangles. -/
lemma nonobtuse_three (as : ¬ 𝐃.ArrowB (E.nb T₀ s) T₀) (ai : 𝐃.ArrowB (E.nb T₀ i) T₀)
    (aj : 𝐃.ArrowB (E.nb T₀ j) T₀) :
    3 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ i) + 𝐃.b (E.nb T₀ j) := by
  classical
  have eM : epsM = 0.008 := rfl
  have exc : ∀ {x y : Fin 3}, x ≠ y → s ≠ x → s ≠ y → 𝐃.ArrowB (E.nb T₀ x) T₀ →
      𝐃.ArrowB (E.nb T₀ y) T₀ → 𝐃.M T₀ (E.nb T₀ x) →
      𝐃.b (E.nb T₀ x) = 𝐃.area (E.nb T₀ x) - 2 * epsM →
      3 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ x) + 𝐃.b (E.nb T₀ y) := by
    intro x y hxy hsx hsy ax ay hM hb
    obtain ⟨T₁, hPD, a1, hne, hb1, hb0⟩ := H.exceptional hM
    -- The regular triangle `T₁` must be the other peripheral.
    obtain rfl : T₁ = E.nb T₀ y := by
      have hT := E.nb_slot a1.1
      rcases enum_cases hsx.symm hsy.symm hxy (E.slot T₁) with h | h | h <;> rw [h] at hT
      · rw [← hT] at a1; exact absurd a1 as
      · exact absurd hT.symm hne
      · exact hT.symm
    have := H.pseudo_area3 _ _ hPD (by rw [hM.2.1]; exact hall _ ax)
    rw [hM.2.1] at this
    linarith
  rcases H.peripheral_cases (hall _ ai) ai with hi | ⟨hi, hi', hiM⟩
  swap; · exact exc h3 h1.symm h2.symm ai aj hiM hi
  rcases H.peripheral_cases (hall _ aj) aj with hj | ⟨hj, hj', hjM⟩
  swap; · linarith [exc h3.symm h2.symm h1.symm aj ai hjM hj]
  have hb := center_b_ge (E := E) hall h₀ h1 h2 h3
  simp only [H.arrow_not_M ai, H.arrow_not_M aj, ite_false] at hb
  have := H.pent3 T₀ _ _ (fun h ↦ h3 (E.nb_injective _ h)) h₀ (hall _ ai) (hall _ aj) ai.1 aj.1
    (hi.1.symm.trans_le ai.2) (hj.1.symm.trans_le aj.2)
  rw [hi.1, hj.1]
  split_ifs at hb <;> linarith

/-- Lemma 10.7 and Theorem 8.1: clusters of two nonobtuse triangles. -/
lemma nonobtuse_two (as : 𝐃.ArrowB (E.nb T₀ s) T₀) (ai : ¬ 𝐃.ArrowB (E.nb T₀ i) T₀)
    (aj : ¬ 𝐃.ArrowB (E.nb T₀ j) T₀) :
    2 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) ∨ 𝐃.IsDimerPair (E.nb T₀ s) T₀ := by
  classical
  have eM : epsM = 0.008 := rfl
  have only (T) (a : 𝐃.ArrowB T T₀) : T = E.nb T₀ s := by
    have hT := E.nb_slot a.1
    rcases enum_cases h1 h2 h3 (E.slot T) with h | h | h <;> rw [h] at hT
    · exact hT.symm
    · rw [← hT] at a; exact absurd a ai
    · rw [← hT] at a; exact absurd a aj
  rcases H.peripheral_cases (hall _ as) as with hs | ⟨hs, hs', hsM⟩
  swap
  · obtain ⟨T₁, -, a1, hne, -⟩ := H.exceptional hsM
    exact absurd (only _ a1) hne
  have hsub : 𝐃.area (E.nb T₀ s) ≤ acrit := hs.1.symm.trans_le as.2
  have hO := hall _ as
  by_cases hle : 𝐃.area (E.nb T₀ s) + 𝐃.area T₀ ≤ 2 * acrit
  · by_cases hback : 𝐃.attach T₀ = E.nb T₀ s
    · -- A dimer pair.
      exact .inr ⟨h₀, hO, as.1, hsub, hback, hle⟩
    · -- A pseudo-dimer: `T₀` receives a correction, since uniqueness holds.
      left
      have hPD : 𝐃.IsPseudoDimer (E.nb T₀ s) T₀ := ⟨h₀, hO, as.1, hsub, hback, hle⟩
      have hb : 𝐃.b T₀ = 𝐃.area T₀ + epsN * (if 𝐃.N T₀ (𝐃.attach T₀) then 1 else 0) +
          epsM * (if 𝐃.M T₀ (𝐃.attach T₀) then 1 else 0) := by
        rw [b, nPlus_N, nPlus_M, nMinus_eq_zero (H.pd_not_N_target hPD),
          nMinus_eq_zero (H.pd_not_M_target hPD)]
        simp
      have ha := H.pseudo_area _ _ hPD
      have hor : 𝐃.N T₀ (𝐃.attach T₀) ∨ 𝐃.M T₀ (𝐃.attach T₀) := by
        by_contra! hno
        refine hno.2 ⟨hno.1, rfl, by linarith [H.pseudo_egressive _ _ hPD], _, hPD, ?_⟩
        intro T' hT'
        obtain ⟨a1, a2, a3, a4⟩ := H.pd_source hT'
        exact only _ ⟨hT'.2.2.1, (b_eq_area a1 a2 a3 a4).trans_le hT'.2.2.2.1⟩
      have := epsN_bounds.1
      rw [hb, hs.1]
      rcases hor with h | h
      · rw [ite_eq_left h]; split_ifs <;> linarith
      · rw [ite_eq_left h]; split_ifs <;> linarith
  · left
    push Not at hle
    have hb := center_b_ge (E := E) hall h₀ h1 h2 h3
    simp only [H.arrow_not_M as, ite_false] at hb
    rw [hs.1]
    have a0 := H.aZero_lt _ hO
    unfold aZero at a0
    have ac := acrit_bounds.2
    -- One incoming pair in `ℳ`: the angle is not large along that edge of `T₀`.
    have one {k : Fin 3} (hk : k ≠ s) (hM : 𝐃.M (E.nb T₀ k) T₀) :
        2 * acrit + epsM < 𝐃.area (E.nb T₀ s) + 𝐃.area T₀ := by
      obtain ⟨T₁', hPD, -⟩ := hM.2.2.2
      have hL := E.large_asymm _ _ (H.pd_large hPD)
      have e1 : E.nb (E.nb T₀ k) (E.long (E.nb T₀ k)) = T₀ := hM.2.1
      rw [e1, E.ret_eq_of_nb_eq e1 rfl] at hL
      exact H.not_large _ _ k h₀ hO as.1 hsub (fun h ↦ hk (E.nb_injective _ h)) (H.len_of_M hM) hL
    by_cases hi : 𝐃.M (E.nb T₀ i) T₀ <;> by_cases hj : 𝐃.M (E.nb T₀ j) T₀
    · have hs172 : 1.72 ≤ E.len T₀ s := by
        rw [E.len_of_attach_nb as.1]; exact H.longest_of_b as.2
      have h4 := area_18_18_172 (E.nonobtuse_enum h₀ (s := i) (i := j) (j := s) h3.symm h1.symm h2)
        (H.len_of_M hi).le (H.len_of_M hj).le hs172
      rw [← area_enum T₀ h3.symm h1.symm h2] at h4
      simp only [hi, hj, ite_true] at hb
      linarith
    · have := one h1 hi
      simp only [hi, hj, ite_true, ite_false] at hb; linarith
    · have := one h2 hj
      simp only [hi, hj, ite_true, ite_false] at hb; linarith
    · simp only [hi, hj, ite_false] at hb; linarith

end

end ClusterHyps

end EdgeData

end PentagonPacking
