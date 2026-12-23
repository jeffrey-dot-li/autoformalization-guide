/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.EdgeData

/-!
# Pseudo-dimers and dimers

Sections 7 and 8 of Hales–Kusner (v010), over `EdgeData` satisfying `ClusterHyps`: the
corrections `n₊, n₋, m₊, m₋` on pseudo-dimers and dimers, and the lemmas which exclude
long chains of arrows `⇒_b` between nonobtuse triangles.
-/

@[expose] public section

namespace PentagonPacking

namespace EdgeData

variable {ι : Type*} {E : EdgeData ι}

open TriangleData

local notation "𝐃" => E.toTriangleData

/-! ### Attachment and edge lengths -/

lemma attach_of_M {T' T : ι} (h : 𝐃.M T' T) : 𝐃.attach T' = T := h.2.1

lemma longest_of_N {T' T : ι} (h : 𝐃.N T' T) : 1.72 ≤ 𝐃.longestEdge T' :=
  h.elim (·.2.2.2) (·.2.2.2.1)

lemma longest_of_M {T' T : ι} (h : 𝐃.M T' T) : 1.72 ≤ 𝐃.longestEdge T' := h.2.2.1

lemma len_le_longest (T : ι) (i : Fin 3) : E.len T i ≤ 𝐃.longestEdge T := E.len_le_long T i

/-- A pair in `𝒩` with nonobtuse target comes with an obtuse triangle attached to the
target. -/
lemma exists_obtuse_of_N {T' T : ι} (h : 𝐃.N T' T) (hT : ¬ 𝐃.IsObtuse T) :
    ∃ S, 𝐃.IsObtuse S ∧ 𝐃.attach S = T := by
  rcases h with h | h
  · exact absurd h.1 hT
  · obtain ⟨S, hS, hat, -⟩ := h.2.2.2.2; exact ⟨S, hS, hat⟩

/-- The area of a triangle, with its edges enumerated as `s, i, j`. -/
lemma area_enum (T : ι) {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s)
    (h3 : i ≠ j) : 𝐃.area T = heron (E.len T s) (E.len T i) (E.len T j) :=
  heron_enum h1 h2 h3 (E.len T)

/-- `b` of a triangle without any correction. -/
lemma b_eq_area {D : TriangleData ι} {T : ι}
    (h1 : ∀ T', ¬ D.N T T') (h2 : ∀ T', ¬ D.N T' T) (h3 : ∀ T', ¬ D.M T T')
    (h4 : ∀ T', ¬ D.M T' T) : D.b T = D.area T := by
  rw [b, nPlus_eq_zero h1, nMinus_eq_zero h2, nPlus_eq_zero h3, nMinus_eq_zero h4]; simp

namespace ClusterHyps

variable (H : E.ClusterHyps)
include H

lemma le_len (T : ι) (i : Fin 3) : 1.618 ≤ E.len T i := by
  have := H.two_kappa_le T i; linarith [kappa_bounds.1]

lemma len_pos (T : ι) (i : Fin 3) : 0 < E.len T i := by linarith [H.le_len T i]

/-- Lemma 4.2: the longest edge of an obtuse triangle has length greater than `κ√8`. -/
lemma obtuse_longest {T : ι} (hT : 𝐃.IsObtuse T) : 2.288 < 𝐃.longestEdge T := by
  obtain ⟨i, hi⟩ := hT
  have h1 := H.two_kappa_le T (i + 1)
  have h2 := H.two_kappa_le T (i + 2)
  have h3 := len_le_longest (E := E) T i
  have h0 := H.len_pos T i
  have hk := kappa_bounds.1
  by_contra! hle
  nlinarith

/-- Lemma 4.2: a nonobtuse triangle with an edge of length at least `2.288` is not
subcritical. -/
lemma area_of_long {T : ι} (hT : ¬ 𝐃.IsObtuse T) {s : Fin 3} (hs : 2.288 ≤ E.len T s) :
    1.308 < 𝐃.area T := by
  obtain ⟨i, j, h1, h2, h3⟩ := exists_enum s
  rw [area_enum T h1 h2 h3]
  exact area_r8_k_k (E.nonobtuse_enum hT h1 h2 h3) hs (H.le_len _ _) (H.le_len _ _)

/-- No obtuse triangle attaches to a nonobtuse subcritical triangle. -/
lemma not_obtuse_attach {T S : ι} (hT : ¬ 𝐃.IsObtuse T) (hsub : 𝐃.IsSubcritical T)
    (hS : 𝐃.IsObtuse S) : 𝐃.attach S ≠ T := by
  intro h
  have h1 := H.area_of_long hT (s := E.slot S)
    (by rw [E.len_slot h]; exact (H.obtuse_longest hS).le)
  have h2 : 𝐃.area T ≤ acrit := hsub
  linarith [acrit_bounds.2]

/-- Lemma 4.9: a subcritical triangle has an edge longer than `1.72`. -/
lemma longest_of_subcritical {T : ι} (h : 𝐃.IsSubcritical T) : 1.72 < 𝐃.longestEdge T := by
  by_contra! hle
  exact absurd (H.acrit_lt_of_short T fun i ↦ (len_le_longest T i).trans hle) (not_lt.2 h)

/-! ### Pseudo-dimers (Section 7) -/

section PseudoDimer

variable {T₁ T₀ : ι} (hPD : E.toTriangleData.IsPseudoDimer T₁ T₀)
include hPD

lemma pd_len_slot : 1.72 < E.len T₀ (E.slot T₁) ∧ E.len T₀ (E.slot T₁) < 1.8 := by
  rw [E.len_slot hPD.2.2.1]
  exact ⟨H.longest_of_subcritical hPD.2.2.2.1, H.pseudo_shared _ _ hPD⟩

lemma pd_slot_ne_long : E.slot T₁ ≠ E.long T₀ := by
  intro h
  have h1 := (H.pd_len_slot hPD).2
  have h2 := H.pseudo_egressive _ _ hPD
  rw [h] at h1
  exact absurd h1 (not_lt.2 h2.le)

/-- Lemma 5.3. -/
lemma pd_len_lt {j : Fin 3} (hj : j ≠ E.long T₀) : E.len T₀ j < 1.8 := by
  by_contra! hle
  have hs := H.pd_len_slot hPD
  have hl : 1.8 < E.len T₀ (E.long T₀) := H.pseudo_egressive _ _ hPD
  have hjs : j ≠ E.slot T₁ := by rintro rfl; linarith [hs.2]
  have h0 := area_18_18_172 (E.nonobtuse_enum hPD.1 (s := E.long T₀) (i := j)
    (j := E.slot T₁) hj (H.pd_slot_ne_long hPD) hjs) hl.le hle hs.1.le
  have ha := area_enum (E := E) T₀ hj (H.pd_slot_ne_long hPD) hjs
  have h1 := H.aZero_lt _ hPD.2.1
  have h2 := hPD.2.2.2.2.2
  have := acrit_bounds.2
  unfold aZero at h1
  linarith

/-- Corollary 5.15: the angle is large along the egressive edge. -/
lemma pd_large : E.Large T₀ (E.long T₀) := by
  by_contra h
  have h1 := H.not_large T₁ T₀ (E.long T₀) hPD.1 hPD.2.1 hPD.2.2.1 hPD.2.2.2.1 hPD.2.2.2.2.1
    (H.pseudo_egressive _ _ hPD) h
  have h2 := hPD.2.2.2.2.2
  unfold epsM at h1; linarith

/-- Lemma 7.2: `m₋(T₀) = 0`. -/
lemma pd_not_M_target (T : ι) : ¬ 𝐃.M T T₀ := by
  intro hM
  obtain ⟨T₁', hT₁', -⟩ := hM.2.2.2
  have hlen := E.len_slot hM.2.1
  have h18 := H.pseudo_egressive _ _ hT₁'
  have he : E.slot T = E.long T₀ := by
    by_contra hne
    have := H.pd_len_lt hPD hne
    linarith
  have h1 := H.pd_large hT₁'
  have h2 := H.pd_large hPD
  have h3 := E.large_asymm _ _ h1
  have h4 : E.nb T (E.long T) = T₀ := hM.2.1
  rw [h4] at h3
  exact h3 (by rw [show E.ret T (E.long T) = E.long T₀ from he]; exact h2)

lemma pd_len_lt_r8 (i : Fin 3) : E.len T₀ i < 2.288 := by
  by_contra! hle
  have hs := H.pd_len_slot hPD
  have hi : i ≠ E.slot T₁ := by rintro rfl; linarith [hs.2]
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ E.slot T₁ := by
    generalize E.slot T₁ = s at *; clear hs hle; revert i s; decide
  have h0 := area_r8_172_k (E.nonobtuse_enum hPD.1 hi.symm hj1 hj2.symm) hle hs.1.le (H.le_len _ _)
  have ha := area_enum (E := E) T₀ hi.symm hj1 hj2.symm
  have h1 := H.aZero_lt _ hPD.2.1
  have h2 := hPD.2.2.2.2.2
  have := acrit_bounds.2
  unfold aZero at h1
  linarith

/-- Lemma 7.5: no obtuse triangle attaches to `T₀`. -/
lemma pd_not_obtuse_attach {S : ι} (hS : 𝐃.IsObtuse S) : 𝐃.attach S ≠ T₀ := by
  intro h
  have h1 := H.pd_len_lt_r8 hPD (E.slot S)
  rw [E.len_slot h] at h1
  linarith [H.obtuse_longest hS]

/-- Corollary 7.6: `n₋(T₀) = 0`. -/
lemma pd_not_N_target (T : ι) : ¬ 𝐃.N T T₀ := by
  intro h
  obtain ⟨S, hS, hat⟩ := exists_obtuse_of_N h hPD.1
  exact H.pd_not_obtuse_attach hPD hS hat

/-- Lemma 7.7: the source of a pseudo-dimer has no correction. -/
lemma pd_source : (∀ T, ¬ 𝐃.N T₁ T) ∧ (∀ T, ¬ 𝐃.N T T₁) ∧ (∀ T, ¬ 𝐃.M T₁ T) ∧
    (∀ T, ¬ 𝐃.M T T₁) := by
  have h18 := H.pseudo_shared _ _ hPD
  refine ⟨fun T h ↦ ?_, fun T h ↦ ?_, fun T h ↦ ?_, fun T h ↦ ?_⟩
  · obtain rfl : T₀ = T := hPD.2.2.1.symm.trans h.attach_eq
    exact H.pd_not_N_target hPD _ h
  · obtain ⟨S, hS, hat⟩ := exists_obtuse_of_N h hPD.2.1
    exact H.not_obtuse_attach hPD.2.1 hPD.2.2.2.1 hS hat
  · obtain ⟨T', hT', -⟩ := h.2.2.2
    linarith [H.pseudo_egressive _ _ hT']
  · obtain ⟨T', hT', -⟩ := h.2.2.2
    have h1 := H.pseudo_egressive _ _ hT'
    rw [← E.len_slot h.2.1] at h1
    linarith [len_le_longest (E := E) T₁ (E.slot T)]

end PseudoDimer

omit H in
lemma nPlus_N (T : ι) [Decidable (𝐃.N T (𝐃.attach T))] :
    (nPlus 𝐃.N T : ℝ) = if 𝐃.N T (𝐃.attach T) then 1 else 0 := by
  classical
  rw [nPlus_eq_ite 𝐃 𝐃.N fun _ h ↦ h.attach_eq]; push_cast; congr

omit H in
lemma nPlus_M (T : ι) [Decidable (𝐃.M T (𝐃.attach T))] :
    (nPlus 𝐃.M T : ℝ) = if 𝐃.M T (𝐃.attach T) then 1 else 0 := by
  classical
  rw [nPlus_eq_ite 𝐃 𝐃.M fun _ h ↦ h.2.1]; push_cast; congr

/-- Lemma 7.8: `b(T₀) > a_crit` for a pseudo-dimer `(T₁, T₀)`. -/
lemma pd_b {T₁ T₀ : ι} (hPD : 𝐃.IsPseudoDimer T₁ T₀) : acrit < 𝐃.b T₀ := by
  classical
  have hb : 𝐃.b T₀ = 𝐃.area T₀ + epsN * (if 𝐃.N T₀ (𝐃.attach T₀) then 1 else 0) +
      epsM * (if 𝐃.M T₀ (𝐃.attach T₀) then 1 else 0) := by
    rw [b, nPlus_N, nPlus_M, nMinus_eq_zero (H.pd_not_N_target hPD),
      nMinus_eq_zero (H.pd_not_M_target hPD)]
    simp
  have harea : acrit - epsM < 𝐃.area T₀ := by
    have h1 := H.pseudo_area _ _ hPD
    have h2 : 𝐃.area T₁ ≤ acrit := hPD.2.2.2.1
    linarith
  have hN := epsN_bounds.1
  have hM : epsM = 0.008 := rfl
  by_cases h1 : 𝐃.N T₀ (𝐃.attach T₀)
  · rw [hb, ite_eq_left h1]
    split_ifs <;> linarith
  by_cases h2 : 𝐃.M T₀ (𝐃.attach T₀)
  · rw [hb, ite_eq_right h1, ite_eq_left h2]; linarith
  · -- Uniqueness fails in the definition of `ℳ`, so two pseudo-dimers end in `T₀`.
    have h18 := H.pseudo_egressive _ _ hPD
    obtain ⟨T₁', hPD', hne⟩ : ∃ T₁', 𝐃.IsPseudoDimer T₁' T₀ ∧ T₁' ≠ T₁ := by
      by_contra! hall
      exact h2 ⟨h1, rfl, by linarith, T₁, hPD, hall⟩
    have hs : E.slot T₁ ≠ E.slot T₁' := fun h ↦ hne <| by
      rw [← E.nb_slot hPD'.2.2.1, ← E.nb_slot hPD.2.2.1, h]
    have h3 := area_18_172_172 (E.nonobtuse_enum hPD.1 (H.pd_slot_ne_long hPD)
      (H.pd_slot_ne_long hPD') hs) h18.le (H.pd_len_slot hPD).1.le (H.pd_len_slot hPD').1.le
    rw [hb, ite_eq_right h1, ite_eq_right h2,
      area_enum T₀ (H.pd_slot_ne_long hPD) (H.pd_slot_ne_long hPD') hs]
    linarith [acrit_bounds.2]

/-- Corollary 5.6. -/
lemma egress_area {T₁ T₀ T : ι} (hPD : 𝐃.IsPseudoDimer T₁ T₀) (h : 𝐃.attach T₀ = T)
    (hT : ¬ 𝐃.IsObtuse T) : acrit + epsM < 𝐃.area T := by
  subst h
  have h1 := H.pseudo_area3 _ _ hPD hT
  have h2 := hPD.2.2.2.2.2
  linarith

/-- Corollary 5.7. -/
lemma M_target_area {T' T : ι} (h : 𝐃.M T' T) : acrit + epsM < 𝐃.area T := by
  obtain ⟨T₁, hPD, -⟩ := h.2.2.2
  exact H.egress_area hPD h.2.1 (𝐃.M_nonobtuse h).2

/-- The source of a pair in `ℳ` is not `b`-subcritical. -/
lemma M_source_b {T' T : ι} (h : 𝐃.M T' T) : acrit < 𝐃.b T' := by
  obtain ⟨T₁, hPD, -⟩ := h.2.2.2; exact H.pd_b hPD

/-- The edge of the target of a pair in `ℳ` is longer than `1.8`. -/
lemma M_source_longest {T' T : ι} (h : 𝐃.M T' T) : 1.8 < 𝐃.longestEdge T' := by
  obtain ⟨T₁, hPD, -⟩ := h.2.2.2; exact H.pseudo_egressive _ _ hPD

/-! ### Dimers and obtuse triangles (Section 8) -/

/-- Lemma 8.2: a triangle with an outgoing arrow `⇒_b` has an edge of length at
least `1.72`. -/
lemma longest_of_b {T : ι} (h : 𝐃.b T ≤ acrit) : 1.72 ≤ 𝐃.longestEdge T := by
  by_contra! hlt
  have hin (T' : ι) (hat : 𝐃.attach T' = T) : 𝐃.longestEdge T' < 1.72 := by
    rw [← E.len_slot hat]; exact (len_le_longest T _).trans_lt hlt
  rw [b_eq_area (fun T' h ↦ absurd (longest_of_N h) (not_le.2 hlt))
    (fun T' h ↦ absurd (longest_of_N h) (not_le.2 (hin T' h.attach_eq)))
    (fun T' h ↦ absurd (longest_of_M h) (not_le.2 hlt))
    (fun T' h ↦ absurd (longest_of_M h) (not_le.2 (hin T' h.2.1)))] at h
  exact absurd (H.acrit_lt_of_short T fun i ↦ (len_le_longest T i).trans hlt.le) (not_lt.2 h)

lemma dimer_symm {T₁ T₀ : ι} (h : 𝐃.IsDimerPair T₁ T₀) : 𝐃.IsDimerPair T₀ T₁ :=
  ⟨h.2.1, h.1, h.2.2.2.2.1, (H.dimer _ _ h).2.le, h.2.2.1, by linarith [h.2.2.2.2.2]⟩

lemma dimer_not_N_target {T₁ T₀ : ι} (h : 𝐃.IsDimerPair T₁ T₀) (T : ι) : ¬ 𝐃.N T T₀ := by
  intro hN
  obtain ⟨S, hS, hat⟩ := exists_obtuse_of_N hN h.1
  exact H.not_obtuse_attach h.1 (H.dimer _ _ h).2.le hS hat

lemma dimer_b {T₁ T₀ : ι} (h : 𝐃.IsDimerPair T₁ T₀) : 𝐃.b T₀ = 𝐃.area T₀ := by
  have hM : epsM = 0.008 := rfl
  refine b_eq_area (fun T hN ↦ ?_) (H.dimer_not_N_target h) (fun T hMT ↦ ?_) (fun T hMT ↦ ?_)
  · obtain rfl : T₁ = T := h.2.2.2.2.1.symm.trans hN.attach_eq
    exact H.dimer_not_N_target (H.dimer_symm h) _ hN
  · obtain ⟨T', hPD, -⟩ := hMT.2.2.2
    have h1 := H.egress_area hPD h.2.2.2.2.1 h.2.1
    linarith [(H.dimer _ _ h).1]
  · linarith [H.M_target_area hMT, (H.dimer _ _ h).2]

omit H in
/-- Lower bound for `b` by counting edges. -/
lemma b_ge_sum [∀ a b, Decidable (𝐃.N a b)] [∀ a b, Decidable (𝐃.M a b)] (T : ι)
    {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) :
    𝐃.b T = 𝐃.area T + epsN * (nPlus 𝐃.N T) + epsM * (nPlus 𝐃.M T)
      - epsN * ((if 𝐃.N (E.nb T s) T then 1 else 0) + (if 𝐃.N (E.nb T i) T then 1 else 0) +
          (if 𝐃.N (E.nb T j) T then 1 else 0))
      - epsM * ((if 𝐃.M (E.nb T s) T then 1 else 0) + (if 𝐃.M (E.nb T i) T then 1 else 0) +
          (if 𝐃.M (E.nb T j) T then 1 else 0)) := by
  rw [b, E.nMinus_eq_sum 𝐃.N fun _ h ↦ h.attach_eq, E.nMinus_eq_sum 𝐃.M fun _ h ↦ h.2.1,
    sum_enum h1 h2 h3, sum_enum h1 h2 h3]
  ring

omit H in
lemma len_of_N {T : ι} {i : Fin 3} (h : 𝐃.N (E.nb T i) T) : 1.72 ≤ E.len T i := by
  rw [E.len_of_attach_nb h.attach_eq]; exact longest_of_N h

lemma len_of_M {T : ι} {i : Fin 3} (h : 𝐃.M (E.nb T i) T) : 1.8 < E.len T i := by
  rw [E.len_of_attach_nb h.2.1]; exact H.M_source_longest h

/-- Lemma 8.6: the target of an obtuse triangle is not `b`-subcritical, if nonobtuse. -/
lemma obtuse_attach_b {T₁ T₀ : ι} (h₁ : 𝐃.IsObtuse T₁) (h₀ : ¬ 𝐃.IsObtuse T₀)
    (hat : 𝐃.attach T₁ = T₀) : acrit < 𝐃.b T₀ := by
  classical
  obtain ⟨i, j, h1, h2, h3⟩ := exists_enum (E.slot T₁)
  have hs := E.nb_slot hat
  have hl : 2.288 ≤ E.len T₀ (E.slot T₁) := by
    rw [E.len_slot hat]; exact (H.obtuse_longest h₁).le
  have hNO := E.nonobtuse_enum h₀ h1 h2 h3
  have hN : ¬ 𝐃.N (E.nb T₀ (E.slot T₁)) T₀ := by rw [hs]; exact fun h ↦ h.not_isObtuse h₁
  have hM : ¬ 𝐃.M (E.nb T₀ (E.slot T₁)) T₀ := by rw [hs]; exact fun h ↦ (𝐃.M_nonobtuse h).1 h₁
  rw [b_ge_sum (E := E) T₀ h1 h2 h3, ite_eq_right hN, ite_eq_right hM, area_enum T₀ h1 h2 h3]
  have eN := epsN_bounds
  have eM : epsM = 0.008 := rfl
  have ac := acrit_bounds.2
  have p1 : (0 : ℝ) ≤ epsN * nPlus 𝐃.N T₀ := by
    have : (0 : ℝ) ≤ nPlus 𝐃.N T₀ := Nat.cast_nonneg _
    nlinarith
  have p2 : (0 : ℝ) ≤ epsM * nPlus 𝐃.M T₀ := by
    have : (0 : ℝ) ≤ nPlus 𝐃.M T₀ := Nat.cast_nonneg _
    rw [eM]; linarith
  have a0 := area_r8_k_k hNO hl (H.le_len _ _) (H.le_len _ _)
  have hmn (k l : Fin 3) (hk : 𝐃.N (E.nb T₀ k) T₀) : ¬ 𝐃.M (E.nb T₀ l) T₀ := fun hm ↦ by
    refine hm.1 (.inr ⟨h₀, hm.2.1, (𝐃.M_nonobtuse hm).1, hm.2.2.1, ?_⟩)
    exact (hk.resolve_left fun h ↦ h₀ h.1).2.2.2.2
  by_cases hNi : 𝐃.N (E.nb T₀ i) T₀ <;> by_cases hNj : 𝐃.N (E.nb T₀ j) T₀
  · have := area_r8_172_172 hNO hl (len_of_N hNi) (len_of_N hNj)
    simp only [hNi, hNj, hmn _ _ hNi, ite_true, ite_false]; linarith
  · have := area_r8_172_k hNO hl (len_of_N hNi) (H.le_len _ _)
    simp only [hNi, hNj, hmn _ _ hNi, ite_true, ite_false]; linarith
  · have := area_r8_172_k (E.nonobtuse_enum h₀ h2 h1 h3.symm) hl (len_of_N hNj) (H.le_len _ _)
    rw [heron_swap] at this
    simp only [hNi, hNj, hmn _ _ hNj, ite_true, ite_false]; linarith
  · simp only [hNi, hNj, ite_false]
    by_cases hMi : 𝐃.M (E.nb T₀ i) T₀
    · have := area_r8_172_k hNO hl (by linarith [H.len_of_M hMi]) (H.le_len _ _)
      split_ifs <;> linarith
    · by_cases hMj : 𝐃.M (E.nb T₀ j) T₀
      · have := area_r8_172_k (E.nonobtuse_enum h₀ h2 h1 h3.symm) hl
          (by linarith [H.len_of_M hMj]) (H.le_len _ _)
        rw [heron_swap] at this
        simp only [hMi, hMj, ite_true, ite_false]; linarith
      · simp only [hMi, hMj, ite_false]; linarith

/-- Lemma 8.8, first part. -/
lemma not_N_target_of_b {T : ι} (hT : ¬ 𝐃.IsObtuse T) (hb : 𝐃.b T ≤ acrit) (T' : ι) :
    ¬ 𝐃.N T' T := by
  intro h
  obtain ⟨S, hS, hat⟩ := exists_obtuse_of_N h hT
  exact absurd (H.obtuse_attach_b hS hT hat) (not_lt.2 hb)

/-- Lemma 8.8. Let `T` be nonobtuse and `b`-subcritical, joined by an arrow `⇒_b` to a
`b`-subcritical triangle across its edge `s`. Then `T` is subcritical. -/
lemma subcritical_of_b {T : ι} (hT : ¬ 𝐃.IsObtuse T) (hb : 𝐃.b T ≤ acrit) {s : Fin 3}
    (hs : 1.72 ≤ E.len T s) (hs' : 𝐃.b (E.nb T s) ≤ acrit) : 𝐃.area T ≤ acrit := by
  classical
  by_contra! hlt
  obtain ⟨i, j, h1, h2, h3⟩ := exists_enum s
  have hNO := E.nonobtuse_enum hT h1 h2 h3
  have hMs : ¬ 𝐃.M (E.nb T s) T := fun h ↦ absurd (H.M_source_b h) (not_lt.2 hs')
  have hN := H.not_N_target_of_b hT hb
  have key := b_ge_sum (E := E) T h1 h2 h3
  simp only [hN, hMs, ite_false] at key
  have eN := epsN_bounds
  have eM : epsM = 0.008 := rfl
  have ac := acrit_bounds.2
  have p1 : (0 : ℝ) ≤ epsN * nPlus 𝐃.N T := by
    have : (0 : ℝ) ≤ nPlus 𝐃.N T := Nat.cast_nonneg _
    nlinarith
  have p2 : (0 : ℝ) ≤ epsM * nPlus 𝐃.M T := by
    have : (0 : ℝ) ≤ nPlus 𝐃.M T := Nat.cast_nonneg _
    rw [eM]; linarith
  by_cases hMi : 𝐃.M (E.nb T i) T <;> by_cases hMj : 𝐃.M (E.nb T j) T
  · have h4 := area_18_18_172 (E.nonobtuse_enum hT (s := i) (i := j) (j := s) h3.symm h1.symm h2)
      (H.len_of_M hMi).le (H.len_of_M hMj).le hs
    rw [← area_enum T h3.symm h1.symm h2] at h4
    simp only [hMi, hMj, ite_true] at key
    linarith
  · have := H.M_target_area hMi
    simp only [hMi, hMj, ite_true, ite_false] at key; linarith
  · have := H.M_target_area hMj
    simp only [hMi, hMj, ite_true, ite_false] at key; linarith
  · simp only [hMi, hMj, ite_false] at key; linarith

/-- Lemma 8.8 for the source of an arrow. -/
lemma source_subcritical {T T' : ι} (hT : ¬ 𝐃.IsObtuse T) (h : 𝐃.ArrowB T T')
    (hb' : 𝐃.b T' ≤ acrit) : 𝐃.area T ≤ acrit := by
  refine H.subcritical_of_b hT h.2 (s := E.long T) (H.longest_of_b h.2) ?_
  rw [show E.nb T (E.long T) = T' from h.1]; exact hb'

/-- Lemma 8.8 for the target of an arrow. -/
lemma target_subcritical {T T' : ι} (hT : ¬ 𝐃.IsObtuse T) (h : 𝐃.ArrowB T' T)
    (hb : 𝐃.b T ≤ acrit) : 𝐃.area T ≤ acrit := by
  refine H.subcritical_of_b hT hb (s := E.slot T') ?_ ?_
  · rw [E.len_slot h.1]; exact H.longest_of_b h.2
  · rw [E.nb_slot h.1]; exact h.2

/-- Lemma 8.9: no chain `T₁ ⇒_b T₀ ⇒_b T` with `T₁, T₀` nonobtuse and `T₁ ≠ T`. -/
lemma no_nonobtuse_chain {T₁ T₀ T : ι} (h₁ : ¬ 𝐃.IsObtuse T₁) (h₀ : ¬ 𝐃.IsObtuse T₀)
    (h10 : 𝐃.ArrowB T₁ T₀) (h0 : 𝐃.ArrowB T₀ T) : T₁ = T := by
  by_contra hne
  have ha0 := H.target_subcritical h₀ h10 h0.2
  have ha1 := H.source_subcritical h₁ h10 h0.2
  have hPD : 𝐃.IsPseudoDimer T₁ T₀ :=
    ⟨h₀, h₁, h10.1, ha1, fun h ↦ hne (h.symm.trans h0.1), by linarith⟩
  exact absurd (H.pd_b hPD) (not_lt.2 h0.2)

/-- Lemma 8.12: the source of a pair in `𝒩` is not `b`-subcritical. -/
lemma N_source_b {Tp Tm : ι} (h : 𝐃.N Tp Tm) : acrit < 𝐃.b Tp := by
  classical
  by_contra! hb
  have hO := h.not_isObtuse
  have hN := H.not_N_target_of_b hO hb
  have key := b_ge_sum (E := E) Tp (s := 0) (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have h1 : (nPlus 𝐃.N Tp : ℝ) = 1 := by
    rw [nPlus_N, ite_eq_left]; rwa [h.attach_eq]
  have eN := epsN_bounds
  have eM : epsM = 0.008 := rfl
  have a0 : aZero < _ := H.aZero_lt Tp hO
  have eq : epsN = acrit - aZero := rfl
  have p2 : (0 : ℝ) ≤ epsM * nPlus 𝐃.M Tp := by
    have : (0 : ℝ) ≤ nPlus 𝐃.M Tp := Nat.cast_nonneg _
    rw [eM]; linarith
  simp only [hN, ite_false, h1] at key
  by_cases hM : ∃ T', 𝐃.M T' Tp
  · obtain ⟨T', hT'⟩ := hM
    have := H.M_target_area hT'
    split_ifs at key <;> linarith
  · push Not at hM
    simp only [hM, ite_false] at key; linarith

/-- Lemma 8.13: no arrow `⇒_b` from a nonobtuse to an obtuse triangle. -/
lemma no_arrow_to_obtuse {T₁ T₀ : ι} (h : 𝐃.ArrowB T₁ T₀) (h₁ : ¬ 𝐃.IsObtuse T₁) :
    ¬ 𝐃.IsObtuse T₀ := fun h₀ ↦
  absurd (H.N_source_b (.inl ⟨h₀, h.1, h₁, H.longest_of_b h.2⟩)) (not_lt.2 h.2)

end ClusterHyps

end EdgeData

end PentagonPacking
