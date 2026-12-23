/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.NonobtuseClusters
public import AutoformalizationGuide.CaseStudy.PentagonPacking.ObtuseArea

/-!
# Structure of clusters, and the main inequality

Section 9 of Hales–Kusner (v010) and the end of the proof of Theorem 2.15, over
`EdgeData` satisfying `ClusterHyps`:

* `no_chain` (Lemma 9.5): there is no chain `⇒_b ⇒_b` of three distinct triangles;
* `cluster_eq` (Theorem 9.6): a cluster with an arrow `T₁ ⇒_b T₀` is
  `{T₀} ∪ {T | T ⇒_b T₀}`;
* `obtuse_main` (Theorem 9.8): the main inequality for clusters with an obtuse triangle;
* `exists_finset_mainInequality` (Theorem 2.15, inequality part): every cluster has at most
  four elements and satisfies the main inequality.
-/

@[expose] public section

namespace PentagonPacking

namespace EdgeData

variable {ι : Type*} {E : EdgeData ι}

open TriangleData

local notation "𝐃" => E.toTriangleData

/-- The number of edges of `T` of length at least `1.72`, as a sum of indicators. -/
noncomputable def lng (E : EdgeData ι) (T : ι) (k : Fin 3) : ℝ :=
  if 1.72 ≤ E.len T k then 1 else 0

lemma lng_cases (T : ι) (k : Fin 3) :
    (E.lng T k = 1 ∧ 1.72 ≤ E.len T k) ∨ (E.lng T k = 0) := by
  unfold lng; split_ifs with h
  · exact .inl ⟨rfl, h⟩
  · exact .inr rfl

namespace ClusterHyps

variable (H : E.ClusterHyps)
include H

/-! ### Triangles in the form used by the area estimates -/

lemma heronSq_enum_pos (T : ι) {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) :
    0 < heronSq (E.len T s ^ 2) (E.len T i ^ 2) (E.len T j ^ 2) := by
  have h := H.heronSq_pos T
  have e : heronSq (E.len T s ^ 2) (E.len T i ^ 2) (E.len T j ^ 2) =
      heronSq (E.len T 0 ^ 2) (E.len T 1 ^ 2) (E.len T 2 ^ 2) := by
    fin_cases s <;> fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | rfl
      | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; unfold heronSq; ring)
  rw [e]; exact h

lemma circumradius_enum (T : ι) {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) :
    E.len T s * E.len T i * E.len T j ≤ 8 * heron (E.len T s) (E.len T i) (E.len T j) := by
  have h := H.circumradius_le T
  rw [area_enum T h1 h2 h3] at h
  refine le_trans (le_of_eq ?_) h
  fin_cases s <;> fin_cases i <;> fin_cases j <;> simp at h1 h2 h3 <;> dsimp <;> ring

omit H in
lemma obtuse_enum {T : ι} (hT : 𝐃.IsObtuse T) {i j : Fin 3} (h1 : i ≠ E.long T)
    (h2 : j ≠ E.long T) (h3 : i ≠ j) (hpos : ∀ k, 0 < E.len T k) :
    E.len T i ^ 2 + E.len T j ^ 2 < E.len T (E.long T) ^ 2 := by
  obtain ⟨m, hm⟩ := hT
  -- The edge opposite to the obtuse angle is the unique longest edge.
  have hml : m = E.long T := by
    by_contra hne
    have hl := E.len_le_long T m
    have h5 : E.len T (E.long T) ^ 2 ≤ E.len T (m + 1) ^ 2 + E.len T (m + 2) ^ 2 := by
      have : E.long T = m + 1 ∨ E.long T = m + 2 := by
        generalize E.long T = l at *; clear hm hl h1 h2 h3; revert m l; decide
      rcases this with h | h <;> rw [h] <;> nlinarith [sq_nonneg (E.len T (m + 1)),
        sq_nonneg (E.len T (m + 2))]
    have := pow_le_pow_left₀ (hpos m).le hl 2
    linarith
  rw [hml] at hm
  have : (i = E.long T + 1 ∧ j = E.long T + 2) ∨ (i = E.long T + 2 ∧ j = E.long T + 1) := by
    generalize E.long T = l at *; clear hm hml; revert i j l; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- The data of an obtuse triangle used by the area estimates. -/
lemma obtuse_data {T : ι} (hT : 𝐃.IsObtuse T) {i j : Fin 3} (h1 : i ≠ E.long T)
    (h2 : j ≠ E.long T) (h3 : i ≠ j) :
    𝐃.area T = heron (E.len T (E.long T)) (E.len T i) (E.len T j) ∧ 0 < E.len T (E.long T) ∧
      E.len T i ^ 2 + E.len T j ^ 2 ≤ E.len T (E.long T) ^ 2 ∧
      E.len T (E.long T) * E.len T i * E.len T j ≤
        8 * heron (E.len T (E.long T)) (E.len T i) (E.len T j) :=
  ⟨area_enum T h1 h2 h3, H.len_pos _ _, (obtuse_enum hT h1 h2 h3 (H.len_pos T)).le,
    H.circumradius_enum T h1 h2 h3⟩

lemma obtuse_area {T : ι} (hT : 𝐃.IsObtuse T) : 0.968 ≤ 𝐃.area T := by
  obtain ⟨i, j, h1, h2, h3⟩ := exists_enum (E.long T)
  obtain ⟨ha, hx, ho, hR⟩ := H.obtuse_data hT h1 h2 h3
  rw [ha]; exact obtuse_k_k hx ho hR (H.le_len _ _) (H.le_len _ _)

/-- The Delaunay condition across the longest edge of `T'`, attached to `T₀` along `s`. -/
lemma delaunay_enum {T T₀ : ι} (hat : 𝐃.attach T = T₀) {i j k l : Fin 3} (h1 : i ≠ E.long T)
    (h2 : j ≠ E.long T) (h3 : i ≠ j) (h4 : k ≠ E.slot T) (h5 : l ≠ E.slot T) (h6 : k ≠ l) :
    0 ≤ (E.len T i ^ 2 + E.len T j ^ 2 - E.len T (E.long T) ^ 2) /
          (2 * E.len T i * E.len T j) +
        (E.len T₀ k ^ 2 + E.len T₀ l ^ 2 - E.len T (E.long T) ^ 2) /
          (2 * E.len T₀ k * E.len T₀ l) := by
  have h := H.delaunay T (E.long T)
  subst hat
  change 0 ≤ _ + (E.len (𝐃.attach T) (E.slot T + 1) ^ 2 + E.len (𝐃.attach T) (E.slot T + 2) ^ 2
    - _) / (2 * E.len (𝐃.attach T) (E.slot T + 1) * E.len (𝐃.attach T) (E.slot T + 2)) at h
  have c : ∀ a b m : Fin 3, a ≠ m → b ≠ m → a ≠ b →
      (a = m + 1 ∧ b = m + 2) ∨ (a = m + 2 ∧ b = m + 1) := by decide
  rcases c i j _ h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases c k l _ h4 h5 h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine h.trans (le_of_eq ?_) <;> ring_nf

/-- Remark 9.1: two obtuse Delaunay triangles do not share an edge that is longest on both. -/
lemma obtuse_slot_ne_long {T T₀ : ι} (hT : 𝐃.IsObtuse T) (h₀ : 𝐃.IsObtuse T₀)
    (hat : 𝐃.attach T = T₀) : E.slot T ≠ E.long T₀ := by
  intro hs
  obtain ⟨i, j, h1, h2, h3⟩ := exists_enum (E.long T)
  obtain ⟨k, l, h4, h5, h6⟩ := exists_enum (E.long T₀)
  have hd := H.delaunay_enum hat h1 h2 h3 (hs ▸ h4) (hs ▸ h5) h6
  have o1 := obtuse_enum hT h1 h2 h3 (H.len_pos T)
  have o2 := obtuse_enum h₀ h4 h5 h6 (H.len_pos T₀)
  have hlen : E.len T₀ (E.long T₀) = E.len T (E.long T) := by rw [← hs]; exact E.len_slot hat
  rw [hlen] at o2
  have p (T k) := H.len_pos T k
  have n1 := div_neg_of_neg_of_pos (sub_neg.2 o1)
    (mul_pos (mul_pos two_pos (p T i)) (p T j))
  have n2 := div_neg_of_neg_of_pos (sub_neg.2 o2)
    (mul_pos (mul_pos two_pos (p T₀ k)) (p T₀ l))
  linarith

/-! ### No chains (Lemmas 9.4 and 9.5) -/

omit H in
/-- For obtuse `T`, `n₋(T)` is at most the number of edges of length at least `1.72`, not
counting an edge shared with an obtuse triangle. -/
lemma obtuse_b_ge {T : ι} (hT : 𝐃.IsObtuse T) {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s)
    (h3 : i ≠ j) (hs : ¬ 𝐃.N (E.nb T s) T) :
    𝐃.area T - epsN * (E.lng T i + E.lng T j) ≤ 𝐃.b T := by
  classical
  rw [𝐃.b_of_isObtuse hT, E.nMinus_eq_sum 𝐃.N fun _ h ↦ h.attach_eq,
    sum_enum h1 h2 h3, ite_eq_right hs]
  have aux (k : Fin 3) : (if 𝐃.N (E.nb T k) T then (1 : ℝ) else 0) ≤ E.lng T k := by
    split_ifs with h
    · rw [lng, ite_eq_left (len_of_N h)]
    · unfold lng; split_ifs <;> norm_num
  have a1 := aux i; have a2 := aux j
  have := epsN_bounds.1
  nlinarith

/-- Lemma 9.4: the target of an obtuse triangle is not `b`-subcritical. -/
lemma obtuse_target_b {T₁ T₀ : ι} (h₁ : 𝐃.IsObtuse T₁) (hat : 𝐃.attach T₁ = T₀) :
    acrit < 𝐃.b T₀ := by
  by_cases h₀ : 𝐃.IsObtuse T₀
  swap; · exact H.obtuse_attach_b h₁ h₀ hat
  have hne := H.obtuse_slot_ne_long h₁ h₀ hat
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin 3, j ≠ E.long T₀ ∧ j ≠ E.slot T₁ := by
    generalize E.slot T₁ = s at *; generalize E.long T₀ = l at *; clear hat h₁ h₀
    revert s l; decide
  obtain ⟨ha, hx, ho, hR⟩ := H.obtuse_data h₀ hj1 hne hj2
  have hs : 2.288 ≤ E.len T₀ (E.slot T₁) := by
    rw [E.len_slot hat]; exact (H.obtuse_longest h₁).le
  have h := obtuse_k_r8 hx ho hR (H.le_len _ _) hs
  have hN : ¬ 𝐃.N (E.nb T₀ (E.slot T₁)) T₀ := by
    rw [E.nb_slot hat]; exact fun h ↦ h.not_isObtuse h₁
  have hb := obtuse_b_ge (E := E) h₀ hne.symm hj2 hj1.symm hN
  have eN := epsN_bounds.2
  have eN' := epsN_bounds.1
  have ac := acrit_bounds.2
  have l1 : ∀ k, E.lng T₀ k ≤ 1 := fun k ↦ by unfold lng; split_ifs <;> norm_num
  have := l1 (E.long T₀); have := l1 j
  rw [← ha] at h
  nlinarith

/-- Lemma 9.5: there is no chain of two arrows between three distinct triangles. -/
lemma no_chain {T₁ T₀ T : ι} (h10 : 𝐃.ArrowB T₁ T₀) (h0 : 𝐃.ArrowB T₀ T) : T₁ = T := by
  by_cases h₁ : 𝐃.IsObtuse T₁
  · exact absurd (H.obtuse_target_b h₁ h10.1) (not_lt.2 h0.2)
  · exact H.no_nonobtuse_chain h₁ (H.no_arrow_to_obtuse h10 h₁) h10 h0

/-- Theorem 9.6: a cluster containing an arrow `T₁ ⇒_b T₀`. -/
lemma cluster_eq {T₁ T₀ : ι} (h : 𝐃.ArrowB T₁ T₀) :
    𝐃.cluster T₀ = {T | T = T₀ ∨ 𝐃.ArrowB T T₀} := by
  -- The right side is closed under arrows in both directions.
  have closed : ∀ A B, 𝐃.ArrowB A B → ((A = T₀ ∨ 𝐃.ArrowB A T₀) ↔ (B = T₀ ∨ 𝐃.ArrowB B T₀)) := by
    intro A B hAB
    constructor
    · rintro (rfl | hA)
      · obtain rfl := H.no_chain h hAB; exact .inr h
      · exact .inl (hAB.1.symm.trans hA.1)
    · rintro (rfl | hB)
      · exact .inr hAB
      · exact .inl (H.no_chain hAB hB)
  ext T
  constructor
  · intro hT
    have : ∀ A B, Relation.EqvGen 𝐃.ArrowB A B →
        ((A = T₀ ∨ 𝐃.ArrowB A T₀) ↔ (B = T₀ ∨ 𝐃.ArrowB B T₀)) := by
      intro A B hAB
      induction hAB with
      | rel _ _ h => exact closed _ _ h
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (this _ _ hT).1 (.inl rfl)
  · rintro (rfl | hT)
    · exact .refl _
    · exact .symm _ _ (.rel _ _ hT)

omit H in
lemma cluster_eq_of_mem {T T' : ι} (h : T' ∈ 𝐃.cluster T) : 𝐃.cluster T = 𝐃.cluster T' := by
  ext S
  exact ⟨fun hS ↦ .trans _ _ _ (.symm _ _ h) hS, fun hS ↦ .trans _ _ _ h hS⟩

omit H in
/-- A cluster without arrows is a singleton. -/
lemma singleton_cluster {T : ι} (h : ∀ A B, 𝐃.ArrowB A B → A ∉ 𝐃.cluster T) :
    𝐃.cluster T = {T} := by
  have : ∀ A B, Relation.EqvGen 𝐃.ArrowB A B → A ∈ 𝐃.cluster T → A = B := by
    intro A B hAB
    induction hAB with
    | rel A B hr => exact fun hA ↦ absurd hA (h _ _ hr)
    | refl _ => exact fun _ ↦ rfl
    | symm A B hr ih => exact fun hA ↦ (ih (.trans _ _ _ hA (.symm _ _ hr))).symm
    | trans A B C h1 h2 ih₁ ih₂ => exact fun hA ↦ (ih₁ hA).trans (ih₂ (.trans _ _ _ hA h1))
  ext S
  exact ⟨fun hS ↦ (this _ _ hS (.refl _)).symm, by rintro rfl; exact .refl _⟩

/-! ### Clusters with an obtuse triangle (Theorem 9.8) -/

/-- Lemma 9.7: in a cluster with an obtuse triangle, all sources of arrows are obtuse. -/
lemma obtuse_source {T₀ : ι} (hob : 𝐃.IsObtuse T₀ ∨ ∃ T, 𝐃.ArrowB T T₀ ∧ 𝐃.IsObtuse T) {T : ι}
    (h : 𝐃.ArrowB T T₀) : 𝐃.IsObtuse T := by
  by_contra hT
  have h₀ := H.no_arrow_to_obtuse h hT
  obtain ⟨S, hS, hSo⟩ := hob.resolve_left h₀
  refine absurd (H.N_source_b (Tp := T) (Tm := T₀) (.inr ⟨h₀, h.1, hT, H.longest_of_b h.2, S, hSo,
    hS.1, ?_⟩)) (not_lt.2 h.2)
  have := hS.2
  rw [𝐃.b_of_isObtuse hSo, 𝐃.nMinus_N_of_isObtuse hSo] at this
  linarith

omit H in
lemma lng_le_one (T : ι) (k : Fin 3) : E.lng T k ≤ 1 := by unfold lng; split_ifs <;> norm_num

omit H in
lemma lng_nonneg (T : ι) (k : Fin 3) : 0 ≤ E.lng T k := by unfold lng; split_ifs <;> norm_num

omit H in
/-- `b` of an obtuse triangle attached to `T₀`; `i, j` are its two short edges. -/
lemma obtuse_peripheral_b [∀ a b, Decidable (𝐃.N a b)] {T T₀ : ι} (hT : 𝐃.IsObtuse T)
    (hat : 𝐃.attach T = T₀) {i j : Fin 3} (h1 : i ≠ E.long T) (h2 : j ≠ E.long T) (h3 : i ≠ j) :
    𝐃.area T - epsN * ((if 𝐃.N T₀ T then 1 else 0) + E.lng T i + E.lng T j) ≤ 𝐃.b T := by
  rw [𝐃.b_of_isObtuse hT, E.nMinus_eq_sum 𝐃.N fun _ h ↦ h.attach_eq, sum_enum h1 h2 h3,
    show E.nb T (E.long T) = T₀ from hat]
  have aux (k : Fin 3) : (if 𝐃.N (E.nb T k) T then (1 : ℝ) else 0) ≤ E.lng T k := by
    split_ifs with h
    · rw [lng, ite_eq_left (len_of_N h)]
    · exact lng_nonneg _ _
  have a1 := aux i; have a2 := aux j
  have := epsN_bounds.1
  nlinarith

/-- The contribution of an edge of the centre `T₀` to `n₋` and `m₋`. -/
lemma center_edge [∀ a b, Decidable (𝐃.N a b)] [∀ a b, Decidable (𝐃.M a b)] (T₀ : ι) (k : Fin 3) :
    epsN * (if 𝐃.N (E.nb T₀ k) T₀ then 1 else 0) + epsM * (if 𝐃.M (E.nb T₀ k) T₀ then 1 else 0) ≤
      epsN * E.lng T₀ k := by
  have eN := epsN_bounds.1
  have eM : epsM = 0.008 := rfl
  by_cases hN : 𝐃.N (E.nb T₀ k) T₀
  · have hM : ¬ 𝐃.M (E.nb T₀ k) T₀ := fun h ↦ h.1 hN
    rw [ite_eq_left hN, ite_eq_right hM, lng, ite_eq_left (len_of_N hN)]; linarith
  · by_cases hM : 𝐃.M (E.nb T₀ k) T₀
    · rw [ite_eq_right hN, ite_eq_left hM, lng, ite_eq_left (by linarith [H.len_of_M hM])]; linarith
    · rw [ite_eq_right hN, ite_eq_right hM]; nlinarith [lng_nonneg (E := E) T₀ k]

/-- Two alternatives for an obtuse triangle attached to a nonobtuse `T₀`, according to its
circumradius, as in Cases 2 and 3 of the proof of Theorem 9.8. -/
lemma obtuse_peripheral [∀ a b, Decidable (𝐃.N a b)] {T T₀ : ι} (hT : 𝐃.IsObtuse T)
    (hat : 𝐃.attach T = T₀) : ∃ l : ℝ, l ≤ 2 ∧
      𝐃.area T - epsN * ((if 𝐃.N T₀ T then 1 else 0) + l) ≤ 𝐃.b T ∧ 0.968 ≤ 𝐃.area T ∧
      (1.08 + epsN * l ≤ 𝐃.area T ∨
        (¬ 𝐃.IsObtuse T₀ → 4 * 1.7 * 𝐃.area T₀ ≤ E.len T₀ 0 * E.len T₀ 1 * E.len T₀ 2)) := by
  obtain ⟨i, j, h1, h2, h3⟩ := exists_enum (E.long T)
  obtain ⟨ha, hx, ho, hR⟩ := H.obtuse_data hT h1 h2 h3
  have eN := epsN_bounds
  refine ⟨E.lng T i + E.lng T j, by linarith [lng_le_one (E := E) T i, lng_le_one (E := E) T j],
    by have := obtuse_peripheral_b (E := E) hT hat h1 h2 h3; rwa [add_assoc] at this,
    H.obtuse_area hT, ?_⟩
  by_cases hr : E.len T (E.long T) * E.len T i * E.len T j ≤
      4 * 1.7 * heron (E.len T (E.long T)) (E.len T i) (E.len T j)
  · left
    have k0 := obtuse_k_k_17 hx ho hr (H.le_len _ _) (H.le_len _ _)
    rw [ha]
    rcases lng_cases (E := E) T i with ⟨ei, hi⟩ | ei <;>
      rcases lng_cases (E := E) T j with ⟨ej, hj⟩ | ej <;> rw [ei, ej]
    · have := obtuse_k_172_17 hx ho hr (H.le_len _ _) hj; linarith
    · have := obtuse_k_172_17 (a := E.len T j) (b := E.len T i) hx (by linarith)
        (by rw [heron_swap]; linarith) (H.le_len _ _) hi
      rw [heron_swap] at this; linarith
    · have := obtuse_k_172_17 hx ho hr (H.le_len _ _) hj; linarith
    · linarith
  · right
    intro h₀
    obtain ⟨k, l, h4, h5, h6⟩ := exists_enum (E.slot T)
    have hl : E.len T₀ (E.slot T) = E.len T (E.long T) := E.len_slot hat
    have hS := H.heronSq_enum_pos T₀ h4 h5 h6
    rw [hl] at hS
    have := radius_transfer (r := 1.7) (H.len_pos T i) (H.len_pos T j) (H.len_pos T₀ k)
      (H.len_pos T₀ l) (by norm_num) ho hS.le (H.delaunay_enum hat h1 h2 h3 h4 h5 h6)
      (by linarith)
    rw [← hl, ← area_enum T₀ h4 h5 h6] at this
    refine this.trans (le_of_eq ?_)
    generalize E.slot T = s at *
    clear hat hl hS this
    fin_cases s <;> fin_cases k <;> fin_cases l <;> simp at h4 h5 h6 <;> dsimp <;> ring

/-- `b(T₀)` for the centre of a cluster; `P` is the set of edges with an attached obtuse
triangle. -/
lemma obtuse_center_b [∀ a b, Decidable (𝐃.N a b)] [∀ a, Decidable (𝐃.IsObtuse a)]
    {T₀ : ι} {s i j : Fin 3} (h1 : i ≠ s)
    (h2 : j ≠ s) (h3 : i ≠ j) (hs : 𝐃.IsObtuse (E.nb T₀ s)) :
    𝐃.area T₀ + epsN * (if 𝐃.N T₀ (𝐃.attach T₀) then 1 else 0) -
      epsN * ((if 𝐃.IsObtuse (E.nb T₀ i) then 0 else E.lng T₀ i) +
        (if 𝐃.IsObtuse (E.nb T₀ j) then 0 else E.lng T₀ j)) ≤ 𝐃.b T₀ := by
  classical
  have key := b_ge_sum (E := E) T₀ h1 h2 h3
  have hN {k} (h : 𝐃.IsObtuse (E.nb T₀ k)) : ¬ 𝐃.N (E.nb T₀ k) T₀ := fun h' ↦ h'.not_isObtuse h
  have hM {k} (h : 𝐃.IsObtuse (E.nb T₀ k)) : ¬ 𝐃.M (E.nb T₀ k) T₀ :=
    fun h' ↦ (𝐃.M_nonobtuse h').1 h
  have p2 : (0 : ℝ) ≤ epsM * nPlus 𝐃.M T₀ := by
    have : (0 : ℝ) ≤ nPlus 𝐃.M T₀ := Nat.cast_nonneg _
    have eM : epsM = 0.008 := rfl
    rw [eM]; linarith
  have edge (k : Fin 3) : epsN * (if 𝐃.N (E.nb T₀ k) T₀ then 1 else 0) +
      epsM * (if 𝐃.M (E.nb T₀ k) T₀ then 1 else 0) ≤
        epsN * (if 𝐃.IsObtuse (E.nb T₀ k) then 0 else E.lng T₀ k) := by
    by_cases h : 𝐃.IsObtuse (E.nb T₀ k)
    · rw [ite_eq_right (hN h), ite_eq_right (hM h), ite_eq_left h]; simp
    · rw [ite_eq_right h]; exact H.center_edge T₀ k
  have ei := edge i
  have ej := edge j
  rw [ite_eq_right (hN hs), ite_eq_right (hM hs), nPlus_N] at key
  simp only [zero_add] at key
  linarith

omit H in
/-- At most one attached triangle receives the pair `(T₀, attach T₀) ∈ 𝒩`. -/
lemma sum_N_le [∀ a b, Decidable (𝐃.N a b)] (T₀ : ι) {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s)
    (h3 : i ≠ j) :
    ((if 𝐃.N T₀ (E.nb T₀ s) then 1 else 0) + (if 𝐃.N T₀ (E.nb T₀ i) then 1 else 0) +
      (if 𝐃.N T₀ (E.nb T₀ j) then 1 else 0) : ℝ) ≤ if 𝐃.N T₀ (𝐃.attach T₀) then 1 else 0 := by
  have uniq {k l : Fin 3} (hk : 𝐃.N T₀ (E.nb T₀ k)) (hl : 𝐃.N T₀ (E.nb T₀ l)) : k = l :=
    E.nb_injective _ (hk.attach_eq.symm.trans hl.attach_eq)
  have imp {k} (hk : 𝐃.N T₀ (E.nb T₀ k)) : 𝐃.N T₀ (𝐃.attach T₀) := by rwa [hk.attach_eq]
  by_cases a : 𝐃.N T₀ (E.nb T₀ s) <;> by_cases b : 𝐃.N T₀ (E.nb T₀ i) <;>
    by_cases c : 𝐃.N T₀ (E.nb T₀ j)
  all_goals first
    | exact absurd (uniq a b) h1.symm
    | exact absurd (uniq a c) h2.symm
    | exact absurd (uniq b c) h3
    | (rw [ite_eq_left (imp a)]; simp only [a, b, c, ite_true, ite_false]; norm_num)
    | (rw [ite_eq_left (imp b)]; simp only [a, b, c, ite_true, ite_false]; norm_num)
    | (rw [ite_eq_left (imp c)]; simp only [a, b, c, ite_true, ite_false]; norm_num)
    | (simp only [a, b, c, ite_false]; split_ifs <;> norm_num)

section

variable {T₀ : ι} {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j)
include h1 h2 h3

omit h1 h2 h3 in
lemma len_of_obtuse {k : Fin 3} (a : E.toTriangleData.ArrowB (E.nb T₀ k) T₀)
    (o : E.toTriangleData.IsObtuse (E.nb T₀ k)) : 2.288 ≤ E.len T₀ k := by
  rw [E.len_of_attach_nb a.1]; exact (H.obtuse_longest o).le

/-- Case 3: a nonobtuse triangle with three obtuse triangles attached. -/
lemma obtuse_four (h₀ : ¬ E.toTriangleData.IsObtuse T₀)
    (hall : ∀ k, 𝐃.ArrowB (E.nb T₀ k) T₀ ∧ 𝐃.IsObtuse (E.nb T₀ k)) :
    4 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) + 𝐃.b (E.nb T₀ i) + 𝐃.b (E.nb T₀ j) := by
  classical
  have eN := epsN_bounds
  have ac := acrit_bounds.2
  have hb := H.obtuse_center_b h1 h2 h3 (hall s).2
  rw [ite_eq_left (hall i).2, ite_eq_left (hall j).2] at hb
  have hn := sum_N_le (E := E) T₀ h1 h2 h3
  have hl k := H.len_of_obtuse (hall k).1 (hall k).2
  have hNO := E.nonobtuse_enum h₀ h1 h2 h3
  have ha := area_enum (E := E) T₀ h1 h2 h3
  have a0 : 2.266 < 𝐃.area T₀ := by
    rw [ha]
    exact lt_heron hNO (hl _) (hl _) (hl _) (by norm_num) (by norm_num) (by norm_num)
      (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)
  have rad (h : 4 * 1.7 * 𝐃.area T₀ ≤ E.len T₀ 0 * E.len T₀ 1 * E.len T₀ 2) :
      2.6 ≤ 𝐃.area T₀ :=
    nonobtuse_radius (m := 2.288) (r := 1.7) (u := 7) (E.nonobtuse_enum h₀ (s := 0) (i := 1)
      (j := 2) (by decide) (by decide) (by decide)) (by norm_num) (hl _) (hl _) (hl _)
      (by norm_num) (by norm_num) (H.heronSq_pos T₀) h (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨ls, ls2, bs, ms, cs⟩ := H.obtuse_peripheral (hall s).2 (hall s).1.1
  obtain ⟨li, li2, bi, mi, ci⟩ := H.obtuse_peripheral (hall i).2 (hall i).1.1
  obtain ⟨lj, lj2, bj, mj, cj⟩ := H.obtuse_peripheral (hall j).2 (hall j).1.1
  have hn' := mul_le_mul_of_nonneg_left hn epsN_nonneg
  have us := mul_le_mul_of_nonneg_left ls2 epsN_nonneg
  have ui := mul_le_mul_of_nonneg_left li2 epsN_nonneg
  have uj := mul_le_mul_of_nonneg_left lj2 epsN_nonneg
  by_cases hr : 4 * 1.7 * 𝐃.area T₀ ≤ E.len T₀ 0 * E.len T₀ 1 * E.len T₀ 2
  · have := rad hr; linarith
  · have c1 := cs.resolve_right fun h ↦ hr (h h₀)
    have c2 := ci.resolve_right fun h ↦ hr (h h₀)
    have c3 := cj.resolve_right fun h ↦ hr (h h₀)
    linarith

/-- Case 2: a nonobtuse triangle with two obtuse triangles attached. -/
lemma obtuse_three_nonobtuse (h₀ : ¬ E.toTriangleData.IsObtuse T₀)
    (as : 𝐃.ArrowB (E.nb T₀ s) T₀) (os : 𝐃.IsObtuse (E.nb T₀ s))
    (ai : 𝐃.ArrowB (E.nb T₀ i) T₀) (oi : 𝐃.IsObtuse (E.nb T₀ i)) :
    3 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) + 𝐃.b (E.nb T₀ i) := by
  classical
  have eN := epsN_bounds
  have ac := acrit_bounds.2
  have hb := H.obtuse_center_b h1 h2 h3 os
  rw [ite_eq_left oi] at hb
  have hj0 : (if 𝐃.IsObtuse (E.nb T₀ j) then 0 else E.lng T₀ j) ≤ E.lng T₀ j := by
    split_ifs
    · exact lng_nonneg _ _
    · exact le_rfl
  have hn := sum_N_le (E := E) T₀ h1 h2 h3
  have hj1 : (0 : ℝ) ≤ if 𝐃.N T₀ (E.nb T₀ j) then 1 else 0 := by split_ifs <;> norm_num
  have ls := H.len_of_obtuse as os
  have li := H.len_of_obtuse ai oi
  have hNO := E.nonobtuse_enum h₀ h1 h2 h3
  have ha := area_enum (E := E) T₀ h1 h2 h3
  have a0 : 1.73 + epsN * E.lng T₀ j < 𝐃.area T₀ := by
    rw [ha]
    rcases lng_cases (E := E) T₀ j with ⟨e, h⟩ | e <;> rw [e]
    · have : 1.82 < heron (E.len T₀ s) (E.len T₀ i) (E.len T₀ j) :=
        lt_heron hNO ls li h (by norm_num) (by norm_num) (by norm_num)
          (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)
      linarith
    · have : 1.73 < heron (E.len T₀ s) (E.len T₀ i) (E.len T₀ j) :=
        lt_heron hNO ls li (H.le_len _ j) (by norm_num) (by norm_num) (by norm_num)
          (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)
      linarith
  have rad (h : 4 * 1.7 * 𝐃.area T₀ ≤ E.len T₀ 0 * E.len T₀ 1 * E.len T₀ 2) :
      2.3 ≤ 𝐃.area T₀ :=
    nonobtuse_radius (m := 1.618) (r := 1.7) (u := 7) (E.nonobtuse_enum h₀ (s := 0) (i := 1)
      (j := 2) (by decide) (by decide) (by decide)) (by norm_num) (H.le_len _ _) (H.le_len _ _)
      (H.le_len _ _) (by norm_num) (by norm_num) (H.heronSq_pos T₀) h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨ls, ls2, bs, ms, cs⟩ := H.obtuse_peripheral os as.1
  obtain ⟨li, li2, bi, mi, ci⟩ := H.obtuse_peripheral oi ai.1
  have hn' := mul_le_mul_of_nonneg_left hn epsN_nonneg
  have us := mul_le_mul_of_nonneg_left ls2 epsN_nonneg
  have ui := mul_le_mul_of_nonneg_left li2 epsN_nonneg
  have uj := mul_le_mul_of_nonneg_left (lng_le_one (E := E) T₀ j) epsN_nonneg
  have uj' := mul_le_mul_of_nonneg_left hj0 epsN_nonneg
  have uj'' := mul_nonneg epsN_nonneg hj1
  by_cases hr : 4 * 1.7 * 𝐃.area T₀ ≤ E.len T₀ 0 * E.len T₀ 1 * E.len T₀ 2
  · have := rad hr; linarith
  · have c1 := cs.resolve_right fun h ↦ hr (h h₀)
    have c2 := ci.resolve_right fun h ↦ hr (h h₀)
    linarith

/-- Case 1: a nonobtuse triangle with one obtuse triangle attached. -/
lemma obtuse_two_nonobtuse (h₀ : ¬ E.toTriangleData.IsObtuse T₀)
    (as : 𝐃.ArrowB (E.nb T₀ s) T₀) (os : 𝐃.IsObtuse (E.nb T₀ s)) :
    2 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) := by
  classical
  have eN := epsN_bounds
  have ac := acrit_bounds.2
  have hb := H.obtuse_center_b h1 h2 h3 os
  have hle (k) : (if 𝐃.IsObtuse (E.nb T₀ k) then 0 else E.lng T₀ k) ≤ E.lng T₀ k := by
    split_ifs
    · exact lng_nonneg _ _
    · exact le_rfl
  have hn := sum_N_le (E := E) T₀ h1 h2 h3
  have hN0 (k) : (0 : ℝ) ≤ if 𝐃.N T₀ (E.nb T₀ k) then 1 else 0 := by split_ifs <;> norm_num
  obtain ⟨T, hTe⟩ : ∃ T, T = E.nb T₀ s := ⟨_, rfl⟩
  have hsl : E.slot T = s := by
    rw [hTe]
    exact E.nb_injective _ (E.nb_slot as.1)
  rw [← hTe] at as os hn ⊢
  obtain ⟨k, l, h4, h5, h6⟩ := exists_enum (E.long T)
  obtain ⟨ha, hx, ho, hR⟩ := H.obtuse_data os h4 h5 h6
  have hbT := obtuse_peripheral_b (E := E) os as.1 h4 h5 h6
  have hl : E.len T₀ s = E.len T (E.long T) := by rw [← hsl]; exact E.len_slot as.1
  have hd := H.delaunay_enum as.1 h4 h5 h6 (hsl ▸ h1) (hsl ▸ h2) h3
  have ha₀ := area_enum (E := E) T₀ h1 h2 h3
  have hNO := E.nonobtuse_enum h₀ h1 h2 h3
  have hS0 := H.heronSq_enum_pos T₀ h1 h2 h3
  rw [hl] at ha₀ hNO hS0
  have key := quad_bound (H.le_len T k) (H.le_len T l) (H.le_len T₀ i) (H.le_len T₀ j)
    (show 2.288 ≤ E.len T (E.long T) from (H.obtuse_longest os).le) ho hNO
      (H.heronSq_enum_pos T h4 h5 h6).le hS0.le hd hR
    (lng_cases (E := E) T k) (lng_cases (E := E) T l) (lng_cases (E := E) T₀ i)
    (lng_cases (E := E) T₀ j)
  rw [← ha, ← ha₀] at key
  have hn' := mul_le_mul_of_nonneg_left hn epsN_nonneg
  have u1 := mul_le_mul_of_nonneg_left (hle i) epsN_nonneg
  have u2 := mul_le_mul_of_nonneg_left (hle j) epsN_nonneg
  have u3 := mul_nonneg epsN_nonneg (hN0 i)
  have u4 := mul_nonneg epsN_nonneg (hN0 j)
  have u5 : epsN * (E.lng T k + E.lng T l + E.lng T₀ i + E.lng T₀ j) ≤
      0.053365 * (E.lng T k + E.lng T l + E.lng T₀ i + E.lng T₀ j) := by
    refine mul_le_mul_of_nonneg_right eN.2.le ?_
    linarith [lng_nonneg (E := E) T k, lng_nonneg (E := E) T l, lng_nonneg (E := E) T₀ i,
      lng_nonneg (E := E) T₀ j]
  linarith

/-- Case 4: an obtuse triangle with one obtuse triangle attached. -/
lemma obtuse_two_obtuse (h₀ : E.toTriangleData.IsObtuse T₀)
    (as : 𝐃.ArrowB (E.nb T₀ s) T₀) (os : 𝐃.IsObtuse (E.nb T₀ s)) :
    2 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) := by
  classical
  have eN := epsN_bounds
  have ac := acrit_bounds.2
  have hb := obtuse_b_ge (E := E) h₀ h1 h2 h3 fun h ↦ h.not_isObtuse os
  obtain ⟨T, hTe⟩ : ∃ T, T = E.nb T₀ s := ⟨_, rfl⟩
  have hsl : E.slot T = s := by
    rw [hTe]; exact E.nb_injective _ (E.nb_slot as.1)
  rw [← hTe] at as os ⊢
  obtain ⟨k, l, h4, h5, h6⟩ := exists_enum (E.long T)
  obtain ⟨ha, hx, ho, hR⟩ := H.obtuse_data os h4 h5 h6
  have hbT := obtuse_peripheral_b (E := E) os as.1 h4 h5 h6
  rw [ite_eq_right fun h ↦ h.not_isObtuse h₀] at hbT
  have hl : E.len T₀ s = E.len T (E.long T) := by rw [← hsl]; exact E.len_slot as.1
  have hne : s ≠ E.long T₀ := hsl ▸ H.obtuse_slot_ne_long os h₀ as.1
  obtain ⟨m, hm1, hm2⟩ : ∃ m : Fin 3, m ≠ E.long T₀ ∧ m ≠ s := by
    generalize E.long T₀ = l at *; clear * -; revert s l; decide
  obtain ⟨ha₀, hx₀, ho₀, hR₀⟩ := H.obtuse_data h₀ hm1 hne hm2
  have := lng_le_one (E := E) T₀ i; have := lng_le_one (E := E) T₀ j
  have := lng_le_one (E := E) T k; have := lng_le_one (E := E) T l
  have hs : 2.288 ≤ E.len T₀ s := hl ▸ (H.obtuse_longest os).le
  have e1 := mul_le_mul_of_nonneg_left (by linarith : E.lng T₀ i + E.lng T₀ j ≤ 2) epsN_nonneg
  have e2 := mul_le_mul_of_nonneg_left (by linarith : 0 + E.lng T k + E.lng T l ≤ 2) epsN_nonneg
  by_cases h255 : 2.55 ≤ E.len T₀ s
  · have a1 := obtuse_k_255 hx₀ ho₀ hR₀ (H.le_len _ _) h255
    have a2 := H.obtuse_area os
    rw [← ha₀] at a1
    linarith
  · push Not at h255
    have a1 := obtuse_k_r8 hx₀ ho₀ hR₀ (H.le_len _ _) hs
    have a2 := obtuse_short_base hx (hl ▸ h255.le) (H.le_len T k) (H.le_len T l) ho
    rw [← ha₀] at a1
    rw [← ha] at a2
    linarith

/-- Case 5: an obtuse triangle with two obtuse triangles attached. -/
lemma obtuse_three_obtuse (h₀ : E.toTriangleData.IsObtuse T₀)
    (as : 𝐃.ArrowB (E.nb T₀ s) T₀) (os : 𝐃.IsObtuse (E.nb T₀ s))
    (ai : 𝐃.ArrowB (E.nb T₀ i) T₀) (oi : 𝐃.IsObtuse (E.nb T₀ i)) :
    3 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) + 𝐃.b (E.nb T₀ i) := by
  classical
  have eN := epsN_bounds
  have ac := acrit_bounds.2
  have hb := obtuse_b_ge (E := E) h₀ h1 h2 h3 fun h ↦ h.not_isObtuse os
  have ne (k : Fin 3) (ak : 𝐃.ArrowB (E.nb T₀ k) T₀) (ok : 𝐃.IsObtuse (E.nb T₀ k)) :
      k ≠ E.long T₀ := by
    have := H.obtuse_slot_ne_long ok h₀ ak.1
    rwa [E.nb_injective _ (E.nb_slot ak.1)] at this
  obtain ⟨ha₀, hx₀, ho₀, hR₀⟩ := H.obtuse_data h₀ (ne i ai oi) (ne s as os) h1
  have a0 := obtuse_r8_r8 hx₀ ho₀ hR₀ (H.len_of_obtuse ai oi) (H.len_of_obtuse as os)
  rw [← ha₀] at a0
  have per (k : Fin 3) (ak : 𝐃.ArrowB (E.nb T₀ k) T₀) (ok : 𝐃.IsObtuse (E.nb T₀ k)) :
      0.968 - epsN * 2 ≤ 𝐃.b (E.nb T₀ k) := by
    obtain ⟨l, l2, bl, ml, -⟩ := H.obtuse_peripheral ok ak.1
    rw [ite_eq_right fun h ↦ h.not_isObtuse h₀, zero_add] at bl
    have := mul_le_mul_of_nonneg_left l2 epsN_nonneg
    linarith
  have := per s as os; have := per i ai oi
  have := lng_le_one (E := E) T₀ i; have := lng_le_one (E := E) T₀ j
  have e1 := mul_le_mul_of_nonneg_left (by linarith : E.lng T₀ i + E.lng T₀ j ≤ 2) epsN_nonneg
  linarith

end

/-- **Theorem 2.15** over edge-length data. Every cluster has at most four elements, and satisfies
the strict main inequality with constant `a_crit`, unless it is a dimer pair. -/
theorem exists_finset_strict_or_dimer (T : ι) :
    ∃ C : Finset ι, (C : Set ι) = 𝐃.cluster T ∧ C.card ≤ 4 ∧
      (acrit * C.card < ∑ S ∈ C, 𝐃.b S ∨
        ∃ T₁ T₀, 𝐃.IsDimerPair T₁ T₀ ∧ ∀ S, S ∈ C ↔ S = T₁ ∨ S = T₀) := by
  classical
  by_cases hex : ∃ A B, 𝐃.ArrowB A B ∧ A ∈ 𝐃.cluster T
  swap
  · -- Singletons (Lemma 8.2).
    push Not at hex
    have hs := singleton_cluster (E := E) hex
    refine ⟨{T}, by rw [hs]; simp, by simp, ?_⟩
    have : acrit < 𝐃.b T := by
      by_contra! hle
      exact hex T _ ⟨rfl, hle⟩ (.refl _)
    left; simpa using this
  obtain ⟨A, T₀, hA, hmem⟩ := hex
  have hcl : 𝐃.cluster T = {S | S = T₀ ∨ 𝐃.ArrowB S T₀} := by
    rw [← H.cluster_eq hA]
    exact cluster_eq_of_mem (.trans _ _ _ hmem (.rel _ _ hA))
  -- The triangles attached to `T₀` by `⇒_b`, indexed by edges of `T₀`.
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 3), ∀ k, k ∈ P ↔ 𝐃.ArrowB (E.nb T₀ k) T₀ :=
    ⟨Finset.univ.filter fun k ↦ 𝐃.ArrowB (E.nb T₀ k) T₀, by simp⟩
  have hnot : T₀ ∉ P.image (E.nb T₀) := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun k _ h ↦ E.nb_ne _ _ h
  refine ⟨insert T₀ (P.image (E.nb T₀)), ?_, ?_, ?_⟩
  · rw [hcl]; ext S
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Set.mem_ofPred_eq]
    refine or_congr_right ⟨?_, fun h ↦ ⟨E.slot S, ?_, E.nb_slot h.1⟩⟩
    · rintro ⟨k, hk, rfl⟩; exact (hP k).1 hk
    · rw [hP, E.nb_slot h.1]; exact h
  · refine (Finset.card_insert_le _ _).trans ?_
    have := (Finset.card_image_le (s := P) (f := E.nb T₀)).trans (Finset.card_le_univ P)
    rw [Fintype.card_fin] at this; omega
  by_cases hd : ∃ s, (∀ k, k ∈ P ↔ k = s) ∧ 𝐃.IsDimerPair (E.nb T₀ s) T₀
  · obtain ⟨s, hs, hD⟩ := hd
    refine .inr ⟨_, _, hD, fun S ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_image, hs, exists_eq_left]
    exact or_comm.trans (or_congr_left eq_comm)
  left
  rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot,
    Finset.card_image_of_injective _ (E.nb_injective T₀),
    Finset.sum_image fun _ _ _ _ h ↦ E.nb_injective _ h]
  have hA' : E.slot A ∈ P := by rw [hP, E.nb_slot hA.1]; exact hA
  have hO : (∀ S, 𝐃.ArrowB S T₀ → 𝐃.IsObtuse S) ∨
      (¬ 𝐃.IsObtuse T₀ ∧ ∀ S, 𝐃.ArrowB S T₀ → ¬ 𝐃.IsObtuse S) := by
    by_cases h : 𝐃.IsObtuse T₀ ∨ ∃ S, 𝐃.ArrowB S T₀ ∧ 𝐃.IsObtuse S
    · exact .inl fun S hS ↦ H.obtuse_source h hS
    · push Not at h; exact .inr h
  -- Bounds for one, two and three attached triangles.
  have B1 {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) (hs : s ∈ P) (hi : i ∉ P)
      (hj : j ∉ P) : 2 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) := by
    have hD : ¬ 𝐃.IsDimerPair (E.nb T₀ s) T₀ := fun hD ↦ hd ⟨s, fun k ↦ by
      rcases enum_cases h1 h2 h3 k with rfl | rfl | rfl
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hs⟩
      · exact ⟨fun h ↦ absurd h hi, fun h ↦ absurd h h1⟩
      · exact ⟨fun h ↦ absurd h hj, fun h ↦ absurd h h2⟩, hD⟩
    rw [hP] at hs hi hj
    rcases hO with h | ⟨h₀, h⟩
    · by_cases h₀ : 𝐃.IsObtuse T₀
      · exact H.obtuse_two_obtuse h1 h2 h3 h₀ hs (h _ hs)
      · exact H.obtuse_two_nonobtuse h1 h2 h3 h₀ hs (h _ hs)
    · exact (H.nonobtuse_two h₀ h h1 h2 h3 hs hi hj).resolve_right hD
  have B2 {s i j : Fin 3} (h1 : i ≠ s) (h2 : j ≠ s) (h3 : i ≠ j) (hs : s ∈ P) (hi : i ∈ P)
      (hj : j ∉ P) : 3 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ s) + 𝐃.b (E.nb T₀ i) := by
    rw [hP] at hs hi hj
    rcases hO with h | ⟨h₀, h⟩
    · by_cases h₀ : 𝐃.IsObtuse T₀
      · exact H.obtuse_three_obtuse h1 h2 h3 h₀ hs (h _ hs) hi (h _ hi)
      · exact H.obtuse_three_nonobtuse h1 h2 h3 h₀ hs (h _ hs) hi (h _ hi)
    · exact H.nonobtuse_three h₀ h h2.symm h3 h1.symm hj hs hi
  have B3 (h' : ∀ k, k ∈ P) :
      4 * acrit < 𝐃.b T₀ + 𝐃.b (E.nb T₀ 0) + 𝐃.b (E.nb T₀ 1) + 𝐃.b (E.nb T₀ 2) := by
    simp only [hP] at h'
    rcases hO with h | ⟨h₀, h⟩
    · by_cases h₀ : 𝐃.IsObtuse T₀
      · exact absurd rfl (by
          have := H.obtuse_slot_ne_long (h _ (h' (E.long T₀))) h₀ (h' (E.long T₀)).1
          rwa [E.nb_injective _ (E.nb_slot (h' (E.long T₀)).1)] at this)
      · exact H.obtuse_four (by decide) (by decide) (by decide) h₀ fun k ↦ ⟨h' k, h _ (h' k)⟩
    · exact H.nonobtuse_four h₀ h (by decide) (by decide) (by decide) (h' 0) (h' 1) (h' 2)
  clear hO hcl hnot hmem
  have hPcard : ∑ k ∈ P, 𝐃.b (E.nb T₀ k) = ∑ k, if k ∈ P then 𝐃.b (E.nb T₀ k) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hPc : (P.card : ℝ) = ∑ k, if k ∈ P then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
  push_cast
  rw [hPcard, hPc, Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases m0 : (0 : Fin 3) ∈ P <;> by_cases m1 : (1 : Fin 3) ∈ P <;>
    by_cases m2 : (2 : Fin 3) ∈ P <;> simp only [m0, m1, m2, ite_true, ite_false]
  · linarith [B3 fun k ↦ by fin_cases k <;> assumption]
  · linarith [B2 (s := 0) (i := 1) (j := 2) (by decide) (by decide) (by decide) m0 m1 m2]
  · linarith [B2 (s := 0) (i := 2) (j := 1) (by decide) (by decide) (by decide) m0 m2 m1]
  · linarith [B1 (s := 0) (i := 1) (j := 2) (by decide) (by decide) (by decide) m0 m1 m2]
  · linarith [B2 (s := 1) (i := 2) (j := 0) (by decide) (by decide) (by decide) m1 m2 m0]
  · linarith [B1 (s := 1) (i := 0) (j := 2) (by decide) (by decide) (by decide) m1 m0 m2]
  · linarith [B1 (s := 2) (i := 0) (j := 1) (by decide) (by decide) (by decide) m2 m0 m1]
  · exfalso
    generalize E.slot A = k at hA'
    fin_cases k <;> contradiction

/-- **Theorem 2.15**, inequality part, over edge-length data. Every cluster has at most four
elements, and satisfies the main inequality with constant `a_crit`. -/
theorem exists_finset_mainInequality (T : ι) :
    ∃ C : Finset ι, (C : Set ι) = 𝐃.cluster T ∧ C.card ≤ 4 ∧ 𝐃.MainInequality acrit C := by
  classical
  obtain ⟨C, h1, h2, h | ⟨T₁, T₀, hD, hC⟩⟩ := H.exists_finset_strict_or_dimer T
  · exact ⟨C, h1, h2, h.le⟩
  · refine ⟨C, h1, h2, ?_⟩
    have hne : T₁ ≠ T₀ := fun h ↦ E.nb_ne _ _ (hD.2.2.1.trans h.symm)
    obtain rfl : C = {T₁, T₀} := by ext S; simp [hC S]
    rw [MainInequality, Finset.card_pair hne, Finset.sum_pair hne, H.dimer_b hD,
      H.dimer_b (H.dimer_symm hD), (H.dimer _ _ hD).1, (H.dimer _ _ hD).2]
    push_cast; linarith

end ClusterHyps

end EdgeData

end PentagonPacking
