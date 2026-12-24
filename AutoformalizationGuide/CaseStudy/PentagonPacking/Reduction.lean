/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Calculations
public import AutoformalizationGuide.CaseStudy.PentagonPacking.CentralTriangle
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NonobtuseTripleContact

/-!
# Reduction to pentagons in contact

This file proves Lemmas 4.9 and 4.11 of Hales–Kusner (v010), using the computations in
`ShortTripleContact.lean` and `NonobtuseTripleContact.lean`. It reduces Lemmas 5.1 and 5.2 and the
calculation `large` to the configurations in `Calculations`. The motions are those of
`ShortTriangle.lean` (Lemma 4.9),
`AcuteTriangle.lean` (Lemma 4.11), `OuterPentagon.lean` (subcritical triangles attached to another
triangle) and `CentralTriangle.lean` (the other triangle). The reductions in which several
pentagons move at the same time are in `PseudoDimerArea.lean` and `ThreeTriangles.lean`.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-! ### Moving the outer pentagon -/

/-- The outer pentagon of a subcritical triangle can be moved to a position with double contact,
such that `AC` remains a longest edge and the area does not increase. -/
theorem Outer.exists_contact (K : DimerComputations) {A B C : Placed} (h : Outer 1 A B C)
    (ha : cross A.center C.center B.center ≤ 2 * acrit) :
    ∃ B', Outer 1 A B' C ∧ Touch A B' ∧ Touch C B' ∧
      cross A.center C.center B'.center ≤ cross A.center C.center B.center := by
  let S : Set (ℂ × Circle) := {x | Outer 1 ⟨A.center, A.rot⟩ ⟨x.1, x.2⟩ ⟨C.center, C.rot⟩}
  have hS : IsClosed S := isClosed_outer (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  have hSc : IsCompact S := by
    refine ((isCompact_closedBall A.center (dist C.center A.center)).prod
      (isCompact_univ (X := Circle))).of_isClosed_subset hS fun x hx ↦ ⟨?_, mem_univ _⟩
    exact mem_closedBall.2 (dist_le_iff_dot.2 hx.leA)
  have hf : Continuous fun x : ℂ × Circle ↦ cross A.center C.center x.1 := by
    unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn ⟨(B.center, B.rot), h⟩ hf.continuousOn
  have hxB : cross A.center C.center x.1 ≤ cross A.center C.center B.center :=
    hmin (a := (B.center, B.rot)) h
  have hx : Outer 1 A ⟨x.1, x.2⟩ C := hx
  have no (B' : Placed) (hB : Outer 1 A B' C) :
      ¬ cross A.center C.center B'.center < cross A.center C.center x.1 :=
    not_lt.2 (hmin (a := (B'.center, B'.rot)) hB)
  have e : -(-1 : ℝ) = 1 := by norm_num
  refine ⟨_, hx, ?_, ?_, hxB⟩ <;> by_contra hT
  · obtain ⟨B', a, b⟩ := hx.symm.improve₁ K
      (by rw [Outer.area_symm, one_mul]; exact hxB.trans ha) fun h ↦ hT h.symm
    rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at b
    exact no B' (e ▸ a.symm) b
  · obtain ⟨B', a, b⟩ := hx.improve₁ K (by rw [one_mul]; exact hxB.trans ha) fun h ↦ hT h.symm
    rw [one_mul, one_mul] at b
    exact no B' a b

/-- The same statement for `PTriangle`. -/
lemma PTriangle.exists_outerContact (K : DimerComputations) {T T₀ : PTriangle} {i j : Fin 3}
    (ho : ¬ T.IsObtuse) (hT : T.Attaches i T₀ j) (ha : T.area ≤ acrit) :
    ∃ T' : PTriangle, ¬ T'.IsObtuse ∧ T'.Attaches i T₀ j ∧ T'.OuterContact i ∧
      T'.len i = T.len i ∧ T'.area ≤ T.area := by
  have h := T.outer i ho hT.2
  have e := T.area_eq i
  obtain ⟨B', h', t1, t2, hle⟩ := h.exists_contact K (by linarith)
  have a1 : (h'.toPTriangle.rotate i).P (i + 1) = T.P (i + 1) := rotate_P_one _ _
  have a2 : (h'.toPTriangle.rotate i).P (i + 2) = T.P (i + 2) := rotate_P_two _ _
  have a0 : (h'.toPTriangle.rotate i).P i = B' := rotate_P _ _
  refine ⟨h'.toPTriangle.rotate i, fun h ↦ h'.toPTriangle_nonobtuse (rotate_isObtuse _ _ h),
    ⟨?_, fun k ↦ ?_⟩, ?_, ?_, ?_⟩
  · unfold Adj; rw [a1, a2]; exact hT.1
  · rw [rotate_len, rotate_len, sub_self]; exact h'.toPTriangle_isLongest _
  · unfold OuterContact; rw [a0, a1, a2]; exact ⟨t1, t2⟩
  · unfold len; rw [a1, a2]
  · rw [rotate_area, h'.toPTriangle_area, e]; linarith

/-- The outer pentagon of a nonobtuse triangle of area less than `2 κ²` can be moved to a position
with double contact. -/
lemma PTriangle.exists_outerContact' {T₀ T : PTriangle} {k l : Fin 3} (ho : ¬ T.IsObtuse)
    (hT : T₀.Attaches k T l) (ha : T.area < 2 * kappa ^ 2) :
    ∃ T' : PTriangle, ¬ T'.IsObtuse ∧ T₀.Attaches k T' l ∧ T'.OuterContact l ∧
      T'.area ≤ T.area := by
  have h := T.apex l ho
  have e := T.area_eq l
  obtain ⟨B', h', t1, t2, hle⟩ := h.exists_contact (by rw [one_mul]; linarith)
  have a1 : (h'.toPTriangle.rotate l).P (l + 1) = T.P (l + 1) := rotate_P_one _ _
  have a2 : (h'.toPTriangle.rotate l).P (l + 2) = T.P (l + 2) := rotate_P_two _ _
  have a0 : (h'.toPTriangle.rotate l).P l = B' := rotate_P _ _
  refine ⟨h'.toPTriangle.rotate l, fun h ↦ h'.toPTriangle_nonobtuse (rotate_isObtuse _ _ h),
    ⟨?_, hT.2⟩, ?_, ?_⟩
  · unfold Adj; rw [a1, a2]; exact hT.1
  · unfold OuterContact; rw [a0, a1, a2]; exact ⟨t1, t2⟩
  · rw [rotate_area, h'.toPTriangle_area, e]; linarith

/-- The triangle `T₁` of a pseudo-dimer can be replaced by one with outside double contact. -/
lemma PTriangle.IsPseudoDimer.exists_outerContact (K : DimerComputations) {T₁ T₀ : PTriangle}
    {i j : Fin 3} (h : IsPseudoDimer T₁ i T₀ j) :
    ∃ T' : PTriangle, IsPseudoDimer T' i T₀ j ∧ T'.OuterContact i ∧ T'.len i = T₁.len i ∧
      T'.area ≤ T₁.area := by
  obtain ⟨o0, o1, a, h1, hk, h2⟩ := h
  obtain ⟨T', b1, b2, b3, b4, b5⟩ := PTriangle.exists_outerContact K o1 a h1
  exact ⟨T', ⟨o0, b1, b2, b5.trans h1, hk, by linarith⟩, b3, b4, b5⟩

/-! ### The reduction -/

/-- Lemma 4.9. This does not depend on `Calculations`. -/
theorem PTriangle.acrit_lt_area_of_short (T : PTriangle) (h : ∀ i, T.len i ≤ 1.72) :
    acrit < T.area := by
  have key {z w : ℂ} (h : dist z w ≤ 1.72) : dot (z - w) (z - w) ≤ 1.72 ^ 2 := by
    rw [← dist_sq_eq_dot]; exact pow_le_pow_left₀ dist_nonneg h 2
  have hS : Short 1 (T.P 1) (T.P 0) (T.P 2) := by
    refine ⟨.inl rfl, T.disjoint_interior (by decide), T.disjoint_interior (by decide),
      T.disjoint_interior (by decide), ?_, key (h 2), ?_, ?_⟩
    · rw [one_mul, cross_rotate]; exact T.ccw
    · rw [dot_sub_comm]; exact key (h 1)
    · rw [dot_sub_comm]; exact key (h 0)
  obtain ⟨A, B, C, h', t1, t2, t3, hle⟩ := hS.exists_triple_contact
  have key' {z w : ℂ} (h : dot (z - w) (z - w) ≤ 1.72 ^ 2) : dist z w ≤ 1.72 := by
    rw [← dist_sq_eq_dot] at h
    exact (pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1 h
  have := acrit_lt_of_short (T := h'.apex.toPTriangle)
    (h'.apex.toPTriangle_tripleContact t1 t2 t3) fun i ↦ by
      fin_cases i
      · exact key' (by rw [dot_sub_comm]; exact h'.leAC)
      · exact key' (by rw [dot_sub_comm]; exact h'.leBC)
      · exact key' h'.leAB
  rw [Apex.toPTriangle_area] at this
  rw [T.area_eq 0]
  exact this.trans_le (by linarith : _ ≤ cross (T.P 1).center (T.P 2).center (T.P 0).center / 2)

/-- Lemma 4.11. This does not depend on `Calculations`. -/
theorem PTriangle.aZero_lt_area (T : PTriangle) (h : ¬ T.IsObtuse) : aZero < T.area := by
  by_cases ha : T.area ≤ acrit
  · have e := T.area_eq 0
    obtain ⟨B', C', h', t1, t2, t3, hle⟩ := (T.apex 0 h).exists_triple_contact
      (by rw [one_mul]; linarith)
    have := aZero_lt (T := h'.toPTriangle) (h'.toPTriangle_tripleContact t1 t2 t3)
      h'.toPTriangle_nonobtuse
    rw [Apex.toPTriangle_area] at this
    linarith
  · have h1 := acrit_bounds.1
    unfold aZero; linarith

/-- The central triangle, if `T₁` is subcritical and the total area is small. -/
lemma PTriangle.Attaches.small {T₁ T₀ : PTriangle} {i j : Fin 3} (o1 : ¬ T₁.IsObtuse)
    (a : T₁.Attaches i T₀ j) (h1 : T₁.area ≤ acrit) (h2 : T₁.area + T₀.area ≤ 2 * acrit + epsM) :
    Apex.Small 1 (T₀.P (j + 1)) (T₀.P j) (T₀.P (j + 2)) := by
  have h := T₁.outer i o1 a.2
  have e := T₁.area_eq i
  have hL := h.len_le (by linarith)
  have hk := four_kappa_sq_gt
  have hk' := kappa_bounds.1
  have h0 := T₁.aZero_lt_area o1
  have hs : ¬ ∀ k, T₁.len k ≤ 1.72 := fun hk ↦ by linarith [T₁.acrit_lt_area_of_short hk]
  push Not at hs
  obtain ⟨k, hk1⟩ := hs
  have hl : 1.72 < dist (T₁.P (i + 1)).center (T₁.P (i + 2)).center := hk1.trans_le (a.2 k)
  have hl' := pow_le_pow_left₀ (by norm_num) hl.le 2
  rw [dist_sq_eq_dot] at hl'
  have e0 := T₀.area_eq j
  obtain ⟨a1, a2⟩ := a.1
  refine ⟨?_, ?_, ?_⟩
  · rw [a1, a2]; exact hl'
  · rw [a1, a2, dot_sub_comm]; linarith
  · have := acrit_bounds.2
    unfold aZero at h0
    unfold epsM at h2
    rw [one_mul]; linarith

namespace PTriangle

variable (T : PTriangle) (j : Fin 3)

lemma len_add_one : T.len (j + 1) = dist (T.P (j + 2)).center (T.P j).center := by
  unfold len; congr 3 <;> fin_cases j <;> rfl

lemma len_add_two : T.len (j + 2) = dist (T.P j).center (T.P (j + 1)).center := by
  unfold len; congr 3 <;> fin_cases j <;> rfl

lemma index_cases (j k : Fin 3) (h : k ≠ j) : k = j + 1 ∨ k = j + 2 := by
  revert j k; decide

lemma index_ne (j : Fin 3) : j + 1 ≠ j ∧ j + 2 ≠ j := by revert j; decide

/-- Replace the pentagon `j`. -/
lemma exists_replace {B' : Placed} (h : Apex 1 (T.P (j + 1)) B' (T.P (j + 2))) :
    ∃ T' : PTriangle, T'.P j = B' ∧ T'.P (j + 1) = T.P (j + 1) ∧ T'.P (j + 2) = T.P (j + 2) ∧
      ¬ T'.IsObtuse ∧
      T'.area = cross (T.P (j + 1)).center (T.P (j + 2)).center B'.center / 2 :=
  ⟨h.toPTriangle.rotate j, rotate_P _ _, rotate_P_one _ _, rotate_P_two _ _,
    fun h' ↦ h.toPTriangle_nonobtuse (rotate_isObtuse _ _ h'), by
      rw [rotate_area, h.toPTriangle_area]⟩

/-- The conditions of a pseudo-dimer on the edges of `T₀`, for `Apex.Edges`. -/
lemma edges_iff (U : ℝ) : Apex.Edges U (T.P (j + 1)) (T.P j) (T.P (j + 2)) ↔
    (∃ k, k ≠ j ∧ T.len j ≤ T.len k) ∧ T.len (j + 1) ^ 2 ≤ U ∧ T.len (j + 2) ^ 2 ≤ U := by
  have e0 : dot ((T.P (j + 2)).center - (T.P (j + 1)).center)
      ((T.P (j + 2)).center - (T.P (j + 1)).center) = T.len j ^ 2 := by
    unfold len; rw [dist_sq_eq_dot, dot_sub_comm]
  have e1 : dot ((T.P j).center - (T.P (j + 2)).center)
      ((T.P j).center - (T.P (j + 2)).center) = T.len (j + 1) ^ 2 := by
    rw [len_add_one, dist_sq_eq_dot, dot_sub_comm]
  have e2 : dot ((T.P j).center - (T.P (j + 1)).center)
      ((T.P j).center - (T.P (j + 1)).center) = T.len (j + 2) ^ 2 := by
    rw [len_add_two, dist_sq_eq_dot]
  have hsq (k) : T.len j ^ 2 ≤ T.len k ^ 2 ↔ T.len j ≤ T.len k :=
    pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [e0, e1, e2, hsq, hsq] at h1
    rw [e2] at h2; rw [e1] at h3
    exact ⟨h1.elim (fun h ↦ ⟨_, (index_ne j).2, h⟩) fun h ↦ ⟨_, (index_ne j).1, h⟩, h3, h2⟩
  · rintro ⟨⟨k, hk, hle⟩, h2, h3⟩
    refine ⟨?_, by rwa [e2], by rwa [e1]⟩
    rw [e0, e1, e2, hsq, hsq]
    rcases index_cases j k hk with rfl | rfl
    · exact .inr hle
    · exact .inl hle

/-- The positions in `Apex.Central`, for `PTriangle`. -/
lemma central_cases {U : ℝ} (h : Apex.Central U (T.P (j + 1)) (T.P j) (T.P (j + 2))) :
    T.OuterContact j ∨ (T.MidContact j ∧
      (T.IsLongest j ∨ ∃ k, k ≠ j ∧ T.len k ^ 2 = U)) := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  refine .inr ⟨h1, ?_⟩
  rcases h2 with ⟨h2, h3⟩ | h2 | h2
  · refine .inl fun k ↦ ?_
    by_cases hk : k = j
    · rw [hk]
    rcases index_cases j k hk with rfl | rfl
    · rw [len_add_one, len, dist_le_iff_dot, dot_sub_comm (T.P (j + 2)).center,
        dot_sub_comm (T.P (j + 1)).center]; exact h3
    · rw [len_add_two, len, dist_le_iff_dot, dot_sub_comm (T.P (j + 1)).center]; exact h2
  · exact .inr ⟨_, (index_ne j).2, by rw [len_add_two, dist_sq_eq_dot]; exact h2⟩
  · exact .inr ⟨_, (index_ne j).1, by rw [len_add_one, dist_sq_eq_dot, dot_sub_comm]; exact h2⟩

end PTriangle

/-- The reduction of a pseudo-dimer: the outer pentagon of `T₀` moves. -/
lemma PTriangle.IsPseudoDimer.exists_central {T₁ T₀ : PTriangle} {i j : Fin 3} {U : ℝ}
    (h : IsPseudoDimer T₁ i T₀ j) (hU : ∀ k, k ≠ j → T₀.len k ^ 2 ≤ U) :
    ∃ T' : PTriangle, IsPseudoDimer T₁ i T' j ∧ T'.len j = T₀.len j ∧
      (∀ k, k ≠ j → T'.len k ^ 2 ≤ U) ∧
      (T'.OuterContact j ∨ (T'.MidContact j ∧
        (T'.IsLongest j ∨ ∃ k, k ≠ j ∧ T'.len k ^ 2 = U))) ∧ T'.area ≤ T₀.area := by
  obtain ⟨o0, o1, a, h1, hk, h2⟩ := h
  have hS := PTriangle.Attaches.small o1 a h1 (by unfold epsM; linarith)
  have hE := (T₀.edges_iff j U).2 ⟨hk, hU _ (index_ne j).1, hU _ (index_ne j).2⟩
  obtain ⟨B', b1, b2, b3, b4⟩ := (T₀.apex j o0).exists_central hS hE
  obtain ⟨T', c0, c1, c2, c3, c4⟩ := T₀.exists_replace j b1
  rw [← c0, ← c1, ← c2] at b2 b3
  obtain ⟨d1, d2, d3⟩ := (T'.edges_iff j U).1 b2
  have hle : T'.area ≤ T₀.area := by rw [c4, T₀.area_eq j]; linarith
  refine ⟨T', ⟨c3, o1, ⟨?_, a.2⟩, h1, d1, by linarith⟩, ?_, ?_, T'.central_cases j b3, hle⟩
  · unfold Adj; rw [c1, c2]; exact a.1
  · unfold len; rw [c1, c2]
  · intro k hk
    rcases index_cases j k hk with rfl | rfl
    · exact d2
    · exact d3

namespace Calculations

/-- Lemma 5.1. -/
lemma pseudo_shared' (H : Calculations) (T₁ i T₀ j) (h : IsPseudoDimer T₁ i T₀ j) :
    T₁.len i < 1.8 := by
  obtain ⟨T, h', c, hl, -⟩ := h.exists_outerContact H.toDimerComputations
  -- All edges are shorter than `10`, so the upper bound in `exists_central` has no effect.
  obtain ⟨U, hU⟩ : ∃ U : ℝ, 100 ≤ U ∧ ∀ k, k ≠ j → T₀.len k ^ 2 ≤ U :=
    ⟨max 100 (max (T₀.len (j + 1) ^ 2) (T₀.len (j + 2) ^ 2)), le_max_left _ _, fun k hk ↦ by
      rcases index_cases j k hk with rfl | rfl <;> simp⟩
  obtain ⟨T', b1, b2, b3, b4, b5⟩ := h'.exists_central hU.2
  rw [← hl]
  refine H.pseudo_shared _ _ _ _ b1 c (b4.imp_right fun ⟨c1, c2⟩ ↦ ⟨c1, c2.resolve_right ?_⟩)
  rintro ⟨k, hk, he⟩
  obtain ⟨o0, o1, a, g1, -, g2⟩ := b1
  have hS := PTriangle.Attaches.small o1 a g1 (by unfold epsM; linarith)
  have hk4 := kappa_bounds
  have h1 := (T'.apex j o0).dot_le' hS.area_lt.le
  have h2 := (T'.apex j o0).symm.dot_le' hS.symm.area_lt.le
  have h3 := hS.len_lt
  have h4 := hS.symm.len_lt
  have h5 := hU.1
  rcases index_cases j k hk with rfl | rfl
  · rw [len_add_one, dist_sq_eq_dot, dot_sub_comm] at he
    nlinarith
  · rw [len_add_two, dist_sq_eq_dot] at he
    nlinarith

/-- Lemma 5.2. -/
lemma pseudo_egressive' (H : Calculations) (T₁ i T₀ j) (h : IsPseudoDimer T₁ i T₀ j) :
    ∃ k, 1.8 < T₀.len k := by
  by_contra! hle
  obtain ⟨T, h', c, -, -⟩ := h.exists_outerContact H.toDimerComputations
  obtain ⟨T', b1, b2, b3, b4, b5⟩ := h'.exists_central (U := 1.8 ^ 2) fun k _ ↦
    pow_le_pow_left₀ dist_nonneg (hle k) 2
  obtain ⟨k, hk⟩ := H.pseudo_egressive _ _ _ _ b1 c (b4.imp_right fun ⟨c1, c2⟩ ↦ ⟨c1,
    c2.imp_right fun ⟨k, hk, he⟩ ↦ ⟨k, hk,
      (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1 he⟩⟩)
  by_cases hj : k = j
  · rw [hj, b2] at hk; exact absurd (hle j) (not_le.2 hk)
  · exact absurd (b3 k hj) (not_le.2 (pow_lt_pow_left₀ hk (by norm_num) two_ne_zero))

/-- The calculation `large`. -/
lemma not_large' (H : Calculations) (T₁ : PTriangle) i (T₀ : PTriangle) j k (o0 : ¬ T₀.IsObtuse)
    (o1 : ¬ T₁.IsObtuse) (a : T₁.Attaches i T₀ j) (h1 : T₁.area ≤ acrit) (hk : k ≠ j)
    (hl : 1.8 < T₀.len k) (hL : ¬ T₀.Large k) : 2 * acrit + epsM < T₁.area + T₀.area := by
  by_contra! hle
  obtain ⟨S, b1, b2, b3, -, b5⟩ := PTriangle.exists_outerContact H.toDimerComputations o1 a h1
  have hS := PTriangle.Attaches.small b1 b2 (b5.trans h1) (by linarith)
  have sq {z w : ℂ} (h : 1.8 < dist z w) : 1.8 ^ 2 ≤ dot (z - w) (z - w) := by
    rw [← dist_sq_eq_dot]; exact pow_le_pow_left₀ (by norm_num) h.le 2
  have sq' {z w : ℂ} (h : 1.8 ^ 2 ≤ dot (z - w) (z - w)) : 1.8 ≤ dist z w := by
    rw [← dist_sq_eq_dot] at h
    exact (pow_le_pow_iff_left₀ (by norm_num) dist_nonneg two_ne_zero).1 h
  have sq'' {z w : ℂ} (h : dot (z - w) (z - w) = 1.8 ^ 2) : dist z w = 1.8 := by
    rw [← dist_sq_eq_dot] at h
    exact (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1 h
  -- The new triangle `T'`, for both choices of the edge `k`.
  obtain ⟨B', c1, c2, c3, c4⟩ : ∃ B', Apex 1 (T₀.P (j + 1)) B' (T₀.P (j + 2)) ∧
      B'.rot = (T₀.P j).rot ∧
      (∀ T' : PTriangle, T'.P j = B' → T'.P (j + 1) = T₀.P (j + 1) →
        T'.P (j + 2) = T₀.P (j + 2) → 1.8 ≤ T'.len k ∧ (T'.OuterContact j ∨
          ((Touch (T'.P (j + 1)) (T'.P j) ∨ Touch (T'.P (j + 2)) (T'.P j)) ∧ T'.len k = 1.8))) ∧
      cross (T₀.P (j + 1)).center (T₀.P (j + 2)).center B'.center ≤
        cross (T₀.P (j + 1)).center (T₀.P (j + 2)).center (T₀.P j).center := by
    rcases index_cases j k hk with rfl | rfl
    · rw [len_add_one] at hl
      obtain ⟨B', c1, c2, c3, c4, c5⟩ := (T₀.apex j o0).exists_jammed hS
        (by rw [dot_sub_comm]; exact sq hl)
      rw [one_mul, one_mul] at c5
      refine ⟨B', c1, c2, fun T' e0 e1 e2 ↦ ?_, c5⟩
      rw [dot_sub_comm] at c3 c4
      rw [len_add_one, PTriangle.OuterContact, e0, e1, e2]
      exact ⟨sq' c3, c4.imp_right fun ⟨x, y⟩ ↦ ⟨x, sq'' y⟩⟩
    · rw [len_add_two] at hl
      obtain ⟨B', c1, c2, c3, c4, c5⟩ := (T₀.apex j o0).symm.exists_jammed hS.symm (sq hl)
      rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at c5
      refine ⟨B', by simpa using c1.symm, c2, fun T' e0 e1 e2 ↦ ?_, c5⟩
      rw [len_add_two, PTriangle.OuterContact, e0, e1, e2]
      exact ⟨sq' c3, c4.imp And.symm fun ⟨x, y⟩ ↦ ⟨x.symm, sq'' y⟩⟩
  obtain ⟨T', e0, e1, e2, e3, e4⟩ := T₀.exists_replace j c1
  obtain ⟨d1, d2⟩ := c3 T' e0 e1 e2
  have hrot (m : Fin 3) : (T'.P m).rot = (T₀.P m).rot := by
    by_cases hm : m = j
    · rw [hm, e0, c2]
    rcases index_cases j m hm with rfl | rfl
    · rw [e1]
    · rw [e2]
  have ha : T'.area ≤ T₀.area := by rw [e4, T₀.area_eq j]; linarith
  have := H.not_large S i T' j k e3 b1 ⟨by unfold Adj; rw [e1, e2]; exact b2.1, b2.2⟩
    (b5.trans h1) hk d1 (by unfold Large LargeAngle at *; rwa [hrot, hrot]) b3 d2
  linarith

end Calculations

end PentagonPacking
