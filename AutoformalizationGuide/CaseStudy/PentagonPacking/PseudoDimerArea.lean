/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Reduction
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Squeeze

/-!
# The area of a pseudo-dimer

The reduction for Lemma 5.4 of Hales–Kusner (v010), as in Appendix B. We take a counterexample of
least area. By Lemmas 5.1 and 5.2 the shared edge is shorter than another edge of `T₀`. So both
outer pentagons have double contact, and the squeezing motion decreases the area, unless the
shared pentagons touch or `T₁` has a second longest edge.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-- The four pentagons of a counterexample to Lemma 5.4. The shared pentagons are `A` and `C`, and
the triangle with `B` is subcritical. -/
structure PseudoPair (A B C D : Placed) : Prop where
  out₁ : Outer 1 A B C
  apex₀ : Apex 1 C D A
  edge : dot (A.center - C.center) (A.center - C.center) ≤
      dot (D.center - C.center) (D.center - C.center) ∨
    dot (A.center - C.center) (A.center - C.center) ≤
      dot (D.center - A.center) (D.center - A.center)
  sub : cross A.center C.center B.center ≤ 2 * acrit
  total : cross A.center C.center B.center + cross C.center A.center D.center ≤
    4 * acrit - 2 * epsM

namespace PseudoPair

variable {A B C D : Placed}

lemma isPseudoDimer (h : PseudoPair A B C D) :
    IsPseudoDimer h.out₁.toPTriangle 0 h.apex₀.toPTriangle 0 := by
  refine ⟨h.apex₀.toPTriangle_nonobtuse, h.out₁.toPTriangle_nonobtuse,
    ⟨⟨rfl, rfl⟩, h.out₁.toPTriangle_isLongest⟩, ?_, ?_, ?_⟩
  · rw [Outer.toPTriangle_area]; linarith [h.sub]
  · rcases h.edge with h1 | h1
    · refine ⟨2, by decide, ?_⟩
      change dist C.center A.center ≤ dist D.center C.center
      rw [dist_le_iff_dot, dot_sub_comm C.center]; exact h1
    · refine ⟨1, by decide, ?_⟩
      change dist C.center A.center ≤ dist A.center D.center
      rw [dist_le_iff_dot, dot_sub_comm C.center, dot_sub_comm A.center D.center]; exact h1
  · rw [Outer.toPTriangle_area, Apex.toPTriangle_area]
    have := h.total
    unfold epsM at this; linarith

lemma len_le (h : PseudoPair A B C D) : dot (C.center - A.center) (C.center - A.center) ≤ 4.41 :=
  h.out₁.len_le (by rw [one_mul]; exact h.sub)

lemma small (H : Calculations) (h : PseudoPair A B C D) : Apex.Small 1 C D A := by
  obtain ⟨-, o1, a, h1, -, h2⟩ := h.isPseudoDimer
  exact H.small o1 a h1 (by unfold epsM; linarith)

/-- The other triangle has another edge which is longer than the shared edge. -/
lemma strict (H : Calculations) (h : PseudoPair A B C D) :
    dot (A.center - C.center) (A.center - C.center) <
      dot (D.center - C.center) (D.center - C.center) ∨
    dot (A.center - C.center) (A.center - C.center) <
      dot (D.center - A.center) (D.center - A.center) := by
  have b1 := H.pseudo_shared' _ _ _ _ h.isPseudoDimer
  obtain ⟨k, hk⟩ := H.pseudo_egressive' _ _ _ _ h.isPseudoDimer
  have b1 : dist A.center C.center < 1.8 := b1
  have conv {a b c d : ℂ} (h : dist a b < dist c d) :
      dot (a - b) (a - b) < dot (c - d) (c - d) := by
    rw [← not_le, ← dist_le_iff_dot, not_le]; exact h
  fin_cases k
  · have hk : 1.8 < dist C.center A.center := hk
    rw [dist_comm] at hk; linarith
  · have hk : 1.8 < dist A.center D.center := hk
    rw [dist_comm] at hk
    exact .inr (conv (b1.trans hk))
  · exact .inl (conv (b1.trans hk))

/-- The pairs which contain `A`, with least total area. -/
def IsMin (A B C D : Placed) : Prop :=
  ∀ B' C' D', PseudoPair A B' C' D' →
    cross A.center C.center B.center + cross C.center A.center D.center ≤
      cross A.center C'.center B'.center + cross C'.center A.center D'.center

lemma area₀_lt (H : Calculations) (h : PseudoPair A B C D) :
    cross C.center A.center D.center ≤ 2 * (acrit + epsN) := by
  have h1 := H.aZero_lt' _ h.out₁.toPTriangle_nonobtuse
  rw [Outer.toPTriangle_area] at h1
  have := h.total
  unfold epsM at this
  unfold epsN; linarith

/-- Both outer pentagons have double contact. -/
lemma outer_touch (H : Calculations) (h : PseudoPair A B C D) (hm : IsMin A B C D) :
    (Touch A B ∧ Touch C B) ∧ (Touch C D ∧ Touch A D) := by
  constructor
  · have key (B' : Placed) (hB : Outer 1 A B' C) :
        ¬ cross A.center C.center B'.center < cross A.center C.center B.center := fun hlt ↦ by
      have := hm B' C D ⟨hB, h.apex₀, h.edge, by linarith [h.sub], by linarith [h.total]⟩
      linarith
    have e : -(-1 : ℝ) = 1 := by norm_num
    constructor <;> by_contra hT
    · obtain ⟨B', a, b⟩ := h.out₁.symm.improve₁ H.toDimerComputations
        (by rw [Outer.area_symm, one_mul]; exact h.sub) fun h ↦ hT h.symm
      rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at b
      exact key B' (e ▸ a.symm) b
    · obtain ⟨B', a, b⟩ := h.out₁.improve₁ H.toDimerComputations
        (by rw [one_mul]; exact h.sub) fun h ↦ hT h.symm
      rw [one_mul, one_mul] at b
      exact key B' a b
  · -- The bound `U = 100` for the edges has no effect.
    have hS := h.small H
    have hk := kappa_bounds
    have hM : (2 * kappa * 1.72) ^ 2 < 8 := by nlinarith
    have l1 := h.apex₀.dot_le' hS.area_lt.le
    have l2 := h.apex₀.symm.dot_le' hS.symm.area_lt.le
    have l3 := h.len_le
    have l4 := dot_sub_comm A.center C.center
    have hE : Apex.Edges 100 C D A := ⟨h.edge, by linarith, by linarith⟩
    have ht : ¬ Apex.Tight 100 C D A := by
      rintro (⟨h1, h2⟩ | h1 | h1)
      · rcases h.strict H with h3 | h3 <;> linarith
      · linarith
      · linarith
    have key (D' : Placed) (hD : Apex 1 C D' A) (hE' : Apex.Edges 100 C D' A) :
        ¬ cross C.center A.center D'.center < cross C.center A.center D.center := fun hlt ↦ by
      have := hm B C D' ⟨h.out₁, hD, hE'.le_max, h.sub, by linarith [h.total]⟩
      linarith
    constructor <;> by_contra hT
    · obtain ⟨D', a, b, c⟩ := h.apex₀.symm.improve_central hS.symm hE.symm hT
        fun h ↦ ht h.2.symm
      rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at c
      exact key D' (by simpa using a.symm) b.symm c
    · obtain ⟨D', a, b, c⟩ := h.apex₀.improve_central hS hE hT fun h ↦ ht h.2
      rw [one_mul, one_mul] at c
      exact key D' a b c

/-- The shared pentagons touch, or the subcritical triangle has a second longest edge. -/
lemma shared_touch (H : Calculations) (h : PseudoPair A B C D) (hm : IsMin A B C D) :
    Touch A C ∨ h.out₁.toPTriangle.IsTied 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hT, hI⟩ := hc
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := h.outer_touch H hm
  have K := H.toDimerComputations
  have hk := four_kappa_sq_gt
  have hL := h.len_le
  have hL8 : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2 := by linarith
  unfold IsTied at hI
  push Not at hI
  have conv {a b c d : ℂ} (h : dist a b < dist c d) :
      dot (a - b) (a - b) < dot (c - d) (c - d) := by
    rw [← not_le, ← dist_le_iff_dot, not_le]; exact h
  have r1 : dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center) := by
    have : dist B.center A.center < dist A.center C.center := hI 2 (by decide)
    rw [dist_comm A.center] at this; exact conv this
  have r2 : dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center) := by
    have : dist C.center B.center < dist A.center C.center := hI 1 (by decide)
    rw [dist_comm A.center, dist_comm C.center] at this; exact conv this
  -- The two squeezing motions, with `A` at rest.
  have hS := h.small H
  obtain ⟨p1, p2, p3⟩ := h.out₁.apex.acute (by rw [one_mul]; linarith [h.sub, acrit_bounds.2])
  obtain ⟨w, hw⟩ := h.out₁.apex.exists_squeeze K (by linarith [h.sub, epsN_nonneg]) t1 t2 p1 p2 p3
  obtain ⟨w', hw'⟩ := h.apex₀.exists_squeeze' K (h.area₀_lt H) t3 t4 (hS.acuteA h.apex₀)
    (hS.acuteB h.apex₀) (hS.acuteC h.apex₀)
  have e : A.center - C.center = -(C.center - A.center) := by ring
  rw [e] at hw'
  set z := C.center - A.center with hz
  have ev1 := h.out₁.eventually_lengths hL8 r1 r2 0 w (-z)
  have ev2 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      dot (A.center - (C.center + t * -z)) (A.center - (C.center + t * -z)) ≤
        dot (D.center + t * w' - (C.center + t * -z)) (D.center + t * w' - (C.center + t * -z)) ∨
      dot (A.center - (C.center + t * -z)) (A.center - (C.center + t * -z)) ≤
        dot (D.center + t * w' - A.center) (D.center + t * w' - A.center) := by
    rcases h.strict H with h1 | h1
    · refine (Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
        dot (D.center + t * w' - (C.center + t * -z)) (D.center + t * w' - (C.center + t * -z)) -
        dot (A.center - (C.center + t * -z)) (A.center - (C.center + t * -z))) (by fun_prop)
        (by simpa using h1)).mono fun t ht ↦ .inl (by linarith)
    · refine (Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
        dot (D.center + t * w' - A.center) (D.center + t * w' - A.center) -
        dot (A.center - (C.center + t * -z)) (A.center - (C.center + t * -z))) (by fun_prop)
        (by simpa using h1)).mono fun t ht ↦ .inr (by linarith)
  obtain ⟨t, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩, c4, hT'⟩ :=
    (hw.and (hw'.and (ev1.and (ev2.and (Outer.eventually_shift_not_touch hT (-z)))))).exists
  simp only [mul_zero, add_zero] at c1 c2 c3
  have nAC := nonOverlap_of_not_touch hT'
  have q := a1 nAC
  have hnew : PseudoPair A (B.shift (t * w)) (C.shift (t * -z)) (D.shift (t * w')) :=
    ⟨⟨.inl rfl, q.nAB, q.nBC, nAC, q.pos, c1.le, c2.le, c3.le⟩, b1 nAC.symm, c4,
      by linarith [h.sub], by linarith [h.total]⟩
  linarith [hm _ _ _ hnew]

lemma exists_min (h : PseudoPair A B C D) :
    ∃ B' C' D', PseudoPair A B' C' D' ∧ IsMin A B' C' D' := by
  let X := (ℂ × ℂ × ℂ) × (Circle × Circle × Circle)
  let S : Set X := {x | PseudoPair A ⟨x.1.1, x.2.1⟩ ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩}
  have hS : IsClosed S := by
    have e : S = {x | Outer 1 ⟨A.center, A.rot⟩ ⟨x.1.1, x.2.1⟩ ⟨x.1.2.1, x.2.2.1⟩} ∩
        ({x | Apex 1 ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩ ⟨A.center, A.rot⟩} ∩
        (({x | dot (A.center - x.1.2.1) (A.center - x.1.2.1) ≤
            dot (x.1.2.2 - x.1.2.1) (x.1.2.2 - x.1.2.1)} ∪
          {x | dot (A.center - x.1.2.1) (A.center - x.1.2.1) ≤
            dot (x.1.2.2 - A.center) (x.1.2.2 - A.center)}) ∩
        ({x | cross A.center x.1.2.1 x.1.1 ≤ 2 * acrit} ∩
        {x | cross A.center x.1.2.1 x.1.1 + cross x.1.2.1 A.center x.1.2.2 ≤
          4 * acrit - 2 * epsM}))) := by
      ext x
      exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩,
        fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    rw [e]
    refine (isClosed_outer (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).inter ((Apex.isClosed' (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (.inl rfl)).inter
      (((isClosed_le (by fun_prop) (by fun_prop)).union
        (isClosed_le (by fun_prop) (by fun_prop))).inter (IsClosed.inter ?_ ?_)))
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
  have hSc : IsCompact S := by
    have hK : IsCompact ((closedBall A.center 6 ×ˢ closedBall A.center 6 ×ˢ
        closedBall A.center 6) ×ˢ (univ : Set (Circle × Circle × Circle))) :=
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _))).prod isCompact_univ
    refine hK.of_isClosed_subset hS fun x hx ↦ ?_
    have hx : PseudoPair A ⟨x.1.1, x.2.1⟩ ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩ := hx
    have hL := hx.len_le
    have key (z : ℂ) (hz : dot (z - A.center) (z - A.center) ≤ 36) :
        z ∈ closedBall A.center 6 := by
      rw [← dist_sq_eq_dot] at hz
      rw [mem_closedBall]
      exact (pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1
        (hz.trans (by norm_num))
    refine ⟨⟨key _ (hx.out₁.leA.trans (hL.trans (by norm_num))),
      key _ (hL.trans (by norm_num)), key _ ?_⟩, mem_univ _⟩
    have h1 := hx.out₁.pos
    have h2 := hx.total
    have h3 := acrit_bounds.2
    rw [one_mul] at h1
    unfold epsM at h2
    have := hx.apex₀.symm.dot_le' (M := 5.2) (by rw [Outer.area_symm, one_mul]; linarith)
    exact this.trans (by linarith)
  have hf : Continuous fun x : X ↦
      cross A.center x.1.2.1 x.1.1 + cross x.1.2.1 A.center x.1.2.2 := by
    unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn
    ⟨((B.center, C.center, D.center), (B.rot, C.rot, D.rot)), h⟩ hf.continuousOn
  exact ⟨_, _, _, hx, fun B' C' D' h' ↦
    hmin (a := ((B'.center, C'.center, D'.center), (B'.rot, C'.rot, D'.rot))) h'⟩

/-- There is no counterexample to Lemma 5.4. -/
theorem false (H : Calculations) (h : PseudoPair A B C D) : False := by
  obtain ⟨B', C', D', h', hm⟩ := h.exists_min
  obtain ⟨t1, t2⟩ := h'.outer_touch H hm
  have := H.pseudo_area _ _ _ _ h'.isPseudoDimer t1 t2 (h'.shared_touch H hm)
  rw [Outer.toPTriangle_area, Apex.toPTriangle_area] at this
  linarith [h'.total]

end PseudoPair

/-- Lemma 5.4. -/
lemma Calculations.pseudo_area' (H : Calculations) (T₁ i T₀ j) (h : IsPseudoDimer T₁ i T₀ j) :
    2 * acrit - epsM < T₁.area + T₀.area := by
  by_contra! hle
  obtain ⟨o0, o1, ⟨⟨a1, a2⟩, l1⟩, h1, hk, -⟩ := h
  have h0 := T₀.apex j o0
  have e0 := T₀.area_eq j
  have e1 := T₁.area_eq i
  have hE := ((T₀.edges_iff j (max (T₀.len (j + 1) ^ 2) (T₀.len (j + 2) ^ 2))).2
    ⟨hk, le_max_left _ _, le_max_right _ _⟩).le_max
  rw [a1, a2] at h0 e0 hE
  exact PseudoPair.false H (A := T₁.P (i + 1)) (B := T₁.P i) (C := T₁.P (i + 2)) (D := T₀.P j)
    ⟨T₁.outer i o1 l1, h0, hE, by linarith, by linarith⟩

end PentagonPacking
