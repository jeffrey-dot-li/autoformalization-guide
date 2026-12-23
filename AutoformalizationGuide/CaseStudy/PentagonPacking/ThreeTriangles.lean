/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Reduction
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Squeeze

/-!
# Two subcritical triangles attached to a third one

The reduction for the calculation `pent3` of Hales–Kusner (v010), as in Appendix B. The two
subcritical triangles share one pentagon `C`. We take a counterexample of least area. Then the
outer pentagons have double contact. Unless a subcritical triangle has a second longest edge or
two pentagons of the central triangle touch, the squeezing motion of this triangle towards `C`
decreases the area.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-- The five pentagons of a counterexample to `pent3`. The central triangle consists of `A`, `D`
and `C`. The pentagon `B` belongs to the triangle attached along `AC`, and the pentagon `E` to
the triangle attached along `DC`. -/
structure Trio (A B C D E : Placed) : Prop where
  out₁ : Outer 1 C B A
  out₂ : Outer 1 D E C
  apex₀ : Apex 1 A D C
  sub₁ : cross C.center A.center B.center ≤ 2 * acrit
  sub₂ : cross D.center C.center E.center ≤ 2 * acrit
  total : cross A.center C.center D.center + cross C.center A.center B.center +
    cross D.center C.center E.center ≤ 6 * acrit + 2 * epsM

namespace Trio

variable {A B C D E : Placed}

/-- The configurations which contain `C`, with least total area. -/
def IsMin (A B C D E : Placed) : Prop :=
  ∀ A' B' D' E', Trio A' B' C D' E' →
    cross A.center C.center D.center + cross C.center A.center B.center +
        cross D.center C.center E.center ≤
      cross A'.center C.center D'.center + cross C.center A'.center B'.center +
        cross D'.center C.center E'.center

lemma len_le₁ (h : Trio A B C D E) : dot (A.center - C.center) (A.center - C.center) ≤ 4.41 :=
  h.out₁.len_le (by rw [one_mul]; exact h.sub₁)

lemma len_le₂ (h : Trio A B C D E) : dot (C.center - D.center) (C.center - D.center) ≤ 4.41 :=
  h.out₂.len_le (by rw [one_mul]; exact h.sub₂)

lemma outer_touch (H : Calculations) (h : Trio A B C D E) (hm : IsMin A B C D E) :
    (Touch C B ∧ Touch A B) ∧ (Touch D E ∧ Touch C E) := by
  have K := H.toDimerComputations
  have key₁ (B' : Placed) (hB : Outer 1 C B' A) :
      ¬ cross C.center A.center B'.center < cross C.center A.center B.center := fun hlt ↦ by
    have := hm A B' D E ⟨hB, h.out₂, h.apex₀, by linarith [h.sub₁], h.sub₂, by linarith [h.total]⟩
    linarith
  have key₂ (E' : Placed) (hE : Outer 1 D E' C) :
      ¬ cross D.center C.center E'.center < cross D.center C.center E.center := fun hlt ↦ by
    have := hm A B D E' ⟨h.out₁, hE, h.apex₀, h.sub₁, by linarith [h.sub₂], by linarith [h.total]⟩
    linarith
  have e : -(-1 : ℝ) = 1 := by norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hT
  · obtain ⟨B', a, b⟩ := h.out₁.symm.improve₁ K (by rw [Outer.area_symm, one_mul]; exact h.sub₁)
      fun h ↦ hT h.symm
    rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at b
    exact key₁ B' (e ▸ a.symm) b
  · obtain ⟨B', a, b⟩ := h.out₁.improve₁ K (by rw [one_mul]; exact h.sub₁) fun h ↦ hT h.symm
    rw [one_mul, one_mul] at b
    exact key₁ B' a b
  · obtain ⟨B', a, b⟩ := h.out₂.symm.improve₁ K (by rw [Outer.area_symm, one_mul]; exact h.sub₂)
      fun h ↦ hT h.symm
    rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at b
    exact key₂ B' (e ▸ a.symm) b
  · obtain ⟨B', a, b⟩ := h.out₂.improve₁ K (by rw [one_mul]; exact h.sub₂) fun h ↦ hT h.symm
    rw [one_mul, one_mul] at b
    exact key₂ B' a b

/-- A triangle whose edge `AC` is the only longest edge. -/
lemma _root_.PentagonPacking.Outer.strict_of_not_tied {A B C : Placed} (h : Outer 1 A B C)
    (hI : ¬ h.toPTriangle.IsTied 0) :
    dot (B.center - A.center) (B.center - A.center) <
        dot (C.center - A.center) (C.center - A.center) ∧
      dot (B.center - C.center) (B.center - C.center) <
        dot (C.center - A.center) (C.center - A.center) := by
  unfold IsTied at hI
  push Not at hI
  have conv {a b c d : ℂ} (h : dist a b < dist c d) :
      dot (a - b) (a - b) < dot (c - d) (c - d) := by
    rw [← not_le, ← dist_le_iff_dot, not_le]; exact h
  constructor
  · have : dist B.center A.center < dist A.center C.center := hI 2 (by decide)
    rw [dist_comm A.center] at this; exact conv this
  · have : dist C.center B.center < dist A.center C.center := hI 1 (by decide)
    rw [dist_comm A.center, dist_comm C.center] at this; exact conv this

/-- The angles of the central triangle at `A` and `D` are acute, because the opposite edges are
short. -/
lemma acute₀ (h : Trio A B C D E) :
    0 < dot (D.center - A.center) (C.center - A.center) ∧
      0 < dot (A.center - D.center) (C.center - D.center) := by
  have hk := four_kappa_sq_gt
  have a1 := h.apex₀.nAB.le_dot
  have a2 := h.apex₀.nBC.le_dot
  have a3 := h.apex₀.nAC.le_dot
  have l1 := h.len_le₁
  have l2 := h.len_le₂
  simp only [dot, sub_re, sub_im] at *
  constructor <;> linarith

/-- The pentagon `A` moves towards `C`. -/
lemma touch₁ (H : Calculations) (h : Trio A B C D E) (hm : IsMin A B C D E) :
    (Touch A C ∨ Touch A D) ∨ h.out₁.toPTriangle.IsTied 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨hT, hT'⟩, hI⟩ := hc
  obtain ⟨⟨t1, t2⟩, -⟩ := h.outer_touch H hm
  obtain ⟨r1, r2⟩ := h.out₁.strict_of_not_tied hI
  have hk := four_kappa_sq_gt
  have hL := h.len_le₁
  obtain ⟨p1, p2, p3⟩ := h.out₁.apex.acute (by rw [one_mul]; linarith [h.sub₁, acrit_bounds.2])
  obtain ⟨w, hw⟩ := h.out₁.apex.exists_squeeze H.toDimerComputations
    (by linarith [h.sub₁, epsN_nonneg]) t1 t2 p1 p2 p3
  obtain ⟨q1, q2⟩ := h.acute₀
  set z := A.center - C.center with hz
  have ev1 := h.out₁.eventually_lengths (by linarith) r1 r2 0 w (-z)
  have ev2 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (D.center - (A.center + t * -z)) (C.center - (A.center + t * -z))) (by fun_prop)
    (by simpa using q1)
  have ev3 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center + t * -z - D.center) (C.center - D.center)) (by fun_prop) (by simpa using q2)
  have ev4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨t, ⟨a1, a2⟩, ⟨c1, c2, c3⟩, c4, c5, b1, b2, ht1, ht0⟩ :=
    (hw.and (ev1.and (ev2.and (ev3.and ((Outer.eventually_shift_not_touch
      (fun h ↦ hT h.symm) (-z)).and ((Outer.eventually_shift_not_touch
      (fun h ↦ hT' h.symm) (-z)).and (ev4.and self_mem_nhdsWithin))))))).exists
  have ht0 : 0 < t := ht0
  have h1t := sub_pos.2 ht1
  simp only [mul_zero, add_zero] at c1 c2 c3
  have nCA := nonOverlap_of_not_touch b1
  have q := a1 nCA
  have hp := h.apex₀.pos
  rw [one_mul] at hp
  have f1 : cross (A.center + t * -z) C.center D.center =
      (1 - t) * cross A.center C.center D.center := by rw [hz]; simp [cross]; ring
  have f2 : dot (A.center + t * -z - C.center) (D.center - C.center) =
      (1 - t) * dot (A.center - C.center) (D.center - C.center) := by rw [hz]; simp [dot]; ring
  have hlt : cross (A.shift (t * -z)).center C.center D.center <
      cross A.center C.center D.center := by
    rw [Placed.shift_center, f1]; nlinarith
  have hnew : Trio (A.shift (t * -z)) (B.shift (t * w)) C D E := by
    refine ⟨⟨.inl rfl, q.nAB, q.nBC, nCA, q.pos, c1.le, c2.le, c3.le⟩, h.out₂,
      ⟨.inl rfl, (nonOverlap_of_not_touch b2).symm, h.apex₀.nBC, nCA.symm, ?_, c4.le, c5.le, ?_⟩,
      by linarith [h.sub₁], h.sub₂, by linarith [h.total]⟩
    · rw [one_mul, Placed.shift_center, f1]; positivity
    · rw [Placed.shift_center, f2]; exact mul_nonneg h1t.le h.apex₀.angC
  linarith [hm _ _ _ _ hnew]

/-- The pentagon `D` moves towards `C`. -/
lemma touch₂ (H : Calculations) (h : Trio A B C D E) (hm : IsMin A B C D E) :
    (Touch C D ∨ Touch A D) ∨ h.out₂.toPTriangle.IsTied 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨hT, hT'⟩, hI⟩ := hc
  obtain ⟨-, t1, t2⟩ := h.outer_touch H hm
  obtain ⟨r1, r2⟩ := h.out₂.strict_of_not_tied hI
  have hk := four_kappa_sq_gt
  have hL := h.len_le₂
  obtain ⟨p1, p2, p3⟩ := h.out₂.apex.acute (by rw [one_mul]; linarith [h.sub₂, acrit_bounds.2])
  obtain ⟨w, hw⟩ := h.out₂.apex.exists_squeeze' H.toDimerComputations
    (by linarith [h.sub₂, epsN_nonneg]) t1 t2 p1 p2 p3
  obtain ⟨q1, q2⟩ := h.acute₀
  set z := C.center - D.center with hz
  have ev1 := h.out₂.eventually_lengths (by linarith) r1 r2 z w 0
  have ev2 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (D.center + t * z - A.center) (C.center - A.center)) (by fun_prop) (by simpa using q1)
  have ev3 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center - (D.center + t * z)) (C.center - (D.center + t * z))) (by fun_prop)
    (by simpa using q2)
  have ev4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨t, ⟨a1, a2⟩, ⟨c1, c2, c3⟩, c4, c5, b1, b2, ht1, ht0⟩ :=
    (hw.and (ev1.and (ev2.and (ev3.and ((Outer.eventually_shift_not_touch hT z).and
      ((Outer.eventually_shift_not_touch hT' z).and (ev4.and self_mem_nhdsWithin))))))).exists
  have ht0 : 0 < t := ht0
  have h1t := sub_pos.2 ht1
  simp only [mul_zero, add_zero] at c1 c2 c3
  have nDC := (nonOverlap_of_not_touch b1).symm
  have q := a1 nDC
  have hp := h.apex₀.pos
  rw [one_mul] at hp
  have f1 : cross A.center C.center (D.center + t * z) =
      (1 - t) * cross A.center C.center D.center := by rw [hz]; simp [cross]; ring
  have f2 : dot (A.center - C.center) (D.center + t * z - C.center) =
      (1 - t) * dot (A.center - C.center) (D.center - C.center) := by rw [hz]; simp [dot]; ring
  have hlt : cross A.center C.center (D.shift (t * z)).center <
      cross A.center C.center D.center := by
    rw [Placed.shift_center, f1]; nlinarith
  have hnew : Trio A B C (D.shift (t * z)) (E.shift (t * w)) := by
    refine ⟨h.out₁, ⟨.inl rfl, q.nAB, q.nBC, nDC, q.pos, c1.le, c2.le, c3.le⟩,
      ⟨.inl rfl, nonOverlap_of_not_touch b2, nDC, h.apex₀.nAC, ?_, c4.le, c5.le, ?_⟩,
      h.sub₁, by linarith [h.sub₂], by linarith [h.total]⟩
    · rw [one_mul, Placed.shift_center, f1]; positivity
    · rw [Placed.shift_center, f2]; exact mul_nonneg h1t.le h.apex₀.angC
  linarith [hm _ _ _ _ hnew]

lemma exists_min (h : Trio A B C D E) :
    ∃ A' B' D' E', Trio A' B' C D' E' ∧ IsMin A' B' C D' E' := by
  let X := ((ℂ × ℂ) × (ℂ × ℂ)) × ((Circle × Circle) × (Circle × Circle))
  let S : Set X := {x | Trio ⟨x.1.1.1, x.2.1.1⟩ ⟨x.1.1.2, x.2.1.2⟩ C ⟨x.1.2.1, x.2.2.1⟩
    ⟨x.1.2.2, x.2.2.2⟩}
  have hS : IsClosed S := by
    have e : S = {x | Outer 1 ⟨C.center, C.rot⟩ ⟨x.1.1.2, x.2.1.2⟩ ⟨x.1.1.1, x.2.1.1⟩} ∩
        ({x | Outer 1 ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩ ⟨C.center, C.rot⟩} ∩
        ({x | Apex 1 ⟨x.1.1.1, x.2.1.1⟩ ⟨x.1.2.1, x.2.2.1⟩ ⟨C.center, C.rot⟩} ∩
        ({x | cross C.center x.1.1.1 x.1.1.2 ≤ 2 * acrit} ∩
        ({x | cross x.1.2.1 C.center x.1.2.2 ≤ 2 * acrit} ∩
        {x | cross x.1.1.1 C.center x.1.2.1 + cross C.center x.1.1.1 x.1.1.2 +
          cross x.1.2.1 C.center x.1.2.2 ≤ 6 * acrit + 2 * epsM})))) := by
      ext x
      exact ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩,
        fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
    rw [e]
    refine (isClosed_outer (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).inter ((isClosed_outer (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)).inter ((Apex.isClosed' (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (.inl rfl)).inter
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
  have hSc : IsCompact S := by
    have hK : IsCompact (((closedBall C.center 2.1 ×ˢ closedBall C.center 2.1) ×ˢ
        (closedBall C.center 2.1 ×ˢ closedBall C.center 2.1)) ×ˢ
        (univ : Set ((Circle × Circle) × (Circle × Circle)))) :=
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod isCompact_univ
    refine hK.of_isClosed_subset hS fun x hx ↦ ?_
    have hx : Trio ⟨x.1.1.1, x.2.1.1⟩ ⟨x.1.1.2, x.2.1.2⟩ C ⟨x.1.2.1, x.2.2.1⟩
      ⟨x.1.2.2, x.2.2.2⟩ := hx
    have key (z : ℂ) (hz : dot (z - C.center) (z - C.center) ≤ 4.41) :
        z ∈ closedBall C.center 2.1 := by
      rw [← dist_sq_eq_dot] at hz
      rw [mem_closedBall]
      exact (pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1
        (hz.trans (by norm_num))
    refine ⟨⟨⟨key _ hx.len_le₁, key _ (hx.out₁.leA.trans hx.len_le₁)⟩, key _ ?_,
      key _ (hx.out₂.leC.trans hx.len_le₂)⟩, mem_univ _⟩
    rw [dot_sub_comm]; exact hx.len_le₂
  have hf : Continuous fun x : X ↦ cross x.1.1.1 C.center x.1.2.1 +
      cross C.center x.1.1.1 x.1.1.2 + cross x.1.2.1 C.center x.1.2.2 := by
    unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn
    ⟨(((A.center, B.center), (D.center, E.center)), ((A.rot, B.rot), (D.rot, E.rot))), h⟩
    hf.continuousOn
  exact ⟨_, _, _, _, hx, fun A' B' D' E' h' ↦
    hmin (a := (((A'.center, B'.center), (D'.center, E'.center)),
      ((A'.rot, B'.rot), (D'.rot, E'.rot)))) h'⟩

/-- There is no counterexample to `pent3`. -/
theorem false (H : Calculations) (h : Trio A B C D E) : False := by
  obtain ⟨A', B', D', E', h', hm⟩ := h.exists_min
  obtain ⟨t1, t2⟩ := h'.outer_touch H hm
  have := H.pent3 h'.apex₀.toPTriangle h'.out₁.toPTriangle 0 0 h'.out₂.toPTriangle 0 1
    h'.apex₀.toPTriangle_nonobtuse h'.out₁.toPTriangle_nonobtuse h'.out₂.toPTriangle_nonobtuse
    ⟨⟨rfl, rfl⟩, h'.out₁.toPTriangle_isLongest⟩ ⟨⟨rfl, rfl⟩, h'.out₂.toPTriangle_isLongest⟩
    (by decide) (by rw [Outer.toPTriangle_area]; linarith [h'.sub₁])
    (by rw [Outer.toPTriangle_area]; linarith [h'.sub₂]) t1 t2 (by
      rcases h'.touch₁ H hm with (h1 | h1) | h1
      · exact .inl ⟨0, h1⟩
      · exact .inl ⟨2, h1.symm⟩
      rcases h'.touch₂ H hm with (h2 | h2) | h2
      · exact .inl ⟨1, h2⟩
      · exact .inl ⟨2, h2.symm⟩
      exact .inr ⟨h1, h2⟩)
  rw [Outer.toPTriangle_area, Outer.toPTriangle_area, Apex.toPTriangle_area] at this
  linarith [h'.total]

end Trio

/-- The calculation `pent3`. -/
lemma Calculations.pent3' (H : Calculations) (T₀ T : PTriangle) i j (T' : PTriangle) i' j'
    (o0 : ¬ T₀.IsObtuse) (o1 : ¬ T.IsObtuse) (o2 : ¬ T'.IsObtuse) (a : T.Attaches i T₀ j)
    (a' : T'.Attaches i' T₀ j') (hj : j ≠ j') (h1 : T.area ≤ acrit) (h2 : T'.area ≤ acrit) :
    3 * acrit + epsM < T₀.area + T.area + T'.area := by
  -- By symmetry we may assume `j' = j + 1`.
  have key (T T' : PTriangle) (i i' j : Fin 3) (o1 : ¬ T.IsObtuse) (o2 : ¬ T'.IsObtuse)
      (a : T.Attaches i T₀ j) (a' : T'.Attaches i' T₀ (j + 1)) (h1 : T.area ≤ acrit)
      (h2 : T'.area ≤ acrit) : 3 * acrit + epsM < T₀.area + T.area + T'.area := by
    by_contra! hle
    obtain ⟨⟨a1, a2⟩, l1⟩ := a
    obtain ⟨⟨b1, b2⟩, l2⟩ := a'
    have e1 : j + 1 + 1 = j + 2 := by rw [add_assoc]; rfl
    have e2 : j + 1 + 2 = j := by rw [add_assoc]; exact add_zero j
    rw [e1] at b1
    rw [e2] at b2
    have g0 := T₀.apex j o0
    have g1 := T.outer i o1 l1
    have g2 := T'.outer i' o2 l2
    have f0 := T₀.area_eq j
    have f1 := T.area_eq i
    have f2 := T'.area_eq i'
    rw [← a1, ← a2] at g1 f1
    rw [← b1, ← b2] at g2 f2
    exact Trio.false H ⟨g1, g2, g0, by linarith, by linarith, by linarith⟩
  rcases index_cases j j' hj.symm with rfl | rfl
  · exact key T T' i i' j o1 o2 a a' h1 h2
  · have e : j + 2 + 1 = j := by rw [add_assoc]; exact add_zero j
    have := key T' T i' i (j + 2) o2 o1 a' (by rw [e]; exact a) h2 h1
    linarith

end PentagonPacking
