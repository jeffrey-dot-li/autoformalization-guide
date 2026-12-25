/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Reduction

/-!
# The area of a triangle whose outer pentagon has double contact

All remaining calculations about two, three or four triangles need lower bounds for the area of one
triangle, in terms of one of its edges. This file contains the mathematics of these bounds. The
integer version for a box, which Lean computes with, is not in this file.

The state of an edge is `(d, a, c)`: its length and the rotations of its two pentagons relative to
the direction of the edge (`EdgeState`). The base of the triangle goes from `A = 0` to `C = d`, and
the outer pentagon `B`, with centre `b` and rotation `w`, is above it (`OuterAt`).

* `OuterAt.exists_lines`: `b` is the intersection of two lines, one of ten for the contact with `A`
  and one of ten for the contact with `C`. We need no types of contact.
* `crossing_im`, `crossing_re`: the coordinates of `b`, multiplied by the sine of the angle between
  the lines, are sums of products of sines and cosines.
* So are the conditions "the area is at least `r`" (`le_area_of_nonneg`) and "the edge `AB` is
  longer than `AC`" (`lt_norm_of_pos`).
* `Term.abs_sub_le`, `sum_pos`: such a sum is positive on a box if its value at the centre is
  greater than its linear part plus an explicit remainder. No derivatives are needed.
* For the remaining pairs of lines the area is at least `1.35`, which is enough for all uses.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

/-! ### The state of an edge -/

/-- The pentagon with centre `z` which is turned by the angle `θ`. -/
noncomputable def atAngle (z : ℂ) (θ : ℝ) : Placed := ⟨z, Circle.exp θ⟩

/-- The edge from the centre of `P` to the centre of `Q` has length `d`, and the rotations of `P`
and `Q` relative to its direction `u` are `a` and `c`. A pentagon has five rotations, and they have
the same fifth power. -/
def EdgeState (P Q : Placed) (d a c : ℝ) : Prop :=
  0 < d ∧ ∃ u : Circle, Q.center = P.center + d * u ∧ P.rot ^ 5 = (u * Circle.exp a) ^ 5 ∧
    Q.rot ^ 5 = (u * Circle.exp c) ^ 5

lemma circle_exp_two_pi : Circle.exp (2 * Real.pi) = 1 := by
  ext; rw [Circle.coe_exp]; push_cast; exact Complex.exp_two_pi_mul_I

lemma circle_exp_pow_five (m : ℤ) : Circle.exp (2 * Real.pi / 5 * m) ^ 5 = 1 := by
  rw [← Circle.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (2 * Real.pi / 5 * m) = m * (2 * Real.pi) by
    push_cast; ring, Circle.exp_intCast_mul, circle_exp_two_pi, one_zpow]

/-- A rotation relative to `u`, up to the symmetries of a pentagon. -/
lemma exists_rot_angle (r u : Circle) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi / 5), r ^ 5 = (u * Circle.exp θ) ^ 5 := by
  have hp : 0 < 2 * Real.pi / 5 := by positivity
  set x := arg ((r * u⁻¹ : Circle) : ℂ)
  have h := toIcoMod_mem_Ico hp 0 x
  refine ⟨toIcoMod hp 0 x, ⟨h.1, by linarith [h.2]⟩, ?_⟩
  have e : x = toIcoMod hp 0 x + 2 * Real.pi / 5 * (toIcoDiv hp 0 x : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul hp 0 x
    rw [zsmul_eq_mul] at this; linarith
  have e' : r = u * Circle.exp x := by
    have h1 : Circle.exp x = r * u⁻¹ := by
      ext
      have := Complex.norm_mul_exp_arg_mul_I ((r * u⁻¹ : Circle) : ℂ)
      rwa [Circle.norm_coe, ofReal_one, one_mul] at this
    rw [h1, mul_comm r, mul_inv_cancel_left]
  conv_lhs => rw [e', e, Circle.exp_add]
  rw [← mul_assoc, mul_pow (u * _), circle_exp_pow_five, mul_one]

/-- The direction of an edge. -/
lemma exists_direction (z w : ℂ) : ∃ u : Circle, w = z + (dist z w : ℝ) * u := by
  refine ⟨Circle.exp (arg (w - z)), ?_⟩
  rw [Circle.coe_exp, dist_comm, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I]; ring

lemma exists_edgeState {P Q : Placed} (h : NonOverlap P Q) :
    ∃ a ∈ Set.Icc 0 (2 * Real.pi / 5), ∃ c ∈ Set.Icc 0 (2 * Real.pi / 5),
      EdgeState P Q (dist P.center Q.center) a c := by
  have hd : 0 < dist P.center Q.center :=
    lt_of_lt_of_le (by linarith [kappa_pos]) (Placed.two_kappa_le_dist h)
  obtain ⟨u, hu⟩ := exists_direction P.center Q.center
  obtain ⟨a, ha, ea⟩ := exists_rot_angle P.rot u
  obtain ⟨c, hc, ec⟩ := exists_rot_angle Q.rot u
  exact ⟨a, ha, c, hc, hd, u, hu, ea, ec⟩

/-- The same edge, seen from the triangle on the other side. -/
lemma EdgeState.symm {P Q : Placed} {d a c : ℝ} (h : EdgeState P Q d a c) :
    EdgeState Q P d (c + Real.pi / 5) (a + Real.pi / 5) := by
  obtain ⟨hd, u, hu, ea, ec⟩ := h
  have key (x : ℝ) : (-u * Circle.exp (x + Real.pi / 5)) ^ 5 = (u * Circle.exp x) ^ 5 := by
    have h1 : -u = u * Circle.exp Real.pi := by ext; simp
    have h2 : (Circle.exp Real.pi * Circle.exp (Real.pi / 5)) ^ 5 = 1 := by
      rw [← Circle.exp_add, show Real.pi + Real.pi / 5 = 2 * Real.pi / 5 * (3 : ℤ) by
        push_cast; ring, circle_exp_pow_five]
    rw [h1, Circle.exp_add, mul_mul_mul_comm, mul_pow (u * _), h2, mul_one]
  exact ⟨hd, -u, by rw [hu]; simp, by rw [key, ec], by rw [key, ea]⟩

/-- The rotations are determined up to multiples of `2π/5`. -/
lemma EdgeState.add_int {P Q : Placed} {d a c : ℝ} (h : EdgeState P Q d a c) (m n : ℤ) :
    EdgeState P Q d (a + 2 * Real.pi / 5 * m) (c + 2 * Real.pi / 5 * n) := by
  obtain ⟨hd, u, hu, ea, ec⟩ := h
  refine ⟨hd, u, hu, ?_, ?_⟩ <;>
    rw [Circle.exp_add, ← mul_assoc, mul_pow (u * _), circle_exp_pow_five, mul_one] <;> assumption

/-- The pentagon `B` with centre `b` and rotation `w` touches `A` and `C`, and it lies above the
edge between them. The angles of the triangle at `A` and `C` are not obtuse. -/
structure OuterAt (d a c w : ℝ) (b : ℂ) : Prop where
  nAC : NonOverlap (atAngle 0 a) (atAngle d c)
  nAB : NonOverlap (atAngle 0 a) (atAngle b w)
  nCB : NonOverlap (atAngle d c) (atAngle b w)
  tAB : Touch (atAngle 0 a) (atAngle b w)
  tCB : Touch (atAngle d c) (atAngle b w)
  im_pos : 0 < b.im
  re_nonneg : 0 ≤ b.re
  re_le : b.re ≤ d

/-- A pentagon in the frame of an edge. -/
lemma toSet_eq_image {P : Placed} {o z : ℂ} {u : Circle} {θ : ℝ} (hz : P.center = o + u * z)
    (hr : P.rot ^ 5 = (u * Circle.exp θ) ^ 5) :
    P.toSet = (Placed.mk o u).isometry '' (atAngle z θ).toSet := by
  have h0 : (Placed.mk o u).isometry 0 = o := by simp [Placed.isometry_apply]
  rw [image_toSet_of_rotation (u := u) (fun z ↦ by rw [h0, Placed.isometry_apply]),
    Placed.toSet_eq_iff]
  refine ⟨by rw [Placed.isometry_apply]; exact hz, ?_⟩
  exact_mod_cast congrArg ((↑) : Circle → ℂ) hr

lemma nonOverlap_of_image {P Q P' Q' : Placed} {f : ℂ ≃ᵢ ℂ} (hP : P.toSet = f '' P'.toSet)
    (hQ : Q.toSet = f '' Q'.toSet) (h : NonOverlap P Q) : NonOverlap P' Q' := by
  unfold NonOverlap at h ⊢
  have e (S : Set ℂ) : interior (f '' S) = f '' interior S := (f.toHomeomorph.image_interior S).symm
  rw [hP, hQ, e, e] at h
  exact (Set.disjoint_image_iff f.injective).1 h

lemma touch_of_image {P Q P' Q' : Placed} {f : ℂ ≃ᵢ ℂ} (hP : P.toSet = f '' P'.toSet)
    (hQ : Q.toSet = f '' Q'.toSet) (h : Touch P Q) : Touch P' Q' := by
  unfold Touch at h ⊢
  rw [hP, hQ, ← Set.image_inter f.injective] at h
  exact h.of_image

lemma fin_three_add : ∀ i : Fin 3, i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧ i + 1 + 1 = i + 2 ∧
    i + 1 + 2 = i ∧ i + 1 ≠ i + 2 ∧ i + 1 ≠ i ∧ i + 2 ≠ i := by decide

/-- Every nonobtuse triangle with outside double contact has this form. -/
theorem PTriangle.exists_outerAt {T : PTriangle} {i : Fin 3} {d a c : ℝ} (o : ¬ T.IsObtuse)
    (h : T.OuterContact i) (e : EdgeState (T.P (i + 1)) (T.P (i + 2)) d a c) :
    ∃ w ∈ Set.Icc 0 (2 * Real.pi / 5), ∃ b, OuterAt d a c w b ∧ T.len i = d ∧
      T.len (i + 2) = ‖b‖ ∧ T.len (i + 1) = ‖b - d‖ ∧ T.area = d * b.im / 2 := by
  obtain ⟨hd, u, hu, ea, ec⟩ := e
  obtain ⟨w, hw, ew⟩ := exists_rot_angle (T.P i).rot u
  have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hun : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  set z := (T.P (i + 1)).center
  set b : ℂ := (u : ℂ)⁻¹ * ((T.P i).center - z) with hb
  have hB : (T.P i).center = z + u * b := by rw [hb]; field_simp; ring
  have iA := toSet_eq_image (P := T.P (i + 1)) (o := z) (z := 0) (by simp [z]) ea
  have iC := toSet_eq_image (P := T.P (i + 2)) (o := z) (z := d) (by rw [hu]; ring) ec
  have iB := toSet_eq_image hB ew
  obtain ⟨i3, i4, i5, i6, n1, n2, n3⟩ := fin_three_add i
  have l0 : T.len i = d := by
    unfold len; rw [hu, dist_eq_norm]
    simp [z, abs_of_pos hd]
  have l2 : T.len (i + 2) = ‖b‖ := by
    unfold len; rw [i3, i4, hB, dist_eq_norm]
    simp [z]
  have l1 : T.len (i + 1) = ‖b - d‖ := by
    unfold len; rw [i5, i6, hB, hu, dist_eq_norm, ← norm_neg,
      show -(z + d * u - (z + u * b)) = u * (b - d) by ring, norm_mul, hun, one_mul]
  have hu2 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (u : ℂ); rw [hun, Complex.normSq_apply] at this; linarith
  have har : T.area = d * b.im / 2 := by
    have e1 : T.area = cross z (T.P (i + 2)).center (T.P i).center / 2 := by
      unfold area
      congr 1
      fin_cases i
      · exact (cross_rotate _ _ _).symm
      · exact cross_rotate _ _ _
      · rfl
    rw [e1, hu, hB]
    simp only [cross, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination d * b.im / 2 * hu2
  have hpos : 0 < T.area := by
    unfold area; linarith [T.ccw]
  have nb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have nbd : ‖b - d‖ ^ 2 = (b.re - d) ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have hij (k l : Fin 3) (hkl : k ≠ l) : NonOverlap (T.P k) (T.P l) := T.disjoint_interior hkl
  refine ⟨w, hw, b, ⟨nonOverlap_of_image iA iC (hij _ _ n1), nonOverlap_of_image iA iB (hij _ _ n2),
    nonOverlap_of_image iC iB (hij _ _ n3), touch_of_image iA iB h.1, touch_of_image iC iB h.2,
    ?_, ?_, ?_⟩, l0, l2, l1, har⟩
  · rw [har] at hpos
    by_contra hn
    nlinarith [mul_nonneg hd.le (neg_nonneg.2 (not_lt.1 hn))]
  · -- The angle at `A` is not obtuse.
    have h1 : ¬ T.len (i + 1 + 1) ^ 2 + T.len (i + 1 + 2) ^ 2 < T.len (i + 1) ^ 2 :=
      fun h ↦ o ⟨_, h⟩
    rw [i5, i6, l0, l1, l2, nb, nbd] at h1
    by_contra hn
    nlinarith [mul_pos hd (neg_pos.2 (not_le.1 hn))]
  · -- The angle at `C` is not obtuse.
    have h1 : ¬ T.len (i + 2 + 1) ^ 2 + T.len (i + 2 + 2) ^ 2 < T.len (i + 2) ^ 2 :=
      fun h ↦ o ⟨_, h⟩
    rw [i3, i4, l0, l1, l2, nb, nbd] at h1
    by_contra hn
    nlinarith [mul_pos hd (sub_pos.2 (not_le.1 hn))]

/-! ### The two lines -/

/-- The greatest value of `cos (θ + 2πm/5)`: the distance from the centre of a pentagon to its
supporting line in a direction at the angle `θ` from a vertex. -/
noncomputable def support (θ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : Fin 5 ↦ Real.cos (θ + 2 * Real.pi * (m : ℕ) / 5)

/-- The angle of the normal of a line which separates `B` from a base pentagon with rotation `a`. If
`own` is true, the line is parallel to an edge of the base pentagon, and otherwise to one of `B`. -/
noncomputable def lineAngle (own : Bool) (k : Fin 5) (a w : ℝ) : ℝ :=
  if own then a + 2 * Real.pi * (k : ℕ) / 5 + Real.pi / 5 else w + 2 * Real.pi * (k : ℕ) / 5

lemma lineAngle_true (k : Fin 5) (a w : ℝ) :
    lineAngle true k a w = a + 2 * Real.pi * (k : ℕ) / 5 + Real.pi / 5 := by simp [lineAngle]

lemma lineAngle_false (k : Fin 5) (a w : ℝ) :
    lineAngle false k a w = w + 2 * Real.pi * (k : ℕ) / 5 := by simp [lineAngle]

lemma exists_fin_five (m : ℤ) : ∃ (k : Fin 5) (q : ℤ), m = (k : ℕ) + 5 * q :=
  ⟨⟨(m % 5).toNat, by omega⟩, m / 5, by simp only; omega⟩

lemma cos_eq_of_add {x y : ℝ} (n : ℤ) (h : x = y + n * (2 * Real.pi)) :
    Real.cos x = Real.cos y := by
  rw [h, Real.cos_add_int_mul_two_pi]

/-- We may use any integer in the definition of `support`. -/
lemma cos_le_support (θ : ℝ) (m : ℤ) : Real.cos (θ + 2 * Real.pi * m / 5) ≤ support θ := by
  obtain ⟨k, q, rfl⟩ := exists_fin_five m
  rw [cos_eq_of_add (y := θ + 2 * Real.pi * (k : ℕ) / 5) q (by push_cast; ring)]
  exact Finset.le_sup' (fun m : Fin 5 ↦ Real.cos (θ + 2 * Real.pi * (m : ℕ) / 5))
    (Finset.mem_univ k)

lemma exists_support_eq (θ : ℝ) :
    ∃ m : Fin 5, support θ = Real.cos (θ + 2 * Real.pi * (m : ℕ) / 5) := by
  obtain ⟨m, -, h⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin 5)))
    Finset.univ_nonempty fun m : Fin 5 ↦ Real.cos (θ + 2 * Real.pi * (m : ℕ) / 5)
  exact ⟨m, h⟩

lemma kappa_le_support (θ : ℝ) : kappa ≤ support θ := by
  obtain ⟨k, hk⟩ := exists_vertex_cos (-θ)
  refine hk.trans (le_trans (le_of_eq ?_) (cos_le_support θ (k : ℕ)))
  congr 1; push_cast; ring

/-- The unit vector at the angle `φ`. -/
noncomputable def unitAt (φ : ℝ) : ℂ := Complex.exp (φ * I)

lemma dot_unitAt (φ : ℝ) (z : ℂ) : dot (unitAt φ) z = Real.cos φ * z.re + Real.sin φ * z.im := by
  rw [dot, unitAt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma dot_vert_atAngle (φ θ : ℝ) (z : ℂ) (k : Fin 5) : dot (unitAt φ) ((atAngle z θ).vert k) =
    dot (unitAt φ) z + Real.cos (θ + 2 * Real.pi * (k : ℕ) / 5 - φ) := by
  rw [Placed.vert, dot_add]
  congr 1
  rw [atAngle, Circle.coe_exp, stdVertex_eq, ← Complex.exp_add, ← add_mul, ← ofReal_add,
    dot_unitAt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  ring

/-- If the base pentagon and `B` touch, then the centre of `B` is on one of ten lines. -/
lemma exists_line {z b : ℂ} {a w : ℝ} (h : NonOverlap (atAngle z a) (atAngle b w))
    (ht : Touch (atAngle z a) (atAngle b w)) :
    ∃ o k, dot (unitAt (lineAngle o k a w)) (b - z) = kappa + support (w - a) := by
  obtain ⟨n, hs, h1 | h1⟩ := exists_sep_along_edge h ht
  · -- The line is parallel to an edge of the base pentagon.
    obtain ⟨j, hj, -⟩ := exists_edge hs.1 h1
    obtain ⟨k, q, hk⟩ := exists_fin_five ((j : ℕ) + 2)
    have hn : n = unitAt (lineAngle true k a w) := by
      have hk' : ((j : ℕ) : ℝ) + 2 = (k : ℕ) + 5 * q := by exact_mod_cast hk
      rw [hj, atAngle, Circle.coe_exp, stdVertex_eq, ← Complex.exp_add, ← neg_one_mul,
        ← Complex.exp_pi_mul_I, ← Complex.exp_add, unitAt, lineAngle_true,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨q, ?_⟩
      have : a + 2 * Real.pi * (k : ℕ) / 5 + Real.pi / 5 =
        Real.pi + a + 2 * Real.pi * (j : ℕ) / 5 - q * (2 * Real.pi) := by
        linear_combination -(2 * Real.pi / 5) * hk'
      rw [this]; push_cast; ring
    refine ⟨true, k, le_antisymm ?_ ?_⟩
    · -- A common point bounds the distance from above.
      obtain ⟨p, hp, hp'⟩ := ht
      have e1 := Placed.dot_le h1 hp
      have e2 : dot n b - support (w - a) ≤ dot n p := by
        refine Placed.le_dot (fun j ↦ ?_) hp'
        rw [hn, dot_vert_atAngle]
        have := cos_le_support (w - a) ((j : ℕ) - (k : ℕ) + 2)
        rw [show w - a + 2 * Real.pi * (((j : ℕ) - (k : ℕ) + 2 : ℤ) : ℝ) / 5 =
          w + 2 * Real.pi * (j : ℕ) / 5 - lineAngle true k a w + Real.pi by
            rw [lineAngle_true]; push_cast; ring, Real.cos_add_pi] at this
        linarith
      change dot n p ≤ dot n z + kappa at e1
      rw [← hn, dot_sub]; linarith
    · -- The extremal vertices bound it from below.
      obtain ⟨m, hm⟩ := exists_support_eq (w - a)
      obtain ⟨i, hi⟩ := (atAngle z a).exists_vert_ge hs.1
      obtain ⟨j, q', hj'⟩ := exists_fin_five ((k : ℕ) + (m : ℕ) + 3)
      have hj'' : ((k : ℕ) : ℝ) + (m : ℕ) + 3 = (j : ℕ) + 5 * q' := by exact_mod_cast hj'
      have e := hs.2 i j
      rw [hn] at e hi
      rw [dot_vert_atAngle _ w, cos_eq_of_add (y := w - a + 2 * Real.pi * (m : ℕ) / 5 + Real.pi)
        (-q') (by rw [lineAngle_true]; push_cast
                  linear_combination -(2 * Real.pi / 5) * hj''), Real.cos_add_pi, ← hm] at e
      change dot _ z + kappa ≤ _ at hi
      rw [dot_sub]; linarith
  · -- The line is parallel to an edge of `B`.
    obtain ⟨k, hk⟩ := exists_vertex_of_edge hs.1 h1
    have hn : n = unitAt (lineAngle false k a w) := by
      rw [hk, atAngle, Circle.coe_exp, stdVertex_eq, ← Complex.exp_add, ← add_mul, ← ofReal_add,
        lineAngle_false, unitAt]
    refine ⟨false, k, le_antisymm ?_ ?_⟩
    · obtain ⟨p, hp, hp'⟩ := ht
      have e1 := Placed.le_dot h1 hp'
      have e2 : dot n p ≤ dot n z + support (w - a) := by
        refine Placed.dot_le (fun j ↦ ?_) hp
        rw [hn, dot_vert_atAngle]
        have := cos_le_support (w - a) ((k : ℕ) - (j : ℕ))
        rw [show w - a + 2 * Real.pi * (((k : ℕ) - (j : ℕ) : ℤ) : ℝ) / 5 =
          -(a + 2 * Real.pi * (j : ℕ) / 5 - lineAngle false k a w) by
            rw [lineAngle_false]; push_cast; ring, Real.cos_neg] at this
        linarith
      change dot n b - kappa ≤ dot n p at e1
      rw [← hn, dot_sub]; linarith
    · obtain ⟨m, hm⟩ := exists_support_eq (w - a)
      obtain ⟨j, hj⟩ := (atAngle b w).exists_vert_le hs.1
      obtain ⟨i, q, hi⟩ := exists_fin_five ((k : ℕ) - (m : ℕ))
      have hi' : ((k : ℕ) : ℝ) - (m : ℕ) = (i : ℕ) + 5 * q := by exact_mod_cast hi
      have e := hs.2 i j
      rw [hn] at e hj
      rw [dot_vert_atAngle _ a, cos_eq_of_add (y := -(w - a + 2 * Real.pi * (m : ℕ) / 5)) (-q)
        (by rw [lineAngle_false]; push_cast
            linear_combination -(2 * Real.pi / 5) * hi'), Real.cos_neg, ← hm] at e
      change _ ≤ dot _ b - kappa at hj
      rw [dot_sub]; linarith

/-- The centre of `B` is on one of ten lines for `A` and on one of ten lines for `C`. For `C` we
measure the angle `u` from the opposite direction, so that both angles are acute in the main
case. -/
theorem OuterAt.exists_lines {d a c w : ℝ} {b : ℂ} (h : OuterAt d a c w b) :
    ∃ (o o' : Bool) (k k' : Fin 5) (s u : ℝ), s = lineAngle o k a w ∧
      u = Real.pi - lineAngle o' k' c w ∧
      Real.cos s * b.re + Real.sin s * b.im = kappa + support (w - a) ∧
      Real.cos u * (d - b.re) + Real.sin u * b.im = kappa + support (w - c) := by
  obtain ⟨o, k, e⟩ := exists_line h.nAB h.tAB
  obtain ⟨o', k', e'⟩ := exists_line h.nCB h.tCB
  refine ⟨o, o', k, k', _, _, rfl, rfl, ?_, ?_⟩
  · rw [← e, dot_unitAt, sub_zero]
  · rw [← e', dot_unitAt, Real.cos_pi_sub, Real.sin_pi_sub]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im]; ring

section Crossing

variable {d s u r₁ r₂ : ℝ} {b : ℂ}

lemma crossing_im (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (d - b.re) + Real.sin u * b.im = r₂) :
    b.im * Real.sin (s + u) = Real.cos s * (r₂ - d * Real.cos u) + Real.cos u * r₁ := by
  rw [Real.sin_add]; linear_combination Real.cos s * h₂ + Real.cos u * h₁

lemma crossing_re (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (d - b.re) + Real.sin u * b.im = r₂) :
    b.re * Real.sin (s + u) =
      r₁ * Real.sin u - r₂ * Real.sin s + d * Real.cos u * Real.sin s := by
  rw [Real.sin_add]; linear_combination Real.sin u * h₁ - Real.sin s * h₂

/-- The condition for the area. The left side is `d · b.im - 2r`, multiplied by `sin (s + u)`. If
`r₁` and `r₂` are replaced by smaller numbers, for instance by one of the five cosines in `support`,
then it becomes smaller, because `cos s` and `cos u` are not negative. -/
lemma le_area_of_nonneg {r r₁' r₂' : ℝ} (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (d - b.re) + Real.sin u * b.im = r₂) (hd : 0 ≤ d) (hs : 0 ≤ Real.cos s)
    (hu : 0 ≤ Real.cos u) (hr₁ : r₁' ≤ r₁) (hr₂ : r₂' ≤ r₂) (hsu : 0 < Real.sin (s + u))
    (h : 0 ≤ d * (Real.cos s * (r₂' - d * Real.cos u) + Real.cos u * r₁') -
      2 * r * Real.sin (s + u)) : r ≤ d * b.im / 2 := by
  have e := crossing_im h₁ h₂
  have a₁ := mul_le_mul_of_nonneg_left hr₁ (mul_nonneg hd hu)
  have a₂ := mul_le_mul_of_nonneg_left hr₂ (mul_nonneg hd hs)
  refine le_of_mul_le_mul_right ?_ hsu
  linear_combination (h + a₁ + a₂) / 2 - d / 2 * e

end Crossing

/-- A condition which excludes a box: the vector `z` is longer than `l`, because its projection to
the direction `(p, q)` is. We use it for `z = b` and `z = b - d`. -/
lemma lt_norm_of_pos {z : ℂ} {p q l m : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (hm : 0 < m)
    (h : 0 < p * (z.re * m) + q * (z.im * m) - l * m) : l < ‖z‖ := by
  have h1 := dot_le_norm ⟨p, q⟩ z
  have h2 : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← dot_self]; simp only [dot]; linarith
  rw [h2, one_mul] at h1
  simp only [dot] at h1
  refine lt_of_lt_of_le ?_ h1
  refine lt_of_mul_lt_mul_right ?_ hm.le
  linarith

/-- The opposite condition. The projection to the orthogonal direction is small on a small box, so
its square does not matter much. -/
lemma norm_lt_of_pos {z : ℂ} {p q l m t : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (hm : 0 < m)
    (h1 : 1.2 * m ≤ p * (z.re * m) + q * (z.im * m)) (ht : |p * z.im - q * z.re| ≤ t)
    (h : 0 < l * m - (p * (z.re * m) + q * (z.im * m)) - t ^ 2 / 2.4 * m) : ‖z‖ < l := by
  have e1 : 1.2 ≤ p * z.re + q * z.im := le_of_mul_le_mul_right (by linarith) hm
  have e2 : p * z.re + q * z.im + t ^ 2 / 2.4 < l := lt_of_mul_lt_mul_right (by linarith) hm.le
  have e3 : ‖z‖ ^ 2 = (p * z.re + q * z.im) ^ 2 + (p * z.im - q * z.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination -(z.re ^ 2 + z.im ^ 2) * hpq
  have e4 : (p * z.im - q * z.re) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
  set a := p * z.re + q * z.im
  obtain ⟨v, hv⟩ : ∃ v, v = t ^ 2 / 2.4 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv' : t ^ 2 = 2.4 * v := by rw [hv]; ring
  rw [← hv] at e2
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  have e5 : (a + v) ^ 2 < l ^ 2 := pow_lt_pow_left₀ e2 (by linarith) two_ne_zero
  nlinarith [mul_le_mul_of_nonneg_right e1 hv0, sq_nonneg v]

/-! ### Pairs of lines which are not in the main case

The bounds hold for `1.72 ≤ d ≤ 2.1`. By Lemma 4.9 and because of the areas, all edges which occur
are in this range. The greatest bound we need is `2 a_crit + ε_M - a₀ < 1.352`, and
`0.79 · 1.72 > 1.358`. -/

lemma OuterAt.sq_dist {d a c w : ℝ} {b : ℂ} (h : OuterAt d a c w b) :
    2.6179 ≤ b.re ^ 2 + b.im ^ 2 ∧ 2.6179 ≤ (d - b.re) ^ 2 + b.im ^ 2 := by
  have hk := kappa_bounds.1
  have h1 : 2 * kappa ≤ dist 0 b := Placed.two_kappa_le_dist h.nAB
  have h2 : 2 * kappa ≤ dist (d : ℂ) b := Placed.two_kappa_le_dist h.nCB
  have e1 : dist 0 b ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [dist_zero_left, Complex.sq_norm, normSq_apply]; ring
  have e2 : dist (d : ℂ) b ^ 2 = (d - b.re) ^ 2 + b.im ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm, normSq_apply]; simp; ring
  constructor
  · rw [← e1]; nlinarith
  · rw [← e2]; nlinarith

/-- If the centre of `B` is far from `A` in the direction of the edge, then it is still high
enough, because of its distance from `C`. -/
private lemma area_aux {d x y : ℝ} (hd : 1.72 ≤ d) (hd' : d ≤ 2.1) (hy : 0 < y) (hx : 1.618 ≤ x)
    (hx' : x ≤ d) (h : 2.6179 ≤ (d - x) ^ 2 + y ^ 2) : 1.38 ≤ d * y / 2 := by
  have h1 : (d - x) ^ 2 ≤ (d - 1.618) ^ 2 := by nlinarith
  have h2 : 2.6179 - (d - 1.618) ^ 2 ≤ y ^ 2 := by linarith
  by_contra hn
  have h3 : (d * y) ^ 2 < 2.76 ^ 2 := by
    have := mul_pos (by linarith : 0 < d) hy
    nlinarith
  have h4 : d ^ 2 * (2.6179 - (d - 1.618) ^ 2) ≤ (d * y) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
  obtain ⟨t, rfl⟩ : ∃ t, d = 1.72 + t := ⟨d - 1.72, by ring⟩
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ 0.38 := by linarith
  have h5 : 2.95 + 3.44 * t ≤ (1.72 + t) ^ 2 := by nlinarith
  have h6 : 2.607 - 0.59 * t ≤ 2.6179 - (1.72 + t - 1.618) ^ 2 := by nlinarith
  have h7 := mul_le_mul h5 h6 (by linarith) (sq_nonneg _)
  nlinarith [mul_nonneg t0 (sub_nonneg.2 t1)]

/-- One of the angles is not acute. -/
theorem OuterAt.area_ge_of_not_acute {d a c w s u : ℝ} {b : ℂ} (h : OuterAt d a c w b)
    (hd : 1.72 ≤ d) (hd' : d ≤ 2.1)
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = kappa + support (w - a))
    (h₂ : Real.cos u * (d - b.re) + Real.sin u * b.im = kappa + support (w - c))
    (hsu : Real.sin s ≤ 0 ∨ Real.cos s ≤ 0 ∨ Real.sin u ≤ 0 ∨ Real.cos u ≤ 0) :
    1.38 ≤ d * b.im / 2 := by
  obtain ⟨q1, q2⟩ := h.sq_dist
  have hy := h.im_pos
  have hx := h.re_nonneg
  have hx' := h.re_le
  have k0 := kappa_bounds.1
  have k1 := kappa_le_support (w - a)
  have k2 := kappa_le_support (w - c)
  have high (hy' : 1.618 ≤ b.im) : 1.38 ≤ d * b.im / 2 := by nlinarith
  rcases hsu with hs | hs | hs | hs
  · have e := mul_nonneg (neg_nonneg.2 hs) hy.le
    have e' := mul_le_mul_of_nonneg_right (Real.cos_le_one s) hx
    exact area_aux hd hd' hy (x := b.re) (by linarith) hx' q2
  · have e := mul_nonneg (neg_nonneg.2 hs) hx
    have e' := mul_le_mul_of_nonneg_right (Real.sin_le_one s) hy.le
    exact high (by linarith)
  · have e := mul_nonneg (neg_nonneg.2 hs) hy.le
    have e' := mul_le_mul_of_nonneg_right (Real.cos_le_one u) (sub_nonneg.2 hx')
    refine area_aux hd hd' hy (x := d - b.re) (by linarith) (by linarith) ?_
    rwa [sub_sub_cancel]
  · have e := mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 hx')
    have e' := mul_le_mul_of_nonneg_right (Real.sin_le_one u) hy.le
    exact high (by linarith)

/-- The lines are nearly parallel. -/
theorem OuterAt.area_ge_of_parallel {d a c w s u : ℝ} {b : ℂ} (h : OuterAt d a c w b)
    (hd : 1.72 ≤ d) (hd' : d ≤ 2.1)
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = kappa + support (w - a))
    (h₂ : Real.cos u * (d - b.re) + Real.sin u * b.im = kappa + support (w - c))
    (hs : s ∈ Set.Icc 0 (Real.pi / 2)) (hu : u ∈ Set.Icc 0 (Real.pi / 2))
    (hsu : s + u ≤ 0.6 ∨ Real.pi - 0.07 ≤ s + u) : 0.79 * d ≤ d * b.im / 2 := by
  have hy := h.im_pos
  have hx := h.re_nonneg
  have hx' := sub_nonneg.2 h.re_le
  have k0 := kappa_bounds.1
  have k1 := kappa_le_support (w - a)
  have k2 := kappa_le_support (w - c)
  suffices H : 1.58 ≤ b.im by nlinarith
  rcases hsu with hsu | hsu
  · -- Both lines are nearly vertical. The sum of the two equations bounds `b.im`.
    have a1 := mul_le_mul_of_nonneg_right (Real.cos_le_one s) hx
    have a2 := mul_le_mul_of_nonneg_right (Real.cos_le_one u) hx'
    have a3 := mul_le_mul_of_nonneg_right (Real.sin_le hs.1) hy.le
    have a4 := mul_le_mul_of_nonneg_right (Real.sin_le hu.1) hy.le
    have a5 := mul_le_mul_of_nonneg_right hsu hy.le
    linarith
  · -- Both lines are nearly horizontal, with the slopes `e₁` and `e₂`.
    have c1 : Real.cos s ≤ Real.pi / 2 - s := by
      rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith [hs.2])
    have c2 : Real.cos u ≤ Real.pi / 2 - u := by
      rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith [hu.2])
    have p1 : 0 ≤ Real.pi / 2 - s := by linarith [hs.2]
    have p2 : 0 ≤ Real.pi / 2 - u := by linarith [hu.2]
    have p3 : (Real.pi / 2 - s) + (Real.pi / 2 - u) ≤ 0.07 := by linarith
    have a1 := mul_le_mul_of_nonneg_right c1 hx
    have a2 := mul_le_mul_of_nonneg_right c2 hx'
    have a3 := mul_le_mul_of_nonneg_right (Real.sin_le_one s) hy.le
    have a4 := mul_le_mul_of_nonneg_right (Real.sin_le_one u) hy.le
    generalize Real.pi / 2 - s = e₁ at *
    generalize Real.pi / 2 - u = e₂ at *
    by_contra hn
    rw [not_le] at hn
    have b1 : 0.038 < e₁ * b.re := by linarith
    have b2 : 0.038 < e₂ * (d - b.re) := by linarith
    have b3 : 0.038 ^ 2 < (e₁ * b.re) * (e₂ * (d - b.re)) := by nlinarith
    have b4 : (e₁ + e₂) * d ≤ 0.07 * 2.1 := by
      exact mul_le_mul p3 hd' (by linarith) (by norm_num)
    have b5 : 0 ≤ e₁ * (d - b.re) := mul_nonneg p1 hx'
    have b6 : 0 ≤ e₂ * b.re := mul_nonneg p2 hx
    have b7 : e₁ * (d - b.re) + e₂ * b.re < 0.0711 := by linarith
    have b8 : e₁ * (d - b.re) * (e₂ * b.re) = e₁ * b.re * (e₂ * (d - b.re)) := by ring
    have b9 : (e₁ * (d - b.re) + e₂ * b.re) ^ 2 ≤ 0.0711 ^ 2 :=
      pow_le_pow_left₀ (add_nonneg b5 b6) b7.le 2
    linarith [sq_nonneg (e₁ * (d - b.re) - e₂ * b.re)]

/-! ### Sums of products of cosines on a box -/

/-- The function `coef · D^k · cos (p + P·h) · cos (q + Q·h)` of the length `D` and the three angles
`h = (a, c, w)`, measured from the centre of a box. A sine is a cosine with another phase. -/
structure Term where
  /-- The coefficient. -/
  coef : ℝ
  /-- The exponent of the length. -/
  k : ℕ
  /-- The phase of the first cosine at the centre. -/
  p : ℝ
  /-- The phase of the second cosine at the centre. -/
  q : ℝ
  /-- The linear form in the first cosine. -/
  P : Fin 3 → ℝ
  /-- The linear form in the second cosine. -/
  Q : Fin 3 → ℝ

namespace Term

variable (t : Term) (d δ : ℝ) (r : Fin 3 → ℝ)

/-- The value of the function. -/
noncomputable def eval (D : ℝ) (h : Fin 3 → ℝ) : ℝ :=
  t.coef * D ^ t.k * Real.cos (t.p + ∑ i, t.P i * h i) * Real.cos (t.q + ∑ i, t.Q i * h i)

/-- The value at the centre. -/
noncomputable def value : ℝ := t.coef * d ^ t.k * Real.cos t.p * Real.cos t.q

/-- The coefficient of `h i` in the linear part. -/
noncomputable def slope (i : Fin 3) : ℝ :=
  -(t.coef * d ^ t.k * (Real.sin t.p * Real.cos t.q * t.P i + Real.cos t.p * Real.sin t.q * t.Q i))

/-- The coefficient of `D - d` in the linear part. -/
noncomputable def slopeLen : ℝ :=
  t.coef * (t.k * d ^ (t.k - 1)) * Real.cos t.p * Real.cos t.q

/-- The bound for the remainder, if `|h i| ≤ r i` and `|D - d| ≤ δ`. -/
noncomputable def rem : ℝ :=
  |t.coef| * (d ^ t.k *
      (((∑ i, |t.P i + t.Q i| * r i) ^ 2 + (∑ i, |t.P i - t.Q i| * r i) ^ 2) / 4) +
    t.k * d ^ (t.k - 1) * δ * ∑ i, (|t.P i| + |t.Q i|) * r i + if t.k = 2 then δ ^ 2 else 0)

end Term

/-- The elementary inequality behind the method. -/
lemma abs_cos_add_sub_le (θ h : ℝ) :
    |Real.cos (θ + h) - (Real.cos θ - h * Real.sin θ)| ≤ h ^ 2 / 2 := by
  wlog hh : 0 ≤ h generalizing θ h
  · have := this (-θ) (-h) (by linarith)
    rwa [← neg_add, Real.cos_neg, Real.cos_neg, Real.sin_neg, neg_mul_neg, neg_sq] at this
  have hd (x : ℝ) : HasDerivAt (fun x ↦ θ + x) 1 x := (hasDerivAt_id x).const_add θ
  have key (e : ℝ) (he : e = 1 ∨ e = -1) (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ x ^ 2 / 2 + e * (Real.cos (θ + x) - (Real.cos θ - x * Real.sin θ)) := by
    refine nonneg_of_hasDerivAt (f := fun x ↦ x ^ 2 / 2 +
      e * (Real.cos (θ + x) - (Real.cos θ - x * Real.sin θ)))
      (f' := fun x ↦ x + e * (Real.sin θ - Real.sin (θ + x))) (fun y ↦ ?_) (by simp)
      (fun y hy ↦ ?_) hx
    · have := (((hasDerivAt_id y).pow 2).div_const 2).add (((hd y).cos.sub
        (((hasDerivAt_id y).mul_const (Real.sin θ)).const_sub (Real.cos θ))).const_mul e)
      refine this.congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
    · refine nonneg_of_hasDerivAt (f := fun y ↦ y + e * (Real.sin θ - Real.sin (θ + y)))
        (f' := fun y ↦ 1 - e * Real.cos (θ + y)) (fun z ↦ ?_) (by simp) (fun z _ ↦ ?_) hy
      · refine ((hasDerivAt_id z).add
          (((hd z).sin.const_sub (Real.sin θ)).const_mul e)).congr_deriv ?_
        ring
      · rcases he with rfl | rfl <;>
          linarith [Real.cos_le_one (θ + z), Real.neg_one_le_cos (θ + z)]
  rw [abs_le]
  constructor
  · linarith [key 1 (Or.inl rfl) h hh]
  · linarith [key (-1) (Or.inr rfl) h hh]

/-- The same for a product of two cosines. -/
lemma abs_cos_mul_cos_sub_le (p q X Y : ℝ) :
    |Real.cos (p + X) * Real.cos (q + Y) - (Real.cos p * Real.cos q -
      (Real.sin p * Real.cos q * X + Real.cos p * Real.sin q * Y))| ≤
      ((X + Y) ^ 2 + (X - Y) ^ 2) / 4 := by
  have h1 := abs_le.1 (abs_cos_add_sub_le (p + q) (X + Y))
  have h2 := abs_le.1 (abs_cos_add_sub_le (p - q) (X - Y))
  have e : Real.cos (p + X) * Real.cos (q + Y) =
      (Real.cos (p + q + (X + Y)) + Real.cos (p - q + (X - Y))) / 2 := by
    rw [show p + q + (X + Y) = (p + X) + (q + Y) by ring,
      show p - q + (X - Y) = (p + X) - (q + Y) by ring, Real.cos_add (p + X), Real.cos_sub (p + X)]
    ring
  rw [Real.cos_add p q, Real.sin_add] at h1
  rw [Real.cos_sub p q, Real.sin_sub] at h2
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The bound of order zero. -/
lemma abs_cos_mul_cos_sub_le' (p q X Y : ℝ) :
    |Real.cos (p + X) * Real.cos (q + Y) - Real.cos p * Real.cos q| ≤ |X| + |Y| := by
  have h1 : |Real.cos (p + X) - Real.cos p| ≤ |X| := by
    simpa using Real.abs_cos_sub_cos_le (p + X) p
  have h2 : |Real.cos (q + Y) - Real.cos q| ≤ |Y| := by
    simpa using Real.abs_cos_sub_cos_le (q + Y) q
  rw [show Real.cos (p + X) * Real.cos (q + Y) - Real.cos p * Real.cos q =
    (Real.cos (p + X) - Real.cos p) * Real.cos (q + Y) +
      Real.cos p * (Real.cos (q + Y) - Real.cos q) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2

lemma abs_sum_mul_le {n : ℕ} {f h r : Fin n → ℝ} (hh : ∀ i, |h i| ≤ r i) :
    |∑ i, f i * h i| ≤ ∑ i, |f i| * r i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _))

lemma abs_pow_sub_le {k : ℕ} (hk : k ≤ 2) {d δ D : ℝ} (hD : |D - d| ≤ δ) :
    |D ^ k - d ^ k - k * d ^ (k - 1) * (D - d)| ≤ if k = 2 then δ ^ 2 else 0 := by
  interval_cases k
  · simp
  · simp
  · simp only [↓reduceIte]
    rw [show D ^ 2 - d ^ 2 - (2 : ℕ) * d ^ (2 - 1) * (D - d) = (D - d) ^ 2 by
      push_cast; ring, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2

theorem Term.abs_sub_le (t : Term) {d δ D : ℝ} {r h : Fin 3 → ℝ} (hk : t.k ≤ 2) (hd : 0 ≤ d)
    (hD : |D - d| ≤ δ) (hh : ∀ i, |h i| ≤ r i) :
    |t.eval D h - (t.value d + t.slopeLen d * (D - d) + ∑ i, t.slope d i * h i)| ≤
      t.rem d δ r := by
  have e0 : ∑ i, t.slope d i * h i = -(t.coef * d ^ t.k * (Real.sin t.p * Real.cos t.q *
      (∑ i, t.P i * h i) + Real.cos t.p * Real.sin t.q * ∑ i, t.Q i * h i)) := by
    simp only [Term.slope, Fin.sum_univ_three]; ring
  have eX : (∑ i, t.P i * h i) + ∑ i, t.Q i * h i = ∑ i, (t.P i + t.Q i) * h i := by
    simp only [Fin.sum_univ_three]; ring
  have eY : (∑ i, t.P i * h i) - ∑ i, t.Q i * h i = ∑ i, (t.P i - t.Q i) * h i := by
    simp only [Fin.sum_univ_three]; ring
  have eZ : (∑ i, |t.P i| * r i) + ∑ i, |t.Q i| * r i = ∑ i, (|t.P i| + |t.Q i|) * r i := by
    simp only [Fin.sum_univ_three]; ring
  have b1 := abs_sum_mul_le (f := fun i ↦ t.P i + t.Q i) hh
  have b2 := abs_sum_mul_le (f := fun i ↦ t.P i - t.Q i) hh
  have b3 := add_le_add (abs_sum_mul_le (f := t.P) hh) (abs_sum_mul_le (f := t.Q) hh)
  rw [← eX] at b1
  rw [← eY] at b2
  rw [eZ] at b3
  rw [e0]
  unfold Term.eval Term.value Term.slopeLen Term.rem
  -- From now on only the values `X` and `Y` of the two linear forms matter.
  generalize ∑ i, t.P i * h i = X at *
  generalize ∑ i, t.Q i * h i = Y at *
  have c1 := abs_cos_mul_cos_sub_le t.p t.q X Y
  have c2 := (abs_cos_mul_cos_sub_le' t.p t.q X Y).trans b3
  have c3 := abs_pow_sub_le hk hD (d := d)
  have c4 : |Real.cos (t.p + X) * Real.cos (t.q + Y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.abs_cos_le_one _)
  have c5 : (X + Y) ^ 2 + (X - Y) ^ 2 ≤
      (∑ i, |t.P i + t.Q i| * r i) ^ 2 + (∑ i, |t.P i - t.Q i| * r i) ^ 2 := by
    refine add_le_add ?_ ?_
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hD
  set G := Real.cos (t.p + X) * Real.cos (t.q + Y) with hG
  set E := G - (Real.cos t.p * Real.cos t.q -
      (Real.sin t.p * Real.cos t.q * X + Real.cos t.p * Real.sin t.q * Y)) with hE
  rw [show t.coef * D ^ t.k * Real.cos (t.p + X) * Real.cos (t.q + Y) -
      (t.coef * d ^ t.k * Real.cos t.p * Real.cos t.q +
        t.coef * (t.k * d ^ (t.k - 1)) * Real.cos t.p * Real.cos t.q * (D - d) +
        -(t.coef * d ^ t.k *
          (Real.sin t.p * Real.cos t.q * X + Real.cos t.p * Real.sin t.q * Y))) =
      t.coef * (d ^ t.k * E + t.k * d ^ (t.k - 1) * (D - d) * (G - Real.cos t.p * Real.cos t.q) +
        (D ^ t.k - d ^ t.k - t.k * d ^ (t.k - 1) * (D - d)) * G) by rw [hE, hG]; ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hd _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hd _)
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t.k : ℝ) * d ^ (t.k - 1))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD (by positivity)) c2 (abs_nonneg _)
      (by positivity)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) c4).trans c3

/-- The bound for a sum of terms. -/
lemma abs_sum_eval_sub_le {d δ D : ℝ} {r h : Fin 3 → ℝ} (hd : 0 ≤ d) (hD : |D - d| ≤ δ)
    (hh : ∀ i, |h i| ≤ r i) : ∀ {L : List Term}, (∀ t ∈ L, t.k ≤ 2) →
    |(L.map (·.eval D h)).sum - ((L.map (·.value d)).sum + (L.map (·.slopeLen d)).sum * (D - d) +
      ∑ i, (L.map (·.slope d i)).sum * h i)| ≤ (L.map (·.rem d δ r)).sum
  | [], _ => by simp
  | t :: L, hk => by
    have h1 := abs_le.1 (t.abs_sub_le (hk t (by simp)) hd hD hh)
    have h2 := abs_le.1 (abs_sum_eval_sub_le hd hD hh (L := L) fun s hs ↦ hk s (by simp [hs]))
    simp only [List.map_cons, List.sum_cons, Fin.sum_univ_three] at h1 h2 ⊢
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The criterion for a box. The linear parts are added before we take absolute values. This is the
reason why the bound is much better than interval arithmetic. -/
theorem sum_pos {L : List Term} {d δ D : ℝ} {r h : Fin 3 → ℝ} (hk : ∀ t ∈ L, t.k ≤ 2) (hd : 0 ≤ d)
    (hD : |D - d| ≤ δ) (hh : ∀ i, |h i| ≤ r i)
    (H : |(L.map (·.slopeLen d)).sum| * δ + ∑ i, |(L.map (·.slope d i)).sum| * r i +
      (L.map (·.rem d δ r)).sum < (L.map (·.value d)).sum) :
    0 < (L.map (·.eval D h)).sum := by
  have h1 := abs_le.1 (abs_sum_eval_sub_le hd hD hh hk)
  have h2 := abs_le.1 (abs_sum_mul_le (f := fun i ↦ (L.map (·.slope d i)).sum) hh)
  have h3 : |(L.map (·.slopeLen d)).sum * (D - d)| ≤ |(L.map (·.slopeLen d)).sum| * δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  linarith [h1.1, h2.1, (abs_le.1 h3).1]

end PentagonPacking
