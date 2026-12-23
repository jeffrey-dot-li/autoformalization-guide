/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Packing
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Planar

/-!
# Geometry of the regular pentagon

* `exists_vertex_ge`: in every direction some vertex of the pentagon has support at least `κ`;
* `ball_subset_stdPentagon`, `stdPentagon_subset_closedBall`: the inscribed disc has radius
  `κ`, the circumscribed disc has radius `1`;
* `Placed`: a pentagon given by its centre and a rotation; every unit pentagon is of this form
  (`IsUnitPentagon.exists_placed`), and the centre is determined by the set
  (`Placed.center_eq`).
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric

/-! ### Vertices -/

lemma stdVertex_eq (k : Fin 5) :
    stdVertex k = Complex.exp (((2 * Real.pi * (k : ℕ) / 5 : ℝ) : ℂ) * I) := by
  unfold stdVertex; congr 1; push_cast; ring

lemma norm_stdVertex (k : Fin 5) : ‖stdVertex k‖ = 1 := by
  rw [stdVertex_eq]; exact Complex.norm_exp_ofReal_mul_I _

lemma sum_stdVertex : ∑ k, stdVertex k = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).geom_sum_eq_zero (by norm_num)
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h
  rw [stdVertex, ← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- For every angle `t` there is a vertex at angular distance at most `π/5`. -/
lemma exists_vertex_cos (t : ℝ) :
    ∃ k : Fin 5, kappa ≤ Real.cos (2 * Real.pi * (k : ℕ) / 5 - t) := by
  have hpi := Real.pi_pos
  -- Round `5 t / (2π)` to the nearest integer.
  set n : ℤ := round (5 * t / (2 * Real.pi)) with hn
  have hr := abs_sub_round (5 * t / (2 * Real.pi))
  rw [← hn] at hr
  have hk : 0 ≤ n % 5 := Int.emod_nonneg _ (by norm_num)
  have hk5 : n % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨⟨(n % 5).toNat, by omega⟩, ?_⟩
  have e1 : (((n % 5).toNat : ℕ) : ℝ) = n - 5 * (n / 5 : ℤ) := by
    have : (((n % 5).toNat : ℕ) : ℤ) = n - 5 * (n / 5) := by
      rw [Int.toNat_of_nonneg hk]; omega
    exact_mod_cast this
  have e2 : 2 * Real.pi * (((n % 5).toNat : ℕ) : ℝ) / 5 - t =
      (2 * Real.pi * n / 5 - t) - (n / 5 : ℤ) * (2 * Real.pi) := by rw [e1]; ring
  rw [e2, Real.cos_sub_int_mul_two_pi, ← Real.cos_abs]
  have e3 : |2 * Real.pi * n / 5 - t| ≤ Real.pi / 5 := by
    have : 2 * Real.pi * n / 5 - t = -(2 * Real.pi / 5) * (5 * t / (2 * Real.pi) - n) := by
      field_simp; ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by positivity)]
    nlinarith
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) e3

/-- In every direction `w`, some vertex has support at least `κ ‖w‖`. -/
lemma exists_vertex_ge (w : ℂ) :
    ∃ k, kappa * ‖w‖ ≤ (stdVertex k).re * w.re + (stdVertex k).im * w.im := by
  obtain ⟨k, hk⟩ := exists_vertex_cos (arg w)
  refine ⟨k, ?_⟩
  have h1 : w.re = ‖w‖ * Real.cos (arg w) := (Complex.norm_mul_cos_arg w).symm
  have h2 : w.im = ‖w‖ * Real.sin (arg w) := (Complex.norm_mul_sin_arg w).symm
  have h3 : (stdVertex k).re = Real.cos (2 * Real.pi * (k : ℕ) / 5) := by
    rw [stdVertex_eq, Complex.exp_ofReal_mul_I_re]
  have h4 : (stdVertex k).im = Real.sin (2 * Real.pi * (k : ℕ) / 5) := by
    rw [stdVertex_eq, Complex.exp_ofReal_mul_I_im]
  rw [h3, h4]
  rw [h1, h2]
  have := mul_le_mul_of_nonneg_left hk (norm_nonneg w)
  rw [Real.cos_sub] at this
  linarith

/-! ### The inscribed and circumscribed discs -/

lemma stdPentagon_subset_closedBall : stdPentagon ⊆ closedBall 0 1 := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ ⟨k, rfl⟩
  simp [norm_stdVertex]

lemma isClosed_stdPentagon : IsClosed stdPentagon := (finite_range _).isClosed_convexHull ℝ

lemma ball_subset_stdPentagon : ball 0 kappa ⊆ stdPentagon := by
  intro z hz
  by_contra hnot
  -- Separate `z` from the pentagon by a linear functional.
  obtain ⟨f, u, hfu, huz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    isClosed_stdPentagon hnot
  set w : ℂ := ⟨f 1, f I⟩ with hw
  have hf (y : ℂ) : f y = y.re * w.re + y.im * w.im := by
    have : y = y.re • (1 : ℂ) + y.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; rfl
  obtain ⟨k, hk⟩ := exists_vertex_ge w
  have h1 := hfu _ (subset_convexHull ℝ _ (mem_range_self k))
  rw [hf] at h1 huz
  have h2 : z.re * w.re + z.im * w.im ≤ ‖z‖ * ‖w‖ := by
    have : z.re * w.re + z.im * w.im = (z * (starRingEnd ℂ) w).re := by simp
    rw [this]
    exact (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have h3 : ‖z‖ < kappa := by simpa using hz
  have h4 : ‖z‖ * ‖w‖ ≤ kappa * ‖w‖ := mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
  linarith

/-! ### Placed pentagons -/

/-- A regular pentagon of circumradius `1`, given by its centre and a rotation. -/
@[ext] structure Placed where
  /-- The centre. -/
  center : ℂ
  /-- The rotation applied to `stdPentagon`. -/
  rot : Circle

/-- The set of points of a placed pentagon. -/
noncomputable def Placed.toSet (P : Placed) : Set ℂ :=
  (fun z ↦ P.center + P.rot * z) '' stdPentagon

/-- The isometry `z ↦ center + rot * z`. -/
noncomputable def Placed.isometry (P : Placed) : ℂ ≃ᵢ ℂ :=
  (rotation P.rot).toIsometryEquiv.trans (IsometryEquiv.addLeft P.center)

lemma Placed.isometry_apply (P : Placed) (z : ℂ) : P.isometry z = P.center + P.rot * z := by
  simp [Placed.isometry, rotation_apply]

lemma Placed.toSet_eq (P : Placed) : P.toSet = P.isometry '' stdPentagon := by
  unfold Placed.toSet; exact image_congr fun z _ ↦ (P.isometry_apply z).symm

lemma Placed.isUnitPentagon (P : Placed) : IsUnitPentagon P.toSet := ⟨P.isometry, P.toSet_eq⟩

lemma Placed.toSet_subset (P : Placed) : P.toSet ⊆ closedBall P.center 1 := by
  rintro _ ⟨z, hz, rfl⟩
  have := stdPentagon_subset_closedBall hz
  simpa [dist_eq_norm] using this

lemma Placed.ball_subset (P : Placed) : ball P.center kappa ⊆ P.toSet := by
  intro y hy
  refine ⟨(P.rot : ℂ)⁻¹ * (y - P.center), ball_subset_stdPentagon ?_, ?_⟩
  · simpa [dist_eq_norm] using hy
  · have : (P.rot : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp; ring

lemma conj_stdPentagon : (starRingEnd ℂ) '' stdPentagon = stdPentagon := by
  have h : (starRingEnd ℂ) '' range stdVertex = range stdVertex := by
    have key : ∀ k : Fin 5, (starRingEnd ℂ) (stdVertex k) = stdVertex (-k) := by
      intro k
      rw [stdVertex, stdVertex, ← Complex.exp_conj]
      have hc : (starRingEnd ℂ) (2 * Real.pi * I * ((k : ℕ) : ℂ) / 5) =
          -(2 * Real.pi * I * ((k : ℕ) : ℂ) / 5) := by
        have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
        have h5 : (starRingEnd ℂ) 5 = 5 := Complex.conj_ofNat 5
        simp only [map_div₀, map_mul, h2, h5, Complex.conj_ofReal, conj_I, map_natCast]; ring
      rw [hc, Complex.exp_eq_exp_iff_exists_int]
      fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by norm_num [Fin.neg_def]; ring⟩
      · exact ⟨-1, by norm_num [Fin.neg_def]; ring⟩
      · exact ⟨-1, by norm_num [Fin.neg_def]; ring⟩
      · exact ⟨-1, by norm_num [Fin.neg_def]; ring⟩
    ext z; constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨-k, (key k).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨stdVertex (-k), ⟨_, rfl⟩, by rw [key, neg_neg]⟩
  have := (Complex.conjLIE.toLinearEquiv.toLinearMap).image_convexHull (range stdVertex)
  calc (starRingEnd ℂ) '' stdPentagon = convexHull ℝ ((starRingEnd ℂ) '' range stdVertex) := this
    _ = stdPentagon := by rw [h]; rfl

/-- An isometric image of `stdPentagon` is a placed pentagon with centre the image of `0`. -/
lemma exists_placed (f : ℂ ≃ᵢ ℂ) :
    ∃ P : Placed, P.toSet = f '' stdPentagon ∧ P.center = f 0 := by
  -- Mazur–Ulam: `f` is affine, hence a rotation or a reflection up to translation.
  have hL : ∀ z, f z = f 0 + f.toRealLinearIsometryEquiv z := fun z ↦ by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]; ring
  obtain ⟨u, hu | hu⟩ := linear_isometry_complex f.toRealLinearIsometryEquiv
  · refine ⟨⟨f 0, u⟩, ?_, rfl⟩
    unfold Placed.toSet; congr 1; ext z
    rw [hL z, hu, rotation_apply]
  · refine ⟨⟨f 0, u⟩, ?_, rfl⟩
    unfold Placed.toSet
    conv_lhs => rw [← conj_stdPentagon]
    rw [image_image]; congr 1; ext z
    rw [hL z, hu]; simp [rotation_apply]

lemma IsUnitPentagon.exists_placed {P : Set ℂ} (h : IsUnitPentagon P) :
    ∃ Q : Placed, Q.toSet = P := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨Q, hQ, -⟩ := PentagonPacking.exists_placed f; exact ⟨Q, hQ⟩

/-- The centre is the only point whose closed unit disc contains the pentagon. -/
lemma Placed.eq_center_of_subset (P : Placed) {x : ℂ} (h : P.toSet ⊆ closedBall x 1) :
    x = P.center := by
  set y : ℂ := (P.rot : ℂ)⁻¹ * (x - P.center) with hy
  have hr : (P.rot : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h1 (k) : ‖stdVertex k - y‖ ≤ 1 := by
    have := h ⟨stdVertex k, subset_convexHull ℝ _ (mem_range_self k), rfl⟩
    rw [mem_closedBall, dist_eq_norm] at this
    have e : P.center + P.rot * stdVertex k - x = P.rot * (stdVertex k - y) := by
      rw [hy]; field_simp; ring
    rwa [e, norm_mul, Circle.norm_coe, one_mul] at this
  have h2 (k) : ‖y‖ ^ 2 ≤ 2 * ((stdVertex k).re * y.re + (stdVertex k).im * y.im) := by
    have a := pow_le_pow_left₀ (norm_nonneg _) (h1 k) 2
    have b := norm_stdVertex k
    have c : ‖stdVertex k‖ ^ 2 = 1 := by rw [b]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at a c ⊢
    simp only [sub_re, sub_im] at a
    nlinarith
  have h3 : ∑ _k : Fin 5, ‖y‖ ^ 2 ≤ 0 := by
    refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans (le_of_eq ?_)
    have r := congrArg re sum_stdVertex
    have i := congrArg im sum_stdVertex
    rw [re_sum] at r; rw [im_sum] at i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, r, i]
    simp
  have h4 : y = 0 := by
    simp at h3
    have : ‖y‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    simpa using this
  have : x - P.center = P.rot * y := by rw [hy]; field_simp
  rw [h4, mul_zero, sub_eq_zero] at this; exact this

lemma Placed.center_eq {P Q : Placed} (h : P.toSet = Q.toSet) : P.center = Q.center :=
  Q.eq_center_of_subset (h ▸ P.toSet_subset)

/-- Pentagons with disjoint interiors have centres at distance at least `2κ`. -/
lemma Placed.two_kappa_le_dist {P Q : Placed} (h : Disjoint (interior P.toSet) (interior Q.toSet)) :
    2 * kappa ≤ dist P.center Q.center := by
  have h1 : ball P.center kappa ⊆ interior P.toSet := interior_maximal P.ball_subset isOpen_ball
  have h2 : ball Q.center kappa ⊆ interior Q.toSet := interior_maximal Q.ball_subset isOpen_ball
  by_contra! hlt
  -- The midpoint of the centres lies in both interiors.
  have hm : midpoint ℝ P.center Q.center ∈ ball P.center kappa ∩ ball Q.center kappa := by
    constructor
    · rw [mem_ball, dist_midpoint_left]; norm_num; linarith
    · rw [mem_ball, dist_midpoint_right]; norm_num; linarith
  exact Set.disjoint_left.1 h (h1 hm.1) (h2 hm.2)

/-- Pentagons with centres at distance greater than `2` are disjoint. -/
lemma Placed.disjoint_of_two_lt {P Q : Placed} (h : 2 < dist P.center Q.center) :
    Disjoint P.toSet Q.toSet :=
  (closedBall_disjoint_closedBall (by linarith)).mono P.toSet_subset Q.toSet_subset

end PentagonPacking
