/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonGeometry
public import AutoformalizationGuide.CaseStudy.PentagonPacking.VolumeTriangle

/-!
# The area of the regular pentagon
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set Complex

lemma four_kappa_sq : 4 * kappa ^ 2 = 2 * kappa + 1 := by
  rw [kappa_eq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

lemma two_kappa_sq_sub_one : 2 * kappa ^ 2 - 1 = kappa - 1 / 2 := by
  nlinarith [four_kappa_sq]

lemma kappa_lt_one : kappa < 1 := by
  have h : kappa ^ 2 < 1 := by
    have hpos : 0 < sigma ^ 2 := sq_pos_of_pos sigma_pos
    nlinarith [sigma_sq]
  nlinarith [h, kappa_pos]

lemma four_kappa_sub_one_pos : 0 < 4 * kappa - 1 := by
  rw [kappa_eq]
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [h5]

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = kappa - 1 / 2 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul]
  change 2 * kappa ^ 2 - 1 = kappa - 1 / 2
  exact two_kappa_sq_sub_one

lemma sin_two_pi_div_five : Real.sin (2 * Real.pi / 5) = 2 * kappa * sigma := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.sin_two_mul]
  unfold kappa sigma
  ring

lemma stdVertex_zero : stdVertex 0 = 1 := by
  rw [stdVertex_eq]
  norm_num

lemma stdVertex_one : stdVertex 1 =
    ((kappa - 1 / 2 : ℝ) : ℂ) + ((2 * kappa * sigma : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_re]
    have h : (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5 : ℝ) = 2 * Real.pi / 5 := by norm_num
    rw [h, cos_two_pi_div_five]
    simp
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_im]
    have h : (2 * Real.pi * ((1 : Fin 5) : ℕ) / 5 : ℝ) = 2 * Real.pi / 5 := by norm_num
    rw [h, sin_two_pi_div_five]
    simp

lemma stdVertex_two : stdVertex 2 =
    (-((kappa : ℝ) : ℂ)) + ((sigma : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_re]
    have h : (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5 : ℝ) = Real.pi - Real.pi / 5 := by
      norm_num; ring
    rw [h, Real.cos_pi_sub]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rfl
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_im]
    have h : (2 * Real.pi * ((2 : Fin 5) : ℕ) / 5 : ℝ) = Real.pi - Real.pi / 5 := by
      norm_num; ring
    rw [h, Real.sin_pi_sub]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      neg_zero, zero_add]
    rfl

lemma stdVertex_three : stdVertex 3 =
    (-((kappa : ℝ) : ℂ)) - ((sigma : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_re]
    have h : (2 * Real.pi * ((3 : Fin 5) : ℕ) / 5 : ℝ) = Real.pi / 5 + Real.pi := by
      norm_num; ring
    rw [h, Real.cos_add_pi]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
    rfl
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_im]
    have h : (2 * Real.pi * ((3 : Fin 5) : ℕ) / 5 : ℝ) = Real.pi / 5 + Real.pi := by
      norm_num; ring
    rw [h, Real.sin_add_pi]
    simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      neg_zero, zero_sub]
    rfl

lemma stdVertex_four : stdVertex 4 =
    ((kappa - 1 / 2 : ℝ) : ℂ) - ((2 * kappa * sigma : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_re]
    have h : (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5 : ℝ) =
        2 * Real.pi - 2 * Real.pi / 5 := by norm_num; ring
    rw [h, Real.cos_two_pi_sub, cos_two_pi_div_five]
    simp
  · rw [stdVertex_eq, Complex.exp_ofReal_mul_I_im]
    have h : (2 * Real.pi * ((4 : Fin 5) : ℕ) / 5 : ℝ) =
        2 * Real.pi - 2 * Real.pi / 5 := by norm_num; ring
    rw [h, Real.sin_two_pi_sub, sin_two_pi_div_five]
    simp

lemma cross_012 :
    cross (stdVertex 0) (stdVertex 1) (stdVertex 2) = sigma * (4 * kappa - 1) := by
  simp [cross, stdVertex_zero, stdVertex_one, stdVertex_two]
  linear_combination (sigma / 2) * four_kappa_sq

lemma cross_023 :
    cross (stdVertex 0) (stdVertex 2) (stdVertex 3) = 2 * sigma * (kappa + 1) := by
  simp [cross, stdVertex_zero, stdVertex_two, stdVertex_three]
  ring

lemma cross_034 :
    cross (stdVertex 0) (stdVertex 3) (stdVertex 4) = sigma * (4 * kappa - 1) := by
  simp [cross, stdVertex_zero, stdVertex_three, stdVertex_four]
  linear_combination (sigma / 2) * four_kappa_sq

lemma cross_024 :
    cross (stdVertex 0) (stdVertex 2) (stdVertex 4) = 2 * sigma * (kappa + 1) := by
  simp [cross, stdVertex_zero, stdVertex_two, stdVertex_four]
  linear_combination (sigma / 2) * four_kappa_sq

lemma cross_convex_comb (a b x y : ℂ) (t u : ℝ) (h : t + u = 1) :
    cross a b (t • x + u • y) = t * cross a b x + u * cross a b y := by
  have hu : u = 1 - t := by linarith
  subst u
  unfold cross
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

lemma convex_cross_nonneg (a b : ℂ) : Convex ℝ {z : ℂ | 0 ≤ cross a b z} := by
  intro x hx y hy t u ht hu htu
  change 0 ≤ cross a b (t • x + u • y)
  rw [cross_convex_comb a b x y t u htu]
  exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hu hy)

lemma stdVertex_edge_nonneg (k j : Fin 5) :
    0 ≤ cross (stdVertex k) (stdVertex (k + 1)) (stdVertex j) := by
  fin_cases k <;> fin_cases j <;>
    simp [cross, stdVertex_zero, stdVertex_one, stdVertex_two, stdVertex_three,
      stdVertex_four]
  all_goals nlinarith [four_kappa_sq, four_kappa_sub_one_pos, sigma_pos, kappa_pos]

lemma tri_subset_stdPentagon (i j k : Fin 5) :
    tri (stdVertex i) (stdVertex j) (stdVertex k) ⊆ stdPentagon := by
  unfold tri stdPentagon
  apply convexHull_mono
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact mem_range_self i
  · exact mem_range_self j
  · exact mem_range_self k

lemma stdPentagon_subset_edge_halfplane (k : Fin 5) :
    stdPentagon ⊆ {z : ℂ | 0 ≤ cross (stdVertex k) (stdVertex (k + 1)) z} := by
  unfold stdPentagon
  refine convexHull_min ?_ (convex_cross_nonneg _ _)
  intro z hz
  rcases hz with ⟨j, rfl⟩
  exact stdVertex_edge_nonneg k j

lemma stdPentagon_edge_nonneg {z : ℂ} (hz : z ∈ stdPentagon) (k : Fin 5) :
    0 ≤ cross (stdVertex k) (stdVertex (k + 1)) z :=
  stdPentagon_subset_edge_halfplane k hz

lemma cross_012_pos : 0 < cross (stdVertex 0) (stdVertex 1) (stdVertex 2) := by
  rw [cross_012]
  exact mul_pos sigma_pos four_kappa_sub_one_pos

lemma cross_023_pos : 0 < cross (stdVertex 0) (stdVertex 2) (stdVertex 3) := by
  rw [cross_023]
  have hk : 0 < kappa + 1 := by linarith [kappa_pos]
  exact mul_pos (mul_pos (by norm_num) sigma_pos) hk

lemma cross_034_pos : 0 < cross (stdVertex 0) (stdVertex 3) (stdVertex 4) := by
  rw [cross_034]
  exact mul_pos sigma_pos four_kappa_sub_one_pos

lemma stdPentagon_subset_union :
    stdPentagon ⊆ tri (stdVertex 0) (stdVertex 1) (stdVertex 2) ∪
      tri (stdVertex 0) (stdVertex 2) (stdVertex 3) ∪
      tri (stdVertex 0) (stdVertex 3) (stdVertex 4) := by
  intro z hz
  have h01 : 0 ≤ cross (stdVertex 0) (stdVertex 1) z := by
    simpa using stdPentagon_edge_nonneg hz (0 : Fin 5)
  have h12 : 0 ≤ cross (stdVertex 1) (stdVertex 2) z := by
    simpa using stdPentagon_edge_nonneg hz (1 : Fin 5)
  have h23 : 0 ≤ cross (stdVertex 2) (stdVertex 3) z := by
    simpa using stdPentagon_edge_nonneg hz (2 : Fin 5)
  have h34 : 0 ≤ cross (stdVertex 3) (stdVertex 4) z := by
    simpa using stdPentagon_edge_nonneg hz (3 : Fin 5)
  have h40 : 0 ≤ cross (stdVertex 4) (stdVertex 0) z := by
    simpa using stdPentagon_edge_nonneg hz (4 : Fin 5)
  by_cases hA : cross (stdVertex 0) (stdVertex 2) z ≤ 0
  · left; left
    rw [mem_tri_iff cross_012_pos]
    refine ⟨h01, h12, ?_⟩
    have h : cross (stdVertex 2) (stdVertex 0) z =
        - cross (stdVertex 0) (stdVertex 2) z := cross_swap _ _ _
    rw [h]
    linarith
  · have hApos : 0 < cross (stdVertex 0) (stdVertex 2) z := not_le.mp hA
    by_cases hB : cross (stdVertex 0) (stdVertex 3) z ≤ 0
    · left; right
      rw [mem_tri_iff cross_023_pos]
      refine ⟨hApos.le, h23, ?_⟩
      have h : cross (stdVertex 3) (stdVertex 0) z =
          - cross (stdVertex 0) (stdVertex 3) z := cross_swap _ _ _
      rw [h]
      linarith
    · right
      have hBpos : 0 < cross (stdVertex 0) (stdVertex 3) z := not_le.mp hB
      rw [mem_tri_iff cross_034_pos]
      exact ⟨hBpos.le, h34, h40⟩

lemma stdPentagon_eq_union_tri :
    stdPentagon = tri (stdVertex 0) (stdVertex 1) (stdVertex 2) ∪
      tri (stdVertex 0) (stdVertex 2) (stdVertex 3) ∪
      tri (stdVertex 0) (stdVertex 3) (stdVertex 4) := by
  refine Subset.antisymm stdPentagon_subset_union ?_
  intro z hz
  rcases hz with hz | hz
  · rcases hz with hz | hz
    · exact tri_subset_stdPentagon 0 1 2 hz
    · exact tri_subset_stdPentagon 0 2 3 hz
  · exact tri_subset_stdPentagon 0 3 4 hz

lemma volume_cross_eq_zero {a b : ℂ} (hab : a ≠ b) :
    volume {z : ℂ | cross a b z = 0} = 0 := by
  let u : ℂ := b - a
  let l : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun w => u.re * w.im - u.im * w.re
      map_add' := by intro x y; simp; ring
      map_smul' := by intro r x; simp; ring }
  have hset : {z : ℂ | cross a b z = 0} =
      (fun z : ℂ => -a + z) ⁻¹' {w : ℂ | l w = 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage]
    have hzag : -a + z = z - a := by ring
    rw [hzag]
    change cross a b z = 0 ↔ l (z - a) = 0
    simp only [l, u]
    unfold cross
    simp
  rw [hset, measure_preimage_add volume (-a)]
  change volume (LinearMap.ker l : Set ℂ) = 0
  apply Measure.addHaar_submodule volume
  intro htop
  have hmem : (Complex.I * u) ∈ LinearMap.ker l := by
    rw [htop]
    trivial
  rw [LinearMap.mem_ker] at hmem
  change u.re * (I * u).im - u.im * (I * u).re = 0 at hmem
  simp [Complex.mul_re, Complex.mul_im] at hmem
  have hre : u.re = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have him : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hu0 : u = 0 := Complex.ext hre him
  apply hab
  have hba : b = a := sub_eq_zero.mp (show b - a = 0 from hu0)
  exact hba.symm

lemma stdVertex_zero_ne_two : stdVertex (0 : Fin 5) ≠ stdVertex 2 := by
  intro h
  have him := congrArg Complex.im h
  simp [stdVertex_zero, stdVertex_two] at him
  linarith [sigma_pos]

lemma stdVertex_zero_ne_three : stdVertex (0 : Fin 5) ≠ stdVertex 3 := by
  intro h
  have him := congrArg Complex.im h
  simp [stdVertex_zero, stdVertex_three] at him
  linarith [sigma_pos]

lemma tri_034_subset_halfplane_02 :
    tri (stdVertex 0) (stdVertex 3) (stdVertex 4) ⊆
      {z : ℂ | 0 ≤ cross (stdVertex 0) (stdVertex 2) z} := by
  unfold tri
  refine convexHull_min ?_ (convex_cross_nonneg _ _)
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simp [cross]
  · simp only [mem_ofPred_eq]
    rw [cross_023]
    have hk : 0 < kappa + 1 := by linarith [kappa_pos]
    exact (mul_pos (mul_pos (by norm_num) sigma_pos) hk).le
  · simp only [mem_ofPred_eq]
    rw [cross_024]
    have hk : 0 < kappa + 1 := by linarith [kappa_pos]
    exact (mul_pos (mul_pos (by norm_num) sigma_pos) hk).le

lemma volume_inter_tri12 :
    volume (tri (stdVertex 0) (stdVertex 1) (stdVertex 2) ∩
      tri (stdVertex 0) (stdVertex 2) (stdVertex 3)) = 0 := by
  refine measure_mono_null ?_ (volume_cross_eq_zero stdVertex_zero_ne_two)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  rw [mem_tri_iff cross_012_pos] at hz1
  rw [mem_tri_iff cross_023_pos] at hz2
  simp only [mem_ofPred_eq]
  have h1 : 0 ≤ cross (stdVertex 2) (stdVertex 0) z := hz1.2.2
  have h2 : 0 ≤ cross (stdVertex 0) (stdVertex 2) z := hz2.1
  rw [cross_swap] at h1
  linarith

lemma volume_inter_tri23 :
    volume (tri (stdVertex 0) (stdVertex 2) (stdVertex 3) ∩
      tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) = 0 := by
  refine measure_mono_null ?_ (volume_cross_eq_zero stdVertex_zero_ne_three)
  intro z hz
  rcases hz with ⟨hz2, hz3⟩
  rw [mem_tri_iff cross_023_pos] at hz2
  rw [mem_tri_iff cross_034_pos] at hz3
  simp only [mem_ofPred_eq]
  have h1 : 0 ≤ cross (stdVertex 3) (stdVertex 0) z := hz2.2.2
  have h2 : 0 ≤ cross (stdVertex 0) (stdVertex 3) z := hz3.1
  rw [cross_swap] at h1
  linarith

lemma volume_inter_tri13 :
    volume (tri (stdVertex 0) (stdVertex 1) (stdVertex 2) ∩
      tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) = 0 := by
  refine measure_mono_null ?_ (volume_cross_eq_zero stdVertex_zero_ne_two)
  intro z hz
  rcases hz with ⟨hz1, hz3⟩
  rw [mem_tri_iff cross_012_pos] at hz1
  have h2 : 0 ≤ cross (stdVertex 0) (stdVertex 2) z :=
    tri_034_subset_halfplane_02 hz3
  simp only [mem_ofPred_eq]
  have h1 : 0 ≤ cross (stdVertex 2) (stdVertex 0) z := hz1.2.2
  rw [cross_swap] at h1
  linarith

lemma volume_union_tri :
    volume (tri (stdVertex 0) (stdVertex 1) (stdVertex 2) ∪
      tri (stdVertex 0) (stdVertex 2) (stdVertex 3) ∪
      tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) =
    volume (tri (stdVertex 0) (stdVertex 1) (stdVertex 2)) +
      volume (tri (stdVertex 0) (stdVertex 2) (stdVertex 3)) +
      volume (tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) := by
  have h1 : MeasurableSet (tri (stdVertex 0) (stdVertex 1) (stdVertex 2)) :=
    (isClosed_tri _ _ _).measurableSet
  have h2 : MeasurableSet (tri (stdVertex 0) (stdVertex 2) (stdVertex 3)) :=
    (isClosed_tri _ _ _).measurableSet
  have h3 : MeasurableSet (tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) :=
    (isClosed_tri _ _ _).measurableSet
  have h12 : AEDisjoint volume (tri (stdVertex 0) (stdVertex 1) (stdVertex 2))
      (tri (stdVertex 0) (stdVertex 2) (stdVertex 3)) := volume_inter_tri12
  have h23 : AEDisjoint volume (tri (stdVertex 0) (stdVertex 2) (stdVertex 3))
      (tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) := volume_inter_tri23
  have h13 : AEDisjoint volume (tri (stdVertex 0) (stdVertex 1) (stdVertex 2))
      (tri (stdVertex 0) (stdVertex 3) (stdVertex 4)) := volume_inter_tri13
  rw [measure_union₀ h3.nullMeasurableSet (AEDisjoint.union_left h13 h23)]
  rw [measure_union₀ h2.nullMeasurableSet h12]

/-- `area(stdPentagon) = area_P = 5κσ`. -/
theorem volume_stdPentagon : volume stdPentagon = ENNReal.ofReal areaP := by
  rw [stdPentagon_eq_union_tri, volume_union_tri]
  rw [volume_tri, volume_tri, volume_tri]
  rw [abs_of_pos cross_012_pos, abs_of_pos cross_023_pos, abs_of_pos cross_034_pos]
  rw [cross_012, cross_023, cross_034]
  have hc1 : 0 ≤ sigma * (4 * kappa - 1) / 2 :=
    div_nonneg (mul_pos sigma_pos four_kappa_sub_one_pos).le (by norm_num)
  have hc2 : 0 ≤ 2 * sigma * (kappa + 1) / 2 := by
    have hk : 0 < kappa + 1 := by linarith [kappa_pos]
    exact div_nonneg (mul_pos (mul_pos (by norm_num) sigma_pos) hk).le (by norm_num)
  rw [← ENNReal.ofReal_add hc1 hc2]
  rw [← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc1]
  congr 1
  unfold areaP
  ring

end PentagonPacking
