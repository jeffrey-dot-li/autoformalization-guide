/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Planar

/-!
# The angle sum of a triangle, as an inequality between areas

The three corners of a triangle, cut off by discs of radius `ε`, have total area at most half
the area of a disc. This is the form of the angle sum used in the proof of Lemma 2.12.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set

private lemma volume_ker_eq_zero (f : ℂ →L[ℝ] ℝ) {w : ℂ} (hw : f w ≠ 0) :
    volume {z : ℂ | f z = 0} = 0 := by
  have hproper : LinearMap.ker (f : ℂ →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have hmem : w ∈ LinearMap.ker (f : ℂ →ₗ[ℝ] ℝ) := by
      rw [htop]
      trivial
    exact hw hmem
  have hzero := Measure.addHaar_submodule (volume : Measure ℂ)
    (LinearMap.ker (f : ℂ →ₗ[ℝ] ℝ)) hproper
  have hset : {z : ℂ | f z = 0} = (LinearMap.ker (f : ℂ →ₗ[ℝ] ℝ) : Set ℂ) := by
    ext z
    simp [LinearMap.mem_ker]
  rw [hset, hzero]

private lemma measure_le_of_subset_union_null {s t n : Set ℂ}
    (hs : s ⊆ t ∪ n) (hn : volume n = 0) : volume s ≤ volume t := by
  calc
    volume s ≤ volume (t ∪ n) := measure_mono hs
    _ ≤ volume t + volume n := measure_union_le t n
    _ = volume t := by simp [hn]

private lemma volume_six_cones_le (x y : ℂ →L[ℝ] ℝ) (ε : ℝ) :
    2 * (volume (Metric.ball (0 : ℂ) ε ∩ {w : ℂ | 0 < x w ∧ 0 < y w})
      + volume (Metric.ball (0 : ℂ) ε ∩ {w : ℂ | 0 < y w ∧ x w + y w < 0})
      + volume (Metric.ball (0 : ℂ) ε ∩ {w : ℂ | 0 < x w ∧ x w + y w < 0}))
    ≤ volume (Metric.ball (0 : ℂ) ε) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) ε
  let C1 : Set ℂ := B ∩ {w : ℂ | 0 < x w ∧ 0 < y w}
  let C2 : Set ℂ := B ∩ {w : ℂ | 0 < y w ∧ x w + y w < 0}
  let C3 : Set ℂ := B ∩ {w : ℂ | 0 < x w ∧ x w + y w < 0}
  let C4 : Set ℂ := B ∩ {w : ℂ | x w < 0 ∧ y w < 0}
  let C5 : Set ℂ := B ∩ {w : ℂ | y w < 0 ∧ 0 < x w + y w}
  let C6 : Set ℂ := B ∩ {w : ℂ | x w < 0 ∧ 0 < x w + y w}
  let f : Fin 6 → Set ℂ := fun i =>
    match i.val with
    | 0 => C1
    | 1 => C2
    | 2 => C3
    | 3 => C4
    | 4 => C5
    | _ => C6
  have hset4 : C4 = (fun z : ℂ => (-1 : ℝ) • z) ⁻¹' C1 := by
    ext w
    simp [C4, C1, B, Metric.mem_ball, map_neg]
  have hset5 : C5 = (fun z : ℂ => (-1 : ℝ) • z) ⁻¹' C2 := by
    ext w
    rw [show w ∈ C5 ↔ (w ∈ Metric.ball (0 : ℂ) ε ∧ y w < 0 ∧ 0 < x w + y w) from Iff.rfl,
      show (w ∈ (fun z : ℂ => (-1 : ℝ) • z) ⁻¹' C2) ↔ ((-1 : ℝ) • w ∈ Metric.ball (0 : ℂ) ε ∧
        0 < y ((-1 : ℝ) • w) ∧ x ((-1 : ℝ) • w) + y ((-1 : ℝ) • w) < 0) from Iff.rfl,
      mem_ball_zero_iff, mem_ball_zero_iff, map_smul, map_smul, norm_smul, smul_eq_mul, smul_eq_mul]
    refine and_congr (by simp) ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hset6 : C6 = (fun z : ℂ => (-1 : ℝ) • z) ⁻¹' C3 := by
    ext w
    rw [show w ∈ C6 ↔ (w ∈ Metric.ball (0 : ℂ) ε ∧ x w < 0 ∧ 0 < x w + y w) from Iff.rfl,
      show (w ∈ (fun z : ℂ => (-1 : ℝ) • z) ⁻¹' C3) ↔ ((-1 : ℝ) • w ∈ Metric.ball (0 : ℂ) ε ∧
        0 < x ((-1 : ℝ) • w) ∧ x ((-1 : ℝ) • w) + y ((-1 : ℝ) • w) < 0) from Iff.rfl,
      mem_ball_zero_iff, mem_ball_zero_iff, map_smul, map_smul, norm_smul, smul_eq_mul, smul_eq_mul]
    refine and_congr (by simp) ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hvol4 : volume C4 = volume C1 := by
    rw [hset4, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hvol5 : volume C5 = volume C2 := by
    rw [hset5, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hvol6 : volume C6 = volume C3 := by
    rw [hset6, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hm : ∀ i : Fin 6, MeasurableSet (f i) := by
    intro i
    fin_cases i <;> dsimp only [f] <;> simp only [C1, C2, C3, C4, C5, C6]
    · rw [Set.ofPred_and]
      exact measurableSet_ball.inter
        (isOpen_lt continuous_const x.continuous |>.measurableSet |>.inter
          (isOpen_lt continuous_const y.continuous).measurableSet)
    · rw [Set.ofPred_and]
      exact measurableSet_ball.inter
        (isOpen_lt continuous_const y.continuous |>.measurableSet |>.inter
          (isOpen_lt (x.continuous.add y.continuous) continuous_const).measurableSet)
    · rw [Set.ofPred_and]
      exact measurableSet_ball.inter
        (isOpen_lt continuous_const x.continuous |>.measurableSet |>.inter
          (isOpen_lt (x.continuous.add y.continuous) continuous_const).measurableSet)
    · rw [Set.ofPred_and]
      exact measurableSet_ball.inter
        (isOpen_lt x.continuous continuous_const |>.measurableSet |>.inter
          (isOpen_lt y.continuous continuous_const).measurableSet)
    · rw [Set.ofPred_and]
      exact measurableSet_ball.inter
        (isOpen_lt y.continuous continuous_const |>.measurableSet |>.inter
          (isOpen_lt continuous_const (x.continuous.add y.continuous)).measurableSet)
    · rw [Set.ofPred_and]
      exact measurableSet_ball.inter
        (isOpen_lt x.continuous continuous_const |>.measurableSet |>.inter
          (isOpen_lt continuous_const (x.continuous.add y.continuous)).measurableSet)
  have hdisj : Pairwise (fun i j : Fin 6 => Disjoint (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | (dsimp only [f]
         rw [Set.disjoint_left]
         intro w h1 h2
         simp only [C1, C2, C3, C4, C5, C6, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
         rcases h1 with ⟨_, h1a, h1b⟩
         rcases h2 with ⟨_, h2a, h2b⟩
         linarith)
  have hunion_sub : (⋃ i, f i) ⊆ B := by
    intro w hw
    rw [Set.mem_iUnion] at hw
    rcases hw with ⟨i, hi⟩
    fin_cases i <;> dsimp only [f] at hi <;>
      simp only [C1, C2, C3, C4, C5, C6, Set.mem_inter_iff] at hi
    all_goals exact hi.1
  have hdisj' : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint f := by
    intro i _ j _ hij
    exact hdisj hij
  calc
    2 * (volume (Metric.ball (0 : ℂ) ε ∩ {w : ℂ | 0 < x w ∧ 0 < y w})
      + volume (Metric.ball (0 : ℂ) ε ∩ {w : ℂ | 0 < y w ∧ x w + y w < 0})
      + volume (Metric.ball (0 : ℂ) ε ∩ {w : ℂ | 0 < x w ∧ x w + y w < 0}))
        = 2 * (volume C1 + volume C2 + volume C3) := by rfl
    _ = volume C1 + volume C2 + volume C3 + volume C4 + volume C5 + volume C6 := by
        rw [hvol4, hvol5, hvol6]
        ring
    _ = ∑ i : Fin 6, volume (f i) := by
        rw [Fin.sum_univ_six]
        norm_num [f]
    _ = volume (⋃ i, f i) := by
        have h := measure_biUnion_finset (μ := (volume : Measure ℂ))
          (s := Finset.univ) hdisj' (fun b _ => hm b)
        simpa using h.symm
    _ ≤ volume B := measure_mono hunion_sub

/-- The corners of a triangle at its three vertices have total area at most half a disc. -/
theorem two_mul_volume_corners_le {a b c : ℂ} (h : 0 < cross a b c) {ε : ℝ} (_hε : 0 < ε) :
    2 * (volume (tri a b c ∩ Metric.ball a ε) + volume (tri a b c ∩ Metric.ball b ε) +
      volume (tri a b c ∩ Metric.ball c ε)) ≤ volume (Metric.ball (0 : ℂ) ε) := by
  let u : ℂ := b - a
  let v : ℂ := c - a
  let x : ℂ →L[ℝ] ℝ := v.im • Complex.reCLM - v.re • Complex.imCLM
  let y : ℂ →L[ℝ] ℝ := (-u.im) • Complex.reCLM + u.re • Complex.imCLM
  let B : Set ℂ := Metric.ball (0 : ℂ) ε
  let C1 : Set ℂ := B ∩ {w : ℂ | 0 < x w ∧ 0 < y w}
  let C2 : Set ℂ := B ∩ {w : ℂ | 0 < y w ∧ x w + y w < 0}
  let C3 : Set ℂ := B ∩ {w : ℂ | 0 < x w ∧ x w + y w < 0}
  have hx_apply : ∀ w : ℂ, x w = w.re * v.im - w.im * v.re := by
    intro w
    simp [x]
    ring
  have hy_apply : ∀ w : ℂ, y w = u.re * w.im - u.im * w.re := by
    intro w
    simp [y]
    ring
  have hxu : x u = cross a b c := by
    rw [hx_apply]
    simp [u, v, cross]
  have hyv : y v = cross a b c := by
    rw [hy_apply]
    simp [u, v, cross]
  have hyu : y u = 0 := by
    rw [hy_apply]
    simp [u]
    ring
  have hca_a : ∀ w : ℂ, cross c a (a + w) = x w := by
    intro w
    rw [hx_apply]
    simp [cross, v]; ring
  have hab_a : ∀ w : ℂ, cross a b (a + w) = y w := by
    intro w
    rw [hy_apply]
    simp [cross, u]
  have hab_b : ∀ w : ℂ, cross a b (b + w) = y w := by
    intro w
    rw [hy_apply]
    simp [cross, u]; ring
  have hbc_b : ∀ w : ℂ, cross b c (b + w) = -(x w + y w) := by
    intro w
    rw [hx_apply, hy_apply]
    simp [cross, u, v]; ring
  have hca_c : ∀ w : ℂ, cross c a (c + w) = x w := by
    intro w
    rw [hx_apply]
    simp [cross, v]; ring
  have hbc_c : ∀ w : ℂ, cross b c (c + w) = -(x w + y w) := by
    intro w
    rw [hx_apply, hy_apply]
    simp [cross, u, v]; ring
  have hnull_x : volume {w : ℂ | x w = 0} = 0 := by
    refine volume_ker_eq_zero x (w := u) ?_
    rw [hxu]
    exact h.ne'
  have hnull_y : volume {w : ℂ | y w = 0} = 0 := by
    refine volume_ker_eq_zero y (w := v) ?_
    rw [hyv]
    exact h.ne'
  have hnull_sum : volume {w : ℂ | x w + y w = 0} = 0 := by
    have hker : volume {w : ℂ | (x + y) w = 0} = 0 := by
      refine volume_ker_eq_zero (x + y) (w := u) ?_
      have hsum_u : (x + y) u = cross a b c := by
        simp [hxu, hyu]
      rw [hsum_u]
      exact h.ne'
    simpa using hker
  have hnull_xy : volume ({w : ℂ | x w = 0} ∪ {w : ℂ | y w = 0}) = 0 :=
    measure_union_null hnull_x hnull_y
  have hnull_y_sum : volume ({w : ℂ | y w = 0} ∪ {w : ℂ | x w + y w = 0}) = 0 :=
    measure_union_null hnull_y hnull_sum
  have hnull_x_sum : volume ({w : ℂ | x w = 0} ∪ {w : ℂ | x w + y w = 0}) = 0 :=
    measure_union_null hnull_x hnull_sum
  let Sa : Set ℂ := B ∩ {w : ℂ | w + a ∈ tri a b c}
  let Sb : Set ℂ := B ∩ {w : ℂ | w + b ∈ tri a b c}
  let Sc : Set ℂ := B ∩ {w : ℂ | w + c ∈ tri a b c}
  have htrans_a : volume (tri a b c ∩ Metric.ball a ε) = volume Sa := by
    have hpre : (fun z : ℂ => (-a) + z) ⁻¹' Sa =
        tri a b c ∩ Metric.ball a ε := by
      ext z
      rw [show (z ∈ (fun z : ℂ => (-a) + z) ⁻¹' Sa) ↔
          (-a + z ∈ Metric.ball (0 : ℂ) ε ∧ -a + z + a ∈ tri a b c) from Iff.rfl,
        neg_add_cancel_comm, mem_ball_zero_iff, neg_add_eq_sub, ← dist_eq_norm]
      exact and_comm
    rw [← hpre]
    exact measure_preimage_add volume (-a) Sa
  have htrans_b : volume (tri a b c ∩ Metric.ball b ε) = volume Sb := by
    have hpre : (fun z : ℂ => (-b) + z) ⁻¹' Sb =
        tri a b c ∩ Metric.ball b ε := by
      ext z
      rw [show (z ∈ (fun z : ℂ => (-b) + z) ⁻¹' Sb) ↔
          (-b + z ∈ Metric.ball (0 : ℂ) ε ∧ -b + z + b ∈ tri a b c) from Iff.rfl,
        neg_add_cancel_comm, mem_ball_zero_iff, neg_add_eq_sub, ← dist_eq_norm]
      exact and_comm
    rw [← hpre]
    exact measure_preimage_add volume (-b) Sb
  have htrans_c : volume (tri a b c ∩ Metric.ball c ε) = volume Sc := by
    have hpre : (fun z : ℂ => (-c) + z) ⁻¹' Sc =
        tri a b c ∩ Metric.ball c ε := by
      ext z
      rw [show (z ∈ (fun z : ℂ => (-c) + z) ⁻¹' Sc) ↔
          (-c + z ∈ Metric.ball (0 : ℂ) ε ∧ -c + z + c ∈ tri a b c) from Iff.rfl,
        neg_add_cancel_comm, mem_ball_zero_iff, neg_add_eq_sub, ← dist_eq_norm]
      exact and_comm
    rw [← hpre]
    exact measure_preimage_add volume (-c) Sc
  have hSa_sub : Sa ⊆ C1 ∪ ({w : ℂ | x w = 0} ∪ {w : ℂ | y w = 0}) := by
    intro w hw
    rcases hw with ⟨hball, htri⟩
    have htri_a : a + w ∈ tri a b c := by simpa [add_comm] using htri
    have htri' := (mem_tri_iff h).1 htri_a
    have hy : 0 ≤ y w := by
      simpa [hab_a w] using htri'.1
    have hx : 0 ≤ x w := by
      simpa [hca_a w] using htri'.2.2
    by_cases hx0 : x w = 0
    · right
      left
      exact hx0
    · have hxpos : 0 < x w := lt_of_le_of_ne hx (Ne.symm hx0)
      by_cases hy0 : y w = 0
      · right
        right
        exact hy0
      · have hypos : 0 < y w := lt_of_le_of_ne hy (Ne.symm hy0)
        left
        exact ⟨hball, hxpos, hypos⟩
  have hSb_sub : Sb ⊆ C2 ∪ ({w : ℂ | y w = 0} ∪ {w : ℂ | x w + y w = 0}) := by
    intro w hw
    rcases hw with ⟨hball, htri⟩
    have htri_b : b + w ∈ tri a b c := by simpa [add_comm] using htri
    have htri' := (mem_tri_iff h).1 htri_b
    have hy : 0 ≤ y w := by
      simpa [hab_b w] using htri'.1
    have hsum_le : x w + y w ≤ 0 := by
      have h := htri'.2.1
      rw [hbc_b w] at h
      linarith
    by_cases hy0 : y w = 0
    · right
      left
      exact hy0
    · have hypos : 0 < y w := lt_of_le_of_ne hy (Ne.symm hy0)
      by_cases hs0 : x w + y w = 0
      · right
        right
        exact hs0
      · have hsneg : x w + y w < 0 := lt_of_le_of_ne hsum_le hs0
        left
        exact ⟨hball, hypos, hsneg⟩
  have hSc_sub : Sc ⊆ C3 ∪ ({w : ℂ | x w = 0} ∪ {w : ℂ | x w + y w = 0}) := by
    intro w hw
    rcases hw with ⟨hball, htri⟩
    have htri_c : c + w ∈ tri a b c := by simpa [add_comm] using htri
    have htri' := (mem_tri_iff h).1 htri_c
    have hx : 0 ≤ x w := by
      simpa [hca_c w] using htri'.2.2
    have hsum_le : x w + y w ≤ 0 := by
      have h := htri'.2.1
      rw [hbc_c w] at h
      linarith
    by_cases hx0 : x w = 0
    · right
      left
      exact hx0
    · have hxpos : 0 < x w := lt_of_le_of_ne hx (Ne.symm hx0)
      by_cases hs0 : x w + y w = 0
      · right
        right
        exact hs0
      · have hsneg : x w + y w < 0 := lt_of_le_of_ne hsum_le hs0
        left
        exact ⟨hball, hxpos, hsneg⟩
  have hVa : volume (tri a b c ∩ Metric.ball a ε) ≤ volume C1 := by
    rw [htrans_a]
    exact measure_le_of_subset_union_null hSa_sub hnull_xy
  have hVb : volume (tri a b c ∩ Metric.ball b ε) ≤ volume C2 := by
    rw [htrans_b]
    exact measure_le_of_subset_union_null hSb_sub hnull_y_sum
  have hVc : volume (tri a b c ∩ Metric.ball c ε) ≤ volume C3 := by
    rw [htrans_c]
    exact measure_le_of_subset_union_null hSc_sub hnull_x_sum
  have hsum_le : volume (tri a b c ∩ Metric.ball a ε)
      + volume (tri a b c ∩ Metric.ball b ε)
      + volume (tri a b c ∩ Metric.ball c ε) ≤ volume C1 + volume C2 + volume C3 :=
    add_le_add (add_le_add hVa hVb) hVc
  have hmul_le := mul_le_mul_left hsum_le 2
  have hcones := volume_six_cones_le x y ε
  calc
    2 * (volume (tri a b c ∩ Metric.ball a ε)
      + volume (tri a b c ∩ Metric.ball b ε)
      + volume (tri a b c ∩ Metric.ball c ε))
        ≤ 2 * (volume C1 + volume C2 + volume C3) := by
          simpa [mul_comm] using hmul_le
    _ ≤ volume (Metric.ball (0 : ℂ) ε) := by
          simpa [C1, C2, C3, B] using hcones

end PentagonPacking
