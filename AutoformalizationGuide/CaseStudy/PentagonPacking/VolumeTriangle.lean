/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Planar

/-!
# Lebesgue measure of a triangle
-/

@[expose] public section

namespace PentagonPacking

open Complex MeasureTheory Set

/-- The real-linear map sending the standard basis `1, I` to `b - a, c - a`. -/
noncomputable def triLin (a b c : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z.re • (b - a) + z.im • (c - a)
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  map_smul' r z := by
    simp only [Complex.smul_re, Complex.smul_im, smul_add, smul_smul,
      RingHom.id_apply, smul_eq_mul]

lemma det_triLin (a b c : ℂ) : LinearMap.det (triLin a b c) = cross a b c := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (triLin a b c) =
      !![(b - a).re, (c - a).re; (b - a).im, (c - a).im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, triLin, Complex.basisOneI]
  rw [hmat, Matrix.det_fin_two]
  change (b - a).re * (c - a).im - (c - a).re * (b - a).im = cross a b c
  unfold cross
  simp only [Complex.sub_re, Complex.sub_im]
  ring

lemma tri_zero_one_I_eq :
    tri 0 1 I = {z : ℂ | 0 ≤ z.im ∧ z.re + z.im ≤ 1 ∧ 0 ≤ z.re} := by
  have hc : 0 < cross 0 1 (I : ℂ) := by simp [cross]
  ext z
  rw [mem_tri_iff hc]
  have h1 : cross 0 1 z = z.im := by simp [cross]
  have h2 : cross 1 I z = 1 - z.re - z.im := by simp [cross]; ring
  have h3 : cross I 0 z = z.re := by simp [cross]
  rw [h1, h2, h3]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩

lemma tri_eq_affine_image (a b c : ℂ) :
    tri a b c = (fun z => a + triLin a b c z) '' tri 0 1 I := by
  have hL : ∀ z : ℂ, triLin a b c z = z.re • (b - a) + z.im • (c - a) := fun z => rfl
  ext z
  rw [mem_tri]
  constructor
  · rintro ⟨x, y, w, hx, hy, hw, hsum, rfl⟩
    refine ⟨(y : ℂ) + (w : ℂ) * I, ?_, ?_⟩
    · rw [mem_tri]
      refine ⟨x, y, w, hx, hy, hw, hsum, ?_⟩
      simp
    · dsimp only
      rw [hL]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, mul_one, add_zero, zero_add, sub_zero, real_smul]
      have hsumC : (x : ℂ) + (y : ℂ) + (w : ℂ) = 1 := by exact_mod_cast hsum
      have hx' : (x : ℂ) = 1 - (y : ℂ) - (w : ℂ) := by linear_combination hsumC
      rw [hx']
      ring
  · rintro ⟨t, ht, rfl⟩
    rw [mem_tri] at ht
    obtain ⟨x, y, w, hx, hy, hw, hsum, ht⟩ := ht
    refine ⟨x, y, w, hx, hy, hw, hsum, ?_⟩
    dsimp only
    rw [← ht, hL]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero, real_smul]
    have hsumC : (x : ℂ) + (y : ℂ) + (w : ℂ) = 1 := by exact_mod_cast hsum
    have hx' : (x : ℂ) = 1 - (y : ℂ) - (w : ℂ) := by linear_combination hsumC
    rw [hx']
    ring

lemma volume_tri_zero_one_I : volume (tri 0 1 I) = ENNReal.ofReal (1 / 2) := by
  rw [tri_zero_one_I_eq]
  set S : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.re + z.im ≤ 1 ∧ 0 ≤ z.re}
  set C : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2 ∧ 0 ≤ p.1}
  have hSC : Complex.measurableEquivRealProd '' S = C := by
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · rintro ⟨z, hz, hzeq⟩
      have hz' : z.re = x ∧ z.im = y := by
        simpa [Complex.measurableEquivRealProd] using hzeq
      rcases hz with ⟨hz1, hz2, hz3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← hz'.2]; exact hz1
      · rw [← hz'.1, ← hz'.2]; linarith
      · rw [← hz'.1]; exact hz3
    · intro hp
      rcases hp with ⟨hp1, hp2, hp3⟩
      refine ⟨(x : ℂ) + y * I, ?_, ?_⟩
      · simp only [S, mem_ofPred_eq]
        refine ⟨?_, ?_, ?_⟩
        · simpa using hp1
        · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_add]
          linarith
        · simpa using hp3
      · simp [Complex.measurableEquivRealProd]
  have hmeasC : MeasurableSet C := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ 1 - p.1 - p.2} :=
      measurableSet_le measurable_const ((measurable_const.sub measurable_fst).sub measurable_snd)
    have h3 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    rw [show C = {p : ℝ × ℝ | 0 ≤ p.2} ∩
        ({p : ℝ × ℝ | 0 ≤ 1 - p.1 - p.2} ∩ {p : ℝ × ℝ | 0 ≤ p.1}) by
      ext p; simp [C]]
    exact h1.inter (h2.inter h3)
  have hmap : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hvol : volume S = volume C := by
    rw [← hSC]
    have hmeasSC : MeasurableSet (Complex.measurableEquivRealProd '' S) := by
      rw [hSC]; exact hmeasC
    rw [← hmap.map_eq]
    rw [Measure.map_apply hmap.measurable hmeasSC]
    rw [Set.preimage_image_eq S Complex.measurableEquivRealProd.injective]
  rw [hvol]
  have hvolC : volume C = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    rw [Measure.prod_apply hmeasC]
    have hfiber : ∀ x : ℝ,
        volume ((fun y : ℝ => (x, y)) ⁻¹' C) =
          (Icc (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (1 - x)) x := by
      intro x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx]
        have hset : (fun y : ℝ => (x, y)) ⁻¹' C = Icc (0 : ℝ) (1 - x) := by
          ext y
          simp only [mem_preimage, mem_Icc, C, mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2, _⟩
            exact ⟨h1, by linarith⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, by linarith, hx.1⟩
        rw [hset, Real.volume_Icc]
        simp
      · rw [indicator_of_notMem hx]
        have hset : (fun y : ℝ => (x, y)) ⁻¹' C = ∅ := by
          ext y
          constructor
          · intro hy
            simp only [mem_preimage, C, mem_ofPred_eq] at hy
            rcases hy with ⟨h1, h2, h3⟩
            simp only [mem_Icc, not_and_or, not_le] at hx
            rcases hx with hxneg | hxgt
            · linarith
            · linarith
          · simp
        rw [hset, measure_empty]
    rw [lintegral_congr hfiber]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun x : ℝ => 1 - x) (Icc 0 1) volume :=
      (continuous_const.sub continuous_id).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x : ℝ => 1 - x := by
      change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ 1 - x
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      linarith [hx.2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have h1 : IntervalIntegrable (fun x : ℝ => (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2]
    simp [integral_id]
    norm_num
  exact hvolC

/-- The area of a triangle is half the absolute value of the cross product. -/
theorem volume_tri (a b c : ℂ) :
    volume (tri a b c) = ENNReal.ofReal (|cross a b c| / 2) := by
  have htrans : ∀ T : Set ℂ, volume ((fun w : ℂ => a + w) '' T) = volume T := by
    intro T
    have hpre : (fun w : ℂ => a + w) '' T = (fun w : ℂ => -a + w) ⁻¹' T := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        refine ⟨-a + x, hx, ?_⟩
        ring
    rw [hpre]
    exact measure_preimage_add volume (-a) T
  rw [tri_eq_affine_image a b c,
    ← Set.image_image (fun w : ℂ => a + w) (triLin a b c)]
  rw [htrans (triLin a b c '' tri 0 1 I)]
  rw [Measure.addHaar_image_linearMap volume (triLin a b c) (tri 0 1 I), det_triLin,
    volume_tri_zero_one_I]
  rw [← ENNReal.ofReal_mul (abs_nonneg (cross a b c))]
  congr 1
  ring

end PentagonPacking
