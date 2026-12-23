/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.Convex
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonGeometry

/-!
# When two placed pentagons are equal

A placed pentagon is determined by its centre and the fifth power of its rotation
(`Placed.toSet_eq_iff`). The fifth power is the *orientation* of the pentagon. We also describe
how isometries act on these data (`exists_orientation`).
-/

@[expose] public section

namespace PentagonPacking

open Set Complex Metric

lemma stdVertex_pow (k : Fin 5) : stdVertex k ^ 5 = 1 := by
  rw [stdVertex, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  exact ⟨(k : ℕ), by push_cast; ring⟩

lemma exists_stdVertex {z : ℂ} (h : z ^ 5 = 1) : ∃ k, stdVertex k = z := by
  obtain ⟨i, hi, rfl⟩ := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).eq_pow_of_pow_eq_one h
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [stdVertex, ← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- The points of the pentagon at distance `1` from the centre are the vertices. -/
lemma exists_stdVertex_of_norm {z : ℂ} (h : z ∈ stdPentagon) (hz : ‖z‖ = 1) :
    ∃ k, stdVertex k = z := by
  have h1 : z ∈ (closedBall (0 : ℂ) 1).extremePoints ℝ := by
    rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]; simpa using hz
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset stdPentagon_subset_closedBall ⟨h, h1⟩)

lemma mul_mem_stdPentagon {z w : ℂ} (hz : z ^ 5 = 1) (hw : w ∈ stdPentagon) :
    z * w ∈ stdPentagon := by
  have h : convexHull ℝ (range stdVertex) ⊆ (LinearMap.mulLeft ℝ z) ⁻¹' stdPentagon := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage _)
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := exists_stdVertex (z := z * stdVertex k) (by
      rw [mul_pow, hz, stdVertex_pow, one_mul])
    exact subset_convexHull ℝ _ ⟨j, hj⟩
  exact h hw

/-- Two placed pentagons are equal as sets if and only if they have the same centre and the same
orientation. -/
theorem Placed.toSet_eq_iff {P Q : Placed} :
    P.toSet = Q.toSet ↔ P.center = Q.center ∧ (P.rot : ℂ) ^ 5 = (Q.rot : ℂ) ^ 5 := by
  constructor
  · intro h
    have hc := Placed.center_eq h
    refine ⟨hc, ?_⟩
    -- The vertex `rot` of `P` is a vertex of `Q`.
    have h0 : stdVertex 0 ∈ stdPentagon := subset_convexHull ℝ _ ⟨0, rfl⟩
    have h1 : P.center + P.rot * stdVertex 0 ∈ Q.toSet := h ▸ mem_image_of_mem _ h0
    obtain ⟨z, hz, hz'⟩ := h1
    have h2 : (Q.rot : ℂ) * z = P.rot * stdVertex 0 := by
      change Q.center + _ = _ at hz'
      rw [hc] at hz'; exact add_left_cancel hz'
    have h3 : ‖z‖ = 1 := by
      have := congrArg norm h2
      simpa [norm_stdVertex] using this
    obtain ⟨k, rfl⟩ := exists_stdVertex_of_norm hz h3
    have h4 := congrArg (· ^ 5) h2
    simpa [mul_pow, stdVertex_pow] using h4.symm
  · -- By symmetry one inclusion is enough.
    have key {P Q : Placed} (h : P.center = Q.center ∧ (P.rot : ℂ) ^ 5 = (Q.rot : ℂ) ^ 5) :
        P.toSet ⊆ Q.toSet := by
      rintro _ ⟨z, hz, rfl⟩
      have hQ : (Q.rot : ℂ) ≠ 0 := Circle.coe_ne_zero _
      refine ⟨(P.rot / Q.rot : ℂ) * z, mul_mem_stdPentagon ?_ hz, ?_⟩
      · rw [div_pow, h.2, div_self (pow_ne_zero _ hQ)]
      · change Q.center + Q.rot * (P.rot / Q.rot * z) = P.center + P.rot * z
        rw [h.1]; field_simp
    exact fun h ↦ (key h).antisymm (key ⟨h.1.symm, h.2.symm⟩)

/-- An isometry of the plane is a rotation or a reflection, up to a translation. -/
lemma exists_form (f : ℂ ≃ᵢ ℂ) : ∃ u : Circle, (∀ z, f z = f 0 + u * z) ∨
    ∀ z, f z = f 0 + u * (starRingEnd ℂ) z := by
  have hL (z : ℂ) : f z = f 0 + f.toRealLinearIsometryEquiv z := by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]; ring
  obtain ⟨u, hu | hu⟩ := linear_isometry_complex f.toRealLinearIsometryEquiv
  · exact ⟨u, .inl fun z ↦ by rw [hL, hu, rotation_apply]⟩
  · exact ⟨u, .inr fun z ↦ by rw [hL, hu]; rfl⟩

lemma image_toSet_of_rotation {f : ℂ ≃ᵢ ℂ} {u : Circle} (hf : ∀ z, f z = f 0 + u * z)
    (Q : Placed) : f '' Q.toSet = (Placed.mk (f Q.center) (u * Q.rot)).toSet := by
  unfold Placed.toSet
  rw [image_image]
  refine image_congr fun z _ ↦ ?_
  rw [hf, hf Q.center]; push_cast; ring

/-- The action of a rotation on centres and orientations. -/
lemma orientation_of_rotation {f : ℂ ≃ᵢ ℂ} {u : Circle} (hf : ∀ z, f z = f 0 + u * z)
    {P Q : Placed} (h : P.toSet = f '' Q.toSet) :
    P.center = f Q.center ∧ (P.rot : ℂ) ^ 5 = (u : ℂ) ^ 5 * (Q.rot : ℂ) ^ 5 := by
  rw [image_toSet_of_rotation hf, Placed.toSet_eq_iff] at h
  refine ⟨h.1, h.2.trans ?_⟩
  push_cast; ring

/-- The action of a reflection on centres and orientations. -/
lemma orientation_of_reflection {f : ℂ ≃ᵢ ℂ} {u : Circle}
    (hf : ∀ z, f z = f 0 + u * (starRingEnd ℂ) z) {P Q : Placed} (h : P.toSet = f '' Q.toSet) :
    P.center = f Q.center ∧
      (P.rot : ℂ) ^ 5 = (u : ℂ) ^ 5 * (starRingEnd ℂ) (Q.rot : ℂ) ^ 5 := by
  have h1 : f '' Q.toSet = (Placed.mk (f Q.center) (u * Q.rot⁻¹)).toSet := by
    unfold Placed.toSet
    conv_lhs => rw [← conj_stdPentagon, image_image, image_image]
    refine image_congr fun z _ ↦ ?_
    rw [hf, hf Q.center, Circle.coe_mul, Circle.coe_inv_eq_conj, map_add, map_mul,
      Complex.conj_conj]
    ring
  rw [h1, Placed.toSet_eq_iff] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, mul_pow]

end PentagonPacking
