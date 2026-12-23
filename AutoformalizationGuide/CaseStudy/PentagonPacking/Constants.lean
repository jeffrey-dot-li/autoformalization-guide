/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Constants of the pentagon-packing proof

The real constants of Hales–Kusner, *Packings of regular pentagons in the plane*
(manuscript v010, Figure 2.1 "Key real constants"). Pentagons have circumradius `1`.

| Lean | Paper | Value | Meaning |
| --- | --- | --- | --- |
| `kappa` | `κ = cos(π/5)` | 0.809 | inradius |
| `sigma` | `σ = sin(π/5)` | 0.5878 | half an edge |
| `areaP` | `area_P = 5κσ` | 2.378 | area of the pentagon |
| `acrit` | `a_crit = (3/2)σκ(1+κ)` | 1.29036 | area of an ice-ray Delaunay triangle |
| `aZero` | `a₀ = 1.237` | | lower bound for a nonobtuse triangle (Lemma 4.11) |
| `epsN` | `ε_N = a_crit − a₀` | 0.05336 | eq. (2.1) |
| `epsM` | `ε_M = 0.008` | | eq. (2.2) |
| `iceRayDensity` | `(5 − √5)/3` | 0.921311 | density of the pentagonal ice-ray |
-/

@[expose] public section

namespace PentagonPacking

open Real

/-- `κ = cos(π/5)`, the inradius of a regular pentagon of circumradius `1`. -/
noncomputable def kappa : ℝ := cos (π / 5)

/-- `σ = sin(π/5)`, half the edge length of a regular pentagon of circumradius `1`. -/
noncomputable def sigma : ℝ := sin (π / 5)

/-- `area_P = 5κσ`, the area of a regular pentagon of circumradius `1`. -/
noncomputable def areaP : ℝ := 5 * kappa * sigma

/-- `a_crit = (3/2) σ κ (1 + κ)`, the common area of every Delaunay triangle of the
pentagonal ice-ray. -/
noncomputable def acrit : ℝ := 3 / 2 * sigma * kappa * (1 + kappa)

/-- `a₀ = 1.237`, the lower bound on the area of a nonobtuse Delaunay triangle
(Lemma 4.11). -/
noncomputable def aZero : ℝ := 1.237

/-- `ε_N = a_crit − a₀`, eq. (2.1). -/
noncomputable def epsN : ℝ := acrit - aZero

/-- `ε_M = 0.008`, eq. (2.2). -/
noncomputable def epsM : ℝ := 0.008

/-- `(5 − √5)/3`, the density of the pentagonal ice-ray. -/
noncomputable def iceRayDensity : ℝ := (5 - √5) / 3

lemma kappa_eq : kappa = (1 + √5) / 4 := cos_pi_div_five

lemma sigma_pos : 0 < sigma :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

lemma kappa_pos : 0 < kappa := by
  rw [kappa_eq]; positivity

lemma sigma_sq : sigma ^ 2 = 1 - kappa ^ 2 := by
  unfold sigma kappa; rw [sin_sq]

lemma acrit_pos : 0 < acrit := by
  unfold acrit; have := sigma_pos; have := kappa_pos; positivity

/-- The closed form of `a_crit` stated in Section 1. -/
lemma acrit_eq : acrit = 3 / 16 * √(5 * (5 + 2 * √5)) := by
  have h2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h2]
  have h4 : √5 ^ 4 = 25 := by rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, h2]; norm_num
  have h5 : √5 ^ 5 = 25 * √5 := by rw [pow_succ, h4]
  have h6 : √5 ^ 6 = 125 := by rw [show √5 ^ 6 = (√5 ^ 2) ^ 3 by ring, h2]; norm_num
  have h0 : 0 ≤ 16 / 3 * acrit := by have := acrit_pos; positivity
  -- Square both sides: `(16/3 a_crit)² = 64 σ² (κ(1+κ))²`, with `σ² = 1 - κ²`.
  have key : √(5 * (5 + 2 * √5)) = 16 / 3 * acrit := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) h0]
    have : 16 / 3 * acrit * (16 / 3 * acrit) = 64 * sigma ^ 2 * (kappa * (1 + kappa)) ^ 2 := by
      unfold acrit; ring
    rw [this, sigma_sq, kappa_eq]
    ring_nf
    simp only [h2, h3, h4, h5, h6]
    ring
  rw [key]; ring

/-- The density bound of Lemma 2.12 at `a = a_crit` is the ice-ray density:
`area_P / (2 a_crit) = (5 − √5)/3`. -/
lemma areaP_div_two_acrit : areaP / (2 * acrit) = iceRayDensity := by
  have hσ := sigma_pos.ne'
  have hκ := kappa_pos.ne'
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 + kappa) ≠ 0 := by linarith [kappa_pos]
  -- `area_P / (2 a_crit) = 5 / (3 (1 + κ))`, then substitute `κ = (1 + √5)/4`.
  unfold areaP acrit iceRayDensity
  field_simp
  rw [kappa_eq]
  nlinarith [h5]

end PentagonPacking
