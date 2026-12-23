/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Constants

/-!
# Heron's formula and numerical bounds

The area of a triangle as a function of its edge lengths, its monotonicity on
nonobtuse triangles (Section 4 of Hales–Kusner, v010), and rational bounds for the
constants `κ` and `a_crit`.
-/

@[expose] public section

namespace PentagonPacking

open Real

/-- `16 · area²` as a function of the *squares* of the edge lengths. -/
def heronSq (x y z : ℝ) : ℝ := 2 * (x * y + y * z + z * x) - x ^ 2 - y ^ 2 - z ^ 2

/-- `area(a, b, c)`, the area of a triangle with edge lengths `a, b, c`. -/
noncomputable def heron (a b c : ℝ) : ℝ := √(heronSq (a ^ 2) (b ^ 2) (c ^ 2)) / 4

lemma heron_nonneg (a b c : ℝ) : 0 ≤ heron a b c := by unfold heron; positivity

lemma heron_rotate (a b c : ℝ) : heron a b c = heron b c a := by
  unfold heron heronSq; ring_nf

lemma heron_swap (a b c : ℝ) : heron a b c = heron a c b := by
  unfold heron heronSq; ring_nf

lemma sqrt5_bounds : 2.2360679 < √5 ∧ √5 < 2.2360680 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma kappa_bounds : 0.809016 < kappa ∧ kappa < 0.809018 := by
  have := sqrt5_bounds
  rw [kappa_eq]; constructor <;> linarith [this.1, this.2]

lemma acrit_sq : acrit ^ 2 = 45 / 256 * (5 + 2 * √5) := by
  rw [acrit_eq, mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma acrit_bounds : 1.290355 < acrit ∧ acrit < 1.290365 := by
  have h := acrit_sq
  have := sqrt5_bounds
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 acrit_pos.le ?_
    rw [h]; norm_num; linarith [this.1]
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h]; norm_num; linarith [this.2]

lemma epsN_bounds : 0.053355 < epsN ∧ epsN < 0.053365 := by
  have := acrit_bounds
  unfold epsN aZero; constructor <;> linarith [this.1, this.2]

lemma epsN_nonneg : 0 ≤ epsN := by linarith [epsN_bounds.1]

/-- On nonobtuse triangles the area is monotone in the edge lengths. The smaller
triangle must be nonobtuse as well. -/
lemma heronSq_mono {x y z x₀ y₀ z₀ : ℝ} (hx : x₀ ≤ x) (hy : y₀ ≤ y) (hz : z₀ ≤ z)
    (h1 : x ≤ y + z) (h2 : y ≤ z + x) (h3 : z ≤ x + y)
    (k1 : x₀ ≤ y₀ + z₀) (k2 : y₀ ≤ z₀ + x₀) (k3 : z₀ ≤ x₀ + y₀) :
    heronSq x₀ y₀ z₀ ≤ heronSq x y z := by
  -- The difference is the gradient at the midpoint applied to the increment.
  have key : heronSq x y z - heronSq x₀ y₀ z₀ =
      (x - x₀) * ((y + z - x) + (y₀ + z₀ - x₀)) + (y - y₀) * ((z + x - y) + (z₀ + x₀ - y₀)) +
        (z - z₀) * ((x + y - z) + (x₀ + y₀ - z₀)) := by
    unfold heronSq; ring
  have a1 := mul_nonneg (sub_nonneg.2 hx) (by linarith : 0 ≤ (y + z - x) + (y₀ + z₀ - x₀))
  have a2 := mul_nonneg (sub_nonneg.2 hy) (by linarith : 0 ≤ (z + x - y) + (z₀ + x₀ - y₀))
  have a3 := mul_nonneg (sub_nonneg.2 hz) (by linarith : 0 ≤ (x + y - z) + (x₀ + y₀ - z₀))
  linarith

/-- The lengths `a, b, c` are those of a nonobtuse triangle. -/
def NonobtuseLengths (a b c : ℝ) : Prop :=
  a ^ 2 ≤ b ^ 2 + c ^ 2 ∧ b ^ 2 ≤ c ^ 2 + a ^ 2 ∧ c ^ 2 ≤ a ^ 2 + b ^ 2

/-- Lower bound for the area of a nonobtuse triangle from lower bounds on its edges. -/
lemma lt_heron {a b c a₀ b₀ c₀ t : ℝ} (h : NonobtuseLengths a b c) (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (hc : c₀ ≤ c) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) (h₀ : NonobtuseLengths a₀ b₀ c₀)
    (_ht : 0 ≤ t) (hlt : (4 * t) ^ 2 < heronSq (a₀ ^ 2) (b₀ ^ 2) (c₀ ^ 2)) : t < heron a b c := by
  have := heronSq_mono (pow_le_pow_left₀ ha₀ ha 2) (pow_le_pow_left₀ hb₀ hb 2)
    (pow_le_pow_left₀ hc₀ hc 2) h.1 h.2.1 h.2.2 h₀.1 h₀.2.1 h₀.2.2
  have h4 : 4 * t < √(heronSq (a ^ 2) (b ^ 2) (c ^ 2)) :=
    Real.lt_sqrt_of_sq_lt (hlt.trans_le this)
  unfold heron; linarith

/-! ### The area constants of Section 7 (with rational lower bounds for `2κ`, `κ√8`) -/

section constants

variable {a b c : ℝ} (h : NonobtuseLengths a b c)
include h

lemma area_18_18_18 (ha : 1.8 ≤ a) (hb : 1.8 ≤ b) (hc : 1.8 ≤ c) : 1.4029 < heron a b c :=
  lt_heron h ha hb hc (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)

lemma area_18_18_172 (ha : 1.8 ≤ a) (hb : 1.8 ≤ b) (hc : 1.72 ≤ c) : 1.3598 < heron a b c :=
  lt_heron h ha hb hc (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)

lemma area_18_172_172 (ha : 1.8 ≤ a) (hb : 1.72 ≤ b) (hc : 1.72 ≤ c) : 1.319 < heron a b c :=
  lt_heron h ha hb hc (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)

lemma area_r8_k_k (ha : 2.288 ≤ a) (hb : 1.618 ≤ b) (hc : 1.618 ≤ c) : 1.308 < heron a b c :=
  lt_heron h ha hb hc (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)

lemma area_r8_172_k (ha : 2.288 ≤ a) (hb : 1.72 ≤ b) (hc : 1.618 ≤ c) : 1.388 < heron a b c :=
  lt_heron h ha hb hc (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)

lemma area_r8_172_172 (ha : 2.288 ≤ a) (hb : 1.72 ≤ b) (hc : 1.72 ≤ c) : 1.469 < heron a b c :=
  lt_heron h ha hb hc (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)

end constants

end PentagonPacking
