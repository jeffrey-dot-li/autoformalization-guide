/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRayGeometry
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRayPolynomial

/-!
# The area near the ice-ray: estimates

The part of the proof of `gammaAreaB_add_le` (`NearIceRayArea.lean`) which uses only real numbers.
Two separating lines give a lower bound for the area as an expression in sines and cosines. We
replace it by the polynomial `areaPoly` of `NearIceRayPolynomial.lean` and bound the error.

* `dotA`, `dotC`, `gapOf`: the quantities in the bound.
* `area_ineq_of_areaPoly`: the bound for the area follows from an inequality for `areaPoly`.
-/

@[expose] public section

namespace PentagonPacking

lemma abs_mul_le_mul' {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The error of the linear approximation of the sine, relative to `x`. -/
lemma abs_sin_sub_le {x X r : ℝ} (hx : |x| ≤ X) (hX : X ≤ 0.15) (hr : X ^ 2 / 6 + 0.0002 ≤ r) :
    |Real.sin x - x| ≤ r * |x| := by
  have h0 := abs_nonneg x
  have b := Real.sin_bound (x := x) (by linarith)
  have h1 : |x| ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h0 hx 2
  have h2 : |x| ^ 2 ≤ 0.0225 := h1.trans (by nlinarith)
  have b1 : |x ^ 3| ≤ X ^ 2 * |x| := by
    rw [abs_pow, pow_succ]; exact mul_le_mul_of_nonneg_right h1 h0
  have b2 : |x| ^ 5 ≤ 0.0006 * |x| := by
    have h3 : |x| ^ 4 ≤ 0.0006 := by nlinarith
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h3 h0
  have b3 := mul_le_mul_of_nonneg_right hr h0
  have b4 := abs_le.1 b
  have b5 := abs_le.1 b1
  rw [abs_le]; constructor <;> linarith

lemma abs_cos_sub_le {x : ℝ} (hx : |x| ≤ 0.15) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ 0.0002 * |x| := by
  have h0 := abs_nonneg x
  have b := Real.cos_bound (x := x) (by linarith)
  refine b.trans ?_
  have h1 : |x| ^ 3 ≤ 0.0034 := (pow_le_pow_left₀ h0 hx 3).trans (by norm_num)
  have := mul_le_mul_of_nonneg_right h1 h0
  rw [show |x| ^ 4 = |x| ^ 3 * |x| by ring]; linarith

/-- The expansion of `cos (φ + x)` for small `x`, if `C` and `S` are approximations of `cos φ` and
`sin φ`. -/
lemma abs_cos_add_le {φ x C S r : ℝ} (hx : |x| ≤ 0.15) (h : |Real.sin x - x| ≤ r * |x|)
    (hC : |Real.cos φ - C| ≤ 0.00001) (hS : |Real.sin φ - S| ≤ 0.00001) :
    |Real.cos (φ + x) - Real.cos φ - (-S * x - C / 2 * x ^ 2)| ≤
      |S| * (r * |x|) + 0.0003 * |x| := by
  have h0 := abs_nonneg x
  have h1 := abs_cos_sub_le hx
  have e : Real.cos (φ + x) - Real.cos φ - (-S * x - C / 2 * x ^ 2) =
      Real.cos φ * (Real.cos x - (1 - x ^ 2 / 2)) - S * (Real.sin x - x) -
        (Real.sin φ - S) * Real.sin x - (Real.cos φ - C) * (x ^ 2 / 2) := by
    rw [Real.cos_add]; ring
  have k1 := abs_le.1 (abs_mul_le_mul' (Real.abs_cos_le_one φ) h1)
  have k2 := abs_le.1 (abs_mul_le_mul' (le_refl |S|) h)
  have k3 := abs_le.1 (abs_mul_le_mul' hS (Real.abs_sin_le_abs (x := x)))
  have h2 : |x ^ 2 / 2| ≤ 0.1 * |x| := by
    rw [abs_div, abs_pow, abs_two]; nlinarith
  have k4 := abs_le.1 (abs_mul_le_mul' hC h2)
  rw [e, abs_le]; constructor <;> linarith

lemma abs_sin_add_le {φ x C S r : ℝ} (hx : |x| ≤ 0.15) (h : |Real.sin x - x| ≤ r * |x|)
    (hC : |Real.cos φ - C| ≤ 0.00001) (hS : |Real.sin φ - S| ≤ 0.00001) :
    |Real.sin (φ + x) - Real.sin φ - (C * x - S / 2 * x ^ 2)| ≤
      |C| * (r * |x|) + 0.0003 * |x| := by
  have h0 := abs_nonneg x
  have h1 := abs_cos_sub_le hx
  have e : Real.sin (φ + x) - Real.sin φ - (C * x - S / 2 * x ^ 2) =
      Real.sin φ * (Real.cos x - (1 - x ^ 2 / 2)) + C * (Real.sin x - x) +
        (Real.cos φ - C) * Real.sin x - (Real.sin φ - S) * (x ^ 2 / 2) := by
    rw [Real.sin_add]; ring
  have k1 := abs_le.1 (abs_mul_le_mul' (Real.abs_sin_le_one φ) h1)
  have k2 := abs_le.1 (abs_mul_le_mul' (le_refl |C|) h)
  have k3 := abs_le.1 (abs_mul_le_mul' hC (Real.abs_sin_le_abs (x := x)))
  have h2 : |x ^ 2 / 2| ≤ 0.1 * |x| := by
    rw [abs_div, abs_pow, abs_two]; nlinarith
  have k4 := abs_le.1 (abs_mul_le_mul' hS h2)
  rw [e, abs_le]; constructor <;> linarith

/-- The products of the linear part with the coefficients which depend on `t`. -/
lemma linear_error {A B C F G H t τ N E l₁ m₁ n₁ d₁ l₂ m₂ n₂ d₂ p₁ q₁ e₁ p₂ q₂ e₂ l m d : ℝ}
    (ht : |t| ≤ 0.08) (hA : |A - (1.05902 + 0.95106 * t)| ≤ 0.0001)
    (hB : |B - (-0.15451 + 0.58779 * t)| ≤ 0.0001) (hC : |C - (1.46353 + 0.58779 * t)| ≤ 0.0001)
    (hF : |F - (0.55902 - 0.95106 * t)| ≤ 0.0001)
    (hG : |G - (2.58072 + 0.5 * t + 0.58779 * t ^ 2)| ≤ 0.0001) (hH : |H - 0.95106| ≤ 0.0001)
    (hd₁ : |d₁| ≤ 1.17 * E + 0.0008 * N) (hd₂ : |d₂| ≤ 1.8 * E + 0.0008 * N)
    (he₁ : |e₁| ≤ 0.59 * E + 0.0003 * N) (he₂ : |e₂| ≤ 0.59 * E + 0.0003 * N)
    (hd : |d| ≤ 0.31 * E + 0.0004 * N) (hn₁ : |n₁| ≤ 0.0056 * N) (hn₂ : |n₂| ≤ 0.0066 * N)
    (hD₁ : |l₁ + m₁ + n₁ + d₁| ≤ 3 * N) (hD₂ : |l₂ + m₂ + n₂ + d₂| ≤ 3 * N)
    (hP₁ : |p₁ + q₁ + e₁| ≤ N) (hP₂ : |p₂ + q₂ + e₂| ≤ N) (hD : |l + m + d| ≤ N)
    (hm : |m| ≤ 0.08 * N) (hτ : |τ| ≤ N) (hN0 : 0 ≤ N) (hE0 : 0 ≤ E) :
    |(l₁ + m₁ + n₁ + d₁) * A + (l₂ + m₂ + n₂ + d₂) * B + C * (p₂ + q₂ + e₂) +
        F * (p₁ + q₁ + e₁) - G * (l + m + d) - H * τ -
      (1.05902 * (l₁ + m₁ + n₁) + 0.95106 * t * (l₁ + m₁) - 0.15451 * (l₂ + m₂ + n₂) +
        0.58779 * t * (l₂ + m₂) + 1.46353 * (p₂ + q₂) + 0.58779 * t * (p₂ + q₂) +
        0.55902 * (p₁ + q₁) - 0.95106 * t * (p₁ + q₁) - 2.58072 * (l + m) - 0.5 * t * (l + m) -
        0.58779 * t ^ 2 * l - 0.95106 * τ)| ≤ 3.9 * E + 0.005 * N := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have ht2 : |t ^ 2| ≤ 0.0064 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (by norm_num)
  obtain ⟨t3, t4⟩ := abs_le.1 ht2
  have k1 := abs_le.1 (abs_mul_le_mul' hA hD₁)
  have k2 := abs_le.1 (abs_mul_le_mul' hB hD₂)
  have k3 := abs_le.1 (abs_mul_le_mul' hC hP₂)
  have k4 := abs_le.1 (abs_mul_le_mul' hF hP₁)
  have k5 := abs_le.1 (abs_mul_le_mul' hG hD)
  have k6 := abs_le.1 (abs_mul_le_mul' hH hτ)
  have j1 := abs_le.1 (abs_mul_le_mul' (show |1.05902 + 0.95106 * t| ≤ 1.1352 by
    rw [abs_le]; constructor <;> linarith) hd₁)
  have j2 := abs_le.1 (abs_mul_le_mul' (show |-0.15451 + 0.58779 * t| ≤ 0.2016 by
    rw [abs_le]; constructor <;> linarith) hd₂)
  have j3 := abs_le.1 (abs_mul_le_mul' (show |1.46353 + 0.58779 * t| ≤ 1.5106 by
    rw [abs_le]; constructor <;> linarith) he₂)
  have j4 := abs_le.1 (abs_mul_le_mul' (show |0.55902 - 0.95106 * t| ≤ 0.6352 by
    rw [abs_le]; constructor <;> linarith) he₁)
  have j5 := abs_le.1 (abs_mul_le_mul' (show |2.58072 + 0.5 * t + 0.58779 * t ^ 2| ≤ 2.6246 by
    rw [abs_le]; constructor <;> linarith) hd)
  have i1 := abs_le.1 (abs_mul_le_mul' ht hn₁)
  have i2 := abs_le.1 (abs_mul_le_mul' ht hn₂)
  have i3 := abs_le.1 (abs_mul_le_mul' ht2 hm)
  rw [abs_le]; constructor <;> linarith

/-- The products of two small factors. -/
lemma product_error {τ N E l₁ m₁ n₁ d₁ l₂ m₂ n₂ d₂ p₁ q₁ e₁ p₂ q₂ e₂ l m d : ℝ}
    (hd₁ : |d₁| ≤ 1.17 * E + 0.0008 * N) (hd₂ : |d₂| ≤ 1.8 * E + 0.0008 * N)
    (he₁ : |e₁| ≤ 0.59 * E + 0.0003 * N) (he₂ : |e₂| ≤ 0.59 * E + 0.0003 * N)
    (hd : |d| ≤ 0.31 * E + 0.0004 * N) (hn₁ : |n₁| ≤ 0.0056 * N) (hn₂ : |n₂| ≤ 0.0066 * N)
    (hl₁ : |l₁| ≤ 0.171) (hm₁ : |m₁| ≤ 0.19 * N) (hl₂ : |l₂| ≤ 0.227) (hm₂ : |m₂| ≤ 0.0131)
    (hm₂' : |m₂| ≤ 0.16 * N) (hp₁ : |p₁| ≤ 0.059) (hp₂ : |p₂| ≤ 0.0882) (hq₁ : |q₁| ≤ 0.0041)
    (hq₂ : |q₂| ≤ 0.0092) (hτ : |τ| ≤ 0.02) (hN : N ≤ 0.2) (hE : E ≤ 0.0008) (hN0 : 0 ≤ N)
    (hE0 : 0 ≤ E) :
    |(l₁ + m₁ + n₁ + d₁) * (p₂ + q₂ + e₂ + (l₂ + m₂ + n₂ + d₂)) -
        (l₂ + m₂ + n₂ + d₂) * (p₁ + q₁ + e₁) - (l + m + d) * τ -
      (l₁ * (p₂ + l₂) + m₁ * (p₂ + l₂) + l₁ * (q₂ + m₂) - (l₂ + m₂) * p₁ - l₂ * q₁ -
        (l + m) * τ)| ≤ 1.2 * E + 0.0095 * N := by
  obtain ⟨a1, a2⟩ := abs_le.1 hd₁
  obtain ⟨a3, a4⟩ := abs_le.1 hd₂
  obtain ⟨a5, a6⟩ := abs_le.1 he₁
  obtain ⟨a7, a8⟩ := abs_le.1 he₂
  obtain ⟨b1, b2⟩ := abs_le.1 hn₁
  obtain ⟨b3, b4⟩ := abs_le.1 hn₂
  obtain ⟨c1, c2⟩ := abs_le.1 hl₁
  obtain ⟨c3, c4⟩ := abs_le.1 hm₁
  obtain ⟨c5, c6⟩ := abs_le.1 hl₂
  obtain ⟨c7, c8⟩ := abs_le.1 hm₂
  obtain ⟨c9, c10⟩ := abs_le.1 hp₁
  obtain ⟨c11, c12⟩ := abs_le.1 hp₂
  obtain ⟨c13, c14⟩ := abs_le.1 hq₁
  obtain ⟨c15, c16⟩ := abs_le.1 hq₂
  obtain ⟨c17, c18⟩ := abs_le.1 hm₂'
  have k1 := abs_le.1 (abs_mul_le_mul' hd₁
    (show |p₂ + q₂ + e₂ + (l₂ + m₂ + n₂ + d₂)| ≤ 0.342 by rw [abs_le]; constructor <;> linarith))
  have k2 := abs_le.1 (abs_mul_le_mul' (show |l₁ + m₁ + n₁| ≤ 0.211 by
    rw [abs_le]; constructor <;> linarith)
    (show |e₂ + d₂| ≤ 2.39 * E + 0.0011 * N by rw [abs_le]; constructor <;> linarith))
  have k3 := abs_le.1 (abs_mul_le_mul' hn₁
    (show |p₂ + l₂| ≤ 0.3152 by rw [abs_le]; constructor <;> linarith))
  have k4 := abs_le.1 (abs_mul_le_mul' (show |m₁ + n₁| ≤ 0.1956 * N by
    rw [abs_le]; constructor <;> linarith)
    (show |q₂ + m₂ + n₂| ≤ 0.0237 by rw [abs_le]; constructor <;> linarith))
  have k5 := abs_le.1 (abs_mul_le_mul' hl₁ hn₂)
  have k6 := abs_le.1 (abs_mul_le_mul' hd₂
    (show |p₁ + q₁ + e₁| ≤ 0.064 by rw [abs_le]; constructor <;> linarith))
  have k7 := abs_le.1 (abs_mul_le_mul' (show |l₂ + m₂ + n₂| ≤ 0.242 by
    rw [abs_le]; constructor <;> linarith) he₁)
  have k8 := abs_le.1 (abs_mul_le_mul' hn₂ hp₁)
  have k9 := abs_le.1 (abs_mul_le_mul' (show |m₂ + n₂| ≤ 0.167 * N by
    rw [abs_le]; constructor <;> linarith) hq₁)
  have k10 := abs_le.1 (abs_mul_le_mul' hd hτ)
  rw [abs_le]
  constructor
  · linarith only [hN0, hE0, k1.1, k2.1, k3.1, k4.1, k5.1, k6.2, k7.2, k8.2, k9.2, k10.2]
  · linarith only [hN0, hE0, k1.2, k2.2, k3.2, k4.2, k5.2, k6.1, k7.1, k8.1, k9.1, k10.1]

/-! ### The bound from the two separating lines -/

/-- The deviation of `P = κ (1 + cos x) + σ |sin x|` from `2 κ`. -/
lemma abs_support_sub_le {x r : ℝ} (hx : |x| ≤ 0.15) (h : |Real.sin x - x| ≤ r * |x|) :
    |kappa * (1 + Real.cos x) + sigma * |Real.sin x| - 2 * kappa -
      (0.58779 * |x| - 0.40451 * x ^ 2)| ≤ 0.59 * (r * |x|) + 0.0003 * |x| := by
  obtain ⟨-, -, s3, k3, -⟩ := gamma_bounds
  have h0 := abs_nonneg x
  have e : kappa * (1 + Real.cos x) + sigma * |Real.sin x| - 2 * kappa -
      (0.58779 * |x| - 0.40451 * x ^ 2) = kappa * (Real.cos x - (1 - x ^ 2 / 2)) +
        sigma * (|Real.sin x| - |x|) + (sigma - 0.58779) * |x| +
        (0.80902 - kappa) * (x ^ 2 / 2) := by ring
  have h2 : |x ^ 2 / 2| ≤ 0.1 * |x| := by
    rw [abs_div, abs_pow, abs_two]; nlinarith
  obtain ⟨s1, s2⟩ := abs_le.1 s3
  obtain ⟨k1, k2⟩ := abs_le.1 k3
  have j1 := abs_le.1 (abs_mul_le_mul' (show |kappa| ≤ 0.81 by
    rw [abs_le]; constructor <;> linarith) (abs_cos_sub_le hx))
  have j2 := abs_le.1 (abs_mul_le_mul' (show |sigma| ≤ 0.5878 by
    rw [abs_le]; constructor <;> linarith) ((abs_abs_sub_abs_le_abs_sub _ _).trans h))
  have j3 := abs_le.1 (abs_mul_le_mul' (show |sigma - 0.58779| ≤ 0.00001 by
    rw [abs_le]; constructor <;> linarith) (abs_abs x).le)
  have j4 := abs_le.1 (abs_mul_le_mul' (show |0.80902 - kappa| ≤ 0.00001 by
    rw [abs_le]; constructor <;> linarith) h2)
  have h3 : 0 ≤ r * |x| := (abs_nonneg _).trans h
  rw [e, abs_le]; constructor <;> linarith

/-- The dot product of `C` with the unit vector at the angle `φ + a`, if `x` is the angle relative
to the pentagon `C`. The first factor is expanded for `a` and the other two for `x`. -/
lemma abs_dot_sub_le {φ a x t g C S r M : ℝ} (ht : |t| ≤ 0.08) (hg : 0 ≤ g) (hg' : g ≤ 0.05)
    (ha : |a| ≤ 0.15) (hx : |x| ≤ 0.15) (ha' : |Real.sin a - a| ≤ r * |a|)
    (hx' : |Real.sin x - x| ≤ r * |x|) (hC : |Real.cos φ - C| ≤ 0.00001)
    (hS : |Real.sin φ - S| ≤ 0.00001) (hr0 : 0 ≤ r) (haM : |a| ≤ M) (hxM : |x| ≤ M) (hgM : g ≤ M)
    (hC' : |C| ≤ 1) (hS' : |S| ≤ 1) :
    |(1 + g) * Real.cos (φ + a) + kappa * Real.cos (φ + x) + t * Real.sin (φ + x) -
        ((1 + kappa) * Real.cos φ + t * Real.sin φ) -
      (C * g + (1 + g) * (-S * a - C / 2 * a ^ 2) + 0.80902 * (-S * x - C / 2 * x ^ 2) +
        t * (C * x - S / 2 * x ^ 2))| ≤ (1.8595 * |S| + 0.08 * |C|) * (r * M) + 0.0007 * M := by
  obtain ⟨-, -, -, k3, -⟩ := gamma_bounds
  obtain ⟨k1, k2⟩ := abs_le.1 k3
  have h1 := abs_cos_add_le ha ha' hC hS
  have h2 := abs_cos_add_le hx hx' hC hS
  have h3 := abs_sin_add_le hx hx' hC hS
  have x0 := abs_nonneg x
  have m1 := mul_le_mul_of_nonneg_left haM hr0
  have m2 := mul_le_mul_of_nonneg_left hxM hr0
  have h1' := h1.trans (add_le_add (mul_le_mul_of_nonneg_left m1 (abs_nonneg S))
    (mul_le_mul_of_nonneg_left haM (by norm_num)))
  have h2' := h2.trans (add_le_add (mul_le_mul_of_nonneg_left m2 (abs_nonneg S))
    (mul_le_mul_of_nonneg_left hxM (by norm_num)))
  have h3' := h3.trans (add_le_add (mul_le_mul_of_nonneg_left m2 (abs_nonneg C))
    (mul_le_mul_of_nonneg_left hxM (by norm_num)))
  have hq : |-S * x - C / 2 * x ^ 2| ≤ 1.1 * M := by
    have q1 := abs_le.1 (abs_mul_le_mul' hS' hxM)
    have q2 := abs_le.1 (abs_mul_le_mul' hC' (show |x ^ 2 / 2| ≤ 0.1 * M by
      rw [abs_div, abs_pow, abs_two]; nlinarith))
    rw [abs_le]; constructor <;> linarith
  have j1 := abs_le.1 (abs_mul_le_mul' (show |1 + g| ≤ 1.05 by
    rw [abs_le]; constructor <;> linarith) h1')
  have j2 := abs_le.1 (abs_mul_le_mul' (show |kappa| ≤ 0.8095 by
    rw [abs_le]; constructor <;> linarith) h2')
  have j3 := abs_le.1 (abs_mul_le_mul' ht h3')
  have j4 := abs_le.1 (abs_mul_le_mul' (show |kappa - 0.80902| ≤ 0.00001 by
    rw [abs_le]; constructor <;> linarith) hq)
  have j5 := abs_le.1 (abs_mul_le_mul' hC (show |g| ≤ M by rwa [abs_of_nonneg hg]))
  have hM : 0 ≤ M := hg.trans hgM
  rw [abs_le]
  constructor
  · linarith only [j1.1, j2.1, j3.1, j4.1, j5.1, hM]
  · linarith only [j1.2, j2.2, j3.2, j4.2, j5.2, hM]

lemma cos_three_pi_div_five : Real.cos (3 * Real.pi / 5) = 1 / 2 - kappa := by
  rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub,
    cos_two_pi_div_five]; ring

lemma sin_three_pi_div_five : Real.sin (3 * Real.pi / 5) = 2 * kappa * sigma := by
  rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub,
    sin_two_pi_div_five]

/-- Twice the area on the curve `Γ`. -/
lemma two_mul_gammaAreaB (t : ℝ) : 2 * gammaAreaB t =
    3 * kappa * sigma * (1 + kappa) + t / 2 + sigma * t ^ 2 := by
  simp only [gammaAreaB, gammaC, gammaB, cross, Complex.zero_re, Complex.zero_im]
  linear_combination -t / 2 * four_kappa_sq + t * sigma_sq

/-- The dot products of the centre of `C` with the normals of the two lines. The lines are turned by
`a` and `e` from their position on the curve `Γ`. -/
noncomputable def dotA (t g δ a : ℝ) : ℝ :=
  (1 + g) * Real.cos (Real.pi / 5 + a) + kappa * Real.cos (Real.pi / 5 + (a - δ)) +
    t * Real.sin (Real.pi / 5 + (a - δ))

/-- See `dotA`. -/
noncomputable def dotC (t g δ e : ℝ) : ℝ :=
  (1 + g) * Real.cos (3 * Real.pi / 5 + e) + kappa * Real.cos (3 * Real.pi / 5 + (e - δ)) +
    t * Real.sin (3 * Real.pi / 5 + (e - δ))

/-- The distance between the centres in the direction of the normal of a separating line, if the
rotations differ by `x`. -/
noncomputable def gapOf (x : ℝ) : ℝ := kappa * (1 + Real.cos x) + sigma * |Real.sin x|

/-! Each of the next four lemmas divides one quantity into its parts of degree `1`, `2` and `3` and
an error. We write `N` for `|δ| + |ω| + g`, and all bounds are multiples of `N`. -/

lemma sq_le_of_abs_le {x Y N : ℝ} (h : |x| ≤ Y) (h' : |x| ≤ N) : |x ^ 2| ≤ Y * N := by
  rw [pow_two]; exact abs_mul_le_mul' h h'

lemma dotA_parts {t g δ a r N : ℝ} (ht : |t| ≤ 0.08) (hg : 0 ≤ g) (hg' : g ≤ 0.05)
    (ha : |a| ≤ 0.1) (hb : |a - δ| ≤ 0.15) (aN : |a| ≤ N) (bN : |a - δ| ≤ N) (hgN : g ≤ N)
    (sa : |Real.sin a - a| ≤ r * |a|) (sb : |Real.sin (a - δ) - (a - δ)| ≤ r * |a - δ|)
    (hr0 : 0 ≤ r) (hr' : r ≤ 0.004) :
    ∃ l m n d, l = 0.80902 * g - 0.58779 * a - 0.47553 * (a - δ) ∧
      m = -0.58779 * g * a - 0.40451 * a ^ 2 - 0.327255 * (a - δ) ^ 2 +
        0.80902 * t * (a - δ) ∧
      n = -0.40451 * g * a ^ 2 - 0.293895 * t * (a - δ) ^ 2 ∧
      dotA t g δ a = (1 + kappa) * Real.cos (Real.pi / 5) + t * Real.sin (Real.pi / 5) +
        (l + m + n + d) ∧
      |l| ≤ 0.171 ∧ |m| ≤ 0.19 * N ∧ |n| ≤ 0.0056 * N ∧
      |d| ≤ 1.17 * (r * N) + 0.0008 * N ∧ |l + m + n + d| ≤ 3 * N := by
  have hN0 : 0 ≤ N := hg.trans hgN
  have hE0 : 0 ≤ r * N := mul_nonneg hr0 hN0
  have hE2 : r * N ≤ 0.004 * N := mul_le_mul_of_nonneg_right hr' hN0
  obtain ⟨-, -, g3, g4, -⟩ := gamma_bounds
  obtain ⟨s1, s2⟩ := abs_le.1 g3
  obtain ⟨k1, k2⟩ := abs_le.1 g4
  have C1 : |Real.cos (Real.pi / 5) - 0.80902| ≤ 0.00001 := by
    change |kappa - _| ≤ _; rw [abs_le]; constructor <;> linarith
  have S1 : |Real.sin (Real.pi / 5) - 0.58779| ≤ 0.00001 := by
    change |sigma - _| ≤ _; rw [abs_le]; constructor <;> linarith
  have D := abs_dot_sub_le ht hg hg' (ha.trans (by norm_num)) hb sa sb C1 S1 hr0 aN bN hgN
    (by norm_num [abs_le]) (by norm_num [abs_le])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.58779),
    abs_of_pos (by norm_num : (0 : ℝ) < 0.80902)] at D
  obtain ⟨D1, D2⟩ := abs_le.1 D
  have ab : |g| ≤ 0.05 := by rwa [abs_of_nonneg hg]
  obtain ⟨u1, u2⟩ := abs_le.1 ha
  obtain ⟨u3, u4⟩ := abs_le.1 aN
  obtain ⟨v1, v2⟩ := abs_le.1 hb
  obtain ⟨v3, v4⟩ := abs_le.1 bN
  obtain ⟨i1, i2⟩ := abs_le.1 (abs_mul_le_mul' ab aN)
  obtain ⟨i7, i8⟩ := abs_le.1 (sq_le_of_abs_le ha aN)
  obtain ⟨i13, i14⟩ := abs_le.1 (sq_le_of_abs_le hb bN)
  obtain ⟨i19, i20⟩ := abs_le.1 (abs_mul_le_mul' ht bN)
  obtain ⟨i35, i36⟩ := abs_le.1 (abs_mul_le_mul' ab (sq_le_of_abs_le ha aN))
  obtain ⟨i39, i40⟩ := abs_le.1 (abs_mul_le_mul' ht (sq_le_of_abs_le hb bN))
  refine ⟨_, _, _, dotA t g δ a - ((1 + kappa) * Real.cos (Real.pi / 5) +
    t * Real.sin (Real.pi / 5)) - (0.80902 * g - 0.58779 * a - 0.47553 * (a - δ) +
      (-0.58779 * g * a - 0.40451 * a ^ 2 - 0.327255 * (a - δ) ^ 2 + 0.80902 * t * (a - δ)) +
      (-0.40451 * g * a ^ 2 - 0.293895 * t * (a - δ) ^ 2)), rfl, rfl, rfl, by ring,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hg, hg', u1, u2, v1, v2]
  · rw [abs_le]; constructor <;> linarith only [i1, i2, i7, i8, i13, i14, i19, i20, hN0]
  · rw [abs_le]; constructor <;> linarith only [i35, i36, i39, i40, hN0]
  · rw [abs_le, dotA]
    constructor <;> linarith only [D1, D2, v3, v4, i13, i14, i19, i20, i39, i40, hE0, hN0]
  · rw [abs_le, dotA]
    constructor <;> linarith only [D1, D2, hg, hgN, u3, u4, v3, v4, i1, i2, i7, i8, i13, i14, i19,
      i20, i35, i36, i39, i40, hE2, hN0]

lemma dotC_parts {t g δ e r N : ℝ} (ht : |t| ≤ 0.08) (hg : 0 ≤ g) (hg' : g ≤ 0.05)
    (he : |e| ≤ 0.1) (hb : |e - δ| ≤ 0.15) (eN : |e| ≤ N) (bN : |e - δ| ≤ N) (hgN : g ≤ N)
    (se : |Real.sin e - e| ≤ r * |e|) (sb : |Real.sin (e - δ) - (e - δ)| ≤ r * |e - δ|)
    (hr0 : 0 ≤ r) (hr' : r ≤ 0.004) :
    ∃ l m n d, l = -0.30902 * g - 0.95106 * e - 0.76942 * (e - δ) ∧
      m = -0.95106 * g * e + 0.15451 * e ^ 2 + 0.125 * (e - δ) ^ 2 - 0.30902 * t * (e - δ) ∧
      n = 0.15451 * g * e ^ 2 - 0.47553 * t * (e - δ) ^ 2 ∧
      dotC t g δ e = (1 + kappa) * Real.cos (3 * Real.pi / 5) + t * Real.sin (3 * Real.pi / 5) +
        (l + m + n + d) ∧
      |l| ≤ 0.227 ∧ |m| ≤ 0.0131 ∧ |m| ≤ 0.16 * N ∧ |n| ≤ 0.0066 * N ∧
      |d| ≤ 1.8 * (r * N) + 0.0008 * N ∧ |l + m + n + d| ≤ 3 * N := by
  have hN0 : 0 ≤ N := hg.trans hgN
  have hE0 : 0 ≤ r * N := mul_nonneg hr0 hN0
  have hE2 : r * N ≤ 0.004 * N := mul_le_mul_of_nonneg_right hr' hN0
  obtain ⟨-, g2, -, g4, -⟩ := gamma_bounds
  obtain ⟨s1, s2⟩ := abs_le.1 g2
  obtain ⟨k1, k2⟩ := abs_le.1 g4
  have C1 : |Real.cos (3 * Real.pi / 5) - (-0.30902)| ≤ 0.00001 := by
    rw [cos_three_pi_div_five, abs_le]; constructor <;> linarith
  have S1 : |Real.sin (3 * Real.pi / 5) - 0.95106| ≤ 0.00001 := by
    rw [sin_three_pi_div_five, abs_le]; constructor <;> linarith
  have D := abs_dot_sub_le ht hg hg' (he.trans (by norm_num)) hb se sb C1 S1 hr0 eN bN hgN
    (by norm_num [abs_le]) (by norm_num [abs_le])
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.95106), abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 0.30902)] at D
  obtain ⟨D1, D2⟩ := abs_le.1 D
  have ab : |g| ≤ 0.05 := by rwa [abs_of_nonneg hg]
  obtain ⟨u1, u2⟩ := abs_le.1 he
  obtain ⟨u3, u4⟩ := abs_le.1 eN
  obtain ⟨v1, v2⟩ := abs_le.1 hb
  obtain ⟨v3, v4⟩ := abs_le.1 bN
  obtain ⟨i1, i2⟩ := abs_le.1 (abs_mul_le_mul' ab eN)
  obtain ⟨i3, i4⟩ := abs_le.1 (abs_mul_le_mul' ab he)
  obtain ⟨i5, i6⟩ := abs_le.1 (sq_le_of_abs_le he he)
  obtain ⟨i7, i8⟩ := abs_le.1 (sq_le_of_abs_le he eN)
  obtain ⟨i11, i12⟩ := abs_le.1 (sq_le_of_abs_le hb hb)
  obtain ⟨i13, i14⟩ := abs_le.1 (sq_le_of_abs_le hb bN)
  obtain ⟨i17, i18⟩ := abs_le.1 (abs_mul_le_mul' ht hb)
  obtain ⟨i19, i20⟩ := abs_le.1 (abs_mul_le_mul' ht bN)
  obtain ⟨i35, i36⟩ := abs_le.1 (abs_mul_le_mul' ab (sq_le_of_abs_le he eN))
  obtain ⟨i39, i40⟩ := abs_le.1 (abs_mul_le_mul' ht (sq_le_of_abs_le hb bN))
  refine ⟨_, _, _, dotC t g δ e - ((1 + kappa) * Real.cos (3 * Real.pi / 5) +
    t * Real.sin (3 * Real.pi / 5)) - (-0.30902 * g - 0.95106 * e - 0.76942 * (e - δ) +
      (-0.95106 * g * e + 0.15451 * e ^ 2 + 0.125 * (e - δ) ^ 2 - 0.30902 * t * (e - δ)) +
      (0.15451 * g * e ^ 2 - 0.47553 * t * (e - δ) ^ 2)), rfl, rfl, rfl, by ring,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hg, hg', u1, u2, v1, v2]
  · rw [abs_le]; constructor <;> linarith only [i3, i4, i5, i6, i11, i12, i17, i18]
  · rw [abs_le]; constructor <;> linarith only [i1, i2, i7, i8, i13, i14, i19, i20, hN0]
  · rw [abs_le]; constructor <;> linarith only [i35, i36, i39, i40, hN0]
  · rw [abs_le, dotC]
    constructor <;> linarith only [D1, D2, v3, v4, i13, i14, i19, i20, i39, i40, hE0, hN0]
  · rw [abs_le, dotC]
    constructor <;> linarith only [D1, D2, hg, hgN, u3, u4, v3, v4, i1, i2, i7, i8, i13, i14, i19,
      i20, i35, i36, i39, i40, hE2, hN0]

lemma gapOf_parts {x r N : ℝ} (hx : |x| ≤ 0.15) (hN : |x| ≤ N) (sx : |Real.sin x - x| ≤ r * |x|)
    (hr0 : 0 ≤ r) (hr' : r ≤ 0.004) :
    ∃ p q d, p = 0.58779 * |x| ∧ q = -0.40451 * x ^ 2 ∧ gapOf x = 2 * kappa + (p + q + d) ∧
      |d| ≤ 0.59 * (r * N) + 0.0003 * N ∧ |p + q + d| ≤ N := by
  have h0 := abs_nonneg x
  have hN0 : 0 ≤ N := h0.trans hN
  have hE : r * |x| ≤ r * N := mul_le_mul_of_nonneg_left hN hr0
  have hE2 : r * N ≤ 0.004 * N := mul_le_mul_of_nonneg_right hr' hN0
  obtain ⟨D1, D2⟩ := abs_le.1 (abs_support_sub_le hx sx)
  obtain ⟨i1, i2⟩ := abs_le.1 (sq_le_of_abs_le hx hN)
  refine ⟨_, _, gapOf x - 2 * kappa - (0.58779 * |x| + -0.40451 * x ^ 2), rfl, rfl, by ring, ?_, ?_⟩
  · rw [abs_le, gapOf]; constructor <;> linarith only [D1, D2, hE, hN]
  · rw [abs_le, gapOf]; constructor <;> linarith only [D1, D2, hE, hE2, hN, h0, i1, i2, hN0]

lemma sin_parts {z r N : ℝ} (hz : |z| ≤ 0.15) (hN : |z| ≤ N) (sz : |Real.sin z - z| ≤ r * |z|)
    (hr0 : 0 ≤ r) (hr' : r ≤ 0.004) :
    ∃ l m d, l = 0.30902 * z ∧ m = -0.47553 * z ^ 2 ∧
      Real.sin (2 * Real.pi / 5 + z) = Real.sin (2 * Real.pi / 5) + (l + m + d) ∧
      |m| ≤ 0.08 * N ∧ |d| ≤ 0.31 * (r * N) + 0.0004 * N ∧ |l + m + d| ≤ N := by
  have h0 := abs_nonneg z
  have hN0 : 0 ≤ N := h0.trans hN
  have hE0 : 0 ≤ r * N := mul_nonneg hr0 hN0
  have hE : r * |z| ≤ r * N := mul_le_mul_of_nonneg_left hN hr0
  have hE2 : r * N ≤ 0.004 * N := mul_le_mul_of_nonneg_right hr' hN0
  obtain ⟨-, g2, -, g4, -⟩ := gamma_bounds
  obtain ⟨s1, s2⟩ := abs_le.1 g2
  obtain ⟨k1, k2⟩ := abs_le.1 g4
  have C1 : |Real.cos (2 * Real.pi / 5) - 0.30902| ≤ 0.00001 := by
    rw [cos_two_pi_div_five, abs_le]; constructor <;> linarith
  have S1 : |Real.sin (2 * Real.pi / 5) - 0.95106| ≤ 0.00001 := by
    rw [sin_two_pi_div_five, abs_le]; constructor <;> linarith
  have D := abs_sin_add_le hz sz C1 S1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.30902)] at D
  obtain ⟨D1, D2⟩ := abs_le.1 D
  obtain ⟨v1, v2⟩ := abs_le.1 hN
  obtain ⟨i1, i2⟩ := abs_le.1 (sq_le_of_abs_le hz hN)
  refine ⟨_, _, Real.sin (2 * Real.pi / 5 + z) - Real.sin (2 * Real.pi / 5) -
    (0.30902 * z + -0.47553 * z ^ 2), rfl, rfl, by ring, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [i1, i2, hN0]
  · rw [abs_le]; constructor <;> linarith only [D1, D2, hE, hE0, hN, hN0]
  · rw [abs_le]; constructor <;> linarith only [D1, D2, hE, hE2, hN, v1, v2, i1, i2, hN0]

/-- The coefficients in `linear_error`. -/
lemma coef_bounds {t : ℝ} (ht : |t| ≤ 0.08) :
    |2 * kappa + ((1 + kappa) * Real.cos (3 * Real.pi / 5) + t * Real.sin (3 * Real.pi / 5)) -
      (1.05902 + 0.95106 * t)| ≤ 0.0001 ∧
    |(1 + kappa) * Real.cos (Real.pi / 5) + t * Real.sin (Real.pi / 5) - 2 * kappa -
      (-0.15451 + 0.58779 * t)| ≤ 0.0001 ∧
    |(1 + kappa) * Real.cos (Real.pi / 5) + t * Real.sin (Real.pi / 5) -
      (1.46353 + 0.58779 * t)| ≤ 0.0001 ∧
    |-((1 + kappa) * Real.cos (3 * Real.pi / 5) + t * Real.sin (3 * Real.pi / 5)) -
      (0.55902 - 0.95106 * t)| ≤ 0.0001 ∧
    |2 * gammaAreaB t - (2.58072 + 0.5 * t + 0.58779 * t ^ 2)| ≤ 0.0001 ∧
    |Real.sin (2 * Real.pi / 5) - 0.95106| ≤ 0.0001 := by
  obtain ⟨-, g2, g3, g4, -⟩ := gamma_bounds
  obtain ⟨c1, c2⟩ := abs_le.1 g2
  obtain ⟨s1, s2⟩ := abs_le.1 g3
  obtain ⟨k1, k2⟩ := abs_le.1 g4
  have hk := four_kappa_sq
  have e1 : Real.cos (Real.pi / 5) = kappa := rfl
  have e2 : Real.sin (Real.pi / 5) = sigma := rfl
  have t2 : |t ^ 2| ≤ 0.08 * 0.08 := sq_le_of_abs_le ht ht
  obtain ⟨j1, j2⟩ := abs_le.1 (abs_mul_le_mul' (show |2 * kappa * sigma - 0.95106| ≤ 0.00001 by
    rw [abs_le]; constructor <;> linarith) ht)
  obtain ⟨j3, j4⟩ := abs_le.1 (abs_mul_le_mul' (show |sigma - 0.58779| ≤ 0.00001 by
    rw [abs_le]; constructor <;> linarith) ht)
  obtain ⟨j5, j6⟩ := abs_le.1 (abs_mul_le_mul' (show |sigma - 0.58779| ≤ 0.00001 by
    rw [abs_le]; constructor <;> linarith) t2)
  obtain ⟨j7, j8⟩ := abs_le.1 (abs_mul_le_mul' g2 (show |1 + kappa| ≤ 2 by
    rw [abs_le]; constructor <;> linarith))
  rw [two_mul_gammaAreaB, cos_three_pi_div_five, sin_three_pi_div_five, sin_two_pi_div_five, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- The equation for `δ = ω = g = 0`. -/
lemma area_eq_of_zero (t : ℝ) :
    ((1 + kappa) * Real.cos (Real.pi / 5) + t * Real.sin (Real.pi / 5)) *
      (2 * kappa + ((1 + kappa) * Real.cos (3 * Real.pi / 5) + t * Real.sin (3 * Real.pi / 5))) -
      ((1 + kappa) * Real.cos (3 * Real.pi / 5) + t * Real.sin (3 * Real.pi / 5)) *
        (2 * kappa) = Real.sin (2 * Real.pi / 5) * (2 * gammaAreaB t) := by
  rw [cos_three_pi_div_five, sin_three_pi_div_five, sin_two_pi_div_five, two_mul_gammaAreaB]
  change ((1 + kappa) * kappa + t * sigma) * _ - _ = _
  linear_combination (-6 * kappa ^ 3 - 6 * kappa ^ 2) * sigma_sq + (3 / 2 * kappa ^ 3 +
    2 * kappa ^ 2 + kappa * sigma * t / 2 + kappa / 2 - sigma * t / 2) * four_kappa_sq

/-- The inequality for the area, from the inequality for the polynomial. -/
lemma area_ineq_of_areaPoly {t g δ ω a e X r : ℝ} (ht : |t| ≤ 0.08) (hg : 0 ≤ g) (hg' : g ≤ 0.05)
    (hδ : |δ| ≤ 0.05) (hω : |ω| ≤ 0.1) (ha : a = 0 ∨ a = ω) (he : e = δ ∨ e = ω)
    (hX : 0.1 ≤ X) (hX' : X ≤ 0.15) (hw : |ω - δ| ≤ X) (hr : X ^ 2 / 6 + 0.0002 ≤ r)
    (hr' : r ≤ 0.004) (hp : (5.1 * r + 0.0149) * (|δ| + |ω| + g) ≤
      areaPoly t g δ ω a e (|δ| + |ω| + g) |ω| |ω - δ|) :
    Real.sin (2 * Real.pi / 5 + (e - a)) *
        (2 * gammaAreaB t + (-0.36 * δ + 0.002 * (|δ| + |ω| + g))) ≤
      dotA t g δ a * (gapOf (ω - δ) + dotC t g δ e) - dotC t g δ e * gapOf ω := by
  obtain ⟨N, hN⟩ : ∃ N, N = |δ| + |ω| + g := ⟨_, rfl⟩
  rw [← hN] at hp ⊢
  have a0 := abs_nonneg δ
  have a1 := abs_nonneg ω
  have wN : |ω - δ| ≤ |δ| + |ω| := (abs_sub _ _).trans (by linarith)
  -- the bounds for all angles
  have bounds : (|a| ≤ 0.1 ∧ |a| ≤ |δ| + |ω|) ∧ (|e| ≤ 0.1 ∧ |e| ≤ |δ| + |ω|) ∧
      (|a - δ| ≤ X ∧ |a - δ| ≤ |δ| + |ω|) ∧ (|e - δ| ≤ X ∧ |e - δ| ≤ |δ| + |ω|) ∧
      |e - a| ≤ X ∧ |e - a| ≤ |δ| + |ω| := by
    rcases ha with ha | ha <;> rcases he with he | he <;> rw [ha, he] <;>
      simp only [abs_zero, sub_zero, zero_sub, abs_neg, sub_self, abs_sub_comm δ ω] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨⟨h1, h1'⟩, ⟨h3, h3'⟩, ⟨h2, h2'⟩, ⟨h4, h4'⟩, h7, h7'⟩ := bounds
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hN0 : 0 ≤ N := by linarith
  have hN2 : N ≤ 0.2 := by linarith
  have hE0 : 0 ≤ r * N := mul_nonneg hr0 hN0
  have hE1 : r * N ≤ 0.0008 := (mul_le_mul hr' hN2 hN0 (by norm_num)).trans (by norm_num)
  have sn {x : ℝ} (h : |x| ≤ X) : |Real.sin x - x| ≤ r * |x| := abs_sin_sub_le h hX' hr
  obtain ⟨l₁, m₁, n₁, d₁, el₁, em₁, en₁, ed₁, hl₁, hm₁, hn₁, hd₁, hD₁⟩ :=
    dotA_parts (N := N) ht hg hg' h1 (h2.trans hX') (by linarith) (by linarith) (by linarith)
      (sn (h1.trans hX)) (sn h2) hr0 hr'
  obtain ⟨l₂, m₂, n₂, d₂, el₂, em₂, en₂, ed₂, hl₂, hm₂, hm₂', hn₂, hd₂, hD₂⟩ :=
    dotC_parts (N := N) ht hg hg' h3 (h4.trans hX') (by linarith) (by linarith) (by linarith)
      (sn (h3.trans hX)) (sn h4) hr0 hr'
  obtain ⟨p₁, q₁, e₁, ep₁, eq₁, ee₁, he₁, hP₁⟩ :=
    gapOf_parts (N := N) (hω.trans (by norm_num)) (by linarith) (sn (hω.trans hX)) hr0 hr'
  obtain ⟨p₂, q₂, e₂, ep₂, eq₂, ee₂, he₂, hP₂⟩ :=
    gapOf_parts (N := N) (hw.trans hX') (by linarith) (sn hw) hr0 hr'
  obtain ⟨l, m, d, el, em, ed, hm, hd, hD⟩ :=
    sin_parts (N := N) (h7.trans hX') (by linarith) (sn h7) hr0 hr'
  obtain ⟨τ, eτ⟩ : ∃ y, y = -0.36 * δ + 0.002 * N := ⟨_, rfl⟩
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  obtain ⟨d3, d4⟩ := abs_le.1 (show |δ| ≤ N by linarith)
  obtain ⟨i1, i2⟩ := abs_le.1 (sq_le_of_abs_le hω hω)
  obtain ⟨i3, i4⟩ := abs_le.1 (sq_le_of_abs_le (hw.trans hX') (hw.trans hX'))
  have w0 := abs_nonneg (ω - δ)
  have hw' := hw.trans hX'
  obtain ⟨cA, cB, cC, cF, cG, cH⟩ := coef_bounds ht
  have key₁ := linear_error ht cA cB cC cF cG cH hd₁ hd₂ he₁ he₂ hd hn₁ hn₂ hD₁ hD₂ hP₁ hP₂ hD hm
    (τ := τ) (by rw [eτ, abs_le]; constructor <;> linarith only [d3, d4, hN0]) hN0 hE0
  have key₂ := product_error (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂) (l := l)
    (m := m) (τ := τ) hd₁ hd₂ he₁ he₂ hd hn₁ hn₂ hl₁ hm₁ hl₂ hm₂
    hm₂' (by rw [ep₁, abs_le]; constructor <;> linarith only [hω, a1])
    (by rw [ep₂, abs_le]; constructor <;> linarith only [w0, hw'])
    (by rw [eq₁, abs_le]; constructor <;> linarith only [i1, i2])
    (by rw [eq₂, abs_le]; constructor <;> linarith only [i3, i4])
    (by rw [eτ, abs_le]; constructor <;> linarith only [d1, d2, hN0, hN2]) hN2 hE1 hN0 hE0
  have hp' : areaPoly t g δ ω a e N |ω| |ω - δ| =
      1.05902 * (l₁ + m₁ + n₁) + 0.95106 * t * (l₁ + m₁) - 0.15451 * (l₂ + m₂ + n₂) +
        0.58779 * t * (l₂ + m₂) + 1.46353 * (p₂ + q₂) + 0.58779 * t * (p₂ + q₂) +
        0.55902 * (p₁ + q₁) - 0.95106 * t * (p₁ + q₁) - 2.58072 * (l + m) - 0.5 * t * (l + m) -
        0.58779 * t ^ 2 * l - 0.95106 * τ + (l₁ * (p₂ + l₂) + m₁ * (p₂ + l₂) + l₁ * (q₂ + m₂) -
        (l₂ + m₂) * p₁ - l₂ * q₁ - (l + m) * τ) := by
    rw [el₁, em₁, en₁, el₂, em₂, en₂, ep₁, eq₁, ep₂, eq₂, el, em, eτ]; simp only [areaPoly]; ring
  have key₃ := area_eq_of_zero t
  rw [hp'] at hp
  rw [← eτ, ed₁, ed₂, ee₁, ee₂, ed]
  have z1 := (abs_le.1 key₁).1
  have z2 := (abs_le.1 key₂).1
  clear key₁ key₂ hp' el₁ em₁ en₁ el₂ em₂ en₂ ep₁ eq₁ ep₂ eq₂ el em eτ
  generalize (1 + kappa) * Real.cos (Real.pi / 5) + t * Real.sin (Real.pi / 5) = A at *
  generalize (1 + kappa) * Real.cos (3 * Real.pi / 5) + t * Real.sin (3 * Real.pi / 5) = C at *
  generalize Real.sin (2 * Real.pi / 5) = S at *
  linarith only [z1, z2, key₃, hp, hN0]

end PentagonPacking
