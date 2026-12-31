/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Heron

/-!
# A polynomial inequality for the neighbourhood of the ice-ray

The computation for `gammaAreaB_add_le` in `NearIceRayArea.lean`. The polynomial `areaPoly` is the
part of low degree of the claim, with coefficients rounded to five digits. There are four choices
for the two separating lines (`a` is `0` or `ω`, and `e` is `δ` or `ω`) and six cases for the signs
of `δ`, `ω` and `ω - δ`. In each case the inequality is a sum of products of the assumptions. A
linear program found the products, and `linarith` finds the coefficients again.
-/

@[expose] public section

namespace PentagonPacking

/-- The part of degree at most `3` of the inequality, with rational coefficients. The separating
lines are turned by `a` and `e`, and `n`, `v` and `w` stand for `|δ| + |ω| + g`, `|ω|` and
`|ω - δ|`. -/
noncomputable def areaPoly (t g δ ω a e n v w : ℝ) : ℝ :=
  let l₁ := 0.80902 * g - 0.58779 * a - 0.47553 * (a - δ)
  let m₁ := -0.58779 * g * a - 0.40451 * a ^ 2 - 0.327255 * (a - δ) ^ 2 + 0.80902 * t * (a - δ)
  let n₁ := -0.40451 * g * a ^ 2 - 0.293895 * t * (a - δ) ^ 2
  let l₂ := -0.30902 * g - 0.95106 * e - 0.76942 * (e - δ)
  let m₂ := -0.95106 * g * e + 0.15451 * e ^ 2 + 0.125 * (e - δ) ^ 2 - 0.30902 * t * (e - δ)
  let n₂ := 0.15451 * g * e ^ 2 - 0.47553 * t * (e - δ) ^ 2
  let p₁ := 0.58779 * v
  let q₁ := -0.40451 * ω ^ 2
  let p₂ := 0.58779 * w
  let q₂ := -0.40451 * (ω - δ) ^ 2
  let l := 0.30902 * (e - a)
  let m := -0.47553 * (e - a) ^ 2
  let τ := -0.36 * δ + 0.002 * n
  1.05902 * (l₁ + m₁ + n₁) + 0.95106 * t * (l₁ + m₁) - 0.15451 * (l₂ + m₂ + n₂) +
    0.58779 * t * (l₂ + m₂) + 1.46353 * (p₂ + q₂) + 0.58779 * t * (p₂ + q₂) +
    0.55902 * (p₁ + q₁) - 0.95106 * t * (p₁ + q₁) - 2.58072 * (l + m) - 0.5 * t * (l + m) -
    0.58779 * t ^ 2 * l - 0.95106 * τ + l₁ * (p₂ + l₂) + m₁ * (p₂ + l₂) + l₁ * (q₂ + m₂) -
    (l₂ + m₂) * p₁ - l₂ * q₁ - (l + m) * τ

variable {t g δ ω : ℝ}

lemma areaPoly_00_pp1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (ω - δ)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω 0 δ (δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy, mul_nonneg hx hg1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx t2) hy, mul_nonneg (mul_nonneg hx hx) hx1,
    mul_nonneg (mul_nonneg hx hx) hy1, mul_nonneg (mul_nonneg hx hy) hy1,
    mul_nonneg (mul_nonneg hx hg1) hy1, mul_nonneg hy t1, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) hy1, mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg t2) hx1, mul_nonneg (mul_nonneg hg hg) hx1,
    mul_nonneg (mul_nonneg hg hx1) hx1]

lemma areaPoly_00_pp2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ ω) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - ω)
    (hy1 : 0 ≤ 0.05 - (δ - ω)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω 0 δ (δ + ω + g) ω (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy, mul_nonneg hx hg1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx t2) hy, mul_nonneg (mul_nonneg hx hx) hx1,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg hy t1, mul_nonneg hy hy,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t1) hy,
    mul_nonneg (mul_nonneg hy hy) hg1, mul_nonneg (mul_nonneg hy hy) hx1,
    mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg hg t2, mul_nonneg hg hg1, mul_nonneg hg hy1,
    mul_nonneg (mul_nonneg hg t2) hx1, mul_nonneg (mul_nonneg hg t2) hy1,
    mul_nonneg (mul_nonneg hg hg) hx1, mul_nonneg (mul_nonneg hg hg) hy1,
    mul_nonneg (mul_nonneg hg hx1) hx1, mul_nonneg (mul_nonneg hg hx1) hy1]

lemma areaPoly_00_pn (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ -ω) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (-ω)) :
    0.04 * (δ + -ω + g) ≤
      areaPoly t g δ ω 0 δ (δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hg1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t1) hx,
    mul_nonneg (mul_nonneg hx hx) hg1, mul_nonneg (mul_nonneg hx hx) hx1,
    mul_nonneg (mul_nonneg hx hx) hy1, mul_nonneg hy t1, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) hy1, mul_nonneg (mul_nonneg hy t2) hx1,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hg) hx1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2, mul_nonneg hg hg1,
    mul_nonneg (mul_nonneg hg t2) hx1, mul_nonneg (mul_nonneg hg hg) hx1]

lemma areaPoly_00_np (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - ω) :
    0.04 * (-δ + ω + g) ≤
      areaPoly t g δ ω 0 δ (-δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg, mul_nonneg (mul_nonneg hx hx) hx1,
    mul_nonneg (mul_nonneg hx hg) hg, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg (mul_nonneg hx hx1) hy1,
    mul_nonneg (mul_nonneg hx hy1) hy1, mul_nonneg hy t1, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) hy1, mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1]

lemma areaPoly_00_nn1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - (δ - ω)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω 0 δ (-δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg (mul_nonneg hx hx1) hx1,
    mul_nonneg (mul_nonneg hx hx1) hy1, mul_nonneg (mul_nonneg hx hy1) hy1, mul_nonneg hy t1,
    mul_nonneg hy hg, mul_nonneg hy hx1, mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) hx1,
    mul_nonneg (mul_nonneg hy t1) hy1, mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg hg1) hx1]

lemma areaPoly_00_nn2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -ω) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - (-ω))
    (hy1 : 0 ≤ 0.05 - (ω - δ)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω 0 δ (-δ + -ω + g) (-ω) (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hy, mul_nonneg hx hg, mul_nonneg hx hx1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hy, mul_nonneg (mul_nonneg hx t2) hg,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg (mul_nonneg hx hy) hy1,
    mul_nonneg (mul_nonneg hx hg) hg, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hx1) hx1, mul_nonneg hy t2, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) hy1, mul_nonneg (mul_nonneg hy t2) t2,
    mul_nonneg (mul_nonneg hy t2) hg, mul_nonneg (mul_nonneg hy hy) hy1,
    mul_nonneg (mul_nonneg hy hg) hx1, mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_01_pp1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (ω - δ)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω 0 ω (δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy, mul_nonneg hx hg1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx t2) hy, mul_nonneg (mul_nonneg hx hx) hx1,
    mul_nonneg (mul_nonneg hx hx) hy1, mul_nonneg (mul_nonneg hx hy) hy1, mul_nonneg hy t1,
    mul_nonneg hy hy, mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t2) hy,
    mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg (mul_nonneg hy hg) hg1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg hg hy1, mul_nonneg (mul_nonneg hg t2) hx1,
    mul_nonneg (mul_nonneg hg t2) hy1, mul_nonneg (mul_nonneg hg hg) hx1,
    mul_nonneg (mul_nonneg hg hx1) hx1, mul_nonneg (mul_nonneg hg hx1) hy1,
    mul_nonneg (mul_nonneg hg hy1) hy1]

lemma areaPoly_01_pp2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ ω) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - ω)
    (hy1 : 0 ≤ 0.05 - (δ - ω)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω 0 ω (δ + ω + g) ω (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hg1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg hy t2, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t2) hg,
    mul_nonneg (mul_nonneg hy t2) hx1, mul_nonneg (mul_nonneg hy t2) hy1,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hy) hy1,
    mul_nonneg (mul_nonneg hy hg) hx1, mul_nonneg (mul_nonneg hy hg) hy1,
    mul_nonneg (mul_nonneg hy hx1) hx1, mul_nonneg hg t2, mul_nonneg hg hg1,
    mul_nonneg (mul_nonneg hg t2) hx1, mul_nonneg (mul_nonneg hg hg) hx1,
    mul_nonneg (mul_nonneg hg hx1) hx1]

lemma areaPoly_01_pn (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ -ω) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (-ω)) :
    0.04 * (δ + -ω + g) ≤
      areaPoly t g δ ω 0 ω (δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t2) hg,
    mul_nonneg (mul_nonneg hx t2) hx1, mul_nonneg (mul_nonneg hx t2) hy1,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hy) hx1,
    mul_nonneg (mul_nonneg hx hg) hx1, mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg hy t2,
    mul_nonneg hy hg, mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) hy1,
    mul_nonneg (mul_nonneg hy t2) t2, mul_nonneg (mul_nonneg hy t2) hg,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hg) hy1,
    mul_nonneg (mul_nonneg hy hy1) hy1, mul_nonneg hg t2, mul_nonneg hg hg1,
    mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_01_np (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - ω) :
    0.04 * (-δ + ω + g) ≤
      areaPoly t g δ ω 0 ω (-δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hg, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg1, mul_nonneg (mul_nonneg hx t2) hx1,
    mul_nonneg (mul_nonneg hx t2) hy1, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg (mul_nonneg hx hx1) hx1,
    mul_nonneg (mul_nonneg hx hx1) hy1, mul_nonneg hy t1, mul_nonneg hy hy,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t2) hy,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hy) hy1,
    mul_nonneg (mul_nonneg hy hg) hg1, mul_nonneg hg t2, mul_nonneg hg hg1, mul_nonneg hg hy1,
    mul_nonneg (mul_nonneg hg t2) hy1, mul_nonneg (mul_nonneg hg hy1) hy1]

lemma areaPoly_01_nn1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - (δ - ω)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω 0 ω (-δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg (mul_nonneg hx hx1) hx1,
    mul_nonneg (mul_nonneg hx hx1) hy1, mul_nonneg (mul_nonneg hx hy1) hy1, mul_nonneg hy t2,
    mul_nonneg hy hg, mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) hx1,
    mul_nonneg (mul_nonneg hy t1) hy1, mul_nonneg (mul_nonneg hy t2) t2,
    mul_nonneg (mul_nonneg hy t2) hg, mul_nonneg (mul_nonneg hy hg) hy1,
    mul_nonneg (mul_nonneg hy hx1) hy1, mul_nonneg (mul_nonneg hy hy1) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg hg1) hx1, mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_01_nn2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -ω) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - (-ω))
    (hy1 : 0 ≤ 0.05 - (ω - δ)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω 0 ω (-δ + -ω + g) (-ω) (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg, mul_nonneg (mul_nonneg hx t2) hy1,
    mul_nonneg (mul_nonneg hx hx) hy1, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg (mul_nonneg hx hx1) hx1, mul_nonneg hy t2,
    mul_nonneg hy hx1, mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) hg,
    mul_nonneg (mul_nonneg hy t2) t2, mul_nonneg (mul_nonneg hy t2) hy1,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hg) hy1,
    mul_nonneg (mul_nonneg hy hy1) hy1, mul_nonneg hg t2, mul_nonneg hg hg1,
    mul_nonneg (mul_nonneg hg t2) hy1, mul_nonneg (mul_nonneg hg hg1) hx1]

lemma areaPoly_10_pp1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (ω - δ)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω ω δ (δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hx) hy1,
    mul_nonneg (mul_nonneg hx hg) hg1, mul_nonneg (mul_nonneg hx hg1) hy1, mul_nonneg hy t1,
    mul_nonneg hy hg, mul_nonneg hy hx1, mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) t1,
    mul_nonneg (mul_nonneg hy t1) hg, mul_nonneg (mul_nonneg hy t2) hx1,
    mul_nonneg (mul_nonneg hy t2) hy1, mul_nonneg (mul_nonneg hy hy) hx1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg (mul_nonneg hy hy1) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg hg hx1, mul_nonneg (mul_nonneg hg t2) hx1,
    mul_nonneg (mul_nonneg hg hg1) hy1, mul_nonneg (mul_nonneg hg hx1) hx1,
    mul_nonneg (mul_nonneg hg hx1) hy1]

lemma areaPoly_10_pp2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ ω) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - ω)
    (hy1 : 0 ≤ 0.05 - (δ - ω)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω ω δ (δ + ω + g) ω (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy, mul_nonneg hx hg1,
    mul_nonneg (mul_nonneg hx t2) hx, mul_nonneg (mul_nonneg hx t2) hy,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hy) hy,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg hy t1, mul_nonneg hy hy,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t1) hy,
    mul_nonneg (mul_nonneg hy hy) hg1, mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg hg hx1, mul_nonneg hg hy1, mul_nonneg (mul_nonneg hg t2) hx1,
    mul_nonneg (mul_nonneg hg t2) hy1, mul_nonneg (mul_nonneg hg hg) hx1,
    mul_nonneg (mul_nonneg hg hg) hy1, mul_nonneg (mul_nonneg hg hx1) hx1,
    mul_nonneg (mul_nonneg hg hx1) hy1]

lemma areaPoly_10_pn (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ -ω) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (-ω)) :
    0.04 * (δ + -ω + g) ≤
      areaPoly t g δ ω ω δ (δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy, mul_nonneg hx hg1,
    mul_nonneg (mul_nonneg hx t1) t2, mul_nonneg (mul_nonneg hx t1) hx,
    mul_nonneg (mul_nonneg hx t1) hy, mul_nonneg (mul_nonneg hx hx) hg1,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hx) hy1,
    mul_nonneg (mul_nonneg hx hy) hy1, mul_nonneg hy t1, mul_nonneg hy hy, mul_nonneg hy hg,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t1) hy,
    mul_nonneg (mul_nonneg hy t2) hg, mul_nonneg (mul_nonneg hy hy) hy1,
    mul_nonneg (mul_nonneg hy hg) hg1, mul_nonneg (mul_nonneg hy hg) hx1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2, mul_nonneg hg hg1,
    mul_nonneg (mul_nonneg hg t2) hx1, mul_nonneg (mul_nonneg hg hg) hx1]

lemma areaPoly_10_np (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - ω) :
    0.04 * (-δ + ω + g) ≤
      areaPoly t g δ ω ω δ (-δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg, mul_nonneg (mul_nonneg hx hx) hx1,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg (mul_nonneg hx hg) hg,
    mul_nonneg (mul_nonneg hx hg) hx1, mul_nonneg (mul_nonneg hx hg) hy1,
    mul_nonneg (mul_nonneg hx hy1) hy1, mul_nonneg hy t1, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) t1, mul_nonneg (mul_nonneg hy t1) hg,
    mul_nonneg (mul_nonneg hy t1) hx1, mul_nonneg (mul_nonneg hy t2) hy1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg (mul_nonneg hy hy1) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_10_nn1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - (δ - ω)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω ω δ (-δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) hg,
    mul_nonneg (mul_nonneg hx t2) hy1, mul_nonneg (mul_nonneg hx hy) hg,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg (mul_nonneg hx hg) hg,
    mul_nonneg (mul_nonneg hx hg1) hx1, mul_nonneg hy t1, mul_nonneg hy hy, mul_nonneg hy hg,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t1) hy,
    mul_nonneg (mul_nonneg hy t2) hg, mul_nonneg (mul_nonneg hy hy) hx1,
    mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg (mul_nonneg hy hg) hg1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2, mul_nonneg hg hg1]

lemma areaPoly_10_nn2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -ω) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - (-ω))
    (hy1 : 0 ≤ 0.05 - (ω - δ)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω ω δ (-δ + -ω + g) (-ω) (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) hg,
    mul_nonneg (mul_nonneg hx hx) hg, mul_nonneg (mul_nonneg hx hy) hg,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg (mul_nonneg hx hy) hy1,
    mul_nonneg (mul_nonneg hx hg) hg, mul_nonneg hy t2, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) hx1, mul_nonneg (mul_nonneg hy t1) hy1,
    mul_nonneg (mul_nonneg hy t2) t2, mul_nonneg (mul_nonneg hy t2) hg,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hy) hy1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg hg t2, mul_nonneg hg hg1,
    mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_11_pp1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (ω - δ)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω ω ω (δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy,
    mul_nonneg (mul_nonneg hx t1) hy, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hx) hy1,
    mul_nonneg (mul_nonneg hx hy) hy1, mul_nonneg (mul_nonneg hx hg) hg1, mul_nonneg hy t1,
    mul_nonneg hy hy, mul_nonneg (mul_nonneg hy t1) t1, mul_nonneg (mul_nonneg hy t1) hy,
    mul_nonneg (mul_nonneg hy hy) hy, mul_nonneg (mul_nonneg hy hg) hg1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg hg hx1, mul_nonneg hg hy1, mul_nonneg (mul_nonneg hg t2) hx1,
    mul_nonneg (mul_nonneg hg t2) hy1, mul_nonneg (mul_nonneg hg hx1) hx1,
    mul_nonneg (mul_nonneg hg hx1) hy1, mul_nonneg (mul_nonneg hg hy1) hy1]

lemma areaPoly_11_pp2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ ω) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - ω)
    (hy1 : 0 ≤ 0.05 - (δ - ω)) :
    0.027 * (δ + ω + g) ≤
      areaPoly t g δ ω ω ω (δ + ω + g) ω (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t1, mul_nonneg hx hx, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hy1, mul_nonneg (mul_nonneg hx t2) hx,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hx) hy1, mul_nonneg hy t2,
    mul_nonneg hy hg, mul_nonneg hy hx1, mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) t2,
    mul_nonneg (mul_nonneg hy t2) hg, mul_nonneg (mul_nonneg hy t2) hy1,
    mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg (mul_nonneg hy hg) hx1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg (mul_nonneg hy hx1) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg hg hx1, mul_nonneg (mul_nonneg hg t2) hx1,
    mul_nonneg (mul_nonneg hg hg) hx1, mul_nonneg (mul_nonneg hg hx1) hx1]

lemma areaPoly_11_pn (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ δ) (hy : 0 ≤ -ω) (hx1 : 0 ≤ 0.05 - δ)
    (hy1 : 0 ≤ 0.1 - (-ω)) :
    0.04 * (δ + -ω + g) ≤
      areaPoly t g δ ω ω ω (δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg (mul_nonneg hx t1) t2,
    mul_nonneg (mul_nonneg hx t1) hy, mul_nonneg (mul_nonneg hx t2) hg,
    mul_nonneg (mul_nonneg hx t2) hx1, mul_nonneg (mul_nonneg hx t2) hy1,
    mul_nonneg (mul_nonneg hx hx) hx1, mul_nonneg (mul_nonneg hx hy) hg,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg (mul_nonneg hx hy) hy1,
    mul_nonneg (mul_nonneg hx hg) hx1, mul_nonneg hy t2, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t2) hg,
    mul_nonneg (mul_nonneg hy t2) hx1, mul_nonneg (mul_nonneg hy t2) hy1,
    mul_nonneg (mul_nonneg hy hy) hg, mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_11_np (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - ω) :
    0.04 * (-δ + ω + g) ≤
      areaPoly t g δ ω ω ω (-δ + ω + g) ω (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hg, mul_nonneg (mul_nonneg hx t2) t2,
    mul_nonneg (mul_nonneg hx t2) hg1, mul_nonneg (mul_nonneg hx t2) hx1,
    mul_nonneg (mul_nonneg hx t2) hy1, mul_nonneg (mul_nonneg hx hg) hx1,
    mul_nonneg (mul_nonneg hx hx1) hx1, mul_nonneg (mul_nonneg hx hx1) hy1,
    mul_nonneg (mul_nonneg hx hy1) hy1, mul_nonneg hy t1, mul_nonneg hy hy, mul_nonneg hy hx1,
    mul_nonneg (mul_nonneg hy t1) t1, mul_nonneg (mul_nonneg hy t1) hy,
    mul_nonneg (mul_nonneg hy hy) hy, mul_nonneg (mul_nonneg hy hg) hg1,
    mul_nonneg (mul_nonneg hy hg1) hx1, mul_nonneg hg t2, mul_nonneg hg hg1, mul_nonneg hg hy1,
    mul_nonneg (mul_nonneg hg t2) hy1, mul_nonneg (mul_nonneg hg hy1) hy1]

lemma areaPoly_11_nn1 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -δ) (hy : 0 ≤ δ - ω) (hx1 : 0 ≤ 0.05 - (-δ))
    (hy1 : 0 ≤ 0.1 - (δ - ω)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω ω ω (-δ + -ω + g) (-ω) (δ - ω) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t2) hg,
    mul_nonneg (mul_nonneg hx t2) hy1, mul_nonneg (mul_nonneg hx hy) hg,
    mul_nonneg (mul_nonneg hx hy) hx1, mul_nonneg (mul_nonneg hx hg) hg,
    mul_nonneg (mul_nonneg hx hg1) hx1, mul_nonneg hy t2, mul_nonneg hy hg, mul_nonneg hy hy1,
    mul_nonneg (mul_nonneg hy t1) t2, mul_nonneg (mul_nonneg hy t2) hg,
    mul_nonneg (mul_nonneg hy t2) hy1, mul_nonneg (mul_nonneg hy hy) hg,
    mul_nonneg (mul_nonneg hy hy) hx1, mul_nonneg (mul_nonneg hy hy) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1, mul_nonneg (mul_nonneg hg hg1) hy1]

lemma areaPoly_11_nn2 (t1 : 0 ≤ 0.08 - t) (t2 : 0 ≤ 0.08 + t) (hg : 0 ≤ g)
    (hg1 : 0 ≤ 0.05 - g) (hx : 0 ≤ -ω) (hy : 0 ≤ ω - δ) (hx1 : 0 ≤ 0.05 - (-ω))
    (hy1 : 0 ≤ 0.05 - (ω - δ)) :
    0.027 * (-δ + -ω + g) ≤
      areaPoly t g δ ω ω ω (-δ + -ω + g) (-ω) (ω - δ) := by
  unfold areaPoly
  linarith [mul_nonneg hx t2, mul_nonneg hx hg, mul_nonneg hx hx1, mul_nonneg hx hy1,
    mul_nonneg (mul_nonneg hx t1) hx1, mul_nonneg (mul_nonneg hx t1) hy1,
    mul_nonneg (mul_nonneg hx t2) hg, mul_nonneg (mul_nonneg hx hx) hg,
    mul_nonneg (mul_nonneg hx hx) hy1, mul_nonneg (mul_nonneg hx hy) hy1,
    mul_nonneg (mul_nonneg hx hg) hg, mul_nonneg (mul_nonneg hx hg) hy1, mul_nonneg hy t2,
    mul_nonneg hy hy1, mul_nonneg (mul_nonneg hy t1) hg, mul_nonneg (mul_nonneg hy t2) t2,
    mul_nonneg (mul_nonneg hy t2) hg1, mul_nonneg (mul_nonneg hy t2) hy1,
    mul_nonneg (mul_nonneg hy hg) hy1, mul_nonneg (mul_nonneg hy hy1) hy1, mul_nonneg hg t2,
    mul_nonneg hg hg1]

/-- The polynomial inequality in all cases. If `δ` and `ω` have the same sign, then the angles are
at most `0.1`, and otherwise there is more room for the errors. -/
theorem le_areaPoly {a e : ℝ} (ht : |t| ≤ 0.08) (hg : 0 ≤ g) (hg' : g ≤ 0.05) (hδ : |δ| ≤ 0.05)
    (hω : |ω| ≤ 0.1) (ha : a = 0 ∨ a = ω) (he : e = δ ∨ e = ω) :
    (|ω - δ| ≤ 0.1 ∧ 0.027 * (|δ| + |ω| + g) ≤
      areaPoly t g δ ω a e (|δ| + |ω| + g) |ω| |ω - δ|) ∨
    0.04 * (|δ| + |ω| + g) ≤ areaPoly t g δ ω a e (|δ| + |ω| + g) |ω| |ω - δ| := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  obtain ⟨w1, w2⟩ := abs_le.1 hω
  replace t1 : 0 ≤ 0.08 + t := by linarith
  replace t2 : 0 ≤ 0.08 - t := by linarith
  replace hg' : 0 ≤ 0.05 - g := by linarith
  rcases le_total 0 δ with sδ | sδ <;> rcases le_total 0 ω with sω | sω
  · rw [abs_of_nonneg sδ, abs_of_nonneg sω]
    left
    rcases le_total δ ω with s | s
    · rw [abs_of_nonneg (sub_nonneg.2 s)]
      refine ⟨by linarith, ?_⟩
      rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      exacts [areaPoly_00_pp1 t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith),
        areaPoly_01_pp1 t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith),
        areaPoly_10_pp1 t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith),
        areaPoly_11_pp1 t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith)]
    · rw [abs_of_nonpos (sub_nonpos.2 s), neg_sub]
      refine ⟨by linarith, ?_⟩
      rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      exacts [areaPoly_00_pp2 t2 t1 hg hg' sω (by linarith) (by linarith) (by linarith),
        areaPoly_01_pp2 t2 t1 hg hg' sω (by linarith) (by linarith) (by linarith),
        areaPoly_10_pp2 t2 t1 hg hg' sω (by linarith) (by linarith) (by linarith),
        areaPoly_11_pp2 t2 t1 hg hg' sω (by linarith) (by linarith) (by linarith)]
  · rw [abs_of_nonneg sδ, abs_of_nonpos sω, abs_of_nonpos (by linarith : ω - δ ≤ 0), neg_sub]
    right
    rcases ha with rfl | rfl <;> rcases he with rfl | rfl
    exacts [areaPoly_00_pn t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith),
      areaPoly_01_pn t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith),
      areaPoly_10_pn t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith),
      areaPoly_11_pn t2 t1 hg hg' sδ (by linarith) (by linarith) (by linarith)]
  · rw [abs_of_nonpos sδ, abs_of_nonneg sω, abs_of_nonneg (by linarith : 0 ≤ ω - δ)]
    right
    rcases ha with rfl | rfl <;> rcases he with rfl | rfl
    exacts [areaPoly_00_np t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
      areaPoly_01_np t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
      areaPoly_10_np t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
      areaPoly_11_np t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith)]
  · rw [abs_of_nonpos sδ, abs_of_nonpos sω]
    left
    rcases le_total δ ω with s | s
    · rw [abs_of_nonneg (sub_nonneg.2 s)]
      refine ⟨by linarith, ?_⟩
      rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      exacts [areaPoly_00_nn2 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
        areaPoly_01_nn2 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
        areaPoly_10_nn2 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
        areaPoly_11_nn2 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith)]
    · rw [abs_of_nonpos (sub_nonpos.2 s), neg_sub]
      refine ⟨by linarith, ?_⟩
      rcases ha with rfl | rfl <;> rcases he with rfl | rfl
      exacts [areaPoly_00_nn1 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
        areaPoly_01_nn1 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
        areaPoly_10_nn1 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith),
        areaPoly_11_nn1 t2 t1 hg hg' (by linarith) (by linarith) (by linarith) (by linarith)]

end PentagonPacking
