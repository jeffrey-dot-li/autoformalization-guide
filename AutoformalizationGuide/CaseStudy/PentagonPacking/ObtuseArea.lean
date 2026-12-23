/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Heron

/-!
# Area estimates for obtuse Delaunay triangles

The estimates of Section 9 of Hales–Kusner (v010), as inequalities between real numbers.
The paper argues by deforming triangles and quadrilaterals. We replace the deformations by
algebra in the cosines of the angles opposite to the shared edge:

* `obtuse_lower` (Lemma 9.3): area of an obtuse triangle of bounded circumradius;
* `radius_transfer`: across the longest edge of an obtuse Delaunay triangle, the
  circumradius of the nonobtuse neighbour is at least as large;
* `nonobtuse_radius` (Lemma 9.10): area of a nonobtuse triangle of large circumradius;
* `quad_right` : an obtuse and a nonobtuse triangle sharing an edge have at least the area
  obtained by making the obtuse one right-angled, with the four outer edges fixed. This
  replaces the deformation argument of Case 1 in the proof of Theorem 9.8.
-/

@[expose] public section

namespace PentagonPacking

open Real

lemma le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra! hlt; nlinarith

/-- Area from two sides and the cosine `-C` of the angle between them. -/
lemma heron_of_cos {a b x C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : x ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * C) :
    heron x a b = a * b / 2 * √(1 - C ^ 2) := by
  have : heronSq (x ^ 2) (a ^ 2) (b ^ 2) = (2 * a * b) ^ 2 * (1 - C ^ 2) := by
    rw [h]; unfold heronSq; ring
  rw [heron, this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

lemma sq_le_one_of_heronSq {a b x C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : x ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * C)
    (hS : 0 ≤ heronSq (x ^ 2) (a ^ 2) (b ^ 2)) : C ^ 2 ≤ 1 := by
  have : heronSq (x ^ 2) (a ^ 2) (b ^ 2) = (2 * a * b) ^ 2 * (1 - C ^ 2) := by
    rw [h]; unfold heronSq; ring
  rw [this] at hS
  have h2 : 0 < (2 * a * b) ^ 2 := by positivity
  by_contra! hlt
  nlinarith

/-- Lemma 9.3. An obtuse triangle with sides `a ≥ a₀`, `b ≥ b₀` at the obtuse angle and
circumradius at most `r` has area at least `t`, if `C₀` is chosen as indicated. -/
lemma obtuse_lower {a b x a₀ b₀ r C₀ t : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha : a₀ ≤ a)
    (hb : b₀ ≤ b) (hx : 0 < x) (hob : a ^ 2 + b ^ 2 ≤ x ^ 2)
    (hR : x * a * b ≤ 4 * r * heron x a b) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hC₁ : C₀ ^ 2 ≤ 1)
    (h : 4 * r ^ 2 * (1 - C₀ ^ 2) ≤ a₀ ^ 2 + b₀ ^ 2 + 2 * a₀ * b₀ * C₀)
    (ht : (2 * t) ^ 2 ≤ (a₀ * b₀) ^ 2 * (1 - C₀ ^ 2)) : t ≤ heron x a b := by
  have ha' : 0 < a := ha₀.trans_le ha
  have hb' : 0 < b := hb₀.trans_le hb
  have hab : 0 < a * b := mul_pos ha' hb'
  obtain ⟨C, hC⟩ : ∃ C, x ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * C :=
    ⟨(x ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b), by field_simp; ring⟩
  have hCn : 0 ≤ C := by
    by_contra! hlt
    nlinarith [mul_pos hab (neg_pos.2 hlt)]
  rw [heron_of_cos ha' hb' hC] at hR ⊢
  -- The circumradius bound is `x ≤ 2 r sin γ`.
  have hx2 : x ≤ 2 * r * √(1 - C ^ 2) := by
    have : x * (a * b) ≤ 2 * r * √(1 - C ^ 2) * (a * b) := by linarith
    exact le_of_mul_le_mul_right this hab
  have hpos : 0 < √(1 - C ^ 2) := by
    by_contra! hle
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 hle), Real.sqrt_nonneg (1 - C ^ 2)]
  have hC1 : 0 < 1 - C ^ 2 := Real.sqrt_pos.1 hpos
  have hx3 : x ^ 2 ≤ 4 * r ^ 2 * (1 - C ^ 2) := by
    calc x ^ 2 ≤ (2 * r * √(1 - C ^ 2)) ^ 2 := pow_le_pow_left₀ hx.le hx2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hC1.le]; ring
  have hab₀ : a₀ * b₀ ≤ a * b := mul_le_mul ha hb hb₀.le ha'.le
  have hCC : C ≤ C₀ := by
    by_contra! hlt
    have h1 : a₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₀.le ha 2
    have h2 : b₀ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb₀.le hb 2
    have h3 : a₀ * b₀ * C₀ ≤ a * b * C := mul_le_mul hab₀ hlt.le hC₀ hab.le
    have h4 : C₀ ^ 2 < C ^ 2 := pow_lt_pow_left₀ hlt hC₀ two_ne_zero
    have h5 : 4 * r ^ 2 * (1 - C ^ 2) < 4 * r ^ 2 * (1 - C₀ ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    nlinarith
  have h6 : (2 * t) ^ 2 ≤ (a * b * √(1 - C ^ 2)) ^ 2 := by
    rw [mul_pow (a * b), Real.sq_sqrt hC1.le]
    refine ht.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hab₀ 2) ?_
      (by linarith) (by positivity))
    have := pow_le_pow_left₀ hCn hCC 2
    linarith
  have := le_of_sq_le_sq h6 (by positivity)
  linarith

section constants

variable {a b x : ℝ} (hx : 0 < x) (hob : a ^ 2 + b ^ 2 ≤ x ^ 2)
include hx hob

lemma obtuse_k_k (hR : x * a * b ≤ 8 * heron x a b) (ha : 1.618 ≤ a) (hb : 1.618 ≤ b) :
    0.968 ≤ heron x a b :=
  obtuse_lower (r := 2) (C₀ := 0.6729) (by norm_num) (by norm_num) ha hb hx hob (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma obtuse_k_r8 (hR : x * a * b ≤ 8 * heron x a b) (ha : 1.618 ≤ a) (hb : 2.288 ≤ b) :
    1.582 ≤ heron x a b :=
  obtuse_lower (r := 2) (C₀ := 0.519) (by norm_num) (by norm_num) ha hb hx hob (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma obtuse_k_255 (hR : x * a * b ≤ 8 * heron x a b) (ha : 1.618 ≤ a) (hb : 2.55 ≤ b) :
    1.84 ≤ heron x a b :=
  obtuse_lower (r := 2) (C₀ := 0.447) (by norm_num) (by norm_num) ha hb hx hob (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma obtuse_r8_r8 (hR : x * a * b ≤ 8 * heron x a b) (ha : 2.288 ≤ a) (hb : 2.288 ≤ b) :
    2.45 ≤ heron x a b :=
  obtuse_lower (r := 2) (C₀ := 0.346) (by norm_num) (by norm_num) ha hb hx hob (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma obtuse_k_k_17 (hR : x * a * b ≤ 4 * 1.7 * heron x a b) (ha : 1.618 ≤ a)
    (hb : 1.618 ≤ b) : 1.09 ≤ heron x a b :=
  obtuse_lower (r := 1.7) (C₀ := 0.5471) (by norm_num) (by norm_num) ha hb hx hob hR
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma obtuse_k_172_17 (hR : x * a * b ≤ 4 * 1.7 * heron x a b) (ha : 1.618 ≤ a)
    (hb : 1.72 ≤ b) : 1.19 ≤ heron x a b :=
  obtuse_lower (r := 1.7) (C₀ := 0.518) (by norm_num) (by norm_num) ha hb hx hob hR
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end constants

/-- Let an obtuse and a nonobtuse Delaunay triangle share the longest edge `x` of the obtuse
one. If the circumradius of the first is at least `r`, so is that of the second. -/
lemma radius_transfer {a b c d x r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hob : a ^ 2 + b ^ 2 ≤ x ^ 2)
    (_hS : 0 ≤ heronSq (x ^ 2) (c ^ 2) (d ^ 2))
    (hdel : 0 ≤ (a ^ 2 + b ^ 2 - x ^ 2) / (2 * a * b) + (c ^ 2 + d ^ 2 - x ^ 2) / (2 * c * d))
    (hR : 4 * r * heron x a b ≤ x * a * b) : 4 * r * heron x c d ≤ x * c * d := by
  have hab : 0 < a * b := mul_pos ha hb
  have hcd : 0 < c * d := mul_pos hc hd
  obtain ⟨C, hC⟩ : ∃ C, C = (x ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (c ^ 2 + d ^ 2 - x ^ 2) / (2 * c * d) := ⟨_, rfl⟩
  have hC' : x ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * C := by rw [hC]; field_simp; ring
  have hK' : x ^ 2 = c ^ 2 + d ^ 2 + 2 * c * d * (-K) := by rw [hK]; field_simp; ring
  have hCn : 0 ≤ C := by rw [hC]; apply div_nonneg <;> nlinarith
  have hCK : C ≤ K := by
    have : (a ^ 2 + b ^ 2 - x ^ 2) / (2 * a * b) = -C := by rw [hC]; ring
    rw [this, ← hK] at hdel; linarith
  rw [heron_of_cos ha hb hC'] at hR
  rw [heron_of_cos hc hd hK']
  have h1 : 2 * r * √(1 - C ^ 2) ≤ x := by
    have : 2 * r * √(1 - C ^ 2) * (a * b) ≤ x * (a * b) := by linarith
    exact le_of_mul_le_mul_right this hab
  have h2 : √(1 - (-K) ^ 2) ≤ √(1 - C ^ 2) := by
    apply Real.sqrt_le_sqrt
    have := pow_le_pow_left₀ hCn hCK 2
    nlinarith
  have h3 : 2 * r * √(1 - (-K) ^ 2) ≤ x := by nlinarith
  nlinarith

/-- Lemma 9.10 in squared form: for a nonobtuse triangle with squared sides `x ≤ y ≤ z`,
`16 area² ≥ 4 x (4 R² - x)`, where `R² = x y z / (16 area²)`. -/
lemma nonobtuse_radius_aux {x y z S ρ : ℝ} (hS : S = heronSq x y z) (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hz : z ≤ x + y) (hS0 : 0 < S) (hρ : ρ * S ≤ x * y * z) :
    4 * x * (4 * ρ - x) ≤ S := by
  -- With `e = x + y - z` one has `S = 4xy - e²`.
  set e := x + y - z with he
  have h1 : S = 4 * x * y - e ^ 2 := by rw [hS, he]; unfold heronSq; ring
  have h2 : 0 ≤ S ^ 2 + 4 * x ^ 2 * S - 16 * x ^ 2 * y * z := by
    have : S ^ 2 + 4 * x ^ 2 * S - 16 * x ^ 2 * y * z =
        e * ((2 * x - e) * (8 * x * y - e * (e + 2 * x))) := by
      rw [h1, show z = x + y - e by rw [he]; ring]; ring
    rw [this]
    have he0 : 0 ≤ e := by linarith
    have hex : e ≤ x := by linarith
    have : e * (e + 2 * x) ≤ 8 * x * y := by nlinarith
    exact mul_nonneg he0 (mul_nonneg (by linarith) (by linarith))
  have h3 : 4 * x * (4 * ρ - x) * S ≤ S * S := by nlinarith
  exact le_of_mul_le_mul_right h3 hS0

/-- Lower bound for the area of a nonobtuse triangle whose smallest side is `x`, given a lower
bound for the circumradius. -/
lemma nonobtuse_radius_sorted {a b c m r u t : ℝ} (hm : 0 < m) (hma : m ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hno : c ^ 2 ≤ a ^ 2 + b ^ 2) (hr : 0 < r) (_ht : 0 ≤ t)
    (hS0 : 0 < heronSq (a ^ 2) (b ^ 2) (c ^ 2)) (hR : 4 * r * heron a b c ≤ a * b * c)
    (h1 : (4 * t) ^ 2 ≤ 4 * m ^ 2 * (4 * r ^ 2 - m ^ 2))
    (h2 : (4 * t) ^ 2 ≤ 4 * u * (4 * r ^ 2 - u))
    (h3 : (4 * t) ^ 2 ≤ 3 * u ^ 2) (hu : m ^ 2 ≤ u) : t ≤ heron a b c := by
  have ha : 0 < a := hm.trans_le hma
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  set S := heronSq (a ^ 2) (b ^ 2) (c ^ 2) with hS
  suffices (4 * t) ^ 2 ≤ S by
    have := Real.le_sqrt_of_sq_le this
    unfold heron; linarith
  have hab2 := pow_le_pow_left₀ ha.le hab 2
  have hbc2 := pow_le_pow_left₀ hb.le hbc 2
  have hma2 := pow_le_pow_left₀ hm.le hma 2
  by_cases hau : a ^ 2 ≤ u
  · have hρ : r ^ 2 * S ≤ a ^ 2 * b ^ 2 * c ^ 2 := by
      have := pow_le_pow_left₀ (by have := heron_nonneg a b c; positivity) hR 2
      rw [heron, mul_div_assoc', mul_assoc, mul_comm (4 : ℝ), mul_assoc, mul_div_assoc,
        mul_div_assoc] at this
      calc r ^ 2 * S = (r * √S) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS0.le]
        _ ≤ (a * b * c) ^ 2 := by convert this using 2; ring
        _ = _ := by ring
    have := nonobtuse_radius_aux hS (by positivity) hab2 hbc2 hno hS0 hρ
    -- `x (4r² - x)` is concave, so on `[m², u]` it is at least the smaller end value.
    refine le_trans ?_ this
    rcases eq_or_lt_of_le hu with h | h
    · have : a ^ 2 = m ^ 2 := le_antisymm (h ▸ hau) hma2
      rw [this]; exact h1
    · nlinarith [mul_nonneg (sub_nonneg.2 hma2) (sub_nonneg.2 hau)]
  · push Not at hau
    have := heronSq_mono (x₀ := u) (y₀ := u) (z₀ := u) hau.le (by linarith) (by linarith)
      (by nlinarith) (by nlinarith) hno (by nlinarith) (by nlinarith) (by nlinarith)
    refine h3.trans (le_trans (le_of_eq ?_) this)
    unfold heronSq; ring

/-- `nonobtuse_radius_sorted` without the ordering of the sides. -/
lemma nonobtuse_radius {a b c m r u t : ℝ} (h : NonobtuseLengths a b c) (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hr : 0 < r) (ht : 0 ≤ t)
    (hS0 : 0 < heronSq (a ^ 2) (b ^ 2) (c ^ 2)) (hR : 4 * r * heron a b c ≤ a * b * c)
    (h1 : (4 * t) ^ 2 ≤ 4 * m ^ 2 * (4 * r ^ 2 - m ^ 2))
    (h2 : (4 * t) ^ 2 ≤ 4 * u * (4 * r ^ 2 - u))
    (h3 : (4 * t) ^ 2 ≤ 3 * u ^ 2) (hu : m ^ 2 ≤ u) : t ≤ heron a b c := by
  have s1 : ∀ x y z : ℝ, heronSq x y z = heronSq y x z := fun x y z ↦ by unfold heronSq; ring
  have s2 : ∀ x y z : ℝ, heronSq x y z = heronSq x z y := fun x y z ↦ by unfold heronSq; ring
  have key : ∀ {a b c : ℝ}, NonobtuseLengths a b c → m ≤ a → m ≤ b → m ≤ c →
      0 < heronSq (a ^ 2) (b ^ 2) (c ^ 2) → 4 * r * heron a b c ≤ a * b * c → a ≤ b →
      t ≤ heron a b c := by
    intro a b c h ha hb hc hS0 hR hab
    rcases le_total b c with hbc | hbc
    · exact nonobtuse_radius_sorted hm ha hab hbc h.2.2 hr ht hS0 hR h1 h2 h3 hu
    rcases le_total a c with hac | hac
    · rw [heron_swap] at hR ⊢
      exact nonobtuse_radius_sorted hm ha hac hbc (by linarith [h.2.1]) hr ht (s2 _ _ _ ▸ hS0)
        (by linarith) h1 h2 h3 hu
    · rw [← heron_rotate] at hR ⊢
      exact nonobtuse_radius_sorted hm hc hac hab (by linarith [h.2.1]) hr ht
        (by rw [s1, s2]; exact hS0) (by linarith) h1 h2 h3 hu
  rcases le_total a b with hab | hab
  · exact key h ha hb hc hS0 hR hab
  · have e : heron a b c = heron b a c := by unfold heron; rw [s1]
    rw [e] at hR ⊢
    exact key ⟨by linarith [h.2.1], by linarith [h.1], by linarith [h.2.2]⟩ hb ha hc
      (s1 _ _ _ ▸ hS0) (by linarith) hab

/-- The trigonometric core of `quad_right`: `C, K` are cosines, `s₁, s₀` the sines. -/
lemma quad_aux {q n C K s₁ s₀ w : ℝ} (hq : 0 < q) (hn : 0 < n) (hC : 0 ≤ C) (hCK : C ≤ K)
    (p1 : 0 ≤ s₁) (p0 : 0 ≤ s₀) (e1 : s₁ ^ 2 = 1 - C ^ 2) (e0 : s₀ ^ 2 = 1 - K ^ 2)
    (ew : w ^ 2 = n ^ 2 - (q * C + n * K) ^ 2) : q + w ≤ q * s₁ + n * s₀ := by
  have hK0 : 0 ≤ K := hC.trans hCK
  have hCK2 := pow_le_pow_left₀ hC hCK 2
  have hs01 : s₀ ≤ s₁ := le_of_sq_le_sq (by linarith) p1
  have hs1 : s₁ ≤ 1 := le_of_sq_le_sq (by nlinarith) zero_le_one
  -- `W = - cos (θ₀ + θ₁)`; the claim is `w ≤ n W`.
  have hW : w ≤ n * (C * K + s₁ * s₀) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (C * K + s₁ * s₀) ^ 2 = 1 - (K * s₁ - C * s₀) ^ 2 := by
      have : (C * K + s₁ * s₀) ^ 2 + (K * s₁ - C * s₀) ^ 2 =
        (C ^ 2 + s₁ ^ 2) * (K ^ 2 + s₀ ^ 2) := by ring
      rw [e1, e0] at this; linarith
    have h6 : 0 ≤ K * s₁ - C * s₀ := sub_nonneg.2 (mul_le_mul hCK hs01 p0 hK0)
    have h7 : K * s₁ - C * s₀ ≤ K := by
      have := mul_le_mul_of_nonneg_left hs1 hK0
      linarith [mul_nonneg hC p0]
    have h8 : (n * (K * s₁ - C * s₀)) ^ 2 ≤ (q * C + n * K) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg hn.le h6) ?_ 2
      linarith [mul_le_mul_of_nonneg_left h7 hn.le, mul_nonneg hq.le hC]
    rw [ew, mul_pow, h5]
    linarith [mul_pow n (K * s₁ - C * s₀) 2]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : (q * s₁ + n * s₀) ^ 2 =
      q ^ 2 * s₁ ^ 2 + n ^ 2 * s₀ ^ 2 + 2 * q * n * (s₁ * s₀) := by ring
  have h2 : (q * s₁ + n * s₀) ^ 2 = q ^ 2 + w ^ 2 + 2 * q * (n * (C * K + s₁ * s₀)) := by
    rw [h1, e1, e0, ew]; ring
  rw [h2]
  linarith [mul_le_mul_of_nonneg_left hW (by linarith : 0 ≤ 2 * q), add_sq q w]

/-- An obtuse triangle with sides `x > a, b` and a nonobtuse one with sides `x, c, d` satisfying
the Delaunay condition have total area at least that obtained when the obtuse triangle is
made right-angled with the same `a, b, c, d`. -/
lemma quad_right {a b c d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hob : a ^ 2 + b ^ 2 ≤ x ^ 2) (_hno : x ^ 2 ≤ c ^ 2 + d ^ 2)
    (hS₁ : 0 ≤ heronSq (x ^ 2) (a ^ 2) (b ^ 2)) (hS₀ : 0 ≤ heronSq (x ^ 2) (c ^ 2) (d ^ 2))
    (hS : 0 ≤ heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2))
    (hdel : 0 ≤ (a ^ 2 + b ^ 2 - x ^ 2) / (2 * a * b) + (c ^ 2 + d ^ 2 - x ^ 2) / (2 * c * d)) :
    a * b / 2 + √(heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2)) / 4 ≤ heron x a b + heron x c d := by
  have hab : 0 < a * b := mul_pos ha hb
  have hcd : 0 < c * d := mul_pos hc hd
  obtain ⟨C, hC⟩ : ∃ C, C = (x ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (c ^ 2 + d ^ 2 - x ^ 2) / (2 * c * d) := ⟨_, rfl⟩
  have hC' : x ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * C := by rw [hC]; field_simp; ring
  have hK' : x ^ 2 = c ^ 2 + d ^ 2 + 2 * c * d * (-K) := by rw [hK]; field_simp; ring
  have hCn : 0 ≤ C := by rw [hC]; apply div_nonneg <;> nlinarith
  have hCK : C ≤ K := by
    have : (a ^ 2 + b ^ 2 - x ^ 2) / (2 * a * b) = -C := by rw [hC]; ring
    rw [this, ← hK] at hdel; linarith
  have hC1 := sq_le_one_of_heronSq ha hb hC' hS₁
  have hK1 := sq_le_one_of_heronSq hc hd hK' hS₀
  rw [heron_of_cos ha hb hC', heron_of_cos hc hd hK']
  rw [neg_sq] at hK1 ⊢
  have hD : c ^ 2 + d ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b * C + c * d * K) := by linarith
  have hSeq : heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2) =
      4 * ((c * d) ^ 2 - (a * b * C + c * d * K) ^ 2) := by
    have : heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2) =
        4 * (c * d) ^ 2 - (c ^ 2 + d ^ 2 - (a ^ 2 + b ^ 2)) ^ 2 := by unfold heronSq; ring
    rw [this, hD]; ring
  rw [hSeq] at hS ⊢
  rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have := quad_aux hab hcd hCn hCK (Real.sqrt_nonneg (1 - C ^ 2)) (Real.sqrt_nonneg (1 - K ^ 2))
    (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    (Real.sq_sqrt (by linarith : 0 ≤ (c * d) ^ 2 - (a * b * C + c * d * K) ^ 2))
  linarith

/-- Lower bound for `4γδ - (γ + δ - p)²` from a common lower bound `m` of `γ, δ`. -/
lemma heronSq_ge_of_min {γ δ p m : ℝ} (hγ : m ≤ γ) (hδ : m ≤ δ) (hm : 0 ≤ m) (hp : 2 * m ≤ p)
    (hD : p ≤ γ + δ) (h1 : γ ≤ δ + p) (h2 : δ ≤ γ + p) :
    4 * m * (p - m) ≤ heronSq p γ δ := by
  wlog h : δ ≤ γ generalizing γ δ
  · have := this hδ hγ (by linarith) h2 h1 (le_of_not_ge h)
    refine this.trans (le_of_eq ?_); unfold heronSq; ring
  obtain ⟨u, rfl⟩ : ∃ u, δ = m + u := ⟨δ - m, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, γ = p - m + v := ⟨γ - p + m, by ring⟩
  have hu : 0 ≤ u := by linarith
  have key : heronSq p (p - m + v) (m + u) - 4 * m * (p - m) =
      4 * m * v + 4 * u * (p - m) - (u - v) ^ 2 := by unfold heronSq; ring
  rcases le_total u v with huv | huv
  · have a1 : (v - u) ^ 2 ≤ 2 * m * (v - u) := by nlinarith
    nlinarith [mul_nonneg hu (by linarith : 0 ≤ p - m), mul_nonneg hm (hu.trans huv)]
  · have a1 : (u - v) ^ 2 ≤ (u - v) * (p - 2 * m) := by nlinarith
    have a2 : (u - v) * (p - 2 * m) ≤ 2 * u * (p - 2 * m) := by nlinarith
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ u + v), mul_nonneg hu (by linarith : 0 ≤ p - 2 * m)]

/-- An obtuse triangle with sides at least `1.618` and longest side at most `2.55`. -/
lemma obtuse_short_base {a b x : ℝ} (hx : 0 < x) (hx' : x ≤ 2.55) (ha : 1.618 ≤ a)
    (hb : 1.618 ≤ b) (ho : a ^ 2 + b ^ 2 ≤ x ^ 2) : 1.25 ≤ heron x a b := by
  have hX : x ^ 2 ≤ 6.5025 := by nlinarith
  have hA : 2.617924 ≤ a ^ 2 := by nlinarith
  have hB : 2.617924 ≤ b ^ 2 := by nlinarith
  have : 25 ≤ heronSq (x ^ 2) (a ^ 2) (b ^ 2) := by
    generalize x ^ 2 = X at *
    generalize a ^ 2 = A at *
    generalize b ^ 2 = B at *
    have key : heronSq X A B - heronSq 6.5025 2.617924 2.617924 =
        (6.5025 - X) * ((X - A - B) + (6.5025 - 2 * 2.617924)) +
        (A - 2.617924) * ((B + X - A) + 6.5025) + (B - 2.617924) * ((A + X - B) + 6.5025) := by
      unfold heronSq; ring
    have h1 := mul_nonneg (sub_nonneg.2 hX)
      (by linarith : 0 ≤ (X - A - B) + (6.5025 - 2 * 2.617924))
    have h2 := mul_nonneg (sub_nonneg.2 hA) (by linarith : 0 ≤ (B + X - A) + 6.5025)
    have h3 := mul_nonneg (sub_nonneg.2 hB) (by linarith : 0 ≤ (A + X - B) + 6.5025)
    have h4 : 25 ≤ heronSq 6.5025 2.617924 2.617924 := by unfold heronSq; norm_num
    linarith
  have : 5 ≤ √(heronSq (x ^ 2) (a ^ 2) (b ^ 2)) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact this)
  unfold heron; linarith

/-- The numerical core of Case 1: lower bound for the quadrilateral with `T₁` right-angled,
with given lower bounds for the four sides. -/
lemma quad_right_bound {a b c d a₀ b₀ c₀ d₀ τ : ℝ} (ha₀ : 1.618 ≤ a₀) (hb₀ : 1.618 ≤ b₀)
    (hc₀ : 1.618 ≤ c₀) (hd₀ : 1.618 ≤ d₀) (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (hD : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2) (n1 : c ^ 2 ≤ d ^ 2 + (a ^ 2 + b ^ 2))
    (n2 : d ^ 2 ≤ c ^ 2 + (a ^ 2 + b ^ 2))
    (h : (a₀ ^ 2 + b₀ ^ 2 ≤ c₀ ^ 2 + d₀ ^ 2 ∧ c₀ ^ 2 ≤ d₀ ^ 2 + (a₀ ^ 2 + b₀ ^ 2) ∧
        d₀ ^ 2 ≤ c₀ ^ 2 + (a₀ ^ 2 + b₀ ^ 2) ∧
        (4 * (τ - a₀ * b₀ / 2)) ^ 2 ≤ heronSq (a₀ ^ 2 + b₀ ^ 2) (c₀ ^ 2) (d₀ ^ 2)) ∨
      (4 * (τ - a₀ * b₀ / 2)) ^ 2 ≤ 4 * 1.618 ^ 2 * (a₀ ^ 2 + b₀ ^ 2 - 1.618 ^ 2)) :
    τ ≤ a * b / 2 + √(heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2)) / 4 := by
  have sq {u v : ℝ} (hu : 1.618 ≤ u) (h : u ≤ v) : u ^ 2 ≤ v ^ 2 :=
    pow_le_pow_left₀ (by linarith) h 2
  have hA := sq ha₀ ha; have hB := sq hb₀ hb; have hC := sq hc₀ hc; have hDD := sq hd₀ hd
  have hAB : a₀ * b₀ ≤ a * b := mul_le_mul ha hb (by linarith) (by linarith)
  have z {u : ℝ} (hu : 1.618 ≤ u) : (1.618 : ℝ) ^ 2 ≤ u ^ 2 := sq le_rfl hu
  have : (4 * (τ - a₀ * b₀ / 2)) ^ 2 ≤ heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2) := by
    rcases h with ⟨k1, k2, k3, h⟩ | h
    · exact h.trans (heronSq_mono (by linarith) hC hDD hD (by linarith) (by linarith)
        k1 (by linarith) (by linarith))
    · refine h.trans (le_trans ?_ (heronSq_ge_of_min (m := 1.618 ^ 2) ((z hc₀).trans hC)
        ((z hd₀).trans hDD) (by norm_num) (by linarith [z ha₀, z hb₀]) hD n1 n2))
      nlinarith
  have := Real.le_sqrt_of_sq_le this
  linarith

/-- Case 1 of Theorem 9.8: an obtuse triangle `(x; a, b)` attached to a nonobtuse triangle
`(x; c, d)`. The numbers `la, …, ld` indicate which outer edges are at least `1.72`. -/
lemma quad_bound {a b c d x la lb lc ld : ℝ} (ha : 1.618 ≤ a) (hb : 1.618 ≤ b) (hc : 1.618 ≤ c)
    (hd : 1.618 ≤ d) (hx : 2.288 ≤ x) (hob : a ^ 2 + b ^ 2 ≤ x ^ 2) (hno : NonobtuseLengths x c d)
    (hS₁ : 0 ≤ heronSq (x ^ 2) (a ^ 2) (b ^ 2)) (hS₀ : 0 ≤ heronSq (x ^ 2) (c ^ 2) (d ^ 2))
    (hdel : 0 ≤ (a ^ 2 + b ^ 2 - x ^ 2) / (2 * a * b) + (c ^ 2 + d ^ 2 - x ^ 2) / (2 * c * d))
    (hR : x * a * b ≤ 8 * heron x a b)
    (hla : (la = 1 ∧ 1.72 ≤ a) ∨ la = 0) (hlb : (lb = 1 ∧ 1.72 ≤ b) ∨ lb = 0)
    (hlc : (lc = 1 ∧ 1.72 ≤ c) ∨ lc = 0) (hld : (ld = 1 ∧ 1.72 ≤ d) ∨ ld = 0) :
    2 * 1.290365 + 0.053365 * (la + lb + lc + ld) ≤ heron x a b + heron x c d := by
  have z {u : ℝ} (hu : 1.618 ≤ u) : 2.617924 ≤ u ^ 2 := by nlinarith
  have hl : la + lb + lc + ld ≤ 4 := by
    rcases hla with ⟨rfl, -⟩ | rfl <;> rcases hlb with ⟨rfl, -⟩ | rfl <;>
      rcases hlc with ⟨rfl, -⟩ | rfl <;> rcases hld with ⟨rfl, -⟩ | rfl <;> norm_num
  have h1 := obtuse_k_k (by linarith) hob hR ha hb
  -- If a nonshared edge of the nonobtuse triangle is very long, its area alone suffices.
  have big {c d : ℝ} (hc : 1.618 ≤ c) (hd : 1.618 ≤ d) (hno : NonobtuseLengths x c d)
      (h : d ^ 2 + (a ^ 2 + b ^ 2) < c ^ 2) : 1.85 < heron x c d := by
    have hc' : 2.8022 ≤ c := by
      by_contra! hlt
      have := z hd; have := z ha; have := z hb
      nlinarith
    exact lt_heron hno hx hc' hd (by norm_num) (by norm_num) (by norm_num)
      (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)
  by_cases n1 : c ^ 2 ≤ d ^ 2 + (a ^ 2 + b ^ 2)
  swap; · have := big hc hd hno (not_le.1 n1); linarith
  by_cases n2 : d ^ 2 ≤ c ^ 2 + (a ^ 2 + b ^ 2)
  swap
  · have := big hd hc ⟨by linarith [hno.1], by linarith [hno.2.2], by linarith [hno.2.1]⟩
      (not_le.1 n2)
    rw [heron_swap] at this; linarith
  have hD : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 := hob.trans hno.1
  have hS := heronSq_ge_of_min (m := 2.617924) (z hc) (z hd) (by norm_num)
    (by linarith [z ha, z hb]) hD n1 n2
  have hS' : 0 ≤ heronSq (a ^ 2 + b ^ 2) (c ^ 2) (d ^ 2) := by
    refine le_trans ?_ hS; nlinarith [z ha, z hb]
  refine le_trans ?_ (quad_right (by linarith) (by linarith) (by linarith) (by linarith) hob hno.1
    hS₁ hS₀ hS' hdel)
  rcases hla with ⟨rfl, la⟩ | rfl <;> rcases hlb with ⟨rfl, lb⟩ | rfl <;>
    rcases hlc with ⟨rfl, lc⟩ | rfl <;> rcases hld with ⟨rfl, ld⟩ | rfl <;>
    refine quad_right_bound ?_ ?_ ?_ ?_ (by assumption) (by assumption) (by assumption)
      (by assumption) hD n1 n2 ?_ <;>
    first
      | (norm_num; done)
      | (left; unfold heronSq; norm_num)

end PentagonPacking
