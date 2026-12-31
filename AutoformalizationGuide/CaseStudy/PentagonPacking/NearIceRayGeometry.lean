/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IsoscelesContact
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRay
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonArea
public import AutoformalizationGuide.CaseStudy.PentagonPacking.TriangleBox

/-!
# The geometry of the neighbourhood of the ice-ray dimer

The conditions of `PTriangle.IsNearIceRay` which need no search.

* `exists_near`: the parameters `t` and `g` of `nearC` from the length and the direction of the
  shared edge.
* `gap_nonneg`: the gap `g` is not negative, because the pentagons do not overlap.
* `norm_sub_gammaB_le`, `norm_sub_gammaD_le`: the outer centres are within `1/3` of the curve `Γ`.
  This uses only the lengths of the edges. The largest distance is about `0.308`.

For the last item we move `C` away until its first coordinate has the largest value
(`dist_sq_gamma`). We bound the height of the triangle from below by a linear function of the
squares of the other two edges (`height_aux`). Then the bound for the squared distance from the
curve is linear in these squares, and it is enough to look at the four corners, where an inequality
in two variables remains (`corners_aux`).
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

/-! ### The centre of the shared pentagon -/

lemma nearC_center (t δ g : ℝ) : (nearC t δ g).center = 1 + cexp (δ * I) * (kappa + t * I) + g := by
  rw [nearC, contactCenter, contactDir, add_sub_cancel_left, add_sub_cancel_left]

lemma nearC_re (t δ g : ℝ) : (nearC t δ g).center.re =
    1 + g + kappa * Real.cos δ - t * Real.sin δ := by
  rw [nearC_center]
  simp only [add_re, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, ofReal_re, ofReal_im,
    add_im, mul_im, I_re, I_im]
  ring

lemma nearC_im (t δ g : ℝ) : (nearC t δ g).center.im =
    kappa * Real.sin δ + t * Real.cos δ := by
  rw [nearC_center]
  simp only [add_re, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_im, ofReal_re, ofReal_im,
    add_im, mul_im, I_re, I_im]
  ring

/-- `t` and `g` are determined by the length and the direction of the edge. -/
lemma exists_near {d p δ : ℝ} (hd : 1.72 ≤ d) (hd' : d ≤ 1.85395) (hδ : |δ| ≤ 1 / 20)
    (h : |d * p + kappa * δ| ≤ 0.0796) :
    ∃ t g : ℝ, |t| ≤ nearShift ∧ -1 / 2 ≤ g ∧ g ≤ nearRadius ∧
      d * unitAt (-p) = (nearC t δ g).center := by
  have hk := kappa_bounds
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hc := Real.one_sub_sq_div_two_le_cos (x := δ)
  have hc1 := Real.cos_le_one δ
  have hc0 : 0.99875 ≤ Real.cos δ := by nlinarith
  have hp : |p| ≤ 0.0699 := by rw [abs_le]; constructor <;> nlinarith
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hcp := Real.one_sub_sq_div_two_le_cos (x := p)
  have hcp1 := Real.cos_le_one p
  have hcp0 : 0.997 ≤ Real.cos p := by nlinarith
  have hsin {x : ℝ} {c : ℝ} (hx : |x| ≤ c) (hc : c ≤ 0.1) : |Real.sin x - x| ≤ c ^ 3 / 5 := by
    have b := Real.sin_bound (hx.trans (by linarith))
    have c0 := (abs_nonneg x).trans hx
    have b2 : |x| ^ 5 ≤ c ^ 3 * 0.01 := by
      calc |x| ^ 5 ≤ c ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hx 5
        _ = c ^ 3 * c ^ 2 := by ring
        _ ≤ c ^ 3 * 0.01 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have b3 : |x ^ 3| ≤ c ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 3
    have b1 := abs_le.1 b
    have b4 := abs_le.1 b3
    have : 0 ≤ c ^ 3 := by positivity
    rw [abs_le]; constructor <;> linarith
  have s1 := abs_le.1 (hsin hδ (by norm_num))
  have s2 := abs_le.1 (hsin hp (by norm_num))
  obtain ⟨S, hS⟩ : ∃ S, S = d * Real.sin p + kappa * Real.sin δ := ⟨_, rfl⟩
  have hS' : |S| ≤ 0.0798 := by
    rw [hS, abs_le]; constructor <;> nlinarith
  have hcδ : 0 < Real.cos δ := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = -S / Real.cos δ := ⟨_, rfl⟩
  have ht1 : t * Real.cos δ = -S := by rw [ht]; field_simp
  have ht2 : |t| ≤ 2 / 25 := by
    rw [ht, abs_div, abs_neg, abs_of_pos hcδ, div_le_iff₀ hcδ]; linarith
  have hts : |t * Real.sin δ| ≤ 0.004 := by
    rw [abs_mul]
    have : |Real.sin δ| ≤ 1 / 20 := Real.abs_sin_le_abs.trans hδ
    exact (mul_le_mul ht2 this (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨r1, r2⟩ := abs_le.1 hts
  refine ⟨t, d * Real.cos p - 1 - kappa * Real.cos δ + t * Real.sin δ, ht2, ?_, ?_, ?_⟩
  · nlinarith
  · rw [nearRadius]; nlinarith
  · apply Complex.ext
    · rw [nearC_re, unitAt, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]; ring
    · rw [nearC_im, unitAt, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, ht1, hS]; ring

/-- Two pentagons which do not overlap have a gap which is not negative. Otherwise the point `1 + g`
is in the interior of the first pentagon and on an edge of the second one. -/
theorem gap_nonneg {t δ g : ℝ} (ht : |t| ≤ nearShift) (hg : -1 / 2 ≤ g)
    (h : NonOverlap (Placed.mk 0 1) (nearC t δ g)) : 0 ≤ g := by
  by_contra! hg0
  have hσ := sigma_pos
  have hσ' : 0.08 < sigma := by
    have h1 := sigma_sq
    have h2 := kappa_bounds
    nlinarith
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  rw [nearShift] at t1 t2
  have h1 : (1 + g : ℂ) ∈ interior (Placed.mk 0 1).toSet := by
    refine (Placed.mk 0 1).convex_toSet.openSegment_interior_closure_subset_interior
      (Placed.mk 0 1).center_mem_interior (subset_closure ((Placed.mk 0 1).vert_mem 0)) ?_
    refine ⟨-g, 1 + g, by linarith, by linarith, by ring, ?_⟩
    simp [Placed.vert, stdVertex]
  have h2 : (1 + g : ℂ) ∈ (nearC t δ g).toSet := by
    refine (nearC t δ g).convex_toSet.segment_subset ((nearC t δ g).vert_mem 2)
      ((nearC t δ g).vert_mem 3) ?_
    refine ⟨(sigma - t) / (2 * sigma), (sigma + t) / (2 * sigma), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
    · field_simp; ring
    · have e2 : stdVertex 2 = -(kappa : ℂ) + sigma * I := by
        have := stdVertex_add 0 2
        rw [zero_add] at this
        rw [this, show ((2 : Fin 5) : ℕ) = 2 from rfl, zeta_sq]; simp [stdVertex]
      have e3 : stdVertex 3 = -(kappa : ℂ) - sigma * I := by
        have := stdVertex_add 0 3
        rw [zero_add] at this
        rw [this, show ((3 : Fin 5) : ℕ) = 3 from rfl, zeta_cube]; simp [stdVertex]
      have hσc : (sigma : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      rw [Placed.vert, Placed.vert, nearC_center, e2, e3]
      simp only [nearC, Circle.coe_exp, real_smul]
      push_cast
      field_simp
      ring
  have h3 : (1 + g : ℂ) ∈ closure (interior (nearC t δ g).toSet) := by
    rw [(nearC t δ g).convex_toSet.closure_interior_eq_closure_of_nonempty_interior
      ⟨_, (nearC t δ g).center_mem_interior⟩]
    exact subset_closure h2
  obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 h3 _ isOpen_interior h1
  exact Set.disjoint_left.1 h z1 z2

/-! ### The distance of the outer centre from the curve -/

/-- A linear function on a square is not positive if it is not positive at the corners. -/
lemma bilin_nonpos {A B C D p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ D) (hq' : q ≤ D)
    (h0 : A ≤ 0) (h1 : A + B * D ≤ 0) (h2 : A + C * D ≤ 0) (h3 : A + B * D + C * D ≤ 0) :
    A + B * p + C * q ≤ 0 := by
  rcases le_total B 0 with hB | hB <;> rcases le_total C 0 with hC | hC
  · linarith [mul_nonneg (neg_nonneg.2 hB) hp, mul_nonneg (neg_nonneg.2 hC) hq]
  · linarith [mul_nonneg (neg_nonneg.2 hB) hp, mul_le_mul_of_nonneg_left hq' hC]
  · linarith [mul_le_mul_of_nonneg_left hp' hB, mul_nonneg (neg_nonneg.2 hC) hq]
  · linarith [mul_le_mul_of_nonneg_left hp' hB, mul_le_mul_of_nonneg_left hq' hC]

/-- A linear lower bound for `W`, twice the area of a triangle. The squares of its edges are `L`,
`p + 4κ²` and `q + 4κ²`. -/
lemma height_aux {p q L W : ℝ} (L1 : 3.47263 ≤ L) (L2 : L ≤ 3.4872024) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (p1 : p ≤ L - 2.618033) (q1 : q ≤ L - 2.618033) (hW : 0 ≤ W)
    (hW2 : W ^ 2 = (p + 2.618033) * L - ((p - q + L) / 2) ^ 2) :
    0.827 + 0.31 * (p + q + 5.236066) ≤ W := by
  refine (abs_le_of_sq_le_sq' ?_ hW).2
  rw [hW2]
  linarith [mul_nonneg p0 (sub_nonneg.2 p1), mul_nonneg q0 (sub_nonneg.2 q1), mul_nonneg p0 q0,
    mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 q1), mul_nonneg p0 (sub_nonneg.2 L1),
    mul_nonneg q0 (sub_nonneg.2 L1), mul_nonneg (sub_nonneg.2 L1) (sub_nonneg.2 L2)]

/-- A weaker bound for more values of `L`. -/
lemma height_aux' {p q L W : ℝ} (L1 : 3.24 ≤ L) (L2 : L ≤ 3.4872024) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (p1 : p ≤ L - 2.618033) (q1 : q ≤ L - 2.618033) (hW : 0 ≤ W)
    (hW2 : W ^ 2 = (p + 2.618033) * L - ((p - q + L) / 2) ^ 2) : 2.3 ≤ W := by
  refine (abs_le_of_sq_le_sq' ?_ hW).2
  rw [hW2]
  linarith [mul_nonneg p0 (sub_nonneg.2 p1), mul_nonneg q0 (sub_nonneg.2 q1), mul_nonneg p0 q0,
    mul_nonneg p0 (sub_nonneg.2 L1), mul_nonneg q0 (sub_nonneg.2 L1),
    mul_nonneg (sub_nonneg.2 L1) (sub_nonneg.2 L2)]

/-- The inequality at the four corners. Here `u` and `w` are the dot product and the cross product
of `(1.8635, s)` with the point on the curve. -/
lemma corners_aux {s t L u w : ℝ} (ht : |t| ≤ 0.08) (hst : |s - t| ≤ 0.0407)
    (hL : L = 1.8635 ^ 2 + s ^ 2)
    (hu : u = 1.8635 * (0.963525 - 0.587785 * t) + s * (1.426585 + 0.809017 * t))
    (hw : w = 1.8635 * (1.426585 + 0.809017 * t) - s * (0.963525 - 0.587785 * t)) :
    let A := L * 2.618033 - L * u - 2 * (0.827 + 0.31 * 5.236066) * w +
        L * ((0.963525 - 0.587785 * t) ^ 2 + (1.426585 + 0.809017 * t) ^ 2 - 0.3333 ^ 2)
    let B := L - u - 0.62 * w
    let C := u - 0.62 * w
    let D := L - 2.618033
    A ≤ 0 ∧ A + B * D ≤ 0 ∧ A + C * D ≤ 0 ∧ A + B * D + C * D ≤ 0 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨e1, e2⟩ := abs_le.1 hst
  have hs : |s| ≤ 0.1207 := by rw [abs_le]; constructor <;> linarith
  -- the terms of degree at least `3` are small
  have m1 := abs_le.1 (show |s ^ 3| ≤ 0.0018 by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hs 3).trans (by norm_num))
  have m2 := abs_le.1 (show |s ^ 2 * t| ≤ 0.0012 by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2) ht (abs_nonneg _) (by norm_num)).trans
      (by norm_num))
  have m3 := abs_le.1 (show |s ^ 3 * t| ≤ 0.00015 by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 3) ht (abs_nonneg _) (by norm_num)).trans
      (by norm_num))
  have m4 := abs_le.1 (show |s ^ 4| ≤ 0.0003 by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hs 4).trans (by norm_num))
  have m5 := abs_le.1 (show |s ^ 2 * t ^ 2| ≤ 0.0001 by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2) (pow_le_pow_left₀ (abs_nonneg _) ht 2)
      (by positivity) (by norm_num)).trans (by norm_num))
  -- the products of the bounds for `t` and `s - t`
  have n1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)
  have n2 := mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 e2)
  have n3 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 e1)
  have n4 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 e2)
  have n5 := mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 e1)
  have n6 := mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 e2)
  intro A B C D
  simp only [A, B, C, D, hu, hw, hL]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The outer centre `(x, y)` is close to the curve, if `C` has its centre at `(1.8635, s)`. -/
lemma dist_sq_gamma_aux {x y s t : ℝ} (ht : |t| ≤ 0.08) (hst : |s - t| ≤ 0.0407)
    (h1 : 2.618033 ≤ x ^ 2 + y ^ 2) (h2 : 2.618033 ≤ (x - 1.8635) ^ 2 + (y - s) ^ 2)
    (h3 : x ^ 2 + y ^ 2 ≤ 1.8635 ^ 2 + s ^ 2)
    (h4 : (x - 1.8635) ^ 2 + (y - s) ^ 2 ≤ 1.8635 ^ 2 + s ^ 2) (hW : 0 < 1.8635 * y - s * x) :
    (x - (0.963525 - 0.587785 * t)) ^ 2 + (y - (1.426585 + 0.809017 * t)) ^ 2 ≤ 0.3333 ^ 2 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨e1, e2⟩ := abs_le.1 hst
  obtain ⟨p, hp⟩ : ∃ p, p = x ^ 2 + y ^ 2 - 2.618033 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (x - 1.8635) ^ 2 + (y - s) ^ 2 - 2.618033 := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W, W = 1.8635 * y - s * x := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 1.8635 ^ 2 + s ^ 2 := ⟨_, rfl⟩
  have hs2 : s ^ 2 ≤ 0.01457 := by nlinarith
  have hs2' := sq_nonneg s
  have L1 : 3.47263 ≤ L := by linarith
  have L2 : L ≤ 3.4872024 := by linarith
  have p0 : 0 ≤ p := by linarith
  have q0 : 0 ≤ q := by linarith
  have p1 : p ≤ L - 2.618033 := by linarith
  have q1 : q ≤ L - 2.618033 := by linarith
  have hW2 : W ^ 2 = (p + 2.618033) * L - ((p - q + L) / 2) ^ 2 := by
    rw [eW, hp, hq, hL]; ring
  have hWl := height_aux L1 L2 p0 q0 p1 q1 (by rw [eW]; exact hW.le) hW2
  obtain ⟨u, hu⟩ : ∃ u, u = 1.8635 * (0.963525 - 0.587785 * t) + s * (1.426585 + 0.809017 * t) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1.8635 * (1.426585 + 0.809017 * t) - s * (0.963525 - 0.587785 * t) :=
    ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; nlinarith
  have key : L * ((x - (0.963525 - 0.587785 * t)) ^ 2 + (y - (1.426585 + 0.809017 * t)) ^ 2) =
      L * (p + 2.618033) - (p - q + L) * u - 2 * W * w +
        L * ((0.963525 - 0.587785 * t) ^ 2 + (1.426585 + 0.809017 * t) ^ 2) := by
    rw [hu, hw, eW, hp, hq, hL]; ring
  have h5 := mul_le_mul_of_nonneg_right hWl hw0
  obtain ⟨c0, c1, c2, c3⟩ := corners_aux ht hst hL hu hw
  have h6 := bilin_nonpos p0 q0 p1 q1 c0 c1 c2 c3
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < L)
  linarith

/-- The same for the exact position `(v, s)` of `C`. If `C` moves away to `(1.8635, s)`, then the
assumptions become weaker. -/
lemma dist_sq_gamma {x y s t v : ℝ} (ht : |t| ≤ 0.08) (hst : |s - t| ≤ 0.0407)
    (hv : 1.8 ≤ v) (hv' : v ≤ 1.8635)
    (h1 : 2.618033 ≤ x ^ 2 + y ^ 2) (h2 : 2.618033 ≤ (x - v) ^ 2 + (y - s) ^ 2)
    (h3 : x ^ 2 + y ^ 2 ≤ v ^ 2 + s ^ 2) (h4 : (x - v) ^ 2 + (y - s) ^ 2 ≤ v ^ 2 + s ^ 2)
    (hW : 0 < v * y - s * x) :
    (x - (0.963525 - 0.587785 * t)) ^ 2 + (y - (1.426585 + 0.809017 * t)) ^ 2 ≤ 0.3333 ^ 2 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨e1, e2⟩ := abs_le.1 hst
  have hs : |s| ≤ 0.1207 := by rw [abs_le]; constructor <;> linarith
  have hs2 : s ^ 2 ≤ 0.01457 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans (by norm_num)
  have hv2 : v ^ 2 ≤ 1.8635 ^ 2 := pow_le_pow_left₀ (by linarith) hv' 2
  have hv3 : 1.8 ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by norm_num) hv 2
  have hy : |y| ≤ 1.868 := abs_le_of_sq_le_sq (by linarith [sq_nonneg x]) (by norm_num)
  have hx : |x| ≤ 1.868 := abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) (by norm_num)
  have hys := abs_le.1 (show |y * s| ≤ 0.226 by
    rw [abs_mul]; exact (mul_le_mul hy hs (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hsx := abs_le.1 (show |s * x| ≤ 0.226 by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul hx hs (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hx0 : 0 ≤ x := by
    by_contra! h
    have := mul_nonneg (neg_nonneg.2 h.le) (by linarith : 0 ≤ v)
    linarith
  -- the height is large, so `x` is not close to `v`
  have hW2 : 2.3 ≤ v * y - s * x :=
    height_aux' (p := x ^ 2 + y ^ 2 - 2.618033) (q := (x - v) ^ 2 + (y - s) ^ 2 - 2.618033)
      (L := v ^ 2 + s ^ 2) (by linarith [sq_nonneg s]) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hW.le (by ring)
  have hy1 : 1.1 ≤ y := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h.le (by linarith : 0 ≤ v)
    linarith
  have hy2 : 1.1 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy1 2
  have hx1 : x ≤ 1.6 := (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
  have g1 := mul_nonneg (sub_nonneg.2 hv') (by linarith : 0 ≤ 1.8635 + v - 2 * x)
  have g2 := mul_nonneg (sub_nonneg.2 hv') hx0
  have g3 := mul_nonneg (sub_nonneg.2 hv') (by linarith : 0 ≤ y)
  exact dist_sq_gamma_aux ht hst h1 (by linarith) (by linarith) (by linarith) (by linarith)

/-- The numbers in the coordinates of the curve. -/
lemma gamma_bounds : |2 * kappa ^ 2 - sigma ^ 2 - 0.963525| ≤ 0.000005 ∧
    |3 * kappa * sigma - 1.426585| ≤ 0.000005 ∧ |sigma - 0.587785| ≤ 0.000005 ∧
    |kappa - 0.809017| ≤ 0.000005 ∧ 2.618033 ≤ (2 * kappa) ^ 2 := by
  have h5 := sqrt5_bounds
  have hk := kappa_eq
  have hq := four_kappa_sq
  have hs := sigma_sq
  have h0 := sigma_pos
  have k1 : 0.80901697 < kappa := by rw [hk]; linarith
  have k2 : kappa < 0.80901701 := by rw [hk]; linarith
  have s1 : 0.587785 < sigma := lt_of_pow_lt_pow_left₀ 2 h0.le (by linarith)
  have s2 : sigma < 0.5877853 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have m1 := mul_lt_mul k1 s1.le (by norm_num) (by linarith)
  have m2 := mul_lt_mul k2 s2.le h0 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, by linarith⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- The outer centre `b` is close to the curve `Γ`. Here `v` is the centre of the pentagon `C`. This
uses only the lengths of the edges. -/
theorem norm_sub_gammaB_le {t δ g : ℝ} {b v : ℂ} (hv : v = (nearC t δ g).center)
    (ht : |t| ≤ nearShift) (hδ : |δ| ≤ nearRadius) (hg : 0 ≤ g) (hg' : g ≤ nearRadius)
    (h1 : 2 * kappa ≤ ‖b‖) (h2 : 2 * kappa ≤ ‖b - v‖) (h3 : ‖b‖ ≤ ‖v‖) (h4 : ‖b - v‖ ≤ ‖v‖)
    (h : 0 < cross 0 v b) : ‖b - gammaB t‖ ≤ 1 / 3 := by
  obtain ⟨g1, g2, g3, g4, hk2⟩ := gamma_bounds
  have hk0 := kappa_pos
  have hk := kappa_bounds
  rw [nearShift] at ht
  rw [nearRadius] at hδ hg'
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have c1 := Real.one_sub_sq_div_two_le_cos (x := δ)
  have c2 := Real.cos_le_one δ
  have d2 : δ ^ 2 ≤ 0.0025 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hδ 2).trans (by norm_num)
  have s1 : |Real.sin δ| ≤ 1 / 20 := Real.abs_sin_le_abs.trans hδ
  have s2 := abs_le.1 (show |t * Real.sin δ| ≤ 0.004 by
    rw [abs_mul]; exact (mul_le_mul ht s1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have s3 := abs_le.1 (show |kappa * Real.sin δ| ≤ 0.04051 by
    rw [abs_mul, abs_of_pos hk0]
    exact (mul_le_mul hk.2.le s1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have s4 := abs_le.1 (show |t * (Real.cos δ - 1)| ≤ 0.0001 by
    rw [abs_mul]
    exact (mul_le_mul ht (show |Real.cos δ - 1| ≤ 0.00125 by
      rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have s5 := mul_le_mul hk.1.le (show 0.99875 ≤ Real.cos δ by linarith) (by norm_num) hk0.le
  have s6 := mul_le_mul_of_nonneg_left c2 hk0.le
  have vr : v.re = 1 + g + kappa * Real.cos δ - t * Real.sin δ := by rw [hv, nearC_re]
  have vi : v.im = kappa * Real.sin δ + t * Real.cos δ := by rw [hv, nearC_im]
  have sq {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) : z.re ^ 2 + z.im ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by
    rw [← sq_norm_eq, ← sq_norm_eq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have sq' {z : ℂ} (h : 2 * kappa ≤ ‖z‖) : 2.618033 ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [← sq_norm_eq]; exact hk2.trans (pow_le_pow_left₀ (by linarith) h 2)
  have key := dist_sq_gamma (x := b.re) (y := b.im) (s := v.im) (t := t) (v := v.re)
    (ht.trans (by norm_num)) (by rw [vi, abs_le]; constructor <;> linarith) (by linarith)
    (by linarith) (sq' h1) (by simpa using sq' h2) (sq h3) (by simpa using sq h4)
    (by simpa [cross] using h)
  -- the numbers in `key` are approximations of the coordinates of `gammaB t`
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟨0.963525 - 0.587785 * t, 1.426585 + 0.809017 * t⟩ := ⟨_, rfl⟩
  have k1 : ‖b - c‖ ≤ 0.3333 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [sq_norm_eq, hc]; exact key
  have small {r x y : ℝ} (hr : |r - x| ≤ 0.000005) (hy : |y| ≤ 2 / 25) :
      |(r - x) * y| ≤ 0.000001 := by
    rw [abs_mul]; exact (mul_le_mul hr hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have k2 : ‖c - gammaB t‖ ≤ 0.00003 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a1 := abs_le.1 (small g3 ht)
    have a2 := abs_le.1 (small g4 ht)
    have a3 := abs_le.1 g1
    have a4 := abs_le.1 g2
    have b1 : |(c - gammaB t).re| ≤ 0.00001 := by
      rw [hc, sub_re, gammaB, abs_le]; constructor <;> dsimp only <;> linarith
    have b2 : |(c - gammaB t).im| ≤ 0.00001 := by
      rw [hc, sub_im, gammaB, abs_le]; constructor <;> dsimp only <;> linarith
    linarith
  calc ‖b - gammaB t‖ = ‖(b - c) + (c - gammaB t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ 0.3333 + 0.00003 := (norm_add_le _ _).trans (add_le_add k1 k2)
    _ ≤ 1 / 3 := by norm_num

/-! ### Reflection -/

lemma conj_nearC (t δ g : ℝ) :
    (starRingEnd ℂ) (nearC t δ g).center = (nearC (-t) (-δ) g).center := by
  apply Complex.ext
  · rw [conj_re, nearC_re, nearC_re, Real.cos_neg, Real.sin_neg]; ring
  · rw [conj_im, nearC_im, nearC_im, Real.cos_neg, Real.sin_neg]; ring

lemma conj_gammaD (t : ℝ) : (starRingEnd ℂ) (gammaD t) = gammaB (-t) := by
  apply Complex.ext
  · rw [conj_re, gammaD, gammaB]; ring
  · rw [conj_im, gammaD, gammaB]; ring

lemma mirror_nearC (t δ g : ℝ) : (nearC t δ g).mirror = nearC (-t) (-δ) g :=
  Placed.ext (conj_nearC t δ g) (by simp [Placed.mirror, nearC, Circle.exp_neg])

lemma mirror_nearB (b : ℂ) (ω : ℝ) :
    (nearB b ω).mirror = nearB ((starRingEnd ℂ) b) (-ω) := by
  refine Placed.ext rfl ?_
  have : halfTurn⁻¹ = halfTurn := by
    ext; rw [Circle.coe_inv]; norm_num [halfTurn]
  simp only [Placed.mirror, nearB, mul_inv, Circle.exp_neg, this]

/-- `norm_sub_gammaB_le` for the triangle on the other side, by reflection. -/
theorem norm_sub_gammaD_le {t δ g : ℝ} {b v : ℂ} (hv : v = (nearC t δ g).center)
    (ht : |t| ≤ nearShift) (hδ : |δ| ≤ nearRadius) (hg : 0 ≤ g) (hg' : g ≤ nearRadius)
    (h1 : 2 * kappa ≤ ‖b‖) (h2 : 2 * kappa ≤ ‖b - v‖) (h3 : ‖b‖ ≤ ‖v‖) (h4 : ‖b - v‖ ≤ ‖v‖)
    (h : 0 < cross 0 b v) : ‖b - gammaD t‖ ≤ 1 / 3 := by
  have key := norm_sub_gammaB_le (b := (starRingEnd ℂ) b) (v := (starRingEnd ℂ) v)
    (by rw [hv, conj_nearC]) (by rwa [abs_neg]) (by rwa [abs_neg])
    hg hg' (by rwa [Complex.norm_conj]) (by rwa [← map_sub, Complex.norm_conj])
    (by rwa [Complex.norm_conj, Complex.norm_conj])
    (by rwa [← map_sub, Complex.norm_conj, Complex.norm_conj]) (by
      simp only [cross, zero_re, zero_im, conj_re, conj_im] at h ⊢; linarith)
  rwa [← conj_gammaD, ← map_sub, Complex.norm_conj] at key

end PentagonPacking
