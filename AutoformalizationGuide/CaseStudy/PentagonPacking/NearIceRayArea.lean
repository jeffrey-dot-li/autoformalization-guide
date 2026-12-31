/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRayEstimate

/-!
# The area near the ice-ray

The inequalities for the two triangles of a pair close to the ice-ray dimer.

* `exists_lineAngle_le`: two pentagons which do not overlap are separated by a line along an edge,
  also if they do not touch.
* `exists_lineA`, `exists_lineC`: close to the ice-ray only one of the five directions is possible.
* `gammaAreaB_add_le`, `gammaAreaD_add_le`: the main inequalities.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle Filter Topology

/-! ### The separating lines -/

/-- Two pentagons which do not overlap are separated by a line along an edge of one of them. This is
`exists_line` without contact: we move `B` towards the other pentagon until they touch. -/
lemma exists_lineAngle_le {z b : ℂ} {a w : ℝ} (h : NonOverlap (atAngle z a) (atAngle b w)) :
    ∃ o k, kappa + support (w - a) ≤ dot (unitAt (lineAngle o k a w)) (b - z) := by
  have hcl : IsClosed {s : ℝ | NonOverlap ⟨z, Circle.exp a⟩ ⟨z + s * (b - z), Circle.exp w⟩} :=
    isClosed_nonOverlap (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨s, ⟨⟨hs0, hs1⟩, hs⟩, hmin⟩ := (isCompact_Icc.inter_right hcl).exists_isLeast
    (s := Set.Icc 0 1 ∩ _) ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [atAngle] using h⟩
  have hpos : 0 < s := by
    refine lt_of_le_of_ne hs0 fun h0 ↦ ?_
    have := Placed.two_kappa_le_dist hs
    simp only [← h0, ofReal_zero, zero_mul, add_zero, dist_self] at this
    linarith [kappa_pos]
  have ht : Touch (atAngle z a) (atAngle (z + s * (b - z)) w) := by
    by_contra hT
    have ev := eventually_not_touch (X := ℝ) (x := s) (c := fun _ ↦ z)
      (r := fun _ ↦ Circle.exp a) (c' := fun s ↦ z + s * (b - z)) (r' := fun _ ↦ Circle.exp w)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hT
    obtain ⟨u, hu, hu', hu0⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Iio s))).and
      (Ioo_mem_nhdsLT hpos)).exists
    exact (hmin ⟨⟨hu'.le, hu0.le.trans hs1⟩, nonOverlap_of_not_touch hu⟩).not_gt hu0
  obtain ⟨o, k, e⟩ := exists_line hs ht
  refine ⟨o, k, ?_⟩
  rw [add_sub_cancel_left, dot_smul] at e
  rw [← e]
  have h1 : 0 < kappa + support (w - a) := by linarith [kappa_pos, kappa_le_support (w - a)]
  rw [← e] at h1
  have h2 := (mul_pos_iff_of_pos_left hpos).1 h1
  nlinarith

/-- The angles of the normals of the edges of `Placed.mk 0 1`. -/
noncomputable def edgeAngle (j : Fin 5) : ℝ := Real.pi / 5 + 2 * Real.pi * (j : ℕ) / 5

lemma cos_sin_edgeAngle :
    (Real.cos (edgeAngle 0) = kappa ∧ Real.sin (edgeAngle 0) = sigma) ∧
    (Real.cos (edgeAngle 1) = 1 / 2 - kappa ∧ Real.sin (edgeAngle 1) = 2 * kappa * sigma) ∧
    (Real.cos (edgeAngle 2) = -1 ∧ Real.sin (edgeAngle 2) = 0) ∧
    (Real.cos (edgeAngle 3) = 1 / 2 - kappa ∧ Real.sin (edgeAngle 3) = -(2 * kappa * sigma)) ∧
    (Real.cos (edgeAngle 4) = kappa ∧ Real.sin (edgeAngle 4) = -sigma) := by
  have e0 : edgeAngle 0 = Real.pi / 5 := by simp [edgeAngle]
  have e1 : edgeAngle 1 = 3 * Real.pi / 5 := by
    rw [edgeAngle, show ((1 : Fin 5) : ℕ) = 1 from rfl]; push_cast; ring
  have e2 : edgeAngle 2 = Real.pi := by
    rw [edgeAngle, show ((2 : Fin 5) : ℕ) = 2 from rfl]; push_cast; ring
  have e3 : edgeAngle 3 = 2 * Real.pi - 3 * Real.pi / 5 := by
    rw [edgeAngle, show ((3 : Fin 5) : ℕ) = 3 from rfl]; push_cast; ring
  have e4 : edgeAngle 4 = 2 * Real.pi - Real.pi / 5 := by
    rw [edgeAngle, show ((4 : Fin 5) : ℕ) = 4 from rfl]; push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub, cos_three_pi_div_five, sin_three_pi_div_five, Real.cos_pi, Real.sin_pi]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

lemma gapOf_le_support (x : ℝ) : gapOf x ≤ kappa + support (Real.pi + x) := by
  have h2 := cos_le_support (Real.pi + x) 2
  have h3 := cos_le_support (Real.pi + x) 3
  rw [cos_eq_of_add (y := x - Real.pi / 5) 1 (by push_cast; ring), Real.cos_sub] at h2
  rw [cos_eq_of_add (y := x + Real.pi / 5) 1 (by push_cast; ring), Real.cos_add] at h3
  change _ * kappa + _ * sigma ≤ _ at h2
  change _ * kappa - _ * sigma ≤ _ at h3
  rw [gapOf]
  rcases abs_cases (Real.sin x) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

lemma nearB_eq (b : ℂ) (ω : ℝ) : nearB b ω = atAngle b (Real.pi + ω) := by
  have h : halfTurn = Circle.exp Real.pi := by ext; simp [halfTurn]
  rw [nearB, atAngle, Circle.exp_add, h]

/-- The line between the outer pentagon and a pentagon with rotation `δ`: its normal is close to one
of the five angles. -/
lemma exists_edgeAngle {z b : ℂ} {δ ω : ℝ} (h : NonOverlap (atAngle z δ) (nearB b ω)) :
    ∃ j x, (x = δ ∨ x = ω) ∧ gapOf (ω - δ) ≤ dot (unitAt (edgeAngle j + x)) (b - z) := by
  rw [nearB_eq] at h
  obtain ⟨o, k, hk⟩ := exists_lineAngle_le h
  rw [show Real.pi + ω - δ = Real.pi + (ω - δ) by ring] at hk
  replace hk := (gapOf_le_support _).trans hk
  cases o with
  | true =>
    refine ⟨k, δ, .inl rfl, ?_⟩
    rwa [lineAngle_true, show δ + 2 * Real.pi * (k : ℕ) / 5 + Real.pi / 5 = edgeAngle k + δ by
      rw [edgeAngle]; ring] at hk
  | false =>
    obtain ⟨j, q, hj⟩ := exists_fin_five ((k : ℕ) + 2)
    refine ⟨j, ω, .inr rfl, ?_⟩
    have hj' : ((k : ℕ) : ℝ) + 2 = (j : ℕ) + 5 * q := by exact_mod_cast hj
    have e : lineAngle false k δ (Real.pi + ω) = edgeAngle j + ω + q * (2 * Real.pi) := by
      rw [lineAngle_false, edgeAngle]; linear_combination 2 * Real.pi / 5 * hj'
    rwa [dot_unitAt, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      ← dot_unitAt] at hk

lemma dot_unitAt_add (φ x : ℝ) (v : ℂ) : dot (unitAt (φ + x)) v =
    Real.cos x * (Real.cos φ * v.re + Real.sin φ * v.im) +
      Real.sin x * (Real.cos φ * v.im - Real.sin φ * v.re) := by
  rw [dot_unitAt, Real.cos_add, Real.sin_add]; ring

/-- If the dot product at `v` is too small, then the line is not possible for `b` close to `v`. -/
lemma dot_lt_of_near {φ x p q : ℝ} {b v : ℂ} (hx : |x| ≤ 0.1) (hb : ‖b - v‖ ≤ 1 / 3)
    (hp0 : 0 ≤ p) (hp : Real.cos φ * v.re + Real.sin φ * v.im ≤ p)
    (hq : |Real.cos φ * v.im - Real.sin φ * v.re| ≤ q) (h : p + 0.1 * q ≤ 1.284) :
    dot (unitAt (φ + x)) b < 2 * kappa := by
  have h1 : dot (unitAt (φ + x)) (b - v) ≤ 1 / 3 := by
    refine (dot_le_norm _ _).trans ?_
    rw [unitAt, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hb
  have h2 := (abs_le.1 (abs_mul_le_mul' (Real.abs_sin_le_abs.trans hx) hq)).2
  have c0 : 0 ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have := (abs_le.1 hx); nlinarith
  have h3 : Real.cos x * (Real.cos φ * v.re + Real.sin φ * v.im) ≤ p :=
    (mul_le_mul_of_nonneg_left hp c0).trans (mul_le_of_le_one_left hp0 (Real.cos_le_one x))
  rw [dot_sub, dot_unitAt_add φ x v] at h1
  linarith [kappa_bounds.1]

lemma two_kappa_le_gapOf {x : ℝ} (hx : |x| ≤ 0.15) : 2 * kappa ≤ gapOf x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : |x| / 2 ≤ |Real.sin x| := by
    have := (abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans
      (abs_sin_sub_le hx le_rfl (r := 0.004) (by norm_num)))).1
    linarith [abs_nonneg x]
  have h3 : x ^ 2 ≤ 0.15 * |x| := by
    rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  obtain ⟨-, -, g3, g4, -⟩ := gamma_bounds
  have s := (abs_le.1 g3).1
  have k := (abs_le.1 g4).2
  have h4 : kappa * (1 - Real.cos x) ≤ 0.81 * (0.075 * |x|) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [Real.cos_le_one x]) (by norm_num)
  have h5 : 0.58 * (|x| / 2) ≤ sigma * |Real.sin x| :=
    mul_le_mul (by linarith) h2 (by positivity) sigma_pos.le
  rw [gapOf]; linarith [abs_nonneg x]

/-- `dot_lt_of_near` with approximations of `cos φ` and `sin φ`. -/
lemma dot_lt_of_approx {φ x C S p q : ℝ} {b v : ℂ} (hC : |Real.cos φ - C| ≤ 0.00001)
    (hS : |Real.sin φ - S| ≤ 0.00001) (hr : |v.re| ≤ 2) (hi : |v.im| ≤ 2) (hx : |x| ≤ 0.1)
    (hb : ‖b - v‖ ≤ 1 / 3) (hp0 : 0 ≤ p) (hp : C * v.re + S * v.im ≤ p)
    (hq : C * v.im - S * v.re ≤ q) (hq' : -q ≤ C * v.im - S * v.re) (h : p + 0.1 * q ≤ 1.2835) :
    dot (unitAt (φ + x)) b < 2 * kappa := by
  have k1 := abs_le.1 (abs_mul_le_mul' hC hr)
  have k2 := abs_le.1 (abs_mul_le_mul' hC hi)
  have k3 := abs_le.1 (abs_mul_le_mul' hS hr)
  have k4 := abs_le.1 (abs_mul_le_mul' hS hi)
  refine dot_lt_of_near (p := p + 0.0001) (q := q + 0.0001) hx hb (by linarith) (by linarith) ?_
    (by linarith)
  rw [abs_le]; constructor <;> linarith

/-- Approximations of the coordinates of the five normals. -/
lemma edgeAngle_approx :
    (|Real.cos (edgeAngle 0) - 0.80902| ≤ 0.00001 ∧ |Real.sin (edgeAngle 0) - 0.58779| ≤ 0.00001) ∧
    (|Real.cos (edgeAngle 1) - (-0.30902)| ≤ 0.00001 ∧
      |Real.sin (edgeAngle 1) - 0.95106| ≤ 0.00001) ∧
    (|Real.cos (edgeAngle 2) - (-1)| ≤ 0.00001 ∧ |Real.sin (edgeAngle 2) - 0| ≤ 0.00001) ∧
    (|Real.cos (edgeAngle 3) - (-0.30902)| ≤ 0.00001 ∧
      |Real.sin (edgeAngle 3) - (-0.95106)| ≤ 0.00001) ∧
    (|Real.cos (edgeAngle 4) - 0.80902| ≤ 0.00001 ∧
      |Real.sin (edgeAngle 4) - (-0.58779)| ≤ 0.00001) := by
  obtain ⟨⟨c0, s0⟩, ⟨c1, s1⟩, ⟨c2, s2⟩, ⟨c3, s3⟩, ⟨c4, s4⟩⟩ := cos_sin_edgeAngle
  obtain ⟨-, g2, g3, g4, -⟩ := gamma_bounds
  obtain ⟨a1, a2⟩ := abs_le.1 g2
  obtain ⟨a3, a4⟩ := abs_le.1 g3
  obtain ⟨a5, a6⟩ := abs_le.1 g4
  rw [c0, s0, c1, s1, c2, s2, c3, s3, c4, s4]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith

lemma gammaB_approx {t : ℝ} (ht : |t| ≤ 0.08) :
    |(gammaB t).re - (0.963525 - 0.587785 * t)| ≤ 0.00001 ∧
      |(gammaB t).im - (1.426585 + 0.809017 * t)| ≤ 0.00001 := by
  obtain ⟨g1, g2, g3, g4, -⟩ := gamma_bounds
  have a1 := abs_le.1 (abs_mul_le_mul' g3 ht)
  have a2 := abs_le.1 (abs_mul_le_mul' g4 ht)
  have a3 := abs_le.1 g1
  have a4 := abs_le.1 g2
  constructor <;> rw [abs_le] <;> constructor <;> simp only [gammaB] <;> linarith

/-- The centre of `C`, up to terms of degree `2`. -/
lemma nearC_approx {t δ g : ℝ} (ht : |t| ≤ 0.08) (hδ : |δ| ≤ 0.05) :
    |(nearC t δ g).center.re - (1.80902 + g)| ≤ 0.0052 ∧
      |(nearC t δ g).center.im - t| ≤ 0.0407 := by
  obtain ⟨-, -, -, g4, -⟩ := gamma_bounds
  obtain ⟨k1, k2⟩ := abs_le.1 g4
  have c1 := Real.one_sub_sq_div_two_le_cos (x := δ)
  have c2 := Real.cos_le_one δ
  have d2 : δ ^ 2 ≤ 0.0025 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hδ 2).trans (by norm_num)
  have s1 : |Real.sin δ| ≤ 0.05 := Real.abs_sin_le_abs.trans hδ
  have hc : |Real.cos δ - 1| ≤ 0.00125 := by rw [abs_le]; constructor <;> linarith
  have hk : |kappa| ≤ 0.8095 := by rw [abs_le]; constructor <;> linarith
  have j1 := abs_le.1 (abs_mul_le_mul' ht s1)
  have j2 := abs_le.1 (abs_mul_le_mul' hk s1)
  have j3 := abs_le.1 (abs_mul_le_mul' ht hc)
  have j4 := abs_le.1 (abs_mul_le_mul' hk hc)
  rw [nearC_re, nearC_im]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The line between `A` and `B` is close to its position on the curve `Γ`. -/
lemma exists_lineA {t ω : ℝ} {b : ℂ} (ht : |t| ≤ 0.08) (hω : |ω| ≤ 0.1)
    (hb : ‖b - gammaB t‖ ≤ 1 / 3) (h : NonOverlap (Placed.mk 0 1) (nearB b ω)) :
    ∃ a, (a = 0 ∨ a = ω) ∧ gapOf ω ≤ dot (unitAt (Real.pi / 5 + a)) b := by
  have e0 : Placed.mk 0 1 = atAngle 0 0 := by rw [atAngle, Circle.exp_zero]
  rw [e0] at h
  obtain ⟨j, x, hx, hj⟩ := exists_edgeAngle h
  rw [sub_zero, sub_zero] at hj
  have hx' : |x| ≤ 0.1 := by rcases hx with rfl | rfl <;> [norm_num; exact hω]
  have h2 := (two_kappa_le_gapOf (hω.trans (by norm_num))).trans hj
  obtain ⟨⟨c0, s0⟩, ⟨c1, s1⟩, ⟨c2, s2⟩, ⟨c3, s3⟩, ⟨c4, s4⟩⟩ := edgeAngle_approx
  obtain ⟨v1, v2⟩ := gammaB_approx ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨r1, r2⟩ := abs_le.1 v1
  obtain ⟨i1, i2⟩ := abs_le.1 v2
  have hr : |(gammaB t).re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hi : |(gammaB t).im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  match j with
  | 0 => exact ⟨x, hx, by simpa [edgeAngle] using hj⟩
  | 1 => exact absurd h2 (dot_lt_of_approx (p := 1.136) (q := 1.383) c1 s1 hr hi hx' hb
      (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge
  | 2 => exact absurd h2 (dot_lt_of_approx (p := 0) (q := 1.5) c2 s2 hr hi hx' hb
      le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge
  | 3 => exact absurd h2 (dot_lt_of_approx (p := 0) (q := 1.5) c3 s3 hr hi hx' hb
      le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge
  | 4 => exact absurd h2 (dot_lt_of_approx (p := 0.1) (q := 2) c4 s4 hr hi hx' hb
      (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge

/-- The line between `C` and `B` is close to its position on the curve `Γ`. -/
lemma exists_lineC {t δ g ω : ℝ} {b : ℂ} (ht : |t| ≤ 0.08) (hδ : |δ| ≤ 0.05) (hg : 0 ≤ g)
    (hg' : g ≤ 0.05) (hω : |ω| ≤ 0.1) (hb : ‖b - gammaB t‖ ≤ 1 / 3)
    (h : NonOverlap (nearC t δ g) (nearB b ω)) :
    ∃ e, (e = δ ∨ e = ω) ∧ gapOf (ω - δ) ≤
      dot (unitAt (3 * Real.pi / 5 + e)) (b - (nearC t δ g).center) := by
  obtain ⟨m1, m2⟩ := nearC_approx (g := g) ht hδ
  obtain ⟨j, x, hx, hj⟩ := exists_edgeAngle (z := (nearC t δ g).center) (δ := δ) h
  generalize (nearC t δ g).center = z at *
  have hx' : |x| ≤ 0.1 := by rcases hx with rfl | rfl <;> [exact hδ.trans (by norm_num); exact hω]
  have h2 := (two_kappa_le_gapOf ((abs_sub ω δ).trans (by linarith))).trans hj
  obtain ⟨⟨c0, s0⟩, ⟨c1, s1⟩, ⟨c2, s2⟩, ⟨c3, s3⟩, ⟨c4, s4⟩⟩ := edgeAngle_approx
  obtain ⟨v1, v2⟩ := gammaB_approx ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨r1, r2⟩ := abs_le.1 v1
  obtain ⟨i1, i2⟩ := abs_le.1 v2
  obtain ⟨m3, m4⟩ := abs_le.1 m1
  obtain ⟨m5, m6⟩ := abs_le.1 m2
  have hb' : ‖(b - z) - (gammaB t - z)‖ ≤ 1 / 3 := by rwa [sub_sub_sub_cancel_right]
  obtain ⟨r, hr⟩ : ∃ r, r = (gammaB t - z).re := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = (gammaB t - z).im := ⟨_, rfl⟩
  have r3 : -0.96 ≤ r := by rw [hr, sub_re]; linarith
  have r4 : r ≤ -0.79 := by rw [hr, sub_re]; linarith
  have i3 : 1.36 ≤ i := by rw [hi, sub_im]; linarith
  have i4 : i ≤ 1.49 := by rw [hi, sub_im]; linarith
  have hr' : |(gammaB t - z).re| ≤ 2 := by rw [← hr, abs_le]; constructor <;> linarith
  have hi' : |(gammaB t - z).im| ≤ 2 := by rw [← hi, abs_le]; constructor <;> linarith
  match j with
  | 0 => exact absurd h2 (dot_lt_of_approx (p := 0.3) (q := 2) c0 s0 hr' hi' hx' hb'
      (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge
  | 1 =>
    refine ⟨x, hx, ?_⟩
    rwa [edgeAngle, show Real.pi / 5 + 2 * Real.pi * (((1 : Fin 5) : ℕ) : ℝ) / 5 =
      3 * Real.pi / 5 by rw [show ((1 : Fin 5) : ℕ) = 1 from rfl]; push_cast; ring] at hj
  | 2 => exact absurd h2 (dot_lt_of_approx (p := 1) (q := 2) c2 s2 hr' hi' hx' hb'
      (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge
  | 3 => exact absurd h2 (dot_lt_of_approx (p := 0) (q := 2) c3 s3 hr' hi' hx' hb'
      le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge
  | 4 => exact absurd h2 (dot_lt_of_approx (p := 0) (q := 2) c4 s4 hr' hi' hx' hb'
      le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)).not_ge

/-- The area from the distances in the directions of the two normals. -/
lemma sin_mul_cross (α β : ℝ) (c b : ℂ) : Real.sin (β - α) * cross 0 c b =
    dot (unitAt α) c * (dot (unitAt β) (b - c) + dot (unitAt β) c) -
      dot (unitAt β) c * dot (unitAt α) b := by
  rw [dot_sub, sub_add_cancel]
  simp only [dot_unitAt, cross, zero_re, zero_im, sub_zero, Real.sin_sub]
  ring

lemma dotA_eq (t g δ a : ℝ) :
    dot (unitAt (Real.pi / 5 + a)) (nearC t δ g).center = dotA t g δ a := by
  rw [dot_unitAt, nearC_re, nearC_im, dotA, ← add_sub_assoc, Real.cos_sub, Real.sin_sub]; ring

lemma dotC_eq (t g δ e : ℝ) :
    dot (unitAt (3 * Real.pi / 5 + e)) (nearC t δ g).center = dotC t g δ e := by
  rw [dot_unitAt, nearC_re, nearC_im, dotC, ← add_sub_assoc, Real.cos_sub, Real.sin_sub]; ring

/-- The signs of the coefficients of the two distances. -/
lemma dot_signs {t δ g a e : ℝ} (ht : |t| ≤ 0.08) (hδ : |δ| ≤ 0.05) (hg : 0 ≤ g) (hg' : g ≤ 0.05)
    (ha : |a| ≤ 0.1) (he : |e| ≤ 0.1) : 0 ≤ dotA t g δ a ∧ dotC t g δ e ≤ 0 := by
  rw [← dotA_eq, ← dotC_eq]
  obtain ⟨m1, m2⟩ := nearC_approx (g := g) ht hδ
  generalize (nearC t δ g).center = z at *
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨m3, m4⟩ := abs_le.1 m1
  obtain ⟨m5, m6⟩ := abs_le.1 m2
  have hr : |z.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hi : |z.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨⟨c0, s0⟩, ⟨c1, s1⟩, -⟩ := edgeAngle_approx
  have e0 : edgeAngle 0 = Real.pi / 5 := by simp [edgeAngle]
  have e1 : edgeAngle 1 = 3 * Real.pi / 5 := by
    rw [edgeAngle, show ((1 : Fin 5) : ℕ) = 1 from rfl]; push_cast; ring
  rw [e0] at c0 s0
  rw [e1] at c1 s1
  have cosx {x : ℝ} (hx : |x| ≤ 0.1) : 0.99 ≤ Real.cos x := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : |x| ^ 2 ≤ 0.1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h2; linarith
  have j1 := abs_le.1 (abs_mul_le_mul' c0 hr)
  have j2 := abs_le.1 (abs_mul_le_mul' c0 hi)
  have j3 := abs_le.1 (abs_mul_le_mul' s0 hr)
  have j4 := abs_le.1 (abs_mul_le_mul' s0 hi)
  have j5 := abs_le.1 (abs_mul_le_mul' c1 hr)
  have j6 := abs_le.1 (abs_mul_le_mul' c1 hi)
  have j7 := abs_le.1 (abs_mul_le_mul' s1 hr)
  have j8 := abs_le.1 (abs_mul_le_mul' s1 hi)
  have k1 := abs_le.1 (abs_mul_le_mul' (Real.abs_sin_le_abs.trans ha) (show
    |Real.cos (Real.pi / 5) * z.im - Real.sin (Real.pi / 5) * z.re| ≤ 2 by
      rw [abs_le]; constructor <;> linarith))
  have k2 := abs_le.1 (abs_mul_le_mul' (Real.abs_sin_le_abs.trans he) (show
    |Real.cos (3 * Real.pi / 5) * z.im - Real.sin (3 * Real.pi / 5) * z.re| ≤ 2 by
      rw [abs_le]; constructor <;> linarith))
  have k3 := mul_le_mul (cosx ha) (show 1.3 ≤ Real.cos (Real.pi / 5) * z.re +
    Real.sin (Real.pi / 5) * z.im by linarith) (by norm_num) (by linarith [cosx ha])
  have k4 := mul_le_mul (cosx he) (show 0.4 ≤ -(Real.cos (3 * Real.pi / 5) * z.re +
    Real.sin (3 * Real.pi / 5) * z.im) by linarith) (by norm_num) (by linarith [cosx he])
  rw [dot_unitAt_add, dot_unitAt_add]
  constructor <;> linarith

/-- The main inequality, for the triangle with the outer pentagon `B`. It does not assume contact.
The angle `δ` enters the bounds for the two triangles with opposite signs, so it cancels in the
sum. This replaces the path of stage 6 and the motion of stage 3. -/
theorem gammaAreaB_add_le {t δ g ω : ℝ} {b : ℂ} (ht : |t| ≤ nearShift) (hδ : |δ| ≤ nearRadius)
    (hg : 0 ≤ g) (hg' : g ≤ nearRadius) (hω : |ω| ≤ 2 * nearRadius)
    (hb : ‖b - gammaB t‖ ≤ 1 / 3) (hA : NonOverlap (Placed.mk 0 1) (nearB b ω))
    (hC : NonOverlap (nearC t δ g) (nearB b ω)) :
    gammaAreaB t - 9 / 50 * δ + 1 / 1000 * (|δ| + |ω| + g) ≤
      cross 0 (nearC t δ g).center b / 2 := by
  rw [nearShift] at ht
  rw [nearRadius] at hδ hg' hω
  replace ht : |t| ≤ 0.08 := ht.trans (by norm_num)
  replace hδ : |δ| ≤ 0.05 := hδ.trans (by norm_num)
  replace hg' : g ≤ 0.05 := hg'.trans (by norm_num)
  replace hω : |ω| ≤ 0.1 := hω.trans (by norm_num)
  obtain ⟨a, ha, h1⟩ := exists_lineA ht hω hb hA
  obtain ⟨e, he, h2⟩ := exists_lineC ht hδ hg hg' hω hb hC
  have ha' : |a| ≤ 0.1 := by rcases ha with rfl | rfl <;> [norm_num; exact hω]
  have he' : |e| ≤ 0.1 := by rcases he with rfl | rfl <;> [exact hδ.trans (by norm_num); exact hω]
  obtain ⟨s1, s2⟩ := dot_signs ht hδ hg hg' ha' he'
  have hN : 0 ≤ |δ| + |ω| + g := by positivity
  have key : Real.sin (2 * Real.pi / 5 + (e - a)) *
      (2 * gammaAreaB t + (-0.36 * δ + 0.002 * (|δ| + |ω| + g))) ≤
      dotA t g δ a * (gapOf (ω - δ) + dotC t g δ e) - dotC t g δ e * gapOf ω := by
    rcases le_areaPoly ht hg hg' hδ hω ha he with ⟨h3, h4⟩ | h4
    · exact area_ineq_of_areaPoly (X := 0.1) (r := 0.0019) ht hg hg' hδ hω ha he le_rfl
        (by norm_num) h3 (by norm_num) (by norm_num)
        ((mul_le_mul_of_nonneg_right (by norm_num) hN).trans h4)
    · exact area_ineq_of_areaPoly (X := 0.15) (r := 0.004) ht hg hg' hδ hω ha he (by norm_num)
        le_rfl ((abs_sub ω δ).trans (by linarith)) (by norm_num) le_rfl
        ((mul_le_mul_of_nonneg_right (by norm_num) hN).trans h4)
  have h3 := sin_mul_cross (Real.pi / 5 + a) (3 * Real.pi / 5 + e) (nearC t δ g).center b
  rw [dotA_eq, dotC_eq, show 3 * Real.pi / 5 + e - (Real.pi / 5 + a) =
    2 * Real.pi / 5 + (e - a) by ring] at h3
  have hs : 0 < Real.sin (2 * Real.pi / 5 + (e - a)) := by
    have := Real.pi_gt_three
    obtain ⟨a1, a2⟩ := abs_le.1 ha'
    obtain ⟨e1, e2⟩ := abs_le.1 he'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 s1
  have h5 := mul_le_mul_of_nonneg_left h1 (neg_nonneg.2 s2)
  have h6 := le_of_mul_le_mul_left (show Real.sin (2 * Real.pi / 5 + (e - a)) *
    (2 * gammaAreaB t + (-0.36 * δ + 0.002 * (|δ| + |ω| + g))) ≤
      Real.sin (2 * Real.pi / 5 + (e - a)) * cross 0 (nearC t δ g).center b by linarith) hs
  linarith

/-- The inequality for the triangle with the outer pentagon `D`, by reflection. -/
theorem gammaAreaD_add_le {t δ g ω : ℝ} {d : ℂ} (ht : |t| ≤ nearShift) (hδ : |δ| ≤ nearRadius)
    (hg : 0 ≤ g) (hg' : g ≤ nearRadius) (hω : |ω| ≤ 2 * nearRadius)
    (hd : ‖d - gammaD t‖ ≤ 1 / 3) (hA : NonOverlap (Placed.mk 0 1) (nearB d ω))
    (hC : NonOverlap (nearC t δ g) (nearB d ω)) :
    gammaAreaD t + 9 / 50 * δ + 1 / 1000 * (|δ| + |ω| + g) ≤
      cross 0 d (nearC t δ g).center / 2 := by
  have e0 : (Placed.mk 0 1).mirror = Placed.mk 0 1 := by simp [Placed.mirror]
  have key := gammaAreaB_add_le (t := -t) (δ := -δ) (ω := -ω) (b := (starRingEnd ℂ) d)
    (by rwa [abs_neg]) (by rwa [abs_neg]) hg hg' (by rwa [abs_neg])
    (by rwa [← conj_gammaD, ← map_sub, Complex.norm_conj])
    (by rw [← mirror_nearB]; exact e0 ▸ hA.mirror)
    (by rw [← mirror_nearB, ← mirror_nearC]; exact hC.mirror)
  rw [← conj_nearC, abs_neg, abs_neg] at key
  have e1 : gammaAreaB (-t) = gammaAreaD t := by
    simp only [gammaAreaB, gammaAreaD, gammaB, gammaC, gammaD, cross, zero_re, zero_im]; ring
  have e2 : cross 0 ((starRingEnd ℂ) (nearC t δ g).center) ((starRingEnd ℂ) d) =
      cross 0 d (nearC t δ g).center := by
    simp only [cross, zero_re, zero_im, conj_re, conj_im]; ring
  rw [e1, e2] at key
  linarith

end PentagonPacking
