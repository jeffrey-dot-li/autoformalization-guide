/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeSearch
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IceRayBox
public import AutoformalizationGuide.CaseStudy.PentagonPacking.NearIceRayGeometry

/-!
# The search for `near_ice_ray`

A dimer pair with outside double contact on both sides is close to the ice-ray dimer. The two
triangles have a common edge with the state `(d, a, c)`, and we divide the set of all states into
boxes, as for `pseudo_area`. The search shows for each state that the total area is greater than
`2 a_crit`, or that

* the shared pentagons are close to those of the ice-ray dimer (`IsNearState`), and
* both outer pentagons are turned by at most `0.1` (`IsUpright`).

The other conditions of `PTriangle.IsNearIceRay` need no search, see `NearIceRayGeometry.lean`. The
gap `g` is not negative, because the pentagons do not overlap (`gap_nonneg`). The centres of the
outer pentagons are within `1/3` of the curve `Γ`, because all edges are at least `2κ` and the
shared edge is a longest one (`norm_sub_gammaB_le`).

One of the shared pentagons points to the other one. The variable `z` is `true` if this is `C`. Then
the isometry in `IsNearIceRay` is a reflection.

`near_ice_ray_of_search` says that the field `near_ice_ray` holds if the search succeeds. This file
does not run the search.
-/

@[expose] public section

namespace PentagonPacking

open Complex PTriangle

/-! ### States close to the ice-ray -/

/-- The shared pentagons are close to those of the ice-ray dimer. The first one points to the second
one, and `p` and `q` are their rotations relative to the edge between them, up to multiples of
`2π/5`. -/
def IsNearState (d p q : ℝ) : Prop :=
  ∃ (m n : ℤ) (t δ g : ℝ), |t| ≤ nearShift ∧ |δ| ≤ nearRadius ∧ -1 / 2 ≤ g ∧ g ≤ nearRadius ∧
    q + 2 * Real.pi / 5 * n = p + 2 * Real.pi / 5 * m + δ ∧
    d * unitAt (-(p + 2 * Real.pi / 5 * m)) = (nearC t δ g).center

/-- The outer pentagon with rotation `w` is turned by at most `0.1` from its rotation on the curve
`Γ`, if the rotation of the pointing pentagon is `p`. -/
def IsUpright (w p : ℝ) : Prop :=
  ∃ (m : ℤ) (ω : ℝ), |ω| ≤ 2 * nearRadius ∧ w = p + Real.pi / 5 + ω + 2 * Real.pi / 5 * m

/-- The conclusion of the search for the state `(d, a, c)` of the shared edge and the rotations `w`
and `w'` of the outer pentagons. For the triangle on the other side the pentagons `A` and `C` change
their places, as in `EdgeState.symm`. -/
def IsNearPair (z : Bool) (d a c w w' : ℝ) : Prop :=
  match z with
  | false => IsNearState d a c ∧ IsUpright w a ∧ IsUpright w' (a + Real.pi / 5)
  | true => IsNearState d (c + Real.pi / 5) (a + Real.pi / 5) ∧ IsUpright w c ∧
      IsUpright w' (c + Real.pi / 5)

/-! ### Correctness of the tests -/

/-- An angle in terms of its unit. -/
lemma angle_mul_scale' (t : ℤ) : angle t * scale = t * (Real.pi / 5) := by
  have := scale_pos
  rw [angle]; field_simp

lemma angle_centred (t : ℤ) :
    ∃ q : ℤ, angle t = angle (centred scale t) + 2 * Real.pi / 5 * q := by
  obtain ⟨-, -, q, hq⟩ := centred_spec Iv.scale_pos' t
  refine ⟨q, ?_⟩
  conv_lhs => rw [hq]
  rw [angle_add, show 2 * scale * q = (2 * q) * scale by ring, angle_mul_scale]
  push_cast
  ring

lemma abs_angle (t : ℤ) : |angle t| = angle |t| := by
  rw [angle, angle, abs_mul, abs_of_pos angle_unit_pos, Int.cast_abs]

lemma angle_near : angle 83443 ≤ 1 / 20 := by
  have h := angle_mul_scale' 83443
  have := Real.pi_lt_d6
  rw [scale_cast] at h
  push_cast at h
  linarith

/-- The linear condition of `EdgeBox.nearShared`, for the values at the state. -/
lemma linear_aux {d rd p e ra rc : ℤ} {D x y : ℝ} (hD : |D * scale - d| ≤ rd)
    (hD' : 1.72 ≤ D) (hx : |x| ≤ angle ra) (hy : |y| ≤ angle rc) (he : |e| ≤ 83443)
    (h : |d * p + 848315 * e| + rd * |p| + (d + rd - 848315) * ra + 848316 * rc ≤
      132800 * scale) :
    |D * (angle p + x) + kappa * (angle e + (y - x))| ≤ 0.0796 := by
  have hs := scale_pos
  have hk1 : 848315 ≤ kappa * scale := by
    rw [kappa_eq, scale_cast]; linarith [sqrt5_bounds.1]
  have hk2 : kappa * scale ≤ 848316 := by
    rw [kappa_eq, scale_cast]; linarith [sqrt5_bounds.2]
  obtain ⟨D1, D2⟩ := abs_le.1 hD
  have hra : 0 ≤ angle ra := (abs_nonneg _).trans hx
  have hrc : 0 ≤ angle rc := (abs_nonneg _).trans hy
  have hu := angle_unit_pos
  -- the error of `848315`
  have he' : |angle e| ≤ 1 / 20 := by
    rw [abs_angle]; exact (angle_le_angle.2 he).trans angle_near
  have hDs : 1.7 * scale ≤ D * scale := by nlinarith
  have hDk : 0 ≤ D * scale - kappa * scale := by rw [scale_cast] at *; linarith
  have e1 : (D * (angle p + x) + kappa * (angle e + (y - x))) * scale =
      (d * angle p + 848315 * angle e) + (D * scale - d) * angle p +
        (kappa * scale - 848315) * angle e + (D * scale - kappa * scale) * x +
        kappa * scale * y := by ring
  have b1 : |(D * scale - d) * angle p| ≤ rd * |angle p| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hD (abs_nonneg _)
  have b2 : |(kappa * scale - 848315) * angle e| ≤ 1 * (1 / 20) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) he' (abs_nonneg _) (by norm_num)
  have b3 : |(D * scale - kappa * scale) * x| ≤ (d + rd - 848315) * angle ra := by
    rw [abs_mul, abs_of_nonneg hDk]
    exact mul_le_mul (by linarith) hx (abs_nonneg _) (by linarith)
  have b4 : |kappa * scale * y| ≤ 848316 * angle rc := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul hk2 hy (abs_nonneg _) (by norm_num)
  have b5 : |d * angle p + 848315 * angle e| + rd * |angle p| + (d + rd - 848315) * angle ra +
      848316 * angle rc ≤ 132800 * scale * (Real.pi / (5 * scale)) := by
    have h' : ((|d * p + 848315 * e| + rd * |p| + (d + rd - 848315) * ra + 848316 * rc : ℤ) : ℝ) ≤
      ((132800 * scale : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have := mul_le_mul_of_nonneg_right h' hu.le
    refine le_trans (le_of_eq ?_) this
    have e3 : (d : ℝ) * angle p + 848315 * angle e =
        (d * p + 848315 * e) * (Real.pi / (5 * scale)) := by rw [angle, angle]; ring
    rw [e3, abs_mul, abs_of_pos hu, angle, angle, angle, abs_mul, abs_of_pos hu]
    ring
  have b6 : 132800 * (scale : ℝ) * (Real.pi / (5 * scale)) ≤ 83441 := by
    rw [scale_cast]; linarith [Real.pi_lt_d6]
  refine le_of_mul_le_mul_right ?_ hs
  have e2 : |D * (angle p + x) + kappa * (angle e + (y - x))| * scale =
      |(D * (angle p + x) + kappa * (angle e + (y - x))) * scale| := by
    rw [abs_mul, abs_of_pos hs]
  rw [e2, e1]
  refine (abs_add_le _ _).trans ?_
  have a1 := abs_add_le (d * angle p + 848315 * angle e + (D * scale - d) * angle p +
        (kappa * scale - 848315) * angle e) ((D * scale - kappa * scale) * x)
  have a2 := abs_add_le (d * angle p + 848315 * angle e + (D * scale - d) * angle p)
        ((kappa * scale - 848315) * angle e)
  have a3 := abs_add_le (d * angle p + 848315 * angle e) ((D * scale - d) * angle p)
  rw [scale_cast] at *
  linarith

theorem EdgeBox.isNearState_of_nearShared {B : EdgeBox} {z : Bool} {d a c : ℝ} (hB : B.Mem d a c)
    (hd : 1.72 ≤ d) (h : B.nearShared z = true) :
    match z with
    | false => IsNearState d a c
    | true => IsNearState d (c + Real.pi / 5) (a + Real.pi / 5) := by
  have hl := abs_le.1 hB.len
  have key {p q : ℝ} {P Q rp rq : ℤ} (hp : |p - angle P| ≤ angle rp)
      (hq : |q - angle Q| ≤ angle rq)
      (h : (intLe (intAbs (centred scale (Q - P)) + rp + rq) 83443 &&
        intLe (B.d + B.rd) 1944000 &&
        intLe (intAbs (B.d * centred scale P + 848315 * centred scale (Q - P)) +
          B.rd * intAbs (centred scale P) + (B.d + B.rd - 848315) * rp + 848316 * rq)
          (132800 * scale)) = true) : IsNearState d p q := by
    simp only [Bool.and_eq_true, intLe_iff, intAbs_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, hm⟩ := angle_centred P
    obtain ⟨n, hn⟩ := angle_centred (Q - P)
    generalize centred scale P = u at *
    generalize centred scale (Q - P) = e at *
    have hrp : 0 ≤ rp := by
      have := (abs_nonneg _).trans hp
      rw [← angle_zero] at this; exact angle_le_angle.1 this
    have hrq : 0 ≤ rq := by
      have := (abs_nonneg _).trans hq
      rw [← angle_zero] at this; exact angle_le_angle.1 this
    rw [angle_sub] at hn
    have hδ : |angle e + ((q - angle Q) - (p - angle P))| ≤ 1 / 20 := by
      refine le_trans ?_ ((angle_le_angle.2 h1).trans angle_near)
      rw [angle_add, angle_add, ← abs_angle]
      have a1 := abs_add_le (angle e) ((q - angle Q) - (p - angle P))
      have a2 := abs_sub (q - angle Q) (p - angle P)
      linarith
    have hd' : d ≤ 1.85395 := by
      have h2' : ((B.d + B.rd : ℤ) : ℝ) ≤ (1944000 : ℤ) := by exact_mod_cast h2
      push_cast at h2'
      rw [scale_cast] at hl
      linarith
    obtain ⟨t, g, k1, k2, k3, k4⟩ := exists_near hd hd' hδ
      (linear_aux hB.len hd hp hq (by omega) h3)
    refine ⟨-m, -(m + n), t, _, g, k1, hδ, k2, k3, ?_, ?_⟩
    · push_cast; linarith
    · rw [← k4]
      congr 3
      push_cast; linarith
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  cases z with
  | false => exact key hB.a hB.c h
  | true =>
    exact key (P := B.c + scale) (Q := B.a + scale)
      (by rw [angle_add, e1, add_sub_add_right_eq_sub]; exact hB.c)
      (by rw [angle_add, e1, add_sub_add_right_eq_sub]; exact hB.a) h

theorem TriBox.isUpright_of_upright {B : TriBox} {z : Bool} {d a c w : ℝ} (hB : B.Mem d a c w)
    (h : B.upright z = true) : IsUpright w (bif z then c else a) := by
  have key {p r : ℤ} {x : ℝ} (hx : |x - angle p| ≤ angle r)
      (h : intLe (intAbs (centred scale (B.w - p - scale)) + B.rw + r) 166886 = true) :
      IsUpright w x := by
    obtain ⟨q, hq⟩ := angle_centred (B.w - p - scale)
    rw [intLe_iff, intAbs_eq] at h
    generalize centred scale (B.w - p - scale) = u at *
    have e2 := angle_mul_scale 1
    rw [one_mul, Int.cast_one, one_mul] at e2
    rw [angle_sub, angle_sub, e2] at hq
    refine ⟨q, w - x - Real.pi / 5 - 2 * Real.pi / 5 * q, ?_, by ring⟩
    have h1 := abs_le.1 hx
    have h2 := abs_le.1 hB.w
    have h3 : |angle u| + angle B.rw + angle r ≤ 2 * nearRadius := by
      rw [abs_angle, ← angle_add, ← angle_add]
      refine (angle_le_angle.2 h).trans ?_
      have e3 := angle_mul_scale' 166886
      have := Real.pi_lt_d6
      rw [scale_cast] at e3
      push_cast at e3
      rw [nearRadius]
      linarith
    have h4 := abs_le.1 (le_refl |angle u|)
    rw [abs_le]
    constructor <;> linarith
  cases z with
  | false => exact key hB.a h
  | true => exact key hB.c h

/-- If the outer pentagon is turned by more than `0.1`, then `turnedLow` is a lower bound for the
area. -/
theorem TriBox.turnedLow_le {z : Bool} {cut least : ℤ} {n : ℕ} {B : TriBox} {d a c w : ℝ} {b : ℂ}
    (hB : B.Mem d a c w) (hs : B.Small) (hd : 1.72 ≤ d) (hd' : d ≤ 2.1) (h : OuterAt d a c w b)
    (hS : SideCondition.attached.Holds d b) (hw : ¬ IsUpright w (bif z then c else a)) :
    (B.turnedLow z cut least n : ℝ) ≤ d * b.im / 2 * scale := by
  have hT : 0 ≤ d * b.im / 2 * scale :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) h.im_pos.le) (by norm_num)) scale_pos.le
  have hu {B : TriBox} (hB : B.Mem d a c w) : B.upright z = false :=
    Bool.eq_false_iff.2 fun hu ↦ hw (TriBox.isUpright_of_upright hB hu)
  induction n generalizing B with
  | zero =>
    rw [TriBox.turnedLow, hu hB]
    exact TriBox.areaLow_le hB hs hd hd' h hS
  | succ n ih =>
    rw [TriBox.turnedLow, hu hB]
    have h0 := TriBox.areaLow_le hB hs hd hd' h hS
    have h1 := hB.halves.imp (fun h1 ↦ ih h1 hs.halves.1) fun h1 ↦ ih h1 hs.halves.2
    -- Without this, the unifier unfolds the bounds, and `split_ifs` runs out of time.
    generalize B.areaLow .attached = v at *
    generalize TriBox.turnedLow z cut least n B.halves.1 = x at *
    generalize TriBox.turnedLow z cut least n B.halves.2 = y at *
    simp only [cond_eq_ite, intMin_eq, Bool.false_eq_true, ite_false]
    split_ifs
    · exact h0
    · simpa using hT
    · rw [Int.cast_min]
      exact min_le_iff.2 h1

/-- The assumptions of the calculation on the state of the shared edge. The triangle `T₁` has the
outer pentagon with centre `b`, and `T₀` the one with centre `b'`. -/
structure DimerState (d a c w w' : ℝ) (b b' : ℂ) : Prop where
  le_len : 1.72 ≤ d
  len_le : d ≤ 2.1
  w_mem : w ∈ Set.Icc 0 (2 * Real.pi / 5)
  w_mem' : w' ∈ Set.Icc 0 (2 * Real.pi / 5)
  outer₁ : OuterAt d a c w b
  outer₀ : OuterAt d (c + Real.pi / 5) (a + Real.pi / 5) w' b'
  side₁ : SideCondition.attached.Holds d b
  side₀ : SideCondition.attached.Holds d b'
  aZero_lt₁ : aZero < d * b.im / 2
  aZero_lt₀ : aZero < d * b'.im / 2
  sub : d * b.im / 2 ≤ acrit
  total : d * b.im / 2 + d * b'.im / 2 ≤ 2 * acrit

theorem EdgeBox.isNearPair_of_passes {B : EdgeBox} {d a c w w' : ℝ} {b b' : ℂ} (hB : B.Mem d a c)
    (hs : B.Small) (h : B.dimerPasses = true) (H : DimerState d a c w w' b b') :
    ∃ z, IsNearPair z d a c w w' := by
  have hd : 0 < d := by linarith [H.le_len]
  have ha := acrit_bounds.2
  have h1 := H.sub
  have h2 := H.total
  rw [EdgeBox.dimerPasses, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd H.outer₁.nAC (EdgeBox.not_nonOverlap hB hd h)
  simp only [bif_intLe, intMax_eq] at h
  split_ifs at h with hr
  rw [not_le, max_lt_iff] at hr
  have hsc : scale = 1048576 := rfl
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  have hw {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi / 5)) : |x - angle scale| ≤ angle scale := by
    rw [e1, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have mA : B.above.Mem d a c w := ⟨hB.len, hB.a, hB.c, hw H.w_mem⟩
  have sA : B.above.Small := ⟨hB.rd_nonneg.trans hs.nonneg, hs.len,
    by simp only [EdgeBox.above]; omega, by simp only [EdgeBox.above]; omega, le_rfl⟩
  have mB : B.below.Mem d (c + Real.pi / 5) (a + Real.pi / 5) w' := ⟨hB.len, by
      simp only [EdgeBox.below, angle_add, e1]
      rw [add_sub_add_right_eq_sub]
      exact hB.c, by
      simp only [EdgeBox.below, angle_add, e1]
      rw [add_sub_add_right_eq_sub]
      exact hB.a, hw H.w_mem'⟩
  have sB : B.below.Small := ⟨hB.rd_nonneg.trans hs.nonneg, hs.len,
    by simp only [EdgeBox.below]; omega, by simp only [EdgeBox.below]; omega, le_rfl⟩
  have k1 := TriBox.sideLow_le (cut := 2706092 - 1297088) (least := B.least) (n := 24) mA sA
    H.le_len H.len_le H.outer₁ H.side₁
  have k0 (cut : ℤ) := TriBox.sideLow_le (cut := cut) (least := B.least) (n := 24) mB sB
    H.le_len H.len_le H.outer₀ H.side₀
  have t1 (z : Bool) (cut : ℤ) := TriBox.turnedLow_le (z := z) (cut := cut) (least := B.least)
    (n := 24) mA sA H.le_len H.len_le H.outer₁ H.side₁
  have t0 (z : Bool) (cut : ℤ) := TriBox.turnedLow_le (z := z) (cut := cut) (least := B.least)
    (n := 24) mB sB H.le_len H.len_le H.outer₀ H.side₀
  have m1 : ((max 1297088 (B.above.sideLow .attached (2706092 - 1297088) B.least 24) : ℤ) : ℝ) ≤
      d * b.im / 2 * scale := by
    rw [Int.cast_max]; exact max_le (aZero_scale_le H.aZero_lt₁) k1
  generalize max 1297088 (B.above.sideLow .attached (2706092 - 1297088) B.least 24) = m at *
  have m0 : ((max 1297088 (B.below.sideLow .attached (2706092 - m) B.least 24) : ℤ) : ℝ) ≤
      d * b'.im / 2 * scale := by
    rw [Int.cast_max]; exact max_le (aZero_scale_le H.aZero_lt₀) (k0 _)
  generalize max 1297088 (B.below.sideLow .attached (2706092 - m) B.least 24) = m' at *
  rw [Bool.or_eq_true, Bool.or_eq_true, intLe_iff, intLe_iff] at h
  rw [scale_cast] at m1 m0
  rcases h with h | h | h
  · have h3 : (1353046 : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · have h3 : (2706092 : ℝ) ≤ m + m' := by exact_mod_cast h
    linarith
  -- the area does not exclude the box, so the pair is close to the ice-ray dimer
  obtain ⟨z, -, hz⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, intLe_iff, intMin_eq] at hz
  obtain ⟨⟨z1, z2⟩, z3⟩ := hz
  have hn := EdgeBox.isNearState_of_nearShared hB H.le_len z1
  have u1 : IsUpright w (bif z then c else a) := by
    by_contra hu
    have h3 := t1 z (min 1353046 (2706092 - m')) hu
    rw [scale_cast] at h3
    rcases min_le_iff.1 z2 with h4 | h4 <;>
      · have h5 := (Int.cast_le (R := ℝ)).2 h4
        push_cast at h5
        linarith
  have u0 : IsUpright w' (bif !z then a + Real.pi / 5 else c + Real.pi / 5) := by
    by_contra hu
    have h3 := t0 (!z) (2706092 - m) hu
    have h5 := (Int.cast_le (R := ℝ)).2 z3
    push_cast at h5
    rw [scale_cast] at h3
    linarith
  refine ⟨z, ?_⟩
  cases z with
  | false => exact ⟨hn, u1, u0⟩
  | true => exact ⟨hn, u1, u0⟩

theorem EdgeBox.isNearPair_of_search {n : ℕ} {B : EdgeBox} {d a c w w' : ℝ} {b b' : ℂ}
    (hB : B.Mem d a c) (hs : B.Small) (h : B.dimerSearch n = true)
    (H : DimerState d a c w w' b b') : ∃ z, IsNearPair z d a c w w' := by
  induction n generalizing B with
  | zero => exact EdgeBox.isNearPair_of_passes hB hs h H
  | succ n ih =>
    rw [EdgeBox.dimerSearch, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact EdgeBox.isNearPair_of_passes hB hs h H
    · rcases hB.halves with h3 | h3
      · exact ih h3 (hs.halves hB.rd_nonneg).1 h1
      · exact ih h3 (hs.halves hB.rd_nonneg).2 h2

/-- The search succeeds for a box if it succeeds for all its parts. -/
theorem EdgeBox.dimerSearch_of_parts {k n : ℕ} {B : EdgeBox}
    (h : ∀ i < 2 ^ k, B.dimerCheckParts k n i 1 = true) : B.dimerSearch (n + k) = true := by
  have h' : ∀ i < 2 ^ k, (EdgeBox.part k i B).dimerSearch n = true := fun i hi ↦ by
    have := h i hi
    rw [EdgeBox.dimerCheckParts, List.all_eq_true] at this
    exact this i (List.mem_range'_1.2 ⟨le_rfl, by omega⟩)
  clear h
  induction k generalizing B with
  | zero => exact h' 0 (by norm_num)
  | succ k ih =>
    rw [← add_assoc, EdgeBox.dimerSearch, Bool.or_eq_true, Bool.and_eq_true]
    refine .inr ⟨ih fun i hi ↦ ?_, ih fun i hi ↦ ?_⟩
    · have := h' (2 * i) (by rw [pow_succ]; omega)
      rwa [EdgeBox.part, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega] at this
    · have := h' (2 * i + 1) (by rw [pow_succ]; omega)
      rwa [EdgeBox.part, show (2 * i + 1) / 2 = i by omega,
        show (2 * i + 1) % 2 = 1 by omega] at this

lemma EdgeBox.dimerCheckParts_one {k n lo len i : ℕ} {B : EdgeBox}
    (h : B.dimerCheckParts k n lo len = true) (h1 : lo ≤ i) (h2 : i < lo + len) :
    B.dimerCheckParts k n i 1 = true := by
  rw [dimerCheckParts, List.all_eq_true] at h ⊢
  intro j hj
  obtain rfl : j = i := by
    have := List.mem_range'_1.1 hj
    omega
  exact h j (List.mem_range'_1.2 ⟨h1, h2⟩)

/-- One part of a box can be divided again. -/
lemma EdgeBox.dimerCheckParts_of_parts {k m n i : ℕ} {B : EdgeBox}
    (h : ∀ j < 2 ^ m, (part k i B).dimerCheckParts m n j 1 = true) :
    B.dimerCheckParts k (n + m) i 1 = true := by
  rw [dimerCheckParts, List.all_eq_true]
  intro j hj
  obtain rfl : j = i := by
    have := List.mem_range'_1.1 hj
    omega
  exact dimerSearch_of_parts h

/-! ### From the pentagons to the state -/

/-- `PTriangle.exists_outerAt`, with the direction `u` of the edge, the centre and the rotation of
the outer pentagon. -/
theorem PTriangle.exists_outerAt_frame {T : PTriangle} {i : Fin 3} {d a c : ℝ} {u : Circle}
    (o : ¬ T.IsObtuse) (h : T.OuterContact i) (hd : 0 < d)
    (hu : (T.P (i + 2)).center = (T.P (i + 1)).center + d * u)
    (ha : (T.P (i + 1)).rot ^ 5 = (u * Circle.exp a) ^ 5)
    (hc : (T.P (i + 2)).rot ^ 5 = (u * Circle.exp c) ^ 5) :
    ∃ w ∈ Set.Icc 0 (2 * Real.pi / 5), ∃ b, OuterAt d a c w b ∧ T.len i = d ∧
      T.len (i + 2) = ‖b‖ ∧ T.len (i + 1) = ‖b - d‖ ∧ T.area = d * b.im / 2 ∧
      (T.P i).center = (T.P (i + 1)).center + u * b ∧
      (T.P i).rot ^ 5 = (u * Circle.exp w) ^ 5 := by
  obtain ⟨w, hw, ew⟩ := exists_rot_angle (T.P i).rot u
  have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hun : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  set z := (T.P (i + 1)).center
  set b : ℂ := (u : ℂ)⁻¹ * ((T.P i).center - z) with hb
  have hB : (T.P i).center = z + u * b := by rw [hb]; field_simp; ring
  have iA := toSet_eq_image (P := T.P (i + 1)) (o := z) (z := 0) (by simp [z]) ha
  have iC := toSet_eq_image (P := T.P (i + 2)) (o := z) (z := d) (by rw [hu]; ring) hc
  have iB := toSet_eq_image hB ew
  obtain ⟨i3, i4, i5, i6, n1, n2, n3⟩ := fin_three_add i
  have hij (k l : Fin 3) (hkl : k ≠ l) : NonOverlap (T.P k) (T.P l) := T.disjoint_interior hkl
  -- The lengths and the area determine `b`, so it is the centre from `exists_outerAt`.
  obtain ⟨_, -, b', hb', l0, l2, l1, har⟩ := PTriangle.exists_outerAt o h ⟨hd, u, hu, ha, hc⟩
  have l2' : T.len (i + 2) = ‖b‖ := by
    unfold len; rw [i3, i4, hB, dist_eq_norm]
    simp [z]
  have l1' : T.len (i + 1) = ‖b - d‖ := by
    unfold len; rw [i5, i6, hB, hu, dist_eq_norm, ← norm_neg,
      show -(z + d * u - (z + u * b)) = u * (b - d) by ring, norm_mul, hun, one_mul]
  have har' : T.area = d * b.im / 2 := by
    have hu2 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      rw [← sq_norm_eq, hun, one_pow]
    have e1 : T.area = cross z (T.P (i + 2)).center (T.P i).center / 2 := by
      unfold area
      congr 1
      fin_cases i
      · exact (cross_rotate _ _ _).symm
      · exact cross_rotate _ _ _
      · rfl
    rw [e1, hu, hB]
    simp only [cross, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination d * b.im / 2 * hu2
  have e : b' = b := by
    have q1 := congrArg (· ^ 2) (l2.symm.trans l2')
    have q2 := congrArg (· ^ 2) (l1.symm.trans l1')
    simp only [sq_norm_eq, sub_re, sub_im, ofReal_re, ofReal_im] at q1 q2
    have q3 : b'.im = b.im := by
      refine mul_left_cancel₀ hd.ne' ?_
      linarith [har.symm.trans har']
    refine Complex.ext (mul_left_cancel₀ hd.ne' ?_) q3
    rw [q3] at q1 q2
    linarith
  rw [e] at hb'
  exact ⟨w, hw, b, ⟨nonOverlap_of_image iA iC (hij _ _ n1), nonOverlap_of_image iA iB (hij _ _ n2),
    nonOverlap_of_image iC iB (hij _ _ n3), touch_of_image iA iB h.1, touch_of_image iC iB h.2,
    hb'.im_pos, hb'.re_nonneg, hb'.re_le⟩, l0, l2', l1', har', hB, ew⟩

/-- The four pentagons in the frame of the shared edge. The centre of the outer pentagon of `T₀` is
`d - b'`, because its triangle is on the other side of the edge. -/
structure InFrame (f : ℂ ≃ᵢ ℂ) (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3)
    (d a c w w' : ℝ) (b b' : ℂ) : Prop where
  first : (T₁.P (i + 1)).toSet = f '' (atAngle 0 a).toSet
  second : (T₁.P (i + 2)).toSet = f '' (atAngle d c).toSet
  outer₁ : (T₁.P i).toSet = f '' (atAngle b w).toSet
  outer₀ : (T₀.P j).toSet = f '' (atAngle (d - b') (w' + Real.pi / 5)).toSet

/-- A rotation relative to `u` and relative to `-u`. -/
lemma neg_mul_exp_pow_five (u : Circle) (x : ℝ) :
    (-u * Circle.exp (x + Real.pi / 5)) ^ 5 = (u * Circle.exp x) ^ 5 := by
  have h1 : -u = u * Circle.exp Real.pi := by ext; simp
  have h2 : (Circle.exp Real.pi * Circle.exp (Real.pi / 5)) ^ 5 = 1 := by
    rw [← Circle.exp_add, show Real.pi + Real.pi / 5 = 2 * Real.pi / 5 * (3 : ℤ) by
      push_cast; ring, circle_exp_pow_five]
  rw [h1, Circle.exp_add, mul_mul_mul_comm, mul_pow (u * _), h2, mul_one]

/-- Every dimer pair with outside double contact on both sides gives such a state. -/
theorem PTriangle.exists_dimerState {T₁ T₀ : PTriangle} {i j : Fin 3} (h : IsDimerPair T₁ i T₀ j)
    (h1 : T₁.OuterContact i) (h0 : T₀.OuterContact j) :
    ∃ f d a c w w' b b', InFrame f T₁ i T₀ j d a c w w' b b' ∧ DimerState d a c w w' b b' ∧
      a ∈ Set.Icc 0 (2 * Real.pi / 5) ∧ c ∈ Set.Icc 0 (2 * Real.pi / 5) := by
  obtain ⟨o0, o1, ⟨⟨a1, a2⟩, hl⟩, ⟨-, hl'⟩, ha, ht⟩ := h
  obtain ⟨-, -, -, -, n1, n2, n3⟩ := fin_three_add i
  obtain ⟨a, haI, c, hcI, e⟩ := exists_edgeState (T₁.disjoint_interior n1)
  generalize dist (T₁.P (i + 1)).center (T₁.P (i + 2)).center = d at e
  obtain ⟨hd, u, hu, ea, ec⟩ := e
  obtain ⟨w, hw, b, hb, l0, l1, l2, area₁, cb, rb⟩ :=
    PTriangle.exists_outerAt_frame o1 h1 hd hu ea ec
  obtain ⟨w', hw', b', hb', l0', l1', l2', area₀, cb', rb'⟩ :=
    PTriangle.exists_outerAt_frame (u := -u) (a := c + Real.pi / 5) (c := a + Real.pi / 5) o0 h0 hd
      (by rw [a1, a2, hu]; simp) (by rw [a1, neg_mul_exp_pow_five, ec])
      (by rw [a2, neg_mul_exp_pow_five, ea])
  have hlen := PTriangle.len_mem o1 hl ha
  rw [l0] at hlen
  refine ⟨(Placed.mk (T₁.P (i + 1)).center u).isometry, d, a, c, w, w', b, b',
    ⟨toSet_eq_image (by simp) ea, toSet_eq_image (by rw [hu]; ring) ec, toSet_eq_image cb rb,
      toSet_eq_image ?_ ?_⟩,
    ⟨hlen.1, hlen.2, hw, hw', hb, hb', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, haI, hcI⟩
  · rw [cb', a1, hu]; push_cast [Circle.coe_neg]; ring
  · rw [rb', ← neg_mul_exp_pow_five (-u), neg_neg]
  · rw [← l1, ← l0]; exact hl _
  · rw [← l2, ← l0]; exact hl _
  · rw [← l1', ← l0']; exact hl' _
  · rw [← l2', ← l0']; exact hl' _
  · rw [← area₁]; exact T₁.aZero_lt_area o1
  · rw [← area₀]; exact T₀.aZero_lt_area o0
  · rw [← area₁]; exact ha
  · rw [← area₁, ← area₀]; exact ht

/-! ### From the state back to the pentagons -/

/-- Four pentagons are close to the ice-ray dimer, up to an isometry. The pentagon `A` points to
`C`, and `B` and `D` are the outer pentagons. -/
def IsNearSets (A C B D : Set ℂ) : Prop :=
  ∃ (f : ℂ ≃ᵢ ℂ) (t δ g ω ω' : ℝ) (b d : ℂ),
    |t| ≤ nearShift ∧ |δ| ≤ nearRadius ∧ 0 ≤ g ∧ g ≤ nearRadius ∧
    |ω| ≤ 2 * nearRadius ∧ |ω'| ≤ 2 * nearRadius ∧
    ‖b - gammaB t‖ ≤ 1 / 3 ∧ ‖d - gammaD t‖ ≤ 1 / 3 ∧
    B = f '' (nearB b ω).toSet ∧ D = f '' (nearB d ω').toSet ∧
    A = f '' (Placed.mk 0 1).toSet ∧ C = f '' (nearC t δ g).toSet

lemma IsNearSets.image {A C B D : Set ℂ} (h : IsNearSets A C B D) (e : ℂ ≃ᵢ ℂ) :
    IsNearSets (e '' A) (e '' C) (e '' B) (e '' D) := by
  obtain ⟨f, t, δ, g, ω, ω', b, d, h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨f.trans e, t, δ, g, ω, ω', b, d, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_⟩ <;>
    rw [Set.image_image] <;> rfl

lemma mirror_nearC (t δ g : ℝ) : (nearC t δ g).mirror = nearC (-t) (-δ) g :=
  Placed.ext (conj_nearC t δ g) (by simp [Placed.mirror, nearC, Circle.exp_neg])

lemma mirror_nearB (b : ℂ) (ω : ℝ) :
    (nearB b ω).mirror = nearB ((starRingEnd ℂ) b) (-ω) := by
  refine Placed.ext rfl ?_
  have : halfTurn⁻¹ = halfTurn := by
    ext; rw [Circle.coe_inv]; norm_num [halfTurn]
  simp only [Placed.mirror, nearB, mul_inv, Circle.exp_neg, this]

/-- By reflection, the outer pentagons may change their places. -/
lemma IsNearSets.swap {A C B D : Set ℂ} (h : IsNearSets A C B D) : IsNearSets A C D B := by
  obtain ⟨f, t, δ, g, ω, ω', b, d, h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl, rfl, rfl⟩ := h
  let e : ℂ ≃ᵢ ℂ := Complex.conjLIE.toIsometryEquiv
  have key (P : Placed) : f '' P.toSet = (e.trans f) '' P.mirror.toSet := by
    rw [Placed.mirror_toSet, Set.image_image]
    refine Set.image_congr fun z _ ↦ ?_
    change f z = f ((starRingEnd ℂ) ((starRingEnd ℂ) z))
    rw [conj_conj]
  refine ⟨e.trans f, -t, -δ, g, -ω', -ω, (starRingEnd ℂ) d, (starRingEnd ℂ) b, by rwa [abs_neg],
    by rwa [abs_neg], h3, h4, by rwa [abs_neg], by rwa [abs_neg], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← conj_gammaD, ← map_sub, Complex.norm_conj]
  · have e1 : gammaD (-t) = (starRingEnd ℂ) (gammaB t) := by
      have := congrArg (starRingEnd ℂ) (conj_gammaD (-t))
      rwa [conj_conj, neg_neg] at this
    rwa [e1, ← map_sub, Complex.norm_conj]
  · rw [key, mirror_nearB]
  · rw [key, mirror_nearB]
  · rw [key]; congr 2; exact Placed.ext (by simp [Placed.mirror]) (by simp [Placed.mirror])
  · rw [key, mirror_nearC]

lemma isNearIceRay_of_sets {T₁ T₀ : PTriangle} {i j : Fin 3}
    (h : IsNearSets (T₁.P (i + 1)).toSet (T₁.P (i + 2)).toSet (T₁.P i).toSet (T₀.P j).toSet ∨
      IsNearSets (T₁.P (i + 2)).toSet (T₁.P (i + 1)).toSet (T₁.P i).toSet (T₀.P j).toSet) :
    T₁.IsNearIceRay i T₀ j := by
  rcases h with h | h <;>
    obtain ⟨f, t, δ, g, ω, ω', b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  · exact ⟨f, t, δ, g, ω, ω', b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, .inl ⟨h11, h12⟩⟩
  · exact ⟨f, t, δ, g, ω, ω', b, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, .inr ⟨h12, h11⟩⟩

lemma halfTurn_eq : halfTurn = Circle.exp Real.pi := by
  ext; simp [halfTurn]

/-- What we use about an outer centre: the lengths of the edges of an attached triangle. -/
structure OuterLengths (d : ℝ) (b : ℂ) : Prop where
  left : 2 * kappa ≤ ‖b‖
  right : 2 * kappa ≤ ‖b - d‖
  left_le : ‖b‖ ≤ d
  right_le : ‖b - d‖ ≤ d
  im_pos : 0 < b.im

lemma OuterAt.lengths {d a c w : ℝ} {b : ℂ} (h : OuterAt d a c w b)
    (hS : SideCondition.attached.Holds d b) : OuterLengths d b := by
  refine ⟨?_, ?_, hS.1, hS.2, h.im_pos⟩
  · have := Placed.two_kappa_le_dist h.nAB
    rwa [dist_comm, dist_eq_norm, atAngle, atAngle, sub_zero] at this
  · have := Placed.two_kappa_le_dist h.nCB
    rwa [dist_comm, dist_eq_norm] at this

/-- The pentagons of a state are close to the ice-ray dimer, if `A` points to `C`. -/
lemma isNearSets_of_state {d a c w w' : ℝ} {b b' : ℂ} (hd : 0 < d)
    (hn : NonOverlap (atAngle 0 a) (atAngle d c)) (hb : OuterLengths d b) (hb' : OuterLengths d b')
    (hs : IsNearState d a c) (hw : IsUpright w a) (hw' : IsUpright w' (a + Real.pi / 5)) :
    IsNearSets (atAngle 0 a).toSet (atAngle d c).toSet (atAngle b w).toSet
      (atAngle (d - b') (w' + Real.pi / 5)).toSet := by
  obtain ⟨m, n, t, δ, g, ht, hδ, hg, hg', hq, hv⟩ := hs
  obtain ⟨m₁, ω, hω, e₁⟩ := hw
  obtain ⟨m₂, ω', hω', e₂⟩ := hw'
  -- the frame in which `A` has the rotation `0`
  obtain ⟨p, hp⟩ : ∃ p, p = a + 2 * Real.pi / 5 * m := ⟨_, rfl⟩
  rw [← hp] at hq hv
  obtain ⟨u, hu⟩ : ∃ u, u = unitAt (-p) := ⟨_, rfl⟩
  rw [← hu] at hv
  have hu1 : ‖u‖ = 1 := by rw [hu, unitAt]; exact Complex.norm_exp_ofReal_mul_I _
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by rw [← sq_norm_eq, hu1, one_pow]
  have hinv : (Circle.exp p : ℂ) * u = 1 := by
    rw [hu, unitAt, Circle.coe_exp, ← Complex.exp_add]; push_cast; simp
  have rot {x y : ℝ} (k : ℤ) (h : x = p + y + 2 * Real.pi / 5 * k) :
      Circle.exp x ^ 5 = (Circle.exp p * Circle.exp y) ^ 5 := by
    rw [h, Circle.exp_add, mul_pow, circle_exp_pow_five, mul_one, Circle.exp_add]
  have cen (z : ℂ) : z = 0 + (Circle.exp p : ℂ) * (u * z) := by
    rw [zero_add, ← mul_assoc, hinv, one_mul]
  have iA := toSet_eq_image (P := atAngle 0 a) (o := 0) (u := Circle.exp p) (z := 0) (θ := 0)
    (by simp [atAngle]) (rot (-m) (by rw [hp]; push_cast; ring))
  have iC := toSet_eq_image (P := atAngle d c) (o := 0) (u := Circle.exp p) (z := u * d) (θ := δ)
    (cen _) (rot (-n) (by push_cast; linarith))
  have iB := toSet_eq_image (P := atAngle b w) (o := 0) (u := Circle.exp p) (z := u * b)
    (θ := Real.pi + ω) (cen _) (rot (m₁ - m - 2) (by rw [hp, e₁]; push_cast; ring))
  have iD := toSet_eq_image (P := atAngle (d - b') (w' + Real.pi / 5)) (o := 0)
    (u := Circle.exp p) (z := u * (d - b')) (θ := Real.pi + ω') (cen _)
    (rot (m₂ - m - 1) (by rw [hp, e₂]; push_cast; ring))
  have eA : atAngle 0 0 = Placed.mk 0 1 := by rw [atAngle, Circle.exp_zero]
  have eC : atAngle (u * d) δ = nearC t δ g :=
    Placed.ext (by rw [← hv, mul_comm]; rfl) rfl
  have eB (z : ℂ) (x : ℝ) : atAngle z (Real.pi + x) = nearB z x := by
    rw [atAngle, nearB, halfTurn_eq, Circle.exp_add]
  rw [eA] at iA
  rw [eC] at iC
  rw [eB] at iB iD
  have hg0 : 0 ≤ g := gap_nonneg ht hg (nonOverlap_of_image iA iC hn)
  have hv' : u * d = (nearC t δ g).center := by rw [← hv, mul_comm]
  have nv : ‖u * (d : ℂ)‖ = d := by
    rw [norm_mul, hu1, one_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have nm (z : ℂ) : ‖u * z‖ = ‖z‖ := by rw [norm_mul, hu1, one_mul]
  refine ⟨_, t, δ, g, ω, ω', _, _, ht, hδ, hg0, hg', hω, hω', ?_, ?_, iB, iD, iA, iC⟩
  · refine norm_sub_gammaB_le hv' ht hδ hg0 hg' ?_ ?_ ?_ ?_ ?_
    · rw [nm]; exact hb.left
    · rw [← mul_sub, nm]; exact hb.right
    · rw [nv, nm]; exact hb.left_le
    · rw [← mul_sub, nm, nv]; exact hb.right_le
    · have : cross 0 (u * d) (u * b) = d * b.im := by
        simp only [cross, mul_re, mul_im, ofReal_re, ofReal_im, zero_re, zero_im]
        linear_combination d * b.im * hu2
      rw [this]; exact mul_pos hd hb.im_pos
  · refine norm_sub_gammaD_le hv' ht hδ hg0 hg' ?_ ?_ ?_ ?_ ?_
    · rw [nm, norm_sub_rev]; exact hb'.right
    · rw [← mul_sub, nm, sub_sub_cancel_left, norm_neg]; exact hb'.left
    · rw [nv, nm, norm_sub_rev]; exact hb'.right_le
    · rw [← mul_sub, nm, nv, sub_sub_cancel_left, norm_neg]; exact hb'.left_le
    · have : cross 0 (u * (d - b')) (u * d) = d * b'.im := by
        simp only [cross, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_re, zero_im]
        linear_combination d * b'.im * hu2
      rw [this]; exact mul_pos hd hb'.im_pos

theorem PTriangle.isNearIceRay_of_isNearPair {T₁ T₀ : PTriangle} {i j : Fin 3} {f : ℂ ≃ᵢ ℂ}
    {d a c w w' : ℝ} {b b' : ℂ} {z : Bool} (h : InFrame f T₁ i T₀ j d a c w w' b b')
    (H : DimerState d a c w w' b b') (hz : IsNearPair z d a c w w') : T₁.IsNearIceRay i T₀ j := by
  have hd : 0 < d := by linarith [H.le_len]
  have L₁ := H.outer₁.lengths H.side₁
  have L₀ := H.outer₀.lengths H.side₀
  apply isNearIceRay_of_sets
  rw [h.first, h.second, h.outer₁, h.outer₀]
  cases z with
  | false =>
    exact .inl ((isNearSets_of_state hd H.outer₁.nAC L₁ L₀ hz.1 hz.2.1 hz.2.2).image f)
  | true =>
    obtain ⟨h1, ⟨m, ω, h2, h3⟩, h4⟩ := hz
    -- the same from the other side of the edge
    have key := isNearSets_of_state (w' := w) hd H.outer₀.nAC L₀ L₁ h1 h4
      ⟨m - 1, ω, h2, by rw [h3]; push_cast; ring⟩
    let r : ℂ ≃ᵢ ℂ := (Placed.mk d (-1)).isometry
    have e1 : (atAngle d c).toSet = r '' (atAngle 0 (c + Real.pi / 5)).toSet :=
      toSet_eq_image (by simp [atAngle])
        (by rw [neg_mul_exp_pow_five, one_mul]; rfl)
    have e2 : (atAngle 0 a).toSet = r '' (atAngle d (a + Real.pi / 5)).toSet :=
      toSet_eq_image (by simp [atAngle])
        (by rw [neg_mul_exp_pow_five, one_mul]; rfl)
    have e3 : (atAngle (d - b') (w' + Real.pi / 5)).toSet = r '' (atAngle b' w').toSet :=
      toSet_eq_image (by simp [atAngle, sub_eq_add_neg])
        (by rw [← neg_mul_exp_pow_five (-1), neg_neg, one_mul]; rfl)
    have e4 : (atAngle b w).toSet = r '' (atAngle (d - b) (w + Real.pi / 5)).toSet :=
      toSet_eq_image (by simp [atAngle])
        (by rw [neg_mul_exp_pow_five, one_mul]; rfl)
    rw [e1, e2, e3, e4]
    exact .inr ((key.image r).image f).swap

/-- The field `near_ice_ray`, if the search succeeds. -/
theorem near_ice_ray_of_search {k n : ℕ}
    (h : ∀ i < 2 ^ k, EdgeBox.full.dimerCheckParts k n i 1 = true) (T₁ : PTriangle) (i : Fin 3)
    (T₀ : PTriangle) (j : Fin 3) (hp : IsDimerPair T₁ i T₀ j) (h1 : T₁.OuterContact i)
    (h0 : T₀.OuterContact j) : T₁.IsNearIceRay i T₀ j := by
  obtain ⟨f, d, a, c, w, w', b, b', hf, H, ha, hc⟩ := PTriangle.exists_dimerState hp h1 h0
  obtain ⟨z, hz⟩ := EdgeBox.isNearPair_of_search (EdgeBox.full_mem H.le_len H.len_le ha hc)
    ⟨by decide, by decide⟩ (EdgeBox.dimerSearch_of_parts h) H
  exact PTriangle.isNearIceRay_of_isNearPair hf H hz

end PentagonPacking
