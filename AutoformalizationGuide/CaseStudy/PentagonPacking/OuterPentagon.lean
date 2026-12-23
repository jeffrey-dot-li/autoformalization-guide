/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Contact

/-!
# Moving the outer pentagon of a triangle

Stages 1 and 2 of Section 6 of Hales–Kusner (v010) fix two pentagons `A` and `C` and decrease
the area of the triangle by moving the third pentagon `B`, while the edge between `A` and `C`
remains a longest edge. We prove that such a motion exists unless `B` touches both `A` and `C`,
or `B` is in the exceptional position which the paper excludes by a computation.

* `Outer s A B C`: the admissible positions. The sign `s` is `1` if `A, C, B` are in
  counterclockwise order and `-1` otherwise, so that `A` and `C` have symmetric roles.
* `Outer.improve_of_not_locked`: `B` touches at most `A`, and can be rotated freely.
* `Outer.improve_of_locked`: `B` is locked to `A`, and the edge `AC` is strictly longest.
* `Outer.improve_or_exceptional`: `B` is locked to `A`, and the triangle is subcritical.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology

/-- The determinant of two vectors. -/
def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma cross_eq_det (a b c : ℂ) : cross a b c = det (b - a) (c - a) := by simp [cross, det]

lemma dist_sq_eq_dot (z w : ℂ) : dist z w ^ 2 = dot (z - w) (z - w) := by
  rw [dist_eq_norm, dot_self]

lemma dot_comm (z w : ℂ) : dot z w = dot w z := by unfold dot; ring

/-- The product formula for the decomposition of `v` and `w` along `z` and its normal. -/
lemma dot_self_mul_dot (z v w : ℂ) :
    dot z z * dot v w = dot z v * dot z w + det z v * det z w := by unfold dot det; ring

lemma dot_self_mul_det (z v w : ℂ) :
    dot z z * det v w = dot z v * det z w - det z v * dot z w := by unfold dot det; ring

/-- The pentagon `B` is an admissible third pentagon for the pentagons `A` and `C`: there is no
overlap, `B` is on the side of `AC` given by the sign `s`, the edge `AC` is a longest edge, and
the angle at `B` is not obtuse. -/
structure Outer (s : ℝ) (A B C : Placed) : Prop where
  sign : s = 1 ∨ s = -1
  nAB : NonOverlap A B
  nBC : NonOverlap B C
  nAC : NonOverlap A C
  pos : 0 < s * cross A.center C.center B.center
  acute : 0 ≤ dot (A.center - B.center) (C.center - B.center)
  leA : dot (B.center - A.center) (B.center - A.center) ≤
    dot (C.center - A.center) (C.center - A.center)
  leC : dot (B.center - C.center) (B.center - C.center) ≤
    dot (C.center - A.center) (C.center - A.center)

lemma NonOverlap.le_dot {P Q : Placed} (h : NonOverlap P Q) :
    4 * kappa ^ 2 ≤ dot (Q.center - P.center) (Q.center - P.center) := by
  have h1 := Placed.two_kappa_le_dist h
  rw [← dist_sq_eq_dot, dist_comm]
  have := kappa_pos
  nlinarith

lemma four_kappa_sq_gt : 2.617 < 4 * kappa ^ 2 := by nlinarith [kappa_bounds.1]

namespace Outer

variable {s : ℝ} {A B C : Placed}

lemma symm (h : Outer s A B C) : Outer (-s) C B A := by
  have e (z w : ℂ) : dot (z - w) (z - w) = dot (w - z) (w - z) := by simp [dot]; ring
  refine ⟨by rcases h.sign with h | h <;> simp [h], h.nBC.symm, h.nAB.symm, h.nAC.symm, ?_, ?_,
    ?_, ?_⟩
  · have := h.pos
    have e2 : cross C.center A.center B.center = -cross A.center C.center B.center := by
      unfold cross; ring
    rw [e2]; linarith
  · rw [dot_comm]; exact h.acute
  · rw [e A.center]; exact h.leC
  · rw [e A.center]; exact h.leA

lemma area_symm : -s * cross C.center A.center B.center = s * cross A.center C.center B.center := by
  unfold cross; ring

lemma eventually_lt_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (h : x < f 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x < f t :=
  nhdsWithin_le_nhds ((isOpen_lt continuous_const hf).mem_nhds h)

/-- For small `t > 0`, `x + 2 t d + t² q ≤ y`. -/
lemma eventually_quad_le {x y d q : ℝ} (h : x ≤ y) (hd : d < 0 ∨ x < y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + 2 * t * d + t ^ 2 * q ≤ y := by
  rcases hd with hd | hd
  · have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < -(2 * d + t * q) :=
      eventually_lt_of_continuous (by fun_prop) (by linarith)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    nlinarith [mul_pos ht0' ht]
  · have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, -y < -(x + 2 * t * d + t ^ 2 * q) :=
      eventually_lt_of_continuous (by fun_prop) (by simpa using hd)
    exact h1.mono fun t ht ↦ by linarith

/-- If `AC` is shorter than `κ √8`, then the angle at `B` is acute. -/
lemma acute_pos (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2) :
    0 < dot (A.center - B.center) (C.center - B.center) := by
  have h1 := h.nAB.le_dot
  have h2 := h.nBC.symm.le_dot
  have e : 2 * dot (A.center - B.center) (C.center - B.center) =
      dot (B.center - A.center) (B.center - A.center) +
      dot (B.center - C.center) (B.center - C.center) -
      dot (C.center - A.center) (C.center - A.center) := by simp [dot]; ring
  linarith

/-- A small translation of `B` in a direction `v` which decreases the area. -/
lemma eventually_shift (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2) {v : ℂ}
    (h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap A (B.shift ((t : ℂ) * v)))
    (h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap (B.shift ((t : ℂ) * v)) C)
    (hv : s * det (C.center - A.center) v < 0)
    (hA : dot v (B.center - A.center) < 0 ∨ dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center))
    (hC : dot v (B.center - C.center) < 0 ∨ dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center)) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have e (t : ℝ) : s * cross A.center C.center (B.center + t * v) =
      s * cross A.center C.center B.center + t * (s * det (C.center - A.center) v) := by
    simp [cross, det]; ring
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < s * cross A.center C.center (B.center + t * v) :=
    eventually_lt_of_continuous (by simp only [e]; fun_prop) (by simpa using h.pos)
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < dot (A.center - (B.center + t * v)) (C.center - (B.center + t * v)) :=
    eventually_lt_of_continuous (by fun_prop) (by simpa using h.acute_pos hL)
  have e5 (t : ℝ) (z : ℂ) : dot (B.center + t * v - z) (B.center + t * v - z) =
      dot (B.center - z) (B.center - z) + 2 * t * dot v (B.center - z) + t ^ 2 * dot v v := by
    simp [dot]; ring
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := (h1.and (h2.and (h3.and (h4.and
    ((eventually_quad_le (q := dot v v) h.leA hA).and
      ((eventually_quad_le (q := dot v v) h.leC hC).and self_mem_nhdsWithin)))))).exists
  refine ⟨B.shift (t * v), ⟨h.sign, a1, a2, h.nAC, a3, a4.le, ?_, ?_⟩, ?_⟩
  · rw [Placed.shift_center, e5]; exact a5
  · rw [Placed.shift_center, e5]; exact a6
  · rw [Placed.shift_center, e]
    have : 0 < t := a7
    nlinarith [mul_neg_of_pos_of_neg this hv]

lemma eventually_shift_not_touch {P Q : Placed} (h : ¬ Touch P Q) (v : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch P (Q.shift ((t : ℂ) * v)) := by
  have := eventually_not_touch (X := ℝ) (c := fun _ ↦ P.center) (r := fun _ ↦ P.rot)
    (c' := fun t ↦ Q.center + (t : ℂ) * v) (r' := fun _ ↦ Q.rot) (x := 0) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using h)
  exact nhdsWithin_le_nhds this

/-- If `B` touches neither `A` nor `C`, move it towards the line `AC`. -/
lemma improve_of_free (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2)
    (h1 : ¬ Touch A B) (h2 : ¬ Touch B C) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hs : s * s = 1 := by rcases h.sign with h | h <;> simp [h]
  have hpos := h.pos
  have hLpos : 0 < dot (C.center - A.center) (C.center - A.center) := by
    linarith [h.nAC.le_dot, four_kappa_sq_gt]
  refine h.eventually_shift hL (v := (-s : ℝ) * (I * (C.center - A.center)))
    ((eventually_shift_not_touch h1 _).mono fun t ht ↦ nonOverlap_of_not_touch ht)
    ((eventually_shift_not_touch (fun h ↦ h2 h.symm) _).mono fun t ht ↦
      (nonOverlap_of_not_touch ht).symm) ?_ (.inl ?_) (.inl ?_)
  · have : s * det (C.center - A.center) ((-s : ℝ) * (I * (C.center - A.center))) =
        -(s * s) * dot (C.center - A.center) (C.center - A.center) := by simp [det, dot]; ring
    rw [this, hs]; linarith
  · have : dot ((-s : ℝ) * (I * (C.center - A.center))) (B.center - A.center) =
        -(s * cross A.center C.center B.center) := by simp [cross, dot]; ring
    rw [this]; linarith
  · have : dot ((-s : ℝ) * (I * (C.center - A.center))) (B.center - C.center) =
        -(s * cross A.center C.center B.center) := by simp [cross, dot]; ring
    rw [this]; linarith

/-- If `B` does not touch `C` and is not locked to `A`, rotate it out of contact and then move
it towards the line `AC`. -/
theorem improve_of_not_locked (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2)
    (h1 : ∀ n, ¬ LockedBy n A B) (h2 : ¬ Touch B C) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  obtain ⟨ε, -, hε⟩ := exists_rotation_of_not_locked h.nAB h1
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch C (B.turn (ε * t)) := by
    refine nhdsWithin_le_nhds (eventually_not_touch (X := ℝ) (c := fun _ ↦ C.center)
      (r := fun _ ↦ C.rot) (c' := fun _ ↦ B.center) (r' := fun t ↦ Circle.exp (ε * t) * B.rot)
      (x := 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_)
    simpa using fun h ↦ h2 h.symm
  obtain ⟨t, a1, a2⟩ := (hε.and h3).exists
  exact improve_of_free (B := B.turn (ε * t)) ⟨h.sign, nonOverlap_of_not_touch a1,
    (nonOverlap_of_not_touch a2).symm, h.nAC, h.pos, h.acute, h.leA, h.leC⟩ hL a1
    fun h ↦ a2 h.symm

/-- A translation along the line which separates `A` from `B`. -/
lemma eventually_slide (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2) {n : ℂ}
    (hn : Sep n A B) (h2 : ¬ Touch B C) (r : ℝ)
    (hv : s * det (C.center - A.center) (r * (I * n)) < 0)
    (hA : dot (r * (I * n)) (B.center - A.center) < 0 ∨
      dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center))
    (hC : dot (r * (I * n)) (B.center - C.center) < 0 ∨
      dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center)) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  refine h.eventually_shift hL (Eventually.of_forall fun t ↦ ?_)
    ((eventually_shift_not_touch (fun h ↦ h2 h.symm) _).mono fun t ht ↦
      (nonOverlap_of_not_touch ht).symm) hv hA hC
  have := hn.shift (v := 0) (w := (t : ℂ) * (r * (I * n)))
    (by have : dot n ((t : ℂ) * (r * (I * n)) - 0) = 0 := by simp [dot]; ring
        exact this.ge)
  rw [Placed.shift_zero] at this
  exact this.nonOverlap

/-- If `B` is locked to `A`, the edge `AC` is strictly longest, and the height of the triangle
is less than `2κ`, then `B` can slide along `A` towards the line `AC`. -/
theorem improve_of_locked (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2) {n : ℂ}
    (hn : Sep n A B) (h2 : ¬ Touch B C)
    (hX : (s * cross A.center C.center B.center) ^ 2 <
      4 * kappa ^ 2 * dot (C.center - A.center) (C.center - A.center))
    (hA : dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center))
    (hC : dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center)) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hs : s * s = 1 := by rcases h.sign with h | h <;> simp [h]
  have hLpos : 0 < dot (C.center - A.center) (C.center - A.center) := by
    linarith [h.nAC.le_dot, four_kappa_sq_gt]
  have hnn : dot n n = 1 := by rw [dot_self, hn.1]; norm_num
  have h3 := hn.two_kappa_le
  set z := C.center - A.center
  set w := B.center - A.center
  -- The separating line is not parallel to `AC`, because the height is less than `2κ`.
  have hN : dot z n ≠ 0 := by
    intro h0
    have e1 := dot_self_mul_dot z n w
    have e2 := dot_self_mul_dot z n n
    rw [h0, zero_mul, zero_add] at e1 e2
    rw [hnn, mul_one] at e2
    rw [cross_eq_det] at hX
    have e3 : (s * det z w) ^ 2 = det z w ^ 2 := by rw [mul_pow, pow_two s, hs, one_mul]
    change (s * det z w) ^ 2 < _ at hX
    rw [e3] at hX
    have h4 : 4 * kappa ^ 2 ≤ dot n w ^ 2 := by nlinarith [kappa_pos]
    have h5 : dot z z * (dot z z * dot n w ^ 2) = dot z z * det z w ^ 2 := by
      calc _ = (dot z z * dot n w) ^ 2 := by ring
        _ = (det z n * det z n) * det z w ^ 2 := by rw [e1]; ring
        _ = _ := by rw [← e2]
    have h6 := mul_left_cancel₀ hLpos.ne' h5
    nlinarith
  refine h.eventually_slide hL hn h2 (-s * dot z n) ?_ (.inr hA) (.inr hC)
  have : s * det z ((-s * dot z n : ℝ) * (I * n)) = -(s * s) * dot z n ^ 2 := by
    simp [det, dot]; ring
  rw [this, hs]
  have := sq_pos_of_ne_zero hN
  linarith

/-- If `B` is locked to `A` and does not touch `C`, and the triangle is not too large, then `B`
can slide along `A` towards the line `AC`, except in the case where the edges `AB` and `AC` have
the same length and the slide does not shorten `AB`. -/
theorem improve_or_exceptional (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) ≤ 4.41) {n : ℂ}
    (hn : Sep n A B) (h2 : ¬ Touch B C)
    (hX : (s * cross A.center C.center B.center) ^ 2 <
      4 * kappa ^ 2 * dot (C.center - A.center) (C.center - A.center)) :
    (∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center) ∨
    (dot (B.center - A.center) (B.center - A.center) =
      dot (C.center - A.center) (C.center - A.center) ∧
      det (B.center - A.center) n * det (B.center - A.center) (C.center - A.center) ≤ 0) := by
  have hs : s * s = 1 := by rcases h.sign with h | h <;> simp [h]
  have hk := four_kappa_sq_gt
  have hLm := h.nAC.le_dot
  have hLpos : 0 < dot (C.center - A.center) (C.center - A.center) := by linarith
  have hnn : dot n n = 1 := by rw [dot_self, hn.1]; norm_num
  have h3 := hn.two_kappa_le
  have hpos := h.pos
  have hBC := h.nBC.symm.le_dot
  have hA := h.leA
  have eBC : dot (B.center - C.center) (B.center - C.center) =
      dot (B.center - A.center) (B.center - A.center) + dot (C.center - A.center)
        (C.center - A.center) - 2 * dot (C.center - A.center) (B.center - A.center) := by
    simp [dot]; ring
  rw [cross_eq_det] at hX hpos
  have ew : B.center - C.center = (B.center - A.center) - (C.center - A.center) := by ring
  set z := C.center - A.center
  set w := B.center - A.center
  set L := dot z z
  set X := s * det z w with hXdef
  set P := dot z w
  set N₁ := dot z n
  set N₂ := s * det z n with hN₂
  have hk0 := kappa_pos
  have hPL : P ≤ L - 2 * kappa ^ 2 := by linarith
  -- The height and the projection of `AB` to `AC` are less than `2κ`.
  have hP0 : 0 < P := by linarith [h.leC, h.nAB.le_dot]
  have hP2 : P ^ 2 < 4 * kappa ^ 2 * L := by nlinarith
  have e1 : L * dot n w = N₁ * P + N₂ * X := by
    rw [dot_self_mul_dot z n w, hXdef, hN₂]; linear_combination (-(det z n * det z w)) * hs
  have e2 : L = N₁ ^ 2 + N₂ ^ 2 := by
    have := dot_self_mul_dot z n n
    rw [hnn, mul_one] at this
    change L = _ at this
    rw [this, hN₂]; linear_combination (-(det z n ^ 2)) * hs
  have hsum : 2 * kappa * L ≤ N₁ * P + N₂ * X := by rw [← e1]; nlinarith
  -- Hence both components of the normal are positive.
  have aux {x y p q : ℝ} (hxy : L = x ^ 2 + y ^ 2) (hq0 : 0 < q) (hp0 : 0 < p)
      (hq : q ^ 2 < 4 * kappa ^ 2 * L) (hle : 2 * kappa * L ≤ x * p + y * q) : 0 < x := by
    by_contra! hx
    have h5 : 2 * kappa * L ≤ y * q := by nlinarith
    have h6 : (2 * kappa * L) ^ 2 ≤ (y * q) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 : (y * q) ^ 2 ≤ L * q ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) (sq_nonneg q)
    nlinarith [mul_lt_mul_of_pos_left hq hLpos]
  have hN1 : 0 < N₁ := aux e2 hpos hP0 hX hsum
  have hN2 : 0 < N₂ := aux (by rw [e2]; ring) hP0 hpos hP2 (by linarith)
  have hv : s * det z ((-s : ℝ) * (I * n)) < 0 := by
    have : s * det z ((-s : ℝ) * (I * n)) = -(s * s) * dot z n := by simp [det, dot]; ring
    rw [this, hs]; linarith
  have hvw (u : ℂ) : L * dot ((-s : ℝ) * (I * n)) u = N₂ * dot z u - N₁ * (s * det z u) := by
    rw [dot_self_mul_dot z _ u, hN₂]; simp only [N₁]; simp [det, dot]; ring
  have hvC : dot ((-s : ℝ) * (I * n)) (B.center - C.center) < 0 := by
    have h5 := hvw (B.center - C.center)
    have h6 : dot z (B.center - C.center) = P - L := by rw [ew, dot_sub]
    have h7 : s * det z (B.center - C.center) = X := by rw [ew, hXdef]; congr 1; simp [det]; ring
    rw [h6, h7] at h5
    have h8 : N₂ * (P - L) < 0 := mul_neg_of_pos_of_neg hN2 (by nlinarith)
    have h9 := mul_pos hN1 hpos
    by_contra! h10
    nlinarith [mul_nonneg hLpos.le h10]
  by_cases hcase : dot ((-s : ℝ) * (I * n)) w < 0 ∨ dot w w < L
  · exact .inl (h.eventually_slide (by nlinarith) hn h2 (-s) hv hcase (.inl hvC))
  · push Not at hcase
    refine .inr ⟨le_antisymm hA hcase.2, ?_⟩
    have h5 := hvw w
    have h6 : 0 ≤ N₂ * P - N₁ * X := by rw [← h5]; exact mul_nonneg hLpos.le hcase.1
    have h7 : L * (det w n * det w z) = -(X * (N₂ * P - N₁ * X)) := by
      have e3 := dot_self_mul_det z w n
      have e4 : det w z = -det z w := by unfold det; ring
      rw [← mul_assoc, e3, e4, hXdef, hN₂]
      linear_combination (det z w * (P * det z n - det z w * N₁)) * hs
    have h8 := mul_nonneg hpos.le h6
    by_contra! h9
    nlinarith [mul_pos hLpos h9]

end Outer

end PentagonPacking
