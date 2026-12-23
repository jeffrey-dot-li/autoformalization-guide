/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerTheorem

/-!
# Motions of the central triangle

Appendix B of Hales–Kusner (v010) prepares the calculations of Section 5. There the pentagon `B` of
the central triangle is moved, while the pentagons `A` and `C`, which it shares with another
triangle, are fixed. The motions must preserve a bound on an edge from below, which is not
required in `AcuteTriangle.lean`. This file contains the motions of `B` and the resulting
positions of least area.

* `Apex.improve_circle`: a rotation of `B` around the centre of `A`.
* `Apex.improve_slide`: a translation of `B` along a line which separates it from `A`.
* `Apex.exists_central`: the reduction for pseudo-dimers (Lemmas 5.1 and 5.2).
* `Apex.exists_jammed`: the reduction for the calculation `large`.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

namespace Apex

variable {s : ℝ} {A B C : Placed}

/-- The assumptions on the shared edge `AC` and on the area, under which the triangle has no right
angle. -/
structure Small (s : ℝ) (A B C : Placed) : Prop where
  lt_len : 1.72 ^ 2 ≤ dot (C.center - A.center) (C.center - A.center)
  len_lt : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2
  area_lt : s * cross A.center C.center B.center < 2 * kappa * 1.72

lemma Small.symm (h : Small s A B C) : Small (-s) C B A :=
  ⟨by rw [dot_sub_comm]; exact h.lt_len, by rw [dot_sub_comm]; exact h.len_lt,
    by rw [Outer.area_symm]; exact h.area_lt⟩

lemma Small.mono (h : Small s A B C) {B' : Placed}
    (h' : s * cross A.center C.center B'.center ≤ s * cross A.center C.center B.center) :
    Small s A B' C := ⟨h.lt_len, h.len_lt, h'.trans_lt h.area_lt⟩

/-- The angle at `A` is acute. -/
lemma Small.acuteA (hS : Small s A B C) (h : Apex s A B C) :
    0 < dot (B.center - A.center) (C.center - A.center) := by
  refine h.angA.lt_of_ne' fun h0 ↦ ?_
  have e := dot_self_mul_dot (C.center - A.center) (B.center - A.center) (B.center - A.center)
  rw [dot_comm (C.center - A.center) (B.center - A.center), h0, ← cross_eq_det] at e
  have h1 := h.nAB.le_dot
  have h2 := hS.lt_len
  have hk := kappa_pos
  have h3 : cross A.center C.center B.center * cross A.center C.center B.center =
      (s * cross A.center C.center B.center) ^ 2 := by
    rcases h.sign with rfl | rfl <;> ring
  have h4 := pow_lt_pow_left₀ hS.area_lt h.pos.le two_ne_zero
  have h5 := mul_le_mul h2 h1 (by positivity) (le_trans (by norm_num) h2)
  rw [e, h3] at h5
  nlinarith

lemma Small.acuteC (hS : Small s A B C) (h : Apex s A B C) :
    0 < dot (A.center - C.center) (B.center - C.center) := by
  rw [dot_comm]; exact hS.symm.acuteA h.symm

lemma Small.acuteB (hS : Small s A B C) (h : Apex s A B C) :
    0 < dot (A.center - B.center) (C.center - B.center) := by
  have h1 := h.nAB.le_dot
  have h2 := h.nBC.symm.le_dot
  have h3 := hS.len_lt
  simp only [dot, sub_re, sub_im] at h1 h2 h3 ⊢; linarith

/-- A motion of `B` preserves `Apex` for a short time, if there is no overlap. -/
lemma eventually_path (h : Apex s A B C) (hS : Small s A B C) {c : ℝ → ℂ} (hc : Continuous c)
    (h0 : c 0 = B.center) {r : Circle} : ∀ᶠ t : ℝ in 𝓝[>] 0,
      NonOverlap A ⟨c t, r⟩ → NonOverlap ⟨c t, r⟩ C → Apex s A ⟨c t, r⟩ C := by
  have h1 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    s * cross A.center C.center (c t)) (by unfold cross; fun_prop) (by rw [h0]; exact h.pos)
  have h2 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (c t - A.center) (C.center - A.center)) (by fun_prop) (by rw [h0]; exact hS.acuteA h)
  have h3 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center - c t) (C.center - c t)) (by fun_prop) (by rw [h0]; exact hS.acuteB h)
  have h4 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center - C.center) (c t - C.center)) (by fun_prop) (by rw [h0]; exact hS.acuteC h)
  filter_upwards [h1, h2, h3, h4] with t a1 a2 a3 a4 b1 b2
  exact ⟨h.sign, b1, b2, h.nAC, a1, a2.le, a3.le, a4.le⟩

/-- If `B` touches neither `A` nor `C`, then a rotation around the centre of `A` towards `C`
decreases the area and the distance from `C`. The path is parametrized by rational functions. -/
lemma improve_circle (h : Apex s A B C) (hS : Small s A B C) (h1 : ¬ Touch A B)
    (h2 : ¬ Touch C B) :
    ∃ B', Apex s A B' C ∧ B'.rot = B.rot ∧
      dot (B'.center - A.center) (B'.center - A.center) =
        dot (B.center - A.center) (B.center - A.center) ∧
      dot (B'.center - C.center) (B'.center - C.center) <
        dot (B.center - C.center) (B.center - C.center) ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hs : s * s = 1 := by rcases h.sign with h | h <;> simp [h]
  set u := B.center - A.center with hu
  set z := C.center - A.center with hz
  have hP : 0 < dot u z := hS.acuteA h
  have hX : 0 < s * det z u := by have := h.pos; rwa [cross_eq_det] at this
  let c : ℝ → ℂ := fun t ↦ A.center + (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) * u -
    ((2 * t / (1 + t ^ 2) * s : ℝ) : ℂ) * (I * u))
  have hden (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  have hc : Continuous c := by
    have a1 : Continuous fun t : ℝ ↦ (1 - t ^ 2) / (1 + t ^ 2) := by
      fun_prop (disch := exact hden _)
    have a2 : Continuous fun t : ℝ ↦ 2 * t / (1 + t ^ 2) * s := by
      fun_prop (disch := exact hden _)
    fun_prop
  have h0 : c 0 = B.center := by simp [c, hu]
  have n1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch A ⟨c t, B.rot⟩ :=
    nhdsWithin_le_nhds (eventually_not_touch (X := ℝ) (c := fun _ ↦ A.center)
      (r := fun _ ↦ A.rot) (c' := c) (r' := fun _ ↦ B.rot) (x := 0) continuous_const
      continuous_const hc continuous_const (by rw [h0]; exact h1))
  have n2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch C ⟨c t, B.rot⟩ :=
    nhdsWithin_le_nhds (eventually_not_touch (X := ℝ) (c := fun _ ↦ C.center)
      (r := fun _ ↦ C.rot) (c' := c) (r' := fun _ ↦ B.rot) (x := 0) continuous_const
      continuous_const hc continuous_const (by rw [h0]; exact h2))
  have n3 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    s * det z u - t * dot u z) (by fun_prop) (by simpa using hX)
  obtain ⟨t, a1, a2, a3, a4, ht⟩ := ((h.eventually_path hS hc h0 (r := B.rot)).and
    (n1.and (n2.and (n3.and self_mem_nhdsWithin)))).exists
  have ht : 0 < t := ht
  have hd : 0 < 1 + t ^ 2 := by positivity
  have ec : c t - A.center = ((1 - t ^ 2) / (1 + t ^ 2) : ℝ) * u -
    ((2 * t / (1 + t ^ 2) * s : ℝ) : ℂ) * (I * u) := by simp only [c]; ring
  have e1 : dot (c t - A.center) (c t - A.center) = dot u u := by
    have : dot (c t - A.center) (c t - A.center) =
        (((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 * (s * s)) * dot u u := by
      rw [ec]; simp only [dot, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [this, hs]; field_simp; ring
  have e2 : dot z (c t - A.center) - dot u z = 2 * t / (1 + t ^ 2) *
      (s * det z u - t * dot u z) := by
    have : dot z (c t - A.center) = (1 - t ^ 2) / (1 + t ^ 2) * dot u z +
        2 * t / (1 + t ^ 2) * (s * det z u) := by
      rw [ec]; simp only [dot, det, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re,
        ofReal_im]; ring
    rw [this]; field_simp; ring
  have e3 : s * det z (c t - A.center) = (1 - t ^ 2) / (1 + t ^ 2) * (s * det z u) -
      2 * t / (1 + t ^ 2) * dot u z := by
    have : s * det z (c t - A.center) = (1 - t ^ 2) / (1 + t ^ 2) * (s * det z u) -
        2 * t / (1 + t ^ 2) * dot u z * (s * s) := by
      rw [ec]; simp only [dot, det, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re,
        ofReal_im]; ring
    rw [this, hs, mul_one]
  have e4 (w : ℂ) : dot (w - C.center) (w - C.center) =
      dot (w - A.center) (w - A.center) + dot z z - 2 * dot z (w - A.center) := by
    rw [hz]; simp [dot]; ring
  have hq : 0 < 2 * t / (1 + t ^ 2) := by positivity
  refine ⟨⟨c t, B.rot⟩, a1 (nonOverlap_of_not_touch a2) (nonOverlap_of_not_touch a3).symm, rfl,
    e1, ?_, ?_⟩
  · change dot (c t - C.center) (c t - C.center) < _
    rw [e4, e4 B.center, e1, ← hu, dot_comm z u]
    have := mul_pos hq a4
    linarith
  · change s * cross A.center C.center (c t) < _
    rw [cross_eq_det, cross_eq_det, ← hz, ← hu, e3]
    have h5 : (1 - t ^ 2) / (1 + t ^ 2) ≤ 1 := by rw [div_le_one hd]; nlinarith
    have := mul_pos hq hP
    nlinarith [mul_le_mul_of_nonneg_right h5 hX.le]

/-- If `B` does not touch `C`, then it can slide along a line which separates it from `A`, such
that the area decreases. This line is not parallel to `AC`, because then the height would be at
least `2 κ`. -/
lemma improve_slide (h : Apex s A B C) (hS : Small s A B C) {n : ℂ} (hn : Sep n A B)
    (h2 : ¬ Touch C B) : ∃ v : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, Apex s A (B.shift ((t : ℂ) * v)) C ∧
      s * cross A.center C.center (B.shift ((t : ℂ) * v)).center <
        s * cross A.center C.center B.center := by
  have hs2 : s ^ 2 = 1 := by rcases h.sign with h | h <;> simp [h]
  set z := C.center - A.center with hz
  have hnn : dot n n = 1 := by rw [dot_self, hn.1]; norm_num
  have hk := kappa_pos
  -- The slope of the line.
  have hne : det z (I * n) ≠ 0 := by
    intro h0
    have h0' : dot z n = 0 := by rw [← h0]; simp [dot, det]
    have e := dot_self_mul_dot n z (B.center - A.center)
    have e1 := dot_self_mul_det n z (B.center - A.center)
    have e2 := dot_self_mul_dot n z z
    rw [hnn, one_mul, dot_comm n z, h0'] at e1 e2
    have h3 := hn.two_kappa_le
    have h4 := hS.area_lt
    have h5 := hS.lt_len
    rw [cross_eq_det, ← hz, e1] at h4
    rw [← hz, e2] at h5
    have h6 : (s * (0 * det n (B.center - A.center) - det n z * dot n (B.center - A.center))) ^ 2 =
        (det n z * det n z) * dot n (B.center - A.center) ^ 2 := by
      linear_combination ((det n z * det n z) * dot n (B.center - A.center) ^ 2) * hs2
    have h7 := h.pos
    rw [cross_eq_det, ← hz, e1] at h7
    have h8 := pow_lt_pow_left₀ h4 h7.le two_ne_zero
    rw [h6] at h8
    have h9 : (2 * kappa) ^ 2 ≤ dot n (B.center - A.center) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [mul_le_mul (by linarith : (1.72 : ℝ) ^ 2 ≤ det n z * det n z) h9 (by positivity)
      (by nlinarith)]
  set d := s * det z (I * n) with hd
  have hd0 : 0 < d ^ 2 := by
    rw [hd, mul_pow, hs2, one_mul]; positivity
  refine ⟨(-d : ℝ) * (I * n), ?_⟩
  have hv0 (t : ℝ) : dot n ((t : ℂ) * ((-d : ℝ) * (I * n))) = 0 := by simp [dot]; ring
  have h3 := h.eventually_path hS (c := fun t : ℝ ↦ B.center + (t : ℂ) * ((-d : ℝ) * (I * n)))
    (by fun_prop) (by simp) (r := B.rot)
  filter_upwards [h3, Outer.eventually_shift_not_touch h2 ((-d : ℝ) * (I * n)),
    self_mem_nhdsWithin] with t a1 a2 ht
  have ht : 0 < t := ht
  constructor
  · refine a1 ?_ (nonOverlap_of_not_touch a2).symm
    have := hn.shift (v := 0) (w := (t : ℂ) * ((-d : ℝ) * (I * n))) (by rw [sub_zero, hv0])
    rw [Placed.shift_zero] at this; exact this.nonOverlap
  · have e : s * cross A.center C.center (B.center + t * ((-d : ℝ) * (I * n))) =
        s * cross A.center C.center B.center - t * d ^ 2 := by
      have : s * cross A.center C.center (B.center + t * ((-d : ℝ) * (I * n))) =
          s * cross A.center C.center B.center - t * d * (s * det z (I * n)) := by
        rw [hz]; simp [cross, det]; ring
      rw [this, ← hd]; ring
    rw [Placed.shift_center, e]
    linarith [mul_pos ht hd0]

/-! ### Compactness -/

/-- If the points are distinct and no angle is obtuse, then they are not collinear. -/
lemma pos_of_nonneg (hs : s = 1 ∨ s = -1) (nAB : NonOverlap A B) (nBC : NonOverlap B C)
    (nAC : NonOverlap A C) (h0 : 0 ≤ s * cross A.center C.center B.center)
    (hA : 0 ≤ dot (B.center - A.center) (C.center - A.center))
    (hB : 0 ≤ dot (A.center - B.center) (C.center - B.center))
    (hC : 0 ≤ dot (A.center - C.center) (B.center - C.center)) :
    0 < s * cross A.center C.center B.center := by
  refine h0.lt_of_ne' fun h ↦ ?_
  have hX : cross A.center C.center B.center = 0 := by
    rcases hs with rfl | rfl <;> linarith
  have hk := four_kappa_sq_gt
  have a1 := nAB.le_dot
  have a2 := nBC.le_dot
  have a3 := nAC.le_dot
  have e := dot_self_mul_dot (C.center - A.center) (B.center - A.center) (B.center - A.center)
  rw [← cross_eq_det, hX] at e
  set u := B.center - A.center with hu
  set z := C.center - A.center with hz
  have e1 : dot (A.center - B.center) (C.center - B.center) = dot u u - dot u z := by
    rw [hu, hz]; simp [dot]; ring
  have e2 : dot (A.center - C.center) (B.center - C.center) = dot z z - dot u z := by
    rw [hu, hz]; simp [dot]; ring
  have e3 : dot (C.center - B.center) (C.center - B.center) =
      dot u u + dot z z - 2 * dot u z := by rw [hu, hz]; simp [dot]; ring
  rw [e1] at hB; rw [e2] at hC; rw [e3] at a2
  rw [dot_comm z u] at e
  nlinarith [mul_nonneg hB hC, mul_nonneg hA hB, mul_nonneg hA hC]

lemma isClosed' {X : Type*} [TopologicalSpace X] {a b c : X → ℂ} {p q r : X → Circle}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hp : Continuous p)
    (hq : Continuous q) (hr : Continuous r) (hs : s = 1 ∨ s = -1) :
    IsClosed {x | Apex s ⟨a x, p x⟩ ⟨b x, q x⟩ ⟨c x, r x⟩} := by
  have e : {x | Apex s ⟨a x, p x⟩ ⟨b x, q x⟩ ⟨c x, r x⟩} =
      {x | NonOverlap ⟨a x, p x⟩ ⟨b x, q x⟩} ∩ ({x | NonOverlap ⟨b x, q x⟩ ⟨c x, r x⟩} ∩
      ({x | NonOverlap ⟨a x, p x⟩ ⟨c x, r x⟩} ∩ ({x | 0 ≤ s * cross (a x) (c x) (b x)} ∩
      ({x | 0 ≤ dot (b x - a x) (c x - a x)} ∩ ({x | 0 ≤ dot (a x - b x) (c x - b x)} ∩
      {x | 0 ≤ dot (a x - c x) (b x - c x)}))))) := by
    ext x
    constructor
    · rintro ⟨-, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4.le, h5, h6, h7⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨hs, h1, h2, h3, pos_of_nonneg hs h1 h2 h3 h4 h5 h6 h7, h5, h6, h7⟩
  rw [e]
  refine (isClosed_nonOverlap ha hp hb hq).inter ((isClosed_nonOverlap hb hq hc hr).inter
    ((isClosed_nonOverlap ha hp hc hr).inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))))
  · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

/-- The bound for the edges of a triangle in terms of its area. -/
lemma dot_le' (h : Apex s A B C) {M : ℝ}
    (hM : s * cross A.center C.center B.center ≤ M) :
    dot (B.center - A.center) (B.center - A.center) ≤
      dot (C.center - A.center) (C.center - A.center) + M ^ 2 := by
  have e := dot_self_mul_dot (C.center - A.center) (B.center - A.center) (B.center - A.center)
  have h1 := h.angC
  have h2 := h.angA
  have h3 := h.nAC.le_dot
  have hk := four_kappa_sq_gt
  rw [← cross_eq_det, dot_comm (C.center - A.center) (B.center - A.center)] at e
  have e2 : dot (A.center - C.center) (B.center - C.center) =
      dot (C.center - A.center) (C.center - A.center) -
        dot (B.center - A.center) (C.center - A.center) := by simp [dot]; ring
  rw [e2] at h1
  have h4 : cross A.center C.center B.center * cross A.center C.center B.center ≤ M ^ 2 := by
    have := pow_le_pow_left₀ h.pos.le hM 2
    have h5 : cross A.center C.center B.center * cross A.center C.center B.center =
        (s * cross A.center C.center B.center) ^ 2 := by
      rcases h.sign with rfl | rfl <;> ring
    rw [h5]; exact this
  set L := dot (C.center - A.center) (C.center - A.center)
  have h6 := mul_le_mul (sub_nonneg.1 h1) (sub_nonneg.1 h1) h2 (by linarith)
  have h7 : L * dot (B.center - A.center) (B.center - A.center) ≤ L * (L + M ^ 2) := by
    rw [e]; nlinarith [sq_nonneg M]
  exact le_of_mul_le_mul_left h7 (by linarith)

/-- The positions of `B` with bounded area form a compact set. -/
lemma isCompact (A C : Placed) (hs : s = 1 ∨ s = -1) (M : ℝ) :
    IsCompact {x : ℂ × Circle | Apex s A ⟨x.1, x.2⟩ C ∧ s * cross A.center C.center x.1 ≤ M} := by
  have hc : IsClosed {x : ℂ × Circle | Apex s A ⟨x.1, x.2⟩ C ∧
      s * cross A.center C.center x.1 ≤ M} := by
    have h1 := isClosed' (X := ℂ × Circle) (a := fun _ ↦ A.center) (p := fun _ ↦ A.rot)
      (b := fun x ↦ x.1) (q := fun x ↦ x.2) (c := fun _ ↦ C.center) (r := fun _ ↦ C.rot)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hs
    have h2 : IsClosed {x : ℂ × Circle | s * cross A.center C.center x.1 ≤ M} := by
      unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  set L := dot (C.center - A.center) (C.center - A.center) with hL
  refine ((isCompact_closedBall A.center √(L + M ^ 2)).prod
    (isCompact_univ (X := Circle))).of_isClosed_subset hc fun x hx ↦ ⟨?_, mem_univ _⟩
  obtain ⟨h, hM⟩ := hx
  rw [mem_closedBall]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_dot]
  exact h.dot_le' hM

/-- A position of least area among those in a closed set. -/
lemma exists_min (h : Apex s A B C) {S : Set (ℂ × Circle)} (hS : IsClosed S)
    (hB : (B.center, B.rot) ∈ S) :
    ∃ B', Apex s A B' C ∧ (B'.center, B'.rot) ∈ S ∧
      s * cross A.center C.center B'.center ≤ s * cross A.center C.center B.center ∧
      ∀ B'', Apex s A B'' C → (B''.center, B''.rot) ∈ S →
        s * cross A.center C.center B'.center ≤ s * cross A.center C.center B''.center := by
  have hc := (isCompact A C h.sign (s * cross A.center C.center B.center)).inter_right hS
  have hf : Continuous fun x : ℂ × Circle ↦ s * cross A.center C.center x.1 := by
    unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨(B.center, B.rot), ⟨h, le_rfl⟩, hB⟩ hf.continuousOn
  refine ⟨⟨x.1, x.2⟩, hx.1.1, hx.2, hx.1.2, fun B'' h1 h2 ↦ ?_⟩
  by_contra! hlt
  exact absurd (hmin (a := (B''.center, B''.rot)) ⟨⟨h1, hlt.le.trans hx.1.2⟩, h2⟩) (not_le.2 hlt)

/-! ### Pseudo-dimers -/

/-- The conditions on the edges of `B` for a pseudo-dimer: one of them is at least as long as
`AC`, and their squares are at most `U`. -/
structure Edges (U : ℝ) (A B C : Placed) : Prop where
  le_max : dot (C.center - A.center) (C.center - A.center) ≤
      dot (B.center - A.center) (B.center - A.center) ∨
    dot (C.center - A.center) (C.center - A.center) ≤
      dot (B.center - C.center) (B.center - C.center)
  leA : dot (B.center - A.center) (B.center - A.center) ≤ U
  leC : dot (B.center - C.center) (B.center - C.center) ≤ U

/-- An inequality in `Edges` is an equality: `AC` is a longest edge, or the upper bound is
attained. -/
def Tight (U : ℝ) (A B C : Placed) : Prop :=
  (dot (B.center - A.center) (B.center - A.center) ≤
      dot (C.center - A.center) (C.center - A.center) ∧
    dot (B.center - C.center) (B.center - C.center) ≤
      dot (C.center - A.center) (C.center - A.center)) ∨
  dot (B.center - A.center) (B.center - A.center) = U ∨
  dot (B.center - C.center) (B.center - C.center) = U

variable {U : ℝ}

lemma Edges.symm (h : Edges U A B C) : Edges U C B A :=
  ⟨by rw [dot_sub_comm A.center]; exact h.le_max.symm, h.leC, h.leA⟩

lemma Tight.symm (h : Tight U A B C) : Tight U C B A := by
  unfold Tight at *; rw [dot_sub_comm A.center]; tauto

/-- One step of the reduction, if `B` does not touch `C`. -/
lemma improve_central (h : Apex s A B C) (hS : Small s A B C) (hE : Edges U A B C)
    (h2 : ¬ Touch C B) (hl : ¬ ((∃ n, LockedBy n A B) ∧ Tight U A B C)) :
    ∃ B', Apex s A B' C ∧ Edges U A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  by_cases h1 : ∃ n, LockedBy n A B
  · -- `B` slides along the line.
    have ht : ¬ Tight U A B C := fun h ↦ hl ⟨h1, h⟩
    obtain ⟨n, hn⟩ := h1
    obtain ⟨v, hv⟩ := h.improve_slide hS hn.1 h2
    unfold Tight at ht
    push Not at ht
    obtain ⟨t1, t2, t3⟩ := ht
    have lA := lt_of_le_of_ne hE.leA t2
    have lC := lt_of_le_of_ne hE.leC t3
    have e1 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
      U - dot (B.center + t * v - A.center) (B.center + t * v - A.center)) (by fun_prop)
      (by simpa using lA)
    have e2 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
      U - dot (B.center + t * v - C.center) (B.center + t * v - C.center)) (by fun_prop)
      (by simpa using lC)
    have e3 : ∀ᶠ t : ℝ in 𝓝[>] 0, dot (C.center - A.center) (C.center - A.center) ≤
        dot (B.center + t * v - A.center) (B.center + t * v - A.center) ∨
        dot (C.center - A.center) (C.center - A.center) ≤
        dot (B.center + t * v - C.center) (B.center + t * v - C.center) := by
      rcases le_or_gt (dot (B.center - A.center) (B.center - A.center))
        (dot (C.center - A.center) (C.center - A.center)) with h3 | h3
      · exact (Outer.eventually_lt_of_continuous (f := fun t : ℝ ↦
          dot (B.center + t * v - C.center) (B.center + t * v - C.center)) (by fun_prop)
          (by simpa using t1 h3)).mono fun t ht ↦ .inr ht.le
      · exact (Outer.eventually_lt_of_continuous (f := fun t : ℝ ↦
          dot (B.center + t * v - A.center) (B.center + t * v - A.center)) (by fun_prop)
          (by simpa using h3)).mono fun t ht ↦ .inl ht.le
    obtain ⟨t, ⟨a1, a2⟩, a3, a4, a5⟩ := (hv.and (e1.and (e2.and e3))).exists
    exact ⟨_, a1, ⟨a5, by simp only [Placed.shift_center]; linarith,
      by simp only [Placed.shift_center]; linarith⟩, a2⟩
  · -- A small rotation separates `B` from `A`.
    push Not at h1
    obtain ⟨ε, -, hε⟩ := exists_rotation_of_not_locked h.nAB h1
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch C (B.turn (ε * t)) := by
      refine nhdsWithin_le_nhds (eventually_not_touch (X := ℝ) (c := fun _ ↦ C.center)
        (r := fun _ ↦ C.rot) (c' := fun _ ↦ B.center) (r' := fun t ↦ Circle.exp (ε * t) * B.rot)
        (x := 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_)
      simpa using h2
    obtain ⟨t, a1, a2⟩ := (hε.and h3).exists
    have h' : Apex s A (B.turn (ε * t)) C := ⟨h.sign, nonOverlap_of_not_touch a1,
      (nonOverlap_of_not_touch a2).symm, h.nAC, h.pos, h.angA, h.angB, h.angC⟩
    have hS' : Small s A (B.turn (ε * t)) C := ⟨hS.lt_len, hS.len_lt, hS.area_lt⟩
    rcases hE.le_max with h4 | h4
    · obtain ⟨B', b1, -, b2, b3, b4⟩ := h'.improve_circle hS' a1 a2
      exact ⟨B', b1, ⟨.inl (h4.trans b2.ge), b2.trans_le hE.leA, b3.le.trans hE.leC⟩, b4⟩
    · obtain ⟨B', b1, -, b2, b3, b4⟩ := h'.symm.improve_circle hS'.symm a2 a1
      rw [Outer.area_symm, Outer.area_symm] at b4
      exact ⟨B', by simpa using b1.symm, ⟨.inr (h4.trans b2.ge), b3.le.trans hE.leA,
        b2.trans_le hE.leC⟩, b4⟩

/-- The positions of `B` to which the calculations for pseudo-dimers are reduced. -/
def Central (U : ℝ) (A B C : Placed) : Prop :=
  (Touch A B ∧ Touch C B) ∨
    (((∃ n, LockedBy n A B) ∨ ∃ n, LockedBy n C B) ∧ Tight U A B C)

/-- The reduction for pseudo-dimers. -/
theorem exists_central (h : Apex s A B C) (hS : Small s A B C) (hE : Edges U A B C) :
    ∃ B', Apex s A B' C ∧ Edges U A B' C ∧ Central U A B' C ∧
      s * cross A.center C.center B'.center ≤ s * cross A.center C.center B.center := by
  have hcl : IsClosed {x : ℂ × Circle | Edges U A ⟨x.1, x.2⟩ C} := by
    have e : {x : ℂ × Circle | Edges U A ⟨x.1, x.2⟩ C} =
        ({x | dot (C.center - A.center) (C.center - A.center) ≤
            dot (x.1 - A.center) (x.1 - A.center)} ∪
          {x | dot (C.center - A.center) (C.center - A.center) ≤
            dot (x.1 - C.center) (x.1 - C.center)}) ∩
        ({x | dot (x.1 - A.center) (x.1 - A.center) ≤ U} ∩
          {x | dot (x.1 - C.center) (x.1 - C.center) ≤ U}) := by
      ext x; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).union
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  obtain ⟨B', a1, a2, a3, hmin⟩ := h.exists_min hcl hE
  have a2 : Edges U A B' C := a2
  have hS' := hS.mono a3
  refine ⟨B', a1, a2, ?_, a3⟩
  by_contra hc
  unfold Central at hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  by_cases hT : Touch C B'
  · have hT' : ¬ Touch A B' := fun h ↦ c1 h hT
    obtain ⟨B'', b1, b2, b3⟩ := a1.symm.improve_central hS'.symm a2.symm hT'
      fun ⟨l, t⟩ ↦ c2 (.inr l) t.symm
    rw [Outer.area_symm, Outer.area_symm] at b3
    exact absurd (hmin B'' (by simpa using b1.symm) b2.symm) (not_le.2 b3)
  · obtain ⟨B'', b1, b2, b3⟩ := a1.improve_central hS' a2 hT fun ⟨l, t⟩ ↦ c2 (.inl l) t
    exact absurd (hmin B'' b1 b2) (not_le.2 b3)

/-! ### The calculation `large` -/

/-- The reduction for the calculation `large`. The rotation of `B` does not change, and the edge
`BC` has length at least `1.8`. -/
theorem exists_jammed (h : Apex s A B C) (hS : Small s A B C)
    (hE : 1.8 ^ 2 ≤ dot (B.center - C.center) (B.center - C.center)) :
    ∃ B', Apex s A B' C ∧ B'.rot = B.rot ∧
      1.8 ^ 2 ≤ dot (B'.center - C.center) (B'.center - C.center) ∧
      ((Touch A B' ∧ Touch C B') ∨ ((Touch A B' ∨ Touch C B') ∧
        dot (B'.center - C.center) (B'.center - C.center) = 1.8 ^ 2)) ∧
      s * cross A.center C.center B'.center ≤ s * cross A.center C.center B.center := by
  have hcl : IsClosed {x : ℂ × Circle | x.2 = B.rot ∧
      1.8 ^ 2 ≤ dot (x.1 - C.center) (x.1 - C.center)} :=
    IsClosed.inter (s₁ := {x : ℂ × Circle | x.2 = B.rot})
      (s₂ := {x | 1.8 ^ 2 ≤ dot (x.1 - C.center) (x.1 - C.center)})
      (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨B', a1, ⟨r1, r2⟩, a3, hmin⟩ := h.exists_min hcl ⟨rfl, hE⟩
  have r1 : B'.rot = B.rot := r1
  have r2 : 1.8 ^ 2 ≤ dot (B'.center - C.center) (B'.center - C.center) := r2
  have hS' := hS.mono a3
  refine ⟨B', a1, r1, r2, ?_, a3⟩
  -- The slide, if the edge is longer than `1.8`.
  have slide {v : ℂ} (hlt : 1.8 ^ 2 < dot (B'.center - C.center) (B'.center - C.center))
      (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, Apex s A (B'.shift ((t : ℂ) * v)) C ∧
        s * cross A.center C.center (B'.shift ((t : ℂ) * v)).center <
          s * cross A.center C.center B'.center) : False := by
    have e := Outer.eventually_lt_of_continuous (f := fun t : ℝ ↦
      dot (B'.center + t * v - C.center) (B'.center + t * v - C.center)) (by fun_prop)
      (by simpa using hlt)
    obtain ⟨t, ⟨b1, b2⟩, b3⟩ := (hv.and e).exists
    exact absurd (hmin _ b1 ⟨r1, b3.le⟩) (not_le.2 b2)
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  by_cases hA : Touch A B'
  · obtain ⟨n, hn⟩ := nonOverlap_iff.1 a1.nAB
    obtain ⟨v, hv⟩ := a1.improve_slide hS' hn (c1 hA)
    exact slide (lt_of_le_of_ne r2 (c2 (.inl hA)).symm) hv
  by_cases hC : Touch C B'
  · obtain ⟨n, hn⟩ := nonOverlap_iff.1 a1.nBC.symm
    obtain ⟨v, hv⟩ := a1.symm.improve_slide hS'.symm hn hA
    refine slide (v := v) (lt_of_le_of_ne r2 (c2 (.inr hC)).symm)
      (hv.mono fun t ⟨b1, b2⟩ ↦ ⟨?_, ?_⟩)
    · simpa using b1.symm
    · rwa [Outer.area_symm, Outer.area_symm] at b2
  obtain ⟨B'', b1, b2, b3, -, b4⟩ := a1.symm.improve_circle hS'.symm hC hA
  rw [Outer.area_symm, Outer.area_symm] at b4
  exact absurd (hmin B'' (by simpa using b1.symm) ⟨b2.trans r1, r2.trans b3.ge⟩) (not_le.2 b4)

end Apex

end PentagonPacking
