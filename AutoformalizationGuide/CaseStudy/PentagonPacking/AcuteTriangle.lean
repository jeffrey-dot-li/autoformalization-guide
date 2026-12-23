/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.DimerMinimum

/-!
# Double contact in triangles of small area

We prove two reductions of Hales–Kusner (v010) to pentagons in contact.

* `Apex.exists_contact` (Lemmas 4.10 and B.1): in a nonobtuse triangle of area less than `2 κ²`,
  the pentagon `B` can be moved, while the other two are fixed, to a position where it touches
  both of them, and the area does not increase.
* `Apex.exists_triple_contact` (the reduction in the proof of Lemma 4.11): there is a nonobtuse
  triangle in which all three pentagons touch, and whose area is not greater.

In contrast to `Outer`, the edge `AC` need not be a longest edge.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-- Three pentagons which do not overlap, whose centres form a nonobtuse triangle. The sign `s`
is `1` if `A, C, B` are in counterclockwise order, and `-1` otherwise. -/
structure Apex (s : ℝ) (A B C : Placed) : Prop where
  sign : s = 1 ∨ s = -1
  nAB : NonOverlap A B
  nBC : NonOverlap B C
  nAC : NonOverlap A C
  pos : 0 < s * cross A.center C.center B.center
  angA : 0 ≤ dot (B.center - A.center) (C.center - A.center)
  angB : 0 ≤ dot (A.center - B.center) (C.center - B.center)
  angC : 0 ≤ dot (A.center - C.center) (B.center - C.center)

namespace Apex

variable {s : ℝ} {A B C : Placed}

lemma symm (h : Apex s A B C) : Apex (-s) C B A := by
  refine ⟨by rcases h.sign with h | h <;> simp [h], h.nBC.symm, h.nAB.symm, h.nAC.symm, ?_, ?_,
    ?_, ?_⟩
  · rw [Outer.area_symm]; exact h.pos
  · rw [dot_comm]; exact h.angC
  · rw [dot_comm]; exact h.angB
  · rw [dot_comm]; exact h.angA

/-- Exchange the roles of `B` and `C`. -/
lemma swap (h : Apex s A B C) : Apex (-s) A C B := by
  refine ⟨by rcases h.sign with h | h <;> simp [h], h.nAC, h.nBC.symm, h.nAB, ?_, ?_, ?_, ?_⟩
  · have e : -s * cross A.center B.center C.center = s * cross A.center C.center B.center := by
      unfold cross; ring
    rw [e]; exact h.pos
  · rw [dot_comm]; exact h.angA
  · exact h.angC
  · exact h.angB

/-- A triangle with a right angle has area at least `2 κ²`. -/
lemma pos_of_small {u v : ℂ} (h : 0 ≤ dot u v) (hu : 4 * kappa ^ 2 ≤ dot u u)
    (hv : 4 * kappa ^ 2 ≤ dot v v) (hs : det u v ^ 2 < (4 * kappa ^ 2) ^ 2) : 0 < dot u v := by
  refine h.lt_of_ne' fun h0 ↦ ?_
  have e : dot u u * dot v v = dot u v ^ 2 + det u v ^ 2 := by unfold dot det; ring
  rw [h0] at e
  have hk : 0 ≤ 4 * kappa ^ 2 := by positivity
  nlinarith [mul_le_mul hu hv hk (hk.trans hu)]

lemma sq_lt (h : Apex s A B C) (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2) :
    cross A.center C.center B.center ^ 2 < (4 * kappa ^ 2) ^ 2 := by
  have h1 : cross A.center C.center B.center ^ 2 =
      (s * cross A.center C.center B.center) ^ 2 := by
    rcases h.sign with rfl | rfl <;> ring
  rw [h1]
  exact pow_lt_pow_left₀ ha h.pos.le two_ne_zero

/-- The triangle is acute if its area is less than `2 κ²`. -/
lemma acute (h : Apex s A B C) (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2) :
    0 < dot (B.center - A.center) (C.center - A.center) ∧
      0 < dot (A.center - B.center) (C.center - B.center) ∧
      0 < dot (A.center - C.center) (B.center - C.center) := by
  have hX := h.sq_lt ha
  have a1 := h.nAB.le_dot
  have a2 := h.nBC.le_dot
  have a3 := h.nAC.le_dot
  have b1 := h.nAB.symm.le_dot
  have b2 := h.nBC.symm.le_dot
  have b3 := h.nAC.symm.le_dot
  refine ⟨pos_of_small h.angA a1 a3 ?_, pos_of_small h.angB b1 a2 ?_,
    pos_of_small h.angC b3 b2 ?_⟩ <;>
  · refine lt_of_eq_of_lt ?_ hX
    unfold cross det; simp only [sub_re, sub_im]; ring

/-- A small translation of `B` which decreases the area. -/
lemma exists_shift (h : Apex s A B C)
    (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2) {v : ℂ}
    (h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap A (B.shift ((t : ℂ) * v)))
    (h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap (B.shift ((t : ℂ) * v)) C)
    (hv : s * det (C.center - A.center) v < 0) :
    ∃ B', Apex s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  obtain ⟨p1, p2, p3⟩ := h.acute ha
  have e (t : ℝ) : s * cross A.center C.center (B.center + t * v) =
      s * cross A.center C.center B.center + t * (s * det (C.center - A.center) v) := by
    simp [cross, det]; ring
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < s * cross A.center C.center (B.center + t * v) :=
    Outer.eventually_lt_of_continuous (by simp only [e]; fun_prop) (by simpa using h.pos)
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < dot (B.center + t * v - A.center) (C.center - A.center) :=
    Outer.eventually_lt_of_continuous (by fun_prop) (by simpa using p1)
  have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < dot (A.center - (B.center + t * v)) (C.center - (B.center + t * v)) :=
    Outer.eventually_lt_of_continuous (by fun_prop) (by simpa using p2)
  have h6 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < dot (A.center - C.center) (B.center + t * v - C.center) :=
    Outer.eventually_lt_of_continuous (by fun_prop) (by simpa using p3)
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := (h1.and (h2.and (h3.and (h4.and
    (h5.and (h6.and self_mem_nhdsWithin)))))).exists
  refine ⟨B.shift (t * v), ⟨h.sign, a1, a2, h.nAC, a3, a4.le, a5.le, a6.le⟩, ?_⟩
  rw [Placed.shift_center, e]
  have : 0 < t := a7
  nlinarith [mul_neg_of_pos_of_neg this hv]

/-- If `B` does not touch `C`, then the area can be decreased by a motion of `B`. -/
theorem improve (h : Apex s A B C)
    (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2) (h2 : ¬ Touch B C) :
    ∃ B', Apex s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hs : s * s = 1 := by rcases h.sign with h | h <;> simp [h]
  have hL := h.nAC.le_dot
  have hk := four_kappa_sq_gt
  have hLpos : 0 < dot (C.center - A.center) (C.center - A.center) := by linarith
  have ev (v : ℂ) {B : Placed} (h2 : ¬ Touch C B) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, NonOverlap (B.shift ((t : ℂ) * v)) C :=
    (Outer.eventually_shift_not_touch h2 v).mono fun t ht ↦ (nonOverlap_of_not_touch ht).symm
  by_cases hl : ∃ n, LockedBy n A B
  · obtain ⟨n, hl⟩ := hl
    have hn := hl.1
    have hnn : dot n n = 1 := by rw [dot_self, hn.1]; norm_num
    have h3 := hn.two_kappa_le
    -- The separating line is not parallel to `AC`, because the height is less than `2κ`.
    have hN : dot (C.center - A.center) n ≠ 0 := by
      intro h0
      have e1 := dot_self_mul_dot (C.center - A.center) n (B.center - A.center)
      have e2 := dot_self_mul_dot (C.center - A.center) n n
      rw [h0, zero_mul, zero_add] at e1 e2
      rw [hnn, mul_one] at e2
      have hX := h.sq_lt ha
      have ec : cross A.center C.center B.center =
          det (C.center - A.center) (B.center - A.center) := cross_eq_det _ _ _
      rw [ec] at hX
      set L := dot (C.center - A.center) (C.center - A.center)
      set y := dot n (B.center - A.center)
      set x := det (C.center - A.center) (B.center - A.center)
      have h4 : 4 * kappa ^ 2 ≤ y ^ 2 := by nlinarith [kappa_pos]
      have h5 : L * (L * y ^ 2) = L * x ^ 2 := by
        calc _ = (L * y) ^ 2 := by ring
          _ = (det (C.center - A.center) n * det (C.center - A.center) n) * x ^ 2 := by
            rw [e1]; ring
          _ = _ := by rw [← e2]
      have h6 := mul_left_cancel₀ hLpos.ne' h5
      nlinarith [mul_le_mul hL h4 (by positivity) hLpos.le]
    refine h.exists_shift ha (v := (-s * dot (C.center - A.center) n : ℝ) * (I * n))
      (Eventually.of_forall fun t ↦ ?_) (ev _ fun h ↦ h2 h.symm) ?_
    · have := hn.shift (v := 0)
        (w := (t : ℂ) * ((-s * dot (C.center - A.center) n : ℝ) * (I * n))) (by
          have : dot n ((t : ℂ) * ((-s * dot (C.center - A.center) n : ℝ) * (I * n)) - 0) = 0 := by
            rw [sub_zero, dot_smul, dot_smul]; simp [dot]; ring_nf; simp
          exact this.ge)
      rw [Placed.shift_zero] at this
      exact this.nonOverlap
    · have : s * det (C.center - A.center)
          ((-s * dot (C.center - A.center) n : ℝ) * (I * n)) =
          -(s * s) * dot (C.center - A.center) n ^ 2 := by
        simp [det, dot]; ring
      rw [this, hs]
      have := sq_pos_of_ne_zero hN
      linarith
  · push Not at hl
    obtain ⟨ε, -, hε⟩ := exists_rotation_of_not_locked h.nAB hl
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Touch C (B.turn (ε * t)) := by
      refine nhdsWithin_le_nhds (eventually_not_touch (X := ℝ) (c := fun _ ↦ C.center)
        (r := fun _ ↦ C.rot) (c' := fun _ ↦ B.center) (r' := fun t ↦ Circle.exp (ε * t) * B.rot)
        (x := 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_)
      simpa using fun h ↦ h2 h.symm
    obtain ⟨t, a1, a2⟩ := (hε.and h3).exists
    have h' : Apex s A (B.turn (ε * t)) C := ⟨h.sign, nonOverlap_of_not_touch a1,
      (nonOverlap_of_not_touch a2).symm, h.nAC, h.pos, h.angA, h.angB, h.angC⟩
    refine h'.exists_shift ha (v := (-s : ℝ) * (I * (C.center - A.center)))
      ((Outer.eventually_shift_not_touch a1 _).mono fun t ht ↦ nonOverlap_of_not_touch ht)
      (ev _ a2) ?_
    have : s * det (C.center - A.center) ((-s : ℝ) * (I * (C.center - A.center))) =
        -(s * s) * dot (C.center - A.center) (C.center - A.center) := by simp [det, dot]; ring
    rw [this, hs]; linarith

/-- Both contacts of `B`. -/
lemma improve' (h : Apex s A B C)
    (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2)
    (h2 : ¬ (Touch A B ∧ Touch C B)) :
    ∃ B', Apex s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  by_cases h3 : Touch C B
  · have h4 : ¬ Touch B A := fun h ↦ h2 ⟨h.symm, h3⟩
    obtain ⟨B', a, b⟩ := h.symm.improve (by rw [Outer.area_symm]; exact ha) h4
    rw [Outer.area_symm, Outer.area_symm] at b
    exact ⟨B', by simpa using a.symm, b⟩
  · exact h.improve ha fun h ↦ h3 h.symm

/-- All edges of a triangle of area at most `a_crit` have length at most `2.1`. -/
lemma len_le (h : Apex s A B C) (ha : s * cross A.center C.center B.center ≤ 2 * acrit) :
    dot (C.center - A.center) (C.center - A.center) ≤ 4.41 := by
  by_contra! hL
  have h1 := h.nAB.le_dot
  have h2 := h.nBC.symm.le_dot
  have hk := four_kappa_sq_gt
  have aA := h.angA
  have aB := h.angB
  have aC := h.angC
  have h3 := heronSq_mono hL.le (y₀ := 2.617) (z₀ := 2.617)
    (y := dot (B.center - A.center) (B.center - A.center))
    (z := dot (B.center - C.center) (B.center - C.center)) (by linarith) (by linarith)
    (by simp only [dot, sub_re, sub_im] at aB ⊢; linarith)
    (by simp only [dot, sub_re, sub_im] at aC ⊢; linarith)
    (by simp only [dot, sub_re, sub_im] at aA ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← Outer.four_sq h.sign] at h3
  have h4 : (s * cross A.center C.center B.center) ^ 2 ≤ (2 * acrit) ^ 2 :=
    pow_le_pow_left₀ h.pos.le ha 2
  have h5 := acrit_bounds
  have h6 : heronSq 4.41 2.617 2.617 = 26.71578 := by unfold heronSq; norm_num
  nlinarith

/-- The distance of `B` from `A` is bounded in terms of the edge `AC` and the area. -/
lemma dot_le (h : Apex s A B C) (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2) :
    dot (B.center - A.center) (B.center - A.center) ≤
      dot (C.center - A.center) (C.center - A.center) + 4 * kappa ^ 2 := by
  have hL := h.nAC.le_dot
  have hX := h.sq_lt ha
  have hk := four_kappa_sq_gt
  have aA := h.angA
  have aC := h.angC
  have e := dot_self_mul_dot (C.center - A.center) (B.center - A.center) (B.center - A.center)
  have ec : cross A.center C.center B.center =
      det (C.center - A.center) (B.center - A.center) := cross_eq_det _ _ _
  rw [ec] at hX
  rw [dot_comm] at aA
  have eC : dot (A.center - C.center) (B.center - C.center) =
      dot (C.center - A.center) (C.center - A.center) -
        dot (C.center - A.center) (B.center - A.center) := by simp [dot]; ring
  rw [eC] at aC
  set L := dot (C.center - A.center) (C.center - A.center)
  set P := dot (C.center - A.center) (B.center - A.center)
  set x := det (C.center - A.center) (B.center - A.center)
  have hL0 : 0 < L := by linarith
  have h1 : P * P ≤ L * L := mul_le_mul (by linarith) (by linarith) aA hL0.le
  have h2 : x * x ≤ L * (4 * kappa ^ 2) := by nlinarith
  by_contra! h3
  nlinarith [mul_lt_mul_of_pos_left h3 hL0]

lemma isClosed {X : Type*} [TopologicalSpace X] {a b c : X → ℂ} {p q r : X → Circle}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hp : Continuous p)
    (hq : Continuous q) (hr : Continuous r) (hs : s = 1 ∨ s = -1) {M : ℝ}
    (_hM : M < 4 * kappa ^ 2) :
    IsClosed {x | Apex s ⟨a x, p x⟩ ⟨b x, q x⟩ ⟨c x, r x⟩ ∧ s * cross (a x) (c x) (b x) ≤ M} := by
  have e : {x | Apex s ⟨a x, p x⟩ ⟨b x, q x⟩ ⟨c x, r x⟩ ∧ s * cross (a x) (c x) (b x) ≤ M} =
      {x | NonOverlap ⟨a x, p x⟩ ⟨b x, q x⟩} ∩ ({x | NonOverlap ⟨b x, q x⟩ ⟨c x, r x⟩} ∩
      ({x | NonOverlap ⟨a x, p x⟩ ⟨c x, r x⟩} ∩ ({x | 0 ≤ s * cross (a x) (c x) (b x)} ∩
      ({x | 0 ≤ dot (b x - a x) (c x - a x)} ∩ ({x | 0 ≤ dot (a x - b x) (c x - b x)} ∩
      ({x | 0 ≤ dot (a x - c x) (b x - c x)} ∩
      {x | s * cross (a x) (c x) (b x) ≤ M})))))) := by
    ext x
    constructor
    · rintro ⟨⟨-, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
      exact ⟨h1, h2, h3, h4.le, h5, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨⟨hs, h1, h2, h3, h4.lt_of_ne' fun h0 ↦ ?_, h5, h6, h7⟩, h8⟩
      -- The centres are not collinear: all angles would be zero or `π`, but none is obtuse.
      have h0' : cross (a x) (c x) (b x) = 0 := by
        rcases hs with rfl | rfl <;> linarith
      have a1 := h1.le_dot
      have a2 := h2.le_dot
      have a3 := h3.le_dot
      have hk := four_kappa_sq_gt
      have d1 : det (b x - a x) (c x - a x) = 0 := by
        rw [← cross_eq_det]; unfold cross at *; linarith
      have d2 : det (a x - b x) (c x - b x) = 0 := by
        rw [← cross_eq_det]; unfold cross at *; linarith
      have hsm : (0 : ℝ) ^ 2 < (4 * kappa ^ 2) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) le_rfl two_ne_zero
      have q1 := pos_of_small h5 a1 a3 (by rw [d1]; exact hsm)
      have q2 := pos_of_small h6 h1.symm.le_dot a2 (by rw [d2]; exact hsm)
      have q3 : 0 ≤ dot (a x - c x) (b x - c x) := h7
      simp only at a1 a2 a3
      -- `dot u v ^ 2 = dot u u * dot v v` for all three angles.
      have r1 : dot (b x - a x) (c x - a x) ^ 2 =
          dot (b x - a x) (b x - a x) * dot (c x - a x) (c x - a x) := by
        have : dot (b x - a x) (b x - a x) * dot (c x - a x) (c x - a x) =
          dot (b x - a x) (c x - a x) ^ 2 + det (b x - a x) (c x - a x) ^ 2 := by
          unfold dot det; ring
        rw [this, d1]; ring
      have r2 : dot (a x - b x) (c x - b x) = dot (b x - a x) (b x - a x) -
          dot (b x - a x) (c x - a x) := by simp [dot]; ring
      have r3 : dot (a x - c x) (b x - c x) = dot (c x - a x) (c x - a x) -
          dot (b x - a x) (c x - a x) := by simp [dot]; ring
      rw [r2] at q2; rw [r3] at q3
      nlinarith [mul_lt_mul_of_pos_right (sub_pos.1 q2) q1,
        mul_le_mul_of_nonneg_left (sub_nonneg.1 q3)
          (by linarith : 0 ≤ dot (b x - a x) (b x - a x))]
  rw [e]
  refine (isClosed_nonOverlap ha hp hb hq).inter ((isClosed_nonOverlap hb hq hc hr).inter
    ((isClosed_nonOverlap ha hp hc hr).inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))))
  · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)

/-- With `A` and `C` fixed, `B` can be moved to a position where it touches both. -/
theorem exists_contact (h : Apex s A B C)
    (ha : s * cross A.center C.center B.center < 4 * kappa ^ 2) :
    ∃ B', Apex s A B' C ∧ Touch A B' ∧ Touch C B' ∧
      s * cross A.center C.center B'.center ≤ s * cross A.center C.center B.center := by
  set M := s * cross A.center C.center B.center with hM
  let S : Set (ℂ × Circle) := {x | Apex s ⟨A.center, A.rot⟩ ⟨x.1, x.2⟩ ⟨C.center, C.rot⟩ ∧
    s * cross A.center C.center x.1 ≤ M}
  have hS : IsClosed S := Apex.isClosed (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) h.sign ha
  set R := √(dot (C.center - A.center) (C.center - A.center) + 4 * kappa ^ 2)
  have hSc : IsCompact S := by
    refine ((isCompact_closedBall A.center R).prod
      (isCompact_univ (X := Circle))).of_isClosed_subset
      hS fun x hx ↦ ⟨?_, mem_univ _⟩
    have := hx.1.dot_le (hx.2.trans_lt ha)
    rw [mem_closedBall]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_dot]; exact this
  have hf : Continuous fun x : ℂ × Circle ↦ s * cross A.center C.center x.1 := by fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn ⟨(B.center, B.rot), h, hM.ge⟩ hf.continuousOn
  have hcon : Touch A ⟨x.1, x.2⟩ ∧ Touch C ⟨x.1, x.2⟩ := by
    by_contra hcon
    obtain ⟨B', a, b⟩ := hx.1.improve' (hx.2.trans_lt ha) hcon
    exact absurd (hmin (a := (B'.center, B'.rot)) ⟨a, b.le.trans hx.2⟩) (not_le.2 b)
  exact ⟨_, hx.1, hcon.1, hcon.2, hx.2⟩

/-- If the area is at most `a_crit`, then `B` and `C` can be moved to positions where all three
pentagons touch each other. -/
theorem exists_triple_contact (h : Apex s A B C)
    (ha : s * cross A.center C.center B.center ≤ 2 * acrit) :
    ∃ B' C', Apex s A B' C' ∧ Touch A B' ∧ Touch C' B' ∧ Touch A C' ∧
      s * cross A.center C'.center B'.center ≤ s * cross A.center C.center B.center := by
  set M := s * cross A.center C.center B.center with hM
  have hk := four_kappa_sq_gt
  have hM' : M < 4 * kappa ^ 2 := by linarith [acrit_bounds.2]
  let S : Set ((ℂ × ℂ) × (Circle × Circle)) :=
    {x | Apex s ⟨A.center, A.rot⟩ ⟨x.1.1, x.2.1⟩ ⟨x.1.2, x.2.2⟩ ∧
      s * cross A.center x.1.2 x.1.1 ≤ M}
  have hS : IsClosed S := Apex.isClosed (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) h.sign hM'
  have hSc : IsCompact S := by
    refine (((isCompact_closedBall A.center 2.1).prod (isCompact_closedBall A.center 2.1)).prod
      isCompact_univ).of_isClosed_subset hS fun x hx ↦ ?_
    have key {z : ℂ} (hz : dot (z - A.center) (z - A.center) ≤ 4.41) :
        z ∈ closedBall A.center 2.1 := by
      rw [← dist_sq_eq_dot] at hz
      rw [mem_closedBall]
      exact (pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1
        (hz.trans (by norm_num))
    have h1 := hx.1.len_le (hx.2.trans ha)
    have h2 := hx.1.swap.len_le (by
      have e : -s * cross A.center x.1.1 x.1.2 = s * cross A.center x.1.2 x.1.1 := by
        unfold cross; ring
      exact e.le.trans (hx.2.trans ha))
    exact ⟨⟨key h2, key h1⟩, mem_univ _⟩
  have hf : Continuous fun x : (ℂ × ℂ) × (Circle × Circle) ↦
      s * cross A.center x.1.2 x.1.1 := by unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn ⟨((B.center, C.center), (B.rot, C.rot)), h, hM.ge⟩
    hf.continuousOn
  have hx1 := hx.2.trans_lt hM'
  have hB : Touch A ⟨x.1.1, x.2.1⟩ ∧ Touch ⟨x.1.2, x.2.2⟩ ⟨x.1.1, x.2.1⟩ := by
    by_contra hcon
    obtain ⟨B', a, b⟩ := hx.1.improve' hx1 hcon
    exact absurd (hmin (a := ((B'.center, x.1.2), (B'.rot, x.2.2))) ⟨a, b.le.trans hx.2⟩)
      (not_le.2 b)
  have hC : Touch A ⟨x.1.2, x.2.2⟩ ∧ Touch ⟨x.1.1, x.2.1⟩ ⟨x.1.2, x.2.2⟩ := by
    by_contra hcon
    have e (y z : ℂ) : -s * cross A.center y z = s * cross A.center z y := by unfold cross; ring
    obtain ⟨C', a, b⟩ := hx.1.swap.improve' ((e _ _).trans_lt hx1) hcon
    rw [e, e] at b
    exact absurd (hmin (a := ((x.1.1, C'.center), (x.2.1, C'.rot)))
      ⟨by simpa using a.swap, b.le.trans hx.2⟩) (not_le.2 b)
  exact ⟨_, _, hx.1, hB.1, hB.2, hC.1, hx.2⟩

end Apex

end PentagonPacking
