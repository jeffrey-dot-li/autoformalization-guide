/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ApexTriangle

/-!
# The dimer theorem: deformations and minimization

This file completes the proof described in `DimerMinimum.lean`.

* `exceptional_false`: the exceptional position of `Outer.improve_or_exceptional` does not occur.
  As in stage 2 of the paper, we turn `C` about the centre of `A` towards `B` until it touches
  `A` or `B`, and then apply the calculation `DimerComputations.isosceles`.
* `Dimer.touch_of_min`: in a pair of least area, all adjacent pentagons touch.
* `exists_min_dimer`: there is a pair of least area.
* `dimerTheorem`: the dimer theorem.
-/

@[expose] public section

namespace PentagonPacking

open Complex Set Metric Filter Topology PTriangle

/-! ### Stage 2 -/

lemma sin_cos_scale {θ t : ℝ} (h : |θ| ≤ Real.pi / 2) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∃ r, 0 ≤ r ∧ r ≤ 1 ∧ Real.sin (t * θ) = r * Real.sin θ) ∧
      Real.cos θ ≤ Real.cos (t * θ) := by
  have hpi := Real.pi_pos
  constructor
  · -- By symmetry we may assume `θ ≥ 0`.
    have key {θ : ℝ} (hθ : 0 < θ) (h : θ ≤ Real.pi / 2) :
        ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ Real.sin (t * θ) = r * Real.sin θ := by
      have hs := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
      have ht : t * θ ≤ θ := by nlinarith
      refine ⟨Real.sin (t * θ) / Real.sin θ, div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by linarith)) hs.le, ?_, by field_simp⟩
      rw [div_le_one hs]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [mul_nonneg h0 hθ.le]) h ht
    rcases lt_trichotomy θ 0 with hθ | rfl | hθ
    · obtain ⟨r, a, b, c⟩ := key (θ := -θ) (by linarith) (by rwa [← abs_of_neg hθ])
      refine ⟨r, a, b, ?_⟩
      rw [mul_neg, Real.sin_neg, Real.sin_neg] at c; linarith
    · exact ⟨0, le_rfl, by norm_num, by simp⟩
    · exact key hθ (by rwa [abs_of_pos hθ] at h)
  · rw [← Real.cos_abs θ, ← Real.cos_abs (t * θ), abs_mul, abs_of_nonneg h0]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
      (by nlinarith [abs_nonneg θ])

/-- The exceptional position in stage 2 does not occur. -/
theorem exceptional_false (K : DimerComputations) {A B C : Placed} {n : ℂ} (nAB : NonOverlap A B)
    (nAC : NonOverlap A C) (nBC : NonOverlap B C) (hl : LockedBy n A B)
    (hd : dist A.center B.center = dist A.center C.center)
    (hle : dist B.center C.center ≤ dist A.center C.center)
    (hdet : det (B.center - A.center) n * det (B.center - A.center) (C.center - A.center) ≤ 0)
    (ha : |cross A.center B.center C.center| / 2 ≤ acrit) : False := by
  set b := B.center - A.center with hb
  set c := C.center - A.center with hc
  have hk := kappa_pos
  have hbc : ‖b‖ = ‖c‖ := by
    rw [hb, hc, ← dist_eq_norm, ← dist_eq_norm, dist_comm, hd, dist_comm]
  have hb0 : 0 < ‖b‖ := by
    have := Placed.two_kappa_le_dist nAB
    rw [dist_comm, dist_eq_norm, ← hb] at this; linarith
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hbc ▸ hb0)
  set θ := arg (c / b) with hθ
  have hb0' : b ≠ 0 := norm_pos_iff.1 hb0
  have hnorm : ‖c / b‖ = 1 := by rw [norm_div, hbc, div_self (norm_pos_iff.2 hc0).ne']
  have hexp : c = Complex.exp (θ * I) * b := by
    have := norm_mul_exp_arg_mul_I (c / b)
    rw [hnorm, ofReal_one, one_mul] at this
    rw [this]; field_simp
  -- The position of `C` at time `t`: the angle from `AB` is `(1 - t) θ`.
  set L := dot b b with hL
  have hL0 : 0 < L := by rw [hL, dot_self]; positivity
  let Ct : ℝ → Placed := fun t ↦
    ⟨A.center + Complex.exp ((((1 - t) * θ : ℝ) : ℂ) * I) * b, C.rot⟩
  have hdetψ (ψ : ℝ) : det b (Complex.exp (ψ * I) * b) = L * Real.sin ψ := by
    simp only [det, hL, dot, mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; ring
  have hdistψ (ψ : ℝ) : dot (b - Complex.exp (ψ * I) * b) (b - Complex.exp (ψ * I) * b) =
      2 * L * (1 - Real.cos ψ) := by
    simp only [hL, dot, sub_re, sub_im, mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    linear_combination (b.re ^ 2 + b.im ^ 2) * Real.sin_sq_add_cos_sq ψ
  have hcc : dot c c = L := by rw [hL, dot_self, dot_self, hbc]
  have ebc : B.center - C.center = b - c := by rw [hb, hc]; ring
  have hcos : 1 / 2 ≤ Real.cos θ := by
    rw [dist_le_iff_dot, dot_sub_comm A.center, ebc, ← hc, hcc, hexp, hdistψ] at hle
    nlinarith
  have habs : |θ| ≤ Real.pi / 2 := by
    rw [hθ, abs_arg_le_pi_div_two_iff]
    have : (c / b).re = Real.cos θ := by
      have := norm_mul_cos_arg (c / b); rw [hnorm, one_mul] at this; exact this.symm
    rw [this]; linarith
  have hCt0 : Ct 0 = C := by
    simp only [Ct, sub_zero, one_mul, ← hexp, hc]; simp
  have hCt1 : (Ct 1).center = B.center := by simp [Ct, hb]
  -- The first time at which `C` touches `A` or `B`.
  set S : Set ℝ := Icc 0 1 ∩ {t | Touch A (Ct t) ∨ Touch B (Ct t)} with hS
  have hcont : Continuous fun t ↦ (Ct t).center := by simp only [Ct]; fun_prop
  have hclosed (P : Placed) : IsClosed {t | Touch P (Ct t)} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    exact eventually_not_touch (X := ℝ) (c := fun _ ↦ P.center) (r := fun _ ↦ P.rot)
      (c' := fun t ↦ (Ct t).center) (r' := fun _ ↦ C.rot) continuous_const continuous_const
      hcont continuous_const ht
  have hSc : IsCompact S := isCompact_Icc.inter_right ((hclosed A).union (hclosed B))
  have hSne : S.Nonempty :=
    ⟨1, by simp, .inr ⟨B.center, B.center_mem, hCt1 ▸ (Ct 1).center_mem⟩⟩
  obtain ⟨t₀, ⟨⟨ht0, ht1⟩, htouch⟩, hmin⟩ := hSc.exists_isLeast hSne
  have hno (P : Placed) (h0 : NonOverlap P C) (hP : ∀ t ∈ Ico 0 t₀, ¬ Touch P (Ct t)) :
      NonOverlap P (Ct t₀) := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h, hCt0]; exact h0
    · have h1 : IsClosed {t | NonOverlap P (Ct t)} :=
        isClosed_nonOverlap (X := ℝ) (c := fun _ ↦ P.center) (r := fun _ ↦ P.rot)
          (c' := fun t ↦ (Ct t).center) (r' := fun _ ↦ C.rot) continuous_const continuous_const
          hcont continuous_const
      have h2 : Icc 0 t₀ ⊆ {t | NonOverlap P (Ct t)} := by
        rw [← closure_Ico h.ne]
        exact closure_minimal (fun t ht ↦ nonOverlap_of_not_touch (hP t ht)) h1
      exact h2 ⟨ht0, le_rfl⟩
  have hbefore (t) (ht : t ∈ Ico 0 t₀) : ¬ (Touch A (Ct t) ∨ Touch B (Ct t)) := fun h ↦
    absurd (hmin ⟨⟨ht.1, ht.2.le.trans ht1⟩, h⟩) (not_le.2 ht.2)
  obtain ⟨⟨r, hr0, hr1, hsin⟩, hcos'⟩ :=
    sin_cos_scale habs (t := 1 - t₀) (by linarith) (by linarith)
  have ec : (Ct t₀).center - A.center = Complex.exp ((((1 - t₀) * θ : ℝ) : ℂ) * I) * b := by
    simp [Ct]
  have en : dist A.center (Ct t₀).center = dist A.center B.center := by
    rw [dist_comm, dist_eq_norm, ec, norm_mul, norm_exp_ofReal_mul_I, one_mul, hb, dist_comm,
      dist_eq_norm]
  have eb : B.center - (Ct t₀).center = b - ((Ct t₀).center - A.center) := by rw [hb]; ring
  have hdet' : det b c = L * Real.sin θ := by rw [hexp, hdetψ]
  have hdet₀ : det b ((Ct t₀).center - A.center) = r * det b c := by
    rw [ec, hdetψ, hsin, hdet']; ring
  have h := K.isosceles A B (Ct t₀) n nAB (hno A nAC fun t ht h ↦ hbefore t ht (.inl h))
    (hno B nBC fun t ht h ↦ hbefore t ht (.inr h)) hl htouch en.symm ?_ ?_
  · refine absurd (h.trans_le (le_trans ?_ ha)) (lt_irrefl _)
    rw [cross_eq_det, cross_eq_det, ← hb, ← hc, hdet₀, abs_mul, abs_of_nonneg hr0]
    have := mul_le_of_le_one_left (abs_nonneg (det b c)) hr1
    linarith
  · rw [en, dist_le_iff_dot, dot_sub_comm A.center, ← hb, eb, ec, hdistψ]
    nlinarith
  · rw [← hb, hdet₀]
    have := mul_nonneg hr0 (neg_nonneg.2 hdet)
    linarith

/-- Stages 1 and 2 for the subcritical triangle. -/
lemma Outer.improve₁ (K : DimerComputations) {s : ℝ} {A B C : Placed} (h : Outer s A B C)
    (ha : s * cross A.center C.center B.center ≤ 2 * acrit) (h2 : ¬ Touch B C) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hL := h.len_le ha
  have hk := four_kappa_sq_gt
  have hLm := h.nAC.le_dot
  by_cases hl : ∃ n, LockedBy n A B
  · obtain ⟨n, hl⟩ := hl
    have hX : (s * cross A.center C.center B.center) ^ 2 <
        4 * kappa ^ 2 * dot (C.center - A.center) (C.center - A.center) := by
      have := pow_le_pow_left₀ h.pos.le ha 2
      nlinarith [acrit_bounds.1, acrit_bounds.2]
    rcases h.improve_or_exceptional hL hl.1 h2 hX with h3 | ⟨h3, h4⟩
    · exact h3
    · refine (exceptional_false K h.nAB h.nAC h.nBC hl ?_ ?_ h4 ?_).elim
      · refine le_antisymm (dist_le_iff_dot.2 ?_) (dist_le_iff_dot.2 ?_) <;>
          rw [dot_sub_comm A.center, dot_sub_comm A.center, h3]
      · rw [dist_le_iff_dot, dot_sub_comm A.center]; exact h.leC
      · have h5 : |cross A.center B.center C.center| = s * cross A.center C.center B.center := by
          have e : cross A.center B.center C.center = -cross A.center C.center B.center := by
            unfold cross; ring
          have hp := h.pos
          rw [e, abs_neg]
          rcases h.sign with rfl | rfl
          · rw [one_mul] at hp ⊢; exact abs_of_pos hp
          · rw [abs_of_neg (by linarith)]; ring
        rw [h5]; linarith
  · push Not at hl
    exact h.improve_of_not_locked (by nlinarith) hl h2

/-- Stage 1 for the other triangle, where the shared edge is strictly longest. -/
lemma Outer.improve₀ {s : ℝ} {A B C : Placed} (h : Outer s A B C)
    (ha : s * cross A.center C.center B.center < 2 * (acrit + epsN))
    (hL : dot (C.center - A.center) (C.center - A.center) ≤ 4.41)
    (hL' : 1.72 ^ 2 < dot (C.center - A.center) (C.center - A.center))
    (hA : dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center))
    (hC : dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center)) (h2 : ¬ Touch B C) :
    ∃ B', Outer s A B' C ∧
      s * cross A.center C.center B'.center < s * cross A.center C.center B.center := by
  have hk := four_kappa_sq_gt
  by_cases hl : ∃ n, LockedBy n A B
  · obtain ⟨n, hl⟩ := hl
    refine h.improve_of_locked (by nlinarith) hl.1 h2 ?_ hA hC
    have := pow_le_pow_left₀ h.pos.le ha.le 2
    nlinarith [acrit_bounds.1, acrit_bounds.2, epsN_bounds.1, epsN_bounds.2]
  · push Not at hl
    exact h.improve_of_not_locked (by nlinarith) hl h2

/-! ### Stage 3 -/

/-- The velocity of the outer pentagon in the squeezing motion. The shared pentagon `A` is at
rest, and `C` moves with velocity `-z`, where `z = C - A`. -/
lemma Apex.exists_velocity (K : DimerComputations) {A B C : Placed} (h : Apex 1 A B C)
    (ha : cross A.center C.center B.center ≤ 2 * (acrit + epsN)) (h1 : Touch A B)
    (h2 : Touch C B) :
    ∃ m n w : ℂ, Sep m A B ∧ Sep n C B ∧ 0 ≤ dot m w ∧
      0 ≤ dot n (w + (C.center - A.center)) ∧ 0 < det (C.center - A.center) w ∧
      det (C.center - A.center) w < cross A.center C.center B.center := by
  obtain ⟨m, n, hm, hn, hz⟩ := K.squeeze h.toPTriangle 0 h.toPTriangle_nonobtuse
    (by rw [h.toPTriangle_area]; linarith) ⟨h1, h2⟩
  obtain ⟨p1, q1, p2, q2, hlt⟩ := hz (C.center - A.center) rfl
  rw [h.toPTriangle_area, show h.toPTriangle.len 0 = dist A.center C.center from rfl, dist_comm,
    dist_sq_eq_dot] at hlt
  set z := C.center - A.center
  have hzz : 0 < dot z z := by linarith [h.nAC.le_dot, four_kappa_sq_gt]
  set u := det z m / dot m z with hu
  set v := det z n / (-dot n z) with hv
  have hu0 : 0 < u := div_pos q1 p1
  have hv0 : 0 < v := div_pos q2 (by linarith)
  have hum : u * dot m z = det z m := div_mul_cancel₀ _ p1.ne'
  have hvn : v * dot n z = -det z n := by rw [hv]; field_simp [p2.ne]
  have hX := h.pos
  rw [one_mul] at hX
  have euv : (u + v)⁻¹ * (u + v) = 1 := inv_mul_cancel₀ (by positivity)
  have hβ : 0 < (u + v)⁻¹ := by positivity
  set β := (u + v)⁻¹
  have eI (k : ℂ) : dot k (((-(β * u) : ℝ) : ℂ) * z + (β : ℝ) * (I * z)) =
      -(β * u) * dot k z + β * det z k := by simp [dot, det]; ring
  have e3 : det z (((-(β * u) : ℝ) : ℂ) * z + (β : ℝ) * (I * z)) = β * dot z z := by
    simp [dot, det]; ring
  refine ⟨m, n, ((-(β * u) : ℝ) : ℂ) * z + (β : ℝ) * (I * z), hm, hn, ?_, ?_, ?_, ?_⟩
  · rw [eI, ← hum]; exact le_of_eq (by ring)
  · rw [dot_add, eI]
    have : det z n = -(v * dot n z) := by linarith
    rw [this]
    refine le_of_eq ?_
    linear_combination (dot n z) * euv
  · rw [e3]; positivity
  · rw [e3]
    have h5 := mul_lt_mul_of_pos_left hlt hβ
    calc β * dot z z < β * ((u + v) * (2 * (cross A.center C.center B.center / 2))) := h5
      _ = _ := by rw [← mul_assoc, euv]; ring

/-- The conditions on the lengths and angles in `Outer` are preserved by small motions, if the
shared edge is strictly longest. -/
lemma Outer.eventually_lengths {s : ℝ} {A B C : Placed} (h : Outer s A B C)
    (hL : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2)
    (hA : dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center))
    (hC : dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center)) (a b c : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < dot (A.center + t * a - (B.center + t * b)) (C.center + t * c - (B.center + t * b)) ∧
      dot (B.center + t * b - (A.center + t * a)) (B.center + t * b - (A.center + t * a)) <
        dot (C.center + t * c - (A.center + t * a)) (C.center + t * c - (A.center + t * a)) ∧
      dot (B.center + t * b - (C.center + t * c)) (B.center + t * b - (C.center + t * c)) <
        dot (C.center + t * c - (A.center + t * a)) (C.center + t * c - (A.center + t * a)) := by
  have h1 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (A.center + t * a - (B.center + t * b)) (C.center + t * c - (B.center + t * b)))
    (by fun_prop) (by simpa using h.acute_pos hL)
  have h2 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (C.center + t * c - (A.center + t * a)) (C.center + t * c - (A.center + t * a)) -
    dot (B.center + t * b - (A.center + t * a)) (B.center + t * b - (A.center + t * a)))
    (by fun_prop) (by simpa using hA)
  have h3 := Outer.eventually_lt_of_continuous (x := 0) (f := fun t : ℝ ↦
    dot (C.center + t * c - (A.center + t * a)) (C.center + t * c - (A.center + t * a)) -
    dot (B.center + t * b - (C.center + t * c)) (B.center + t * b - (C.center + t * c)))
    (by fun_prop) (by simpa using hC)
  filter_upwards [h1, h2, h3] with t a1 a2 a3
  exact ⟨a1, by linarith, by linarith⟩

/-- The pairs which contain `A`, with least total area. -/
def Dimer.IsMin (A B C D : Placed) : Prop :=
  ∀ B' C' D', Dimer A B' C' D' →
    cross A.center C.center B.center + cross C.center A.center D.center ≤
      cross A.center C'.center B'.center + cross C'.center A.center D'.center

namespace Dimer

variable {A B C D : Placed}

/-- Stages 1 and 2: the outer pentagons have double contact. -/
lemma outer_touch (H : ComputerResults) (K : DimerComputations) (h : Dimer A B C D)
    (hm : IsMin A B C D) : (Touch A B ∧ Touch C B) ∧ (Touch C D ∧ Touch A D) := by
  have hsub := h.sub
  have htot := h.total
  have key₁ (B' : Placed) (hB : Outer 1 A B' C) :
      ¬ cross A.center C.center B'.center < cross A.center C.center B.center := fun hlt ↦ by
    have := hm B' C D ⟨hB, h.out₀, by linarith, by linarith⟩
    linarith
  have key₀ (D' : Placed) (hD : Outer 1 C D' A) :
      ¬ cross C.center A.center D'.center < cross C.center A.center D.center := fun hlt ↦ by
    have := hm B C D' ⟨h.out₁, hD, h.sub, by linarith⟩
    linarith
  have e : -(-1 : ℝ) = 1 := by norm_num
  obtain ⟨s1, s2⟩ := h.strict₀ H
  have hL := h.len_le
  have hL' := h.lt_len H
  have ha := h.area₀_lt H
  have eL := dot_sub_comm C.center A.center
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hT
  · obtain ⟨B', a, b⟩ := h.out₁.symm.improve₁ K (by rw [Outer.area_symm, one_mul]; exact h.sub)
      fun h ↦ hT h.symm
    rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at b
    exact key₁ B' (e ▸ a.symm) b
  · obtain ⟨B', a, b⟩ := h.out₁.improve₁ K (by rw [one_mul]; exact h.sub) fun h ↦ hT h.symm
    rw [one_mul, one_mul] at b
    exact key₁ B' a b
  · obtain ⟨D', a, b⟩ := h.out₀.symm.improve₀ (by rw [Outer.area_symm, one_mul]; exact ha) hL hL'
      s2 s1 fun h ↦ hT h.symm
    rw [Outer.area_symm, Outer.area_symm, one_mul, one_mul] at b
    exact key₀ D' (e ▸ a.symm) b
  · obtain ⟨D', a, b⟩ := h.out₀.improve₀ (by rw [one_mul]; exact ha) (eL ▸ hL) (eL ▸ hL')
      (eL ▸ s1) (eL ▸ s2) fun h ↦ hT h.symm
    rw [one_mul, one_mul] at b
    exact key₀ D' a b

/-- Stage 3: the shared pentagons touch. -/
lemma shared_touch (H : ComputerResults) (K : DimerComputations) (h : Dimer A B C D)
    (hm : IsMin A B C D) : Touch A C := by
  by_contra hT
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := h.outer_touch H K hm
  have hk := four_kappa_sq_gt
  have hL := h.len_le
  have hL8 : dot (C.center - A.center) (C.center - A.center) < 8 * kappa ^ 2 := by linarith
  have eL := dot_sub_comm C.center A.center
  -- The shared edge is strictly longest on both sides.
  obtain ⟨s1, s2⟩ := h.strict₀ H
  have hiso := K.dimer_isosceles _ _ _ _ h.isDimerPair ⟨t1, t2⟩ ⟨t3, t4⟩
  have conv {a b c d : ℂ} (h : dist a b < dist c d) :
      dot (a - b) (a - b) < dot (c - d) (c - d) := by
    rw [← not_le, ← dist_le_iff_dot, not_le]; exact h
  have r1 : dot (B.center - A.center) (B.center - A.center) <
      dot (C.center - A.center) (C.center - A.center) := by
    have : dist B.center A.center < dist A.center C.center := hiso 2 (by decide)
    rw [dist_comm A.center] at this; exact conv this
  have r2 : dot (B.center - C.center) (B.center - C.center) <
      dot (C.center - A.center) (C.center - A.center) := by
    have : dist C.center B.center < dist A.center C.center := hiso 1 (by decide)
    rw [dist_comm A.center, dist_comm C.center] at this; exact conv this
  -- The velocities. In the second triangle the roles of `A` and `C` are exchanged.
  obtain ⟨m, n, w, hm1, hn1, a1, a2, a3, a4⟩ := h.out₁.apex.exists_velocity K
    (by linarith [h.sub, epsN_nonneg]) t1 t2
  obtain ⟨m', n', w', hm2, hn2, b1, b2, b3, b4⟩ := h.out₀.apex.exists_velocity K
    (h.area₀_lt H).le t3 t4
  set z := C.center - A.center with hz
  have hz' : A.center - C.center = -z := by rw [hz]; ring
  rw [hz'] at b2 b3 b4
  have ev1 := h.out₁.eventually_lengths hL8 r1 r2 0 w (-z)
  have ev2 := h.out₀.eventually_lengths (eL ▸ hL8) (eL ▸ s1) (eL ▸ s2) (-z) (w' + -z) 0
  have ev3 := Outer.eventually_shift_not_touch hT (-z)
  have ev4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨t, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, hT', ht1, ht0⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and self_mem_nhdsWithin)))).exists
  have ht0 : 0 < t := ht0
  simp only [mul_zero, add_zero] at c1 c2 c3 d1 d2 d3
  have nAC := nonOverlap_of_not_touch hT'
  -- The areas of the new triangles.
  have f1 : cross A.center (C.center + t * -z) (B.center + t * w) =
      (1 - t) * (cross A.center C.center B.center + t * det z w) := by
    rw [hz]; simp [cross, det]; ring
  have f2 : cross (C.center + t * -z) A.center (D.center + t * (w' + -z)) =
      (1 - t) * (cross C.center A.center D.center + t * det (-z) w') := by
    rw [hz]; simp [cross, det]; ring
  have p1 := h.out₁.pos
  have p2 := h.out₀.pos
  rw [one_mul] at p1 p2
  have g1 : 0 < (1 - t) * (cross A.center C.center B.center + t * det z w) := by
    have := sub_pos.2 ht1; positivity
  have g2 : 0 < (1 - t) * (cross C.center A.center D.center + t * det (-z) w') := by
    have := sub_pos.2 ht1; positivity
  have aux {X d : ℝ} (hd0 : 0 < d) (hd : d < X) : (1 - t) * (X + t * d) < X := by
    nlinarith [mul_pos ht0 (sub_pos.2 hd), mul_pos (mul_pos ht0 ht0) hd0]
  have l1 := aux a3 a4
  have l2 := aux b3 b4
  have hdot (k v : ℂ) (hv : 0 ≤ dot k v) : 0 ≤ dot k ((t : ℂ) * v) := by
    rw [dot_smul]; exact mul_nonneg ht0.le hv
  have nAB : NonOverlap A (B.shift (t * w)) := by
    have := hm1.shift (v := 0) (w := t * w) (by rw [sub_zero]; exact hdot _ _ a1)
    rw [Placed.shift_zero] at this; exact this.nonOverlap
  have nCB : NonOverlap (C.shift (t * -z)) (B.shift (t * w)) :=
    (hn1.shift (v := t * -z) (w := t * w) (by
      rw [show (t : ℂ) * w - t * -z = t * (w + z) by ring]; exact hdot _ _ a2)).nonOverlap
  have nCD : NonOverlap (C.shift (t * -z)) (D.shift (t * (w' + -z))) :=
    (hm2.shift (v := t * -z) (w := t * (w' + -z)) (by
      rw [show (t : ℂ) * (w' + -z) - t * -z = t * w' by ring]; exact hdot _ _ b1)).nonOverlap
  have nAD : NonOverlap A (D.shift (t * (w' + -z))) := by
    have := hn2.shift (v := 0) (w := t * (w' + -z)) (by rw [sub_zero]; exact hdot _ _ b2)
    rw [Placed.shift_zero] at this; exact this.nonOverlap
  have hnew : Dimer A (B.shift (t * w)) (C.shift (t * -z)) (D.shift (t * (w' + -z))) := by
    refine ⟨⟨.inl rfl, nAB, nCB.symm, nAC, ?_, c1.le, c2.le, c3.le⟩,
      ⟨.inl rfl, nCD, nAD.symm, nAC.symm, ?_, d1.le, d2.le, d3.le⟩, ?_, ?_⟩
    · rw [one_mul]; simp only [Placed.shift_center]; rw [f1]; exact g1
    · rw [one_mul]; simp only [Placed.shift_center]; rw [f2]; exact g2
    · simp only [Placed.shift_center]; rw [f1]; linarith [h.sub]
    · simp only [Placed.shift_center]; rw [f1, f2]; linarith [h.total]
  have := hm _ _ _ hnew
  simp only [Placed.shift_center] at this
  rw [f1, f2] at this
  linarith

/-- A pair of least area has area `2 a_crit`. -/
lemma total_of_min (H : ComputerResults) (K : DimerComputations) (h : Dimer A B C D)
    (hm : IsMin A B C D) :
    cross A.center C.center B.center + cross C.center A.center D.center = 4 * acrit := by
  obtain ⟨t1, t2⟩ := h.outer_touch H K hm
  obtain ⟨a1, a2⟩ := (K.triple _ _ _ _ h.isDimerPair t1 t2
    (h.shared_touch H K hm)).area_eq_acrit h.isDimerPair.2.2.1.1
  rw [Outer.toPTriangle_area] at a1 a2
  linarith

end Dimer

/-! ### Existence of a pair of least area -/

lemma isClosed_outer {X : Type*} [TopologicalSpace X] {a b c : X → ℂ} {p q r : X → Circle}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hp : Continuous p)
    (hq : Continuous q) (hr : Continuous r) :
    IsClosed {x | Outer 1 ⟨a x, p x⟩ ⟨b x, q x⟩ ⟨c x, r x⟩} := by
  have e : {x | Outer 1 ⟨a x, p x⟩ ⟨b x, q x⟩ ⟨c x, r x⟩} =
      {x | NonOverlap ⟨a x, p x⟩ ⟨b x, q x⟩} ∩ ({x | NonOverlap ⟨b x, q x⟩ ⟨c x, r x⟩} ∩
      ({x | NonOverlap ⟨a x, p x⟩ ⟨c x, r x⟩} ∩ ({x | 0 ≤ cross (a x) (c x) (b x)} ∩
      ({x | 0 ≤ dot (a x - b x) (c x - b x)} ∩
      ({x | dot (b x - a x) (b x - a x) ≤ dot (c x - a x) (c x - a x)} ∩
      {x | dot (b x - c x) (b x - c x) ≤ dot (c x - a x) (c x - a x)}))))) := by
    ext x
    constructor
    · rintro ⟨-, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, by simpa using h4.le, h5, h6, h7⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨.inl rfl, h1, h2, h3,
        by rw [one_mul]; exact cross_pos_of_nonneg h2 h4 h1 h5 h6 h7, h5, h6, h7⟩
  rw [e]
  refine (isClosed_nonOverlap ha hp hb hq).inter ((isClosed_nonOverlap hb hq hc hr).inter
    ((isClosed_nonOverlap ha hp hc hr).inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))))
  · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

theorem exists_min_dimer {A B C D : Placed} (h : Dimer A B C D) :
    ∃ B' C' D', Dimer A B' C' D' ∧ Dimer.IsMin A B' C' D' := by
  let X := (ℂ × ℂ × ℂ) × (Circle × Circle × Circle)
  let S : Set X := {x | Dimer A ⟨x.1.1, x.2.1⟩ ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩}
  have hS : IsClosed S := by
    have e : S = {x | Outer 1 ⟨A.center, A.rot⟩ ⟨x.1.1, x.2.1⟩ ⟨x.1.2.1, x.2.2.1⟩} ∩
        ({x | Outer 1 ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩ ⟨A.center, A.rot⟩} ∩
        ({x | cross A.center x.1.2.1 x.1.1 ≤ 2 * acrit} ∩
        {x | cross A.center x.1.2.1 x.1.1 + cross x.1.2.1 A.center x.1.2.2 ≤ 4 * acrit})) := by
      ext x
      exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    rw [e]
    refine (isClosed_outer (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).inter ((isClosed_outer (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)).inter (IsClosed.inter ?_ ?_))
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
    · unfold cross; exact isClosed_le (by fun_prop) (by fun_prop)
  have hSc : IsCompact S := by
    have hK : IsCompact ((closedBall A.center 2.1 ×ˢ closedBall A.center 2.1 ×ˢ
        closedBall A.center 2.1) ×ˢ (univ : Set (Circle × Circle × Circle))) :=
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _))).prod isCompact_univ
    refine hK.of_isClosed_subset hS fun x hx ↦ ?_
    have hx : Dimer A ⟨x.1.1, x.2.1⟩ ⟨x.1.2.1, x.2.2.1⟩ ⟨x.1.2.2, x.2.2.2⟩ := hx
    have hL := hx.len_le
    have key (z : ℂ) (hz : dot (z - A.center) (z - A.center) ≤ 4.41) :
        z ∈ closedBall A.center 2.1 := by
      rw [← dist_sq_eq_dot] at hz
      rw [mem_closedBall]
      exact (pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero).1
        (hz.trans (by norm_num))
    refine ⟨⟨key _ (hx.out₁.leA.trans hL), key _ hL, key _ ?_⟩, mem_univ _⟩
    exact hx.out₀.leC.trans ((dot_sub_comm _ _).le.trans hL)
  have hf : Continuous fun x : X ↦
      cross A.center x.1.2.1 x.1.1 + cross x.1.2.1 A.center x.1.2.2 := by
    unfold cross; fun_prop
  obtain ⟨x, hx, hmin⟩ := hSc.exists_isMinOn
    ⟨((B.center, C.center, D.center), (B.rot, C.rot, D.rot)), h⟩ hf.continuousOn
  exact ⟨_, _, _, hx, fun B' C' D' h' ↦
    hmin (a := ((B'.center, C'.center, D'.center), (B'.rot, C'.rot, D'.rot))) h'⟩

/-- **Theorem 6.1**, assuming the calculations. Every dimer pair is the ice-ray dimer, up to
congruence. -/
theorem isGammaPair_of_isDimerPair (H : ComputerResults) (K : DimerComputations) {T₁ : PTriangle}
    {i : Fin 3} {T₀ : PTriangle} {j : Fin 3} (hD : IsDimerPair T₁ i T₀ j) :
    T₁.IsGammaPair i T₀ j 0 := by
  have h := Dimer.of_isDimerPair hD
  obtain ⟨B', C', D', h', hm'⟩ := exists_min_dimer h
  have h1 := h'.total_of_min H K hm'
  -- The given pair has least area as well.
  have hm : Dimer.IsMin (T₁.P (i + 1)) (T₁.P i) (T₁.P (i + 2)) (T₀.P j) := fun B'' C'' D'' h'' ↦
    h.total.trans (h1 ▸ hm' _ _ _ h'')
  obtain ⟨t1, t2⟩ := h.outer_touch H K hm
  obtain ⟨a1, a2⟩ := hD.2.2.1.1
  refine K.triple _ _ _ _ hD t1 ?_ (h.shared_touch H K hm)
  unfold PTriangle.OuterContact
  rw [a1, a2]; exact t2

/-- **Theorem 6.1**, for the areas, assuming the calculations. The triangles of a dimer pair have
area `a_crit`. -/
theorem dimerTheorem (H : ComputerResults) (K : DimerComputations) : DimerTheorem :=
  fun _ _ _ _ hD ↦ (isGammaPair_of_isDimerPair H K hD).area_eq_acrit hD.2.2.1.1

end PentagonPacking
