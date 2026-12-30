/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeSearch
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PairBox

/-!
# The searches for `pseudo_shared`, `pseudo_egressive` and `not_large`

This file explains the search in `PairBox.lean` and proves that it is correct. It does not run the
search.

One triangle `T₁` is attached to `T₀`, and its outer pentagon has double contact. We do not assume
that the pentagons of `T₀` touch. As in `HingeSearch.lean`, `T₀` is given by the states `(d, a, c)`
and `(e, a', c')` of two edges which meet in the centre of a pentagon `A`. The first one is the edge
shared with `T₁`. There is no triangle above the second one, and we need its state only for `T₀`.

The three fields differ in the conditions on `T₀` and in the bound for the area. These are in
`PairGoal`, so there is one search and one proof that it is correct. For `pseudo_shared` and
`pseudo_egressive` we search for a counterexample to the field, and show that the total area is too
large for a pseudo-dimer.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-! ### The states of the two edges -/

/-- The conditions on `T₀`, in terms of the states of two edges and its angle `α` at the hinge. The
pentagon `A` has its centre at `0`, `C` at `d`, and `D` at `e exp (-iα)`. Compare `HingeState`. -/
structure PairShape (G : PairGoal) (d a c e a' c' α : ℝ) : Prop where
  le_len : 1.72 ≤ d
  len_le : d ≤ 2.1
  low_le : G.low ≤ d * scale
  le_high : d * scale ≤ G.high
  len_mem : |e * scale - G.e| ≤ G.re
  ordered : G.ordered = true → d ≤ e
  pos : 0 < α
  le : α ≤ Real.pi / 2
  /-- The angle at `C` is not obtuse. -/
  acute : e * Real.cos α ≤ d
  /-- The angle at `D` is not obtuse. -/
  acute' : d * Real.cos α ≤ e
  le_third : (2 * kappa) ^ 2 ≤ d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α
  third_le : (d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α) * scale ^ 2 ≤ G.high ^ 2
  nCD : NonOverlap (atAngle d c) (atAngle (e * unitAt (-α)) (a' + Real.pi - α))
  nDA : NonOverlap (atAngle 0 a') (atAngle e c')
  /-- The angle is not large along the second edge, see `PTriangle.large_iff`. -/
  not_large : G.notLarge = true → Real.sin (5 * (a' - c')) ≤ 0

/-- The assumptions of the calculation: `T₁` has the outer pentagon with centre `b`. -/
structure PairState (G : PairGoal) (d a c w e a' c' : ℝ) (b : ℂ) (k : ℤ) : Prop extends
    PairShape G d a c e a' c' (hingeAngle a c' k) where
  a_mem : a ∈ Set.Icc 0 (2 * Real.pi / 5)
  c_mem : c ∈ Set.Icc 0 (2 * Real.pi / 5)
  w_mem : w ∈ Set.Icc 0 (2 * Real.pi / 5)
  a_mem' : a' ∈ Set.Icc 0 (2 * Real.pi / 5)
  c_mem' : c' ∈ Set.Icc 0 (2 * Real.pi / 5)
  k_mem : k ∈ [(0 : ℤ), 1, 2]
  outer : OuterAt d a c w b
  side : SideCondition.attached.Holds d b
  aZero_lt : aZero < d * b.im / 2
  sub : d * b.im / 2 ≤ acrit

/-! ### Existence of the states -/

/-- The angle is large along an edge if and only if `sin (5 (a - c)) > 0`, for the rotations `a` and
`c` of its two pentagons relative to the edge. -/
lemma PTriangle.large_iff {T : PTriangle} {k : Fin 3} {d a c : ℝ}
    (h : EdgeState (T.P (k + 2)) (T.P (k + 1)) d a c) :
    T.Large k ↔ 0 < Real.sin (5 * (a - c)) := by
  obtain ⟨-, u, -, ha, hc⟩ := h
  have key : ((T.P (k + 2)).rot * (T.P (k + 1)).rot⁻¹) ^ 5 = Circle.exp (5 * (a - c)) := by
    have h5 : Circle.exp (5 * (a - c)) = Circle.exp (a - c) ^ 5 := by
      rw [← Circle.exp_natCast_mul]
      push_cast
      rfl
    rw [h5, mul_pow, inv_pow, ha, hc, ← inv_pow, ← mul_pow, Circle.exp_sub]
    congr 1
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul, div_eq_mul_inv]
  rw [Large, LargeAngle, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.coe_pow, key,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A reflection does not change whether an angle is large. -/
lemma PTriangle.mirror_large (T : PTriangle) (k : Fin 3) : T.mirror.Large (-k) ↔ T.Large k := by
  simp only [Large, LargeAngle, PTriangle.mirror, Placed.mirror, (neg_fin_three k).1,
    (neg_fin_three k).2]
  rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, Complex.conj_conj, mul_comm]

/-- The edges of `T₀` are at most `2.1`, except perhaps the third one. This is
`PTriangle.len_le_of_area` for both orders of the edges. -/
lemma PTriangle.len_le_of_area' {T : PTriangle} {j k : Fin 3} (o : ¬ T.IsObtuse) (hk : k ≠ j)
    (h1 : 1.72 ≤ T.len j) (ha : T.area ≤ 1.36) : T.len k ≤ 2.1 := by
  have hk' : ∀ j k : Fin 3, k ≠ j → j = k + 2 ∨ -j = -k + 2 := by decide
  rcases hk' j k hk with rfl | hk'
  · exact len_le_of_area o h1 ha
  · rw [← mirror_len] at h1 ⊢
    rw [hk'] at h1
    exact len_le_of_area (mirror_isObtuse o) h1 (by rwa [mirror_area])

/-- The triangles have states, if the hinge is the first pentagon of the edge of `T₁`. -/
lemma PTriangle.exists_pairState_aux {G : PairGoal} {T₁ T₀ : PTriangle} {i j : Fin 3}
    (o₀ : ¬ T₀.IsObtuse) (o₁ : ¬ T₁.IsObtuse) (h : T₁.Attaches i T₀ j) (ha : T₁.area ≤ acrit)
    (c : T₁.OuterContact i) (hlow : G.low ≤ T₀.len j * scale)
    (hhigh : ∀ l, T₀.len l * scale ≤ G.high) (hmem : |T₀.len (j + 1) * scale - G.e| ≤ G.re)
    (hord : G.ordered = true → T₀.len j ≤ T₀.len (j + 1))
    (hl : G.notLarge = true → ¬ T₀.Large (j + 1)) :
    ∃ d a c w e a' c' b m, PairState G d a c w e a' c' b m ∧ T₁.area = d * b.im / 2 ∧
      T₀.area = d * e * Real.sin (hingeAngle a c' m) / 2 := by
  obtain ⟨⟨a1, a2⟩, hlong⟩ := h
  obtain ⟨e1, e2, e3, e4, -, n2, n3⟩ := fin_three_add j
  obtain ⟨-, -, -, -, m1, -, -⟩ := fin_three_add i
  obtain ⟨a, haI, c, hcI, s1⟩ := exists_edgeState (T₁.disjoint_interior m1)
  obtain ⟨a', haI', c', hcI', s2⟩ := exists_edgeState (T₀.disjoint_interior n3.symm)
  generalize dist (T₁.P (i + 1)).center (T₁.P (i + 2)).center = d at s1
  generalize dist (T₀.P j).center (T₀.P (j + 2)).center = e at s2
  obtain ⟨w, hw, b, hb, l0, l1, l2, area₁⟩ := PTriangle.exists_outerAt o₁ ‹_› s1
  rw [← a1, ← a2] at s1
  obtain ⟨α, h0, h1, ⟨m, hm, rfl⟩, area₀, r0, r1, r2, hn⟩ :=
    PTriangle.exists_angle o₀ s1 s2 haI hcI'
  have hlen := PTriangle.len_mem o₁ hlong ha
  rw [l0] at hlen
  have hd : 0 < d := by linarith [hlen.1]
  have he : 0 < e := s2.1
  have hn' (k : Fin 3) : T₀.len k ^ 2 ≤ T₀.len (k + 1) ^ 2 + T₀.len (k + 2) ^ 2 :=
    not_lt.1 fun h ↦ o₀ ⟨k, h⟩
  have g0 := hn' j
  have g1 := hn' (j + 1)
  rw [r0, r1, r2] at g0
  rw [e3, e4, r0, r1, r2] at g1
  refine ⟨d, a, c, w, e, a', c', b, m, ?_, area₁, area₀⟩
  exact {
    le_len := hlen.1
    len_le := hlen.2
    low_le := r0 ▸ hlow
    le_high := r0 ▸ hhigh j
    len_mem := r1 ▸ hmem
    ordered := fun h ↦ by rw [← r0, ← r1]; exact hord h
    pos := h0
    le := h1
    acute := le_of_mul_le_mul_left (by nlinarith) hd
    acute' := le_of_mul_le_mul_left (by nlinarith) he
    le_third := by
      rw [← r2]
      refine pow_le_pow_left₀ (by linarith [kappa_pos]) ?_ 2
      refine Placed.two_kappa_le_dist (T₀.disjoint_interior ?_)
      rw [e1, e2]
      exact n2.symm
    third_le := by
      rw [← r2, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg dist_nonneg scale_pos.le) (hhigh _) 2
    nCD := hn
    nDA := by
      obtain ⟨-, v, hv, ea, ec⟩ := s2
      exact nonOverlap_of_image
        (toSet_eq_image (P := T₀.P j) (o := (T₀.P j).center) (z := 0) (by ring) ea)
        (toSet_eq_image (z := e) (by rw [hv]; ring) ec) (T₀.disjoint_interior n3.symm)
    not_large := fun h ↦ by
      have h2 := hl h
      rw [large_iff (d := e) (a := a') (c := c') (by rw [e3, e4]; exact s2)] at h2
      exact not_lt.1 h2
    a_mem := haI
    c_mem := hcI
    w_mem := hw
    a_mem' := haI'
    c_mem' := hcI'
    k_mem := hm
    outer := hb
    side := ⟨by rw [← l1, ← l0]; exact hlong _, by rw [← l2, ← l0]; exact hlong _⟩
    aZero_lt := area₁ ▸ T₁.aZero_lt_area o₁
    sub := area₁ ▸ ha }

/-- The triangles have states, possibly after a reflection. The edge `k` of `T₀` is the second
edge. -/
theorem PTriangle.exists_pairState {G : PairGoal} {T₁ T₀ : PTriangle} {i j k : Fin 3}
    (o₀ : ¬ T₀.IsObtuse) (o₁ : ¬ T₁.IsObtuse) (h : T₁.Attaches i T₀ j) (ha : T₁.area ≤ acrit)
    (c : T₁.OuterContact i) (hk : k ≠ j) (hlow : G.low ≤ T₀.len j * scale)
    (hhigh : ∀ l, T₀.len l * scale ≤ G.high) (hmem : |T₀.len k * scale - G.e| ≤ G.re)
    (hord : G.ordered = true → T₀.len j ≤ T₀.len k) (hl : G.notLarge = true → ¬ T₀.Large k) :
    ∃ d a c w e a' c' b m, PairState G d a c w e a' c' b m ∧ T₁.area = d * b.im / 2 ∧
      T₀.area = d * e * Real.sin (hingeAngle a c' m) / 2 := by
  have hk' : ∀ j k : Fin 3, k ≠ j → k = j + 1 ∨ -k = -j + 1 := by decide
  rcases hk' j k hk with rfl | hk'
  · exact exists_pairState_aux o₀ o₁ h ha c hlow hhigh hmem hord hl
  · rw [← mirror_len] at hlow hmem
    simp only [← mirror_len T₀ j, ← mirror_len T₀ k, ← mirror_large T₀ k] at hord hl
    rw [hk'] at hmem hord hl
    have := exists_pairState_aux (G := G) (mirror_isObtuse o₀) (mirror_isObtuse o₁) h.mirror
      (by rwa [mirror_area]) c.mirror hlow (fun l ↦ by rw [← neg_neg l, mirror_len]; exact hhigh _)
      hmem hord hl
    simpa only [mirror_area] using this

/-! ### Correctness -/

/-- If the angle is large for all states in the box, then it is large for each of them. -/
lemma EdgeBox.sin_pos_of_surelyLarge {B : EdgeBox} {d a c : ℝ} (hB : B.Mem d a c)
    (h : B.surelyLarge = true) : 0 < Real.sin (5 * (a - c)) := by
  have h1 := abs_le.1 hB.a
  have h2 := abs_le.1 hB.c
  have hlt {s t : ℤ} (h : s < t) : angle s < angle t :=
    lt_of_not_ge fun h' ↦ absurd (angle_le_angle.1 h') (not_le.2 h)
  have e1 := angle_mul_scale 1
  have e2 := angle_mul_scale (-1)
  have e3 := angle_mul_scale (-2)
  rw [one_mul] at e1
  rw [neg_one_mul] at e2
  push_cast at e1 e2 e3
  simp only [surelyLarge, Bool.or_eq_true, Bool.and_eq_true, intLt_iff] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h3 := hlt h3
    have h4 := hlt h4
    rw [angle_zero, angle_sub, angle_sub, angle_add] at h3
    rw [angle_add, angle_sub, angle_add, e1] at h4
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · have h3 := hlt h3
    have h4 := hlt h4
    rw [angle_sub, angle_sub, angle_add, e3] at h3
    rw [angle_add, angle_sub, angle_add, e2] at h4
    rw [← Real.sin_add_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

namespace PairGoal

variable {G : PairGoal} {B : HingeBox} {d a c w e a' c' : ℝ} {b : ℂ}

theorem not_excluded (hB : B.Mem d a c e a' c') (hU : B.U.Small) (hV : B.V.Small)
    (H : PairShape G d a c e a' c' (hingeAngle a c' B.k)) : G.excluded B = false := by
  have hα := abs_le.1 (HingeBox.abs_hingeAngle_sub_le hB)
  have hs := scale_pos
  have p1 := H.le_len
  obtain ⟨d1, d2⟩ := hB.fst.len_bounds
  obtain ⟨e1, e2⟩ := hB.snd.len_bounds
  have d00 : (0 : ℝ) ≤ ((B.U.d - B.U.rd : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 hU.nonneg
  have e00 : (0 : ℝ) ≤ ((B.V.d - B.V.rd : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 hV.nonneg
  have he : 0 < e := by
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left (e00.trans e1) hs) fun h0 ↦ ?_
    have h2 := Placed.two_kappa_le_dist H.nDA
    rw [← h0] at h2
    change 2 * kappa ≤ dist (0 : ℂ) ((0 : ℝ) : ℂ) at h2
    rw [Complex.ofReal_zero, dist_self] at h2
    linarith [kappa_pos]
  have ho : B.overlaps = false := by
    rw [← Bool.not_eq_true]
    exact fun ho ↦ HingeBox.not_nonOverlap hB (by linarith) he ho H.nCD
  have ho' : B.V.overlaps = false := by
    rw [← Bool.not_eq_true]
    exact fun ho ↦ EdgeBox.not_nonOverlap hB.snd he ho H.nDA
  have hL : (G.notLarge && B.V.surelyLarge) = false := by
    rw [Bool.and_eq_false_imp, ← Bool.not_eq_true]
    exact fun h1 h2 ↦ (H.not_large h1).not_gt (EdgeBox.sin_pos_of_surelyLarge hB.snd h2)
  have p2 := H.low_le
  have p3 := H.le_high
  have p4 := H.pos
  have p5 := H.le
  have p6 := H.ordered
  have p7 := H.acute
  have p7' := H.acute'
  have p8 := H.le_third
  have p9 := H.third_le
  generalize hingeAngle a c' B.k = α at *
  have q1 : 0 < B.angle + B.radius := by
    by_contra hn
    have := angle_le_angle.2 (not_lt.1 hn)
    rw [angle_add, angle_zero] at this
    linarith
  have q2 : B.angle - B.radius ≤ quarter := by
    by_contra hn
    refine absurd (angle_le_angle.1 (?_ : angle (B.angle - B.radius) ≤ angle quarter)) hn
    rw [angle_sub, angle_quarter]
    linarith
  have q3 : intLe (B.angle + B.radius) 0 = false := by
    rw [← Bool.not_eq_true, intLe_iff]; omega
  have q4 : intLt quarter (B.angle - B.radius) = false := by
    rw [← Bool.not_eq_true, intLt_iff]; omega
  have hq : quarter = 2621440 := rfl
  have hsc : scale = 1048576 := rfl
  simp only [excluded, q3, q4, Bool.or_false, Bool.cond_false, ho, ho', hL, intMax_eq, intMin_eq]
  set lo := max 0 (B.angle - B.radius) with hlo
  set hi := min quarter (B.angle + B.radius) with hhi
  -- the cosine of the angle at the hinge
  have l1 : angle lo ≤ α := by
    rcases max_choice 0 (B.angle - B.radius) with h | h <;> rw [hlo, h]
    · rw [angle_zero]; exact p4.le
    · rw [angle_sub]; linarith
  have l2 : α ≤ angle hi := by
    rcases min_choice quarter (B.angle + B.radius) with h | h <;> rw [hhi, h]
    · rw [angle_quarter]; exact p5
    · rw [angle_add]; linarith
  have hlo0 : 0 ≤ angle lo := by rw [← angle_zero]; exact angle_le_angle.2 (le_max_left _ _)
  have hhi1 : angle hi ≤ Real.pi / 2 := by
    rw [← angle_quarter]; exact angle_le_angle.2 (min_le_left _ _)
  have hpi := Real.pi_pos
  have c1 : ((sinPoint (quarter - hi)).lo : ℝ) ≤ Real.cos α * scale := by
    have h := (sinPoint_mem (t := quarter - hi) (by omega) (by omega)).1
    rw [angle_sub, angle_quarter, Real.sin_pi_div_two_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.cos_le_cos_of_nonneg_of_le_pi p4.le (by linarith) l2) hs.le)
  have c2 : Real.cos α * scale ≤ (sinPoint (quarter - lo)).hi := by
    have h := (sinPoint_mem (t := quarter - lo) (by omega) (by omega)).2
    rw [angle_sub, angle_quarter, Real.sin_pi_div_two_sub] at h
    exact le_trans (mul_le_mul_of_nonneg_right
      (Real.cos_le_cos_of_nonneg_of_le_pi hlo0 (by linarith) l1) hs.le) h
  have c0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, p5⟩
  have c3 := Real.cos_le_one α
  generalize (sinPoint (quarter - hi)).lo = cl at *
  generalize (sinPoint (quarter - lo)).hi = ch at *
  generalize B.U.d - B.U.rd = d₀ at *
  generalize B.U.d + B.U.rd = d₁ at *
  generalize B.V.d - B.V.rd = e₀ at *
  generalize B.V.d + B.V.rd = e₁ at *
  have hd' : 0 < d * scale := mul_pos (by linarith) hs
  have he' : 0 < e * scale := mul_pos he hs
  -- an angle of `T₀` next to the hinge is not obtuse
  have key {x y : ℝ} {x₀ y₁ : ℤ} (h0 : (0 : ℝ) ≤ x₀) (h1 : x₀ ≤ x * scale) (h2 : y * scale ≤ y₁)
      (h : x * Real.cos α ≤ y) : x₀ * cl ≤ y₁ * scale := by
    have : (x₀ : ℝ) * cl ≤ y₁ * scale := by
      calc (x₀ : ℝ) * cl ≤ x₀ * (Real.cos α * scale) := mul_le_mul_of_nonneg_left c1 h0
        _ ≤ (x * scale) * (Real.cos α * scale) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg c0 hs.le)
        _ = x * Real.cos α * scale * scale := by ring
        _ ≤ y * scale * scale :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hs.le) hs.le
        _ ≤ y₁ * scale := mul_le_mul_of_nonneg_right h2 hs.le
    exact_mod_cast this
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp]
  simp only [← Bool.not_eq_true, intLt_iff, not_lt]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, fun h ↦ ?_⟩, key e00 e1 d2 p7⟩, key d00 d1 e2 p7'⟩, ?_⟩, ?_⟩
  · exact_mod_cast p2.trans d2
  · exact_mod_cast d1.trans p3
  · have : (d₀ : ℝ) ≤ e₁ := by linarith [mul_le_mul_of_nonneg_right (p6 h) hs.le]
    exact_mod_cast this
  · set g := max (e₁ - d₀) (d₁ - e₀) with hg
    have g1 : ((e₁ - d₀ : ℤ) : ℝ) ≤ g := Int.cast_le.2 (le_max_left _ _)
    have g2 : ((d₁ - e₀ : ℤ) : ℝ) ≤ g := Int.cast_le.2 (le_max_right _ _)
    push_cast at g1 g2
    have g3 : (e * scale - d * scale) ^ 2 ≤ (g : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have g4 : (d * scale) * (e * scale) * ((1 - Real.cos α) * scale) ≤
        (d₁ * e₁ : ℝ) * (scale - cl) := by
      refine mul_le_mul (mul_le_mul d2 e2 he'.le (hd'.le.trans d2)) (by linarith)
        (mul_nonneg (by linarith) hs.le) (mul_nonneg (hd'.le.trans d2) (he'.le.trans e2))
    have hG : (2878337941504 : ℝ) ≤ (2 * kappa) ^ 2 * scale ^ 2 := by
      have h := Iv.mem_kappa.1
      simp only [Iv.kappa] at h
      push_cast at h
      rw [← mul_pow, mul_assoc]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
        (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) 2)
    have : (2878337941504 * scale : ℝ) ≤ g * g * scale + 2 * d₁ * e₁ * (scale - cl) := by
      have g6 := mul_le_mul_of_nonneg_right p8 (pow_pos hs 3).le
      have g7 := mul_le_mul_of_nonneg_right hG hs.le
      have g8 := mul_le_mul_of_nonneg_right g3 hs.le
      linear_combination g6 + g7 + g8 + 2 * g4
    exact_mod_cast this
  · have g1 : (d₀ * e₀ : ℝ) * (scale - ch) ≤ (d₀ * e₀) * ((1 - Real.cos α) * scale) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg d00 e00)
    have g2 : (d₀ * e₀ : ℝ) * ((1 - Real.cos α) * scale) ≤
        (d * scale) * (e * scale) * ((1 - Real.cos α) * scale) :=
      mul_le_mul_of_nonneg_right (mul_le_mul d1 e1 e00 hd'.le)
        (mul_nonneg (by linarith) hs.le)
    have : (2 * d₀ * e₀ * (scale - ch) : ℝ) ≤ G.high * G.high * scale := by
      have g3 := mul_le_mul_of_nonneg_right p9 hs.le
      have g4 := mul_nonneg (sq_nonneg (d - e)) (pow_pos hs 3).le
      linear_combination 2 * g1 + 2 * g2 + g3 + g4
    exact_mod_cast this

theorem le_of_passes (hB : B.Mem d a c e a' c') (hU : B.U.Small) (hV : B.V.Small)
    (H : PairState G d a c w e a' c' b B.k)
    (h : G.passes B (Thunk.mk fun _ ↦ B.U.attachedLow) = true) :
    (G.target : ℝ) ≤
      (d * b.im / 2 + d * e * Real.sin (hingeAngle a c' B.k) / 2) * scale := by
  have h0 := HingeBox.areaLow_le_of_pos hB hU hV H.pos H.le
  have h1 := EdgeBox.attachedLow_le hB.fst hU H.le_len H.len_le H.w_mem H.outer H.side H.aZero_lt
  have a1 := aZero_scale_le H.aZero_lt
  have ha := acrit_bounds.2
  have b1 := H.sub
  simp only [passes, bif_intLe] at h
  change (if _ then _ else intLe 1353046 B.U.attachedLow ||
    intLe G.target (B.areaLow + B.U.attachedLow)) = true at h
  split_ifs at h with hr
  · rw [intLe_iff] at h
    have h3 : (G.target : ℝ) ≤ B.areaLow + 1297088 := by exact_mod_cast h
    push_cast at a1
    linarith
  · simp only [Bool.or_eq_true, intLe_iff] at h
    rcases h with h | h
    · -- the bound for `T₁` is larger than `a_crit`
      have h3 : (1353046 : ℝ) ≤ B.U.attachedLow := by exact_mod_cast h
      rw [scale_cast] at h1
      linarith
    · have h3 : (G.target : ℝ) ≤ B.areaLow + B.U.attachedLow := by exact_mod_cast h
      linarith

/-- The tree may have any depth. If it is too small, then the search fails. -/
theorem le_of_search {n p : ℕ} (hB : B.Mem d a c e a' c') (hU : B.U.Small) (hV : B.V.Small)
    (H : PairState G d a c w e a' c' b B.k)
    (h : G.search n B (Bounds.of EdgeBox.attachedLow p B.U) = true) :
    (G.target : ℝ) ≤
      (d * b.im / 2 + d * e * Real.sin (hingeAngle a c' B.k) / 2) * scale := by
  induction n generalizing B p with
  | zero =>
    cases p with
    | zero => simp [Bounds.of, search] at h
    | succ p =>
      simp only [Bounds.of, search, not_excluded hB hU hV H.toPairShape, Bool.false_or] at h
      exact le_of_passes hB hU hV H h
  | succ n ih =>
    cases p with
    | zero => simp [Bounds.of, search] at h
    | succ p =>
      simp only [Bounds.of, search, not_excluded hB hU hV H.toPairShape, Bool.false_or,
        Bool.or_eq_true, bif_intLe] at h
      rcases h with h | h
      · exact le_of_passes hB hU hV H h
      split_ifs at h <;> rw [Bool.and_eq_true] at h
      · have hs := hU.halves hB.fst.rd_nonneg
        rcases hB.fst.halves with h1 | h1
        · exact ih (B := ⟨B.U.halves.1, B.V, B.k⟩) (p := p) ⟨h1, hB.snd⟩ hs.1 hV H h.1
        · exact ih (B := ⟨B.U.halves.2, B.V, B.k⟩) (p := p) ⟨h1, hB.snd⟩ hs.2 hV H h.2
      · have hs := hV.halves hB.snd.rd_nonneg
        rcases hB.snd.halves with h1 | h1
        · exact ih (B := ⟨B.U, B.V.halves.1, B.k⟩) (p := p + 1) ⟨hB.fst, h1⟩ hU hs.1 H h.1
        · exact ih (B := ⟨B.U, B.V.halves.2, B.k⟩) (p := p + 1) ⟨hB.fst, h1⟩ hU hs.2 H h.2

lemma checkParts_one {m n lo len i : ℕ} (h : G.checkParts m n lo len = true) (h1 : lo ≤ i)
    (h2 : i < lo + len) : G.checkParts m n i 1 = true := by
  rw [checkParts, List.all_eq_true] at h ⊢
  intro j hj
  obtain rfl : j = i := by
    have := List.mem_range'_1.1 hj
    omega
  exact h j (List.mem_range'_1.2 ⟨h1, h2⟩)

/-- If the search succeeds for all parts, then the inequality `G` holds for all states. -/
theorem le_of_checkParts {m n : ℕ} {k : ℤ} (h : ∀ i < 2 ^ m, G.checkParts m n i 1 = true)
    (hs : G.second.Small) (H : PairState G d a c w e a' c' b k) :
    (G.target : ℝ) ≤ (d * b.im / 2 + d * e * Real.sin (hingeAngle a c' k) / 2) * scale := by
  obtain ⟨s, hs1, hU, hUs⟩ := (EdgeBox.full_mem H.le_len H.len_le H.a_mem H.c_mem).exists_part
    (m := m) ⟨by decide, by decide⟩
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  have hV : G.second.Mem e a' c' := by
    refine ⟨H.len_mem, ?_, ?_⟩ <;> simp only [second, e1] <;> rw [abs_le]
    · constructor <;> linarith [H.a_mem'.1, H.a_mem'.2]
    · constructor <;> linarith [H.c_mem'.1, H.c_mem'.2]
  have h' := h s hs1
  simp only [checkParts, List.all_eq_true] at h'
  exact le_of_search (B := ⟨EdgeBox.part m s EdgeBox.full, G.second, k⟩) ⟨hU, hV⟩ hUs hs H
    (h' s (List.mem_range'_1.2 ⟨le_rfl, by omega⟩) k H.k_mem)

/-- The search bounds the areas of the triangles themselves. -/
lemma le_area_of_checkParts {m n : ℕ} {T₁ T₀ : PTriangle} {i j k : Fin 3}
    (h : ∀ i < 2 ^ m, G.checkParts m n i 1 = true) (hs : G.second.Small)
    (o₀ : ¬ T₀.IsObtuse) (o₁ : ¬ T₁.IsObtuse) (h1 : T₁.Attaches i T₀ j) (ha : T₁.area ≤ acrit)
    (c : T₁.OuterContact i) (hk : k ≠ j) (hlow : G.low ≤ T₀.len j * scale)
    (hhigh : ∀ l, T₀.len l * scale ≤ G.high) (hmem : |T₀.len k * scale - G.e| ≤ G.re)
    (hord : G.ordered = true → T₀.len j ≤ T₀.len k) (hl : G.notLarge = true → ¬ T₀.Large k) :
    (G.target : ℝ) ≤ (T₁.area + T₀.area) * scale := by
  obtain ⟨d, a, c, w, e, a', c', b, m, H, e1, e0⟩ :=
    PTriangle.exists_pairState o₀ o₁ h1 ha c hk hlow hhigh hmem hord hl
  rw [e1, e0]
  exact le_of_checkParts h hs H

end PairGoal

/-! ### The three fields -/

/-- The edges `i` of `T₁` and `j` of `T₀` are the same. -/
lemma PTriangle.Adj.len_eq {T₁ T₀ : PTriangle} {i j : Fin 3} (h : T₁.Adj i T₀ j) :
    T₀.len j = T₁.len i := by
  rw [len, len, h.1, h.2, dist_comm]

/-- The lengths of the edges of `T₀`, if its area is not much larger than `a_crit`. -/
lemma PTriangle.len_bounds_of_attaches {T₁ T₀ : PTriangle} {i j : Fin 3} (o₀ : ¬ T₀.IsObtuse)
    (o₁ : ¬ T₁.IsObtuse) (h : T₁.Attaches i T₀ j) (ha : T₁.area ≤ acrit)
    (ht : T₁.area + T₀.area ≤ 2 * acrit + epsM) :
    1.72 ≤ T₀.len j ∧ ∀ k, T₀.len k ≤ 2.1 := by
  have hj := PTriangle.len_mem o₁ h.2 ha
  rw [← h.1.len_eq] at hj
  have h0 := T₁.aZero_lt_area o₁
  have h1 := acrit_bounds.2
  rw [aZero] at h0
  rw [epsM] at ht
  refine ⟨hj.1, fun k ↦ ?_⟩
  by_cases hk : k = j
  · exact hk ▸ hj.2
  · exact len_le_of_area' o₀ hk hj.1 (by linarith)

/-- The field `pseudo_shared` of `SeparatedCalculations`, if the search succeeds for all parts. -/
theorem pseudo_shared_of_search {m n : ℕ}
    (h : ∀ i < 2 ^ m, PairGoal.pseudoShared.checkParts m n i 1 = true) (T₁ : PTriangle) (i : Fin 3)
    (T₀ : PTriangle) (j : Fin 3) (hp : IsPseudoDimer T₁ i T₀ j) (c : T₁.OuterContact i) :
    T₁.len i < 1.8 := by
  obtain ⟨o₀, o₁, h1, ha, ⟨k, hk, hle⟩, ht⟩ := hp
  by_contra hn
  have hc := acrit_bounds.2
  have hl := (len_bounds_of_attaches o₀ o₁ h1 ha (by rw [epsM]; linarith)).2
  rw [not_lt, ← h1.1.len_eq] at hn
  have key := PairGoal.le_area_of_checkParts h ⟨by decide, by decide⟩ o₀ o₁ h1 ha c hk
    (by simp only [PairGoal.pseudoShared, scale_cast]; push_cast; linarith)
    (fun l ↦ by
      simp only [PairGoal.pseudoShared]; push_cast; rw [scale_cast]; linarith [hl l])
    (by
      simp only [PairGoal.pseudoShared, scale_cast]
      rw [abs_le]
      push_cast
      constructor <;> linarith [hl k])
    (fun _ ↦ hle) (fun h ↦ by simp [PairGoal.pseudoShared] at h)
  simp only [PairGoal.pseudoShared, scale_cast] at key
  push_cast at key
  linarith

/-- The field `pseudo_egressive`, if the search succeeds for all parts. -/
theorem pseudo_egressive_of_search {m n : ℕ}
    (h : ∀ i < 2 ^ m, PairGoal.pseudoEgressive.checkParts m n i 1 = true) (T₁ : PTriangle)
    (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) (hp : IsPseudoDimer T₁ i T₀ j)
    (c : T₁.OuterContact i) : ∃ k, 1.8 < T₀.len k := by
  obtain ⟨o₀, o₁, h1, ha, ⟨k, hk, hle⟩, ht⟩ := hp
  by_contra! hl
  have hc := acrit_bounds.2
  have hj := (len_bounds_of_attaches o₀ o₁ h1 ha (by rw [epsM]; linarith)).1
  have key := PairGoal.le_area_of_checkParts h ⟨by decide, by decide⟩ o₀ o₁ h1 ha c hk
    (by simp only [PairGoal.pseudoEgressive, scale_cast]; push_cast; linarith)
    (fun l ↦ by simp only [PairGoal.pseudoEgressive, scale_cast]; push_cast; linarith [hl l])
    (by
      simp only [PairGoal.pseudoEgressive, scale_cast]
      rw [abs_le]
      push_cast
      constructor <;> linarith [hl k])
    (fun _ ↦ hle) (fun h ↦ by simp [PairGoal.pseudoEgressive] at h)
  simp only [PairGoal.pseudoEgressive, scale_cast] at key
  push_cast at key
  linarith

/-- The field `not_large`, if the search succeeds for all parts. -/
theorem not_large_of_search {m n : ℕ}
    (h : ∀ i < 2 ^ m, PairGoal.notLargeAngle.checkParts m n i 1 = true) (T₁ : PTriangle)
    (i : Fin 3) (T₀ : PTriangle) (j k : Fin 3) (o₀ : ¬ T₀.IsObtuse) (o₁ : ¬ T₁.IsObtuse)
    (h1 : T₁.Attaches i T₀ j) (ha : T₁.area ≤ acrit) (hk : k ≠ j) (hlen : 1.8 ≤ T₀.len k)
    (hl : ¬ T₀.Large k) (c : T₁.OuterContact i) : 2 * acrit + epsM < T₁.area + T₀.area := by
  by_contra hn
  have hc := acrit_bounds.2
  obtain ⟨hj, hl'⟩ := len_bounds_of_attaches o₀ o₁ h1 ha (not_lt.1 hn)
  have key := PairGoal.le_area_of_checkParts h ⟨by decide, by decide⟩ o₀ o₁ h1 ha c hk
    (by simp only [PairGoal.notLargeAngle, scale_cast]; push_cast; linarith)
    (fun l ↦ by
      simp only [PairGoal.notLargeAngle]; push_cast; rw [scale_cast]; linarith [hl' l])
    (by
      simp only [PairGoal.notLargeAngle, scale_cast]
      rw [abs_le]
      push_cast
      constructor <;> linarith [hl' k])
    (fun h ↦ by simp [PairGoal.notLargeAngle] at h) (fun _ ↦ hl)
  simp only [PairGoal.notLargeAngle, scale_cast] at key
  push_cast at key
  rw [epsM] at hn
  linarith

end PentagonPacking
