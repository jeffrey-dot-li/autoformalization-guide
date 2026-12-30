/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import AutoformalizationGuide.CaseStudy.PentagonPacking.IsoscelesContact
public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeBox

/-!
# The search for `pseudo_area3`

This file explains the search in `HingeBox.lean` and proves that it is correct. It does not run the
search.

Two triangles `T₁` and `T₂` are attached to two edges of `T₀`. The two edges meet in the centre of a
pentagon `A`, the *hinge*. Let `C` be the other pentagon of the edge of `T₁`, and `D` that of the
edge of `T₂`. The state of the first edge, from `A` to `C`, is `(d, a, c)`. The state of the second
edge, from `D` to `A`, is `(e, a', c')`. So `T₁` and `T₂` are above their edges, as in `OuterAt`.

* The rotation of `A` is `a` relative to the first edge and `c'` relative to the second one. This
  gives the angle `α` of `T₀` at `A`, up to multiples of `2π/5` (`hingeAngle`).
* So the two states determine `T₀`. Its area is `d e sin α / 2`.
* The bound for `T₁` depends only on the first state, and the bound for `T₂` only on the second one.
  Each is used for many pairs. `Bounds` is a tree which computes a bound when it is needed for the
  first time, and stores it.

If the hinge is the second pentagon of the edge of `T₁`, then we reflect the plane
(`PTriangle.mirror`).

`pseudo_area3_of_search` says that the field `pseudo_area3` holds if the search succeeds. It has two
assumptions which the field `pseudo_area3` of `Calculations` does not have: the longest edge of `T₀`
is longer than `1.8`, which is Lemma 5.2, and the area of `T₂` is at most `a_crit + 2 ε_M`. In the
other case the claim follows from Lemma 5.4.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-! ### The states of the two edges -/

/-- The angle of `T₀` at the hinge. Only `k = 0, 1, 2` can give an angle between `0` and `π/2`. -/
noncomputable def hingeAngle (a c' : ℝ) (k : ℤ) : ℝ := c' - a + (2 * k - 1) * (Real.pi / 5)

/-- The conditions on `T₀`, in terms of the states of two edges and its angle `α` at the hinge. The
pentagon `A` has its centre at `0`, `C` at `d`, and `D` at `e exp (-iα)`. -/
structure HingeState (d a c e a' : ℝ) (α : ℝ) : Prop where
  le_len : 1.72 ≤ d
  len_le : d ≤ e
  lt_len : 1.8 < e
  len_le' : e ≤ 2.1
  pos : 0 < α
  le : α ≤ Real.pi / 2
  /-- The third edge is at most as long as the second one. -/
  third_le : d ≤ 2 * e * Real.cos α
  /-- The angle at `C` is not obtuse. -/
  acute : e * Real.cos α ≤ d
  le_third : (2 * kappa) ^ 2 ≤ d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α
  nCD : NonOverlap (atAngle d c) (atAngle (e * unitAt (-α)) (a' + Real.pi - α))

/-- The assumptions of the calculation: `T₁` has the outer pentagon with centre `b`, and `T₂` the
one with centre `b'`. -/
structure PseudoState₃ (d a c w e a' c' w' : ℝ) (b b' : ℂ) (k : ℤ) : Prop extends
    HingeState d a c e a' (hingeAngle a c' k) where
  a_mem : a ∈ Set.Icc 0 (2 * Real.pi / 5)
  c_mem : c ∈ Set.Icc 0 (2 * Real.pi / 5)
  w_mem : w ∈ Set.Icc 0 (2 * Real.pi / 5)
  a_mem' : a' ∈ Set.Icc 0 (2 * Real.pi / 5)
  c_mem' : c' ∈ Set.Icc 0 (2 * Real.pi / 5)
  w_mem' : w' ∈ Set.Icc 0 (2 * Real.pi / 5)
  k_mem : k ∈ [(0 : ℤ), 1, 2]
  outer₁ : OuterAt d a c w b
  outer₂ : OuterAt e a' c' w' b'
  side₁ : SideCondition.attached.Holds d b
  aZero_lt₁ : aZero < d * b.im / 2
  aZero_lt₂ : aZero < e * b'.im / 2
  sub₁ : d * b.im / 2 ≤ acrit
  sub₂ : e * b'.im / 2 ≤ acrit + 2 * epsM
  total : d * b.im / 2 + d * e * Real.sin (hingeAngle a c' k) / 2 ≤ 2 * acrit

/-! ### Reflection of triangles -/

namespace PTriangle

/-- The mirror image of a triangle. The order of the pentagons is reversed. -/
noncomputable def mirror (T : PTriangle) : PTriangle where
  P k := (T.P (-k)).mirror
  ccw := by
    have h := T.ccw
    change 0 < cross (T.P 0).mirror.center (T.P 2).mirror.center (T.P 1).mirror.center
    simp only [Placed.mirror, cross, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  disjoint_interior _ _ hij :=
    NonOverlap.mirror (T.disjoint_interior fun h ↦ hij (neg_injective h))

lemma neg_fin_three : ∀ i : Fin 3, -(-i + 1) = i + 2 ∧ -(-i + 2) = i + 1 := by decide

lemma mirror_len (T : PTriangle) (i : Fin 3) : T.mirror.len (-i) = T.len i := by
  rw [len, len, dist_comm]
  simp only [mirror, Placed.mirror, (neg_fin_three i).1, (neg_fin_three i).2]
  exact Complex.dist_conj_conj _ _

lemma mirror_area (T : PTriangle) : T.mirror.area = T.area := by
  rw [area, area]
  change cross (T.P 0).mirror.center (T.P 2).mirror.center (T.P 1).mirror.center / 2 = _
  simp only [Placed.mirror, cross, Complex.conj_re, Complex.conj_im]
  ring

variable {T T' : PTriangle} {i j : Fin 3}

lemma mirror_isObtuse (h : ¬ T.IsObtuse) : ¬ T.mirror.IsObtuse := by
  rintro ⟨i, hi⟩
  refine h ⟨-i, ?_⟩
  have e : ∀ i : Fin 3, i = -(-i) ∧ i + 1 = -(-i + 2) ∧ i + 2 = -(-i + 1) := by decide
  obtain ⟨e0, e1, e2⟩ := e i
  rw [e1, e2, mirror_len, mirror_len] at hi
  conv_rhs at hi => rw [e0, mirror_len]
  linarith

lemma Adj.mirror (h : T.Adj i T' j) : T.mirror.Adj (-i) T'.mirror (-j) := by
  constructor <;> simp only [PTriangle.mirror, (neg_fin_three _).1, (neg_fin_three _).2]
  · rw [h.2]
  · rw [h.1]

lemma Attaches.mirror (h : T.Attaches i T' j) : T.mirror.Attaches (-i) T'.mirror (-j) := by
  refine ⟨h.1.mirror, fun k ↦ ?_⟩
  have := h.2 (-k)
  rwa [← mirror_len T (-k), ← mirror_len T i, neg_neg] at this

lemma OuterContact.mirror (h : T.OuterContact i) : T.mirror.OuterContact (-i) := by
  constructor <;> simp only [PTriangle.mirror, (neg_fin_three _).1, (neg_fin_three _).2, neg_neg]
  · exact h.2.mirror
  · exact h.1.mirror

lemma IsPseudoDimer.mirror (h : IsPseudoDimer T i T' j) :
    IsPseudoDimer T.mirror (-i) T'.mirror (-j) := by
  obtain ⟨o0, o1, h1, ha, ⟨k, hk, hl⟩, ht⟩ := h
  exact ⟨mirror_isObtuse o0, mirror_isObtuse o1, h1.mirror, by rwa [mirror_area],
    ⟨-k, fun e ↦ hk (neg_injective e), by rwa [mirror_len, mirror_len]⟩,
    by rwa [mirror_area, mirror_area]⟩

end PTriangle

/-! ### Existence of the states -/

/-- The angle between two edges with the common pentagon `A`, from the rotations of `A` relative to
the edges. Here `u` is the direction from `A` to `C`, and `u * exp (i (π - α))` that from `D` to
`A`. -/
lemma exists_hingeAngle {r u : Circle} {a c' α : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi / 5))
    (hc : c' ∈ Set.Icc 0 (2 * Real.pi / 5)) (h0 : 0 < α) (h1 : α ≤ Real.pi / 2)
    (e : r ^ 5 = (u * Circle.exp a) ^ 5)
    (e' : r ^ 5 = (u * Circle.exp (Real.pi - α) * Circle.exp c') ^ 5) :
    ∃ k ∈ [(0 : ℤ), 1, 2], α = hingeAngle a c' k := by
  have hp := Real.pi_pos
  have h2 : Circle.exp (5 * (Real.pi - α + c' - a)) = 1 := by
    have h3 : Circle.exp (Real.pi - α + c' - a) ^ 5 = 1 := by
      rw [e, mul_assoc, mul_pow, mul_pow, mul_right_inj, ← Circle.exp_add] at e'
      rw [Circle.exp_sub, div_pow, ← e', div_self']
    rw [← h3, ← Circle.exp_natCast_mul]
    push_cast
    rfl
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at h2
  obtain ⟨m, hm⟩ := h2
  have key : α = hingeAngle a c' (3 - m) := by
    rw [hingeAngle]
    push_cast
    linarith
  refine ⟨3 - m, ?_, key⟩
  rw [hingeAngle] at key
  push_cast at key
  have m0 : (m : ℝ) < 4 := by
    by_contra h
    nlinarith [ha.1, ha.2, hc.1, hc.2]
  have m1 : (0 : ℝ) < m := by
    by_contra h
    nlinarith [ha.1, ha.2, hc.1, hc.2]
  have m0' : m < 4 := by exact_mod_cast m0
  have m1' : 0 < m := by exact_mod_cast m1
  interval_cases m <;> simp

/-- The longest edge of `T₀` is at most `2.1`, by comparison with a triangle with the edges `2.1`,
`1.72` and `2κ`. -/
lemma PTriangle.len_le_of_area {T : PTriangle} {k : Fin 3} (o : ¬ T.IsObtuse)
    (h1 : 1.72 ≤ T.len (k + 2)) (ha : T.area ≤ 1.36) : T.len k ≤ 2.1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨e1, e2, e3, e4, n1, n2, n3⟩ := fin_three_add k
  have hk := kappa_bounds.1
  have hge : 1.618 ≤ T.len (k + 1) := by
    refine le_trans ?_ (Placed.two_kappa_le_dist (T.disjoint_interior ?_))
    · linarith
    · rw [e3, e4]; exact n3
  have hn (j : Fin 3) : T.len j ^ 2 ≤ T.len (j + 1) ^ 2 + T.len (j + 2) ^ 2 := by
    by_contra h'
    exact o ⟨j, not_le.1 h'⟩
  have g0 := hn k
  have g1 := hn (k + 1)
  have g2 := hn (k + 2)
  rw [e3, e4] at g1
  rw [e1, e2] at g2
  have key := lt_heron (t := 1.36) (a₀ := 2.1) (b₀ := 1.618) (c₀ := 1.72) ⟨g0, g1, g2⟩ h.le
    hge h1 (by norm_num) (by norm_num) (by norm_num)
    (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)
  have e := T.area_eq_heron k
  have l1 : T.len (k + 1) = dist (T.P (k + 2)).center (T.P k).center := by
    rw [PTriangle.len, e3, e4]
  have l2 : T.len (k + 2) = dist (T.P k).center (T.P (k + 1)).center := by
    rw [PTriangle.len, e1, e2]
  rw [← l1, ← l2] at e
  change T.area = heron (T.len k) (T.len (k + 1)) (T.len (k + 2)) at e
  linarith

/-- The shape of `T₀`, from the states of the two edges at its pentagon `j + 2`. -/
lemma PTriangle.exists_angle {T : PTriangle} {j : Fin 3} {d a c e a' c' : ℝ}
    (o : ¬ T.IsObtuse) (h1 : EdgeState (T.P (j + 2)) (T.P (j + 1)) d a c)
    (h2 : EdgeState (T.P j) (T.P (j + 2)) e a' c')
    (ha : a ∈ Set.Icc 0 (2 * Real.pi / 5)) (hc : c' ∈ Set.Icc 0 (2 * Real.pi / 5)) :
    ∃ α, 0 < α ∧ α ≤ Real.pi / 2 ∧ (∃ k ∈ [(0 : ℤ), 1, 2], α = hingeAngle a c' k) ∧
      T.area = d * e * Real.sin α / 2 ∧ T.len j = d ∧ T.len (j + 1) = e ∧
      T.len (j + 2) ^ 2 = d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α ∧
      NonOverlap (atAngle d c) (atAngle (e * unitAt (-α)) (a' + Real.pi - α)) := by
  obtain ⟨hd, u, hu, ea, ec⟩ := h1
  obtain ⟨he, v, hv, ea', ec'⟩ := h2
  obtain ⟨e1, e2, e3, e4, n1, n2, n3⟩ := fin_three_add j
  set A := (T.P (j + 2)).center with hA
  -- the angle at the hinge
  set α := Complex.arg ((-(u / v) : Circle) : ℂ) with hα
  have hexp : Circle.exp α = -(u / v) := Circle.exp_arg _
  have hpi : Circle.exp Real.pi = -1 := by ext; simp
  have hv' : v = u * Circle.exp (Real.pi - α) := by
    rw [Circle.exp_sub, hpi, hexp, neg_div_neg_eq, one_div_div, mul_div_cancel]
  have hneg : (v : ℂ) = -(u * unitAt (-α)) := by
    rw [hv', sub_eq_add_neg, Circle.exp_add, hpi]
    simp [unitAt, Circle.coe_exp, Complex.exp_neg]
  have hD : (T.P j).center = A + u * (e * unitAt (-α)) := by
    rw [hv, hneg]; ring
  have hre : (unitAt (-α)).re = Real.cos α := by
    rw [unitAt, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (unitAt (-α)).im = -Real.sin α := by
    rw [unitAt, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hu2 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this; linarith
  have har : T.area = d * e * Real.sin α / 2 := by
    have e1 : T.area = cross (T.P j).center (T.P (j + 1)).center A / 2 := by
      unfold PTriangle.area
      congr 1
      fin_cases j
      · rfl
      · exact (cross_rotate _ _ _).symm
      · exact cross_rotate _ _ _
    rw [e1, hD, hu]
    simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hre, him]
    linear_combination d * e * Real.sin α / 2 * hu2
  have l0 : T.len j = d := by
    rw [PTriangle.len, hu, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hd.le]
  have l1 : T.len (j + 1) = e := by
    rw [PTriangle.len, e3, e4, ← hA, hv, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg he.le]
  have l2 : T.len (j + 2) ^ 2 = d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α := by
    rw [PTriangle.len, e1, e2, hD, hu, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hre, him]
    linear_combination (d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α) * hu2 +
      e ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) * Real.sin_sq_add_cos_sq α
  have hsin : 0 < Real.sin α := by
    have h0 : 0 < T.area := by unfold PTriangle.area; linarith [T.ccw]
    rw [har] at h0
    by_contra hn
    nlinarith [mul_nonneg (mul_pos hd he).le (neg_nonneg.2 (not_lt.1 hn))]
  have h0 : 0 < α := by
    by_contra hn
    exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hn)
      (Complex.neg_pi_lt_arg _).le) (not_le.2 hsin)
  have h1 : α ≤ Real.pi / 2 := by
    by_contra hn
    have hc := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 hn)
      (by linarith [Complex.arg_le_pi ((-(u / v) : Circle) : ℂ), Real.pi_pos])
    refine o ⟨j + 2, ?_⟩
    rw [e1, e2, l0, l1, l2]
    nlinarith [mul_pos (mul_pos hd he) (neg_pos.2 hc)]
  have ha' : (T.P j).rot ^ 5 = (u * Circle.exp (a' + Real.pi - α)) ^ 5 := by
    rw [ea', hv', mul_assoc, ← Circle.exp_add]
    congr 3
    ring
  have iC := toSet_eq_image (P := T.P (j + 1)) (o := A) (z := d) (by rw [hu]; ring) ec
  have iD := toSet_eq_image hD ha'
  exact ⟨α, h0, h1, exists_hingeAngle ha hc h0 h1 ea (hv' ▸ ec'), har, l0, l1, l2,
    nonOverlap_of_image iC iD (T.disjoint_interior n2)⟩

/-- The triangles of `pseudo_area3` have states, if the hinge is the first pentagon of the edge of
`T₁`. -/
lemma PTriangle.exists_pseudoState₃_aux {T₁ T₀ T₂ : PTriangle} {i j l : Fin 3}
    (h : IsPseudoDimer T₁ i T₀ j) (h2 : T₀.Attaches (j + 1) T₂ l) (o2 : ¬ T₂.IsObtuse)
    (c1 : T₁.OuterContact i) (c2 : T₂.OuterContact l) (h18 : 1.8 < T₀.len (j + 1))
    (ha : T₂.area ≤ acrit + 2 * epsM) :
    ∃ d a c w e a' c' w' b b' m, PseudoState₃ d a c w e a' c' w' b b' m ∧
      T₁.area = d * b.im / 2 ∧ T₂.area = e * b'.im / 2 ∧
      T₀.area = d * e * Real.sin (hingeAngle a c' m) / 2 := by
  obtain ⟨o0, o1, ⟨⟨a1, a2⟩, hl⟩, hsub, ⟨k, -, hk⟩, htot⟩ := h
  obtain ⟨⟨b1, b2⟩, hl2⟩ := h2
  obtain ⟨e1', e2', e3, e4, -, n2, n3⟩ := fin_three_add j
  have e4' := e4
  have n2' := n2.symm
  rw [e4] at b1
  rw [e3] at b2
  obtain ⟨-, -, -, -, m1, -, -⟩ := fin_three_add i
  obtain ⟨-, -, -, -, m2, -, -⟩ := fin_three_add l
  obtain ⟨a, haI, c, hcI, s1⟩ := exists_edgeState (T₁.disjoint_interior m1)
  obtain ⟨a', haI', c', hcI', s2⟩ := exists_edgeState (T₂.disjoint_interior m2)
  generalize dist (T₁.P (i + 1)).center (T₁.P (i + 2)).center = d at s1
  generalize dist (T₂.P (l + 1)).center (T₂.P (l + 2)).center = e at s2
  obtain ⟨w, hw, b, hb, l0, l1, l2, area₁⟩ := PTriangle.exists_outerAt o1 c1 s1
  obtain ⟨w', hw', b', hb', -, -, -, area₂⟩ := PTriangle.exists_outerAt o2 c2 s2
  rw [← a1, ← a2] at s1
  rw [b1, b2] at s2
  obtain ⟨α, h0, h1, ⟨m, hm, rfl⟩, area₀, r0, r1, r2, hn⟩ :=
    PTriangle.exists_angle o0 s1 s2 haI hcI'
  have hlen := PTriangle.len_mem o1 hl hsub
  rw [l0] at hlen
  have hz1 := T₁.aZero_lt_area o1
  have hz2 := T₂.aZero_lt_area o2
  have hde : d ≤ e := by rw [← r0, ← r1]; exact hk.trans (hl2 k)
  have hd : 0 < d := by linarith [hlen.1]
  have he : 0 < e := hd.trans_le hde
  have h21 : e ≤ 2.1 := by
    rw [← r1]
    refine PTriangle.len_le_of_area o0 ?_ ?_
    · rw [e4', r0]; exact hlen.1
    · have := acrit_bounds.2
      rw [aZero] at hz1
      linarith
  -- the third edge
  have h3 : T₀.len (j + 2) ^ 2 ≤ e ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [← r1]
    exact hl2 _
  have hk2 : (2 * kappa) ^ 2 ≤ T₀.len (j + 2) ^ 2 := by
    refine pow_le_pow_left₀ (by linarith [kappa_pos]) ?_ 2
    refine Placed.two_kappa_le_dist (T₀.disjoint_interior ?_)
    rw [e1', e2']
    exact n2'
  rw [r2] at h3 hk2
  refine ⟨d, a, c, w, e, a', c', w', b, b', m, ?_, area₁, area₂, area₀⟩
  exact {
    le_len := hlen.1
    len_le := hde
    lt_len := r1 ▸ h18
    len_le' := h21
    pos := h0
    le := h1
    third_le := le_of_mul_le_mul_left (by nlinarith) hd
    acute := by
      have h4 : ¬ T₀.len (j + 1 + 1) ^ 2 + T₀.len (j + 1 + 2) ^ 2 < T₀.len (j + 1) ^ 2 :=
        fun h ↦ o0 ⟨_, h⟩
      rw [e3, e4, r0, r1, r2] at h4
      exact le_of_mul_le_mul_left (by nlinarith) hd
    le_third := hk2
    nCD := hn
    a_mem := haI
    c_mem := hcI
    w_mem := hw
    a_mem' := haI'
    c_mem' := hcI'
    w_mem' := hw'
    k_mem := hm
    outer₁ := hb
    outer₂ := hb'
    side₁ := ⟨by rw [← l1, ← l0]; exact hl _, by rw [← l2, ← l0]; exact hl _⟩
    aZero_lt₁ := area₁ ▸ hz1
    aZero_lt₂ := area₂ ▸ hz2
    sub₁ := area₁ ▸ hsub
    sub₂ := area₂ ▸ ha
    total := by rw [← area₁, ← area₀]; exact htot }

/-- The triangles of `pseudo_area3` have states, possibly after a reflection. -/
theorem PTriangle.exists_pseudoState₃ {T₁ T₀ T₂ : PTriangle} {i j k l : Fin 3}
    (h : IsPseudoDimer T₁ i T₀ j) (hk : k ≠ j) (h2 : T₀.Attaches k T₂ l) (o2 : ¬ T₂.IsObtuse)
    (c1 : T₁.OuterContact i) (c2 : T₂.OuterContact l) (h18 : 1.8 < T₀.len k)
    (ha : T₂.area ≤ acrit + 2 * epsM) :
    ∃ d a c w e a' c' w' b b' m, PseudoState₃ d a c w e a' c' w' b b' m ∧
      T₁.area = d * b.im / 2 ∧ T₂.area = e * b'.im / 2 ∧
      T₀.area = d * e * Real.sin (hingeAngle a c' m) / 2 := by
  have hk' : ∀ j k : Fin 3, k ≠ j → k = j + 1 ∨ -k = -j + 1 := by decide
  rcases hk' j k hk with rfl | hk'
  · exact exists_pseudoState₃_aux h h2 o2 c1 c2 h18 ha
  · have h2' := h2.mirror
    rw [← mirror_len, hk'] at h18
    rw [hk'] at h2'
    have := exists_pseudoState₃_aux h.mirror h2' (mirror_isObtuse o2) c1.mirror c2.mirror h18
      (by rwa [mirror_area])
    simpa only [mirror_area] using this

/-! ### Correctness -/

/-- The states of both edges are in the box. -/
structure HingeBox.Mem (B : HingeBox) (d a c e a' c' : ℝ) : Prop where
  fst : B.U.Mem d a c
  snd : B.V.Mem e a' c'

/-- Two pentagons which do not overlap are separated by one of ten lines. This is `exists_line_le`
for arbitrary positions. -/
theorem exists_line_le_dot {p : ℂ} {c θ : ℝ} (hp : p ≠ 0)
    (h : NonOverlap (atAngle 0 c) (atAngle p θ)) :
    ∃ o k, kappa + support (θ - c) ≤ dot (unitAt (lineAngle o k c θ)) p := by
  set φ := Complex.arg p
  have key (x : ℝ) : Circle.exp x ^ 5 = (Circle.exp φ * Circle.exp (x - φ)) ^ 5 := by
    rw [← Circle.exp_add, add_sub_cancel]
  have iA := toSet_eq_image (P := atAngle 0 c) (o := 0) (z := 0) (u := Circle.exp φ)
    (by simp [atAngle]) (key c)
  have iB := toSet_eq_image (P := atAngle p θ) (o := 0) (z := (‖p‖ : ℝ)) (u := Circle.exp φ)
    (by rw [Circle.coe_exp, zero_add, mul_comm, Complex.norm_mul_exp_arg_mul_I]; rfl) (key θ)
  obtain ⟨o, k, hk⟩ := exists_line_le (norm_pos_iff.2 hp) (nonOverlap_of_image iA iB h)
  refine ⟨o, k, ?_⟩
  have e : lineAngle o k (c - φ) (θ - φ) = lineAngle o k c θ - φ := by
    cases o
    · rw [lineAngle_false, lineAngle_false]; ring
    · rw [lineAngle_true, lineAngle_true]; ring
  rw [e, sub_sub_sub_cancel_right, Real.cos_sub] at hk
  rw [dot_unitAt, ← Complex.norm_mul_cos_arg p, ← Complex.norm_mul_sin_arg p]
  linarith

/-- The sides of an attached triangle above an edge, for the rotations in a box. -/
lemma EdgeBox.sideLow_above_le {B : EdgeBox} {S : SideCondition} {cut : ℤ} {d a c w : ℝ} {b : ℂ}
    (hB : B.Mem d a c) (hs : B.Small) (hr : max B.ra B.rc < 133508) (hd : 1.72 ≤ d)
    (hd' : d ≤ 2.1) (hw : w ∈ Set.Icc 0 (2 * Real.pi / 5)) (h : OuterAt d a c w b)
    (hS : S.Holds d b) :
    (B.above.sideLow S cut B.least 24 : ℝ) ≤ d * b.im / 2 * scale := by
  have hsc : scale = 1048576 := rfl
  rw [max_lt_iff] at hr
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  have hrd : 0 ≤ B.rd := by
    have := (abs_nonneg _).trans hB.len
    exact_mod_cast this
  refine TriBox.sideLow_le (B := B.above) (w := w) ⟨hB.len, hB.a, hB.c, ?_⟩
    ⟨hrd.trans hs.nonneg, hs.len, by simp only [EdgeBox.above]; omega,
      by simp only [EdgeBox.above]; omega, le_rfl⟩ hd hd' h hS
  simp only [EdgeBox.above, e1]
  rw [abs_le]
  constructor <;> linarith [hw.1, hw.2]

lemma aZero_scale_le {x : ℝ} (h : aZero < x) : ((1297088 : ℤ) : ℝ) ≤ x * scale := by
  rw [aZero] at h
  rw [scale_cast]
  push_cast
  linarith

theorem EdgeBox.attachedLow_le {B : EdgeBox} {d a c w : ℝ} {b : ℂ} (hB : B.Mem d a c)
    (hs : B.Small) (hd : 1.72 ≤ d) (hd' : d ≤ 2.1) (hw : w ∈ Set.Icc 0 (2 * Real.pi / 5))
    (h : OuterAt d a c w b) (hS : SideCondition.attached.Holds d b) (h0 : aZero < d * b.im / 2) :
    (B.attachedLow : ℝ) ≤ d * b.im / 2 * scale := by
  have h1 := aZero_scale_le h0
  have ho : B.overlaps = false := by
    rw [← Bool.not_eq_true]
    exact fun ho ↦ EdgeBox.not_nonOverlap hB (by linarith) ho h.nAC
  simp only [EdgeBox.attachedLow, ho, Bool.cond_false, bif_intLe, intMax_eq]
  split_ifs with hr
  · exact h1
  · rw [Int.cast_max]
    exact max_le h1 (EdgeBox.sideLow_above_le hB hs (not_le.1 hr) hd hd' hw h hS)

theorem EdgeBox.anyLow_le {B : EdgeBox} {d a c w : ℝ} {b : ℂ} (hB : B.Mem d a c)
    (hs : B.Small) (hd : 1.72 ≤ d) (hd' : d ≤ 2.1) (hw : w ∈ Set.Icc 0 (2 * Real.pi / 5))
    (h : OuterAt d a c w b) (h0 : aZero < d * b.im / 2) :
    (B.anyLow : ℝ) ≤ d * b.im / 2 * scale := by
  have h1 := aZero_scale_le h0
  have ho : B.overlaps = false := by
    rw [← Bool.not_eq_true]
    exact fun ho ↦ EdgeBox.not_nonOverlap hB (by linarith) ho h.nAC
  simp only [EdgeBox.anyLow, ho, Bool.cond_false, bif_intLe, intMax_eq, intMin_eq]
  split_ifs with hr hx
  · exact h1
  · exact h1
  · rw [Int.cast_max, Int.cast_min]
    refine max_le h1 ?_
    have key (S : SideCondition) (hS : S.Holds d b) :=
      EdgeBox.sideLow_above_le (cut := 1369824) hB hs (not_le.1 hr) hd hd' hw h hS
    -- one of the two side conditions is satisfied
    by_cases hS : SideCondition.attached.Holds d b
    · exact (min_le_left _ _).trans (key _ hS)
    · refine (min_le_right _ _).trans (key .pseudo ?_)
      rw [SideCondition.Holds, not_and_or, not_le, not_le] at hS
      exact hS.imp le_of_lt le_of_lt

/-! ### Cosines and lengths in a box -/

lemma cosHigh_cosLow {x : ℝ} {t r : ℤ} (h : |x - angle t| ≤ angle r) :
    (cosLow t r : ℝ) ≤ Real.cos x * scale ∧ Real.cos x * scale ≤ cosHigh t r := by
  have h1 := abs_le.1 (cos_bounds t)
  have h2 := abs_le.1 (abs_cos_add_sub_cos_le (angle t) (x - angle t))
  have h3 := TriBox.mul_scale_le_toRadians h
  have hp := scale_pos.le
  rw [add_sub_cancel] at h2
  have h4 := mul_le_mul_of_nonneg_right h2.1 hp
  have h5 := mul_le_mul_of_nonneg_right h2.2 hp
  simp only [cosHigh, cosLow]
  push_cast
  constructor <;> linarith

/-- The lower bound for `κ` plus `support` in the test for overlap. -/
lemma le_kappa_add_support {θ : ℝ} {t r : ℤ} (h : |θ - angle t| ≤ angle r) :
    ((848314 + cosLow (centred scale t) r : ℤ) : ℝ) ≤ (kappa + support θ) * scale := by
  obtain ⟨-, -, q, hq⟩ := centred_spec Iv.scale_pos' t
  have e : θ + 2 * Real.pi * ((-q : ℤ) : ℝ) / 5 - angle (centred scale t) = θ - angle t := by
    conv_rhs => rw [hq]
    rw [angle_add, show 2 * scale * q = (2 * q) * scale by ring, angle_mul_scale]
    push_cast
    ring
  rw [← e] at h
  have h1 := (cosHigh_cosLow h).1
  have h2 := mul_le_mul_of_nonneg_right (cos_le_support θ (-q)) scale_pos.le
  have h3 := Iv.mem_kappa.1
  simp only [Iv.kappa] at h3
  push_cast at h3 ⊢
  linarith

lemma mul_le_bif {D C : ℝ} {lo hi x : ℤ} (h0 : 0 ≤ D) (h1 : lo ≤ D) (h2 : D ≤ hi) (h : C ≤ x) :
    D * C ≤ (bif intLe 0 x then hi * x else lo * x : ℤ) := by
  have h3 := mul_le_mul_of_nonneg_left h h0
  rw [bif_intLe]
  split_ifs with hx
  · push_cast
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (by exact_mod_cast hx))
  · push_cast
    refine h3.trans (mul_le_mul_of_nonpos_right h1 ?_)
    exact_mod_cast (not_le.1 hx).le

lemma bif_le_mul {D C : ℝ} {lo hi y : ℤ} (h0 : 0 ≤ D) (h1 : lo ≤ D) (h2 : D ≤ hi) (h : y ≤ C) :
    ((bif intLe 0 y then lo * y else hi * y : ℤ) : ℝ) ≤ D * C := by
  have h3 := mul_le_mul_of_nonneg_left h h0
  rw [bif_intLe]
  split_ifs with hx
  · push_cast
    exact (mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hx)).trans h3
  · push_cast
    refine le_trans (mul_le_mul_of_nonpos_right h2 ?_) h3
    exact_mod_cast (not_le.1 hx).le

lemma EdgeBox.Mem.rd_nonneg {B : EdgeBox} {d a c : ℝ} (hB : B.Mem d a c) : 0 ≤ B.rd := by
  have := (abs_nonneg _).trans hB.len
  exact_mod_cast this

lemma EdgeBox.Mem.len_bounds {B : EdgeBox} {d a c : ℝ} (hB : B.Mem d a c) :
    ((B.d - B.rd : ℤ) : ℝ) ≤ d * scale ∧ d * scale ≤ ((B.d + B.rd : ℤ) : ℝ) := by
  have h := abs_le.1 hB.len
  push_cast
  constructor <;> linarith

lemma HingeBox.abs_hingeAngle_sub_le {B : HingeBox} {d a c e a' c' : ℝ}
    (hB : B.Mem d a c e a' c') : |hingeAngle a c' B.k - angle B.angle| ≤ angle B.radius := by
  have h1 := abs_le.1 hB.fst.a
  have h2 := abs_le.1 hB.snd.c
  rw [HingeBox.angle, HingeBox.radius, angle_add, angle_sub, angle_add, angle_mul_scale, hingeAngle]
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma HingeBox.le_projHigh {B : HingeBox} {d a c e a' c' φ ψ : ℝ} {t r r' : ℤ}
    (hB : B.Mem d a c e a' c') (hd : 0 < d) (he : 0 < e) (h1 : |φ - angle t| ≤ angle r)
    (h2 : |ψ - angle (t + B.angle)| ≤ angle r') :
    (e * Real.cos ψ - d * Real.cos φ) * scale * scale ≤ B.projHigh t r r' := by
  have hp := scale_pos.le
  obtain ⟨d1, d2⟩ := hB.fst.len_bounds
  obtain ⟨e1, e2⟩ := hB.snd.len_bounds
  have h3 := mul_le_bif (mul_nonneg he.le hp) e1 e2 (cosHigh_cosLow h2).2
  have h4 := bif_le_mul (mul_nonneg hd.le hp) d1 d2 (cosHigh_cosLow h1).1
  simp only [HingeBox.projHigh]
  rw [Int.cast_sub]
  linarith

theorem HingeBox.not_nonOverlap {B : HingeBox} {d a c e a' c' : ℝ} (hB : B.Mem d a c e a' c')
    (hd : 0 < d) (he : 0 < e) (h : B.overlaps = true) :
    ¬ NonOverlap (atAngle d c)
      (atAngle (e * unitAt (-hingeAngle a c' B.k)) (a' + Real.pi - hingeAngle a c' B.k)) := by
  intro hn
  have hα := abs_le.1 (HingeBox.abs_hingeAngle_sub_le hB)
  set α := hingeAngle a c' B.k
  set θ := a' + Real.pi - α with hθ
  set p : ℂ := e * unitAt (-α) - d with hp
  have hs := scale_pos
  -- the pentagon `C` is moved to the origin
  have h1 : NonOverlap (atAngle 0 c) (atAngle p θ) := by
    refine nonOverlap_of_image (f := (Placed.mk d 1).isometry)
      (toSet_eq_image (P := atAngle d c) (u := 1) (θ := c) (z := 0) ?_ ?_)
      (toSet_eq_image (P := atAngle (e * unitAt (-α)) θ) (u := 1) (θ := θ) ?_ ?_) hn
    · simp [atAngle]
    · simp [atAngle]
    · simp [atAngle, hp]
    · simp [atAngle]
  have hp0 : p ≠ 0 := by
    intro h0
    have h2 := Placed.two_kappa_le_dist h1
    rw [h0] at h2
    change 2 * kappa ≤ dist (0 : ℂ) 0 at h2
    rw [dist_self] at h2
    linarith [kappa_pos]
  obtain ⟨o, k, hk⟩ := exists_line_le_dot hp0 h1
  have hdot (φ : ℝ) : dot (unitAt φ) p = e * Real.cos (φ + α) - d * Real.cos φ := by
    rw [dot_unitAt, hp]
    simp only [unitAt, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, Real.cos_add]
    ring
  rw [hdot] at hk
  have a1 := abs_le.1 hB.snd.a
  have a2 := abs_le.1 hB.fst.c
  set t := B.V.a + 5 * scale - B.angle with ht
  have hθt : |θ - angle t| ≤ angle (B.V.ra + B.radius) := by
    rw [ht, angle_sub, angle_add, angle_five_scale, angle_add, abs_le]
    constructor <;> linarith
  have hsup := le_kappa_add_support (θ := θ - c) (t := t - B.U.c)
    (r := B.V.ra + B.radius + B.U.rc) (by
      have := abs_le.1 hθt
      rw [angle_sub, angle_add (B.V.ra + B.radius), abs_le]
      constructor <;> linarith)
  simp only [HingeBox.overlaps, List.all_eq_true, Bool.and_eq_true, intLt_iff] at h
  have h' := h _ (TriBox.mem_five k)
  have fin {φ : ℝ} {x : ℤ} (g1 : kappa + support (θ - c) ≤ e * Real.cos (φ + α) - d * Real.cos φ)
      (g2 : (e * Real.cos (φ + α) - d * Real.cos φ) * scale * scale ≤ x)
      (g3 : x < (848314 + cosLow (centred scale (t - B.U.c)) (B.V.ra + B.radius + B.U.rc)) *
        scale) : False := by
    have g3' : (x : ℝ) < ((848314 + cosLow (centred scale (t - B.U.c))
        (B.V.ra + B.radius + B.U.rc) : ℤ) : ℝ) * scale := by exact_mod_cast g3
    have g4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g1 hs.le) hs.le
    have g5 := mul_le_mul_of_nonneg_right hsup hs.le
    linarith
  cases o with
  | true =>
    refine fin hk (HingeBox.le_projHigh hB hd he ?_ ?_) h'.1
    · rw [lineAngle_true, show B.U.c + 2 * scale * ((k : ℕ) : ℤ) + scale =
        B.U.c + (2 * ((k : ℕ) : ℤ) + 1) * scale by ring, angle_add, angle_mul_scale, abs_le]
      push_cast
      constructor <;> linarith
    · rw [lineAngle_true, show B.U.c + 2 * scale * ((k : ℕ) : ℤ) + scale + B.angle =
        B.U.c + (2 * ((k : ℕ) : ℤ) + 1) * scale + B.angle by ring, angle_add, angle_add,
        angle_mul_scale, angle_add, abs_le]
      push_cast
      constructor <;> linarith
  | false =>
    refine fin hk (HingeBox.le_projHigh hB hd he ?_ ?_) h'.2
    · have := abs_le.1 hθt
      rw [lineAngle_false, show t + 2 * scale * ((k : ℕ) : ℤ) =
        t + (2 * ((k : ℕ) : ℤ)) * scale by ring, angle_add, angle_mul_scale, abs_le]
      push_cast
      constructor <;> linarith
    · rw [lineAngle_false, show t + 2 * scale * ((k : ℕ) : ℤ) + B.angle =
        B.V.a + (2 * ((k : ℕ) : ℤ) + 5) * scale by rw [ht]; ring, angle_add, angle_mul_scale,
        abs_le]
      push_cast
      constructor <;> linarith

theorem HingeBox.not_excluded {B : HingeBox} {d a c e a' c' : ℝ} (hB : B.Mem d a c e a' c')
    (hV : B.V.Small) (H : HingeState d a c e a' (hingeAngle a c' B.k)) :
    B.excluded = false := by
  have hα := abs_le.1 (HingeBox.abs_hingeAngle_sub_le hB)
  have ho : B.overlaps = false := by
    rw [← Bool.not_eq_true]
    exact fun ho ↦ HingeBox.not_nonOverlap hB (by linarith [H.le_len]) (by linarith [H.lt_len]) ho
      H.nCD
  obtain ⟨d1, d2⟩ := hB.fst.len_bounds
  obtain ⟨e1, e2⟩ := hB.snd.len_bounds
  have p1 := H.le_len
  have p2 := H.len_le
  have p3 := H.lt_len
  have p4 := H.pos
  have p5 := H.le
  have p6 := H.third_le
  have p7 := H.acute
  have p8 := H.le_third
  generalize hingeAngle a c' B.k = α at *
  have hs := scale_pos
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
  simp only [HingeBox.excluded, q3, q4, Bool.or_false, Bool.cond_false, ho, intMax_eq, intMin_eq]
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
  have e00 : (0 : ℝ) ≤ ((B.V.d - B.V.rd : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 hV.nonneg
  generalize B.U.d - B.U.rd = d₀ at *
  generalize B.U.d + B.U.rd = d₁ at *
  generalize B.V.d - B.V.rd = e₀ at *
  generalize B.V.d + B.V.rd = e₁ at *
  have hd : 0 < d * scale := mul_pos (by linarith) hs
  have he : 0 < e * scale := mul_pos (by linarith) hs
  simp only [Bool.or_eq_false_iff]
  simp only [← Bool.not_eq_true, intLe_iff, intLt_iff, not_le, not_lt]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have : (1887436 : ℝ) < e₁ := by
      refine lt_of_lt_of_le ?_ e2
      rw [scale_cast]
      linarith
    exact_mod_cast this
  · have : (d₀ : ℝ) ≤ e₁ := by
      linarith [mul_le_mul_of_nonneg_right p2 hs.le]
    exact_mod_cast this
  · have : (d₀ : ℝ) * scale ≤ 2 * e₁ * ch := by
      calc (d₀ : ℝ) * scale ≤ d * scale * scale := mul_le_mul_of_nonneg_right d1 hs.le
        _ ≤ 2 * e * Real.cos α * scale * scale :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p6 hs.le) hs.le
        _ = 2 * ((e * scale) * (Real.cos α * scale)) := by ring
        _ ≤ 2 * ((e₁ : ℝ) * ch) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul e2 c2 (mul_nonneg c0 hs.le) (he.le.trans e2)
        _ = _ := by ring
    exact_mod_cast this
  · have : (e₀ : ℝ) * cl ≤ d₁ * scale := by
      calc (e₀ : ℝ) * cl ≤ e₀ * (Real.cos α * scale) := mul_le_mul_of_nonneg_left c1 e00
        _ ≤ (e * scale) * (Real.cos α * scale) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg c0 hs.le)
        _ = e * Real.cos α * scale * scale := by ring
        _ ≤ d * scale * scale :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p7 hs.le) hs.le
        _ ≤ d₁ * scale := mul_le_mul_of_nonneg_right d2 hs.le
    exact_mod_cast this
  · set g := max (e₁ - d₀) (d₁ - e₀) with hg
    have g1 : ((e₁ - d₀ : ℤ) : ℝ) ≤ g := Int.cast_le.2 (le_max_left _ _)
    have g2 : ((d₁ - e₀ : ℤ) : ℝ) ≤ g := Int.cast_le.2 (le_max_right _ _)
    push_cast at g1 g2
    have g3 : (e * scale - d * scale) ^ 2 ≤ (g : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have g4 : (d * scale) * (e * scale) * ((1 - Real.cos α) * scale) ≤
        (d₁ * e₁ : ℝ) * (scale - cl) := by
      refine mul_le_mul (mul_le_mul d2 e2 he.le (hd.le.trans d2)) (by linarith)
        (mul_nonneg (by linarith) hs.le) (mul_nonneg (hd.le.trans d2) (he.le.trans e2))
    have g5 : (2878337941504 : ℝ) ≤ (2 * kappa) ^ 2 * scale ^ 2 := by
      have h := Iv.mem_kappa.1
      simp only [Iv.kappa] at h
      push_cast at h
      rw [← mul_pow, mul_assoc]
      refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
        (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) 2)
    have : (2878337941504 * scale : ℝ) ≤ g * g * scale + 2 * d₁ * e₁ * (scale - cl) := by
      have g6 := mul_le_mul_of_nonneg_right p8 (pow_pos hs 3).le
      have g7 := mul_le_mul_of_nonneg_right g5 hs.le
      have g8 := mul_le_mul_of_nonneg_right g3 hs.le
      linear_combination g6 + g7 + g8 + 2 * g4
    exact_mod_cast this

/-- The bound for the area of `T₀`, for any two edges with an angle between `0` and `π/2`. -/
theorem HingeBox.areaLow_le_of_pos {B : HingeBox} {d a c e a' c' : ℝ} (hB : B.Mem d a c e a' c')
    (hU : B.U.Small) (hV : B.V.Small) (p4 : 0 < hingeAngle a c' B.k)
    (p5 : hingeAngle a c' B.k ≤ Real.pi / 2) :
    (B.areaLow : ℝ) ≤ d * e * Real.sin (hingeAngle a c' B.k) / 2 * scale := by
  have hα := abs_le.1 (HingeBox.abs_hingeAngle_sub_le hB)
  obtain ⟨d1, -⟩ := hB.fst.len_bounds
  obtain ⟨e1, -⟩ := hB.snd.len_bounds
  generalize hingeAngle a c' B.k = α at *
  have hs := scale_pos
  have hq : quarter = 2621440 := rfl
  have hsc : scale = 1048576 := rfl
  have hpi := Real.pi_pos
  simp only [HingeBox.areaLow, intMax_eq, intMin_eq]
  set s := min quarter (max 0 (B.angle - B.radius)) with hsd
  have s0 : 0 ≤ s := by omega
  have s1 : angle s ≤ α := by
    refine le_trans (angle_le_angle.2 (min_le_right _ _)) ?_
    rcases max_choice 0 (B.angle - B.radius) with h | h <;> rw [h]
    · rw [angle_zero]; exact p4.le
    · rw [angle_sub]; linarith
  have s2 : 0 ≤ angle s := by rw [← angle_zero]; exact angle_le_angle.2 s0
  have h1 : ((sinPoint s).lo : ℝ) ≤ Real.sin α * scale := by
    refine (sinPoint_mem (t := s) (by omega) (by omega)).1.trans
      (mul_le_mul_of_nonneg_right ?_ hs.le)
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) p5 s1
  have h2 : 0 ≤ Real.sin α * scale :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi p4.le (by linarith)) hs.le
  have d00 : (0 : ℝ) ≤ ((B.U.d - B.U.rd : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 hU.nonneg
  have e00 : (0 : ℝ) ≤ ((B.V.d - B.V.rd : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 hV.nonneg
  have h3 := mul_nonneg d00 e00
  refine (ediv_bounds _ (by decide)).1.trans ?_
  rw [div_le_iff₀ (by push_cast; positivity)]
  calc (((B.U.d - B.U.rd) * (B.V.d - B.V.rd) * (sinPoint s).lo : ℤ) : ℝ)
      = ((B.U.d - B.U.rd : ℤ) : ℝ) * ((B.V.d - B.V.rd : ℤ) : ℝ) * (sinPoint s).lo := by
        push_cast; ring
    _ ≤ ((B.U.d - B.U.rd : ℤ) : ℝ) * ((B.V.d - B.V.rd : ℤ) : ℝ) * (Real.sin α * scale) :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ (d * scale) * (e * scale) * (Real.sin α * scale) :=
        mul_le_mul_of_nonneg_right (mul_le_mul d1 e1 e00 (d00.trans d1)) h2
    _ = _ := by push_cast; ring

theorem HingeBox.areaLow_le {B : HingeBox} {d a c e a' c' : ℝ} (hB : B.Mem d a c e a' c')
    (hU : B.U.Small) (hV : B.V.Small) (H : HingeState d a c e a' (hingeAngle a c' B.k)) :
    (B.areaLow : ℝ) ≤ d * e * Real.sin (hingeAngle a c' B.k) / 2 * scale :=
  areaLow_le_of_pos hB hU hV H.pos H.le

theorem HingeBox.lt_of_passes {B : HingeBox} {d a c w e a' c' w' : ℝ} {b b' : ℂ}
    (hB : B.Mem d a c e a' c') (hU : B.U.Small) (hV : B.V.Small)
    (H : PseudoState₃ d a c w e a' c' w' b b' B.k)
    (h : B.passes (Thunk.mk fun _ ↦ B.U.attachedLow) (Thunk.mk fun _ ↦ B.V.anyLow) = true) :
    3 * acrit + epsM <
      d * b.im / 2 + d * e * Real.sin (hingeAngle a c' B.k) / 2 + e * b'.im / 2 := by
  have h0 := HingeBox.areaLow_le hB hU hV H.toHingeState
  have h1 := EdgeBox.attachedLow_le hB.fst hU H.le_len (H.len_le.trans H.len_le') H.w_mem
    H.outer₁ H.side₁ H.aZero_lt₁
  have h2 := EdgeBox.anyLow_le hB.snd hV (H.le_len.trans H.len_le) H.len_le' H.w_mem' H.outer₂
    H.aZero_lt₂
  have a1 := aZero_scale_le H.aZero_lt₁
  have a2 := aZero_scale_le H.aZero_lt₂
  have ha := acrit_bounds.2
  have b1 := H.sub₁
  have b2 := H.sub₂
  have b3 := H.total
  rw [epsM] at b2 ⊢
  simp only [HingeBox.passes, bif_intLe] at h
  change (if _ then _ else intLe 1353046 B.U.attachedLow ||
    intLe 2706092 (B.areaLow + B.U.attachedLow) || intLe 1369824 B.V.anyLow ||
      intLe 4067526 (B.areaLow + B.U.attachedLow + B.V.anyLow)) = true at h
  rw [scale_cast] at h0 h1 h2 a1 a2
  push_cast at a1 a2
  split_ifs at h with hr
  · rw [intLe_iff] at h
    have h3 : (4067526 : ℝ) ≤ B.areaLow + 2 * 1297088 := by exact_mod_cast h
    linarith
  · simp only [Bool.or_eq_true, intLe_iff] at h
    rcases h with ((h | h) | h) | h
    · have h3 : (1353046 : ℝ) ≤ B.U.attachedLow := by exact_mod_cast h
      linarith
    · have h3 : (2706092 : ℝ) ≤ B.areaLow + B.U.attachedLow := by exact_mod_cast h
      linarith
    · have h3 : (1369824 : ℝ) ≤ B.V.anyLow := by exact_mod_cast h
      linarith
    · have h3 : (4067526 : ℝ) ≤ B.areaLow + B.U.attachedLow + B.V.anyLow := by exact_mod_cast h
      linarith

/-- The trees may have any depth. If one of them is too small, then the search fails. -/
theorem HingeBox.lt_of_search {n p q : ℕ} {B : HingeBox} {d a c w e a' c' w' : ℝ} {b b' : ℂ}
    (hB : B.Mem d a c e a' c') (hU : B.U.Small) (hV : B.V.Small)
    (H : PseudoState₃ d a c w e a' c' w' b b' B.k)
    (h : B.search n (Bounds.of EdgeBox.attachedLow p B.U) (Bounds.of EdgeBox.anyLow q B.V) = true) :
    3 * acrit + epsM <
      d * b.im / 2 + d * e * Real.sin (hingeAngle a c' B.k) / 2 + e * b'.im / 2 := by
  induction n generalizing B p q with
  | zero =>
    cases p with
    | zero => simp [Bounds.of, HingeBox.search] at h
    | succ p => cases q with
      | zero => simp [Bounds.of, HingeBox.search] at h
      | succ q =>
        simp only [Bounds.of, HingeBox.search, HingeBox.not_excluded hB hV H.toHingeState,
          Bool.false_or] at h
        exact HingeBox.lt_of_passes hB hU hV H h
  | succ n ih =>
    cases p with
    | zero => simp [Bounds.of, HingeBox.search] at h
    | succ p => cases q with
      | zero => simp [Bounds.of, HingeBox.search] at h
      | succ q =>
        simp only [Bounds.of, HingeBox.search, HingeBox.not_excluded hB hV H.toHingeState,
          Bool.false_or, Bool.or_eq_true, bif_intLe] at h
        rcases h with h | h
        · exact HingeBox.lt_of_passes hB hU hV H h
        split_ifs at h <;> rw [Bool.and_eq_true] at h
        · have hs := hU.halves hB.fst.rd_nonneg
          rcases hB.fst.halves with h1 | h1
          · exact ih (B := ⟨B.U.halves.1, B.V, B.k⟩) (p := p) (q := q + 1) ⟨h1, hB.snd⟩ hs.1 hV H
              h.1
          · exact ih (B := ⟨B.U.halves.2, B.V, B.k⟩) (p := p) (q := q + 1) ⟨h1, hB.snd⟩ hs.2 hV H
              h.2
        · have hs := hV.halves hB.snd.rd_nonneg
          rcases hB.snd.halves with h1 | h1
          · exact ih (B := ⟨B.U, B.V.halves.1, B.k⟩) (p := p + 1) (q := q) ⟨hB.fst, h1⟩ hU hs.1 H
              h.1
          · exact ih (B := ⟨B.U, B.V.halves.2, B.k⟩) (p := p + 1) (q := q) ⟨hB.fst, h1⟩ hU hs.2 H
              h.2

lemma HingeBox.checkParts_one {m n lo len i : ℕ} (h : HingeBox.checkParts m n lo len = true)
    (h1 : lo ≤ i) (h2 : i < lo + len) : HingeBox.checkParts m n i 1 = true := by
  rw [HingeBox.checkParts, List.all_eq_true] at h ⊢
  intro j hj
  obtain rfl : j = i := by
    have := List.mem_range'_1.1 hj
    omega
  exact h j (List.mem_range'_1.2 ⟨h1, h2⟩)

/-- Every state in a box is in one of its parts. -/
lemma EdgeBox.Mem.exists_part {m : ℕ} {B : EdgeBox} {d a c : ℝ} (hB : B.Mem d a c)
    (hs : B.Small) :
    ∃ i < 2 ^ m, (EdgeBox.part m i B).Mem d a c ∧ (EdgeBox.part m i B).Small := by
  induction m generalizing B with
  | zero => exact ⟨0, by norm_num, hB, hs⟩
  | succ m ih =>
    have hs' := hs.halves hB.rd_nonneg
    rcases hB.halves with h | h
    · obtain ⟨i, hi, h1⟩ := ih h hs'.1
      refine ⟨2 * i, by rw [pow_succ]; omega, ?_⟩
      rwa [EdgeBox.part, show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
    · obtain ⟨i, hi, h1⟩ := ih h hs'.2
      refine ⟨2 * i + 1, by rw [pow_succ]; omega, ?_⟩
      rwa [EdgeBox.part, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]

lemma EdgeBox.full_mem {d a c : ℝ} (hd : 1.72 ≤ d) (hd' : d ≤ 2.1)
    (ha : a ∈ Set.Icc 0 (2 * Real.pi / 5)) (hc : c ∈ Set.Icc 0 (2 * Real.pi / 5)) :
    EdgeBox.full.Mem d a c := by
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  refine ⟨?_, ?_, ?_⟩ <;> simp only [EdgeBox.full]
  · rw [scale_cast, abs_le]
    push_cast
    constructor <;> linarith
  · rw [e1, abs_le]
    constructor <;> linarith [ha.1, ha.2]
  · rw [e1, abs_le]
    constructor <;> linarith [hc.1, hc.2]

/-- The field `pseudo_area3` for `1.8 < T₀.len k` and `T₂.area ≤ a_crit + 2 ε_M`, if the search
succeeds for all parts. -/
theorem pseudo_area3_of_search {m n : ℕ}
    (h : ∀ i < 2 ^ m, HingeBox.checkParts m n i 1 = true) (T₁ : PTriangle) (i : Fin 3)
    (T₀ : PTriangle) (j : Fin 3) (T₂ : PTriangle) (k l : Fin 3) (hp : IsPseudoDimer T₁ i T₀ j)
    (hk : k ≠ j) (h2 : T₀.Attaches k T₂ l) (o2 : ¬ T₂.IsObtuse) (c1 : T₁.OuterContact i)
    (c2 : T₂.OuterContact l) (h18 : 1.8 < T₀.len k) (ha : T₂.area ≤ acrit + 2 * epsM) :
    3 * acrit + epsM < T₁.area + T₀.area + T₂.area := by
  obtain ⟨d, a, c, w, e, a', c', w', b, b', r, H, e1, e2, e0⟩ :=
    PTriangle.exists_pseudoState₃ hp hk h2 o2 c1 c2 h18 ha
  rw [e1, e2, e0]
  have hs : EdgeBox.full.Small := ⟨by decide, by decide⟩
  obtain ⟨s, hs1, hU, hUs⟩ := (EdgeBox.full_mem H.le_len (H.len_le.trans H.len_le') H.a_mem
    H.c_mem).exists_part (m := m) hs
  have hV := EdgeBox.full_mem (H.le_len.trans H.len_le) H.len_le' H.a_mem' H.c_mem'
  have h' := h s hs1
  simp only [HingeBox.checkParts, List.all_eq_true] at h'
  exact HingeBox.lt_of_search (B := ⟨EdgeBox.part m s EdgeBox.full, EdgeBox.full, r⟩) ⟨hU, hV⟩ hUs
    hs H (h' s (List.mem_range'_1.2 ⟨le_rfl, by omega⟩) r H.k_mem)

end PentagonPacking
