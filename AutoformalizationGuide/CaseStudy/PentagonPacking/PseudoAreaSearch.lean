/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.TriangleBox

/-!
# The search for `pseudo_area`

The two triangles of a pseudo-dimer have a common edge with the state `(d, a, c)`. We divide the set
of all states into boxes (`EdgeBox`). For one box, each triangle has its own bound
`TriBox.sideLow`, because the two outer pentagons have nothing to do with each other. A box needs no
further subdivision (`EdgeBox.passes`) if

* the two shared pentagons overlap in the whole box, or
* `T₁` is not subcritical in the whole box, or
* the sum of the two bounds is greater than `2 a_crit - ε_M`.

`pseudo_area_of_search` says that the field `pseudo_area` holds if the function `EdgeBox.search`
returns `true`. This file does not run the search.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

-- BEGIN COMPUTATION

/-- A box for the state of an edge. The numbers with `r` are the radii. -/
structure EdgeBox where
  d : ℤ
  rd : ℤ
  a : ℤ
  ra : ℤ
  c : ℤ
  rc : ℤ

namespace EdgeBox

variable (B : EdgeBox)

/-- The line with the normal at the angle `t` does not separate the two shared pentagons, for any
state in the box. Here `s` is a lower bound for `κ` plus `support`, and `r` is the radius of
`t`. -/
def notSeparated (s r t : ℤ) : Bool :=
  let x := sinAt (t + quarter)
  intLt (intMax 0 (x.1 + x.2 + toRadians r) * (B.d + B.rd)) (s * scale)

/-- The two shared pentagons overlap for all states in the box. -/
def overlaps : Bool :=
  let x := sinAt (centred scale (B.c - B.a) + quarter)
  let s := 848314 + x.1 - x.2 - toRadians (B.ra + B.rc)
  [0, 1, 2, 3, 4].all fun k : ℤ ↦
    B.notSeparated s B.ra (B.a + 2 * scale * k + scale) &&
      B.notSeparated s B.rc (B.c + 2 * scale * k)

/-- The box for the triangle above the edge, with all rotations of the outer pentagon. -/
def above : TriBox := ⟨B.d, B.rd, B.a, B.ra, B.c, B.rc, scale, scale⟩

/-- The box for the triangle on the other side, see `EdgeState.symm`. -/
def below : TriBox := ⟨B.d, B.rd, B.c + scale, B.rc, B.a + scale, B.ra, scale, scale⟩

/-- The smallest radius for the rotation of the outer pentagon. Smaller ones do not improve the
bound much. -/
def least : ℤ := intMax (intMax B.ra B.rc) (4 * B.rd / 5) / 2

/-- The test for one box. The numbers `1297088`, `1353046` and `2697703` stand for `a₀` (rounded
down), `a_crit` and `2 a_crit - ε_M` (rounded up). The bound is not computed if a radius is greater
than `0.08`, because then it is useless. -/
def passes : Bool :=
  B.overlaps ||
    bif intLe 133508 (intMax B.ra B.rc) then false else
      let m₁ := intMax 1297088 (B.above.sideLow .attached (2697704 - 1297088) B.least 24)
      intLe 1353046 m₁ ||
        intLe 2697703 (m₁ + B.below.sideLow .pseudo (2697704 - m₁) B.least 24)

/-- The halves of the box. We divide the largest radius, where the length has a different weight. -/
def halves : EdgeBox × EdgeBox :=
  bif intLt (3 * intMax B.ra B.rc) (4 * B.rd) then
    let r := (B.rd + 1) / 2
    ({ B with d := B.d - B.rd + r, rd := r }, { B with d := B.d + B.rd - r, rd := r })
  else bif intLe B.rc B.ra then
    let r := (B.ra + 1) / 2
    ({ B with a := B.a - B.ra + r, ra := r }, { B with a := B.a + B.ra - r, ra := r })
  else
    let r := (B.rc + 1) / 2
    ({ B with c := B.c - B.rc + r, rc := r }, { B with c := B.c + B.rc - r, rc := r })

/-- The search with at most `n` subdivisions of each box. -/
def search : ℕ → EdgeBox → Bool
  | 0, B => B.passes
  | n + 1, B => B.passes || (search n B.halves.1 && search n B.halves.2)

/-- All states: the length is between `1.72` and `2.1`, and the rotations are between `0` and
`2π/5`. -/
def full : EdgeBox := ⟨2002780, 199230, scale, scale, scale, scale⟩

end EdgeBox

-- END COMPUTATION

/-! ### Correctness -/

/-- The state is in the box. -/
structure EdgeBox.Mem (B : EdgeBox) (d a c : ℝ) : Prop where
  len : |d * scale - B.d| ≤ B.rd
  a : |a - angle B.a| ≤ angle B.ra
  c : |c - angle B.c| ≤ angle B.rc

/-- Two pentagons which do not overlap are separated by one of ten lines, also if they do not
touch. For the proof we move one of them until they touch. -/
theorem exists_line_le {d a c : ℝ} (hd : 0 < d) (h : NonOverlap (atAngle 0 a) (atAngle d c)) :
    ∃ o k, kappa + support (c - a) ≤ d * Real.cos (lineAngle o k a c) := by
  have hk := kappa_pos
  have hc : Continuous fun t : ℝ ↦ (t : ℂ) := Complex.continuous_ofReal
  have hcl : IsClosed {t : ℝ | NonOverlap (atAngle 0 a) (atAngle t c)} :=
    isClosed_nonOverlap (c := fun _ : ℝ ↦ (0 : ℂ)) (r := fun _ ↦ Circle.exp a)
      (r' := fun _ ↦ Circle.exp c) continuous_const continuous_const hc continuous_const
  -- the smallest distance at which the pentagons do not overlap
  obtain ⟨t, ⟨⟨ht0, htd⟩, ht⟩, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d)).inter_right hcl
    |>.exists_isLeast ⟨d, ⟨hd.le, le_rfl⟩, h⟩
  have htp : 0 < t := by
    have h1 := Placed.two_kappa_le_dist ht
    change 2 * kappa ≤ dist (0 : ℂ) (t : ℂ) at h1
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht0] at h1
    linarith
  have htouch : Touch (atAngle 0 a) (atAngle t c) := by
    by_contra hn
    have e1 := eventually_not_touch (c := fun _ : ℝ ↦ (0 : ℂ)) (r := fun _ ↦ Circle.exp a)
      (r' := fun _ ↦ Circle.exp c) continuous_const continuous_const hc continuous_const (x := t) hn
    have e2 : ∀ᶠ x in nhds t, 0 < x := lt_mem_nhds htp
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio t))).exists
    have hx3' : x < t := hx3
    exact absurd (hmin ⟨⟨hx2.le, hx3'.le.trans htd⟩, nonOverlap_of_not_touch hx1⟩)
      (not_le.2 hx3')
  obtain ⟨o, k, e⟩ := exists_line ht htouch
  refine ⟨o, k, ?_⟩
  rw [sub_zero, dot_unitAt, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] at e
  have h1 := kappa_le_support (c - a)
  have h2 : 0 < Real.cos (lineAngle o k a c) := by
    refine pos_of_mul_pos_left ?_ ht0
    rw [e]
    linarith
  rw [← e, mul_comm]
  exact mul_le_mul_of_nonneg_right htd h2.le

/-- The cosine changes by at most the change of the angle. -/
lemma abs_cos_add_sub_cos_le (x h : ℝ) : |Real.cos (x + h) - Real.cos x| ≤ |h| := by
  simpa using abs_cos_mul_cos_sub_le' x 0 h 0

/-- The cosine at the centre of a box. -/
lemma cos_bounds (t : ℤ) : |Real.cos (angle t) * scale - (sinAt (t + quarter)).1| ≤
    (sinAt (t + quarter)).2 := by
  have h := sinAt_spec (t + quarter)
  rwa [angle_add, angle_quarter, Real.sin_add_pi_div_two] at h

lemma EdgeBox.lt_of_notSeparated {B : EdgeBox} {d δ s : ℝ} {n r t : ℤ} (hd : 0 < d)
    (hdB : d * scale ≤ (B.d + B.rd : ℤ)) (hδ : |δ| ≤ angle r) (hs : n ≤ s * scale)
    (h : B.notSeparated n r t = true) : d * Real.cos (angle t + δ) < s := by
  have hp := scale_pos
  simp only [EdgeBox.notSeparated, intLt_iff, intMax_eq] at h
  have h1 := abs_le.1 (cos_bounds t)
  have h2 := (abs_le.1 (abs_cos_add_sub_cos_le (angle t) δ)).2
  have h3 := TriBox.mul_scale_le_toRadians hδ
  set x := sinAt (t + quarter)
  have h4 : Real.cos (angle t + δ) * scale ≤ (max 0 (x.1 + x.2 + toRadians r) : ℤ) := by
    have h5 := mul_le_mul_of_nonneg_right h2 hp.le
    refine le_trans ?_ (Int.cast_le.2 (le_max_right _ _))
    push_cast
    linarith
  have h6 : (0 : ℝ) ≤ (max 0 (x.1 + x.2 + toRadians r) : ℤ) :=
    by exact_mod_cast le_max_left _ _
  have h7 : ((max 0 (x.1 + x.2 + toRadians r) : ℤ) : ℝ) * (B.d + B.rd : ℤ) < n * scale := by
    exact_mod_cast h
  refine lt_of_mul_lt_mul_right (a := (scale : ℝ) * scale) ?_ (mul_pos hp hp).le
  calc d * Real.cos (angle t + δ) * (scale * scale)
      = Real.cos (angle t + δ) * scale * (d * scale) := by ring
    _ ≤ (max 0 (x.1 + x.2 + toRadians r) : ℤ) * (d * scale) :=
        mul_le_mul_of_nonneg_right h4 (mul_pos hd hp).le
    _ ≤ (max 0 (x.1 + x.2 + toRadians r) : ℤ) * (B.d + B.rd : ℤ) :=
        mul_le_mul_of_nonneg_left hdB h6
    _ < n * scale := h7
    _ ≤ s * scale * scale := mul_le_mul_of_nonneg_right hs hp.le
    _ = s * (scale * scale) := by ring

lemma EdgeBox.not_nonOverlap {B : EdgeBox} {d a c : ℝ} (hB : B.Mem d a c) (hd : 0 < d)
    (h : B.overlaps = true) : ¬ NonOverlap (atAngle 0 a) (atAngle d c) := by
  intro hn
  obtain ⟨o, k, hk⟩ := exists_line_le hd hn
  have hdB : d * scale ≤ (B.d + B.rd : ℤ) := by
    push_cast
    linarith [(abs_le.1 hB.len).2]
  -- the lower bound for `κ` plus `support`
  have hs : ((848314 + (sinAt (centred scale (B.c - B.a) + quarter)).1 -
      (sinAt (centred scale (B.c - B.a) + quarter)).2 - toRadians (B.ra + B.rc) : ℤ) : ℝ) ≤
      (kappa + support (c - a)) * scale := by
    obtain ⟨-, -, q, hq⟩ := centred_spec Iv.scale_pos' (B.c - B.a)
    set t := centred scale (B.c - B.a)
    set δ := (c - angle B.c) - (a - angle B.a) with hδ
    have hδ' : |δ| ≤ angle (B.ra + B.rc) := by
      have h1 := abs_le.1 hB.a
      have h2 := abs_le.1 hB.c
      rw [angle_add, abs_le]
      constructor <;> linarith
    have e : c - a + 2 * Real.pi * ((-q : ℤ) : ℝ) / 5 = angle t + δ := by
      have e1 : angle B.c - angle B.a = angle t + q * (2 * (Real.pi / 5)) := by
        rw [← angle_sub]
        conv_lhs => rw [hq]
        rw [angle_add, show 2 * scale * q = (2 * q) * scale by ring, angle_mul_scale]
        push_cast
        ring
      push_cast
      linarith
    have h1 := cos_le_support (c - a) (-q)
    rw [e] at h1
    have h2 := (abs_le.1 (abs_cos_add_sub_cos_le (angle t) δ)).1
    have h3 := TriBox.mul_scale_le_toRadians hδ'
    have h4 := (abs_le.1 (cos_bounds t)).1
    have h5 := Iv.mem_kappa.1
    have h6 := mul_le_mul_of_nonneg_right (h2.trans (sub_le_sub_right h1 _)) scale_pos.le
    simp only [Iv.kappa] at h5
    push_cast at h5 ⊢
    linarith
  simp only [EdgeBox.overlaps, List.all_eq_true, Bool.and_eq_true] at h
  have h' := h _ (TriBox.mem_five k)
  cases o with
  | true =>
    have := EdgeBox.lt_of_notSeparated hd hdB hB.a hs h'.1
    rw [show angle (B.a + 2 * scale * ((k : ℕ) : ℤ) + scale) + (a - angle B.a) =
      lineAngle true k a c by
        rw [lineAngle_true, show B.a + 2 * scale * ((k : ℕ) : ℤ) + scale =
          B.a + (2 * ((k : ℕ) : ℤ) + 1) * scale by ring, angle_add, angle_mul_scale]
        push_cast
        ring] at this
    linarith
  | false =>
    have := EdgeBox.lt_of_notSeparated hd hdB hB.c hs h'.2
    rw [show angle (B.c + 2 * scale * ((k : ℕ) : ℤ)) + (c - angle B.c) =
      lineAngle false k a c by
        rw [lineAngle_false, show B.c + 2 * scale * ((k : ℕ) : ℤ) =
          B.c + (2 * ((k : ℕ) : ℤ)) * scale by ring, angle_add, angle_mul_scale]
        push_cast
        ring] at this
    linarith

/-- The lengths in the box are not negative, and their radius is at most `1`. -/
structure EdgeBox.Small (B : EdgeBox) : Prop where
  nonneg : B.rd ≤ B.d
  len : B.rd ≤ scale

/-- The assumptions of the calculation on the state of the common edge. The triangle `T₁` has the
outer pentagon with centre `b`, and `T₀` the one with centre `b'`. -/
structure PseudoState (d a c w w' : ℝ) (b b' : ℂ) : Prop where
  le_len : 1.72 ≤ d
  len_le : d ≤ 2.1
  w_mem : w ∈ Set.Icc 0 (2 * Real.pi / 5)
  w_mem' : w' ∈ Set.Icc 0 (2 * Real.pi / 5)
  outer₁ : OuterAt d a c w b
  outer₀ : OuterAt d (c + Real.pi / 5) (a + Real.pi / 5) w' b'
  side₁ : SideCondition.attached.Holds d b
  side₀ : SideCondition.pseudo.Holds d b'
  aZero_lt : aZero < d * b.im / 2
  sub : d * b.im / 2 ≤ acrit

theorem EdgeBox.lt_of_passes {B : EdgeBox} {d a c w w' : ℝ} {b b' : ℂ} (hB : B.Mem d a c)
    (hs : B.Small) (h : B.passes = true) (H : PseudoState d a c w w' b b') :
    2 * acrit - epsM < d * b.im / 2 + d * b'.im / 2 := by
  have hd : 0 < d := by linarith [H.le_len]
  have ha := acrit_bounds.2
  rw [EdgeBox.passes, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd H.outer₁.nAC (EdgeBox.not_nonOverlap hB hd h)
  simp only [bif_intLe, intMax_eq] at h
  split_ifs at h with hr
  rw [not_le, max_lt_iff] at hr
  have hsc : scale = 1048576 := rfl
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  have hrd : 0 ≤ B.rd := by
    have := (abs_nonneg _).trans hB.len
    exact_mod_cast this
  have hw {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi / 5)) : |x - angle scale| ≤ angle scale := by
    rw [e1, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have h1 := TriBox.sideLow_le (S := .attached)
    (cut := 2697704 - 1297088) (least := B.least) (n := 24) (B := B.above)
    ⟨hB.len, hB.a, hB.c, hw H.w_mem⟩
    ⟨hrd.trans hs.nonneg, hs.len, by simp only [EdgeBox.above]; omega,
      by simp only [EdgeBox.above]; omega, le_rfl⟩ H.le_len H.len_le H.outer₁ H.side₁
  have h0 (cut : ℤ) := TriBox.sideLow_le (S := .pseudo)
    (cut := cut) (least := B.least) (n := 24) (B := B.below)
    ⟨hB.len, by
      simp only [EdgeBox.below, angle_add, e1]
      rw [add_sub_add_right_eq_sub]
      exact hB.c, by
      simp only [EdgeBox.below, angle_add, e1]
      rw [add_sub_add_right_eq_sub]
      exact hB.a, hw H.w_mem'⟩
    ⟨hrd.trans hs.nonneg, hs.len, by simp only [EdgeBox.below]; omega,
      by simp only [EdgeBox.below]; omega, le_rfl⟩ H.le_len H.len_le H.outer₀ H.side₀
  have h2 : ((max 1297088 (B.above.sideLow .attached (2697704 - 1297088) B.least 24) : ℤ) : ℝ) ≤
      d * b.im / 2 * scale := by
    rw [Int.cast_max]
    refine max_le ?_ h1
    have := H.aZero_lt
    rw [aZero] at this
    rw [scale_cast]
    push_cast
    linarith
  generalize max 1297088 (B.above.sideLow .attached (2697704 - 1297088) B.least 24) = m at *
  rw [scale_cast] at h2
  rw [Bool.or_eq_true, intLe_iff, intLe_iff] at h
  rcases h with h | h
  · have h3 : (1353046 : ℝ) ≤ m := by exact_mod_cast h
    linarith [H.sub]
  · have h3 := h0 (2697704 - m)
    have h4 : (2697703 : ℝ) ≤ m + B.below.sideLow .pseudo (2697704 - m) B.least 24 := by
      exact_mod_cast h
    rw [scale_cast] at h3
    rw [epsM]
    linarith

/-- Every state in a box is in one of the two halves. -/
lemma EdgeBox.Mem.halves {B : EdgeBox} {d a c : ℝ} (hB : B.Mem d a c) :
    B.halves.1.Mem d a c ∨ B.halves.2.Mem d a c := by
  have key {t r : ℤ} {x : ℝ} (h : |x - angle t| ≤ angle r) :
      |x - angle (t - r + (r + 1) / 2)| ≤ angle ((r + 1) / 2) ∨
        |x - angle (t + r - (r + 1) / 2)| ≤ angle ((r + 1) / 2) := by
    have h := abs_le.1 h
    have e : angle r ≤ angle (2 * ((r + 1) / 2)) := angle_le_angle.2 (by omega)
    rw [two_mul_angle] at e
    simp only [angle_add, angle_sub]
    rcases le_total x (angle t) with h1 | h1
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith
  simp only [EdgeBox.halves, bif_intLt, bif_intLe]
  split_ifs
  · have h := abs_le.1 hB.len
    have e : (B.rd : ℝ) ≤ 2 * ((B.rd + 1) / 2 : ℤ) := by
      exact_mod_cast (by omega : B.rd ≤ 2 * ((B.rd + 1) / 2))
    rcases le_total (d * scale) B.d with h1 | h1
    · refine .inl ⟨?_, hB.a, hB.c⟩
      rw [Int.cast_add, Int.cast_sub, abs_le]
      constructor <;> linarith
    · refine .inr ⟨?_, hB.a, hB.c⟩
      rw [Int.cast_sub, Int.cast_add, abs_le]
      constructor <;> linarith
  · exact (key hB.a).imp (fun h ↦ ⟨hB.len, h, hB.c⟩) fun h ↦ ⟨hB.len, h, hB.c⟩
  · exact (key hB.c).imp (fun h ↦ ⟨hB.len, hB.a, h⟩) fun h ↦ ⟨hB.len, hB.a, h⟩

lemma EdgeBox.Small.halves {B : EdgeBox} (hs : B.Small) (h0 : 0 ≤ B.rd) :
    B.halves.1.Small ∧ B.halves.2.Small := by
  obtain ⟨h1, h2⟩ := hs
  have hsc : scale = 1048576 := rfl
  simp only [EdgeBox.halves, bif_intLt, bif_intLe]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega

theorem EdgeBox.lt_of_search {n : ℕ} {B : EdgeBox} {d a c w w' : ℝ} {b b' : ℂ} (hB : B.Mem d a c)
    (hs : B.Small) (h : B.search n = true) (H : PseudoState d a c w w' b b') :
    2 * acrit - epsM < d * b.im / 2 + d * b'.im / 2 := by
  induction n generalizing B with
  | zero => exact EdgeBox.lt_of_passes hB hs h H
  | succ n ih =>
    rw [EdgeBox.search, Bool.or_eq_true, Bool.and_eq_true] at h
    have hrd : 0 ≤ B.rd := by
      have := (abs_nonneg _).trans hB.len
      exact_mod_cast this
    rcases h with h | ⟨h1, h2⟩
    · exact EdgeBox.lt_of_passes hB hs h H
    · rcases hB.halves with h3 | h3
      · exact ih h3 (hs.halves hrd).1 h1
      · exact ih h3 (hs.halves hrd).2 h2

/-- The longest edge of a subcritical triangle. The lower bound is Lemma 4.9, and for the upper
bound the area is compared with that of a triangle with the edges `2κ`, `2κ` and `2.1`. -/
lemma PTriangle.len_mem {T : PTriangle} {i : Fin 3} (o : ¬ T.IsObtuse) (hl : T.IsLongest i)
    (ha : T.area ≤ acrit) : T.len i ∈ Set.Icc 1.72 2.1 := by
  obtain ⟨e1, e2, e3, e4, n1, n2, n3⟩ := fin_three_add i
  constructor
  · by_contra h
    exact absurd (T.acrit_lt_area_of_short fun k ↦ (hl k).trans (not_le.1 h).le) (not_lt.2 ha)
  · by_contra h
    rw [not_le] at h
    have hk := kappa_bounds.1
    have hge (j : Fin 3) : 1.618 ≤ T.len j := by
      refine le_trans ?_ (Placed.two_kappa_le_dist (T.disjoint_interior ?_))
      · linarith
      · fin_cases j <;> decide
    have hn (j : Fin 3) : T.len j ^ 2 ≤ T.len (j + 1) ^ 2 + T.len (j + 2) ^ 2 := by
      by_contra h'
      exact o ⟨j, not_le.1 h'⟩
    have g0 := hn i
    have g1 := hn (i + 1)
    have g2 := hn (i + 2)
    rw [e3, e4] at g1
    rw [e1, e2] at g2
    have key := lt_heron (t := 1.2925) (a₀ := 2.1) (b₀ := 1.618) (c₀ := 1.618) ⟨g0, g1, g2⟩ h.le
      (hge _) (hge _) (by norm_num) (by norm_num) (by norm_num)
      (by unfold NonobtuseLengths; norm_num) (by norm_num) (by unfold heronSq; norm_num)
    have e := T.area_eq_heron i
    have l1 : T.len (i + 1) = dist (T.P (i + 2)).center (T.P i).center := by
      rw [PTriangle.len, e3, e4]
    have l2 : T.len (i + 2) = dist (T.P i).center (T.P (i + 1)).center := by
      rw [PTriangle.len, e1, e2]
    rw [← l1, ← l2] at e
    change T.area = heron (T.len i) (T.len (i + 1)) (T.len (i + 2)) at e
    linarith [acrit_bounds.2]

/-- The field `pseudo_area`, if the search succeeds. -/
theorem pseudo_area_of_search {n : ℕ} (h : EdgeBox.full.search n = true) (T₁ : PTriangle)
    (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) (hp : IsPseudoDimer T₁ i T₀ j)
    (h1 : T₁.OuterContact i) (h0 : T₀.OuterContact j) :
    2 * acrit - epsM < T₁.area + T₀.area := by
  obtain ⟨o0, o1, ⟨⟨a1, a2⟩, hl⟩, ha, ⟨k, hkj, hk⟩, -⟩ := hp
  obtain ⟨-, -, -, -, n1, n2, n3⟩ := fin_three_add i
  obtain ⟨a, haI, c, hcI, e⟩ := exists_edgeState (T₁.disjoint_interior n1)
  generalize dist (T₁.P (i + 1)).center (T₁.P (i + 2)).center = d at e
  obtain ⟨w, hw, b, hb, l0, l1, l2, area₁⟩ := PTriangle.exists_outerAt o1 h1 e
  have e' := e.symm
  rw [← a1, ← a2] at e'
  obtain ⟨w', hw', b', hb', l0', l1', l2', area₀⟩ := PTriangle.exists_outerAt o0 h0 e'
  have hlen := PTriangle.len_mem o1 hl ha
  rw [l0] at hlen
  rw [area₁, area₀]
  refine EdgeBox.lt_of_search (B := EdgeBox.full) (w := w) (w' := w') (a := a) (c := c)
    ⟨?_, ?_, ?_⟩ ⟨by decide, by decide⟩ h ⟨hlen.1, hlen.2, hw, hw', hb, hb', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [EdgeBox.full]
    rw [scale_cast, abs_le]
    push_cast
    constructor <;> linarith [hlen.1, hlen.2]
  · have e1 := angle_mul_scale 1
    rw [one_mul, Int.cast_one, one_mul] at e1
    simp only [EdgeBox.full, e1]
    rw [abs_le]
    constructor <;> linarith [haI.1, haI.2]
  · have e1 := angle_mul_scale 1
    rw [one_mul, Int.cast_one, one_mul] at e1
    simp only [EdgeBox.full, e1]
    rw [abs_le]
    constructor <;> linarith [hcI.1, hcI.2]
  · rw [← l1, ← l0]
    exact hl _
  · rw [← l2, ← l0]
    exact hl _
  · rw [l0'] at hk
    have : k = j + 1 ∨ k = j + 2 := by
      revert hkj
      fin_cases j <;> fin_cases k <;> decide
    rcases this with rfl | rfl
    · right; rwa [← l2']
    · left; rwa [← l1']
  · rw [← area₁]
    exact T₁.aZero_lt_area o1
  · rw [← area₁]
    exact ha

end PentagonPacking
