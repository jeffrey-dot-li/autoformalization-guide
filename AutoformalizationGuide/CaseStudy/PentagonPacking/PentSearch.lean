/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeSearch
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentBox

/-!
# The search for `pent3`

This file explains the search in `PentBox.lean` and proves that it is correct. It does not run the
search.

Two triangles `T` and `T'` of area at most `a_crit` are attached to two edges of `T₀`. As in
`HingeSearch.lean`, the two edges meet in the centre of a pentagon `A`, their states are `(d, a, c)`
and `(e, a', c')`, and the states determine `T₀`. There are three differences.

* Both triangles are attached with their longest edge and have area at most `a_crit`. So the same
  bound `EdgeBox.attachedLow` is used for both, and one tree is enough.
* The assumptions are symmetric in `T` and `T'`. After a reflection we may assume `d ≤ e`. In
  `pseudo_area3` this was an assumption on the triangles.
* The third edge of `T₀` may be longer than the two others, and no edge has to be longer than `1.8`.

The numbers which depend on the inequality are in `HingeGoal`. The field `pent4_hinge` differs from
`pent3` only in these numbers, so it can use the same search.

`pent3_of_search` says that the field `pent3` of `SeparatedCalculations` holds if the search
succeeds.
-/

@[expose] public section

namespace PentagonPacking

open PTriangle

/-! ### The states of the two edges -/

/-- The conditions on `T₀`, in terms of the states of two edges and its angle `α` at the hinge. The
pentagon `A` has its centre at `0`, `C` at `d`, and `D` at `e exp (-iα)`. The third edge is at least
`t`. Compare `HingeState`. -/
structure HingeShape (t d a c e a' α : ℝ) : Prop where
  le_len : 1.72 ≤ d
  len_le : d ≤ e
  len_le' : e ≤ 2.1
  pos : 0 < α
  le : α ≤ Real.pi / 2
  /-- The angle at `C` is not obtuse. The angle at `D` is not obtuse because of `d ≤ e`. -/
  acute : e * Real.cos α ≤ d
  le_third : t ^ 2 ≤ d ^ 2 + e ^ 2 - 2 * d * e * Real.cos α
  nCD : NonOverlap (atAngle d c) (atAngle (e * unitAt (-α)) (a' + Real.pi - α))

/-- The assumptions of the calculation: the attached triangles have the outer pentagons with centres
`b` and `b'`. -/
structure AttachedState₂ (t d a c w e a' c' w' : ℝ) (b b' : ℂ) (k : ℤ) : Prop extends
    HingeShape t d a c e a' (hingeAngle a c' k) where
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
  side₂ : SideCondition.attached.Holds e b'
  aZero_lt₁ : aZero < d * b.im / 2
  aZero_lt₂ : aZero < e * b'.im / 2
  sub₁ : d * b.im / 2 ≤ acrit
  sub₂ : e * b'.im / 2 ≤ acrit

/-- The case in which `T` and `T'` are attached to the edges `j` and `j + 1`, and the first one is
not longer than the second one. -/
lemma PTriangle.exists_attachedState₂_aux {T₀ T T' : PTriangle} {i j i' : Fin 3} {t : ℝ}
    (o₀ : ¬ T₀.IsObtuse) (o : ¬ T.IsObtuse) (o' : ¬ T'.IsObtuse) (h : T.Attaches i T₀ j)
    (h' : T'.Attaches i' T₀ (j + 1)) (ha : T.area ≤ acrit) (ha' : T'.area ≤ acrit)
    (c1 : T.OuterContact i) (c2 : T'.OuterContact i') (ht : 0 ≤ t) (hlen : ∀ k, t ≤ T₀.len k)
    (hle : T₀.len j ≤ T₀.len (j + 1)) :
    ∃ d a c w e a' c' w' b b' m, AttachedState₂ t d a c w e a' c' w' b b' m ∧
      T.area + T'.area = d * b.im / 2 + e * b'.im / 2 ∧
      T₀.area = d * e * Real.sin (hingeAngle a c' m) / 2 := by
  obtain ⟨⟨a1, a2⟩, hl⟩ := h
  obtain ⟨⟨b1, b2⟩, hl'⟩ := h'
  obtain ⟨-, -, e3, e4, -, -, -⟩ := fin_three_add j
  rw [e3] at b1
  rw [e4] at b2
  obtain ⟨-, -, -, -, m1, -, -⟩ := fin_three_add i
  obtain ⟨-, -, -, -, m2, -, -⟩ := fin_three_add i'
  obtain ⟨a, haI, c, hcI, s1⟩ := exists_edgeState (T.disjoint_interior m1)
  obtain ⟨a', haI', c', hcI', s2⟩ := exists_edgeState (T'.disjoint_interior m2)
  generalize dist (T.P (i + 1)).center (T.P (i + 2)).center = d at s1
  generalize dist (T'.P (i' + 1)).center (T'.P (i' + 2)).center = e at s2
  obtain ⟨w, hw, b, hb, l0, l1, l2, area₁⟩ := PTriangle.exists_outerAt o c1 s1
  obtain ⟨w', hw', b', hb', l0', l1', l2', area₂⟩ := PTriangle.exists_outerAt o' c2 s2
  rw [← a1, ← a2] at s1
  rw [← b1, ← b2] at s2
  obtain ⟨α, h0, h1, ⟨m, hm, rfl⟩, area₀, r0, r1, r2, hn⟩ :=
    PTriangle.exists_angle o₀ s1 s2 haI hcI'
  have hlen1 := PTriangle.len_mem o hl ha
  have hlen2 := PTriangle.len_mem o' hl' ha'
  rw [l0] at hlen1
  rw [l0'] at hlen2
  rw [r0, r1] at hle
  have hd : 0 < d := by linarith [hlen1.1]
  refine ⟨d, a, c, w, e, a', c', w', b, b', m, ?_, by rw [area₁, area₂], area₀⟩
  exact {
    le_len := hlen1.1
    len_le := hle
    len_le' := hlen2.2
    pos := h0
    le := h1
    acute := by
      have h4 : ¬ T₀.len (j + 1 + 1) ^ 2 + T₀.len (j + 1 + 2) ^ 2 < T₀.len (j + 1) ^ 2 :=
        fun h ↦ o₀ ⟨_, h⟩
      rw [e3, e4, r0, r1, r2] at h4
      exact le_of_mul_le_mul_left (by nlinarith) hd
    le_third := r2 ▸ pow_le_pow_left₀ ht (hlen _) 2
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
    side₂ := ⟨by rw [← l1', ← l0']; exact hl' _, by rw [← l2', ← l0']; exact hl' _⟩
    aZero_lt₁ := area₁ ▸ T.aZero_lt_area o
    aZero_lt₂ := area₂ ▸ T'.aZero_lt_area o'
    sub₁ := area₁ ▸ ha
    sub₂ := area₂ ▸ ha' }

/-- The triangles of `pent3` have states, possibly after a reflection. The reflection may exchange
`T` and `T'`, so we only say what the sum of their areas is. For `pent3` we use `t = 2κ`. -/
theorem PTriangle.exists_attachedState₂ {T₀ T T' : PTriangle} {i j i' j' : Fin 3} {t : ℝ}
    (o₀ : ¬ T₀.IsObtuse) (o : ¬ T.IsObtuse) (o' : ¬ T'.IsObtuse) (h : T.Attaches i T₀ j)
    (h' : T'.Attaches i' T₀ j') (hj : j ≠ j') (ha : T.area ≤ acrit) (ha' : T'.area ≤ acrit)
    (c : T.OuterContact i) (c' : T'.OuterContact i') (ht : 0 ≤ t) (hlen : ∀ k, t ≤ T₀.len k) :
    ∃ d a c w e a' c' w' b b' m, AttachedState₂ t d a c w e a' c' w' b b' m ∧
      T.area + T'.area = d * b.im / 2 + e * b'.im / 2 ∧
      T₀.area = d * e * Real.sin (hingeAngle a c' m) / 2 := by
  -- we may assume that the second edge follows the first one
  wlog hj' : j' = j + 1 generalizing T T' i i' j j'
  · have h3 : ∀ j j' : Fin 3, j ≠ j' → j' ≠ j + 1 → j = j' + 1 := by decide
    rw [add_comm T.area]
    exact this o' o h' h hj.symm ha' ha c' c (h3 j j' hj hj')
  subst hj'
  rcases le_total (T₀.len j) (T₀.len (j + 1)) with hle | hle
  · exact exists_attachedState₂_aux o₀ o o' h h' ha ha' c c' ht hlen hle
  -- otherwise we reflect the plane, and the order of the two edges is reversed
  · have e : ∀ j : Fin 3, -j = -(j + 1) + 1 := by decide
    have h2 := h.mirror
    rw [e j] at h2
    have := exists_attachedState₂_aux (mirror_isObtuse o₀) (mirror_isObtuse o')
      (mirror_isObtuse o) h'.mirror h2 (by rwa [mirror_area]) (by rwa [mirror_area]) c'.mirror
      c.mirror ht (fun k ↦ by rw [← neg_neg k, mirror_len]; exact hlen _)
      (by rwa [← e j, mirror_len, mirror_len])
    simpa only [mirror_area, add_comm T'.area] using this

/-! ### Correctness -/

namespace HingeGoal

variable {G : HingeGoal} {B : HingeBox} {t d a c w e a' c' w' : ℝ} {b b' : ℂ}

theorem not_excluded (hG : (G.third : ℝ) ≤ t ^ 2 * scale ^ 2) (hB : B.Mem d a c e a' c')
    (hV : B.V.Small) (H : HingeShape t d a c e a' (hingeAngle a c' B.k)) :
    G.excluded B = false := by
  have hα := abs_le.1 (HingeBox.abs_hingeAngle_sub_le hB)
  have p1 := H.le_len
  have p2 := H.len_le
  have ho : B.overlaps = false := by
    rw [← Bool.not_eq_true]
    exact fun ho ↦ HingeBox.not_nonOverlap hB (by linarith) (by linarith) ho H.nCD
  obtain ⟨d1, d2⟩ := hB.fst.len_bounds
  obtain ⟨e1, e2⟩ := hB.snd.len_bounds
  have p4 := H.pos
  have p5 := H.le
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
  simp only [excluded, q3, q4, Bool.or_false, Bool.cond_false, ho, intMax_eq, intMin_eq]
  set hi := min quarter (B.angle + B.radius) with hhi
  -- the cosine of the angle at the hinge
  have l2 : α ≤ angle hi := by
    rcases min_choice quarter (B.angle + B.radius) with h | h <;> rw [hhi, h]
    · rw [angle_quarter]; exact p5
    · rw [angle_add]; linarith
  have hhi1 : angle hi ≤ Real.pi / 2 := by
    rw [← angle_quarter]; exact angle_le_angle.2 (min_le_left _ _)
  have hpi := Real.pi_pos
  have c1 : ((sinPoint (quarter - hi)).lo : ℝ) ≤ Real.cos α * scale := by
    have h := (sinPoint_mem (t := quarter - hi) (by omega) (by omega)).1
    rw [angle_sub, angle_quarter, Real.sin_pi_div_two_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.cos_le_cos_of_nonneg_of_le_pi p4.le (by linarith) l2) hs.le)
  have c0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, p5⟩
  have c3 := Real.cos_le_one α
  generalize (sinPoint (quarter - hi)).lo = cl at *
  have e00 : (0 : ℝ) ≤ ((B.V.d - B.V.rd : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 hV.nonneg
  generalize B.U.d - B.U.rd = d₀ at *
  generalize B.U.d + B.U.rd = d₁ at *
  generalize B.V.d - B.V.rd = e₀ at *
  generalize B.V.d + B.V.rd = e₁ at *
  have hd : 0 < d * scale := mul_pos (by linarith) hs
  have he : 0 < e * scale := mul_pos (by linarith) hs
  simp only [Bool.or_eq_false_iff]
  simp only [← Bool.not_eq_true, intLt_iff, not_lt]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (d₀ : ℝ) ≤ e₁ := by
      linarith [mul_le_mul_of_nonneg_right p2 hs.le]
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
    have : (G.third * scale : ℝ) ≤ g * g * scale + 2 * d₁ * e₁ * (scale - cl) := by
      have g6 := mul_le_mul_of_nonneg_right p8 (pow_pos hs 3).le
      have g7 := mul_le_mul_of_nonneg_right hG hs.le
      have g8 := mul_le_mul_of_nonneg_right g3 hs.le
      linear_combination g6 + g7 + g8 + 2 * g4
    exact_mod_cast this

theorem le_of_passes (hw : 0 ≤ G.weight) (hB : B.Mem d a c e a' c') (hU : B.U.Small)
    (hV : B.V.Small) (H : AttachedState₂ t d a c w e a' c' w' b b' B.k)
    (h : G.passes B (Thunk.mk fun _ ↦ B.U.attachedLow) (Thunk.mk fun _ ↦ B.V.attachedLow) = true) :
    (G.target : ℝ) ≤ (G.weight * (d * e * Real.sin (hingeAngle a c' B.k) / 2) +
      3 * (d * b.im / 2) + 3 * (e * b'.im / 2)) * scale := by
  have p1 := H.le_len
  have p2 := H.len_le
  have h0 := mul_le_mul_of_nonneg_left (HingeBox.areaLow_le_of_pos hB hU hV H.pos H.le)
    (Int.cast_nonneg (R := ℝ) hw)
  have h1 := EdgeBox.attachedLow_le hB.fst hU p1 (p2.trans H.len_le') H.w_mem H.outer₁ H.side₁
    H.aZero_lt₁
  have h2 := EdgeBox.attachedLow_le hB.snd hV (p1.trans p2) H.len_le' H.w_mem' H.outer₂ H.side₂
    H.aZero_lt₂
  have a1 := aZero_scale_le H.aZero_lt₁
  have a2 := aZero_scale_le H.aZero_lt₂
  have ha := acrit_bounds.2
  have b1 := H.sub₁
  have b2 := H.sub₂
  simp only [passes, bif_intLe] at h
  change (if _ then _ else intLe 1353046 B.U.attachedLow || intLe 1353046 B.V.attachedLow ||
    intLe G.target (G.weight * B.areaLow + 3 * B.U.attachedLow + 3 * B.V.attachedLow)) = true at h
  split_ifs at h with hr
  · rw [intLe_iff] at h
    have h3 : (G.target : ℝ) ≤ G.weight * B.areaLow + 6 * 1297088 := by exact_mod_cast h
    push_cast at a1 a2
    linarith
  · simp only [Bool.or_eq_true, intLe_iff] at h
    rcases h with (h | h) | h
    · -- the bound for `T` is larger than `a_crit`
      have h3 : (1353046 : ℝ) ≤ B.U.attachedLow := by exact_mod_cast h
      rw [scale_cast] at h1
      linarith
    · have h3 : (1353046 : ℝ) ≤ B.V.attachedLow := by exact_mod_cast h
      rw [scale_cast] at h2
      linarith
    · have h3 : (G.target : ℝ) ≤
          G.weight * B.areaLow + 3 * B.U.attachedLow + 3 * B.V.attachedLow := by exact_mod_cast h
      linarith

/-- The trees may have any depth. If one of them is too small, then the search fails. -/
theorem le_of_search {n p q : ℕ} (hG : (G.third : ℝ) ≤ t ^ 2 * scale ^ 2) (hw : 0 ≤ G.weight)
    (hB : B.Mem d a c e a' c') (hU : B.U.Small) (hV : B.V.Small)
    (H : AttachedState₂ t d a c w e a' c' w' b b' B.k)
    (h : G.search n B (Bounds.of EdgeBox.attachedLow p B.U)
      (Bounds.of EdgeBox.attachedLow q B.V) = true) :
    (G.target : ℝ) ≤ (G.weight * (d * e * Real.sin (hingeAngle a c' B.k) / 2) +
      3 * (d * b.im / 2) + 3 * (e * b'.im / 2)) * scale := by
  induction n generalizing B p q with
  | zero =>
    cases p with
    | zero => simp [Bounds.of, search] at h
    | succ p => cases q with
      | zero => simp [Bounds.of, search] at h
      | succ q =>
        simp only [Bounds.of, search, not_excluded hG hB hV H.toHingeShape, Bool.false_or] at h
        exact le_of_passes hw hB hU hV H h
  | succ n ih =>
    cases p with
    | zero => simp [Bounds.of, search] at h
    | succ p => cases q with
      | zero => simp [Bounds.of, search] at h
      | succ q =>
        simp only [Bounds.of, search, not_excluded hG hB hV H.toHingeShape, Bool.false_or,
          Bool.or_eq_true, bif_intLe] at h
        rcases h with h | h
        · exact le_of_passes hw hB hU hV H h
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

end HingeGoal

/-- The part of a tree is the tree of the part. -/
lemma Bounds.part_of (f : EdgeBox → ℤ) (m n i : ℕ) (B : EdgeBox) :
    (Bounds.of f (m + n) B).part m i = Bounds.of f n (EdgeBox.part m i B) := by
  induction m generalizing i B with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add, Bounds.of, Bounds.part, EdgeBox.part]
    cases i % 2 == 0
    · exact ih _ _
    · exact ih _ _

lemma HingeGoal.checkParts_one {G : HingeGoal} {m n lo len i : ℕ}
    (h : G.checkParts m n lo len = true) (h1 : lo ≤ i) (h2 : i < lo + len) :
    G.checkParts m n i 1 = true := by
  rw [HingeGoal.checkParts, List.all_eq_true] at h ⊢
  intro j hj
  obtain rfl : j = i := by
    have := List.mem_range'_1.1 hj
    omega
  exact h j (List.mem_range'_1.2 ⟨h1, h2⟩)

/-- If the search succeeds for all parts, then the inequality `G` holds for all states. -/
theorem HingeGoal.le_of_checkParts {G : HingeGoal} {m n : ℕ} {t d a c w e a' c' w' : ℝ} {b b' : ℂ}
    {k : ℤ} (h : ∀ i < 2 ^ m, G.checkParts m n i 1 = true)
    (hG : (G.third : ℝ) ≤ t ^ 2 * scale ^ 2) (hw : 0 ≤ G.weight)
    (H : AttachedState₂ t d a c w e a' c' w' b b' k) :
    (G.target : ℝ) ≤ (G.weight * (d * e * Real.sin (hingeAngle a c' k) / 2) +
      3 * (d * b.im / 2) + 3 * (e * b'.im / 2)) * scale := by
  have hs : EdgeBox.full.Small := ⟨by decide, by decide⟩
  obtain ⟨s, hs1, hU, hUs⟩ := (EdgeBox.full_mem H.le_len (H.len_le.trans H.len_le') H.a_mem
    H.c_mem).exists_part (m := m) hs
  have hV := EdgeBox.full_mem (H.le_len.trans H.len_le) H.len_le' H.a_mem' H.c_mem'
  have h' := h s hs1
  simp only [HingeGoal.checkParts, List.all_eq_true, Nat.add_assoc m n 1, Bounds.part_of] at h'
  exact HingeGoal.le_of_search (B := ⟨EdgeBox.part m s EdgeBox.full, EdgeBox.full, k⟩) hG hw
    ⟨hU, hV⟩ hUs hs H (h' s (List.mem_range'_1.2 ⟨le_rfl, by omega⟩) k H.k_mem)

/-- The field `pent3` of `SeparatedCalculations`, if the search succeeds for all parts. -/
theorem pent3_of_search {m n : ℕ} (h : ∀ i < 2 ^ m, HingeGoal.pent3.checkParts m n i 1 = true)
    (T₀ T : PTriangle) (i j : Fin 3) (T' : PTriangle) (i' j' : Fin 3) (o₀ : ¬ T₀.IsObtuse)
    (o : ¬ T.IsObtuse) (o' : ¬ T'.IsObtuse) (h1 : T.Attaches i T₀ j) (h2 : T'.Attaches i' T₀ j')
    (hj : j ≠ j') (ha : T.area ≤ acrit) (ha' : T'.area ≤ acrit) (c : T.OuterContact i)
    (c' : T'.OuterContact i') : 3 * acrit + epsM < T₀.area + T.area + T'.area := by
  have hlen (k : Fin 3) : 2 * kappa ≤ T₀.len k := by
    obtain ⟨-, -, -, -, n1, -, -⟩ := fin_three_add k
    exact Placed.two_kappa_le_dist (T₀.disjoint_interior n1)
  obtain ⟨d, a, c, w, e, a', c', w', b, b', k, H, e1, e0⟩ :=
    PTriangle.exists_attachedState₂ o₀ o o' h1 h2 hj ha ha' c c' (by linarith [kappa_pos]) hlen
  have hG : (HingeGoal.pent3.third : ℝ) ≤ (2 * kappa) ^ 2 * scale ^ 2 := by
    have h := Iv.mem_kappa.1
    simp only [Iv.kappa] at h
    push_cast at h
    rw [← mul_pow, mul_assoc]
    refine le_trans (by norm_num [HingeGoal.pent3]) (pow_le_pow_left₀ (by norm_num)
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) 2)
  have key := HingeGoal.le_of_checkParts h hG (by decide) H
  have hc := acrit_bounds.2
  simp only [HingeGoal.pent3, scale_cast] at key
  push_cast at key
  rw [epsM]
  linarith

end PentagonPacking
