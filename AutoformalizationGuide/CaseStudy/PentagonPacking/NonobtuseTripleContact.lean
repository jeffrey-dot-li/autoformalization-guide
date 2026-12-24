/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.ShortTripleContact

/-!
# Lemma 4.11 for triple contact

A nonobtuse triangle in triple contact has area greater than `a₀ = 1.237`. The least area is about
`1.23719`.

We use the boxes, the lengths and the distances of `ShortTripleContact.lean`. In each box we show
one of the following:

* the box is outside the domain, because `γ` is not between `0` and `2π/5`;
* one of the lengths is not between `0` and `2σ`;
* the area is greater than `a₀`, if the triangle is not obtuse.

For the last case we need no square root. The square of four times the area is the polynomial
`heronSq` in the squares of the edges. On nonobtuse triangles it increases in each variable
(`heronSq_mono`), so its value at the lower ends of three intervals is a lower bound.
-/

@[expose] public section

namespace PentagonPacking

open Set

/-! ### The area -/

/-- The polynomial `heronSq` for integers. -/
def heronInt (a b c : ℤ) : ℤ := 2 * (a * b + b * c + c * a) - a * a - b * b - c * c

/-- The intervals contain the squares of the edges. The lower ends are the squares of the edges of
a nonobtuse triangle, and the area of this triangle is greater than `1.237 = 4.948 / 4`, where
`4.948² = 24482704 / 1000000`. -/
def areaTest (I J K : Iv) : Bool :=
  intLe I.lo (J.lo + K.lo) && intLe J.lo (K.lo + I.lo) && intLe K.lo (I.lo + J.lo) &&
    intLt (24482704 * (scale * scale)) (1000000 * heronInt I.lo J.lo K.lo)

lemma heronInt_cast (a b c : ℤ) :
    heronSq (a / scale) (b / scale) (c / scale) = heronInt a b c / (scale : ℝ) ^ 2 := by
  have hs := scale_pos.ne'
  unfold heronSq heronInt
  push_cast
  field_simp

/-- If the squares of the edges of a nonobtuse triangle belong to the intervals, then the area is
greater than `a₀`. -/
lemma areaTest_sound {I J K : Iv} {a b c : ℝ} (ha : I.Mem (a ^ 2)) (hb : J.Mem (b ^ 2))
    (hc : K.Mem (c ^ 2)) (h : areaTest I J K = true) (h1 : a ^ 2 ≤ b ^ 2 + c ^ 2)
    (h2 : b ^ 2 ≤ c ^ 2 + a ^ 2) (h3 : c ^ 2 ≤ a ^ 2 + b ^ 2) : aZero < heron a b c := by
  have hs := scale_pos
  simp only [areaTest, Bool.and_eq_true, intLe_iff, intLt_iff] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  have k1' : (I.lo : ℝ) ≤ J.lo + K.lo := by exact_mod_cast k1
  have k2' : (J.lo : ℝ) ≤ K.lo + I.lo := by exact_mod_cast k2
  have k3' : (K.lo : ℝ) ≤ I.lo + J.lo := by exact_mod_cast k3
  have k4' : (24482704 : ℝ) * (scale * scale) < 1000000 * heronInt I.lo J.lo K.lo := by
    exact_mod_cast k4
  have mono := heronSq_mono ((div_le_iff₀ hs).2 ha.1) ((div_le_iff₀ hs).2 hb.1)
    ((div_le_iff₀ hs).2 hc.1) h1 h2 h3
    (by rw [← add_div]; exact div_le_div_of_nonneg_right k1' hs.le)
    (by rw [← add_div]; exact div_le_div_of_nonneg_right k2' hs.le)
    (by rw [← add_div]; exact div_le_div_of_nonneg_right k3' hs.le)
  rw [heronInt_cast] at mono
  have low : (4.948 : ℝ) ^ 2 < heronSq (a ^ 2) (b ^ 2) (c ^ 2) := by
    refine lt_of_lt_of_le ?_ mono
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have := (Real.lt_sqrt (by norm_num)).2 low
  unfold aZero heron
  linarith

namespace ContactType

/-! ### The search -/

/-- Every nonobtuse triple contact of the type `τ` in the box has area greater than `a₀`. -/
def Box.largeArea (τ : ContactType) (b : Box) : Bool :=
  let C := (τ.sumArc b.A b.B).rsub τ.angleSum
  intLt C.hi C.lo ||
    match τ.lengthsIv b.A b.B b.Y with
    | none => false
    | some (u, v, w) => outside u || outside v || outside w ||
        areaTest (distSqIv b.A (clip u)) (distSqIv b.B (clip v)) (distSqIv C (clip w))

/-- Test a box, or divide it and search both halves. The number `n` bounds the depth. The function
`check` is the case `test = Box.excluded τ`. -/
def search (test : Box → Bool) : ℕ → Box → Bool
  | 0, b => test b
  | n + 1, b => test b || (search test n b.halves.1 && search test n b.halves.2)

/-! ### Correctness of the computation -/

variable {τ : ContactType} {b : Box} {α β x : ℝ}

/-- If the test proves `Q` in every box which contains the coordinates, then so does the search. -/
lemma search_sound {test : Box → Bool} {Q : Prop}
    (hQ : ∀ b : Box, b.Valid → b.Mem α β x → test b = true → Q) (n : ℕ) (hb : b.Valid)
    (hm : b.Mem α β x) (h : search test n b = true) : Q := by
  induction n generalizing b with
  | zero => exact hQ b hb hm h
  | succ n ih =>
    simp only [search, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact hQ b hb hm h
    · obtain ⟨v1, v2⟩ := hb.halves hm.1.le hm.2.1.le
      rcases hm.halves with h' | h'
      · exact ih v1 h' h1
      · exact ih v2 h' h2

/-- The triangle with the edges of a triple contact is not obtuse. -/
def Nonobtuse (τ : ContactType) (α β x : ℝ) : Prop :=
  ∀ i, τ.edges α β x i ^ 2 ≤ τ.edges α β x (i + 1) ^ 2 + τ.edges α β x (i + 2) ^ 2

lemma Box.largeArea_sound (hb : b.Valid) (h : b.largeArea τ = true) (hm : b.Mem α β x)
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5))
    (hl : ∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) (ho : τ.Nonobtuse α β x) :
    aZero < heron (τ.edges α β x 0) (τ.edges α β x 1) (τ.edges α β x 2) := by
  have hσ : 0 < 2 * sigma := mul_pos two_pos sigma_pos
  have r0 (i : Fin 3) : 0 ≤ τ.lengths α β x i / (2 * sigma) := div_nonneg (hl i).1 hσ.le
  have r1 (i : Fin 3) : τ.lengths α β x i / (2 * sigma) ≤ 1 := (div_le_one hσ).2 (hl i).2
  have hC : ((τ.sumArc b.A b.B).rsub τ.angleSum).Mem (τ.gamma α β) := by
    have h1 := (sumArc_mem hm.1 hm.2.1 hγ).rsub τ.angleSum
    rwa [angle_angleSum τ α β, add_sub_cancel_left] at h1
  have c0 : 0 ≤ ((τ.sumArc b.A b.B).rsub τ.angleSum).lo := sub_nonneg.2 (sumArc_hi_le _ _ _)
  have c1 : ((τ.sumArc b.A b.B).rsub τ.angleSum).hi ≤ 2 * scale :=
    sub_le_comm.1 (le_sumArc_lo _ _ _)
  simp only [Box.largeArea, Bool.or_eq_true, intLt_iff] at h
  rcases h with h | h
  · exact absurd hC.le (not_le.2 h)
  cases hL : τ.lengthsIv b.A b.B b.Y with
  | none => rw [hL] at h; exact absurd h Bool.false_ne_true
  | some p =>
    obtain ⟨u, v, w⟩ := p
    obtain ⟨hu, hv, hw⟩ := lengthsIv_mem hb hL hγ hm
    simp only [hL, outside_sound hu (r0 0) (r1 0), outside_sound hv (r0 1) (r1 1),
      outside_sound hw (r0 2) (r1 2), Bool.false_or] at h
    exact areaTest_sound (distSqIv_mem hb.1 hb.2.1 hm.1 (clip_mem hu (r0 0) (r1 0)))
      (distSqIv_mem hb.2.2.1 hb.2.2.2 hm.2.1 (clip_mem hv (r0 1) (r1 1)))
      (distSqIv_mem c0 c1 hC (clip_mem hw (r0 2) (r1 2))) h (ho 0) (ho 1) (ho 2)

/-- The search of a box succeeds if it succeeds for both halves. We use this to divide a long
computation into several lemmas. Each of them needs less memory and stays below the limit of Lean
for the work in one declaration. -/
lemma search_of_halves {test : Box → Bool} {n : ℕ} (h1 : search test n b.halves.1 = true)
    (h2 : search test n b.halves.2 = true) : search test (n + 1) b = true := by
  simp only [search, h1, h2, Bool.and_self, Bool.or_true]

lemma search_pinwheel₁ :
    search (Box.largeArea pinwheel) 36 Box.full.halves.1.halves.1.halves.1.halves.1 = true := by
  decide +kernel

lemma search_pinwheel₂ :
    search (Box.largeArea pinwheel) 36 Box.full.halves.1.halves.1.halves.1.halves.2 = true := by
  decide +kernel

lemma search_pinwheel₃ :
    search (Box.largeArea pinwheel) 37 Box.full.halves.1.halves.1.halves.2 = true := by
  decide +kernel

lemma search_pinwheel₄ : search (Box.largeArea pinwheel) 38 Box.full.halves.1.halves.2 = true := by
  decide +kernel

lemma search_pinwheel₅ : search (Box.largeArea pinwheel) 39 Box.full.halves.2 = true := by
  decide +kernel

lemma search_lj₁ : search (Box.largeArea lj) 37 Box.full.halves.1.halves.1.halves.1 = true := by
  decide +kernel

lemma search_lj₂ : search (Box.largeArea lj) 37 Box.full.halves.1.halves.1.halves.2 = true := by
  decide +kernel

lemma search_lj₃ : search (Box.largeArea lj) 38 Box.full.halves.1.halves.2 = true := by
  decide +kernel

lemma search_lj₄ : search (Box.largeArea lj) 39 Box.full.halves.2 = true := by
  decide +kernel

/-- The computation, which the kernel of Lean carries out. -/
lemma search_full (τ : ContactType) : search (Box.largeArea τ) 40 Box.full = true := by
  cases τ
  · exact search_of_halves (search_of_halves (search_of_halves
      (search_of_halves search_pinwheel₁ search_pinwheel₂) search_pinwheel₃) search_pinwheel₄)
      search_pinwheel₅
  · decide +kernel
  · decide +kernel
  · exact search_of_halves (search_of_halves (search_of_halves search_lj₁ search_lj₂) search_lj₃)
      search_lj₄
  · decide +kernel

/-- For coordinates of a nonobtuse triple contact, the area is greater than `a₀`. -/
lemma aZero_lt_heron (hα : α ∈ Icc 0 (2 * Real.pi / 5)) (hβ : β ∈ Icc 0 (2 * Real.pi / 5))
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5))
    (hl : ∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) (ho : τ.Nonobtuse α β x) :
    aZero < heron (τ.edges α β x 0) (τ.edges α β x 1) (τ.edges α β x 2) :=
  search_sound (fun _ hb hm h ↦ Box.largeArea_sound hb h hm hγ hl ho) 40
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (Box.full_mem hα hβ hl) (search_full τ)

end ContactType

/-! ### Result -/

/-- The area in terms of the distances, for the pentagons in any order. -/
lemma PTriangle.area_eq_heron_perm (T : PTriangle) (g : Equiv.Perm (Fin 3)) :
    T.area = heron (dist (T.P (g 1)).center (T.P (g 2)).center)
      (dist (T.P (g 0)).center (T.P (g 2)).center)
      (dist (T.P (g 0)).center (T.P (g 1)).center) := by
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by decide
  rw [T.area_eq_heron (g 0)]
  rcases key _ _ _ (g.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (g.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (g.injective.ne (by decide : (0 : Fin 3) ≠ 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, dist_comm (T.P (g 0 + 2)).center (T.P (g 0)).center]
  · rw [h1, h2, heron_swap, dist_comm (T.P (g 0 + 2)).center (T.P (g 0)).center,
      dist_comm (T.P (g 0 + 2)).center (T.P (g 0 + 1)).center]

/-- The inequality for the distances in a nonobtuse triangle, for the pentagons in any order. -/
lemma PTriangle.dist_sq_le_of_nonobtuse {T : PTriangle} (hT : ¬ T.IsObtuse) {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dist (T.P a).center (T.P b).center ^ 2 ≤
      dist (T.P a).center (T.P c).center ^ 2 + dist (T.P b).center (T.P c).center ^ 2 := by
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      (a = c + 1 ∧ b = c + 2) ∨ (a = c + 2 ∧ b = c + 1) := by decide
  have i1 : ∀ c : Fin 3, c + 1 + 1 = c + 2 ∧ c + 1 + 2 = c ∧ c + 2 + 1 = c ∧ c + 2 + 2 = c + 1 := by
    decide
  obtain ⟨e1, e2, e3, e4⟩ := i1 c
  have h : T.len c ^ 2 ≤ T.len (c + 1) ^ 2 + T.len (c + 2) ^ 2 := not_lt.1 fun h ↦ hT ⟨c, h⟩
  simp only [PTriangle.len, e1, e2, e3, e4] at h
  rcases key a b c hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [dist_comm (T.P (c + 1)).center (T.P c).center]; linarith
  · rw [dist_comm (T.P (c + 2)).center (T.P (c + 1)).center,
      dist_comm (T.P (c + 1)).center (T.P c).center]
    linarith

/-- Lemma 4.11 for triple contact. -/
theorem aZero_lt {T : PTriangle} (h : T.TripleContact) (hT : ¬ T.IsObtuse) : aZero < T.area := by
  obtain ⟨g, s, τ, α, β, x, -, hh⟩ := exists_contactType h
  obtain ⟨e0, e1, e2⟩ := hh.dist_eq
  obtain ⟨hl, hα, hβ, hγ⟩ := hh.mem
  have n01 : g 0 ≠ g 1 := g.injective.ne (by decide)
  have n12 : g 1 ≠ g 2 := g.injective.ne (by decide)
  have n02 : g 0 ≠ g 2 := g.injective.ne (by decide)
  have h0 := PTriangle.dist_sq_le_of_nonobtuse hT n12 n02.symm n01.symm
  have h1 := PTriangle.dist_sq_le_of_nonobtuse hT n02 n12.symm n01
  have h2 := PTriangle.dist_sq_le_of_nonobtuse hT n01 n12 n02
  rw [dist_comm (T.P (g 1)).center (T.P (g 0)).center,
    dist_comm (T.P (g 2)).center (T.P (g 0)).center, e0, e1, e2] at h0
  rw [dist_comm (T.P (g 2)).center (T.P (g 1)).center, e0, e1, e2] at h1
  rw [e0, e1, e2] at h2
  rw [T.area_eq_heron_perm g, e0, e1, e2]
  refine ContactType.aZero_lt_heron hα hβ hγ hl fun i ↦ ?_
  fin_cases i
  · exact h0.trans_eq (add_comm _ _)
  · exact h1
  · exact h2.trans_eq (add_comm _ _)

end PentagonPacking
