/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IntervalArithmetic
public import AutoformalizationGuide.CaseStudy.PentagonPacking.TripleContactTypes

/-!
# Lemma 4.9 for triple contact

This calculation of the paper says that a triangle in triple contact with edges of length at most
`1.72` has area greater than `a_crit`. An equilateral triangle with edges `1.72` has an area of
about `1.281`, which is less than `a_crit`. So the statement can only hold because there is no such
triangle. This is what we prove: some edge is longer than `1.72`
(`PTriangle.TripleContact.exists_len_gt`).

By `ContactType.Has.mem_domain` it is enough to consider five functions of three variables
`(α, β, x)`. We write `x = 2σy`, so that `σ` cancels in the formulas for the lengths. We divide the
domain into boxes, and in each box we show one of the following with interval arithmetic:

* the box is outside the domain, because `γ` is not between `0` and `2π/5`;
* one of the lengths is not between `0` and `2σ`;
* one of the edges is longer than `1.72`.

The function `check` finds the boxes itself. There is no certificate from another program.
-/

@[expose] public section

namespace PentagonPacking

open Set

namespace ContactType

/-- The sum `α + β + γ`, in units of `π/(5 · 2^20)`. -/
def angleSum : ContactType → ℤ
  | pinwheel | delta => scale
  | lj => 3 * scale
  | pinT | tj => 5 * scale

/-- The angles `α + β` for which `γ` is between `0` and `2π/5`. With this restriction all sines
below are those of angles between `0` and `π`. -/
def sumArc (τ : ContactType) (A B : Arc) : Arc :=
  ⟨intMax (A.lo + B.lo) (τ.angleSum - 2 * scale), intMin (A.hi + B.hi) τ.angleSum⟩

/-- Intervals for the three lengths, divided by `2σ`. The formulas are those of
`ContactType.lengths` with `1` in place of `2σ`. There is no result if a denominator may be
`0`. -/
def lengthsIv (τ : ContactType) (A B : Arc) (Y : Iv) : Option (Iv × Iv × Iv) :=
  let q := 2 * scale
  let S := τ.sumArc A B
  let sinQ := (⟨q, q⟩ : Arc).sin
  let sinA := (A.rsub q).sin
  let sinB := (B.rsub q).sin
  let sinC := (S.shift (q - τ.angleSum)).sin
  match τ with
  | pinwheel => do
    let u ← sinB.div? sinA
    let v ← sinC.div? sinA
    return (Y * u, Y * v, Y)
  | delta => do
    let u ← sinC.div? sinB
    let v ← sinA.div? sinB
    return (Y, u + Iv.one - Y, v)
  | lj => do
    let sinAB := (S.rsub (2 * q)).sin
    let u ← sinB.div? sinAB
    let v ← sinA.div? sinAB
    let w ← sinC.div? sinQ
    let z ← sinAB.div? sinQ
    let r := Iv.one - Y * u
    return (Y, Y * v - r * w, r * z)
  | tj => do
    let sinQC := (S.shift (2 * q - τ.angleSum)).sin
    let sinQB := (B.rsub (2 * q)).sin
    let u ← sinQ.div? sinQC
    let v ← sinC.div? sinQC
    let w ← sinA.div? sinQB
    let z ← sinQC.div? sinQB
    let u' ← sinB.div? sinQ
    let v' ← sinQB.div? sinQ
    let r := Iv.one - Y * u
    let t := Iv.one + Y * v - r * w
    return (r * z - t * u', t * v', Y)
  | pinT => do
    let sinQA := (A.rsub (2 * q)).sin
    let sinQAB := (S.rsub (3 * q)).sin
    let u ← sinA.div? sinQA
    let r := Iv.one + Y * u
    let v ← (r * sinQA - sinC).div? sinQAB
    let w ← sinQ.div? sinQA
    let z ← (r * sinB + sinQ).div? sinQAB
    return (Y, v, Y * w + z)

/-- Intervals for `α`, `β` and `x/(2σ)`. -/
structure Box where
  A : Arc
  B : Arc
  Y : Iv

/-- The coordinates `(α, β, x)` belong to the box. -/
def Box.Mem (b : Box) (α β x : ℝ) : Prop := b.A.Mem α ∧ b.B.Mem β ∧ b.Y.Mem (x / (2 * sigma))

/-- A box which contains the domains of all five types. -/
def Box.full : Box := ⟨⟨0, 2 * scale⟩, ⟨0, 2 * scale⟩, ⟨0, scale⟩⟩

/-- The interval has no common point with the interval from `0` to `1`. -/
def outside (I : Iv) : Bool := intLt I.hi 0 || intLt scale I.lo

/-- The part of the interval between `0` and `1`. -/
def clip (I : Iv) : Iv := ⟨intMax I.lo 0, intMin I.hi scale⟩

/-- An interval for the square of the distance `contactDist (2σy) α`, which is
`(cos (α - π/5) + κ)² + (σ (2y - 1) - sin (α - π/5))²`. -/
def distSqIv (A : Arc) (Y : Iv) : Iv :=
  -- we write the cosine as a sine: `cos (α - π/5) = sin (7π/10 - α)`
  let c := (A.rsub (7 * (scale / 2))).sin
  let s := (A.shift (-scale)).sin
  (c + Iv.kappa).sq + (Iv.sigma * (Y + Y - Iv.one) - s).sq

/-- The contact has a distance greater than `1.72`, where `1.72² = 29584 / 10000`. We write numbers
instead of powers, because the kernel evaluates powers of integers slowly. -/
def far (A : Arc) (Y : Iv) : Bool := intLt (29584 * scale) (10000 * (distSqIv A Y).lo)

/-- The box contains no triple contact of the type `τ` with edges of length at most `1.72`. -/
def Box.excluded (τ : ContactType) (b : Box) : Bool :=
  let C := (τ.sumArc b.A b.B).rsub τ.angleSum
  intLt C.hi C.lo ||
    match τ.lengthsIv b.A b.B b.Y with
    | none => false
    | some (u, v, w) => outside u || outside v || outside w ||
        far b.A (clip u) || far b.B (clip v) || far C (clip w)

/-- The two halves of a box, divided along its longest side. -/
def Box.halves (b : Box) : Box × Box :=
  let a := b.A.hi - b.A.lo
  let c := b.B.hi - b.B.lo
  let y := b.Y.hi - b.Y.lo
  bif intLe c a && intLe y a then
    let m := (b.A.lo + b.A.hi) / 2
    ({ b with A := ⟨b.A.lo, m⟩ }, { b with A := ⟨m, b.A.hi⟩ })
  else bif intLe y c then
    let m := (b.B.lo + b.B.hi) / 2
    ({ b with B := ⟨b.B.lo, m⟩ }, { b with B := ⟨m, b.B.hi⟩ })
  else
    let m := (b.Y.lo + b.Y.hi) / 2
    ({ b with Y := ⟨b.Y.lo, m⟩ }, { b with Y := ⟨m, b.Y.hi⟩ })

/-- Exclude a box, or divide it and exclude both halves. The number `n` bounds the depth. -/
def check (τ : ContactType) : ℕ → Box → Bool
  | 0, b => b.excluded τ
  | n + 1, b => b.excluded τ || (check τ n b.halves.1 && check τ n b.halves.2)

/-! ### Correctness of the computation -/

variable {τ : ContactType} {A B : Arc} {Y : Iv} {b : Box} {α β x : ℝ}

/-- The formula for the distance which we evaluate. -/
lemma contactDist_sq (x α : ℝ) : contactDist x α ^ 2 =
    (Real.cos (α - Real.pi / 5) + kappa) ^ 2 +
      (x - sigma - Real.sin (α - Real.pi / 5)) ^ 2 := by
  have e : 1 + kappa ^ 2 + (x - sigma) ^ 2 + 2 * kappa * Real.cos (α - Real.pi / 5) -
      2 * (x - sigma) * Real.sin (α - Real.pi / 5) =
      (Real.cos (α - Real.pi / 5) + kappa) ^ 2 +
        (x - sigma - Real.sin (α - Real.pi / 5)) ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq (α - Real.pi / 5)
  rw [contactDist, e, Real.sq_sqrt (by positivity)]

lemma angle_scale : angle scale = Real.pi / 5 := by
  have h := angle_mul_scale 1
  rwa [one_mul, Int.cast_one, one_mul] at h

lemma angle_two_scale : angle (2 * scale) = 2 * Real.pi / 5 := by
  rw [two_mul_angle, angle_scale]; ring

lemma angle_angleSum (τ : ContactType) (α β : ℝ) :
    angle τ.angleSum = α + β + τ.gamma α β := by
  cases τ <;> simp only [angleSum, gamma, angle_scale, angle_mul_scale] <;> push_cast <;> ring

lemma le_sumArc_lo (τ : ContactType) (A B : Arc) :
    τ.angleSum - 2 * scale ≤ (τ.sumArc A B).lo :=
  (le_max_right _ _).trans_eq (intMax_eq _ _).symm

lemma sumArc_hi_le (τ : ContactType) (A B : Arc) : (τ.sumArc A B).hi ≤ τ.angleSum :=
  (intMin_eq _ _).trans_le (min_le_right _ _)

lemma sumArc_mem (hA : A.Mem α) (hB : B.Mem β)
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5)) : (τ.sumArc A B).Mem (α + β) := by
  have e := angle_angleSum τ α β
  constructor
  · change angle (intMax _ _) ≤ _
    rw [intMax_eq]
    rcases max_choice (A.lo + B.lo) (τ.angleSum - 2 * scale) with h | h <;> rw [h]
    · rw [angle_add]; linarith [hA.1, hB.1]
    · rw [angle_sub, angle_two_scale]; linarith [hγ.2]
  · change _ ≤ angle (intMin _ _)
    rw [intMin_eq]
    rcases min_choice (A.hi + B.hi) τ.angleSum with h | h <;> rw [h]
    · rw [angle_add]; linarith [hA.2, hB.2]
    · linarith [hγ.1]

/-- The sine of `c - t`, for `t` in an arc. -/
lemma sin_rsub_mem {t r : ℝ} {c : ℤ} (h : A.Mem t) (h1 : A.hi ≤ c + 2 * scale)
    (h2 : c - 5 * scale ≤ A.lo) (e : angle c - t = r) : (A.rsub c).sin.Mem (Real.sin r) := by
  have hs : scale = 1048576 := rfl
  exact e ▸ (h.rsub c).sin (by dsimp only [Arc.rsub]; omega) (by dsimp only [Arc.rsub]; omega)

/-- The sine of `c + t`, for `t` in an arc. -/
lemma sin_shift_mem {t r : ℝ} {c : ℤ} (h : A.Mem t) (h1 : -(2 * scale) ≤ c + A.lo)
    (h2 : c + A.hi ≤ 5 * scale) (e : angle c + t = r) : (A.shift c).sin.Mem (Real.sin r) := by
  have hs : scale = 1048576 := rfl
  exact e ▸ (h.shift c).sin (by dsimp only [Arc.shift]; omega) (by dsimp only [Arc.shift]; omega)

lemma distSqIv_mem (h0 : 0 ≤ A.lo) (h1 : A.hi ≤ 2 * scale) (hA : A.Mem α)
    (hY : Y.Mem (x / (2 * sigma))) :
    (distSqIv A Y).Mem (contactDist x α ^ 2) := by
  have hs : scale = 1048576 := rfl
  have hσ := sigma_pos
  have e7 : angle (7 * (scale / 2)) = 7 * Real.pi / 10 := by
    have h := two_mul_angle (7 * (scale / 2))
    rw [show 2 * (7 * (scale / 2)) = 7 * scale by omega, angle_mul_scale] at h
    push_cast at h; linarith
  have hc := sin_rsub_mem (r := Real.pi / 2 - (α - Real.pi / 5)) (c := 7 * (scale / 2)) hA
    (by omega) (by omega) (by rw [e7]; ring)
  have hd := sin_shift_mem (r := α - Real.pi / 5) (c := -scale) hA (by omega) (by omega)
    (by rw [angle_neg, angle_scale]; ring)
  rw [Real.sin_pi_div_two_sub] at hc
  have h := (hc.add Iv.mem_kappa).sq.add
    ((Iv.mem_sigma.mul ((hY.add hY).sub Iv.mem_one)).sub hd).sq
  have e : sigma * (x / (2 * sigma) + x / (2 * sigma) - 1) = x - sigma := by field_simp; ring
  rw [e, ← contactDist_sq] at h
  exact h

/-- A box in the range of the coordinates. -/
def Box.Valid (b : Box) : Prop :=
  0 ≤ b.A.lo ∧ b.A.hi ≤ 2 * scale ∧ 0 ≤ b.B.lo ∧ b.B.hi ≤ 2 * scale

lemma lengthsIv_mem {u v w : Iv} (hb : b.Valid) (h : τ.lengthsIv b.A b.B b.Y = some (u, v, w))
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5)) (hm : b.Mem α β x) :
    u.Mem (τ.lengths α β x 0 / (2 * sigma)) ∧ v.Mem (τ.lengths α β x 1 / (2 * sigma)) ∧
      w.Mem (τ.lengths α β x 2 / (2 * sigma)) := by
  have hs : scale = 1048576 := rfl
  have hσ : 2 * sigma ≠ 0 := (mul_pos two_pos sigma_pos).ne'
  obtain ⟨hA, hB, hY⟩ := hm
  obtain ⟨a0, a1, b0, b1⟩ := hb
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * sigma * y := ⟨x / (2 * sigma), (mul_div_cancel₀ x hσ).symm⟩
  rw [mul_div_cancel_left₀ y hσ] at hY
  have hS := sumArc_mem hA hB hγ
  have s0 := le_sumArc_lo τ b.A b.B
  have s1 := sumArc_hi_le τ b.A b.B
  have e2 := angle_two_scale
  have e4 := two_mul_angle (2 * scale)
  have e6 : angle (3 * (2 * scale)) = 6 * Real.pi / 5 := by
    rw [show 3 * (2 * scale) = 6 * scale by ring, angle_mul_scale]; push_cast; ring
  have eK := angle_angleSum τ α β
  have hq : (⟨2 * scale, 2 * scale⟩ : Arc).sin.Mem (Real.sin (2 * Real.pi / 5)) :=
    Arc.Mem.sin (by dsimp only; omega) (by dsimp only; omega) ⟨e2.le, e2.ge⟩
  have ha := sin_rsub_mem (r := 2 * Real.pi / 5 - α) (c := 2 * scale) hA (by omega) (by omega)
    (by rw [e2])
  have hb := sin_rsub_mem (r := 2 * Real.pi / 5 - β) (c := 2 * scale) hB (by omega) (by omega)
    (by rw [e2])
  have hc := sin_shift_mem (r := 2 * Real.pi / 5 - τ.gamma α β) (c := 2 * scale - τ.angleSum) hS
    (by omega) (by omega) (by rw [angle_sub, e2]; linarith)
  have goal {I : Iv} {r l : ℝ} (h : I.Mem r) (e : r * (2 * sigma) = l) :
      I.Mem (l / (2 * sigma)) := (eq_div_of_mul_eq hσ e) ▸ h
  cases τ <;> simp only [lengthsIv, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨u1, h1, v1, h2, rfl, rfl, rfl⟩ := h
    refine ⟨goal (hY.mul (.div h1 hb ha)) ?_, goal (hY.mul (.div h2 hc ha)) ?_, goal hY ?_⟩ <;>
      simp only [lengths, Matrix.cons_val] <;> ring
  · have hqa := sin_rsub_mem (r := 2 * Real.pi / 5 + (2 * Real.pi / 5 - α))
      (c := 2 * (2 * scale)) hA (by omega) (by omega) (by rw [e4, e2]; ring)
    have hqab := sin_rsub_mem (r := 2 * Real.pi / 5 + (2 * Real.pi / 5 - α) +
      (2 * Real.pi / 5 - β)) (c := 3 * (2 * scale)) hS (by dsimp only [angleSum] at s1; omega)
      (by dsimp only [angleSum] at s0; omega) (by rw [e6]; ring)
    obtain ⟨u1, h1, v1, h2, w1, h3, z1, h4, rfl, rfl, rfl⟩ := h
    have hr := Iv.mem_one.add (hY.mul (.div h1 ha hqa))
    refine ⟨goal hY ?_, goal (.div h2 ((hr.mul hqa).sub hc) hqab) ?_,
      goal ((hY.mul (.div h3 hq hqa)).add (.div h4 ((hr.mul hb).add hq) hqab)) ?_⟩ <;>
      simp only [lengths, Matrix.cons_val] <;> ring
  · obtain ⟨u1, h1, v1, h2, rfl, rfl, rfl⟩ := h
    refine ⟨goal hY ?_, goal (((Iv.Mem.div h1 hc hb).add Iv.mem_one).sub hY) ?_,
      goal (.div h2 ha hb) ?_⟩ <;>
      simp only [lengths, Matrix.cons_val] <;> ring
  · have hab := sin_rsub_mem (r := 2 * Real.pi / 5 - α + (2 * Real.pi / 5 - β))
      (c := 2 * (2 * scale)) hS (by dsimp only [angleSum] at s1; omega)
      (by dsimp only [angleSum] at s0; omega) (by rw [e4, e2]; ring)
    obtain ⟨u1, h1, v1, h2, w1, h3, z1, h4, rfl, rfl, rfl⟩ := h
    have hr := Iv.mem_one.sub (hY.mul (.div h1 hb hab))
    refine ⟨goal hY ?_, goal ((hY.mul (.div h2 ha hab)).sub (hr.mul (.div h3 hc hq))) ?_,
      goal (hr.mul (.div h4 hab hq)) ?_⟩ <;>
      simp only [lengths, Matrix.cons_val] <;> ring
  · have hqc := sin_shift_mem (r := 2 * Real.pi / 5 + (2 * Real.pi / 5 - tj.gamma α β))
      (c := 2 * (2 * scale) - tj.angleSum) hS (by dsimp only [angleSum] at s0 ⊢; omega)
      (by dsimp only [angleSum] at s1 ⊢; omega) (by rw [angle_sub, e4, e2]; linarith)
    have hqb := sin_rsub_mem (r := 2 * Real.pi / 5 + (2 * Real.pi / 5 - β))
      (c := 2 * (2 * scale)) hB (by omega) (by omega) (by rw [e4, e2]; ring)
    obtain ⟨u1, h1, v1, h2, w1, h3, z1, h4, u2, h5, v2, h6, rfl, rfl, rfl⟩ := h
    have hr := Iv.mem_one.sub (hY.mul (.div h1 hq hqc))
    have ht := (Iv.mem_one.add (hY.mul (.div h2 hc hqc))).sub (hr.mul (.div h3 ha hqb))
    refine ⟨goal ((hr.mul (.div h4 hqc hqb)).sub (ht.mul (.div h5 hb hq))) ?_,
      goal (ht.mul (.div h6 hqb hq)) ?_, goal hY ?_⟩ <;>
      simp only [lengths, Matrix.cons_val] <;> ring

lemma outside_sound {I : Iv} {r : ℝ} (hI : I.Mem r) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    outside I = false := by
  have hs := scale_pos
  have a : (0 : ℝ) ≤ I.hi := (mul_nonneg h0 hs.le).trans hI.2
  have b : (I.lo : ℝ) ≤ scale := hI.1.trans (mul_le_of_le_one_left hs.le h1)
  have a' : 0 ≤ I.hi := by exact_mod_cast a
  have b' : I.lo ≤ scale := by exact_mod_cast b
  rw [← Bool.not_eq_true, outside, Bool.or_eq_true, intLt_iff, intLt_iff, not_or, not_lt, not_lt]
  exact ⟨a', b'⟩

lemma clip_mem {I : Iv} {r : ℝ} (hI : I.Mem r) (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clip I).Mem r := by
  have hs := scale_pos
  constructor <;> simp only [clip, intMax_eq, intMin_eq] <;> push_cast
  · exact max_le hI.1 (mul_nonneg h0 hs.le)
  · exact le_min hI.2 (mul_le_of_le_one_left hs.le h1)

lemma far_sound (h0 : 0 ≤ A.lo) (h1 : A.hi ≤ 2 * scale) (hA : A.Mem α)
    (hY : Y.Mem (x / (2 * sigma))) (h : far A Y = true) : 1.72 < contactDist x α := by
  have hs := scale_pos
  have h2 := (distSqIv_mem h0 h1 hA hY).1
  have h3 : ((29584 * scale : ℤ) : ℝ) < ((10000 * (distSqIv A Y).lo : ℤ) : ℝ) := by
    exact_mod_cast intLt_iff.1 h
  push_cast at h3
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (lt_of_mul_lt_mul_right ?_ hs.le)
  linarith

lemma Box.excluded_sound (hb : b.Valid) (h : b.excluded τ = true) (hm : b.Mem α β x)
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5))
    (hl : ∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) : ∃ i, 1.72 < τ.edges α β x i := by
  have hσ : 0 < 2 * sigma := mul_pos two_pos sigma_pos
  have r0 (i : Fin 3) : 0 ≤ τ.lengths α β x i / (2 * sigma) := div_nonneg (hl i).1 hσ.le
  have r1 (i : Fin 3) : τ.lengths α β x i / (2 * sigma) ≤ 1 := (div_le_one hσ).2 (hl i).2
  have hC : ((τ.sumArc b.A b.B).rsub τ.angleSum).Mem (τ.gamma α β) := by
    have h1 := (sumArc_mem hm.1 hm.2.1 hγ).rsub τ.angleSum
    rwa [angle_angleSum τ α β, add_sub_cancel_left] at h1
  have c0 : 0 ≤ ((τ.sumArc b.A b.B).rsub τ.angleSum).lo := sub_nonneg.2 (sumArc_hi_le _ _ _)
  have c1 : ((τ.sumArc b.A b.B).rsub τ.angleSum).hi ≤ 2 * scale :=
    sub_le_comm.1 (le_sumArc_lo _ _ _)
  simp only [Box.excluded, Bool.or_eq_true, intLt_iff] at h
  rcases h with h | h
  · exact absurd hC.le (not_le.2 h)
  cases hL : τ.lengthsIv b.A b.B b.Y with
  | none => rw [hL] at h; exact absurd h Bool.false_ne_true
  | some p =>
    obtain ⟨u, v, w⟩ := p
    obtain ⟨hu, hv, hw⟩ := lengthsIv_mem hb hL hγ hm
    simp only [hL, outside_sound hu (r0 0) (r1 0), outside_sound hv (r0 1) (r1 1),
      outside_sound hw (r0 2) (r1 2), Bool.false_or, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact ⟨0, far_sound hb.1 hb.2.1 hm.1 (clip_mem hu (r0 0) (r1 0)) h⟩
    · exact ⟨1, far_sound hb.2.2.1 hb.2.2.2 hm.2.1 (clip_mem hv (r0 1) (r1 1)) h⟩
    · exact ⟨2, far_sound c0 c1 hC (clip_mem hw (r0 2) (r1 2)) h⟩

lemma Box.Mem.halves (hm : b.Mem α β x) : b.halves.1.Mem α β x ∨ b.halves.2.Mem α β x := by
  obtain ⟨hA, hB, hY⟩ := hm
  simp only [Box.halves, cond_eq_ite]
  split_ifs
  · rcases le_total α (angle ((b.A.lo + b.A.hi) / 2)) with h | h
    · exact .inl ⟨⟨hA.1, h⟩, hB, hY⟩
    · exact .inr ⟨⟨h, hA.2⟩, hB, hY⟩
  · rcases le_total β (angle ((b.B.lo + b.B.hi) / 2)) with h | h
    · exact .inl ⟨hA, ⟨hB.1, h⟩, hY⟩
    · exact .inr ⟨hA, ⟨h, hB.2⟩, hY⟩
  · rcases le_total (x / (2 * sigma) * scale) (((b.Y.lo + b.Y.hi) / 2 : ℤ) : ℝ) with h | h
    · exact .inl ⟨hA, hB, hY.1, h⟩
    · exact .inr ⟨hA, hB, h, hY.2⟩

lemma Box.Valid.halves (hb : b.Valid) (hA : b.A.lo ≤ b.A.hi) (hB : b.B.lo ≤ b.B.hi) :
    b.halves.1.Valid ∧ b.halves.2.Valid := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  simp only [Box.halves, cond_eq_ite]
  split_ifs <;> dsimp only [Box.Valid] <;> omega

lemma check_sound (n : ℕ) (hb : b.Valid) (h : check τ n b = true) (hm : b.Mem α β x)
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5))
    (hl : ∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) : ∃ i, 1.72 < τ.edges α β x i := by
  induction n generalizing b with
  | zero => exact Box.excluded_sound hb h hm hγ hl
  | succ n ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact Box.excluded_sound hb h hm hγ hl
    · obtain ⟨v1, v2⟩ := hb.halves hm.1.le hm.2.1.le
      rcases hm.halves with h' | h'
      · exact ih v1 h1 h'
      · exact ih v2 h2 h'

/-- The computation, which the kernel of Lean carries out. -/
lemma check_full (τ : ContactType) : check τ 20 Box.full = true := by
  cases τ <;> decide +kernel

/-- The coordinates of every triple contact belong to the box `Box.full`. -/
lemma Box.full_mem (hα : α ∈ Icc 0 (2 * Real.pi / 5)) (hβ : β ∈ Icc 0 (2 * Real.pi / 5))
    (hl : ∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) : Box.full.Mem α β x := by
  have hσ : 0 < 2 * sigma := mul_pos two_pos sigma_pos
  have hx : x ∈ Icc 0 (2 * sigma) := by
    cases τ
    · exact hl 2
    · exact hl 0
    · exact hl 0
    · exact hl 0
    · exact hl 2
  have h0 : angle 0 = 0 := by simp [angle]
  have full {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi / 5)) : (⟨0, 2 * scale⟩ : Arc).Mem t :=
    ⟨h0.trans_le ht.1, ht.2.trans_eq angle_two_scale.symm⟩
  refine ⟨full hα, full hβ, ?_, ?_⟩
  · exact Int.cast_zero.trans_le (mul_nonneg (div_nonneg hx.1 hσ.le) scale_pos.le)
  · exact mul_le_of_le_one_left scale_pos.le ((div_le_one hσ).2 hx.2)

/-- For coordinates of a triple contact, one of the edges is longer than `1.72`. -/
lemma exists_edges_gt (hα : α ∈ Icc 0 (2 * Real.pi / 5)) (hβ : β ∈ Icc 0 (2 * Real.pi / 5))
    (hγ : τ.gamma α β ∈ Icc 0 (2 * Real.pi / 5))
    (hl : ∀ i, τ.lengths α β x i ∈ Icc 0 (2 * sigma)) : ∃ i, 1.72 < τ.edges α β x i :=
  check_sound 20 ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (check_full τ) (Box.full_mem hα hβ hl) hγ hl

end ContactType

/-! ### Results -/

/-- In a triple contact some edge is longer than `1.72`. -/
theorem PTriangle.TripleContact.exists_len_gt {T : PTriangle} (h : T.TripleContact) :
    ∃ i, 1.72 < T.len i := by
  obtain ⟨g, s, τ, α, β, x, -, hh⟩ := exists_contactType h
  obtain ⟨e0, e1, e2⟩ := hh.dist_eq
  obtain ⟨hl, hα, hβ, hγ⟩ := hh.mem
  have k : ∀ a b : Fin 3, a ≠ b →
      ∃ i, (a = i + 1 ∧ b = i + 2) ∨ (a = i + 2 ∧ b = i + 1) := by decide
  have key (a b : Fin 3) (hab : a ≠ b) (hd : 1.72 < dist (T.P a).center (T.P b).center) :
      ∃ i, 1.72 < T.len i := by
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := k a b hab
    · exact ⟨i, hd⟩
    · rw [dist_comm] at hd; exact ⟨i, hd⟩
  obtain ⟨i, hi⟩ := ContactType.exists_edges_gt hα hβ hγ hl
  fin_cases i
  · exact key _ _ (g.injective.ne (by decide)) (e0 ▸ hi)
  · exact key _ _ (g.injective.ne (by decide)) (e1 ▸ hi)
  · exact key _ _ (g.injective.ne (by decide)) (e2 ▸ hi)

/-- Lemma 4.9 for triple contact. By `exists_len_gt` its assumptions are never satisfied. -/
theorem acrit_lt_of_short {T : PTriangle} (h : T.TripleContact) (hT : ∀ i, T.len i ≤ 1.72) :
    acrit < T.area := by
  obtain ⟨i, hi⟩ := h.exists_len_gt
  exact absurd (hT i) (not_le.2 hi)

end PentagonPacking
