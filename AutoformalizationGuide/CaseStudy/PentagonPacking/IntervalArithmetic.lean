/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Heron
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Interval arithmetic with integers

We compute with intervals whose endpoints are integers, in units of `1/2^20`. All operations round
outward. The definitions are computable, and the kernel of Lean can evaluate them.

Angles are intervals of a second kind (`Arc`), whose endpoints are integers in units of
`π/(5 · 2^20)`. In this unit the angles `π/5`, `2π/5` and `π` are integers, so that sums and
differences of angles are exact.

* `Iv.Mem`, `Arc.Mem`: a real number belongs to an interval.
* `Arc.sin`: an interval which contains the sine of all angles of an arc.
-/

@[expose] public section

namespace PentagonPacking

/-- The number of units in `1`, and also the number of units in the angle `π/5`. -/
def scale : ℤ := 1048576

lemma scale_cast : (scale : ℝ) = 1048576 := by norm_num [scale]

lemma scale_pos : (0 : ℝ) < scale := by rw [scale_cast]; norm_num

/-! ### Intervals of real numbers -/

/-- The interval from `lo/2^20` to `hi/2^20`. -/
structure Iv where
  lo : ℤ
  hi : ℤ

namespace Iv

/-- The real number `r` belongs to the interval. -/
def Mem (I : Iv) (r : ℝ) : Prop := (I.lo : ℝ) ≤ r * scale ∧ r * scale ≤ I.hi

/-- The quotient, rounded down. For `b > 0` the division of integers rounds down. -/
def divDown (a b : ℤ) : ℤ := a / b

/-- The quotient, rounded up. -/
def divUp (a b : ℤ) : ℤ := -(-a / b)

lemma divDown_le {a b : ℤ} (hb : 0 < b) {r : ℝ} (h : (a : ℝ) ≤ r * b) : (divDown a b : ℝ) ≤ r := by
  have h1 : ((a / b * b : ℤ) : ℝ) ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_of_mul_le_mul_right ?_ hb'
  push_cast at h1
  exact h1.trans h

lemma le_divUp {a b : ℤ} (hb : 0 < b) {r : ℝ} (h : r * b ≤ a) : r ≤ (divUp a b : ℝ) := by
  have h1 := divDown_le (a := -a) hb (r := -r) (by push_cast; linarith)
  unfold divUp
  unfold divDown at h1
  push_cast
  linarith

/-- The number `1`. -/
def one : Iv := ⟨scale, scale⟩

/-- The sum. -/
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- The difference. -/
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- The product. -/
def mul (I J : Iv) : Iv :=
  let p := I.lo * J.lo
  let q := I.lo * J.hi
  let r := I.hi * J.lo
  let s := I.hi * J.hi
  ⟨divDown (min (min p q) (min r s)) scale, divUp (max (max p q) (max r s)) scale⟩

instance : Add Iv := ⟨add⟩
instance : Sub Iv := ⟨sub⟩
instance : Mul Iv := ⟨mul⟩

/-- The square. This is a smaller interval than `I * I` if `I` contains `0`. -/
def sq (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨divDown (I.lo * I.lo) scale, divUp (I.hi * I.hi) scale⟩
  else if I.hi ≤ 0 then ⟨divDown (I.hi * I.hi) scale, divUp (I.lo * I.lo) scale⟩
  else ⟨0, divUp (max (I.lo * I.lo) (I.hi * I.hi)) scale⟩

/-- The quotient. There is no result unless the denominator is positive. -/
def div? (I J : Iv) : Option Iv :=
  if 0 < J.lo then
    some ⟨divDown (I.lo * scale) (if 0 ≤ I.lo then J.hi else J.lo),
      divUp (I.hi * scale) (if 0 ≤ I.hi then J.lo else J.hi)⟩
  else none

/-- The quotient by a positive integer. -/
def divNat (I : Iv) (n : ℤ) : Iv := ⟨divDown I.lo n, divUp I.hi n⟩

variable {I J K : Iv} {r t : ℝ}

lemma scale_pos' : 0 < scale := by decide

lemma mem_one : one.Mem 1 := by
  constructor <;> simp [one]

lemma Mem.add (hI : I.Mem r) (hJ : J.Mem t) : (I + J).Mem (r + t) := by
  obtain ⟨a, b⟩ := hI
  obtain ⟨c, d⟩ := hJ
  constructor
  · change ((I.lo + J.lo : ℤ) : ℝ) ≤ _
    push_cast; linarith
  · change _ ≤ ((I.hi + J.hi : ℤ) : ℝ)
    push_cast; linarith

lemma Mem.sub (hI : I.Mem r) (hJ : J.Mem t) : (I - J).Mem (r - t) := by
  obtain ⟨a, b⟩ := hI
  obtain ⟨c, d⟩ := hJ
  constructor
  · change ((I.lo - J.hi : ℤ) : ℝ) ≤ _
    push_cast; linarith
  · change _ ≤ ((I.hi - J.lo : ℤ) : ℝ)
    push_cast; linarith

/-- A product is between the products of the endpoints. -/
lemma mul_bounds {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have low (e : ℝ) : min (e * c) (e * d) ≤ e * y := by
    rcases le_total 0 e with he | he
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc he)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd he)
  have high (e : ℝ) : e * y ≤ max (e * c) (e * d) := by
    rcases le_total 0 e with he | he
    · exact (mul_le_mul_of_nonneg_left hd he).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hc he).trans (le_max_left _ _)
  rcases le_total 0 y with hy | hy
  · exact ⟨((min_le_left _ _).trans (low a)).trans (mul_le_mul_of_nonneg_right ha hy),
      (mul_le_mul_of_nonneg_right hb hy).trans ((high b).trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans (low b)).trans (mul_le_mul_of_nonpos_right hb hy),
      (mul_le_mul_of_nonpos_right ha hy).trans ((high a).trans (le_max_left _ _))⟩

lemma Mem.mul (hI : I.Mem r) (hJ : J.Mem t) : (I * J).Mem (r * t) := by
  have h := mul_bounds hI.1 hI.2 hJ.1 hJ.2
  have e : r * t * scale * scale = r * scale * (t * scale) := by ring
  constructor
  · refine divDown_le scale_pos' ?_
    rw [e]; push_cast; exact h.1
  · refine le_divUp scale_pos' ?_
    rw [e]; push_cast; exact h.2

lemma Mem.sq (hI : I.Mem r) : I.sq.Mem (r ^ 2) := by
  obtain ⟨a, b⟩ := hI
  have e : r ^ 2 * scale * scale = r * scale * (r * scale) := by ring
  have hs := scale_pos
  unfold Iv.sq
  split_ifs with h1 h2
  · have h1' : (0 : ℝ) ≤ I.lo := by exact_mod_cast h1
    constructor
    · refine divDown_le scale_pos' ?_
      rw [e]; push_cast; exact mul_self_le_mul_self h1' a
    · refine le_divUp scale_pos' ?_
      rw [e]; push_cast; exact mul_self_le_mul_self (h1'.trans a) b
  · have h2' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · refine divDown_le scale_pos' ?_
      rw [e]; push_cast; nlinarith
    · refine le_divUp scale_pos' ?_
      rw [e]; push_cast; nlinarith
  · constructor
    · simp only [Int.cast_zero]; positivity
    · refine le_divUp scale_pos' ?_
      rw [e]; push_cast
      rcases le_total 0 (r * scale) with h | h
      · exact (mul_self_le_mul_self h b).trans (le_max_right _ _)
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith

lemma Mem.div (h : I.div? J = some K) (hI : I.Mem r) (hJ : J.Mem t) : K.Mem (r / t) := by
  obtain ⟨a, b⟩ := hI
  obtain ⟨c, d⟩ := hJ
  have hs := scale_pos
  unfold Iv.div? at h
  by_cases h0 : 0 < J.lo
  swap
  · rw [ite_eq_right h0] at h; cases h
  rw [ite_eq_left h0] at h
  obtain rfl := Option.some.inj h
  have h0' : (0 : ℝ) < J.lo := by exact_mod_cast h0
  have hhi : (0 : ℝ) < J.hi := h0'.trans_le (c.trans d)
  have hhi' : 0 < J.hi := by exact_mod_cast hhi
  have hy : 0 < t * scale := h0'.trans_le c
  have ht : t ≠ 0 := (pos_of_mul_pos_left hy hs.le).ne'
  have e : r / t * (t * scale) = r * scale := by field_simp
  set u := r / t
  constructor
  · dsimp only
    split_ifs with h1
    · have h1' : (0 : ℝ) ≤ I.lo := by exact_mod_cast h1
      have hu : 0 ≤ u := nonneg_of_mul_nonneg_left (e ▸ h1'.trans a) hy
      refine divDown_le hhi' ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left d hu]
    · have h1' : (I.lo : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h1).le
      refine divDown_le h0 ?_
      push_cast
      have : (I.lo : ℝ) ≤ u * J.lo := by
        rcases le_total 0 u with hu | hu
        · exact h1'.trans (mul_nonneg hu h0'.le)
        · linarith [mul_le_mul_of_nonpos_left c hu]
      nlinarith
  · dsimp only
    split_ifs with h1
    · have h1' : (0 : ℝ) ≤ I.hi := by exact_mod_cast h1
      refine le_divUp h0 ?_
      push_cast
      have : u * J.lo ≤ I.hi := by
        rcases le_total 0 u with hu | hu
        · linarith [mul_le_mul_of_nonneg_left c hu]
        · exact (mul_nonpos_of_nonpos_of_nonneg hu h0'.le).trans h1'
      nlinarith
    · have h1' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h1).le
      have hu : u ≤ 0 := nonpos_of_mul_nonpos_left (e ▸ b.trans h1') hy
      refine le_divUp hhi' ?_
      push_cast
      nlinarith [mul_le_mul_of_nonpos_left d hu]

lemma Mem.divNat (hI : I.Mem r) {n : ℤ} (hn : 0 < n) : (I.divNat n).Mem (r / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : r / n * scale * n = r * scale := by field_simp
  exact ⟨divDown_le hn (e ▸ hI.1), le_divUp hn (e ▸ hI.2)⟩

/-! ### Constants -/

/-- An interval for `π`. -/
def pi : Iv := ⟨3294198, 3294199⟩

/-- An interval for `κ`. -/
def kappa : Iv := ⟨848314, 848317⟩

/-- An interval for `σ`. -/
def sigma : Iv := ⟨616337, 616339⟩

lemma mem_pi : pi.Mem Real.pi := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> rw [scale_cast] <;> norm_num [pi] <;> linarith

lemma mem_kappa : kappa.Mem PentagonPacking.kappa := by
  have h := kappa_bounds
  constructor <;> rw [scale_cast] <;> norm_num [kappa] <;> linarith [h.1, h.2]

lemma mem_sigma : sigma.Mem PentagonPacking.sigma := by
  have h := sqrt5_bounds
  have h1 := kappa_eq
  have h2 := sigma_sq
  have h3 := sigma_pos
  have h4 : 0.80901697 < PentagonPacking.kappa := by rw [h1]; linarith [h.1]
  have h5 : PentagonPacking.kappa < 0.80901701 := by rw [h1]; linarith [h.2]
  have h6 : 0.587785 < PentagonPacking.sigma := by nlinarith
  have h7 : PentagonPacking.sigma < 0.587786 := by nlinarith
  constructor <;> rw [scale_cast] <;> norm_num [sigma] <;> linarith

end Iv

/-! ### The sine -/

/-- The Taylor polynomial of the sine with `n` terms. -/
noncomputable def sinSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial

/-- The Taylor polynomial of the cosine with `n` terms. -/
noncomputable def cosSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial

lemma hasDerivAt_term (c : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ c * y ^ (m + 1) / (m + 1).factorial) (c * x ^ m / m.factorial) x := by
  have h := ((hasDerivAt_pow (m + 1) x).const_mul c).div_const ((m + 1).factorial : ℝ)
  convert h using 1
  have h1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

lemma hasDerivAt_sinSum (n : ℕ) (x : ℝ) : HasDerivAt (sinSum n) (cosSum n x) x := by
  induction n with
  | zero =>
    have e : sinSum 0 = fun _ ↦ 0 := by funext y; simp [sinSum]
    rw [e]; simpa [cosSum] using hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    have h := ih.add (hasDerivAt_term ((-1) ^ n) (2 * n) x)
    have e1 : sinSum (n + 1) = sinSum n + fun y : ℝ ↦ (-1) ^ n * y ^ (2 * n + 1) /
        ((2 * n + 1).factorial : ℝ) := by
      funext y; simp [sinSum, Finset.sum_range_succ]
    rw [e1, cosSum, Finset.sum_range_succ]
    exact h

lemma hasDerivAt_cosSum (n : ℕ) (x : ℝ) : HasDerivAt (cosSum (n + 1)) (-sinSum n x) x := by
  induction n with
  | zero =>
    have e : cosSum 1 = fun _ ↦ 1 := by funext y; simp [cosSum]
    rw [e]; simpa [sinSum] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have h := ih.add (hasDerivAt_term ((-1) ^ (n + 1)) (2 * n + 1) x)
    have e1 : cosSum (n + 1 + 1) = cosSum (n + 1) + fun y : ℝ ↦
        (-1) ^ (n + 1) * y ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ) := by
      funext y; rw [cosSum, Finset.sum_range_succ]; rfl
    rw [e1]
    convert h using 1
    rw [sinSum, Finset.sum_range_succ, ← sinSum]
    ring

lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [(hf y).deriv]
    exact h y (interior_subset hy)
  rw [← h0]
  exact hm Set.self_mem_Ici hx hx

/-- The Taylor polynomials are alternately above and below the sine and the cosine. -/
lemma alternating (n : ℕ) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosSum (n + 1) x)) ∧
    ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinSum (n + 1) x) := by
  have step (m : ℕ) (hc : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ m * (Real.cos x - cosSum m x)) (x : ℝ)
      (hx : 0 ≤ x) : 0 ≤ (-1) ^ m * (Real.sin x - sinSum m x) :=
    nonneg_of_hasDerivAt (f := fun x ↦ (-1) ^ m * (Real.sin x - sinSum m x))
      (fun y ↦ ((Real.hasDerivAt_sin y).sub (hasDerivAt_sinSum m y)).const_mul _)
      (by simp [sinSum]) hc hx
  induction n with
  | zero =>
    have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (0 + 1) * (Real.cos x - cosSum (0 + 1) x) :=
      fun x _ ↦ by simp [cosSum, Real.cos_le_one x]
    exact ⟨h1, step _ h1⟩
  | succ n ih =>
    have h1 : ∀ x : ℝ, 0 ≤ x →
        0 ≤ (-1) ^ (n + 1 + 1) * (Real.cos x - cosSum (n + 1 + 1) x) := fun x hx ↦ by
      refine nonneg_of_hasDerivAt
        (f := fun x ↦ (-1) ^ (n + 1 + 1) * (Real.cos x - cosSum (n + 1 + 1) x))
        (fun y ↦ ((Real.hasDerivAt_cos y).sub (hasDerivAt_cosSum (n + 1) y)).const_mul _)
        (by simp [cosSum, Finset.sum_range_succ']) (fun y hy ↦ ?_) hx
      have := ih.2 y hy
      rw [pow_succ]; linarith
    exact ⟨h1, step _ h1⟩

/-- `x - x³/3! + x⁵/5! - x⁷/7! + x⁹/9!`, in the form which we evaluate. -/
noncomputable def taylorHi (x : ℝ) : ℝ :=
  x * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 / 72) / 42) / 20) / 6)

/-- `taylorHi x - x¹¹/11!`, in the form which we evaluate. -/
noncomputable def taylorLo (x : ℝ) : ℝ :=
  x * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 / 110) / 72) / 42) / 20) / 6)

lemma sin_le_taylorHi {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ taylorHi x := by
  have h := (alternating 4).2 x hx
  have e : sinSum (4 + 1) x = taylorHi x := by
    simp only [sinSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, taylorHi]
    push_cast; ring
  rw [e] at h
  norm_num at h
  exact h

lemma taylorLo_le_sin {x : ℝ} (hx : 0 ≤ x) : taylorLo x ≤ Real.sin x := by
  have h := (alternating 5).2 x hx
  have e : sinSum (5 + 1) x = taylorLo x := by
    simp only [sinSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, taylorLo]
    push_cast; ring
  rw [e] at h
  norm_num at h
  exact h

/-- The interval from the lower bound `taylorLo` to the upper bound `taylorHi`. -/
def Iv.taylor (x : Iv) : Iv :=
  let y := x.sq
  let f (I : Iv) (n : ℤ) : Iv := Iv.one - (y * I).divNat n
  ⟨(x * f (f (f (f (f Iv.one 110) 72) 42) 20) 6).lo, (x * f (f (f (f Iv.one 72) 42) 20) 6).hi⟩

lemma Iv.Mem.taylor {I : Iv} {x : ℝ} (hx : 0 ≤ x) (h : I.Mem x) : I.taylor.Mem (Real.sin x) := by
  have g {K : Iv} {k : ℝ} (hk : K.Mem k) (n : ℤ) (hn : 0 < n) :
      (Iv.one - (I.sq * K).divNat n).Mem (1 - x ^ 2 * k / n) :=
    Iv.mem_one.sub ((h.sq.mul hk).divNat hn)
  have h1 := h.mul (g (g (g (g (g Iv.mem_one 110 (by norm_num)) 72 (by norm_num)) 42 (by norm_num))
    20 (by norm_num)) 6 (by norm_num))
  have h2 := h.mul (g (g (g (g Iv.mem_one 72 (by norm_num)) 42 (by norm_num)) 20 (by norm_num)) 6
    (by norm_num))
  refine ⟨h1.1.trans (mul_le_mul_of_nonneg_right ?_ scale_pos.le),
    le_trans (mul_le_mul_of_nonneg_right ?_ scale_pos.le) h2.2⟩
  · refine le_trans (le_of_eq ?_) (taylorLo_le_sin hx)
    unfold taylorLo; push_cast; ring
  · refine (sin_le_taylorHi hx).trans (le_of_eq ?_)
    unfold taylorHi; push_cast; ring

/-- The angle of `t` units. -/
noncomputable def angle (t : ℤ) : ℝ := t * (Real.pi / (5 * scale))

lemma angle_unit_pos : 0 < Real.pi / (5 * scale) :=
  div_pos Real.pi_pos (mul_pos (by norm_num) scale_pos)

lemma angle_add (s t : ℤ) : angle (s + t) = angle s + angle t := by
  unfold angle; push_cast; ring

lemma angle_sub (s t : ℤ) : angle (s - t) = angle s - angle t := by
  unfold angle; push_cast; ring

lemma angle_neg (t : ℤ) : angle (-t) = -angle t := by
  unfold angle; push_cast; ring

lemma angle_le_angle {s t : ℤ} : angle s ≤ angle t ↔ s ≤ t := by
  unfold angle; rw [mul_le_mul_iff_left₀ angle_unit_pos]; exact Int.cast_le

lemma angle_mul_scale (n : ℤ) : angle (n * scale) = n * (Real.pi / 5) := by
  have := scale_pos.ne'
  unfold angle; push_cast; field_simp

lemma two_mul_angle (t : ℤ) : angle (2 * t) = 2 * angle t := by
  unfold angle; push_cast; ring

/-- An interval for the sine of the angle `t`, where `0 ≤ t` and the angle is at most `π/2`. -/
def sinAcute (t : ℤ) : Iv :=
  (⟨Iv.divDown (Iv.pi.lo * t) (5 * scale), Iv.divUp (Iv.pi.hi * t) (5 * scale)⟩ : Iv).taylor

lemma sinAcute_mem {t : ℤ} (ht : 0 ≤ t) : (sinAcute t).Mem (Real.sin (angle t)) := by
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hs := scale_pos
  have h5 : 0 < 5 * scale := by decide
  have e : angle t * scale * (5 * scale : ℤ) = Real.pi * scale * t := by
    unfold angle; push_cast; field_simp
  refine Iv.Mem.taylor (mul_nonneg ht' angle_unit_pos.le) ⟨Iv.divDown_le h5 ?_, Iv.le_divUp h5 ?_⟩
  · rw [e]; push_cast; exact mul_le_mul_of_nonneg_right Iv.mem_pi.1 ht'
  · rw [e]; push_cast; exact mul_le_mul_of_nonneg_right Iv.mem_pi.2 ht'

/-- An interval for the sine of the angle `t`, which is between `-π/2` and `π`. -/
def sinPoint (t : ℤ) : Iv :=
  if t < 0 then ⟨-(sinAcute (-t)).hi, -(sinAcute (-t)).lo⟩
  else if 2 * t ≤ 5 * scale then sinAcute t else sinAcute (5 * scale - t)

lemma sinPoint_mem {t : ℤ} (h : t ≤ 5 * scale) : (sinPoint t).Mem (Real.sin (angle t)) := by
  unfold sinPoint
  split_ifs with h1 h2
  · obtain ⟨a, b⟩ := sinAcute_mem (t := -t) (by omega)
    rw [angle_neg, Real.sin_neg] at a b
    constructor <;> push_cast <;> linarith
  · exact sinAcute_mem (by omega)
  · have h3 := sinAcute_mem (t := 5 * scale - t) (by omega)
    rw [angle_sub, angle_mul_scale, show ((5 : ℤ) : ℝ) * (Real.pi / 5) = Real.pi by push_cast; ring,
      Real.sin_pi_sub] at h3
    exact h3

/-! ### Intervals of angles -/

/-- The angles from `lo` to `hi` units, where `5 · 2^20` units are `π`. -/
structure Arc where
  lo : ℤ
  hi : ℤ

namespace Arc

/-- The angle `t` belongs to the arc. -/
def Mem (A : Arc) (t : ℝ) : Prop := angle A.lo ≤ t ∧ t ≤ angle A.hi

/-- The angles `c + t`, where `t` belongs to `A`. -/
def shift (c : ℤ) (A : Arc) : Arc := ⟨c + A.lo, c + A.hi⟩

/-- The angles `c - t`, where `t` belongs to `A`. -/
def rsub (c : ℤ) (A : Arc) : Arc := ⟨c - A.hi, c - A.lo⟩

/-- An interval for the sines of the angles of `A`. The sine increases up to `π/2` and then
decreases. -/
def sin (A : Arc) : Iv :=
  if 2 * A.hi ≤ 5 * scale then ⟨(sinPoint A.lo).lo, (sinPoint A.hi).hi⟩
  else if 5 * scale ≤ 2 * A.lo then ⟨(sinPoint A.hi).lo, (sinPoint A.lo).hi⟩
  else ⟨min (sinPoint A.lo).lo (sinPoint A.hi).lo, scale⟩

variable {A : Arc} {t : ℝ}

lemma Mem.le (hA : A.Mem t) : A.lo ≤ A.hi := angle_le_angle.1 (hA.1.trans hA.2)

lemma Mem.shift (c : ℤ) (hA : A.Mem t) : (A.shift c).Mem (angle c + t) := by
  constructor <;> simp only [Arc.shift, angle_add] <;> linarith [hA.1, hA.2]

lemma Mem.rsub (c : ℤ) (hA : A.Mem t) : (A.rsub c).Mem (angle c - t) := by
  constructor <;> simp only [Arc.rsub, angle_sub] <;> linarith [hA.1, hA.2]

lemma Mem.sin (h1 : -(5 * scale) ≤ 2 * A.lo) (h2 : A.hi ≤ 5 * scale) (h : A.Mem t) :
    A.sin.Mem (Real.sin t) := by
  have hle := h.le
  obtain ⟨ha, hb⟩ := h
  have hs := scale_pos.le
  have pLo := sinPoint_mem (hle.trans h2)
  have pHi := sinPoint_mem h2
  have e5 : angle (5 * scale) = Real.pi := by rw [angle_mul_scale]; push_cast; ring
  have b1 : -(Real.pi / 2) ≤ angle A.lo := by
    have := angle_le_angle.2 h1
    rw [angle_neg, e5, two_mul_angle] at this; linarith
  have b2 : angle A.hi ≤ Real.pi := e5 ▸ angle_le_angle.2 h2
  have up {u v : ℝ} (hu : -(Real.pi / 2) ≤ u) (huv : u ≤ v) (hv : v ≤ Real.pi / 2) :
      Real.sin u * scale ≤ Real.sin v * scale :=
    mul_le_mul_of_nonneg_right (Real.sin_le_sin_of_le_of_le_pi_div_two hu hv huv) hs
  have down {u v : ℝ} (hu : Real.pi / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ Real.pi) :
      Real.sin v * scale ≤ Real.sin u * scale := by
    rw [← Real.sin_pi_sub u, ← Real.sin_pi_sub v]
    exact up (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  unfold Arc.sin
  split_ifs with h3 h4
  · have b3 : angle A.hi ≤ Real.pi / 2 := by
      have := angle_le_angle.2 h3
      rw [e5, two_mul_angle] at this; linarith
    exact ⟨pLo.1.trans (up b1 ha (hb.trans b3)), (up (b1.trans ha) hb b3).trans pHi.2⟩
  · have b3 : Real.pi / 2 ≤ angle A.lo := by
      have := angle_le_angle.2 h4
      rw [e5, two_mul_angle] at this; linarith
    exact ⟨pHi.1.trans (down (b3.trans ha) hb b2), (down b3 ha (hb.trans b2)).trans pLo.2⟩
  · refine ⟨?_, ?_⟩
    · push_cast
      rcases le_total t (Real.pi / 2) with ht | ht
      · exact (min_le_left _ _).trans (pLo.1.trans (up b1 ha ht))
      · exact (min_le_right _ _).trans (pHi.1.trans (down ht hb b2))
    · exact (mul_le_mul_of_nonneg_right (Real.sin_le_one t) hs).trans_eq (one_mul _)

end Arc

end PentagonPacking
