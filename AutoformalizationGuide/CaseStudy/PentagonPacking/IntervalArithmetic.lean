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

/-! ### Comparison of integers

The kernel computes fast with natural numbers, but it is slow when it decides an inequality of
integers. So we compare integers by their signs and absolute values. -/

/-- The integer `a` is at most `b`. -/
def intLe : ℤ → ℤ → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

/-- The integer `a` is less than `b`. -/
def intLt (a b : ℤ) : Bool := !intLe b a

/-- The minimum. -/
def intMin (a b : ℤ) : ℤ := bif intLe a b then a else b

/-- The maximum. -/
def intMax (a b : ℤ) : ℤ := bif intLe a b then b else a

lemma intLe_iff {a b : ℤ} : intLe a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp only [intLe, Nat.ble_eq, Int.ofNat_eq_natCast] <;> grind

lemma intLt_iff {a b : ℤ} : intLt a b = true ↔ a < b := by
  rw [intLt, Bool.not_eq_true', ← Bool.not_eq_true, intLe_iff, not_le]

lemma bif_intLe {γ : Type*} (a b : ℤ) (x y : γ) :
    (bif intLe a b then x else y) = if a ≤ b then x else y := by
  simp only [cond_eq_ite, intLe_iff]

lemma bif_intLt {γ : Type*} (a b : ℤ) (x y : γ) :
    (bif intLt a b then x else y) = if a < b then x else y := by
  simp only [cond_eq_ite, intLt_iff]

lemma intMin_eq (a b : ℤ) : intMin a b = min a b := by rw [intMin, bif_intLe, min_def]

lemma intMax_eq (a b : ℤ) : intMax a b = max a b := by rw [intMax, bif_intLe, max_def]

/-! ### Intervals of real numbers -/

/-- The interval from `lo/2^20` to `hi/2^20`. -/
structure Iv where
  lo : ℤ
  hi : ℤ

namespace Iv

/-- The real number `r` belongs to the interval. -/
def Mem (I : Iv) (r : ℝ) : Prop := (I.lo : ℝ) ≤ r * scale ∧ r * scale ≤ I.hi

/-- The quotient, rounded down, for `b > 0`. -/
def divDown : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (m / n)
  | .negSucc m, .ofNat n => .negSucc (m / n)
  | _, .negSucc _ => 0

/-- The quotient, rounded up, for `b > 0`. -/
def divUp : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat ((m + (n - 1)) / n)
  | .negSucc m, .ofNat n => .negOfNat ((m + 1) / n)
  | _, .negSucc _ => 0

lemma divDown_mul_le {a b : ℤ} (hb : 0 < b) : divDown a b * b ≤ a := by
  obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt hb
  have e : divDown a (n.succ : ℤ) = a / (n.succ : ℤ) := by cases a <;> rfl
  have h := Int.ediv_mul_le a (b := (n.succ : ℤ)) (by omega)
  rw [← e] at h
  exact h

lemma le_divUp_mul {a b : ℤ} (hb : 0 < b) : a ≤ divUp a b * b := by
  obtain ⟨n, rfl⟩ := Int.eq_succ_of_zero_lt hb
  cases a with
  | ofNat m =>
    change (m : ℤ) ≤ (((m + n) / (n + 1) : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ)
    have h1 := Nat.div_add_mod' (m + n) (n + 1)
    have h2 : (m + n) % (n + 1) < n + 1 := Nat.mod_lt (m + n) n.succ_pos
    have h3 : m ≤ (m + n) / (n + 1) * (n + 1) := by omega
    exact_mod_cast h3
  | negSucc m =>
    change Int.negSucc m ≤ Int.negOfNat ((m + 1) / (n + 1)) * ((n + 1 : ℕ) : ℤ)
    have h1 : (((m + 1) / (n + 1) * (n + 1) : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_mul_le_self (m + 1) (n + 1)
    rw [Int.negSucc_eq, Int.negOfNat_eq, Int.ofNat_eq_natCast, neg_mul]
    push_cast at h1 ⊢
    linarith

lemma divDown_le {a b : ℤ} (hb : 0 < b) {r : ℝ} (h : (a : ℝ) ≤ r * b) : (divDown a b : ℝ) ≤ r := by
  have h1 : ((divDown a b * b : ℤ) : ℝ) ≤ a := by exact_mod_cast divDown_mul_le hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_of_mul_le_mul_right ?_ hb'
  push_cast at h1
  exact h1.trans h

lemma le_divUp {a b : ℤ} (hb : 0 < b) {r : ℝ} (h : r * b ≤ a) : r ≤ (divUp a b : ℝ) := by
  have h1 : (a : ℝ) ≤ ((divUp a b * b : ℤ) : ℝ) := by exact_mod_cast le_divUp_mul hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_of_mul_le_mul_right ?_ hb'
  push_cast at h1
  exact h.trans h1

/-- The number `1`. -/
def one : Iv := ⟨scale, scale⟩

/-- The sum. -/
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- The difference. -/
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- The product of any two intervals. -/
def mulAny (I J : Iv) : Iv :=
  let p := I.lo * J.lo
  let q := I.lo * J.hi
  let r := I.hi * J.lo
  let s := I.hi * J.hi
  ⟨divDown (intMin (intMin p q) (intMin r s)) scale,
    divUp (intMax (intMax p q) (intMax r s)) scale⟩

/-- The product. If no endpoint is negative, then two multiplications are enough. -/
def mul : Iv → Iv → Iv
  | ⟨.ofNat a, .ofNat b⟩, ⟨.ofNat c, .ofNat d⟩ =>
    ⟨divDown (.ofNat (a * c)) scale, divUp (.ofNat (b * d)) scale⟩
  | I, J => mulAny I J

instance : Add Iv := ⟨add⟩
instance : Sub Iv := ⟨sub⟩
instance : Mul Iv := ⟨mul⟩

/-- The square. This is a smaller interval than `I * I` if `I` contains `0`. -/
def sq (I : Iv) : Iv :=
  bif intLe 0 I.lo then ⟨divDown (I.lo * I.lo) scale, divUp (I.hi * I.hi) scale⟩
  else bif intLe I.hi 0 then ⟨divDown (I.hi * I.hi) scale, divUp (I.lo * I.lo) scale⟩
  else ⟨0, divUp (intMax (I.lo * I.lo) (I.hi * I.hi)) scale⟩

/-- The quotient. There is no result unless the denominator is positive. -/
def div? (I J : Iv) : Option Iv :=
  bif intLt 0 J.lo then
    some ⟨divDown (I.lo * scale) (bif intLe 0 I.lo then J.hi else J.lo),
      divUp (I.hi * scale) (bif intLe 0 I.hi then J.lo else J.hi)⟩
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

lemma Mem.mulAny (hI : I.Mem r) (hJ : J.Mem t) : (I.mulAny J).Mem (r * t) := by
  have h := mul_bounds hI.1 hI.2 hJ.1 hJ.2
  have e : r * t * scale * scale = r * scale * (t * scale) := by ring
  simp only [Iv.mulAny, intMin_eq, intMax_eq]
  constructor
  · refine divDown_le scale_pos' ?_
    rw [e]; push_cast; exact h.1
  · refine le_divUp scale_pos' ?_
    rw [e]; push_cast; exact h.2

lemma Mem.mul (hI : I.Mem r) (hJ : J.Mem t) : (I * J).Mem (r * t) := by
  change (Iv.mul I J).Mem _
  unfold Iv.mul
  split
  · rename_i a b c d
    obtain ⟨h1, h2⟩ := hI
    obtain ⟨h3, h4⟩ := hJ
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2 h3 h4
    have e : r * t * scale * scale = r * scale * (t * scale) := by ring
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hc : (0 : ℝ) ≤ c := c.cast_nonneg
    constructor
    · refine divDown_le (a := .ofNat (a * c)) (b := scale) scale_pos' ?_
      rw [e, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
      exact mul_le_mul h1 h3 hc (ha.trans h1)
    · refine le_divUp (a := .ofNat (b * d)) (b := scale) scale_pos' ?_
      rw [e, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
      exact mul_le_mul h2 h4 (hc.trans h3) ((ha.trans h1).trans h2)
  · exact hI.mulAny hJ

lemma Mem.sq (hI : I.Mem r) : I.sq.Mem (r ^ 2) := by
  obtain ⟨a, b⟩ := hI
  have e : r ^ 2 * scale * scale = r * scale * (r * scale) := by ring
  have hs := scale_pos
  simp only [Iv.sq, bif_intLe, intMax_eq]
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
  simp only [Iv.div?, bif_intLe, bif_intLt] at h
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

/-! We evaluate the Taylor polynomials with natural numbers, which is much faster in the kernel than
intervals of integers. The pair `p` stands for the interval from `p.1/2^20` to `p.2/2^20`. -/

/-- The quotient of natural numbers, rounded up. -/
def ceilDiv (a b : ℕ) : ℕ := (a + (b - 1)) / b

lemma div_le_ceilDiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ceilDiv a b := by
  have h1 := Nat.div_add_mod' (a + (b - 1)) b
  have h2 := Nat.mod_lt (a + (b - 1)) hb
  have h3 : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h3

/-- An interval for `1 - y v / n`, where `y` is between `yl` and `yh`, and `v` belongs to `p`. -/
def taylorStep (yl yh n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (1048576 - ceilDiv (yh * p.2) (1048576 * n), 1048576 - yl * p.1 / (1048576 * n))

/-- The number `v` is between `0` and `1` and belongs to the interval `p`. -/
def UnitMem (p : ℕ × ℕ) (v : ℝ) : Prop :=
  (p.1 : ℝ) ≤ v * 1048576 ∧ v * 1048576 ≤ p.2 ∧ 0 ≤ v ∧ v ≤ 1

lemma UnitMem.step {yl yh n : ℕ} {p : ℕ × ℕ} {y v : ℝ} (h : UnitMem p v)
    (h1 : (yl : ℝ) ≤ y * 1048576) (h2 : y * 1048576 ≤ yh) (h0 : 0 ≤ y) (hn : 0 < n) (hy : y ≤ n) :
    UnitMem (taylorStep yl yh n p) (1 - y * v / n) := by
  obtain ⟨a, b, c, d⟩ := h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : 0 < 1048576 * n := by positivity
  have hN' : (0 : ℝ) < 1048576 * n := by positivity
  have e : y * v / n * 1048576 = y * 1048576 * (v * 1048576) / (1048576 * n) := by field_simp
  have v0 : 0 ≤ y * v / n := by positivity
  have v1 : y * v / n ≤ 1 := by
    rw [div_le_one hn']; exact (mul_le_of_le_one_right h0 d).trans hy
  have up : y * v / n * 1048576 ≤ ceilDiv (yh * p.2) (1048576 * n) := by
    refine le_trans ?_ (div_le_ceilDiv hN)
    rw [e]; push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul h2 b (by positivity) (by positivity)) hN'.le
  have low : ((yl * p.1 / (1048576 * n) : ℕ) : ℝ) ≤ y * v / n * 1048576 := by
    refine Nat.cast_div_le.trans ?_
    rw [e]; push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul h1 a (by positivity) (by positivity)) hN'.le
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · dsimp only [taylorStep]
    rcases le_total (ceilDiv (yh * p.2) (1048576 * n)) 1048576 with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact mul_nonneg (by linarith) (by norm_num)
  · dsimp only [taylorStep]
    have h : (1048576 : ℝ) ≤ ((1048576 - yl * p.1 / (1048576 * n) : ℕ) : ℝ) +
        ((yl * p.1 / (1048576 * n) : ℕ) : ℝ) := by exact_mod_cast le_tsub_add
    linarith

/-- An interval for `sin x`, where `x` is between `xl` and `xh`. The lower end comes from `taylorLo`
and the upper end from `taylorHi`. -/
def taylorNat (xl xh : ℕ) : ℕ × ℕ :=
  let f := taylorStep (xl * xl / 1048576) (ceilDiv (xh * xh) 1048576)
  (xl * (f 6 (f 20 (f 42 (f 72 (f 110 (1048576, 1048576)))))).1 / 1048576,
    ceilDiv (xh * (f 6 (f 20 (f 42 (f 72 (1048576, 1048576))))).2) 1048576)

lemma taylorNat_mem {xl xh : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ^ 2 ≤ 6)
    (h1 : (xl : ℝ) ≤ x * 1048576) (h2 : x * 1048576 ≤ xh) :
    ((taylorNat xl xh).1 : ℝ) ≤ Real.sin x * 1048576 ∧
      Real.sin x * 1048576 ≤ (taylorNat xl xh).2 := by
  have y1 : ((xl * xl / 1048576 : ℕ) : ℝ) ≤ x ^ 2 * 1048576 := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_self_le_mul_self xl.cast_nonneg h1]
  have y2 : x ^ 2 * 1048576 ≤ (ceilDiv (xh * xh) 1048576 : ℕ) := by
    refine le_trans ?_ (div_le_ceilDiv (by norm_num))
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_self_le_mul_self (by positivity) h2]
  have one : UnitMem (1048576, 1048576) 1 := by unfold UnitMem; norm_num
  have g {p : ℕ × ℕ} {v : ℝ} (h : UnitMem p v) (n : ℕ) (hn : 6 ≤ n) :=
    h.step (n := n) y1 y2 (sq_nonneg x) (by omega) (hx.trans (by exact_mod_cast hn))
  have hL := g (g (g (g (g one 110 (by norm_num)) 72 (by norm_num)) 42 (by norm_num)) 20
    (by norm_num)) 6 le_rfl
  have hH := g (g (g (g one 72 (by norm_num)) 42 (by norm_num)) 20 (by norm_num)) 6 le_rfl
  constructor
  · refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    have h3 := mul_le_mul h1 hL.1 (Nat.cast_nonneg _) (by positivity)
    refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (taylorLo_le_sin h0) (by norm_num)) (by norm_num)))
    unfold taylorLo; push_cast; ring
  · refine le_trans ?_ (div_le_ceilDiv (by norm_num))
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    have h3 := mul_le_mul h2 hH.2.1 (mul_nonneg hH.2.2.1 (by norm_num)) (Nat.cast_nonneg _)
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sin_le_taylorHi h0)
      (by norm_num)) (by norm_num)).trans (le_of_eq ?_)).trans h3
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
def sinAcute : ℤ → Iv
  | .ofNat t =>
    let p := taylorNat (3294198 * t / 5242880) (ceilDiv (3294199 * t) 5242880)
    ⟨.ofNat p.1, .ofNat p.2⟩
  | .negSucc _ => ⟨0, 0⟩

lemma sinAcute_mem {t : ℤ} (ht : 0 ≤ t) (h : 2 * t ≤ 5 * scale) :
    (sinAcute t).Mem (Real.sin (angle t)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have e : angle n * 1048576 = Real.pi * 1048576 * n / 5242880 := by
    unfold angle; rw [scale_cast]; push_cast; ring
  obtain ⟨p1, p2⟩ := Iv.mem_pi
  rw [scale_cast] at p1 p2
  have p1' : (3294198 : ℝ) ≤ Real.pi * 1048576 := by exact_mod_cast p1
  have p2' : Real.pi * 1048576 ≤ (3294199 : ℝ) := by exact_mod_cast p2
  have a0 : 0 ≤ angle n := mul_nonneg (by exact_mod_cast hn) angle_unit_pos.le
  have a1 : angle n ≤ 1.6 := by
    have h1 : (n : ℝ) ≤ 2621440 := by
      have : (n : ℤ) ≤ 2621440 := by have hs : scale = 1048576 := rfl; omega
      exact_mod_cast this
    have h2 := mul_le_mul p2' h1 hn (by norm_num)
    linarith
  have key := taylorNat_mem (xl := 3294198 * n / 5242880) (xh := ceilDiv (3294199 * n) 5242880) a0
    (by nlinarith) (by
      refine Nat.cast_div_le.trans ?_
      rw [e]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p1' hn) (by norm_num)) (by
      refine le_trans ?_ (div_le_ceilDiv (by norm_num))
      rw [e]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p2' hn) (by norm_num))
  unfold Iv.Mem
  rw [scale_cast]
  exact key

/-- An interval for the sine of the angle `t`, which is between `-π/2` and `π`. -/
def sinPoint (t : ℤ) : Iv :=
  bif intLt t 0 then ⟨-(sinAcute (-t)).hi, -(sinAcute (-t)).lo⟩
  else bif intLe (2 * t) (5 * scale) then sinAcute t else sinAcute (5 * scale - t)

lemma sinPoint_mem {t : ℤ} (h0 : -(5 * scale) ≤ 2 * t) (h : t ≤ 5 * scale) :
    (sinPoint t).Mem (Real.sin (angle t)) := by
  simp only [sinPoint, bif_intLe, bif_intLt]
  split_ifs with h1 h2
  · obtain ⟨a, b⟩ := sinAcute_mem (t := -t) (by omega) (by omega)
    rw [angle_neg, Real.sin_neg] at a b
    constructor <;> push_cast <;> linarith
  · exact sinAcute_mem (by omega) h2
  · have h3 := sinAcute_mem (t := 5 * scale - t) (by omega) (by omega)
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
  bif intLe (2 * A.hi) (5 * scale) then ⟨(sinPoint A.lo).lo, (sinPoint A.hi).hi⟩
  else bif intLe (5 * scale) (2 * A.lo) then ⟨(sinPoint A.hi).lo, (sinPoint A.lo).hi⟩
  else ⟨intMin (sinPoint A.lo).lo (sinPoint A.hi).lo, scale⟩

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
  have pLo := sinPoint_mem h1 (hle.trans h2)
  have pHi := sinPoint_mem (by omega) h2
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
  simp only [Arc.sin, bif_intLe, intMin_eq]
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
