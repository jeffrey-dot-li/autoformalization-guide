/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.IntervalArithmetic
public import AutoformalizationGuide.CaseStudy.PentagonPacking.OuterTriangle
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# A computable lower bound for the area of one triangle on a box

A box (`TriBox`) is given by integers: the centre and the radius for the length `d` of the base, for
the rotations `a` and `c` of the pentagons at its ends, and for the rotation `w` of the outer
pentagon. Lengths and areas are in units of `1/2^20`, and angles in units of `π/(5 · 2^20)`, as in
`IntervalArithmetic.lean`. The function `TriBox.areaLow` computes an integer, and
`TriBox.areaLow_le` says that it is a lower bound for the area of all triangles in the box.

The computation follows `OuterTriangle.lean`.

* The centre of the outer pentagon is on one of 10 lines for `A` and on one of 10 lines for `C`, and
  each of the two distances `support` is one of five cosines. We go through all combinations which
  occur in the box (`TriBox.cases`).
* A function on the box is represented by a linear function and a bound for the error (`Model`). For
  a product of two cosines the error comes from `abs_cos_mul_cos_sub_le`.
* For one combination (`Crossing`) we need three such models: for the coordinates of the centre,
  multiplied by `sin (s + u)`, and for `sin (s + u)` itself. Every condition is the sign of a
  combination of them with integer coefficients.
* If a condition on the triangle fails on the whole box, then the combination does not count
  (`Crossing.excluded`). Otherwise `Crossing.areaLow` is a bound.

A result which is not positive means that there is no bound, and the box has to be divided.
-/

@[expose] public section

namespace PentagonPacking

-- BEGIN COMPUTATION

/-- The absolute value. -/
def intAbs (a : ℤ) : ℤ := bif intLe 0 a then a else -a

/-- The product of two numbers in units of `1/2^20`, rounded down. -/
def mulDown (a b : ℤ) : ℤ := a * b / scale

/-- The product, rounded up. -/
def mulUp (a b : ℤ) : ℤ := -(-(a * b) / scale)

/-! ### Sines and cosines at the centre of a box -/

/-- An approximation of the sine of any angle `t`, and a bound for its error. -/
def sinAt (t : ℤ) : ℤ × ℤ :=
  let r := t % (10 * scale)
  bif intLe r (5 * scale) then
    let I := sinPoint r
    (I.lo, I.hi - I.lo)
  else
    let I := sinPoint (r - 5 * scale)
    (-I.lo, I.hi - I.lo)

/-- An angle in a box: its value `t` at the centre, and the coefficients of the linear form in the
rotations `a`, `c` and `w`, measured from the centre. -/
structure LinAngle where
  t : ℤ
  ga : ℤ
  gc : ℤ
  gw : ℤ

/-- The function `cos (φ + h)`, where `h` is the linear form with the coefficients `ga`, `gc` and
`gw`. The numbers `v` and `w` are approximations of `cos φ` and of the derivative `-sin φ`, with an
error of at most `e`. -/
structure Factor where
  v : ℤ
  w : ℤ
  e : ℤ
  ga : ℤ
  gc : ℤ
  gw : ℤ

/-- The angle `π/2` in units. -/
def quarter : ℤ := 2621440

/-- The sine and the cosine of an angle. The sine is a cosine with another phase. -/
def LinAngle.sinCos (x : LinAngle) : Factor × Factor :=
  let s := sinAt x.t
  let c := sinAt (x.t + quarter)
  let e := intMax s.2 c.2
  (⟨s.1, c.1, e, x.ga, x.gc, x.gw⟩, ⟨c.1, -s.1, e, x.ga, x.gc, x.gw⟩)

/-- The constant `κ`, which is the cosine of `π/5`. -/
def kappaFactor : Factor := (⟨scale, 0, 0, 0⟩ : LinAngle).sinCos.2

/-! ### Linear models -/

/-- The length at the centre, its radius, and the radii of the three angles in radians, all in units
of `1/2^20`. -/
structure Radii where
  d : ℤ
  δ : ℤ
  ra : ℤ
  rc : ℤ
  rw : ℤ

/-- A linear function of the length and the three angles, measured from the centre of the box: the
value `v`, the coefficients `gd`, `ga`, `gc`, `gw`, and a bound `q` for the error. All numbers are
in units of `1/2^20`. -/
structure Model where
  v : ℤ
  gd : ℤ
  ga : ℤ
  gc : ℤ
  gw : ℤ
  q : ℤ

namespace Model

/-- The sum. -/
def add (M N : Model) : Model :=
  ⟨M.v + N.v, M.gd + N.gd, M.ga + N.ga, M.gc + N.gc, M.gw + N.gw, M.q + N.q⟩

/-- The difference. -/
def sub (M N : Model) : Model :=
  ⟨M.v - N.v, M.gd - N.gd, M.ga - N.ga, M.gc - N.gc, M.gw - N.gw, M.q + N.q⟩

/-- The product with an integer. -/
def smul (n : ℤ) (M : Model) : Model :=
  ⟨n * M.v, n * M.gd, n * M.ga, n * M.gc, n * M.gw, intAbs n * M.q⟩

/-- The product of two cosines. The error is that of the linear approximation, and that of the
rounded sines, cosines and products. -/
def ofProd (r : Radii) (F H : Factor) : Model :=
  let x := mulDown F.w H.v
  let y := mulDown F.v H.w
  let plus := intAbs (F.ga + H.ga) * r.ra + intAbs (F.gc + H.gc) * r.rc +
    intAbs (F.gw + H.gw) * r.rw
  let minus := intAbs (F.ga - H.ga) * r.ra + intAbs (F.gc - H.gc) * r.rc +
    intAbs (F.gw - H.gw) * r.rw
  let l := (intAbs F.ga + intAbs H.ga) * r.ra + (intAbs F.gc + intAbs H.gc) * r.rc +
    (intAbs F.gw + intAbs H.gw) * r.rw
  let e := F.e + H.e + mulUp F.e H.e + 1
  ⟨mulDown F.v H.v, 0, x * F.ga + y * H.ga, x * F.gc + y * H.gc, x * F.gw + y * H.gw,
    (plus * plus + minus * minus) / (4 * scale) + 1 + e + mulUp e l⟩

/-- A bound for the linear part. -/
def linear (r : Radii) (M : Model) : ℤ :=
  (intAbs M.gd * r.δ + intAbs M.ga * r.ra + intAbs M.gc * r.rc + intAbs M.gw * r.rw) / scale + 1

/-- The product with the length. -/
def mulLen (r : Radii) (M : Model) : Model :=
  ⟨mulDown r.d M.v, M.v + mulDown r.d M.gd, mulDown r.d M.ga, mulDown r.d M.gc, mulDown r.d M.gw,
    mulUp r.d M.q + mulUp r.δ (M.linear r + M.q) + 5⟩

/-- A lower bound for the function on the box. -/
def low (r : Radii) (M : Model) : ℤ := M.v - M.linear r - M.q

/-- An upper bound for the absolute value of the function on the box. -/
def absHigh (r : Radii) (M : Model) : ℤ := intAbs M.v + M.linear r + M.q

end Model

/-! ### One pair of lines -/

/-- One pair of lines on a box, with one of the five cosines for each `support`. The models `re` and
`im` are for the coordinates of the centre of `B`, multiplied by `sin (s + u)`, and `si` is for
`sin (s + u)`. The models `imLen` and `siLen` are for the products of `im` and `si` with the length.
The number `m` is a lower bound for `sin (s + u)`. -/
structure Crossing where
  r : Radii
  re : Model
  im : Model
  si : Model
  imLen : Model
  siLen : Model
  m : ℤ

/-- The models for a pair of lines, by `crossing_re` and `crossing_im`. The arguments are the sine
and the cosine of `s` and of `u`, and the two cosines for `support`. -/
def Crossing.of (r : Radii) (s u : Factor × Factor) (c₁ c₂ : Factor) (m : ℤ) : Crossing :=
  let P := Model.ofProd r
  let re := (((P u.1 kappaFactor).add (P u.1 c₁)).sub ((P s.1 kappaFactor).add (P s.1 c₂))).add
    ((P u.2 s.1).mulLen r)
  let im := (((P s.2 kappaFactor).add (P s.2 c₂)).add ((P u.2 kappaFactor).add (P u.2 c₁))).sub
    ((P s.2 u.2).mulLen r)
  let si := (P s.1 u.2).add (P s.2 u.1)
  ⟨r, re, im, si, im.mulLen r, si.mulLen r, m⟩

/-- An approximation of the square root, for numbers near `2^41`. Nothing has to be proved about it,
because the result is checked where it is used. -/
def approxSqrt (n : ℤ) : ℤ :=
  let f (x : ℤ) : ℤ := (x + n / x) / 2
  f (f (f (f (f 1800000))))

/-- What we know about the other two edges of the triangle. -/
inductive SideCondition
  /-- The base is a longest edge. This is the condition for an attached triangle. -/
  | attached
  /-- Another edge is at least as long as the base. This is the condition for `T₀` in a
  pseudo-dimer. -/
  | pseudo

namespace Crossing

variable (X : Crossing)

/-- The function `p · z.re + q · z.im`, multiplied by `sin (s + u)`, where `z = b`, or `z = b - d`
if `fromC` is true. -/
def proj (fromC : Bool) (p q : ℤ) : Model :=
  let M := (X.re.smul p).add (X.im.smul q)
  bif fromC then M.sub (X.siLen.smul p) else M

/-- For all triangles in the box, `z` is longer than the base. Here `(p, q)` is the direction of `z`
at the centre of the box, and `n` is at least its length. -/
def longer (fromC : Bool) (p q : ℤ) : Bool :=
  let n := approxSqrt (p * p + q * q) + 1
  intLt 0 n && intLe (p * p + q * q) (n * n) &&
    intLt 0 (((X.proj fromC p q).sub (X.siLen.smul n)).low X.r)

/-- For all triangles in the box, `z` is shorter than the base (`norm_lt_of_pos`). -/
def shorter (fromC : Bool) (p q : ℤ) : Bool :=
  let n := approxSqrt (p * p + q * q) - 1
  let M := X.proj fromC p q
  let t := (X.proj fromC (-q) p).absHigh X.r / X.m + 1
  intLt 0 n && intLe (n * n) (p * p + q * q) &&
    intLe (6 * n * scale) (5 * M.low X.r) &&
    intLt (10 * (t * t) * scale) (24 * n * ((X.siLen.smul n).sub M).low X.r)

/-- No triangle in the box satisfies the conditions with this pair of lines: the side condition
fails, or the foot of the altitude is not on the base. The point `(x, y)` is an approximation of the
centre of `B`. -/
def excluded (S : SideCondition) (x y : ℤ) : Bool :=
  (match S with
    | .attached => X.longer false x y || X.longer true (x - X.r.d) y
    | .pseudo => X.shorter false x y && X.shorter true (x - X.r.d) y) ||
  intLt 0 ((X.re.smul (-1)).low X.r) || intLt 0 ((X.re.sub X.siLen).low X.r)

/-- A lower bound for the area: the area `A` at the centre minus the error, by
`le_area_of_nonneg`. -/
def areaLow (y : ℤ) : ℤ :=
  let A := X.r.d * y / (2 * scale)
  let low := ((X.imLen.smul scale).sub (X.si.smul (2 * A))).low X.r
  bif intLe 0 low then A else A - (-low / (2 * X.m) + 1)

end Crossing

/-! ### A box -/

/-- A box. The numbers with `r` are the radii. -/
structure TriBox where
  d : ℤ
  rd : ℤ
  a : ℤ
  ra : ℤ
  c : ℤ
  rc : ℤ
  w : ℤ
  rw : ℤ

/-- The angle of `n` units in radians, in units of `1/2^20`, rounded up. The number `658840` is
greater than `π/5 · 2^20`. -/
def toRadians (n : ℤ) : ℤ := mulUp n 658840

/-- The representative of an angle modulo `2 n` which is between `-n` and `n`. -/
def centred (n t : ℤ) : ℤ := (t + n) % (2 * n) - n

namespace TriBox

variable (B : TriBox)

/-- The radii in the units of `Model`. -/
def radii : Radii := ⟨B.d, B.rd, toRadians B.ra, toRadians B.rc, toRadians B.rw⟩

/-- An angle is acute somewhere in the box. Its radius is `r`. -/
def maybeAcute (r t : ℤ) : Bool := intLt 0 (t + r) && intLt (t - r) quarter

/-- The angles `s` of the lines for `A`, each with its radius, without those which are nowhere
acute. -/
def linesA : List (LinAngle × ℤ) :=
  [0, 1, 2, 3, 4].flatMap fun k : ℤ ↦
    let s := centred (5 * scale) (B.a + 2 * scale * k + scale)
    let s' := centred (5 * scale) (B.w + 2 * scale * k)
    (bif maybeAcute B.ra s then [(⟨s, 1, 0, 0⟩, B.ra)] else []) ++
      bif maybeAcute B.rw s' then [(⟨s', 0, 0, 1⟩, B.rw)] else []

/-- The angles `u` of the lines for `C`. -/
def linesC : List (LinAngle × ℤ) :=
  [0, 1, 2, 3, 4].flatMap fun k : ℤ ↦
    let u := centred (5 * scale) (5 * scale - (B.c + 2 * scale * k + scale))
    let u' := centred (5 * scale) (5 * scale - (B.w + 2 * scale * k))
    (bif maybeAcute B.rc u then [(⟨u, 0, -1, 0⟩, B.rc)] else []) ++
      bif maybeAcute B.rw u' then [(⟨u', 0, 0, -1⟩, B.rw)] else []

/-- The angles `t + 2πk/5` which are between `-π/5` and `π/5` somewhere in the box. For one of them
the cosine is the value of `support`. There is only one unless the box contains a kink. -/
def branches (r t : ℤ) : List ℤ :=
  let t₀ := centred scale t
  [t₀, t₀ - 2 * scale, t₀ + 2 * scale].filter fun x ↦ intLe (intAbs x) (scale + r)

/-- All pairs of lines and branches which need a computation. The bounds for the sum of the angles
are `0.6` and `π - 0.07`, see `OuterAt.area_ge_of_parallel`. If `m` is too small, then the pair is
`none`, and there is no bound. -/
def cases : List (Option Crossing) :=
  let r := B.radii
  let e₁ := (branches (B.ra + B.rw) (B.w - B.a)).map fun t ↦ (⟨t, -1, 0, 1⟩ : LinAngle).sinCos.2
  let e₂ := (branches (B.rc + B.rw) (B.w - B.c)).map fun t ↦ (⟨t, 0, -1, 1⟩ : LinAngle).sinCos.2
  let C := B.linesC.map fun l ↦ (l.1.t, l.2, l.1.sinCos)
  B.linesA.flatMap fun (s, rs) ↦
    let S := s.sinCos
    C.flatMap fun (u, ru, U) ↦
      let lo := s.t + u - (rs + ru)
      let hi := s.t + u + (rs + ru)
      bif intLe (5 * scale - 116820) lo || intLe hi 1001316 then [] else
        let m := intMin (sinPoint (intMax lo 0)).lo (sinPoint (intMin hi (5 * scale))).lo
        bif intLt m 52429 then [none] else
          e₁.flatMap fun c₁ ↦ e₂.map fun c₂ ↦ some (Crossing.of r S U c₁ c₂ m)

/-- The bound for one element of `cases`, together with the bound `best` for the others. -/
def caseLow (S : SideCondition) (best : ℤ) : Option Crossing → ℤ
  | none => 0
  | some X =>
    let x := X.re.v * scale / X.si.v
    let y := X.im.v * scale / X.si.v
    bif X.excluded S x y then best else intMin best (X.areaLow y)

/-- The bound for all pairs of lines which are not in `cases`: the minimum of `1.38` and
`0.79 d`. -/
def start : ℤ := intMin 1447034 (79 * (B.d - B.rd) / 100)

/-- The lower bound for the area of all triangles in the box, or a number which is not positive. -/
def areaLow (S : SideCondition) : ℤ :=
  B.cases.foldl (fun best X ↦ bif intLe best 0 then best else caseLow S best X) B.start

/-- The halves of the box in the direction `w`. -/
def halves : TriBox × TriBox :=
  let r := (B.rw + 1) / 2
  ({ B with w := B.w - B.rw + r, rw := r }, { B with w := B.w + B.rw - r, rw := r })

/-- The bound after a subdivision in the direction `w`. We stop if the bound is at least `cut`, or
if the radius is at most `least`. If the bound for one half is less than `1`, then the result is
`0`, because then the box is of no use. -/
def sideLow (S : SideCondition) (cut least : ℤ) : ℕ → TriBox → ℤ
  | 0, B => B.areaLow S
  | n + 1, B =>
    let v := B.areaLow S
    bif intLe cut v || intLe B.rw least then v
    else
      let x := sideLow S cut least n B.halves.1
      bif intLt x scale then 0
      else intMin x (sideLow S cut least n B.halves.2)

end TriBox

-- END COMPUTATION

/-! ### What the integers mean -/

/-- The length `D` and the angles `h`, measured from the centre, are within the radii. The radii are
not negative, and they are at most `1`. -/
structure Radii.Mem (r : Radii) (D : ℝ) (h : Fin 3 → ℝ) : Prop where
  len_nonneg : 0 ≤ r.d
  len : |D * scale - r.d| ≤ r.δ
  a : |h 0| * scale ≤ r.ra
  c : |h 1| * scale ≤ r.rc
  w : |h 2| * scale ≤ r.rw
  small : r.δ ≤ scale ∧ r.ra ≤ scale ∧ r.rc ≤ scale ∧ r.rw ≤ scale

/-- The numbers in `F` belong to the phase `φ`. -/
def Factor.Rep (F : Factor) (φ : ℝ) : Prop :=
  |Real.cos φ * scale - F.v| ≤ F.e ∧ |-Real.sin φ * scale - F.w| ≤ F.e

/-- The function which `F` represents. -/
noncomputable def Factor.eval (F : Factor) (φ : ℝ) (h : Fin 3 → ℝ) : ℝ :=
  Real.cos (φ + (F.ga * h 0 + F.gc * h 1 + F.gw * h 2))

/-- The linear function of a model, in units of `1/2^20`. -/
noncomputable def Model.eval (M : Model) (r : Radii) (D : ℝ) (h : Fin 3 → ℝ) : ℝ :=
  M.v + M.gd * (D - r.d / scale) + (M.ga * h 0 + M.gc * h 1 + M.gw * h 2)

/-- The model `M` represents the function which has the value `x` at `(D, h)`. -/
def Model.Rep (M : Model) (r : Radii) (D : ℝ) (h : Fin 3 → ℝ) (x : ℝ) : Prop :=
  |x * scale - M.eval r D h| ≤ M.q

/-- The length and the three angles are in the box. -/
structure TriBox.Mem (B : TriBox) (d a c w : ℝ) : Prop where
  len : |d * scale - B.d| ≤ B.rd
  a : |a - angle B.a| ≤ angle B.ra
  c : |c - angle B.c| ≤ angle B.rc
  w : |w - angle B.w| ≤ angle B.rw

/-- The radii of the box are not too large. The full range of an angle has the radius `π/5`. -/
structure TriBox.Small (B : TriBox) : Prop where
  len_nonneg : 0 ≤ B.d
  len : B.rd ≤ scale
  a : B.ra ≤ scale
  c : B.rc ≤ scale
  w : B.rw ≤ scale

/-- The side condition for a triangle with base `d` and apex `b`. -/
def SideCondition.Holds : SideCondition → ℝ → ℂ → Prop
  | .attached, d, b => ‖b‖ ≤ d ∧ ‖b - d‖ ≤ d
  | .pseudo, d, b => d ≤ ‖b‖ ∨ d ≤ ‖b - d‖

/-! ### Correctness -/

lemma intAbs_eq (a : ℤ) : intAbs a = |a| := by
  rw [intAbs, bif_intLe]
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]

lemma cast_intAbs (a : ℤ) : (intAbs a : ℝ) = |(a : ℝ)| := by rw [intAbs_eq, Int.cast_abs]

/-- The quotient of integers, compared with the quotient of real numbers. -/
lemma ediv_bounds (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℤ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb', div_lt_iff₀ hb']
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',
    by exact_mod_cast Int.lt_ediv_add_one_mul_self a hb⟩

lemma mulDown_bounds (a b : ℤ) :
    (mulDown a b : ℝ) ≤ a * b / scale ∧ (a * b / scale : ℝ) < mulDown a b + 1 := by
  have h := ediv_bounds (a * b) (b := scale) (by decide)
  push_cast at h
  exact h

lemma le_mulUp (a b : ℤ) : (a * b / scale : ℝ) ≤ mulUp a b := by
  have h := (ediv_bounds (-(a * b)) (b := scale) (by decide)).1
  push_cast at h
  rw [mulUp]
  push_cast
  rw [neg_div] at h
  linarith

lemma angle_five_scale : angle (5 * scale) = Real.pi := by
  rw [angle_mul_scale]
  push_cast
  ring

lemma angle_quarter : angle quarter = Real.pi / 2 := by
  rw [angle, scale_cast, quarter]
  push_cast
  ring

lemma sinAt_spec (t : ℤ) : |Real.sin (angle t) * scale - (sinAt t).1| ≤ (sinAt t).2 := by
  have hs : (0 : ℤ) < 10 * scale := by decide
  have h0 := Int.emod_nonneg t hs.ne'
  have h1 := Int.emod_lt_of_pos t hs
  have hsin : Real.sin (angle t) = Real.sin (angle (t % (10 * scale))) := by
    have e : angle t = angle (t % (10 * scale)) + (t / (10 * scale) : ℤ) * (2 * Real.pi) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv t (10 * scale)]
      rw [angle_add, show 10 * scale * (t / (10 * scale)) = (10 * (t / (10 * scale))) * scale by
        ring, angle_mul_scale]
      push_cast
      ring
    rw [e, Real.sin_add_int_mul_two_pi]
  rw [hsin]
  simp only [sinAt, bif_intLe]
  generalize t % (10 * scale) = r at *
  have key {I : Iv} {x : ℝ} (h : I.Mem x) : |x * scale - I.lo| ≤ ((I.hi - I.lo : ℤ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  split_ifs with h
  · exact key (sinPoint_mem (by have := Iv.scale_pos'; omega) h)
  · have hm := sinPoint_mem (t := r - 5 * scale) (by have := Iv.scale_pos'; omega) (by omega)
    rw [angle_sub, angle_five_scale, Real.sin_sub_pi] at hm
    have h2 := key hm
    rw [← abs_neg] at h2
    push_cast at h2 ⊢
    convert h2 using 2
    ring

lemma LinAngle.sinCos_rep (x : LinAngle) :
    x.sinCos.1.Rep (angle x.t - Real.pi / 2) ∧ x.sinCos.2.Rep (angle x.t) := by
  have h1 := sinAt_spec x.t
  have h2 := sinAt_spec (x.t + quarter)
  rw [angle_add, angle_quarter, Real.sin_add_pi_div_two] at h2
  have e1 : ((sinAt x.t).2 : ℝ) ≤ intMax (sinAt x.t).2 (sinAt (x.t + quarter)).2 := by
    rw [intMax_eq]
    exact_mod_cast le_max_left _ _
  have e2 : ((sinAt (x.t + quarter)).2 : ℝ) ≤ intMax (sinAt x.t).2 (sinAt (x.t + quarter)).2 := by
    rw [intMax_eq]
    exact_mod_cast le_max_right _ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.cos_sub_pi_div_two]
    exact h1.trans e1
  · rw [Real.sin_sub_pi_div_two, neg_neg]
    exact h2.trans e2
  · exact h2.trans e2
  · rw [← abs_neg]
    refine le_trans (le_of_eq ?_) (h1.trans e1)
    simp only [LinAngle.sinCos]
    push_cast
    congr 1
    ring

section Model

variable {r : Radii} {D : ℝ} {h : Fin 3 → ℝ} {M N : Model} {x y : ℝ}

lemma Model.Rep.add (hM : M.Rep r D h x) (hN : N.Rep r D h y) : (M.add N).Rep r D h (x + y) := by
  have h1 := abs_le.1 hM
  have h2 := abs_le.1 hN
  simp only [Model.Rep, Model.eval, Model.add] at *
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma Model.Rep.sub (hM : M.Rep r D h x) (hN : N.Rep r D h y) : (M.sub N).Rep r D h (x - y) := by
  have h1 := abs_le.1 hM
  have h2 := abs_le.1 hN
  simp only [Model.Rep, Model.eval, Model.sub] at *
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma Model.Rep.smul (n : ℤ) (hM : M.Rep r D h x) : (M.smul n).Rep r D h (n * x) := by
  have h1 := mul_le_mul_of_nonneg_left hM (abs_nonneg (n : ℝ))
  rw [← abs_mul] at h1
  simp only [Model.Rep, Model.eval, Model.smul] at *
  push_cast [cast_intAbs]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ring

lemma Radii.Mem.len' (hr : r.Mem D h) : |D - r.d / scale| ≤ r.δ / scale := by
  rw [le_div_iff₀ scale_pos, ← abs_of_pos scale_pos, ← abs_mul, abs_of_pos scale_pos]
  convert hr.len using 2
  field_simp [scale_pos.ne']

/-- A linear form in the three angles, bounded with the radii. -/
lemma Radii.Mem.abs_form_le (hr : r.Mem D h) (x y z : ℝ) :
    |x * h 0 + y * h 1 + z * h 2| * scale ≤ |x| * r.ra + |y| * r.rc + |z| * r.rw := by
  have h1 := mul_le_mul_of_nonneg_left hr.a (abs_nonneg x)
  have h2 := mul_le_mul_of_nonneg_left hr.c (abs_nonneg y)
  have h3 := mul_le_mul_of_nonneg_left hr.w (abs_nonneg z)
  have h4 : |x * h 0 + y * h 1 + z * h 2| ≤ |x| * |h 0| + |y| * |h 1| + |z| * |h 2| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul]
    exact abs_add_three _ _ _
  have h5 := mul_le_mul_of_nonneg_right h4 scale_pos.le
  linarith

lemma Radii.Mem.abs_le_one (hr : r.Mem D h) (i : Fin 3) : |h i| ≤ 1 := by
  have h1 : |h i| * scale ≤ 1 * scale := by
    have hs := hr.small
    rw [one_mul]
    fin_cases i
    · exact hr.a.trans (by exact_mod_cast hs.2.1)
    · exact hr.c.trans (by exact_mod_cast hs.2.2.1)
    · exact hr.w.trans (by exact_mod_cast hs.2.2.2)
  exact le_of_mul_le_mul_right h1 scale_pos

/-- The linear part of a model is at most `Model.linear`. -/
lemma Model.abs_linear_le (hr : r.Mem D h) (M : Model) :
    |M.gd * (D - r.d / scale) + (M.ga * h 0 + M.gc * h 1 + M.gw * h 2)| ≤ M.linear r := by
  have h1 := mul_le_mul_of_nonneg_left hr.len (abs_nonneg (M.gd : ℝ))
  have h2 := hr.abs_form_le M.ga M.gc M.gw
  have h3 := (ediv_bounds (intAbs M.gd * r.δ + intAbs M.ga * r.ra + intAbs M.gc * r.rc +
    intAbs M.gw * r.rw) (b := scale) (by decide)).2
  rw [Model.linear]
  push_cast [cast_intAbs] at h3 ⊢
  refine le_trans ?_ h3.le
  rw [le_div_iff₀ scale_pos]
  have e : |M.gd * (D - r.d / scale)| * scale = |(M.gd : ℝ)| * |D * scale - r.d| := by
    rw [abs_mul, mul_assoc]
    congr 1
    nth_rw 2 [← abs_of_pos scale_pos]
    rw [← abs_mul]
    congr 1
    field_simp [scale_pos.ne']
  have h4 := mul_le_mul_of_nonneg_right (abs_add_le (M.gd * (D - r.d / scale))
    (M.ga * h 0 + M.gc * h 1 + M.gw * h 2)) scale_pos.le
  linarith

lemma Model.Rep.low_le (hr : r.Mem D h) (hM : M.Rep r D h x) : (M.low r : ℝ) ≤ x * scale := by
  have h1 := abs_le.1 (M.abs_linear_le hr)
  have h2 := abs_le.1 hM
  simp only [Model.eval, Model.low] at *
  push_cast
  linarith

lemma Model.Rep.le_absHigh (hr : r.Mem D h) (hM : M.Rep r D h x) :
    |x| * scale ≤ M.absHigh r := by
  have h1 := abs_le.1 (M.abs_linear_le hr)
  have h2 := abs_le.1 hM
  simp only [Model.eval, Model.absHigh] at *
  push_cast [cast_intAbs]
  have e : |x| * scale = |x * scale| := by rw [abs_mul, abs_of_pos scale_pos]
  rw [e, abs_le]
  constructor <;> linarith [neg_abs_le (M.v : ℝ), le_abs_self (M.v : ℝ)]

/-- The error of rounding a coefficient, multiplied by a number which is at most `1`. -/
lemma abs_mulDown_sub_mul_le (a b : ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |(a * b / scale - mulDown a b) * t| ≤ 1 := by
  have h1 := mulDown_bounds a b
  have h2 : |(a * b / scale - mulDown a b : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg t) h2).trans ht

lemma Model.Rep.mulLen (hr : r.Mem D h) (hM : M.Rep r D h x) :
    (M.mulLen r).Rep r D h (D * x) := by
  have hL := M.abs_linear_le hr
  have hd := hr.len'
  have hs := scale_pos
  have hd1 : |D - r.d / scale| ≤ 1 :=
    hd.trans ((div_le_one hs).2 (by exact_mod_cast hr.small.1))
  have hd0 : (0 : ℝ) ≤ r.d / scale := div_nonneg (by exact_mod_cast hr.len_nonneg) hs.le
  have r0 := abs_mulDown_sub_mul_le r.d M.v (t := 1) (by simp)
  have r1 := abs_mulDown_sub_mul_le r.d M.gd hd1
  have r2 := abs_mulDown_sub_mul_le r.d M.ga (hr.abs_le_one 0)
  have r3 := abs_mulDown_sub_mul_le r.d M.gc (hr.abs_le_one 1)
  have r4 := abs_mulDown_sub_mul_le r.d M.gw (hr.abs_le_one 2)
  have u1 := le_mulUp r.d M.q
  have u2 := le_mulUp r.δ (M.linear r + M.q)
  simp only [Model.Rep, Model.eval, Model.mulLen] at *
  push_cast at u2 ⊢
  set t := D - r.d / scale
  set L := M.gd * t + (M.ga * h 0 + M.gc * h 1 + M.gw * h 2) with hLdef
  set e := x * scale - (M.v + M.gd * t + (M.ga * h 0 + M.gc * h 1 + M.gw * h 2)) with he
  have b1 : |r.d / scale * e| ≤ mulUp r.d M.q := by
    rw [abs_mul, abs_of_nonneg hd0]
    refine (mul_le_mul_of_nonneg_left hM hd0).trans (le_trans (le_of_eq ?_) u1)
    ring
  have b2 : |t * (L + e)| ≤ mulUp r.δ (M.linear r + M.q) := by
    rw [abs_mul]
    refine (mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hL hM)) (abs_nonneg _)
      ((abs_nonneg _).trans hd)).trans (le_trans (le_of_eq ?_) u2)
    ring
  have hD : D = r.d / scale + t := by simp only [t]; ring
  have hx : x * scale = M.v + L + e := by rw [he, hLdef]; ring
  have e1 : D * x * scale - (mulDown r.d M.v + (M.v + mulDown r.d M.gd) * t +
      (mulDown r.d M.ga * h 0 + mulDown r.d M.gc * h 1 + mulDown r.d M.gw * h 2)) =
      (r.d * M.v / scale - mulDown r.d M.v) * 1 + (r.d * M.gd / scale - mulDown r.d M.gd) * t +
      (r.d * M.ga / scale - mulDown r.d M.ga) * h 0 +
      (r.d * M.gc / scale - mulDown r.d M.gc) * h 1 +
      (r.d * M.gw / scale - mulDown r.d M.gw) * h 2 + r.d / scale * e + t * (L + e) := by
    rw [mul_assoc, hx]
    nth_rw 1 [hD]
    rw [hLdef]
    ring
  rw [e1]
  rw [abs_le] at *
  constructor <;> linarith

/-- The product of two approximate numbers. -/
lemma abs_mul_sub_mulDown_le {p q : ℝ} {v w e f : ℤ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (h1 : |p * scale - v| ≤ e) (h2 : |q * scale - w| ≤ f) :
    |p * q * scale - mulDown v w| ≤ ((e + f + mulUp e f + 1 : ℤ) : ℝ) := by
  have h3 := mulDown_bounds v w
  have h4 := le_mulUp e f
  have hs := scale_pos
  have a1 : |p * (q * scale - w)| ≤ f := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans h2
  have a2 : |q * (p * scale - v)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans h1
  have a3 : |(p * scale - v) * (q * scale - w) / scale| ≤ mulUp e f := by
    rw [abs_div, abs_of_pos hs, abs_mul]
    refine le_trans ?_ h4
    gcongr
    exact (abs_nonneg _).trans h1
  have e1 : p * q * scale - v * w / scale = p * (q * scale - w) + q * (p * scale - v) -
      (p * scale - v) * (q * scale - w) / scale := by
    field_simp
    ring
  push_cast
  rw [abs_le] at *
  constructor <;> linarith

/-- The product of two cosines, by `abs_cos_mul_cos_sub_le`. -/
theorem Model.ofProd_rep (hr : r.Mem D h) {F H : Factor} {φ ψ : ℝ} (hF : F.Rep φ) (hH : H.Rep ψ) :
    (Model.ofProd r F H).Rep r D h (F.eval φ h * H.eval ψ h) := by
  have hs := scale_pos
  have c0 := abs_mul_sub_mulDown_le (Real.abs_cos_le_one φ) (Real.abs_cos_le_one ψ) hF.1 hH.1
  have c1 := abs_mul_sub_mulDown_le (by rw [abs_neg]; exact Real.abs_sin_le_one φ)
    (Real.abs_cos_le_one ψ) hF.2 hH.1
  have c2 := abs_mul_sub_mulDown_le (Real.abs_cos_le_one φ)
    (by rw [abs_neg]; exact Real.abs_sin_le_one ψ) hF.1 hH.2
  set e : ℤ := F.e + H.e + mulUp F.e H.e + 1 with he
  have he0 : (0 : ℝ) ≤ e := (abs_nonneg _).trans c0
  set X : ℝ := F.ga * h 0 + F.gc * h 1 + F.gw * h 2 with hX
  set Y : ℝ := H.ga * h 0 + H.gc * h 1 + H.gw * h 2 with hY
  have k := abs_cos_mul_cos_sub_le φ ψ X Y
  have p1 := hr.abs_form_le (F.ga + H.ga) (F.gc + H.gc) (F.gw + H.gw)
  have p2 := hr.abs_form_le (F.ga - H.ga) (F.gc - H.gc) (F.gw - H.gw)
  have p3 := hr.abs_form_le F.ga F.gc F.gw
  have p4 := hr.abs_form_le H.ga H.gc H.gw
  rw [show (F.ga + H.ga : ℝ) * h 0 + (F.gc + H.gc) * h 1 + (F.gw + H.gw) * h 2 = X + Y by
    rw [hX, hY]; ring] at p1
  rw [show (F.ga - H.ga : ℝ) * h 0 + (F.gc - H.gc) * h 1 + (F.gw - H.gw) * h 2 = X - Y by
    rw [hX, hY]; ring] at p2
  rw [← hX] at p3
  rw [← hY] at p4
  -- the integers in the definition
  set plus : ℤ := intAbs (F.ga + H.ga) * r.ra + intAbs (F.gc + H.gc) * r.rc +
    intAbs (F.gw + H.gw) * r.rw with hplus
  set minus : ℤ := intAbs (F.ga - H.ga) * r.ra + intAbs (F.gc - H.gc) * r.rc +
    intAbs (F.gw - H.gw) * r.rw with hminus
  set l : ℤ := (intAbs F.ga + intAbs H.ga) * r.ra + (intAbs F.gc + intAbs H.gc) * r.rc +
    (intAbs F.gw + intAbs H.gw) * r.rw with hl
  have q1 : |X + Y| * scale ≤ plus := by rw [hplus]; push_cast [cast_intAbs]; exact p1
  have q2 : |X - Y| * scale ≤ minus := by rw [hminus]; push_cast [cast_intAbs]; exact p2
  have q3 : (|X| + |Y|) * scale ≤ l := by rw [hl]; push_cast [cast_intAbs]; linarith
  have q4 : ((X + Y) ^ 2 + (X - Y) ^ 2) / 4 * scale ≤
      ((plus * plus + minus * minus) / (4 * scale) : ℤ) + 1 := by
    have g := (ediv_bounds (plus * plus + minus * minus) (b := 4 * scale) (by decide)).2
    refine le_trans ?_ g.le
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have g1 := mul_self_le_mul_self (by positivity) q1
    have g2 := mul_self_le_mul_self (by positivity) q2
    have g3 : |X + Y| * |X + Y| = (X + Y) ^ 2 := by rw [abs_mul_abs_self, sq]
    have g4 : |X - Y| * |X - Y| = (X - Y) ^ 2 := by rw [abs_mul_abs_self, sq]
    calc _ = (|X + Y| * scale) * (|X + Y| * scale) + (|X - Y| * scale) * (|X - Y| * scale) := by
          rw [mul_mul_mul_comm |X + Y|, g3, mul_mul_mul_comm |X - Y|, g4]; ring
      _ ≤ _ := add_le_add g1 g2
  have q5 : e * (|X| + |Y|) ≤ mulUp e l := by
    refine le_trans ?_ (le_mulUp e l)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).2 q3) he0
  have t1 : |(-Real.sin φ * Real.cos ψ * scale - mulDown F.w H.v) * X| ≤ e * |X| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right c1 (abs_nonneg X)
  have t2 : |(Real.cos φ * -Real.sin ψ * scale - mulDown F.v H.w) * Y| ≤ e * |Y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right c2 (abs_nonneg Y)
  have t3 := mul_le_mul_of_nonneg_right k hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs] at t3
  change |Real.cos (φ + X) * Real.cos (ψ + Y) * scale -
    (mulDown F.v H.v + ((0 : ℤ) : ℝ) * (D - r.d / scale) +
      (((mulDown F.w H.v * F.ga + mulDown F.v H.w * H.ga : ℤ) : ℝ) * h 0 +
        ((mulDown F.w H.v * F.gc + mulDown F.v H.w * H.gc : ℤ) : ℝ) * h 1 +
        ((mulDown F.w H.v * F.gw + mulDown F.v H.w * H.gw : ℤ) : ℝ) * h 2))| ≤
    (((plus * plus + minus * minus) / (4 * scale) + 1 + e + mulUp e l : ℤ) : ℝ)
  have e2 : Real.cos (φ + X) * Real.cos (ψ + Y) * scale -
    (mulDown F.v H.v + ((0 : ℤ) : ℝ) * (D - r.d / scale) +
      (((mulDown F.w H.v * F.ga + mulDown F.v H.w * H.ga : ℤ) : ℝ) * h 0 +
        ((mulDown F.w H.v * F.gc + mulDown F.v H.w * H.gc : ℤ) : ℝ) * h 1 +
        ((mulDown F.w H.v * F.gw + mulDown F.v H.w * H.gw : ℤ) : ℝ) * h 2)) =
      (Real.cos (φ + X) * Real.cos (ψ + Y) - (Real.cos φ * Real.cos ψ -
        (Real.sin φ * Real.cos ψ * X + Real.cos φ * Real.sin ψ * Y))) * scale +
      (Real.cos φ * Real.cos ψ * scale - mulDown F.v H.v) +
      (-Real.sin φ * Real.cos ψ * scale - mulDown F.w H.v) * X +
      (Real.cos φ * -Real.sin ψ * scale - mulDown F.v H.w) * Y := by
    push_cast
    rw [hX, hY]
    ring
  rw [e2, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_one]
  rw [abs_le] at c0 t1 t2 t3 ⊢
  constructor <;> linarith

end Model

/-- What the models of a pair of lines represent: the numbers of `crossing_re` and `crossing_im`,
where `r₁` and `r₂` are the distances of the two lines. -/
structure Crossing.Rep (X : Crossing) (D : ℝ) (h : Fin 3 → ℝ) (s u r₁ r₂ : ℝ) : Prop where
  mem : X.r.Mem D h
  re : X.re.Rep X.r D h (r₁ * Real.sin u - r₂ * Real.sin s + D * Real.cos u * Real.sin s)
  im : X.im.Rep X.r D h (Real.cos s * (r₂ - D * Real.cos u) + Real.cos u * r₁)
  si : X.si.Rep X.r D h (Real.sin (s + u))
  imLen : X.imLen.Rep X.r D h (D * (Real.cos s * (r₂ - D * Real.cos u) + Real.cos u * r₁))
  siLen : X.siLen.Rep X.r D h (D * Real.sin (s + u))
  m_pos : 0 < X.m
  m_le : X.m ≤ Real.sin (s + u) * scale

section Crossing

variable {X : Crossing} {D s u r₁ r₂ : ℝ} {h : Fin 3 → ℝ} {b : ℂ}

lemma Crossing.Rep.sin_pos (hX : X.Rep D h s u r₁ r₂) : 0 < Real.sin (s + u) := by
  have h1 : (0 : ℝ) < X.m := by exact_mod_cast hX.m_pos
  exact pos_of_mul_pos_left (h1.trans_le hX.m_le) scale_pos.le

lemma Crossing.Rep.re_rep (hX : X.Rep D h s u r₁ r₂)
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) :
    X.re.Rep X.r D h (b.re * Real.sin (s + u)) := by
  rw [crossing_re h₁ h₂]
  exact hX.re

lemma Crossing.Rep.im_rep (hX : X.Rep D h s u r₁ r₂)
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) :
    X.im.Rep X.r D h (b.im * Real.sin (s + u)) := by
  rw [crossing_im h₁ h₂]
  exact hX.im

/-- The model `proj` is for `p · z.re + q · z.im`, multiplied by `sin (s + u)`. -/
lemma Crossing.Rep.proj_rep (hX : X.Rep D h s u r₁ r₂)
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) (fromC : Bool) (p q : ℤ) :
    (X.proj fromC p q).Rep X.r D h
      ((p * (b - if fromC then (D : ℂ) else 0).re + q * (b - if fromC then (D : ℂ) else 0).im) *
        Real.sin (s + u)) := by
  have h3 := ((hX.re_rep h₁ h₂).smul p).add ((hX.im_rep h₁ h₂).smul q)
  cases fromC with
  | false =>
    simp only [Crossing.proj, Bool.cond_false, Bool.false_eq_true, ite_false, sub_zero]
    convert h3 using 1
    ring
  | true =>
    simp only [Crossing.proj, Bool.cond_true, ite_true, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    convert h3.sub (hX.siLen.smul p) using 1
    ring

lemma sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma Crossing.Rep.lt_of_longer (hX : X.Rep D h s u r₁ r₂) {fromC : Bool} {p q : ℤ}
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) (H : X.longer fromC p q = true) :
    D < ‖b - if fromC then (D : ℂ) else 0‖ := by
  simp only [Crossing.longer, Bool.and_eq_true, intLt_iff, intLe_iff] at H
  obtain ⟨⟨hn, hpq⟩, hl⟩ := H
  generalize approxSqrt (p * p + q * q) + 1 = n at *
  have h3 := ((hX.proj_rep h₁ h₂ fromC p q).sub (hX.siLen.smul n)).low_le hX.mem
  have hm := hX.sin_pos
  generalize b - (if fromC then (D : ℂ) else 0) = z at *
  have h4 : 0 < (p * z.re + q * z.im - n * D) * (Real.sin (s + u) * scale) := by
    have : (0 : ℝ) < ((X.proj fromC p q).sub (X.siLen.smul n)).low X.r := by exact_mod_cast hl
    linarith
  have h5 := pos_of_mul_pos_left h4 (mul_pos hm scale_pos).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpq' : (p * p + q * q : ℝ) ≤ n * n := by exact_mod_cast hpq
  have h6 : p * z.re + q * z.im ≤ n * ‖z‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_norm_eq]
    have h7 := mul_le_mul_of_nonneg_right hpq' (by positivity : 0 ≤ z.re ^ 2 + z.im ^ 2)
    linarith [sq_nonneg (p * z.im - q * z.re)]
  exact lt_of_mul_lt_mul_left (by linarith) hn'.le

lemma Crossing.Rep.lt_of_shorter (hX : X.Rep D h s u r₁ r₂) {fromC : Bool} {p q : ℤ}
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) (H : X.shorter fromC p q = true) :
    ‖b - if fromC then (D : ℂ) else 0‖ < D := by
  simp only [Crossing.shorter, Bool.and_eq_true, intLt_iff, intLe_iff] at H
  obtain ⟨⟨⟨hn, hpq⟩, hl⟩, ht⟩ := H
  generalize approxSqrt (p * p + q * q) - 1 = n at *
  have hP := hX.proj_rep h₁ h₂ fromC p q
  have h3 := hP.low_le hX.mem
  have h4 := ((hX.siLen.smul n).sub hP).low_le hX.mem
  have h5 := (hX.proj_rep h₁ h₂ fromC (-q) p).le_absHigh hX.mem
  have hm := hX.sin_pos
  have hm1 := Real.sin_le_one (s + u)
  have hq := (ediv_bounds ((X.proj fromC (-q) p).absHigh X.r) hX.m_pos).2
  have hmX : (0 : ℝ) < X.m := by exact_mod_cast hX.m_pos
  have hle := hX.m_le
  have hs := scale_pos
  generalize (X.proj fromC (-q) p).absHigh X.r = B at *
  generalize B / X.m = t₀ at *
  generalize ((X.siLen.smul n).sub (X.proj fromC p q)).low X.r = L at *
  generalize (X.proj fromC p q).low X.r = K at *
  generalize b - (if fromC then (D : ℂ) else 0) = z at *
  generalize Real.sin (s + u) = m at *
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpq' : (n * n : ℝ) ≤ p * p + q * q := by exact_mod_cast hpq
  have hl' : (6 * n * scale : ℝ) ≤ 5 * K := by exact_mod_cast hl
  have ht' : (10 * ((t₀ + 1) * (t₀ + 1)) * scale : ℝ) < 24 * n * L := by exact_mod_cast ht
  push_cast at h5
  set α : ℝ := p * z.re + q * z.im
  set β : ℝ := -q * z.re + p * z.im
  -- the component in the direction of `(p, q)`
  have a1 : 1.2 * n ≤ α * m := by
    refine le_of_mul_le_mul_right ?_ hs
    linarith
  have a2 : 0 < α := pos_of_mul_pos_left (by linarith) hm.le
  have a3 : 1.2 * n ≤ α := a1.trans (mul_le_of_le_one_right a2.le hm1)
  -- the component orthogonal to it
  have b1 : |β| ≤ t₀ + 1 := by
    refine le_trans ?_ hq.le
    rw [le_div_iff₀ hmX]
    calc |β| * X.m ≤ |β| * (m * scale) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |β * m| * scale := by rw [abs_mul, abs_of_pos hm]; ring
      _ ≤ B := h5
  have b2 : β ^ 2 ≤ (t₀ + 1) * (t₀ + 1) := by
    rw [← sq_abs, sq]
    exact mul_self_le_mul_self (abs_nonneg _) b1
  have c1 : β ^ 2 < 2.4 * n * ((n * D - α) * m) := by
    refine lt_of_mul_lt_mul_right ?_ hs.le
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 24 * n)
    have := mul_le_mul_of_nonneg_right b2 hs.le
    linarith
  have c2 : 0 < n * D - α := by
    have : 0 < (n * D - α) * m := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg β) c1)
      (by positivity)
    exact pos_of_mul_pos_left this hm.le
  have c3 : β ^ 2 < 2 * α * (n * D - α) := by
    refine c1.trans_le ?_
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 2.4 * n * (n * D - α))
    have := mul_le_mul_of_nonneg_right a3 c2.le
    linarith
  have hD : 0 < n * D := by linarith
  have d1 : (n * ‖z‖) ^ 2 < (n * D) ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right hpq' (by positivity : 0 ≤ z.re ^ 2 + z.im ^ 2)
    have h8 : α ^ 2 + β ^ 2 = (p * p + q * q) * (z.re ^ 2 + z.im ^ 2) := by
      simp only [α, β]; ring
    rw [mul_pow, sq_norm_eq]
    have := sq_nonneg (n * D - α)
    linarith
  exact lt_of_mul_lt_mul_left (lt_of_pow_lt_pow_left₀ 2 hD.le d1) hn'.le

/-- An excluded pair of lines does not occur. -/
theorem Crossing.Rep.not_excluded (hX : X.Rep D h s u r₁ r₂) {S : SideCondition} {x y : ℤ}
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) (h0 : 0 ≤ b.re) (hD : b.re ≤ D)
    (hS : S.Holds D b) : X.excluded S x y = false := by
  have hm := hX.sin_pos
  have hre := hX.re_rep h₁ h₂
  have k1 : intLt 0 ((X.re.smul (-1)).low X.r) = false := by
    rw [← Bool.not_eq_true, intLt_iff, not_lt]
    have := (hre.smul (-1)).low_le hX.mem
    have h3 : ((-1 : ℤ) : ℝ) * (b.re * Real.sin (s + u)) * scale ≤ 0 := by
      have := mul_nonneg (mul_nonneg h0 hm.le) scale_pos.le
      push_cast
      linarith
    exact_mod_cast this.trans h3
  have k2 : intLt 0 ((X.re.sub X.siLen).low X.r) = false := by
    rw [← Bool.not_eq_true, intLt_iff, not_lt]
    have := (hre.sub hX.siLen).low_le hX.mem
    have h3 : (b.re * Real.sin (s + u) - D * Real.sin (s + u)) * scale ≤ 0 := by
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 hD) hm.le) scale_pos.le
      linarith
    exact_mod_cast this.trans h3
  unfold Crossing.excluded
  rw [k1, k2, Bool.or_false, Bool.or_false, ← Bool.not_eq_true]
  cases S with
  | attached =>
    rw [Bool.or_eq_true]
    rintro (h | h)
    · exact absurd (hX.lt_of_longer h₁ h₂ h) (not_lt.2 (by simpa using hS.1))
    · exact absurd (hX.lt_of_longer h₁ h₂ h) (not_lt.2 (by simpa using hS.2))
  | pseudo =>
    rw [Bool.and_eq_true]
    rintro ⟨h, h'⟩
    have g := hX.lt_of_shorter h₁ h₂ h
    have g' := hX.lt_of_shorter h₁ h₂ h'
    simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero] at g g'
    rcases hS with h3 | h3 <;> linarith

theorem Crossing.Rep.areaLow_le (hX : X.Rep D h s u r₁ r₂) {y : ℤ}
    (h₁ : Real.cos s * b.re + Real.sin s * b.im = r₁)
    (h₂ : Real.cos u * (D - b.re) + Real.sin u * b.im = r₂) :
    (X.areaLow y : ℝ) ≤ D * b.im / 2 * scale := by
  have hm := hX.sin_pos
  have him := hX.im_rep h₁ h₂
  have hL : X.imLen.Rep X.r D h (D * (b.im * Real.sin (s + u))) := by
    rw [crossing_im h₁ h₂]
    exact hX.imLen
  simp only [Crossing.areaLow, bif_intLe]
  generalize X.r.d * y / (2 * scale) = A
  have key := ((hL.smul scale).sub (hX.si.smul (2 * A))).low_le hX.mem
  generalize ((X.imLen.smul scale).sub (X.si.smul (2 * A))).low X.r = low at *
  have e : ((scale : ℝ) * (D * (b.im * Real.sin (s + u))) - (2 * A : ℤ) * Real.sin (s + u)) *
      scale = 2 * (D * b.im / 2 * scale - A) * (Real.sin (s + u) * scale) := by
    push_cast
    ring
  rw [e] at key
  generalize D * b.im / 2 * (scale : ℝ) = T at *
  have hms : 0 < Real.sin (s + u) * scale := mul_pos hm scale_pos
  split_ifs with hlow
  · have h1 : (0 : ℝ) ≤ low := by exact_mod_cast hlow
    by_contra h2
    have := mul_pos (sub_pos.2 (not_le.1 h2)) hms
    linarith
  · have hq : (0 : ℤ) < 2 * X.m := by have := hX.m_pos; omega
    have h1 : (low : ℝ) < 0 := by exact_mod_cast not_le.1 hlow
    have h2 := (ediv_bounds (-low) hq).2
    have hq' : (0 : ℝ) < (2 * X.m : ℤ) := by exact_mod_cast hq
    have h3 : (0 : ℝ) < (-low : ℤ) / (2 * X.m : ℤ) :=
      div_pos (by push_cast; linarith) hq'
    push_cast at h2 h3 hq' ⊢
    by_cases h4 : (A : ℝ) ≤ T
    · linarith
    · have h5 : (A - T : ℝ) ≤ -low / (2 * X.m) := by
        rw [le_div_iff₀ hq']
        have := mul_le_mul_of_nonneg_left hX.m_le (sub_nonneg.2 (not_le.1 h4).le)
        linarith
      linarith

end Crossing

/-! ### All pairs of lines -/

/-- The angle of a line, for the deviations `h` from the centre of the box. -/
noncomputable def LinAngle.val (x : LinAngle) (h : Fin 3 → ℝ) : ℝ :=
  angle x.t + (x.ga * h 0 + x.gc * h 1 + x.gw * h 2)

lemma LinAngle.eval_sin (x : LinAngle) (h : Fin 3 → ℝ) :
    x.sinCos.1.eval (angle x.t - Real.pi / 2) h = Real.sin (x.val h) := by
  rw [← Real.cos_sub_pi_div_two]
  simp only [Factor.eval, LinAngle.sinCos, LinAngle.val]
  congr 1
  ring

lemma LinAngle.eval_cos (x : LinAngle) (h : Fin 3 → ℝ) :
    x.sinCos.2.eval (angle x.t) h = Real.cos (x.val h) := rfl

/-- The models of a pair of lines represent the right numbers. -/
lemma Crossing.of_rep {r : Radii} {D : ℝ} {h : Fin 3 → ℝ} (hr : r.Mem D h)
    (s u t₁ t₂ : LinAngle) {m : ℤ} (hm : 0 < m)
    (hm' : m ≤ Real.sin (s.val h + u.val h) * scale) :
    (Crossing.of r s.sinCos u.sinCos t₁.sinCos.2 t₂.sinCos.2 m).Rep D h (s.val h) (u.val h)
      (kappa + Real.cos (t₁.val h)) (kappa + Real.cos (t₂.val h)) := by
  have hs := s.sinCos_rep
  have hu := u.sinCos_rep
  have h₁ := t₁.sinCos_rep.2
  have h₂ := t₂.sinCos_rep.2
  have hk := (⟨scale, 0, 0, 0⟩ : LinAngle).sinCos_rep.2
  have ek : (⟨scale, 0, 0, 0⟩ : LinAngle).sinCos.2.eval (angle scale) h = kappa := by
    rw [LinAngle.eval_cos ⟨scale, 0, 0, 0⟩ h, LinAngle.val, kappa]
    have e := angle_mul_scale 1
    rw [one_mul, Int.cast_one, one_mul] at e
    simp [e]
  have hre := (((Model.ofProd_rep hr hu.1 hk).add (Model.ofProd_rep hr hu.1 h₁)).sub
    ((Model.ofProd_rep hr hs.1 hk).add (Model.ofProd_rep hr hs.1 h₂))).add
      ((Model.ofProd_rep hr hu.2 hs.1).mulLen hr)
  have him := (((Model.ofProd_rep hr hs.2 hk).add (Model.ofProd_rep hr hs.2 h₂)).add
    ((Model.ofProd_rep hr hu.2 hk).add (Model.ofProd_rep hr hu.2 h₁))).sub
      ((Model.ofProd_rep hr hs.2 hu.2).mulLen hr)
  have hsi := (Model.ofProd_rep hr hs.1 hu.2).add (Model.ofProd_rep hr hs.2 hu.1)
  simp only [ek, LinAngle.eval_sin, LinAngle.eval_cos] at hre him hsi
  rw [← Real.sin_add] at hsi
  have him' := him.mulLen hr
  have e : Real.cos (s.val h) * kappa + Real.cos (s.val h) * Real.cos (t₂.val h) +
      (Real.cos (u.val h) * kappa + Real.cos (u.val h) * Real.cos (t₁.val h)) -
      D * (Real.cos (s.val h) * Real.cos (u.val h)) =
      Real.cos (s.val h) * (kappa + Real.cos (t₂.val h) - D * Real.cos (u.val h)) +
        Real.cos (u.val h) * (kappa + Real.cos (t₁.val h)) := by ring
  have e' : Real.sin (u.val h) * kappa + Real.sin (u.val h) * Real.cos (t₁.val h) -
      (Real.sin (s.val h) * kappa + Real.sin (s.val h) * Real.cos (t₂.val h)) +
      D * (Real.cos (u.val h) * Real.sin (s.val h)) =
      (kappa + Real.cos (t₁.val h)) * Real.sin (u.val h) -
        (kappa + Real.cos (t₂.val h)) * Real.sin (s.val h) +
        D * Real.cos (u.val h) * Real.sin (s.val h) := by ring
  rw [e] at him him'
  rw [e'] at hre
  exact ⟨hr, hre, him, hsi, him', hsi.mulLen hr, hm, hm'⟩

/-- The representative `centred n t` differs from `t` by a multiple of `2 n`. -/
lemma centred_spec {n : ℤ} (hn : 0 < n) (t : ℤ) :
    -n ≤ centred n t ∧ centred n t < n ∧ ∃ q : ℤ, t = centred n t + 2 * n * q := by
  have h0 := Int.emod_nonneg (t + n) (b := 2 * n) (by omega)
  have h1 := Int.emod_lt_of_pos (t + n) (b := 2 * n) (by omega)
  have h2 := Int.emod_add_mul_ediv (t + n) (2 * n)
  unfold centred
  exact ⟨by omega, by omega, (t + n) / (2 * n), by linarith⟩

/-- The angles of `t` and of `centred (5 * scale) t` are equal modulo `2π`. -/
lemma exists_angle_centred (t : ℤ) :
    ∃ q : ℤ, angle t = angle (centred (5 * scale) t) + q * (2 * Real.pi) := by
  obtain ⟨-, -, q, hq⟩ := centred_spec (n := 5 * scale) (by decide) t
  refine ⟨q, ?_⟩
  conv_lhs => rw [hq]
  rw [angle_add, show 2 * (5 * scale) * q = (10 * q) * scale by ring, angle_mul_scale]
  push_cast
  ring

lemma angle_lt_angle {s t : ℤ} : angle s < angle t ↔ s < t := by
  rw [← not_le, angle_le_angle, not_le]

lemma angle_zero : angle 0 = 0 := by simp [angle]

/-- An angle of a line between `0` and `π/2` passes the test `maybeAcute`. -/
lemma maybeAcute_of_mem {t r : ℤ} {φ : ℝ} (hr : r ≤ scale) (h1 : -(5 * scale) ≤ t)
    (h2 : t < 5 * scale) (hφ : |φ - angle t| ≤ angle r) (hs : 0 < Real.sin φ)
    (hc : 0 < Real.cos φ) :
    TriBox.maybeAcute r t = true ∧ 0 < φ ∧ φ < Real.pi / 2 := by
  have hp := Real.pi_pos
  have a1 := angle_le_angle.2 h1
  have a2 := angle_lt_angle.2 h2
  have a3 := angle_le_angle.2 hr
  have e := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e
  rw [angle_neg, angle_five_scale] at a1
  rw [angle_five_scale] at a2
  rw [abs_le] at hφ
  have b1 : 0 < φ := by
    by_contra hn
    rw [not_lt] at hn
    by_cases h : -Real.pi ≤ φ
    · exact absurd hs (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn h))
    · refine absurd hc (not_lt.2 ?_)
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have b2 : φ < Real.pi / 2 := by
    by_contra hn
    rw [not_lt] at hn
    exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith)))
  refine ⟨?_, b1, b2⟩
  rw [TriBox.maybeAcute, Bool.and_eq_true, intLt_iff, intLt_iff, ← angle_lt_angle,
    ← angle_lt_angle, angle_add, angle_sub, angle_zero, angle_quarter]
  constructor <;> linarith

/-- The value of `support` is the cosine of an angle between `-π/5` and `π/5`. -/
lemma exists_support_eq_cos (θ : ℝ) :
    ∃ m : ℤ, support θ = Real.cos (θ + 2 * Real.pi / 5 * m) ∧
      |θ + 2 * Real.pi / 5 * m| ≤ Real.pi / 5 := by
  have hp := Real.pi_pos
  obtain ⟨k, hk⟩ := exists_support_eq θ
  set y := θ + 2 * Real.pi * (k : ℕ) / 5 with hy
  -- reduce the angle modulo `2π`
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos y (-Real.pi)
  rw [zsmul_eq_mul] at hn1 hn2
  have hc : Real.cos (y - n * (2 * Real.pi)) = Real.cos y := Real.cos_sub_int_mul_two_pi y n
  have e : θ + 2 * Real.pi / 5 * ((k : ℕ) - 5 * n : ℤ) = y - n * (2 * Real.pi) := by
    rw [hy]
    push_cast
    ring
  refine ⟨(k : ℕ) - 5 * n, ?_, ?_⟩
  · rw [e, hc, hk]
  · rw [e]
    by_contra h
    rw [not_le] at h
    have h1 := kappa_le_support θ
    rw [hk, ← hc, ← Real.cos_abs, kappa] at h1
    refine absurd h1 (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ h))
    rw [abs_le]
    constructor <;> linarith

/-- The list `branches` contains an angle whose cosine is the value of `support`. -/
lemma exists_branch {t r : ℤ} (hr : r ≤ 2 * scale) {θ δ : ℝ} (hθ : θ = angle t + δ)
    (hδ : |δ| ≤ angle r) :
    ∃ x ∈ TriBox.branches r t, support θ = Real.cos (angle x + δ) := by
  have hs := Iv.scale_pos'
  have e1 := angle_mul_scale 1
  rw [one_mul, Int.cast_one, one_mul] at e1
  obtain ⟨c1, c2, q, hq⟩ := centred_spec hs t
  obtain ⟨m, hm, hm'⟩ := exists_support_eq_cos θ
  set t₀ := centred scale t with ht₀
  have key : θ + 2 * Real.pi / 5 * m = angle (t₀ + 2 * scale * (q + m)) + δ := by
    rw [hθ]
    conv_lhs => rw [hq]
    rw [show 2 * scale * (q + m) = 2 * scale * q + (2 * m) * scale by ring, ← add_assoc,
      angle_add _ ((2 * m) * scale), angle_mul_scale]
    push_cast
    ring
  rw [key] at hm hm'
  generalize q + m = j at *
  have hj : |t₀ + 2 * scale * j| ≤ scale + r := by
    rw [abs_le, ← angle_le_angle, ← angle_le_angle, angle_neg, angle_add scale r, e1]
    rw [abs_le] at hm' hδ
    constructor <;> linarith
  have mem {x : ℤ} (hx : x = t₀ ∨ x = t₀ - 2 * scale ∨ x = t₀ + 2 * scale)
      (h : |x| ≤ scale + r) : x ∈ TriBox.branches r t := by
    simp only [TriBox.branches, List.mem_filter, intLe_iff, intAbs_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨hx, h⟩
  have hj' := abs_le.1 hj
  have j1 : -2 < j := by by_contra hn; nlinarith
  have j2 : j ≤ 2 := by by_contra hn; nlinarith
  by_cases j3 : j = 2
  · -- The angle is `3π/5`, and `-π/5` has the same cosine as `π/5`.
    subst j3
    have ht : t₀ = -scale := by omega
    refine ⟨t₀ + 2 * scale, mem (by omega) (by rw [abs_le]; omega), ?_⟩
    have h3 : δ = -(2 * (Real.pi / 5)) := by
      have h4 := angle_le_angle.2 hr
      rw [ht, show -scale + 2 * scale * 2 = 3 * scale by ring, angle_mul_scale] at hm'
      rw [angle_mul_scale] at h4
      push_cast at h4 hm'
      rw [abs_le] at hm' hδ
      linarith
    rw [hm, ht, h3, show -scale + 2 * scale * 2 = 3 * scale by ring,
      show -scale + 2 * scale = 1 * scale by ring, angle_mul_scale, angle_mul_scale,
      ← Real.cos_neg]
    congr 1
    push_cast
    ring
  · refine ⟨t₀ + 2 * scale * j, mem ?_ hj, hm⟩
    have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl | rfl
    · right; left; ring
    · left; ring
    · right; right; ring

/-- A lower bound for the sine between two angles, by concavity. -/
lemma sinPoint_min_le {lo hi : ℤ} {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) (hl : angle lo ≤ φ)
    (hh : φ ≤ angle hi) :
    (intMin (sinPoint (intMax lo 0)).lo (sinPoint (intMin hi (5 * scale))).lo : ℝ) ≤
      Real.sin φ * scale := by
  have hs := Iv.scale_pos'
  rw [intMin_eq, intMin_eq, intMax_eq]
  have hhi : 0 ≤ hi := by rw [← angle_le_angle, angle_zero]; exact h0.trans hh
  have hlo : lo ≤ 5 * scale := by rw [← angle_le_angle, angle_five_scale]; exact hl.trans h1
  have m1 : angle (max lo 0) ≤ φ := by
    rcases max_choice lo 0 with e | e <;> rw [e]
    · exact hl
    · rwa [angle_zero]
  have m2 : φ ≤ angle (min hi (5 * scale)) := by
    rcases min_choice hi (5 * scale) with e | e <;> rw [e]
    · exact hh
    · rwa [angle_five_scale]
  have s1 := (sinPoint_mem (t := max lo 0) (by omega) (by omega)).1
  have s2 := (sinPoint_mem (t := min hi (5 * scale)) (by omega) (by omega)).1
  have n1 : 0 ≤ angle (max lo 0) := by
    rw [← angle_zero]; exact angle_le_angle.2 (le_max_right _ _)
  have n2 : angle (min hi (5 * scale)) ≤ Real.pi := by
    rw [← angle_five_scale]; exact angle_le_angle.2 (min_le_right _ _)
  have key := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    ⟨n1, m1.trans h1⟩ ⟨h0.trans m2, n2⟩ ⟨m1, m2⟩
  have key' := mul_le_mul_of_nonneg_right key scale_pos.le
  rw [min_mul_of_nonneg _ _ scale_pos.le] at key'
  push_cast
  exact (min_le_min s1 s2).trans key'

namespace TriBox

variable {B : TriBox} {d a c w : ℝ} {b : ℂ}

lemma Mem.start_le_of_not_acute (_ : B.Mem d a c w) (h : 1.38 ≤ d * b.im / 2) :
    (B.start : ℝ) ≤ d * b.im / 2 * scale := by
  have h1 : (B.start : ℝ) ≤ 1447034 := by
    rw [start, intMin_eq]
    exact_mod_cast min_le_left _ _
  rw [scale_cast]
  linarith

lemma Mem.start_le_of_parallel (hB : B.Mem d a c w) (h : 0.79 * d ≤ d * b.im / 2) :
    (B.start : ℝ) ≤ d * b.im / 2 * scale := by
  have h1 : (B.start : ℝ) ≤ (79 * (B.d - B.rd) / 100 : ℤ) := by
    rw [start, intMin_eq]
    exact_mod_cast min_le_right _ _
  have h2 := (ediv_bounds (79 * (B.d - B.rd)) (b := 100) (by norm_num)).1
  have h3 := (abs_le.1 hB.len).1
  have h4 := mul_le_mul_of_nonneg_right h scale_pos.le
  push_cast at h2
  linarith

/-- The conversion of an angle to radians. -/
lemma mul_scale_le_toRadians {n : ℤ} {t : ℝ} (h : |t| ≤ angle n) :
    |t| * scale ≤ toRadians n := by
  have h0 : (0 : ℝ) ≤ n := by
    have := (abs_nonneg t).trans h
    rw [← angle_zero, angle_le_angle] at this
    exact_mod_cast this
  have hp := Iv.mem_pi.2
  simp only [Iv.pi] at hp
  refine le_trans ?_ (le_mulUp n 658840)
  refine (mul_le_mul_of_nonneg_right h scale_pos.le).trans ?_
  rw [angle, scale_cast] at *
  push_cast at hp ⊢
  have := mul_le_mul_of_nonneg_left hp h0
  linarith

lemma toRadians_le {n : ℤ} (h : n ≤ scale) : toRadians n ≤ scale := by
  have h' : n ≤ 1048576 := h
  change -(-(n * 658840) / 1048576) ≤ 1048576
  omega

lemma Mem.radii_mem (hB : B.Mem d a c w) (hs : B.Small) :
    B.radii.Mem d ![a - angle B.a, c - angle B.c, w - angle B.w] where
  len_nonneg := hs.len_nonneg
  len := hB.len
  a := mul_scale_le_toRadians hB.a
  c := mul_scale_le_toRadians hB.c
  w := mul_scale_le_toRadians hB.w
  small := ⟨hs.len, toRadians_le hs.a, toRadians_le hs.c, toRadians_le hs.w⟩

/-- Reduction of one angle modulo `2π`. The angle `φ` of a line is `angle t` plus a deviation. -/
lemma exists_reduced {t r : ℤ} (hr : r ≤ scale) {φ δ : ℝ} (hφ : φ = angle t + δ)
    (hδ : |δ| ≤ angle r) (hs : 0 < Real.sin φ) (hc : 0 < Real.cos φ) :
    maybeAcute r (centred (5 * scale) t) = true ∧
      Real.sin (angle (centred (5 * scale) t) + δ) = Real.sin φ ∧
      Real.cos (angle (centred (5 * scale) t) + δ) = Real.cos φ ∧
      0 < angle (centred (5 * scale) t) + δ ∧ angle (centred (5 * scale) t) + δ < Real.pi / 2 := by
  obtain ⟨c1, c2, -⟩ := centred_spec (n := 5 * scale) (by decide) t
  obtain ⟨q, hq⟩ := exists_angle_centred t
  have e : φ = angle (centred (5 * scale) t) + δ + q * (2 * Real.pi) := by rw [hφ, hq]; ring
  have e1 : Real.sin (angle (centred (5 * scale) t) + δ) = Real.sin φ := by
    rw [e, Real.sin_add_int_mul_two_pi]
  have e2 : Real.cos (angle (centred (5 * scale) t) + δ) = Real.cos φ := by
    rw [e, Real.cos_add_int_mul_two_pi]
  obtain ⟨h1, h2, h3⟩ := maybeAcute_of_mem hr c1 c2 (φ := angle (centred (5 * scale) t) + δ)
    (by rwa [add_sub_cancel_left]) (e1 ▸ hs) (e2 ▸ hc)
  exact ⟨h1, e1, e2, h2, h3⟩

lemma mem_five (k : Fin 5) : ((k : ℕ) : ℤ) ∈ [(0 : ℤ), 1, 2, 3, 4] := by
  fin_cases k <;> simp

lemma Mem.exists_mem_linesA (hB : B.Mem d a c w) (hs : B.Small) {h : Fin 3 → ℝ} {o : Bool}
    {k : Fin 5} (h0 : h 0 = a - angle B.a) (h2 : h 2 = w - angle B.w)
    (p1 : 0 < Real.sin (lineAngle o k a w)) (p2 : 0 < Real.cos (lineAngle o k a w)) :
    ∃ x r, (x, r) ∈ B.linesA ∧ Real.sin (x.val h) = Real.sin (lineAngle o k a w) ∧
      Real.cos (x.val h) = Real.cos (lineAngle o k a w) ∧ 0 < x.val h ∧ x.val h < Real.pi / 2 ∧
      |x.val h - angle x.t| ≤ angle r := by
  cases o with
  | true =>
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_reduced (t := B.a + 2 * scale * ((k : ℕ) : ℤ) + scale)
      (δ := h 0) hs.a (by
        rw [lineAngle_true, h0, show B.a + 2 * scale * ((k : ℕ) : ℤ) + scale =
          B.a + (2 * ((k : ℕ) : ℤ) + 1) * scale by ring, angle_add, angle_mul_scale]
        push_cast
        ring) (h0 ▸ hB.a) p1 p2
    have e : (⟨centred (5 * scale) (B.a + 2 * scale * ((k : ℕ) : ℤ) + scale), 1, 0, 0⟩ :
        LinAngle).val h = angle (centred (5 * scale) (B.a + 2 * scale * ((k : ℕ) : ℤ) + scale)) +
        h 0 := by simp [LinAngle.val]
    refine ⟨⟨centred (5 * scale) (B.a + 2 * scale * ((k : ℕ) : ℤ) + scale), 1, 0, 0⟩, B.ra,
      List.mem_flatMap.2 ⟨_, mem_five k, List.mem_append_left _ ?_⟩, ?_⟩
    · rw [g]
      exact List.mem_singleton.2 rfl
    · rw [e]
      exact ⟨g1, g2, g3, g4, by rw [add_sub_cancel_left, h0]; exact hB.a⟩
  | false =>
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_reduced (t := B.w + 2 * scale * ((k : ℕ) : ℤ))
      (δ := h 2) hs.w (by
        rw [lineAngle_false, h2, show B.w + 2 * scale * ((k : ℕ) : ℤ) =
          B.w + (2 * ((k : ℕ) : ℤ)) * scale by ring, angle_add, angle_mul_scale]
        push_cast
        ring) (h2 ▸ hB.w) p1 p2
    have e : (⟨centred (5 * scale) (B.w + 2 * scale * ((k : ℕ) : ℤ)), 0, 0, 1⟩ :
        LinAngle).val h = angle (centred (5 * scale) (B.w + 2 * scale * ((k : ℕ) : ℤ))) +
        h 2 := by simp [LinAngle.val]
    refine ⟨⟨centred (5 * scale) (B.w + 2 * scale * ((k : ℕ) : ℤ)), 0, 0, 1⟩, B.rw,
      List.mem_flatMap.2 ⟨_, mem_five k, List.mem_append_right _ ?_⟩, ?_⟩
    · rw [g]
      exact List.mem_singleton.2 rfl
    · rw [e]
      exact ⟨g1, g2, g3, g4, by rw [add_sub_cancel_left, h2]; exact hB.w⟩

lemma Mem.exists_mem_linesC (hB : B.Mem d a c w) (hs : B.Small) {h : Fin 3 → ℝ} {o : Bool}
    {k : Fin 5} (h1 : h 1 = c - angle B.c) (h2 : h 2 = w - angle B.w)
    (p1 : 0 < Real.sin (Real.pi - lineAngle o k c w))
    (p2 : 0 < Real.cos (Real.pi - lineAngle o k c w)) :
    ∃ x r, (x, r) ∈ B.linesC ∧ Real.sin (x.val h) = Real.sin (Real.pi - lineAngle o k c w) ∧
      Real.cos (x.val h) = Real.cos (Real.pi - lineAngle o k c w) ∧ 0 < x.val h ∧
      x.val h < Real.pi / 2 ∧ |x.val h - angle x.t| ≤ angle r := by
  cases o with
  | true =>
    have hr : |-h 1| ≤ angle B.rc := by rw [abs_neg, h1]; exact hB.c
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_reduced
      (t := 5 * scale - (B.c + 2 * scale * ((k : ℕ) : ℤ) + scale)) (δ := -h 1) hs.c (by
        rw [lineAngle_true, h1, show B.c + 2 * scale * ((k : ℕ) : ℤ) + scale =
          B.c + (2 * ((k : ℕ) : ℤ) + 1) * scale by ring, angle_sub, angle_five_scale, angle_add,
          angle_mul_scale]
        push_cast
        ring) hr p1 p2
    have e : (⟨centred (5 * scale) (5 * scale - (B.c + 2 * scale * ((k : ℕ) : ℤ) + scale)),
        0, -1, 0⟩ : LinAngle).val h = angle (centred (5 * scale)
        (5 * scale - (B.c + 2 * scale * ((k : ℕ) : ℤ) + scale))) + -h 1 := by
      simp [LinAngle.val]
    refine ⟨⟨centred (5 * scale) (5 * scale - (B.c + 2 * scale * ((k : ℕ) : ℤ) + scale)),
      0, -1, 0⟩, B.rc, List.mem_flatMap.2 ⟨_, mem_five k, List.mem_append_left _ ?_⟩, ?_⟩
    · rw [g]
      exact List.mem_singleton.2 rfl
    · rw [e]
      exact ⟨g1, g2, g3, g4, by rw [add_sub_cancel_left]; exact hr⟩
  | false =>
    have hr : |-h 2| ≤ angle B.rw := by rw [abs_neg, h2]; exact hB.w
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_reduced
      (t := 5 * scale - (B.w + 2 * scale * ((k : ℕ) : ℤ))) (δ := -h 2) hs.w (by
        rw [lineAngle_false, h2, show B.w + 2 * scale * ((k : ℕ) : ℤ) =
          B.w + (2 * ((k : ℕ) : ℤ)) * scale by ring, angle_sub, angle_five_scale, angle_add,
          angle_mul_scale]
        push_cast
        ring) hr p1 p2
    have e : (⟨centred (5 * scale) (5 * scale - (B.w + 2 * scale * ((k : ℕ) : ℤ))),
        0, 0, -1⟩ : LinAngle).val h = angle (centred (5 * scale)
        (5 * scale - (B.w + 2 * scale * ((k : ℕ) : ℤ)))) + -h 2 := by
      simp [LinAngle.val]
    refine ⟨⟨centred (5 * scale) (5 * scale - (B.w + 2 * scale * ((k : ℕ) : ℤ))), 0, 0, -1⟩,
      B.rw, List.mem_flatMap.2 ⟨_, mem_five k, List.mem_append_right _ ?_⟩, ?_⟩
    · rw [g]
      exact List.mem_singleton.2 rfl
    · rw [e]
      exact ⟨g1, g2, g3, g4, by rw [add_sub_cancel_left]; exact hr⟩

end TriBox

/-- The list `cases` is complete: every triangle in the box has one of the pairs of lines in the
list, or its area is at least `start`, or the list contains `none`. -/
theorem TriBox.exists_case {B : TriBox} {d a c w : ℝ} {b : ℂ} (hB : B.Mem d a c w) (hs : B.Small)
    (hd : 1.72 ≤ d) (hd' : d ≤ 2.1) (h : OuterAt d a c w b) :
    (B.start : ℝ) ≤ d * b.im / 2 * scale ∨ none ∈ B.cases ∨
      ∃ X, some X ∈ B.cases ∧ ∃ (h : Fin 3 → ℝ) (s u r₁ r₂ : ℝ), X.Rep d h s u r₁ r₂ ∧
        Real.cos s * b.re + Real.sin s * b.im = r₁ ∧
        Real.cos u * (d - b.re) + Real.sin u * b.im = r₂ ∧ 0 ≤ Real.cos s ∧ 0 ≤ Real.cos u := by
  obtain ⟨o, o', k, k', s, u, hsl, hul, h₁, h₂⟩ := h.exists_lines
  by_cases hac : Real.sin s ≤ 0 ∨ Real.cos s ≤ 0 ∨ Real.sin u ≤ 0 ∨ Real.cos u ≤ 0
  · exact .inl (hB.start_le_of_not_acute (h.area_ge_of_not_acute hd hd' h₁ h₂ hac))
  simp only [not_or, not_le] at hac
  obtain ⟨p1, p2, p3, p4⟩ := hac
  set h' : Fin 3 → ℝ := ![a - angle B.a, c - angle B.c, w - angle B.w] with hh'
  obtain ⟨x, rx, hx, sx, cx, x0, x1, xr⟩ := hB.exists_mem_linesA hs (h := h') (o := o) (k := k)
    rfl rfl (hsl ▸ p1) (hsl ▸ p2)
  obtain ⟨y, ry, hy, sy, cy, y0, y1, yr⟩ := hB.exists_mem_linesC hs (h := h') (o := o') (k := k')
    rfl rfl (hul ▸ p3) (hul ▸ p4)
  rw [← hsl] at sx cx
  rw [← hul] at sy cy
  rw [← sx, ← cx] at h₁
  rw [← sy, ← cy] at h₂
  rw [abs_le] at xr yr
  have l1 : angle (x.t + y.t - (rx + ry)) ≤ x.val h' + y.val h' := by
    rw [angle_sub, angle_add, angle_add]; linarith
  have l2 : x.val h' + y.val h' ≤ angle (x.t + y.t + (rx + ry)) := by
    rw [angle_add, angle_add, angle_add]; linarith
  -- lines with a small angle between them
  by_cases hpar : 5 * scale - 116820 ≤ x.t + y.t - (rx + ry) ∨ x.t + y.t + (rx + ry) ≤ 1001316
  · refine .inl (hB.start_le_of_parallel ?_)
    refine h.area_ge_of_parallel hd hd' h₁ h₂ ⟨x0.le, x1.le⟩ ⟨y0.le, y1.le⟩ ?_
    have hp := Iv.mem_pi.2
    rw [scale_cast] at hp
    simp only [Iv.pi] at hp
    push_cast at hp
    rcases hpar with g | g
    · right
      refine le_trans ?_ ((angle_le_angle.2 g).trans l1)
      rw [angle_sub, angle_five_scale, angle, scale_cast]
      push_cast
      linarith
    · left
      refine l2.trans ((angle_le_angle.2 g).trans ?_)
      rw [angle, scale_cast]
      push_cast
      linarith
  rw [not_or, not_le, not_le] at hpar
  set m := intMin (sinPoint (intMax (x.t + y.t - (rx + ry)) 0)).lo
    (sinPoint (intMin (x.t + y.t + (rx + ry)) (5 * scale))).lo with hm
  have hmle : m ≤ Real.sin (x.val h' + y.val h') * scale :=
    sinPoint_min_le (by linarith) (by linarith) l1 l2
  -- the two values of `support`
  obtain ⟨t₁, ht₁, e₁⟩ := exists_branch (t := B.w - B.a) (r := B.ra + B.rw)
    (by have := hs.a; have := hs.w; omega) (θ := w - a) (δ := h' 2 - h' 0)
    (by simp only [hh', angle_sub, Matrix.cons_val]; ring) (by
      simp only [hh', angle_add, Matrix.cons_val]
      have := hB.a; have := hB.w
      rw [abs_le] at *
      constructor <;> linarith)
  obtain ⟨t₂, ht₂, e₂⟩ := exists_branch (t := B.w - B.c) (r := B.rc + B.rw)
    (by have := hs.c; have := hs.w; omega) (θ := w - c) (δ := h' 2 - h' 1)
    (by simp only [hh', angle_sub, Matrix.cons_val]; ring) (by
      simp only [hh', angle_add, Matrix.cons_val]
      have := hB.c; have := hB.w
      rw [abs_le] at *
      constructor <;> linarith)
  have v₁ : support (w - a) = Real.cos ((⟨t₁, -1, 0, 1⟩ : LinAngle).val h') := by
    rw [e₁, LinAngle.val]
    congr 1
    push_cast
    ring
  have v₂ : support (w - c) = Real.cos ((⟨t₂, 0, -1, 1⟩ : LinAngle).val h') := by
    rw [e₂, LinAngle.val]
    congr 1
    push_cast
    ring
  have hpar' : (intLe (5 * scale - 116820) (x.t + y.t - (rx + ry)) ||
      intLe (x.t + y.t + (rx + ry)) 1001316) = false := by
    rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, intLe_iff, intLe_iff,
      not_le, not_le]
    exact hpar
  have hC : (y.t, ry, y.sinCos) ∈ B.linesC.map fun l ↦ (l.1.t, l.2, l.1.sinCos) :=
    List.mem_map.2 ⟨(y, ry), hy, rfl⟩
  right
  by_cases hsmall : m < 52429
  · left
    unfold TriBox.cases
    refine List.mem_flatMap.2 ⟨(x, rx), hx, List.mem_flatMap.2 ⟨_, hC, ?_⟩⟩
    dsimp only
    rw [hpar', ← hm, intLt_iff.2 hsmall]
    exact List.mem_singleton.2 rfl
  · right
    have hsmall' : intLt m 52429 = false := by
      rw [← Bool.not_eq_true, intLt_iff]
      exact hsmall
    refine ⟨_, ?_, h', x.val h', y.val h', _, _,
      Crossing.of_rep (r := B.radii) (hB.radii_mem hs) x y ⟨t₁, -1, 0, 1⟩ ⟨t₂, 0, -1, 1⟩
        (by omega) hmle, ?_, ?_, ?_, ?_⟩
    · unfold TriBox.cases
      refine List.mem_flatMap.2 ⟨(x, rx), hx, List.mem_flatMap.2 ⟨_, hC, ?_⟩⟩
      dsimp only
      rw [hpar', ← hm, hsmall']
      exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨t₁, ht₁, rfl⟩,
        List.mem_map.2 ⟨_, List.mem_map.2 ⟨t₂, ht₂, rfl⟩, rfl⟩⟩
    · rw [h₁, v₁]
    · rw [h₂, v₂]
    · exact cx ▸ p2.le
    · exact cy ▸ p4.le

/-- A step which never increases the value, and which gives at most `T` for one element of the
list. -/
lemma foldl_le_of_mem {γ : Type*} {f : ℤ → γ → ℤ} {T : ℝ} (hf : ∀ v x, f v x ≤ v) :
    ∀ {L : List γ} {v : ℤ}, ((v : ℝ) ≤ T ∨ ∃ x ∈ L, ∀ v, (f v x : ℝ) ≤ T) →
      ((L.foldl f v : ℤ) : ℝ) ≤ T
  | [], v, h => by simpa using h
  | y :: L, v, h => by
    rw [List.foldl_cons]
    refine foldl_le_of_mem hf ?_
    rcases h with h | ⟨x, hx, h⟩
    · exact .inl (le_trans (by exact_mod_cast hf v y) h)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl (h v)
      · exact .inr ⟨x, hx, h⟩

/-- The main theorem of this file. -/
theorem TriBox.areaLow_le {B : TriBox} {S : SideCondition} {d a c w : ℝ} {b : ℂ}
    (hB : B.Mem d a c w) (hs : B.Small) (hd : 1.72 ≤ d) (hd' : d ≤ 2.1) (h : OuterAt d a c w b)
    (hS : S.Holds d b) : (B.areaLow S : ℝ) ≤ d * b.im / 2 * scale := by
  have hT : 0 ≤ d * b.im / 2 * scale :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) h.im_pos.le) (by norm_num)) scale_pos.le
  unfold TriBox.areaLow
  refine foldl_le_of_mem (fun v X ↦ ?_) ?_
  · rw [bif_intLe]
    split_ifs with hv
    · exact le_rfl
    · cases X with
      | none => exact (not_le.1 hv).le
      | some X =>
        simp only [caseLow, intMin_eq, cond_eq_ite]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
  · rcases TriBox.exists_case hB hs hd hd' h with h1 | h1 |
      ⟨X, hX, h', s, u, r₁, r₂, hr, h₁, h₂, -, -⟩
    · exact .inl h1
    · refine .inr ⟨none, h1, fun v ↦ ?_⟩
      rw [bif_intLe]
      split_ifs with hv
      · exact le_trans (by exact_mod_cast hv) hT
      · simpa [caseLow] using hT
    · refine .inr ⟨some X, hX, fun v ↦ ?_⟩
      rw [bif_intLe]
      split_ifs with hv
      · exact le_trans (by exact_mod_cast hv) hT
      · simp only [caseLow, intMin_eq]
        rw [hr.not_excluded h₁ h₂ h.re_nonneg h.re_le hS, Bool.cond_false]
        exact le_trans (by exact_mod_cast min_le_right _ _) (hr.areaLow_le h₁ h₂)

/-- Every angle in a box is in one of the two halves. -/
lemma TriBox.Mem.halves {B : TriBox} {d a c w : ℝ} (hB : B.Mem d a c w) :
    B.halves.1.Mem d a c w ∨ B.halves.2.Mem d a c w := by
  have h := abs_le.1 hB.w
  have e : angle B.rw ≤ angle (2 * ((B.rw + 1) / 2)) := angle_le_angle.2 (by omega)
  rw [two_mul_angle] at e
  rcases le_total w (angle B.w) with h1 | h1
  · refine .inl ⟨hB.len, hB.a, hB.c, ?_⟩
    simp only [TriBox.halves, angle_add, angle_sub]
    rw [abs_le]
    constructor <;> linarith
  · refine .inr ⟨hB.len, hB.a, hB.c, ?_⟩
    simp only [TriBox.halves, angle_add, angle_sub]
    rw [abs_le]
    constructor <;> linarith

lemma TriBox.Small.halves {B : TriBox} (hs : B.Small) : B.halves.1.Small ∧ B.halves.2.Small := by
  have h : (B.rw + 1) / 2 ≤ scale := by
    have := hs.w
    have : scale = 1048576 := rfl
    omega
  exact ⟨⟨hs.len_nonneg, hs.len, hs.a, hs.c, h⟩, ⟨hs.len_nonneg, hs.len, hs.a, hs.c, h⟩⟩

/-- The same after a subdivision. -/
theorem TriBox.sideLow_le {S : SideCondition} {cut least : ℤ} {n : ℕ} {B : TriBox} {d a c w : ℝ}
    {b : ℂ} (hB : B.Mem d a c w) (hs : B.Small) (hd : 1.72 ≤ d) (hd' : d ≤ 2.1)
    (h : OuterAt d a c w b) (hS : S.Holds d b) :
    (B.sideLow S cut least n : ℝ) ≤ d * b.im / 2 * scale := by
  have hT : 0 ≤ d * b.im / 2 * scale :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) h.im_pos.le) (by norm_num)) scale_pos.le
  induction n generalizing B with
  | zero => exact TriBox.areaLow_le hB hs hd hd' h hS
  | succ n ih =>
    simp only [TriBox.sideLow, cond_eq_ite, intMin_eq]
    split_ifs
    · exact TriBox.areaLow_le hB hs hd hd' h hS
    · simpa using hT
    · rcases hB.halves with h1 | h1
      · exact le_trans (by exact_mod_cast min_le_left _ _) (ih h1 hs.halves.1)
      · exact le_trans (by exact_mod_cast min_le_right _ _) (ih h1 hs.halves.2)

end PentagonPacking
