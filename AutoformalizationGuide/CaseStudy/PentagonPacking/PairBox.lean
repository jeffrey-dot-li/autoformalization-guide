/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeBox

/-!
# The searches for `pseudo_shared`, `pseudo_egressive` and `not_large`: definitions

This file has only the functions on integers which Lean computes with, as `HingeBox.lean` does for
`pseudo_area3`. `PairSearch.lean` explains the method. A change of this file repeats the long
computations, and a change of the proofs does not.
-/

@[expose] public section

namespace PentagonPacking

-- BEGIN COMPUTATION

/-- An inequality for a triangle `T₁` which is attached to `T₀`. It says that
`T₁.area + T₀.area ≥ target / 2^20`, under conditions on `T₀`. Lengths are in units of `1 / 2^20`.
-/
structure PairGoal where
  /-- The shared edge is at least `low`. -/
  low : ℤ
  /-- No edge of `T₀` is longer than `high`. -/
  high : ℤ
  /-- The length of the second edge is between `e - re` and `e + re`. -/
  e : ℤ
  re : ℤ
  /-- The second edge is at least as long as the shared one. -/
  ordered : Bool
  /-- The angle is not large along the second edge. -/
  notLarge : Bool
  target : ℤ

namespace PairGoal

/-- Lemma 5.1: a pseudo-dimer whose shared edge is at least `1.8`. As the second edge we take one
which is at least as long, and it is at most `2.1`. The bound `3` for the third edge is no
restriction. The number `2706092` is `2 a_crit`, rounded up. -/
def pseudoShared : PairGoal := ⟨1887436, 3 * scale, 2044723, 157287, true, false, 2706092⟩

/-- Lemma 5.2: a pseudo-dimer for which all edges of `T₀` are at most `1.8`. -/
def pseudoEgressive : PairGoal := ⟨0, 1887437, 1845494, 41944, true, false, 2706092⟩

/-- The calculation `large`: the second edge is between `1.8` and `2.1`, and the angle is not large
along it. The number `2714481` is `2 a_crit + ε_M`, rounded up. -/
def notLargeAngle : PairGoal := ⟨0, 3 * scale, 2044723, 157287, false, true, 2714481⟩

/-- The box for all states of the second edge. -/
def second (G : PairGoal) : EdgeBox := ⟨G.e, G.re, scale, scale, scale, scale⟩

end PairGoal

/-- The angle along the edge is large for all states in the box. The difference of the two rotations
is between `-2π/5` and `2π/5`, and the angle is large if it is in `(0, π/5)` or `(-2π/5, -π/5)`. -/
def EdgeBox.surelyLarge (B : EdgeBox) : Bool :=
  let x := B.a - B.c
  let r := B.ra + B.rc
  (intLt 0 (x - r) && intLt (x + r) scale) ||
    (intLt (-2 * scale) (x - r) && intLt (x + r) (-scale))

namespace PairGoal

variable (G : PairGoal) (B : HingeBox)

/-- No triangle `T₀` belongs to the states in the box: the angle at the hinge is not between `0` and
`π/2`, a condition of `G` fails, the angle at `C` or `D` is obtuse, the third edge is shorter than
`2κ` or longer than `G.high`, or two pentagons overlap. Compare `HingeBox.excluded`. -/
def excluded : Bool :=
  bif intLe (B.angle + B.radius) 0 || intLt quarter (B.angle - B.radius) then true else
    let lo := intMax 0 (B.angle - B.radius)
    let hi := intMin quarter (B.angle + B.radius)
    let cl := (sinPoint (quarter - hi)).lo
    let ch := (sinPoint (quarter - lo)).hi
    let d₀ := B.U.d - B.U.rd
    let d₁ := B.U.d + B.U.rd
    let e₀ := B.V.d - B.V.rd
    let e₁ := B.V.d + B.V.rd
    let g := intMax (e₁ - d₀) (d₁ - e₀)
    intLt d₁ G.low || intLt G.high d₀ || (G.ordered && intLt e₁ d₀) ||
      intLt (d₁ * scale) (e₀ * cl) || intLt (e₁ * scale) (d₀ * cl) ||
      intLt (g * g * scale + 2 * d₁ * e₁ * (scale - cl)) (2878337941504 * scale) ||
      intLt (G.high * G.high * scale) (2 * d₀ * e₀ * (scale - ch)) ||
      (G.notLarge && B.V.surelyLarge) || B.overlaps || B.V.overlaps

/-- The test for one box, with the bound `x` for `T₁`. The number `1353046` stands for `a_crit`,
rounded up. If a box is large, then we use `a₀` for `T₁`. -/
def passes (x : Thunk ℤ) : Bool :=
  bif intLe 160000 (intMax B.U.size B.V.size) then
    intLe G.target (B.areaLow + 1297088)
  else
    intLe 1353046 x.get || intLe G.target (B.areaLow + x.get)

/-- The search with at most `n` subdivisions, and the tree of bounds for the shared edge. -/
def search : ℕ → HingeBox → Bounds → Bool
  | 0, B, .node x _ _ => G.excluded B || G.passes B x
  | n + 1, B, .node x l r =>
    G.excluded B || G.passes B x ||
      bif intLe B.V.size B.U.size then
        search n ⟨B.U.halves.1, B.V, B.k⟩ l.get && search n ⟨B.U.halves.2, B.V, B.k⟩ r.get
      else
        search n ⟨B.U, B.V.halves.1, B.k⟩ (.node x l r) &&
          search n ⟨B.U, B.V.halves.2, B.k⟩ (.node x l r)
  | _, _, _ => false

/-- The search for the parts `lo, …, lo + len - 1` of the shared edge, out of `2 ^ m` parts. -/
def checkParts (m n lo len : ℕ) : Bool :=
  (List.range' lo len).all fun i ↦
    let U := EdgeBox.part m i EdgeBox.full
    let x := Bounds.of EdgeBox.attachedLow (n + 1) U
    [0, 1, 2].all fun k ↦ G.search n ⟨U, G.second, k⟩ x

end PairGoal

-- END COMPUTATION

end PentagonPacking
