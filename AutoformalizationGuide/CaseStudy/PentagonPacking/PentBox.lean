/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.HingeBox

/-!
# The search for `pent3`: definitions

This file has only the functions on integers which Lean computes with, as `HingeBox.lean` does for
`pseudo_area3`. `PentSearch.lean` explains the method and has the proofs. A change of this file
repeats the long computation in `Pent3Run/`, and a change of the proofs does not.
-/

@[expose] public section

namespace PentagonPacking

-- BEGIN COMPUTATION

/-- The part of a tree for the box with the number `i` after `k` subdivisions, see
`EdgeBox.part`. -/
def Bounds.part : ℕ → ℕ → Bounds → Bounds
  | 0, _, t => t
  | _ + 1, _, .leaf => .leaf
  | k + 1, i, .node _ l r => Bounds.part k (i / 2) (bif i % 2 == 0 then l.get else r.get)

/-- An inequality for a triangle `T₀` with two attached triangles `T` and `T'`: if the square of the
third edge of `T₀` is at least `third / 2^40`, then
`weight * T₀.area + 3 * T.area + 3 * T'.area > target / 2^20`. -/
structure HingeGoal where
  third : ℤ
  weight : ℤ
  target : ℤ

namespace HingeGoal

/-- The calculation `pent3`, multiplied by `3`. The third edge is at least `2κ`, and `target` is
`3 (3 a_crit + ε_M)`, rounded up. -/
def pent3 : HingeGoal := ⟨2878337941504, 3, 12202578⟩

variable (G : HingeGoal) (B : HingeBox)

/-- No triangle `T₀` belongs to the states in the box: the angle at the hinge is not between `0` and
`π/2`, the second edge is shorter than the first one, the angle at `C` is obtuse, the third edge is
too short, or `C` and `D` overlap. Compare `HingeBox.excluded`. -/
def excluded : Bool :=
  bif intLe (B.angle + B.radius) 0 || intLt quarter (B.angle - B.radius) then true else
    let cl := (sinPoint (quarter - intMin quarter (B.angle + B.radius))).lo
    let d₀ := B.U.d - B.U.rd
    let d₁ := B.U.d + B.U.rd
    let e₀ := B.V.d - B.V.rd
    let e₁ := B.V.d + B.V.rd
    let g := intMax (e₁ - d₀) (d₁ - e₀)
    intLt e₁ d₀ || intLt (d₁ * scale) (e₀ * cl) ||
      intLt (g * g * scale + 2 * d₁ * e₁ * (scale - cl)) (G.third * scale) || B.overlaps

/-- The test for one box, with the bounds `x` for `T` and `y` for `T'`. The number `1353046` stands
for `a_crit`, rounded up. If a box is large, then we use `a₀` for both triangles. -/
def passes (x y : Thunk ℤ) : Bool :=
  bif intLe 160000 (intMax B.U.size B.V.size) then
    intLe G.target (G.weight * B.areaLow + 6 * 1297088)
  else
    intLe 1353046 x.get || intLe 1353046 y.get ||
      intLe G.target (G.weight * B.areaLow + 3 * x.get + 3 * y.get)

/-- The search with at most `n` subdivisions, and the trees of bounds for the two edges. -/
def search : ℕ → HingeBox → Bounds → Bounds → Bool
  | 0, B, .node x _ _, .node y _ _ => G.excluded B || G.passes B x y
  | n + 1, B, .node x l r, .node y l' r' =>
    G.excluded B || G.passes B x y ||
      bif intLe B.V.size B.U.size then
        search n ⟨B.U.halves.1, B.V, B.k⟩ l.get (.node y l' r') &&
          search n ⟨B.U.halves.2, B.V, B.k⟩ r.get (.node y l' r')
      else
        search n ⟨B.U, B.V.halves.1, B.k⟩ (.node x l r) l'.get &&
          search n ⟨B.U, B.V.halves.2, B.k⟩ (.node x l r) r'.get
  | _, _, _, _ => false

/-- The search for the parts `lo, …, lo + len - 1` of the first edge, out of `2 ^ m` parts. Both
attached triangles have the same bound, so one tree is used for both edges. -/
def checkParts (m n lo len : ℕ) : Bool :=
  let y := Bounds.of EdgeBox.attachedLow (m + n + 1) EdgeBox.full
  (List.range' lo len).all fun i ↦
    [0, 1, 2].all fun k ↦
      G.search n ⟨EdgeBox.part m i EdgeBox.full, EdgeBox.full, k⟩ (y.part m i) y

end HingeGoal

-- END COMPUTATION

end PentagonPacking
