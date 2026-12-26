/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaParts

/-!
# The search for `pseudo_area3`: definitions

This file has only the functions on integers which Lean computes with. `HingeSearch.lean` explains
the method and proves that they are correct. The files which run the search import this file and not
the proofs, because a change in a file they import makes Lake run the search again.
-/

@[expose] public section

namespace PentagonPacking

-- BEGIN COMPUTATION

/-- A tree of bounds for a box and its subdivisions. A `Thunk` is computed at most once, and only if
it is needed. -/
inductive Bounds where
  | leaf
  | node (m : Thunk ℤ) (l r : Thunk Bounds)

/-- The tree of the values of `f`, for `n - 1` subdivisions. -/
def Bounds.of (f : EdgeBox → ℤ) : ℕ → EdgeBox → Bounds
  | 0, _ => .leaf
  | n + 1, B => .node (Thunk.mk fun _ ↦ f B) (Thunk.mk fun _ ↦ Bounds.of f n B.halves.1)
      (Thunk.mk fun _ ↦ Bounds.of f n B.halves.2)

namespace EdgeBox

/-- A lower bound for the area of an attached triangle above the edge. It is at least `a₀`, and it
is `4` if there is no such triangle, because the shared pentagons overlap. -/
def attachedLow (B : EdgeBox) : ℤ :=
  bif B.overlaps then 4 * scale else
    bif intLe 133508 (intMax B.ra B.rc) then 1297088 else
      intMax 1297088 (B.above.sideLow .attached 1353046 B.least 24)

/-- The same without a side condition. One of the two side conditions is always satisfied, so the
minimum of the two bounds is a bound. -/
def anyLow (B : EdgeBox) : ℤ :=
  bif B.overlaps then 4 * scale else
    bif intLe 133508 (intMax B.ra B.rc) then 1297088 else
      let x := B.above.sideLow .attached 1369824 B.least 24
      bif intLe x 1297088 then 1297088 else
        intMax 1297088 (intMin x (B.above.sideLow .pseudo 1369824 B.least 24))

/-- The size of a box, which decides which one of two boxes is divided. -/
def size (B : EdgeBox) : ℤ := intMax (intMax B.ra B.rc) (4 * B.rd / 3)

end EdgeBox

/-- An upper bound for the cosine of an angle with centre `t` and radius `r`. -/
def cosHigh (t r : ℤ) : ℤ :=
  let x := sinAt (t + quarter)
  x.1 + x.2 + toRadians r

/-- A lower bound for the cosine. -/
def cosLow (t r : ℤ) : ℤ :=
  let x := sinAt (t + quarter)
  x.1 - x.2 - toRadians r

/-- A box for the states of the two edges. The number `k` is that of `hingeAngle`. -/
structure HingeBox where
  U : EdgeBox
  V : EdgeBox
  k : ℤ

namespace HingeBox

variable (B : HingeBox)

/-- The angle of `T₀` at the hinge, at the centre of the box. -/
protected def angle : ℤ := B.V.c - B.U.a + (2 * B.k - 1) * scale

/-- The radius of the angle at the hinge. -/
def radius : ℤ := B.V.rc + B.U.ra

/-- An upper bound for `e cos (φ + α) - d cos φ`, which is the distance from `C` to `D` in the
direction `φ`. Here `r` is the radius of `φ`, and `r'` that of `φ + α`. -/
def projHigh (φ r r' : ℤ) : ℤ :=
  let x := cosHigh (φ + B.angle) r'
  let y := cosLow φ r
  (bif intLe 0 x then (B.V.d + B.V.rd) * x else (B.V.d - B.V.rd) * x) -
    (bif intLe 0 y then (B.U.d - B.U.rd) * y else (B.U.d + B.U.rd) * y)

/-- The pentagons `C` and `D` overlap for all states in the box. Compare `EdgeBox.overlaps`. -/
def overlaps : Bool :=
  let θ := B.V.a + 5 * scale - B.angle
  let s := 848314 + cosLow (centred scale (θ - B.U.c)) (B.V.ra + B.radius + B.U.rc)
  [0, 1, 2, 3, 4].all fun j : ℤ ↦
    intLt (B.projHigh (B.U.c + 2 * scale * j + scale) B.U.rc (B.U.rc + B.radius)) (s * scale) &&
      intLt (B.projHigh (θ + 2 * scale * j) (B.V.ra + B.radius) B.V.ra) (s * scale)

/-- No triangle `T₀` belongs to the states in the box: the angle at the hinge is not between `0` and
`π/2`, the second edge is not longer than `1.8` or not a longest edge, the angle at `C` is obtuse,
the third edge is shorter than `2κ`, or `C` and `D` overlap. The number `2878337941504` is less than
`(2κ)² · 2^40`. -/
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
    intLe e₁ 1887436 || intLt e₁ d₀ || intLt (2 * e₁ * ch) (d₀ * scale) ||
      intLt (d₁ * scale) (e₀ * cl) ||
      intLt (g * g * scale + 2 * d₁ * e₁ * (scale - cl)) (2878337941504 * scale) || B.overlaps

/-- A lower bound for the area of `T₀`. -/
def areaLow : ℤ :=
  (B.U.d - B.U.rd) * (B.V.d - B.V.rd) *
    (sinPoint (intMin quarter (intMax 0 (B.angle - B.radius)))).lo / (2 * scale * scale)

/-- The test for one box, with the bounds `x` for `T₁` and `y` for `T₂`. The numbers `1353046`,
`2706092`, `1369824` and `4067526` stand for `a_crit`, `2 a_crit`, `a_crit + 2 ε_M` and
`3 a_crit + ε_M`, rounded up. If a box is large, then we use `a₀` for both triangles. -/
def passes (x y : Thunk ℤ) : Bool :=
  bif intLe 160000 (intMax B.U.size B.V.size) then
    intLe 4067526 (B.areaLow + 2 * 1297088)
  else
    intLe 1353046 x.get || intLe 2706092 (B.areaLow + x.get) || intLe 1369824 y.get ||
      intLe 4067526 (B.areaLow + x.get + y.get)

/-- The search with at most `n` subdivisions, and the trees of bounds for the two edges. -/
def search : ℕ → HingeBox → Bounds → Bounds → Bool
  | 0, B, .node x _ _, .node y _ _ => B.excluded || B.passes x y
  | n + 1, B, .node x l r, .node y l' r' =>
    B.excluded || B.passes x y ||
      bif intLe B.V.size B.U.size then
        search n ⟨B.U.halves.1, B.V, B.k⟩ l.get (.node y l' r') &&
          search n ⟨B.U.halves.2, B.V, B.k⟩ r.get (.node y l' r')
      else
        search n ⟨B.U, B.V.halves.1, B.k⟩ (.node x l r) l'.get &&
          search n ⟨B.U, B.V.halves.2, B.k⟩ (.node x l r) r'.get
  | _, _, _, _ => false

/-- The search for the parts `lo, …, lo + len - 1` of the first edge, out of `2 ^ m` parts. The tree
for the second edge is shared by all of them. -/
def checkParts (m n lo len : ℕ) : Bool :=
  let y := Bounds.of EdgeBox.anyLow (n + 1) EdgeBox.full
  (List.range' lo len).all fun i ↦
    let U := EdgeBox.part m i EdgeBox.full
    let x := Bounds.of EdgeBox.attachedLow (n + 1) U
    [0, 1, 2].all fun k ↦ search n ⟨U, EdgeBox.full, k⟩ x y

end HingeBox

-- END COMPUTATION

end PentagonPacking
