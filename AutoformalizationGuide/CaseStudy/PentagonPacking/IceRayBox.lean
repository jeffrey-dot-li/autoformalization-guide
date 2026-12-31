/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PseudoAreaParts

/-!
# The search for `near_ice_ray`: definitions

This file has only the functions on integers which Lean computes with, as `HingeBox.lean` does for
`pseudo_area3`. `IceRaySearch.lean` explains the method. A change of this file repeats the long
computations, and a change of the proofs does not.

It is the search of `pseudo_area` over the states `(d, a, c)` of the shared edge, with two changes.
Both triangles are attached, and the bound for the total area is `2 a_crit`. The ice-ray dimer has
exactly this area, so the area alone cannot exclude the boxes around it. For these boxes the test
shows instead that the pair is close to the ice-ray dimer.
-/

@[expose] public section

namespace PentagonPacking

-- BEGIN COMPUTATION

/-- For all states in the box, the outer pentagon is turned by at most `0.1` from its rotation on
the curve `Γ`. If `z` is true, then the shared pentagon which points to the other one is `C`, and
otherwise it is `A`. The number `166886` stands for `0.1`, in units of angles and rounded down. -/
def TriBox.upright (z : Bool) (B : TriBox) : Bool :=
  let (p, r) := bif z then (B.c, B.rc) else (B.a, B.ra)
  intLe (intAbs (centred scale (B.w - p - scale)) + B.rw + r) 166886

/-- As `TriBox.sideLow`, but only for the triangles whose outer pentagon is turned by more than
`0.1`. A box without such triangles gets the bound `4`. -/
def TriBox.turnedLow (z : Bool) (cut least : ℤ) : ℕ → TriBox → ℤ
  | 0, B => bif B.upright z then 4 * scale else B.areaLow .attached
  | n + 1, B =>
    bif B.upright z then 4 * scale else
      let v := B.areaLow .attached
      bif intLe cut v || intLe B.rw least then v
      else
        let x := turnedLow z cut least n B.halves.1
        bif intLt x scale then 0
        else intMin x (turnedLow z cut least n B.halves.2)

namespace EdgeBox

variable (B : EdgeBox)

/-- For all states in the box, the shared pentagons are close to those of the ice-ray dimer: in
`nearC` we have `|t| ≤ 2/25`, `|δ| ≤ 1/20` and `g ≤ 1/20`. If `z` is true, then `C` points to `A`.

The number `83443` stands for the angle `1/20`, and `848315` for `κ`. The bound `1944000` for the
length is about `1.8539`. The last test is for the linear approximation of `t`, with about `0.0796`
in place of `2/25`. -/
def nearShared (z : Bool) : Bool :=
  let (a, ra, c, rc) :=
    bif z then (B.c + scale, B.rc, B.a + scale, B.ra) else (B.a, B.ra, B.c, B.rc)
  let p := centred scale a
  let δ := centred scale (c - a)
  intLe (intAbs δ + ra + rc) 83443 &&
    intLe (B.d + B.rd) 1944000 &&
    intLe (intAbs (B.d * p + 848315 * δ) + B.rd * intAbs p + (B.d + B.rd - 848315) * ra +
      848316 * rc) (132800 * scale)

/-- The test for one box. The numbers `1297088`, `1353046` and `2706092` stand for `a₀` (rounded
down), `a_crit` and `2 a_crit` (rounded up). A box passes if

* the shared pentagons overlap, or
* `T₁` is not subcritical, or
* the total area is greater than `2 a_crit`, or
* the shared pentagons are close to those of the ice-ray dimer, and the area is too large if one of
  the outer pentagons is turned by more than `0.1`. -/
def dimerPasses : Bool :=
  B.overlaps ||
    bif intLe 133508 (intMax B.ra B.rc) then false else
      let m₁ := intMax 1297088 (B.above.sideLow .attached (2706092 - 1297088) B.least 24)
      intLe 1353046 m₁ ||
        let m₀ := intMax 1297088 (B.below.sideLow .attached (2706092 - m₁) B.least 24)
        intLe 2706092 (m₁ + m₀) ||
          [false, true].any fun z ↦ B.nearShared z &&
            (let s := intMin 1353046 (2706092 - m₀)
             intLe s (B.above.turnedLow z s B.least 24)) &&
            intLe (2706092 - m₁) (B.below.turnedLow (!z) (2706092 - m₁) B.least 24)

/-- The search with at most `n` subdivisions of each box. -/
def dimerSearch : ℕ → EdgeBox → Bool
  | 0, B => B.dimerPasses
  | n + 1, B => B.dimerPasses || (dimerSearch n B.halves.1 && dimerSearch n B.halves.2)

/-- The search with at most `n` further subdivisions for the parts `lo, …, lo + len - 1` of the
`2 ^ k` parts of the box. -/
def dimerCheckParts (k n lo len : ℕ) : Bool :=
  (List.range' lo len).all fun i ↦ dimerSearch n (part k i B)

end EdgeBox

-- END COMPUTATION

end PentagonPacking
