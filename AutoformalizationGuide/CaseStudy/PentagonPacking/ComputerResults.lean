/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonGeometry

/-!
# The computer-assisted results

Hales–Kusner (v010) prove several inequalities about two, three or four triangles by interval
arithmetic, after moving the pentagons into contact. This file states these inequalities, as a
proposition `ComputerResults` about explicit configurations of finitely many pentagons. It
does not mention packings, Delaunay triangulations or clusters.

* `PTriangle`: three nonoverlapping pentagons with centres in counterclockwise order.
* `PTriangle.Adj`: two triangles sharing two pentagons, on opposite sides of an edge.
* `PTriangle.Attaches`: `T₁ ⇒ T₀`, along a longest edge of `T₁`. If several edges are longest,
  each is allowed, so the statements cover every rule for breaking ties.
* `ComputerResults`: Lemmas 4.9, 4.11, 5.1, 5.2, 5.4, 5.5, and the calculations `pent3`,
  `pent4` and `large` of Section 5.
* `DimerTheorem`: the consequence of Theorem 6.1 for the areas of a dimer pair. This is not a
  hypothesis of the main theorem. It is proved in `DimerTheorem.lean` from `ComputerResults` and
  the calculations of Section 6, which are stated in `DimerComputations.lean`.

`ComputerResults` is not a hypothesis of the main theorem either. `ReductionTheorem.lean` proves it
from `Calculations`, which has the same inequalities only for pentagons in contact. The
computations themselves are not verified.

As in the paper, the triangles attached to a common triangle `T₀` are not assumed to be
nonoverlapping with each other.
-/

@[expose] public section

namespace PentagonPacking

/-- A `P`-triangle (Section 3): three nonoverlapping pentagons whose centres are the vertices
of a triangle, in counterclockwise order. -/
structure PTriangle where
  /-- The pentagons. -/
  P : Fin 3 → Placed
  ccw : 0 < cross (P 0).center (P 1).center (P 2).center
  disjoint_interior : Pairwise fun i j ↦ Disjoint (interior (P i).toSet) (interior (P j).toSet)

namespace PTriangle

/-- The length of the edge `i`, which is opposite to the vertex `i`. -/
noncomputable def len (T : PTriangle) (i : Fin 3) : ℝ :=
  dist (T.P (i + 1)).center (T.P (i + 2)).center

/-- The area of the triangle formed by the centres. -/
noncomputable def area (T : PTriangle) : ℝ :=
  cross (T.P 0).center (T.P 1).center (T.P 2).center / 2

/-- Some angle is greater than `π/2`, expressed by the edge lengths. -/
def IsObtuse (T : PTriangle) : Prop :=
  ∃ i, T.len (i + 1) ^ 2 + T.len (i + 2) ^ 2 < T.len i ^ 2

/-- The edge `i` of `T` is a longest edge. -/
def IsLongest (T : PTriangle) (i : Fin 3) : Prop := ∀ k, T.len k ≤ T.len i

/-- `T` and `T'` have two pentagons in common, and lie on opposite sides of the edge between
them, which is the edge `i` of `T` and the edge `j` of `T'`. -/
def Adj (T : PTriangle) (i : Fin 3) (T' : PTriangle) (j : Fin 3) : Prop :=
  T'.P (j + 1) = T.P (i + 2) ∧ T'.P (j + 2) = T.P (i + 1)

/-- `T₁ ⇒ T₀`: the two triangles share the edge `i` of `T₁`, which is a longest edge. -/
def Attaches (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) : Prop :=
  T₁.Adj i T₀ j ∧ T₁.IsLongest i

/-- The angle `α` of the ordered pair of pentagons `(A, B)` is large, `π/5 < α < 2π/5`
(Definition 5.13).

If `A` is centred at the origin and has a vertex in direction `a`, and `B` is centred on the
positive real axis and has a vertex in direction `b`, then the edge of `A` facing `B` has
normal direction `a + π/5` and the vertex of `B` facing `A` has direction `b`, both modulo
`2π/5`. The angle between them in the upper half-plane is
`α = π/5 + (a - b)`, where `a - b` is reduced modulo `2π/5` to `(-π/5, π/5]`. So `α` is large
iff `5 (a - b)` lies in `(0, π)` modulo `2π`, that is, iff `(exp(i a) exp(-i b))⁵` has positive
imaginary part. -/
def LargeAngle (A B : Placed) : Prop :=
  0 < (((A.rot : ℂ) * (starRingEnd ℂ) (B.rot : ℂ)) ^ 5).im

/-- The angle is large along the edge `i` of `T`. The paper orients the edges clockwise, so
the first pentagon is number `i + 2` and the second one is number `i + 1`. -/
def Large (T : PTriangle) (i : Fin 3) : Prop := LargeAngle (T.P (i + 2)) (T.P (i + 1))

/-- A pseudo-dimer `(T₁, T₀)`: two nonobtuse triangles of total area at most `2 a_crit`, where
`T₁` is subcritical and attaches to `T₀`, but `T₀` has another edge at least as long as the
common one. See `figures/triangle-pairs.png`. -/
def IsPseudoDimer (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) : Prop :=
  ¬ T₀.IsObtuse ∧ ¬ T₁.IsObtuse ∧ T₁.Attaches i T₀ j ∧ T₁.area ≤ acrit ∧
    (∃ k, k ≠ j ∧ T₀.len j ≤ T₀.len k) ∧ T₁.area + T₀.area ≤ 2 * acrit

/-- A dimer pair `(T₁, T₀)`: two nonobtuse triangles of total area at most `2 a_crit`, each
attached to the other, with `T₁` subcritical. See `figures/triangle-pairs.png`, and
`figures/ice-ray-dimers.png` for the dimer pairs of the ice-ray. -/
def IsDimerPair (T₁ : PTriangle) (i : Fin 3) (T₀ : PTriangle) (j : Fin 3) : Prop :=
  ¬ T₀.IsObtuse ∧ ¬ T₁.IsObtuse ∧ T₁.Attaches i T₀ j ∧ T₀.Attaches j T₁ i ∧
    T₁.area ≤ acrit ∧ T₁.area + T₀.area ≤ 2 * acrit

end PTriangle

open PTriangle

/-- The computer-assisted lemmas of Hales–Kusner, v010, about finitely many pentagons. -/
structure ComputerResults : Prop where
  /-- Lemma 4.9 (`BVICHFW`): a triangle with edges at most `1.72` is not subcritical. -/
  acrit_lt_of_short : ∀ T : PTriangle, (∀ i, T.len i ≤ 1.72) → acrit < T.area
  /-- Lemma 4.11 (`QGPVOYX`): the area of a nonobtuse triangle is greater than `a₀`. -/
  aZero_lt : ∀ T : PTriangle, ¬ T.IsObtuse → aZero < T.area
  /-- Lemma 5.1 (`NKQNXUN`): the shared edge of a pseudo-dimer is shorter than `1.8`. -/
  pseudo_shared : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → T₁.len i < 1.8
  /-- Lemma 5.2 (`RWWHLQT`): the longest edge of `T₀` in a pseudo-dimer is longer than
  `1.8`. -/
  pseudo_egressive : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → ∃ k, 1.8 < T₀.len k
  /-- Lemma 5.4 (`BXZBPJW`): the area of a pseudo-dimer. -/
  pseudo_area : ∀ T₁ i T₀ j, IsPseudoDimer T₁ i T₀ j → 2 * acrit - epsM < T₁.area + T₀.area
  /-- Lemma 5.5 (`JQMRXTH`): a pseudo-dimer and the nonobtuse triangle to which `T₀`
  attaches, along an edge `k` different from the shared one. -/
  pseudo_area3 : ∀ T₁ i T₀ j T₂ k l, IsPseudoDimer T₁ i T₀ j → k ≠ j → T₀.Attaches k T₂ l →
    ¬ T₂.IsObtuse → 3 * acrit + epsM < T₁.area + T₀.area + T₂.area
  /-- The calculation `pent3` (`HUQEJAT`): two subcritical triangles attached to `T₀`. -/
  pent3 : ∀ (T₀ T : PTriangle) i j (T' : PTriangle) i' j', ¬ T₀.IsObtuse →
    ¬ T.IsObtuse → ¬ T'.IsObtuse →
    T.Attaches i T₀ j → T'.Attaches i' T₀ j' → j ≠ j' → T.area ≤ acrit → T'.area ≤ acrit →
    3 * acrit + epsM < T₀.area + T.area + T'.area
  /-- The calculation `pent4` (`QPJDYDB`): three subcritical triangles attached to `T₀`. -/
  pent4 : ∀ (T₀ : PTriangle) (T : Fin 3 → PTriangle) (i : Fin 3 → Fin 3), ¬ T₀.IsObtuse →
    (∀ j, ¬ (T j).IsObtuse ∧ (T j).Attaches (i j) T₀ j ∧ (T j).area ≤ acrit) →
    4 * acrit < T₀.area + (T 0).area + (T 1).area + (T 2).area
  /-- The calculation `large` (`FHBGHHY`): a subcritical triangle attached to `T₀`, where
  another edge `k` of `T₀` is longer than `1.8` and the angle is not large along it. -/
  not_large : ∀ (T₁ : PTriangle) i (T₀ : PTriangle) j k,
    ¬ T₀.IsObtuse → ¬ T₁.IsObtuse → T₁.Attaches i T₀ j →
    T₁.area ≤ acrit → k ≠ j → 1.8 < T₀.len k → ¬ T₀.Large k →
    2 * acrit + epsM < T₁.area + T₀.area

/-- The consequence of Theorem 6.1 which is used in the proof of the main theorem: the
triangles of a dimer pair have area `a_crit`. The theorem says that, up to congruence, the
ice-ray dimer is the only dimer pair. -/
def DimerTheorem : Prop :=
  ∀ T₁ i T₀ j, IsDimerPair T₁ i T₀ j → T₁.area = acrit ∧ T₀.area = acrit

end PentagonPacking
