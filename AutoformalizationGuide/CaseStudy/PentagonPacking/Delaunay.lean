/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Packing
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Clusters

/-!
# Delaunay triangulations of pentagon packings

Section 1 of Hales–Kusner (v010): "We form the Delaunay triangulations of the
pentagon packings. The vertices of the triangles are always taken to be the centers
of the pentagons. … Fix any translation-invariant degeneracy-breaking rule."

`DelaunayTriangulation X` records a Delaunay triangulation of a point set `X ⊆ ℂ`
together with the attachment map of Section 2.2, as data with properties. We do not
construct one here: existence (`exists_delaunayTriangulation`) is stated with
`sorry`. `toTriangleData` passes from the geometry to the combinatorial layer of
`Clusters.lean`.

TODO(case-study): the translation invariance of the tie-break rule is not recorded.
Lemma 2.12 uses it, through the periodic approximation; add it when that proof is
written.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set EuclideanGeometry

/-- The closed triangle with vertices `t.points`. -/
noncomputable def triangleHull (t : Affine.Triangle ℝ ℂ) : Set ℂ :=
  convexHull ℝ (range t.points)

/-- A Delaunay triangulation of `X`, with the attachment map. -/
structure DelaunayTriangulation (X : Set ℂ) where
  /-- Index type of the triangles. -/
  ι : Type
  /-- The triangles. -/
  tri : ι → Affine.Triangle ℝ ℂ
  vertex_mem : ∀ t i, (tri t).points i ∈ X
  /-- Delaunay condition: no point of `X` lies inside a circumcircle. -/
  circumradius_le_dist : ∀ t, ∀ x ∈ X, (tri t).circumradius ≤ dist x (tri t).circumcenter
  iUnion_eq_univ : ⋃ t, triangleHull (tri t) = univ
  pairwise_disjoint_interior :
    Pairwise fun s t ↦ Disjoint (interior (triangleHull (tri s))) (interior (triangleHull (tri t)))
  /-- `T ⇒ attach T`. -/
  attach : ι → ι
  /-- `attach t` is a different triangle sharing an edge of `t` of maximal length. -/
  attach_spec : ∀ t, attach t ≠ t ∧ ∃ i j, i ≠ j ∧
    (∀ k l, dist ((tri t).points k) ((tri t).points l) ≤
      dist ((tri t).points i) ((tri t).points j)) ∧
    (tri t).points i ∈ range (tri (attach t)).points ∧
    (tri t).points j ∈ range (tri (attach t)).points

namespace DelaunayTriangulation

variable {X : Set ℂ} (D : DelaunayTriangulation X)

/-- The combinatorial data of Section 2.2. -/
noncomputable def toTriangleData : TriangleData D.ι where
  area t := (volume (triangleHull (D.tri t))).toReal
  longestEdge t := ⨆ (i : Fin 3) (j : Fin 3), dist ((D.tri t).points i) ((D.tri t).points j)
  IsObtuse t := ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    Real.pi / 2 < ∠ ((D.tri t).points i) ((D.tri t).points j) ((D.tri t).points k)
  attach := D.attach

/-- The cluster of `T`, as in `TriangleData.cluster`. -/
noncomputable abbrev cluster (T : D.ι) : Set D.ι := D.toTriangleData.cluster T

/-- The modified area `b(T)`. -/
noncomputable abbrev b (T : D.ι) : ℝ := D.toTriangleData.b T

end DelaunayTriangulation

/-- The centres of a saturated packing have a Delaunay triangulation (with a
translation-invariant tie-break). -/
theorem exists_delaunayTriangulation {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hsat : IsSaturated 𝔓) : Nonempty (DelaunayTriangulation (centers 𝔓)) := by
  sorry

/-- Saturation bounds the circumradius of every Delaunay triangle by `2`: otherwise a
pentagon fits at the circumcentre (Section 1). -/
lemma circumradius_le_two {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hsat : IsSaturated 𝔓) (D : DelaunayTriangulation (centers 𝔓)) (t : D.ι) :
    (D.tri t).circumradius ≤ 2 := by
  sorry

/-- Every Delaunay edge has length at least `2κ`, the distance of two pentagons that
share a full edge (Section 1). -/
lemma two_kappa_le_dist {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (D : DelaunayTriangulation (centers 𝔓)) (t : D.ι) {i j : Fin 3} (hij : i ≠ j) :
    2 * kappa ≤ dist ((D.tri t).points i) ((D.tri t).points j) := by
  sorry

end PentagonPacking
