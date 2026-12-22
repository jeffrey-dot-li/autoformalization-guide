/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.Delaunay

/-!
# The pentagonal ice-ray bound

Top of the proof of Hales–Kusner (v010):

* Lemma 2.12 (`upperDensity_le_of_mainInequality`): if every cluster of every
  saturated packing is finite and satisfies the main inequality with constant `a`,
  then every packing has upper density at most `area_P / (2a)`.
* Theorem 2.15 (`exists_finset_mainInequality`): every cluster is finite and
  satisfies the main inequality with `a = a_crit`. Its proof is Sections 3–10 and
  the computer calculations; it is a `sorry` here.
* Theorem 1.1, first sentence (`upperDensity_le_iceRayDensity`): no packing has upper
  density above `(5 − √5)/3`. This is proved from the two results above and
  `areaP_div_two_acrit`.

TODO(case-study): the second sentence of Theorem 1.1 (the ice-ray is the unique
optimal periodic packing), the equality case of Theorem 2.15, and Corollary 2.16.
They need an explicit definition of the ice-ray, whose coordinates the paper gives
only in a figure (see `README.md`).
-/

@[expose] public section

namespace PentagonPacking

open scoped ENNReal

/-- The hypothesis of Lemma 2.12 with constant `a`: every cluster of every Delaunay
triangulation of every saturated packing is a finite set satisfying the main
inequality. -/
def ClustersSatisfyMainInequality (a : ℝ) : Prop :=
  ∀ 𝔓 : Set (Set ℂ), IsPentagonPacking 𝔓 → IsSaturated 𝔓 →
    ∀ (D : DelaunayTriangulation (centers 𝔓)) (T : D.ι),
      ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ D.toTriangleData.MainInequality a C

/-- **Lemma 2.12.** Cluster averages at least `a` bound the density by
`area_P / (2a)`. -/
theorem upperDensity_le_of_mainInequality {a : ℝ} (ha : 0 < a)
    (h : ClustersSatisfyMainInequality a) {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal (areaP / (2 * a)) := by
  sorry

/-- **Theorem 2.15** (without the equality case). Every cluster of Delaunay
triangles in a saturated packing is finite, and the average of `b` over it is at
least `a_crit`. -/
theorem clustersSatisfyMainInequality_acrit : ClustersSatisfyMainInequality acrit := by
  sorry

/-- **Theorem 1.1** (first sentence). No packing of congruent regular pentagons has
upper density greater than that of the pentagonal ice-ray, `(5 − √5)/3`. -/
theorem upperDensity_le_iceRayDensity {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal iceRayDensity := by
  rw [← areaP_div_two_acrit]
  exact upperDensity_le_of_mainInequality acrit_pos clustersSatisfyMainInequality_acrit h𝔓

end PentagonPacking
