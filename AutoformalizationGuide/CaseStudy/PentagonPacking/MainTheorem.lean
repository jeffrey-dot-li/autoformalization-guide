/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.PentagonPacking.DelaunayExistence
public import AutoformalizationGuide.CaseStudy.PentagonPacking.SeparatedReduction
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Window

/-!
# The pentagonal ice-ray bound

Top of the proof of Hales–Kusner (v010):

* Lemma 2.12 (`upperDensity_le_of_mainInequality`): if every cluster of every
  saturated packing has at most `N` triangles and satisfies the main inequality with constant
  `a`, then every packing has upper density at most `area_P / (2a)`.
* Theorem 2.15 (`clustersSatisfyMainInequality_acrit`): every cluster has at most four
  triangles and satisfies the main inequality with `a = a_crit`.
* Theorem 1.1, first sentence (`upperDensity_le_iceRayDensity`): no packing has upper
  density above `(5 − √5)/3`.

The last two results have one hypothesis, `SeparatedCalculations`, which is not proved here. It
contains 8 statements about at most three triangles, which replace the interval computations of the
paper. The reductions to these configurations and Theorem 6.1 are proved. Lemma 2.12 has no such
hypothesis. `NativeCalculations.lean` proves the hypothesis with `native_decide`, which needs
additional axioms, and applies these theorems to it. No file of the default build imports it.

The paper states Lemma 2.12 for finite clusters. Our proof needs a common bound `N` for their
sizes, which Theorem 2.15 provides.

TODO(guide): the scaffold stated Lemma 2.12 for finite clusters without a common bound, as the
paper does. The proof by counting in a large window needs the bound, so the statement was changed
during the proof. The scaffold also planned to add translation invariance of the tie-break rule.
This was not needed.

The second sentence of Theorem 1.1 (the ice-ray is the unique optimal periodic packing) is proved in
`Uniqueness.lean`. The equality case of Theorem 2.15 is `exists_finset_strict_or_dimer`.
-/

@[expose] public section

namespace PentagonPacking

open scoped ENNReal

/-- The hypothesis of Lemma 2.12 with constant `a`: every cluster of every Delaunay
triangulation of every saturated packing is a finite set with at most `N` elements,
satisfying the main inequality. -/
def ClustersSatisfyMainInequality (a : ℝ) (N : ℕ) : Prop :=
  ∀ 𝔓 : Set (Set ℂ), IsPentagonPacking 𝔓 → IsSaturated 𝔓 →
    ∀ (D : DelaunayTriangulation (centers 𝔓)) (T : D.ι),
      ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ C.card ≤ N ∧
        D.toTriangleData.MainInequality a C

/-- **Lemma 2.12.** Cluster averages at least `a` bound the density by
`area_P / (2a)`. -/
theorem upperDensity_le_of_mainInequality {a : ℝ} (ha : 0 < a) {N : ℕ}
    (h : ClustersSatisfyMainInequality a N) {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal (areaP / (2 * a)) := by
  obtain ⟨𝔔, hsub, h𝔔, hsat⟩ := exists_saturated h𝔓
  obtain ⟨D⟩ := exists_delaunayTriangulation h𝔔 hsat
  have hD : D.IsNice := ⟨finite_centers_inter h𝔔, fun x hx y hy hxy ↦ by
    linarith [two_kappa_le_dist h𝔔 hx hy hxy, kappa_bounds.1], circumradius_le_two h𝔔 hsat D⟩
  have hP : 0 < areaP := areaP_pos
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- The error term is `area_P / (2a) · M / s`.
  set M : ℝ := 144 * N + 576 * N ^ 2 + 128 with hM
  have key (f : ℂ ≃ᵢ ℂ) (s : ℝ) (hs : 8 ≤ s) :
      windowDensity 𝔓 f s ≤ ENNReal.ofReal (areaP / (2 * a) + areaP / (2 * a) * M / s) := by
    have hfin : (centers 𝔔 ∩ box f 0 s).Finite := by
      refine (finite_centers_inter h𝔔 (f 0) (2 * s)).subset fun x hx ↦ ⟨hx.1, ?_⟩
      have h1 := mem_box.1 hx.2
      rw [Metric.mem_closedBall, ← f.symm.dist_eq, f.symm_apply_apply, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg h1.1.1, abs_of_nonneg h1.2.1]; linarith
    have hV : ∀ x, x ∈ hfin.toFinset ↔ x ∈ centers 𝔔 ∧ x ∈ box f 0 s := fun x ↦ by simp
    refine (windowDensity_le hsub h𝔔 f (by linarith) hV).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := window_bound hD ha.le (h 𝔔 h𝔔 hsat D) f hs hV
    have hb' : 2 * a * hfin.toFinset.card ≤ s ^ 2 + M * s := by
      refine hb.trans ?_
      have : (0 : ℝ) ≤ N ^ 2 * (s - 1) := mul_nonneg (by positivity) (by linarith)
      rw [hM]; nlinarith
    have hs0 : 0 < s := by linarith
    have e : areaP / (2 * a) + areaP / (2 * a) * M / s =
        (s ^ 2 + M * s) / (2 * a) * areaP / s ^ 2 := by field_simp
    rw [e]
    have : (hfin.toFinset.card : ℝ) ≤ (s ^ 2 + M * s) / (2 * a) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    gcongr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := hε
  set r : ℝ := max 8 (areaP / (2 * a) * M / ε) with hr
  refine (iInf_le _ r).trans (iSup_le fun f ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hs0 ↦ ?_)
  refine (key f s ((le_max_left _ _).trans hs)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hε'.le]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  have h1 : areaP / (2 * a) * M / ε ≤ s := (le_max_right _ _).trans hs
  rw [div_le_iff₀ hε'] at h1
  rw [div_le_iff₀ hs0]; linarith

/-- **Theorem 2.15** (without the equality case), assuming the calculations.
Every cluster of Delaunay triangles in a saturated packing has at most four
elements, and the average of `b` over it is at least `a_crit`. -/
theorem clustersSatisfyMainInequality_acrit (H : SeparatedCalculations) :
    ClustersSatisfyMainInequality acrit 4 :=
  fun _ h𝔓 hsat D T ↦
    exists_finset_mainInequality H.computerResults H.dimerTheorem h𝔓 hsat D T

/-- **Theorem 1.1** (first sentence), assuming the calculations. No
packing of congruent regular pentagons has upper density greater than that of the
pentagonal ice-ray, `(5 − √5)/3`. -/
theorem upperDensity_le_iceRayDensity (H : SeparatedCalculations)
    {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    upperDensity 𝔓 ≤ ENNReal.ofReal iceRayDensity := by
  rw [← areaP_div_two_acrit]
  exact upperDensity_le_of_mainInequality acrit_pos
    (clustersSatisfyMainInequality_acrit H) h𝔓

end PentagonPacking
