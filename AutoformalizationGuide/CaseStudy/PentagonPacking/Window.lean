/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Zorn
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Counting
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonArea

/-!
# The number of centres in a square, and the density of a packing

* `volume_image_isometry`: isometries of the plane preserve area.
* `window_bound`: a bound for the number of vertices of a Delaunay triangulation in a square of
  side `s`, with an error term linear in `s`. The version `window_bound_weighted` also takes the
  excess in the main inequality into account. It is used for the uniqueness of the ice-ray.
* `exists_saturated`: every packing is contained in a saturated one.
* `windowDensity_le`: the density of a packing in a square, in terms of the number of centres.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set Metric
open scoped ENNReal

/-! ### Areas of squares -/

lemma volume_image_isometry (f : ℂ ≃ᵢ ℂ) (S : Set ℂ) : volume (f '' S) = volume S := by
  have h : f '' S = (f 0 + ·) '' (f.toRealLinearIsometryEquiv '' S) := by
    rw [image_image]
    exact image_congr fun z _ ↦ by rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]; ring
  rw [h, image_add_left, measure_preimage_add]
  have := f.toRealLinearIsometryEquiv.symm.measurePreserving.measure_preimage_emb
    f.toRealLinearIsometryEquiv.symm.toHomeomorph.measurableEmbedding S
  rw [← this]
  congr 1
  exact f.toRealLinearIsometryEquiv.toEquiv.image_eq_preimage_symm S

/-- The image under `f` of the square `[a, b]²`. -/
def box (f : ℂ ≃ᵢ ℂ) (a b : ℝ) : Set ℂ := f '' (Icc a b ×ℂ Icc a b)

lemma mem_box {f : ℂ ≃ᵢ ℂ} {a b : ℝ} {x : ℂ} : x ∈ box f a b ↔
    (a ≤ (f.symm x).re ∧ (f.symm x).re ≤ b) ∧ a ≤ (f.symm x).im ∧ (f.symm x).im ≤ b := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [f.symm_apply_apply]; exact hz
  · intro h; exact ⟨f.symm x, h, f.apply_symm_apply x⟩

lemma volume_box (f : ℂ ≃ᵢ ℂ) {a b : ℝ} (h : a ≤ b) :
    volume (box f a b) = ENNReal.ofReal ((b - a) ^ 2) := by
  rw [box, volume_image_isometry]
  have h1 : Icc a b ×ℂ Icc a b = Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Icc a b) := rfl
  rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith), sq]

/-- Points close to a point of a square lie in a larger square. -/
lemma mem_box_of_dist {f : ℂ ≃ᵢ ℂ} {a b r : ℝ} {x y : ℂ} (hx : x ∈ box f a b)
    (h : dist x y ≤ r) : y ∈ box f (a - r) (b + r) := by
  rw [mem_box] at hx ⊢
  have h1 : ‖f.symm x - f.symm y‖ ≤ r := by
    rwa [← dist_eq_norm, f.symm.dist_eq]
  have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1)
  have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
  rw [Complex.sub_re] at h2
  rw [Complex.sub_im] at h3
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Counting vertices in a square -/

/-- Suppose that all clusters have at most `N` elements and satisfy the main inequality with
constant `a` and an excess, which is the sum of the weights `w` of its triangles. Then a square of
side `s` contains at most `s² / (2a) + O(s)` vertices, and fewer if triangles in the square have
positive weight. -/
theorem window_bound_weighted {X : Set ℂ} {D : DelaunayTriangulation X} (hD : D.IsNice) {a : ℝ}
    (ha : 0 ≤ a) {N : ℕ} {w : D.ι → ℝ} (hw : ∀ T, 0 ≤ w T)
    (h : ∀ T, ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ C.card ≤ N ∧
      a * C.card + ∑ S ∈ C, w S ≤ ∑ S ∈ C, D.toTriangleData.b S)
    (f : ℂ ≃ᵢ ℂ) {s : ℝ} (hs : 8 ≤ s) {V : Finset ℂ}
    (hV : ∀ x, x ∈ V ↔ x ∈ X ∧ x ∈ box f 0 s) {W : Finset D.ι} (hW : ∀ T ∈ W, D.pt T 0 ∈ V) :
    2 * a * V.card + ∑ T ∈ W, w T ≤
      (s + 8 * N) ^ 2 + 8 * ((s + 8 * N) ^ 2 - (s - 8) ^ 2) := by
  classical
  choose C hC hCN hCm using h
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- The triangles with a vertex in the square, and the union `F` of their clusters.
  have hfin : {t : D.ι | ∃ i, D.pt t i ∈ V}.Finite := by
    refine (V.finite_toSet.biUnion fun v _ ↦ hD.finite_hull v 0).subset ?_
    rintro t ⟨i, hi⟩
    exact mem_biUnion hi ⟨D.pt t i, DelaunayTriangulation.pt_mem_hull t i, by simp⟩
  set F₀ := hfin.toFinset with hF₀
  have hF₀m {t : D.ι} : t ∈ F₀ ↔ ∃ i, D.pt t i ∈ V := by simp [hF₀]
  set F := F₀.biUnion C with hF
  have hself (T : D.ι) : T ∈ C T := by
    have : T ∈ (C T : Set D.ι) := by rw [hC]; exact .refl _
    exact this
  have hsub : F₀ ⊆ F := fun t ht ↦ Finset.mem_biUnion.2 ⟨t, ht, hself t⟩
  have h1 : 2 * V.card ≤ F₀.card :=
    hD.two_mul_card_le (fun v hv ↦ ((hV v).1 hv).1) fun t i hi ↦ hF₀m.2 ⟨i, hi⟩
  have h2 := D.toTriangleData.card_mul_le_sum (a := a) (g := fun T ↦ D.toTriangleData.b T - w T) hC
    (fun T ↦ by rw [Finset.sum_sub_distrib]; linarith [hCm T]) F₀
  rw [← hF, Finset.sum_sub_distrib] at h2
  have h2' : ∑ T ∈ W, w T ≤ ∑ T ∈ F, w T :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun T hT ↦ hsub (hF₀m.2 ⟨0, hW T hT⟩)) fun T _ _ ↦ hw T
  -- All these triangles lie in a slightly larger square.
  set A := box f (0 - 4 * N) (s + 4 * N) with hA
  have hFA : ∀ T ∈ F, D.hull T ⊆ A := by
    intro T hT y hy
    obtain ⟨t, ht, hTt⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨i, hi⟩ := hF₀m.1 ht
    exact mem_box_of_dist ((hV _).1 hi).2
      (hD.cluster_dist_le (hC t) (hCN t) hTt (DelaunayTriangulation.pt_mem_hull t i) hy)
  have hAv : volume A = ENNReal.ofReal ((s + 8 * N) ^ 2) := by
    rw [hA, volume_box f (by linarith)]; congr 1; ring
  have hAt : volume A ≠ ⊤ := by rw [hAv]; exact ENNReal.ofReal_ne_top
  have h3 := DelaunayTriangulation.sum_area_le hFA hAt
  rw [hAv, ENNReal.toReal_ofReal (by positivity)] at h3
  -- Triangles attached to a triangle outside of `F` lie close to the boundary of the square.
  set G := F.filter fun T ↦ D.toTriangleData.attach T ∉ F with hG
  set B := box f 4 (s - 4) with hB
  have hGA : ∀ T ∈ G, D.hull T ⊆ A \ B := by
    intro T hT y hy
    obtain ⟨hTF, hTa⟩ := Finset.mem_filter.1 hT
    refine ⟨hFA T hTF hy, fun hyB ↦ hTa (hsub (hF₀m.2 ⟨D.ret T (D.long T) + 1, ?_⟩))⟩
    change D.pt (D.nb T (D.long T)) _ ∈ V
    rw [D.pt_nb_left]
    refine (hV _).2 ⟨D.pt_mem _ _, ?_⟩
    have := mem_box_of_dist hyB (hD.dist_hull hy
      (DelaunayTriangulation.pt_mem_hull T (D.long T + 2)))
    simpa using this
  have hBA : B ⊆ A := by
    intro x hx
    rw [hB, mem_box] at hx
    rw [hA, mem_box]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hBm : MeasurableSet B := by
    have : IsClosed B := f.toHomeomorph.isClosedMap _ 
      ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im))
    exact this.measurableSet
  have hBv : volume B = ENNReal.ofReal ((s - 8) ^ 2) := by
    rw [hB, volume_box f (by linarith)]; congr 1; ring
  have h4 := DelaunayTriangulation.sum_area_le hGA
    (ne_top_of_le_ne_top hAt (measure_mono sdiff_subset))
  rw [measure_sdiff hBA hBm.nullMeasurableSet (by rw [hBv]; exact ENNReal.ofReal_ne_top), hAv, hBv,
    ← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_ofReal
      (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) 2))] at h4
  have h5 : (G.card : ℝ) * (1 / 8) ≤ ∑ T ∈ G, D.toTriangleData.area T := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun T _ ↦ hD.le_area T
  have h6 := (D.toEdgeData fun _ ↦ ⟨0, 1⟩).sum_b_le F
  rw [D.toTriangleData_eq] at h6
  have h7 : (epsN + epsM) * (G.card : ℝ) ≤ G.card := by
    have : epsN + epsM ≤ 1 := by unfold epsM; linarith [epsN_bounds.2]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) this
  have h8 : (2 * V.card : ℝ) ≤ F.card := by exact_mod_cast h1.trans (Finset.card_le_card hsub)
  have h9 := mul_le_mul_of_nonneg_left h8 ha
  linarith

/-- If all clusters have at most `N` elements and satisfy the main inequality with constant
`a`, then a square of side `s` contains at most `s² / (2a) + O(s)` vertices. -/
theorem window_bound {X : Set ℂ} {D : DelaunayTriangulation X} (hD : D.IsNice) {a : ℝ}
    (ha : 0 ≤ a) {N : ℕ} (h : ∀ T, ∃ C : Finset D.ι, (C : Set D.ι) = D.cluster T ∧ C.card ≤ N ∧
      D.toTriangleData.MainInequality a C) (f : ℂ ≃ᵢ ℂ) {s : ℝ} (hs : 8 ≤ s) {V : Finset ℂ}
    (hV : ∀ x, x ∈ V ↔ x ∈ X ∧ x ∈ box f 0 s) :
    2 * a * V.card ≤ (s + 8 * N) ^ 2 + 8 * ((s + 8 * N) ^ 2 - (s - 8) ^ 2) := by
  have := window_bound_weighted hD ha (w := fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun T ↦ by
      obtain ⟨C, h1, h2, h3⟩ := h T
      exact ⟨C, h1, h2, by rw [Finset.sum_const_zero, add_zero]; exact h3⟩)
    f hs hV (W := ∅) (by simp)
  simpa using this

/-! ### Saturated extension -/

/-- Every packing is contained in a saturated packing. -/
lemma exists_saturated {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) :
    ∃ 𝔔, 𝔓 ⊆ 𝔔 ∧ IsPentagonPacking 𝔔 ∧ IsSaturated 𝔔 := by
  obtain ⟨𝔔, hsub, hmax⟩ := zorn_subset_nonempty {𝔔 | IsPentagonPacking 𝔔} (by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro P ⟨s, hs, hP⟩; exact (hc hs).isUnitPentagon P hP
    · rintro P ⟨s, hs, hP⟩ Q ⟨t, ht, hQ⟩ hne
      rcases hchain.total hs ht with hst | hst
      · exact (hc ht).disjoint_interior (hst hP) hQ hne
      · exact (hc hs).disjoint_interior hP (hst hQ) hne) 𝔓 h𝔓
  refine ⟨𝔔, hsub, hmax.prop, fun Q hQ ↦ ?_⟩
  by_contra! hno
  have hins : IsPentagonPacking (insert Q 𝔔) := by
    refine ⟨?_, ?_⟩
    · rintro P (rfl | hP)
      · exact hQ
      · exact hmax.prop.isUnitPentagon P hP
    · refine hmax.prop.disjoint_interior.insert fun P hP _ ↦ ?_
      have : Disjoint (interior P) (interior Q) := disjoint_iff_inter_eq_empty.2 (hno P hP)
      exact ⟨this.symm, this⟩
  have hmem : Q ∈ 𝔔 := hmax.le_of_ge hins (subset_insert _ _) (mem_insert _ _)
  -- `Q` has nonempty interior.
  have h0 := hno Q hmem
  rw [inter_self] at h0
  obtain ⟨P, rfl⟩ := hQ.exists_placed
  have : P.center ∈ interior P.toSet :=
    interior_maximal P.ball_subset isOpen_ball (mem_ball_self (by linarith [kappa_bounds.1]))
  rw [h0] at this; exact this

/-! ### Densities -/

lemma areaP_pos : 0 < areaP := mul_pos (mul_pos (by norm_num) kappa_pos) sigma_pos

/-- The density in a square is at most `area_P / s²` times the number of centres in it. -/
lemma windowDensity_le {𝔓 𝔔 : Set (Set ℂ)} (hsub : 𝔓 ⊆ 𝔔) (h𝔔 : IsPentagonPacking 𝔔)
    (f : ℂ ≃ᵢ ℂ) {s : ℝ} (hs : 0 < s) {V : Finset ℂ}
    (hV : ∀ x, x ∈ V ↔ x ∈ centers 𝔔 ∧ x ∈ box f 0 s) :
    windowDensity 𝔓 f s ≤ ENNReal.ofReal (V.card * areaP / s ^ 2) := by
  have harea {P : Set ℂ} (hP : IsUnitPentagon P) : volume P = ENNReal.ofReal areaP := by
    obtain ⟨g, rfl⟩ := hP; rw [volume_image_isometry, volume_stdPentagon]
  set W := {P ∈ 𝔓 | P ⊆ square f s} with hW
  have hsum : ∑' P : W, volume (P : Set ℂ) = W.encard * ENNReal.ofReal areaP := by
    rw [← ENNReal.tsum_set_const]
    exact tsum_congr fun P ↦ harea (h𝔔.isUnitPentagon P (hsub P.property.1))
  have hcen (P : Set ℂ) : ∃ c : ℂ, P ∈ W → ∃ Q : Placed, Q.toSet = P ∧ Q.center = c := by
    by_cases hP : P ∈ W
    · obtain ⟨Q, hQ⟩ := (h𝔔.isUnitPentagon P (hsub hP.1)).exists_placed
      exact ⟨Q.center, fun _ ↦ ⟨Q, hQ, rfl⟩⟩
    · exact ⟨0, fun h ↦ absurd h hP⟩
  choose c hc using hcen
  have hcard : W.encard ≤ V.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine Set.encard_le_encard_of_injOn (f := c) (fun P hP ↦ ?_) fun P hP P' hP' he ↦ ?_
    · obtain ⟨Q, rfl, hQ⟩ := hc P hP
      rw [← hQ]
      exact (hV _).2 ⟨mem_centers.2 ⟨Q, hsub hP.1, rfl⟩,
        hP.2 (Q.ball_subset (mem_ball_self (by linarith [kappa_bounds.1])))⟩
    · obtain ⟨Q, rfl, hQ⟩ := hc P hP
      obtain ⟨Q', rfl, hQ'⟩ := hc P' hP'
      by_contra hne
      have := Placed.two_kappa_le_dist (h𝔔.disjoint_interior (hsub hP.1) (hsub hP'.1) hne)
      rw [hQ, hQ', he, dist_self] at this
      linarith [kappa_bounds.1]
  rw [windowDensity, ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.div_le_div_right ?_ _
  rw [hsum, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact_mod_cast hcard

end PentagonPacking
