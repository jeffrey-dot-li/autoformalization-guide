/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Bridge
public import AutoformalizationGuide.CaseStudy.PentagonPacking.CornerAngles

/-!
# Counting triangles and vertices in a large window

The ingredients of the proof of Lemma 2.12. The paper passes to periodic packings and uses
that a triangulation of a torus has twice as many triangles as vertices. We avoid the
periodic approximation and count in a large window instead:

* `two_mul_card_le`: if `V` is a finite set of vertices, at least `2 |V|` triangles have a
  vertex in `V`. Each vertex is surrounded by corners of triangles, and the corners of one
  triangle make up at most half a disc.
* `sum_b_le`: the modifications of the area cancel in a finite set of triangles, up to the
  triangles attached to a triangle outside of the set.
* `card_mul_le_sum`: the main inequality for a union of clusters.
* `cluster_dist_le`: clusters with at most `N` elements have bounded diameter.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set Metric

/-! ### Modified areas -/

namespace EdgeData

variable {ι : Type*} (E : EdgeData ι)

/-- For a relation contained in attachment, the pairs starting in a finite set `F` are counted
by `n₋` on `F`, except for those which leave `F`. -/
lemma sum_nPlus_le [DecidableEq ι] (S : ι → ι → Prop)
    (hS : ∀ T T', S T T' → E.toTriangleData.attach T = T') (F : Finset ι) :
    ∑ T ∈ F, (TriangleData.nPlus S T : ℝ) ≤ ∑ T ∈ F, (TriangleData.nMinus S T : ℝ) +
      (F.filter fun T ↦ E.toTriangleData.attach T ∉ F).card := by
  classical
  have h1 : ∑ T ∈ F, TriangleData.nPlus S T =
      (F.filter fun T ↦ S T (E.toTriangleData.attach T)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun T _ ↦ nPlus_eq_ite _ S (hS T)
  set G := F.filter fun T ↦ S T (E.toTriangleData.attach T) ∧ E.toTriangleData.attach T ∈ F
    with hG
  have h2 : (F.filter fun T ↦ S T (E.toTriangleData.attach T)).card ≤
      G.card + (F.filter fun T ↦ E.toTriangleData.attach T ∉ F).card := by
    refine (Finset.card_le_card fun T hT ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [hG, Finset.mem_union, Finset.mem_filter] at hT ⊢
    tauto
  have h3 : G.card ≤ ∑ T ∈ F, TriangleData.nMinus S T := by
    rw [Finset.card_eq_sum_card_fiberwise (f := E.toTriangleData.attach) (t := F)
      fun T hT ↦ (Finset.mem_filter.1 hT).2.2]
    refine Finset.sum_le_sum fun T' _ ↦ ?_
    rw [TriangleData.nMinus, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun T hT ↦ ?_) ((finite_range (E.nb T')).subset fun T hT ↦
      ⟨_, E.nb_slot (hS T T' hT)⟩)
    simp only [hG, Finset.coe_filter, Finset.mem_filter, mem_ofPred_eq] at hT ⊢
    exact hT.2 ▸ hT.1.2.1
  exact_mod_cast h1.trans_le (h2.trans (Nat.add_le_add_right h3 _))

/-- The total modified area of a finite set of triangles is at most its total area, up to
the triangles which attach to a triangle outside of the set. -/
lemma sum_b_le [DecidableEq ι] (F : Finset ι) :
    ∑ T ∈ F, E.toTriangleData.b T ≤ ∑ T ∈ F, E.toTriangleData.area T +
      (epsN + epsM) * (F.filter fun T ↦ E.toTriangleData.attach T ∉ F).card := by
  have h1 := E.sum_nPlus_le E.toTriangleData.N (fun T T' h ↦ h.attach_eq) F
  have h2 := E.sum_nPlus_le E.toTriangleData.M (fun T T' h ↦ h.2.1) F
  have e1 := epsN_nonneg
  have e2 : 0 ≤ epsM := by unfold epsM; norm_num
  have h3 := mul_le_mul_of_nonneg_left h1 e1
  have h4 := mul_le_mul_of_nonneg_left h2 e2
  simp only [TriangleData.b, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  linarith

end EdgeData

/-! ### Unions of clusters -/

namespace TriangleData

variable {ι : Type*} (D : TriangleData ι)

/-- If the average of `g` over each cluster is at least `a`, then the same is true for a finite
union of clusters. -/
lemma card_mul_le_sum [DecidableEq ι] {a : ℝ} {C : ι → Finset ι} {g : ι → ℝ}
    (hC : ∀ T, (C T : Set ι) = D.cluster T) (h : ∀ T, a * (C T).card ≤ ∑ S ∈ C T, g S)
    (F : Finset ι) : a * (F.biUnion C).card ≤ ∑ T ∈ F.biUnion C, g T := by
  have mem {S T : ι} : S ∈ C T ↔ Relation.EqvGen D.ArrowB T S := by
    rw [← Finset.mem_coe, hC]; rfl
  have he : F.biUnion C = (F.image C).biUnion id := by
    rw [Finset.image_biUnion]; rfl
  have hdis : ((F.image C : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [Finset.coe_image, mem_image] at hA hB
    obtain ⟨S, -, rfl⟩ := hA
    obtain ⟨T, -, rfl⟩ := hB
    refine Finset.disjoint_left.2 fun U h1 h2 ↦ hAB ?_
    have h1 := mem.1 h1
    have h2 := mem.1 h2
    ext W
    rw [mem, mem]
    exact ⟨fun h ↦ h2.trans _ _ _ ((h1.symm _ _).trans _ _ _ h),
      fun h ↦ h1.trans _ _ _ ((h2.symm _ _).trans _ _ _ h)⟩
  rw [he, Finset.sum_biUnion hdis, Finset.card_biUnion fun A hA B hB hAB ↦ hdis hA hB hAB]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hA
  exact h T

end TriangleData

/-! ### Local geometry of a Delaunay triangulation -/

/-- A point of a triangle inscribed in a circle, which is not inside the circle, is a
vertex. -/
lemma eq_vertex_of_mem_tri {a b c o x : ℂ} {R : ℝ} (ha : dist a o = R) (hb : dist b o = R)
    (hc : dist c o = R) (hx : x ∈ tri a b c) (hR : R ≤ dist x o) : x = a ∨ x = b ∨ x = c := by
  obtain ⟨u, v, w, hu, hv, hw, hs, rfl⟩ := mem_tri.1 hx
  have hR0 : 0 ≤ R := ha ▸ dist_nonneg
  have ha2 : dist a o ^ 2 = R ^ 2 := by rw [ha]
  have hb2 : dist b o ^ 2 = R ^ 2 := by rw [hb]
  have hc2 : dist c o ^ 2 = R ^ 2 := by rw [hc]
  have hx2 := pow_le_pow_left₀ hR0 hR 2
  have key : R ^ 2 - dist ((u : ℂ) * a + v * b + w * c) o ^ 2 =
      u * v * dist a b ^ 2 + v * w * dist b c ^ 2 + u * w * dist a c ^ 2 := by
    have hu' : u = 1 - v - w := by linarith
    simp only [dist_sq_eq] at ha2 hb2 hc2 ⊢
    subst hu'
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (-(1 - v - w)) * ha2 - v * hb2 - w * hc2
  have h1 : 0 ≤ u * v * dist a b ^ 2 := by positivity
  have h2 : 0 ≤ v * w * dist b c ^ 2 := by positivity
  have h3 : 0 ≤ u * w * dist a c ^ 2 := by positivity
  have z1 : u * v * dist a b ^ 2 = 0 := by linarith
  have z2 : v * w * dist b c ^ 2 = 0 := by linarith
  have z3 : u * w * dist a c ^ 2 = 0 := by linarith
  have split {s t : ℝ} {p q : ℂ} (h : s * t * dist p q ^ 2 = 0) : s = 0 ∨ t = 0 ∨ p = q := by
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)))
  have cs : (u : ℂ) + v + w = 1 := by exact_mod_cast hs
  rcases split z1 with rfl | rfl | rfl
  · rcases split z2 with rfl | rfl | rfl
    · right; right; push_cast at cs ⊢; linear_combination c * cs
    · right; left; push_cast at cs ⊢; linear_combination b * cs
    · right; left; push_cast at cs ⊢; linear_combination b * cs
  · rcases split z3 with rfl | rfl | rfl
    · right; right; push_cast at cs ⊢; linear_combination c * cs
    · left; push_cast at cs ⊢; linear_combination a * cs
    · left; push_cast at cs ⊢; linear_combination a * cs
  · rcases split z3 with rfl | rfl | rfl
    · rcases split z2 with rfl | rfl | rfl
      · right; right; push_cast at cs ⊢; linear_combination c * cs
      · left; push_cast at cs ⊢; linear_combination a * cs
      · left; push_cast at cs ⊢; linear_combination a * cs
    · left; push_cast at cs ⊢; linear_combination a * cs
    · left; linear_combination a * cs

/-- A Delaunay triangulation of a locally finite, separated set, with circumradii at most
`2`. -/
structure DelaunayTriangulation.IsNice {X : Set ℂ} (D : DelaunayTriangulation X) : Prop where
  finite : ∀ z r, (X ∩ closedBall z r).Finite
  one_le : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y
  R_le : ∀ t, D.R t ≤ 2

namespace DelaunayTriangulation

variable {X : Set ℂ} {D : DelaunayTriangulation X}

lemma hull_subset (t : D.ι) : D.hull t ⊆ closedBall (D.cc t) (D.R t) := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ (rfl | rfl | rfl) <;> exact (D.dist_cc t _).le

lemma pt_mem_hull (t : D.ι) (i : Fin 3) : D.pt t i ∈ D.hull t := by
  rw [D.hull_eq t i]; exact left_mem_tri _ _ _

lemma isClosed_hull (t : D.ι) : IsClosed (D.hull t) := isClosed_tri _ _ _

lemma pt_inj {s t : D.ι} (h : D.pt s = D.pt t) : s = t :=
  D.eq_of_edge (i := 0) (j := 0) (by rw [h]) (by rw [h])

lemma exists_mem_hull (z : ℂ) : ∃ t, z ∈ D.hull t := by
  have : z ∈ ⋃ t, tri (D.pt t 0) (D.pt t 1) (D.pt t 2) := by rw [D.iUnion_eq_univ]; trivial
  exact mem_iUnion.1 this

lemma vertex_of_mem_hull {t : D.ι} {x : ℂ} (hx : x ∈ X) (h : x ∈ D.hull t) :
    ∃ i, D.pt t i = x := by
  rcases eq_vertex_of_mem_tri (D.dist_cc t 0) (D.dist_cc t 1) (D.dist_cc t 2) h
    (D.le_dist_cc t x hx) with h | h | h
  exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]

variable (hD : D.IsNice)
include hD

lemma IsNice.dist_hull {t : D.ι} {x y : ℂ} (hx : x ∈ D.hull t) (hy : y ∈ D.hull t) :
    dist x y ≤ 4 := by
  have h1 := mem_closedBall.1 (hull_subset t hx)
  have h2 := mem_closedBall.1 (hull_subset t hy)
  have := dist_triangle_right x y (D.cc t)
  have := hD.R_le t
  linarith

/-- Only finitely many triangles meet a bounded region. -/
lemma IsNice.finite_hull (z : ℂ) (r : ℝ) :
    {t : D.ι | (D.hull t ∩ closedBall z r).Nonempty}.Finite := by
  have hF := hD.finite z (r + 4)
  refine Set.Finite.of_finite_image (f := D.pt) ((Set.Finite.pi' fun _ : Fin 3 ↦ hF).subset ?_)
    fun s _ t _ h ↦ pt_inj h
  rintro _ ⟨t, ⟨x, hx, hxz⟩, rfl⟩ i
  refine ⟨D.pt_mem t i, mem_closedBall.2 ?_⟩
  have h1 := hD.dist_hull (pt_mem_hull t i) hx
  have h2 := dist_triangle (D.pt t i) x z
  have h3 := mem_closedBall.1 hxz
  linarith

/-- A small disc around a vertex `v` is covered by the triangles with vertex `v`. -/
lemma IsNice.exists_disc {v : ℂ} (hv : v ∈ X) : ∃ ε > 0, ∀ δ ≤ ε, ∀ z ∈ ball v δ,
    ∃ t, z ∈ D.hull t ∧ ∃ i, D.pt t i = v := by
  have hF := hD.finite_hull v 1
  set K : Set ℂ := ⋃ t ∈ {t : D.ι | (D.hull t ∩ closedBall v 1).Nonempty ∧ ∀ i, D.pt t i ≠ v},
    D.hull t with hK
  have hKf : {t : D.ι | (D.hull t ∩ closedBall v 1).Nonempty ∧ ∀ i, D.pt t i ≠ v}.Finite :=
    hF.subset fun t ht ↦ ht.1
  have hKc : IsClosed K := hKf.isClosed_biUnion fun t _ ↦ isClosed_hull t
  have hvK : v ∉ K := by
    simp only [hK, mem_iUnion, not_exists]
    intro t ht hvt
    obtain ⟨i, hi⟩ := vertex_of_mem_hull hv hvt
    exact ht.2 i hi
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl v hvK
  refine ⟨min ε 1, by positivity, fun δ hδ z hz ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_mem_hull (D := D) z
  refine ⟨t, ht, ?_⟩
  by_contra! hne
  have hz1 : dist z v < min ε 1 := (mem_ball.1 hz).trans_le hδ
  refine hsub (mem_ball.2 (hz1.trans_le (min_le_left _ _)))
    (mem_biUnion (x := t) ⟨⟨z, ht, ?_⟩, hne⟩ ht)
  exact mem_closedBall.2 (hz1.trans_le (min_le_right _ _)).le

/-- At least `2 |V|` triangles have a vertex in the finite set `V` of vertices. -/
theorem IsNice.two_mul_card_le {V : Finset ℂ} (hV : ∀ v ∈ V, v ∈ X) {F : Finset D.ι}
    (hF : ∀ t i, D.pt t i ∈ V → t ∈ F) : 2 * V.card ≤ F.card := by
  classical
  -- A common radius.
  obtain ⟨ε, hε, hcov⟩ : ∃ ε > 0, ∀ v ∈ V, ∀ z ∈ ball v ε, ∃ t, z ∈ D.hull t ∧
      ∃ i, D.pt t i = v := by
    clear hF
    induction V using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert v V _ ih =>
      obtain ⟨ε₁, h1, h1'⟩ := ih fun w hw ↦ hV w (Finset.mem_insert_of_mem hw)
      obtain ⟨ε₂, h2, h2'⟩ := hD.exists_disc (hV v (Finset.mem_insert_self _ _))
      refine ⟨min ε₁ ε₂, lt_min h1 h2, fun w hw z hz ↦ ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact h2' _ (min_le_right _ _) z hz
      · exact h1' w hw z (ball_subset_ball (min_le_left _ _) hz)
  set m := volume (ball (0 : ℂ) ε) with hm
  have hm0 : m ≠ 0 := (measure_ball_pos _ _ hε).ne'
  have hmt : m ≠ ⊤ := measure_ball_lt_top.ne
  have hball (v : ℂ) : volume (ball v ε) = m := by rw [hm, Measure.addHaar_ball_center]
  let g (t : D.ι) (i : Fin 3) := volume (D.hull t ∩ ball (D.pt t i) ε)
  have h1 (v : ℂ) (hv : v ∈ V) : m ≤ ∑ t ∈ F, ∑ i, if D.pt t i = v then g t i else 0 := by
    rw [← hball v]
    calc volume (ball v ε)
        ≤ volume (⋃ t ∈ F, ⋃ i : Fin 3,
            if D.pt t i = v then D.hull t ∩ ball (D.pt t i) ε else ∅) := by
          refine measure_mono fun z hz ↦ ?_
          obtain ⟨t, ht, i, hi⟩ := hcov v hv z hz
          refine mem_biUnion (x := t) (hF t i (hi ▸ hv)) (mem_iUnion.2 ⟨i, ?_⟩)
          rw [ite_eq_left hi, hi]; exact ⟨ht, hz⟩
      _ ≤ ∑ t ∈ F, volume (⋃ i : Fin 3, if D.pt t i = v then D.hull t ∩ ball (D.pt t i) ε else ∅) :=
          measure_biUnion_finset_le _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun t _ ↦ (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)
          split_ifs <;> simp [g]
  have h2 (t : D.ι) : 2 * ∑ i, g t i ≤ m := by
    rw [Fin.sum_univ_three]; exact two_mul_volume_corners_le (D.ccw t) hε
  have h3 : (2 * V.card : ENNReal) * m ≤ F.card * m := by
    calc (2 * V.card : ENNReal) * m = 2 * ∑ v ∈ V, m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 2 * ∑ v ∈ V, ∑ t ∈ F, ∑ i, if D.pt t i = v then g t i else 0 := by
          gcongr with v hv; exact h1 v hv
      _ = 2 * ∑ t ∈ F, ∑ i, ∑ v ∈ V, if D.pt t i = v then g t i else 0 := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
      _ ≤ 2 * ∑ t ∈ F, ∑ i, g t i := by
          gcongr with t _ i _
          rw [Finset.sum_ite_eq]; split_ifs
          · exact le_rfl
          · exact zero_le
      _ = ∑ t ∈ F, 2 * ∑ i, g t i := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ F, m := Finset.sum_le_sum fun t _ ↦ h2 t
      _ = F.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have h4 := (ENNReal.mul_le_mul_iff_left hm0 hmt).1 h3
  exact_mod_cast h4

/-- Each triangle has area at least `1/8`. -/
lemma IsNice.le_area (t : D.ι) : 1 / 8 ≤ D.toTriangleData.area t := by
  change _ ≤ (volume (D.hull t)).toReal
  rw [D.area_eq_cross]
  have h := mul_dist_eq (D.ccw t) (D.dist_cc t 0) (D.dist_cc t 1) (D.dist_cc t 2)
  have one (i j : Fin 3) (hij : i ≠ j) : 1 ≤ dist (D.pt t i) (D.pt t j) :=
    hD.one_le _ (D.pt_mem t i) _ (D.pt_mem t j) ((D.pt_injective t).ne hij)
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one 1 2 (by decide)) (one 2 0 (by decide))) (one 0 1 (by decide))
  rw [h] at h1
  nlinarith [D.ccw t, hD.R_le t, mul_le_mul_of_nonneg_right (hD.R_le t) (D.ccw t).le]

omit hD in
/-- The total area of finitely many triangles in a region is at most the area of the
region. -/
lemma sum_area_le {F : Finset D.ι} {U : Set ℂ} (hF : ∀ t ∈ F, D.hull t ⊆ U)
    (hU : volume U ≠ ⊤) : ∑ t ∈ F, D.toTriangleData.area t ≤ (volume U).toReal := by
  have hv (t : D.ι) : volume (interior (D.hull t)) = volume (D.hull t) :=
    measure_congr (interior_ae_eq_of_null_frontier
      ((convex_convexHull ℝ _).addHaar_frontier volume))
  have h1 : ∑ t ∈ F, volume (D.hull t) ≤ volume U := by
    simp_rw [← hv]
    rw [← measure_biUnion_finset (f := fun t ↦ interior (D.hull t))
      (fun s _ t _ hst ↦ D.pairwise_disjoint_interior hst)
      fun t _ ↦ isOpen_interior.measurableSet]
    exact measure_mono (iUnion₂_subset fun t ht ↦ interior_subset.trans (hF t ht))
  have h2 := ENNReal.toReal_mono hU h1
  rwa [ENNReal.toReal_sum fun t ht ↦ ne_top_of_le_ne_top hU (measure_mono (hF t ht))] at h2

/-- The triangles of a cluster with at most `N` elements are close to each other. -/
lemma IsNice.cluster_dist_le {N : ℕ} {T T' : D.ι} {C : Finset D.ι}
    (hC : (C : Set D.ι) = D.cluster T) (hN : C.card ≤ N) (hT' : T' ∈ C) {x y : ℂ}
    (hx : x ∈ D.hull T) (hy : y ∈ D.hull T') : dist x y ≤ 4 * N := by
  classical
  let A := D.toTriangleData.ArrowB
  -- The graph of the relation `⇒_b`; the cluster is a connected component.
  let G : SimpleGraph D.ι := SimpleGraph.fromRel A
  have hreach : ∀ {S S' : D.ι}, Relation.EqvGen A S S' → G.Reachable S S' := by
    intro S S' h
    induction h with
    | rel S S' h =>
      by_cases he : S = S'
      · rw [he]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, .inl h⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hadj : ∀ {S S' : D.ι}, G.Adj S S' → A S S' ∨ A S' S := fun h ↦
    ((SimpleGraph.fromRel_adj _ _ _).1 h).2
  have share : ∀ {S S' : D.ι}, G.Adj S S' → ∃ v, v ∈ D.hull S ∧ v ∈ D.hull S' := by
    have aux : ∀ {S S' : D.ι}, A S S' → ∃ v, v ∈ D.hull S ∧ v ∈ D.hull S' := by
      rintro S S' ⟨rfl, -⟩
      refine ⟨_, pt_mem_hull S (D.long S + 2), ?_⟩
      rw [← D.pt_nb_left]; exact pt_mem_hull (D.nb S (D.long S)) _
    intro S S' h
    rcases hadj h with h | h
    · exact aux h
    · obtain ⟨v, h1, h2⟩ := aux h; exact ⟨v, h2, h1⟩
  have hwalk : ∀ {S S' : D.ι} (p : G.Walk S S') {x y : ℂ}, x ∈ D.hull S → y ∈ D.hull S' →
      dist x y ≤ 4 * (p.length + 1 : ℕ) := by
    intro S S' p
    induction p with
    | nil => intro x y hx hy; simpa using hD.dist_hull hx hy
    | cons h p ih =>
      intro x y hx hy
      obtain ⟨v, h1, h2⟩ := share h
      have a1 := hD.dist_hull hx h1
      have a2 := ih h2 hy
      have a3 := dist_triangle x v y
      rw [SimpleGraph.Walk.length_cons]
      push_cast at a2 ⊢; linarith
  have hT : Relation.EqvGen A T T' := by
    have : T' ∈ (C : Set D.ι) := hT'
    rw [hC] at this; exact this
  obtain ⟨p, hp⟩ := (hreach hT).exists_isPath
  have hsupp : ∀ {S S' : D.ι} (p : G.Walk S S'), ∀ U ∈ p.support, Relation.EqvGen A S U := by
    intro S S' p
    induction p with
    | nil =>
      intro U hU
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hU
      rw [hU]; exact .refl _
    | cons h p ih =>
      intro U hU
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hU
      rcases hU with rfl | hU
      · exact .refl _
      · exact .trans _ _ _ ((hadj h).elim (.rel _ _) fun h ↦ .symm _ _ (.rel _ _ h)) (ih U hU)
  have hlen : p.length + 1 ≤ N := by
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hp.support_nodup]
    refine (Finset.card_le_card fun U hU ↦ ?_).trans hN
    have : U ∈ (C : Set D.ι) := by rw [hC]; exact hsupp p U (List.mem_toFinset.1 hU)
    exact this
  refine (hwalk p hx hy).trans ?_
  have : ((p.length + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hlen
  linarith

end DelaunayTriangulation

end PentagonPacking
