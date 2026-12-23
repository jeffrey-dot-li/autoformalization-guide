/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import AutoformalizationGuide.CaseStudy.PentagonPacking.PentagonGeometry
public import AutoformalizationGuide.CaseStudy.PentagonPacking.Clusters

/-!
# Delaunay triangulations of pentagon packings

Section 1 of Hales–Kusner (v010): "We form the Delaunay triangulations of the
pentagon packings. The vertices of the triangles are always taken to be the centers
of the pentagons. … Fix any translation-invariant degeneracy-breaking rule."

`DelaunayTriangulation X` records an edge-to-edge Delaunay triangulation of a point set
`X ⊆ ℂ`, together with a choice of a longest edge of each triangle, as data with properties.
Its existence is proved in `DelaunayExistence.lean`. `toTriangleData` passes from the
geometry to the combinatorial layer of `Clusters.lean`.

Conventions: the vertices of a triangle are listed counterclockwise, and the edge number `i`
is the edge opposite to the vertex number `i`, from vertex `i + 1` to vertex `i + 2`.

Two differences from the paper. The paper leaves "edge-to-edge" implicit; it is needed for
"the triangle on the other side of an edge" to make sense, so it is part of the structure.
The paper asks for a translation-invariant rule to choose among longest edges of equal length.
Our proof of Lemma 2.12 does not use translation invariance, so any choice is allowed.
-/

@[expose] public section

namespace PentagonPacking

open MeasureTheory Set EuclideanGeometry Metric

/-- An edge-to-edge Delaunay triangulation of `X`, with a choice of longest edges. -/
structure DelaunayTriangulation (X : Set ℂ) where
  /-- Index type of the triangles. -/
  ι : Type
  /-- The vertices of the triangles. -/
  pt : ι → Fin 3 → ℂ
  pt_mem : ∀ t i, pt t i ∈ X
  /-- The vertices are in counterclockwise order. -/
  ccw : ∀ t, 0 < cross (pt t 0) (pt t 1) (pt t 2)
  /-- The circumcentres. -/
  cc : ι → ℂ
  /-- The circumradii. -/
  R : ι → ℝ
  dist_cc : ∀ t i, dist (pt t i) (cc t) = R t
  /-- Delaunay condition: no point of `X` lies inside a circumcircle. -/
  le_dist_cc : ∀ t, ∀ x ∈ X, R t ≤ dist x (cc t)
  iUnion_eq_univ : ⋃ t, tri (pt t 0) (pt t 1) (pt t 2) = univ
  pairwise_disjoint_interior : Pairwise fun s t ↦
    Disjoint (interior (tri (pt s 0) (pt s 1) (pt s 2)))
      (interior (tri (pt t 0) (pt t 1) (pt t 2)))
  /-- The triangle on the other side of the edge `i` of `t`. -/
  nb : ι → Fin 3 → ι
  /-- The number of the edge `i` of `t` as an edge of `nb t i`. -/
  ret : ι → Fin 3 → Fin 3
  pt_nb_left : ∀ t i, pt (nb t i) (ret t i + 1) = pt t (i + 2)
  pt_nb_right : ∀ t i, pt (nb t i) (ret t i + 2) = pt t (i + 1)
  /-- A longest edge; `t` attaches to the triangle on the other side of it. -/
  long : ι → Fin 3
  dist_le_long : ∀ t i,
    dist (pt t (i + 1)) (pt t (i + 2)) ≤ dist (pt t (long t + 1)) (pt t (long t + 2))

namespace DelaunayTriangulation

variable {X : Set ℂ} (D : DelaunayTriangulation X)

/-- The closed triangle `t`. -/
noncomputable def hull (t : D.ι) : Set ℂ := tri (D.pt t 0) (D.pt t 1) (D.pt t 2)

/-- The combinatorial data of Section 2.2. -/
noncomputable def toTriangleData : TriangleData D.ι where
  area t := (volume (D.hull t)).toReal
  longestEdge t := ⨆ i, dist (D.pt t (i + 1)) (D.pt t (i + 2))
  IsObtuse t := ∃ i, Real.pi / 2 < ∠ (D.pt t (i + 1)) (D.pt t i) (D.pt t (i + 2))
  attach t := D.nb t (D.long t)

/-- The cluster of `T`, as in `TriangleData.cluster`. -/
noncomputable abbrev cluster (T : D.ι) : Set D.ι := D.toTriangleData.cluster T

/-- The modified area `b(T)`. -/
noncomputable abbrev b (T : D.ι) : ℝ := D.toTriangleData.b T

/-! ### Adjacency -/

lemma cross_pos (t : D.ι) (i : Fin 3) :
    0 < cross (D.pt t i) (D.pt t (i + 1)) (D.pt t (i + 2)) := by
  have h := D.ccw t
  fin_cases i
  · exact h
  · change 0 < cross (D.pt t 1) (D.pt t 2) (D.pt t 0); rwa [cross_rotate]
  · change 0 < cross (D.pt t 2) (D.pt t 0) (D.pt t 1); rwa [← cross_rotate]

lemma hull_eq (t : D.ι) (i : Fin 3) :
    D.hull t = tri (D.pt t i) (D.pt t (i + 1)) (D.pt t (i + 2)) := by
  fin_cases i
  · rfl
  · exact (tri_rotate _ _ _).symm
  · exact tri_rotate _ _ _

lemma pt_injective (t : D.ι) : Function.Injective (D.pt t) := by
  have ne (i : Fin 3) : D.pt t i ≠ D.pt t (i + 1) := fun h ↦ by
    have := D.cross_pos t i; rw [← h] at this; simp [cross] at this
  have h0 := ne 0; have h1 := ne 1; have h2 := ne 2
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h0
    | exact absurd hij h1
    | exact absurd hij h2
    | exact absurd hij.symm h0
    | exact absurd hij.symm h1
    | exact absurd hij.symm h2

/-- Two triangles with a common edge, on the same side of it, are equal. -/
lemma eq_of_edge {s t : D.ι} {i j : Fin 3} (h1 : D.pt s (i + 1) = D.pt t (j + 1))
    (h2 : D.pt s (i + 2) = D.pt t (j + 2)) : s = t := by
  by_contra hne
  have hdis := D.pairwise_disjoint_interior hne
  change Disjoint (interior (D.hull s)) (interior (D.hull t)) at hdis
  have hs := D.cross_pos s i
  have ht := D.cross_pos t j
  rw [D.hull_eq s i, D.hull_eq t j, ← h1, ← h2] at hdis
  rw [← h1, ← h2] at ht
  generalize D.pt s (i + 1) = a at *
  generalize D.pt s (i + 2) = b at *
  generalize D.pt s i = c at *
  generalize D.pt t j = d at *
  -- Points near the midpoint of the common edge, on the inner side, lie in both interiors.
  have key : ∀ e : ℂ, 0 < cross e a b → ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      (a + b) / 2 + (ε : ℂ) * (c - (a + b) / 2) ∈ interior (tri e a b) := by
    intro e he
    have lim (u v : ℂ) (h : 0 < cross u v ((a + b) / 2)) : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        0 < cross u v ((a + b) / 2 + (ε : ℂ) * (c - (a + b) / 2)) := by
      have hc : Continuous fun ε : ℝ ↦ cross u v ((a + b) / 2 + (ε : ℂ) * (c - (a + b) / 2)) :=
        (continuous_cross u v).comp (by fun_prop)
      exact nhdsWithin_le_nhds (hc.tendsto 0 |>.eventually (lt_mem_nhds (by simpa using h)))
    have e1 : cross e a ((a + b) / 2) = cross e a b / 2 := by simp [cross]; ring
    have e2 : cross b e ((a + b) / 2) = cross e a b / 2 := by simp [cross]; ring
    filter_upwards [lim e a (by rw [e1]; linarith), lim b e (by rw [e2]; linarith),
      self_mem_nhdsWithin] with ε h1 h2 h3
    refine mem_interior_tri he h1 ?_ h2
    have : cross a b ((a + b) / 2 + (ε : ℂ) * (c - (a + b) / 2)) = ε * cross c a b := by
      simp [cross]; ring
    rw [this]; exact mul_pos h3 hs
  obtain ⟨ε, h3, h4⟩ := ((key c hs).and (key d ht)).exists
  exact disjoint_left.1 hdis h3 h4

lemma nb_ret (t : D.ι) (i : Fin 3) : D.nb (D.nb t i) (D.ret t i) = t := by
  refine D.eq_of_edge (i := D.ret (D.nb t i) (D.ret t i)) (j := i) ?_ ?_
  · rw [D.pt_nb_left, D.pt_nb_right]
  · rw [D.pt_nb_right, D.pt_nb_left]

lemma ret_ret (t : D.ι) (i : Fin 3) : D.ret (D.nb t i) (D.ret t i) = i := by
  have h := D.pt_nb_left (D.nb t i) (D.ret t i)
  rw [D.pt_nb_right, D.nb_ret] at h
  exact add_right_cancel (D.pt_injective t h)

lemma nb_ne (t : D.ι) (i : Fin 3) : D.nb t i ≠ t := by
  intro h
  have h1 := D.pt_nb_left t i
  have h2 := D.pt_nb_right t i
  rw [h] at h1 h2
  have h3 := D.pt_injective t h1
  have h4 := D.pt_injective t h2
  generalize D.ret t i = j at h3 h4
  clear * - h3 h4; revert i j; decide

lemma nb_injective (t : D.ι) : Function.Injective (D.nb t) := by
  -- If `t'` meets `t` along two different edges, it has the vertices of `t` in reverse order.
  have key : ∀ i i' : Fin 3, D.nb t i = D.nb t i' → D.ret t i' ≠ D.ret t i + 1 := by
    intro i i' h hr
    have a1 := D.pt_nb_left t i
    have a2 := D.pt_nb_right t i
    have b1 := D.pt_nb_left t i'
    have b2 := D.pt_nb_right t i'
    rw [← h, hr] at b1 b2
    have p := D.cross_pos (D.nb t i) (D.ret t i)
    generalize D.nb t i = t' at *
    generalize D.ret t i = j at *
    rw [show j + 1 + 1 = j + 2 by rw [add_assoc]; rfl, a2] at b1
    have hi : i' = i + 2 := by
      have := D.pt_injective t b1
      clear * - this; revert i i'; decide
    subst hi
    rw [show j + 1 + 2 = j by rw [add_assoc]; exact add_zero j,
      show i + 2 + 1 = i by rw [add_assoc]; exact add_zero i] at b2
    rw [a1, a2, b2] at p
    have q := D.cross_pos t i
    have : cross (D.pt t i) (D.pt t (i + 2)) (D.pt t (i + 1)) =
        -cross (D.pt t i) (D.pt t (i + 1)) (D.pt t (i + 2)) := by unfold cross; ring
    linarith
  intro i i' h
  have h1 := key i i' h
  have h2 := key i' i h.symm
  have h3 : D.ret t i = D.ret t i' := by
    generalize D.ret t i = j at *
    generalize D.ret t i' = j' at *
    clear * - h1 h2; revert j j'; decide
  have a := D.pt_nb_left t i
  rw [h, h3, D.pt_nb_left] at a
  exact (add_right_cancel (D.pt_injective t a)).symm

end DelaunayTriangulation

/-! ### Centres of a packing -/

lemma mem_centers {𝔓 : Set (Set ℂ)} {c : ℂ} :
    c ∈ centers 𝔓 ↔ ∃ P : Placed, P.toSet ∈ 𝔓 ∧ P.center = c := by
  constructor
  · rintro ⟨P, hP, f, rfl, rfl⟩
    obtain ⟨Q, hQ, hc⟩ := exists_placed f
    exact ⟨Q, hQ ▸ hP, hc⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, hP, P.isometry, P.toSet_eq, by simp [P.isometry_apply]⟩

/-- Different centres have distance at least `2κ` (Section 1). -/
lemma two_kappa_le_dist {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) {x y : ℂ}
    (hx : x ∈ centers 𝔓) (hy : y ∈ centers 𝔓) (hxy : x ≠ y) : 2 * kappa ≤ dist x y := by
  obtain ⟨P, hP, rfl⟩ := mem_centers.1 hx
  obtain ⟨Q, hQ, rfl⟩ := mem_centers.1 hy
  exact Placed.two_kappa_le_dist
    (h𝔓.disjoint_interior hP hQ fun h ↦ hxy (Placed.center_eq h))

/-- In a saturated packing, every open disc of radius `2` contains a centre: otherwise a
pentagon fits at its centre (Section 1). -/
lemma exists_center_dist_lt {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hsat : IsSaturated 𝔓) (z : ℂ) : ∃ x ∈ centers 𝔓, dist x z < 2 := by
  obtain ⟨P, hP, w, hw1, hw2⟩ := hsat _ (Placed.isUnitPentagon ⟨z, 1⟩)
  obtain ⟨Q, rfl⟩ := (h𝔓.isUnitPentagon P hP).exists_placed
  refine ⟨Q.center, mem_centers.2 ⟨Q, hP, rfl⟩, ?_⟩
  have h1 := interior_mono Q.toSet_subset hw1
  have h2 := interior_mono (Placed.toSet_subset ⟨z, 1⟩) hw2
  rw [interior_closedBall _ one_ne_zero, mem_ball] at h1 h2
  have := dist_triangle_left Q.center z w
  linarith

/-- The circumradius of a Delaunay triangle is at most `2` (Section 1). -/
lemma circumradius_le_two {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓)
    (hsat : IsSaturated 𝔓) (D : DelaunayTriangulation (centers 𝔓)) (t : D.ι) : D.R t ≤ 2 := by
  obtain ⟨x, hx, h⟩ := exists_center_dist_lt h𝔓 hsat (D.cc t)
  exact (D.le_dist_cc t x hx).trans h.le

/-- A bounded region contains finitely many centres. -/
lemma finite_centers_inter {𝔓 : Set (Set ℂ)} (h𝔓 : IsPentagonPacking 𝔓) (z : ℂ) (r : ℝ) :
    (centers 𝔓 ∩ closedBall z r).Finite := by
  have hk := kappa_bounds
  by_contra hinf
  -- An infinite subset of a compact set has two points at distance less than `1`.
  obtain ⟨c, hcov⟩ := (isCompact_closedBall z r).elim_finite_subcover_image
    (b := univ) (c := fun x ↦ ball x (1 / 2)) (fun _ _ ↦ isOpen_ball)
    (fun x _ ↦ mem_biUnion (mem_univ x) (mem_ball_self (by norm_num)))
  obtain ⟨-, hfin, hcov⟩ := hcov
  have hmap : ∀ x ∈ centers 𝔓 ∩ closedBall z r, ∃ y ∈ c, dist x y < 1 / 2 := fun x hx ↦ by
    simpa using hcov hx.2
  choose! g hg hd using hmap
  obtain ⟨x, hx, y, hy, hne, he⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo hinf hg hfin
  have h1 := hd x hx
  have h2 := hd y hy
  rw [← he] at h2
  have := two_kappa_le_dist h𝔓 hx.1 hy.1 hne
  have := dist_triangle_right x y (g x)
  linarith

end PentagonPacking
