/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# The neighborhood complex and Lovász's map `ν`

Lovász (1978), §1: the *neighborhood complex* `𝒩(G)` of a graph `G` has the vertices of `G` as
vertices, and a set of vertices is a simplex when it has a common neighbor. §2: on the barycentric
subdivision `𝒩₁(G)`, whose vertices are the simplices of `𝒩(G)`, the map
`ν(X) = {common neighbors of X}` is order-reversing, hence simplicial, and satisfies `ν³ = ν`.

## Design choices

* TauCeti realizes only `AbstractSimplicialComplex`es, which contain every singleton. A vertex `v`
  is a face of `𝒩(G)` only when it has a neighbor, so the vertex type is `G.support`, the
  non-isolated vertices. An isolated vertex has no common-neighbor witness, so Lovász's complex
  does not contain it as a 0-simplex either; for the Kneser graphs with `n ≥ 1` the support is
  everything.
* `𝒩₁(G)` is TauCeti's `barycentricSubdivision`, whose realization is homeomorphic to that of
  `𝒩(G)` (`barycentricSubdivisionRealizationHomeomorph`); this is Lovász's "it is trivial that
  `𝒩̃(G)` and `𝒩̃₁(G)` are homeomorphic".
* `ν` needs common-neighbor sets to be finite, so we assume `[Fintype V]`.

## Main declarations

* `Kneser.neighborhoodComplex G`: `𝒩(G)`.
* `Kneser.nu G`: `ν` on the faces of `𝒩(G)`, with `nu_antitone` and `nu_nu_nu`.
* `Kneser.nuMap G`: `ν` as a simplicial self-map of `𝒩₁(G)`; `Kneser.nuReal G` its realization `ν̃`.
* `Kneser.colorRegion`: Lovász's `𝒩̃ᵢ` (points carried by simplices with a common neighbor of
  color `i`), with the three properties used in the proof of Theorem 2.
-/

@[expose] public noncomputable section

open Finset TauCeti.SetLike AbstractSimplicialComplex

namespace Kneser

variable {V : Type*} (G : SimpleGraph V)

/-- The **neighborhood complex** `𝒩(G)`: its faces are the nonempty sets of (non-isolated)
vertices that have a common neighbor in `G`. -/
def neighborhoodComplex : AbstractSimplicialComplex G.support where
  faces := {σ | σ.Nonempty ∧ ∃ v : V, ∀ w ∈ σ, G.Adj v w.val}
  isRelLowerSet_faces := fun _ ⟨hne, v, hv⟩ =>
    ⟨hne, fun _ hts htne => ⟨htne, v, fun w hw => hv w (hts hw)⟩⟩
  singleton_mem w := by
    obtain ⟨v, hv⟩ := w.property
    exact ⟨singleton_nonempty _, v, fun u hu => by
      rw [mem_singleton.1 hu]; exact hv.symm⟩

@[simp]
theorem mem_neighborhoodComplex {σ : Finset G.support} :
    σ ∈ neighborhoodComplex G ↔ σ.Nonempty ∧ ∃ v : V, ∀ w ∈ σ, G.Adj v w.val :=
  Iff.rfl

/-- Lovász's `𝒩₁(G)`: the barycentric subdivision of the neighborhood complex. Its vertices are
the faces of `𝒩(G)`; its faces are the chains of such faces under inclusion. -/
abbrev neighborhoodSubdivision : AbstractSimplicialComplex (Face (neighborhoodComplex G)) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    (neighborhoodComplex G).toPreAbstractSimplicialComplex

/-- `|𝒩₁(G)| ≅ |𝒩(G)|`. -/
def neighborhoodSubdivisionHomeomorph :
    Realization (neighborhoodSubdivision G) ≃ₜ Realization (neighborhoodComplex G) :=
  barycentricSubdivisionRealizationHomeomorph (neighborhoodComplex G)

variable [Fintype V]

open Classical in
/-- The common neighbors of a set of vertices, as a set of non-isolated vertices. -/
def commonNeighbors (σ : Finset G.support) : Finset G.support :=
  univ.filter fun v => ∀ w ∈ σ, G.Adj v.val w.val

@[simp]
theorem mem_commonNeighbors {σ : Finset G.support} {v : G.support} :
    v ∈ commonNeighbors G σ ↔ ∀ w ∈ σ, G.Adj v.val w.val := by
  simp [commonNeighbors]

/-- A common neighbor of a nonempty set of vertices is not isolated. -/
theorem commonNeighbors_nonempty {σ : Finset G.support} (hσ : σ ∈ neighborhoodComplex G) :
    (commonNeighbors G σ).Nonempty := by
  obtain ⟨⟨w, hw⟩, v, hv⟩ := hσ
  exact ⟨⟨v, w.val, hv w hw⟩, (mem_commonNeighbors G).2 hv⟩

/-- Every vertex of `σ` is a common neighbor of the common neighbors of `σ`. -/
theorem subset_commonNeighbors_commonNeighbors (σ : Finset G.support) :
    σ ⊆ commonNeighbors G (commonNeighbors G σ) := fun w hw =>
  (mem_commonNeighbors G).2 fun _ hu => (((mem_commonNeighbors G).1 hu) w hw).symm

theorem commonNeighbors_antitone {σ τ : Finset G.support} (h : σ ⊆ τ) :
    commonNeighbors G τ ⊆ commonNeighbors G σ := fun _ hv =>
  (mem_commonNeighbors G).2 fun w hw => (mem_commonNeighbors G).1 hv w (h hw)

/-- **Lovász's `ν`** on the vertices of `𝒩₁(G)`: a face `X` of `𝒩(G)` goes to its set of common
neighbors `ν(X)`. This is again a face: it is nonempty because `X` is a face, and every element of
`X` is a common neighbor of `ν(X)`. -/
def nu (X : Face (neighborhoodComplex G)) : Face (neighborhoodComplex G) :=
  ⟨commonNeighbors G X.val, by
    obtain ⟨w, hw⟩ := X.property.1
    exact ⟨commonNeighbors_nonempty G X.property, w.val, fun u hu =>
      (((mem_commonNeighbors G).1 hu) w hw).symm⟩⟩

@[simp]
theorem nu_val (X : Face (neighborhoodComplex G)) : (nu G X).val = commonNeighbors G X.val := rfl

/-- `X ⊆ Y` implies `ν(X) ⊇ ν(Y)`. -/
theorem nu_antitone {X Y : Face (neighborhoodComplex G)} (h : X.val ⊆ Y.val) :
    (nu G Y).val ⊆ (nu G X).val :=
  commonNeighbors_antitone G h

/-- Lovász's identity (1): `ν³ = ν`. -/
theorem nu_nu_nu (X : Face (neighborhoodComplex G)) : nu G (nu G (nu G X)) = nu G X := by
  apply Subtype.ext
  -- `X ⊆ ν²X` gives `ν³X ⊆ νX`; `νX ⊆ ν²(νX)` is the other inclusion.
  exact (commonNeighbors_antitone G (subset_commonNeighbors_commonNeighbors G X.val)).antisymm
    (subset_commonNeighbors_commonNeighbors G _)

open Classical in
/-- `ν` as a simplicial self-map of `𝒩₁(G)`: an order-reversing map sends chains to chains. -/
def nuMap : PreAbstractSimplicialComplex.SimplicialMap
    (neighborhoodSubdivision G).toPreAbstractSimplicialComplex
    (neighborhoodSubdivision G).toPreAbstractSimplicialComplex where
  toFun := nu G
  map_face' := by
    intro ρ hρ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ ⊢
    refine ⟨hρ.1.image _, ?_⟩
    simp only [mem_image]
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact (hρ.2 X hX Y hY).symm.imp (nu_antitone G) (nu_antitone G)

@[simp]
theorem nuMap_apply (X : Face (neighborhoodComplex G)) : nuMap G X = nu G X := rfl

open Classical in
/-- Lovász's `ν̃ : 𝒩̃₁(G) → 𝒩̃₁(G)`, the affine extension of `ν`. -/
def nuReal : C(Realization (neighborhoodSubdivision G), Realization (neighborhoodSubdivision G)) :=
  (nuMap G).realizationMap

/-- Lovász's identity (1) for the realization: `ν̃³ = ν̃`. -/
theorem nuReal_nuReal_nuReal (x : Realization (neighborhoodSubdivision G)) :
    nuReal G (nuReal G (nuReal G x)) = nuReal G x := by
  classical
  have h : (nuMap G).comp ((nuMap G).comp (nuMap G)) = nuMap G := by
    apply DFunLike.coe_injective
    funext X
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, nuMap_apply]
    exact nu_nu_nu G X
  have := congrArg (fun f => f.realizationMap x) h
  simpa only [nuReal, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply] using this

/-! ### The color regions `𝒩̃ᵢ` -/

variable {G} {ι : Type*}

/-- Lovász's `𝒩̃ᵢ`, transported to `𝒩̃₁(G)`: the points whose carrier is a chain of faces of
`𝒩(G)` that all have a common neighbor of color `i`. It is the realization of the subdivision of
the subcomplex `𝒩ᵢ` of faces with a common neighbor of color `i`. -/
def colorRegion (c : G.Coloring ι) (i : ι) : Set (Realization (neighborhoodSubdivision G)) :=
  {x | ∃ v : V, c v = i ∧ ∀ X ∈ x.val.support, ∀ w ∈ X.val, G.Adj v w.val}

omit [Fintype V] in
/-- `𝒩̃ᵢ` is closed (it is the polyhedron of a subcomplex; use
`AbstractSimplicialComplex.isClosed_setOf_support_mem`). -/
theorem isClosed_colorRegion [Finite V] (c : G.Coloring ι) (i : ι) :
    IsClosed (colorRegion c i) := by
  classical
  have := Fintype.ofFinite V
  -- For each `v`, the chains of faces all adjacent to `v` form a subcomplex `P v`.
  let P : V → PreAbstractSimplicialComplex (Face (neighborhoodComplex G)) := fun v =>
    { faces := {ρ | ρ ∈ neighborhoodSubdivision G ∧ ∀ X ∈ ρ, ∀ w ∈ X.val, G.Adj v w.val}
      isRelLowerSet_faces := fun _ ⟨hρ, hv⟩ =>
        ⟨(neighborhoodSubdivision G).isRelLowerSet_faces.prop_of_mem hρ,
          fun _ hsub hne => ⟨(neighborhoodSubdivision G).isRelLowerSet_faces.mem_of_le hρ hsub hne,
            fun X hX => hv X (hsub hX)⟩⟩ }
  have hP : ∀ v, P v ≤ (neighborhoodSubdivision G).toPreAbstractSimplicialComplex :=
    fun _ _ h => h.1
  have : colorRegion c i = ⋃ v ∈ (univ.filter fun v => c v = i),
      {x : Realization (neighborhoodSubdivision G) | x.val.support ∈ P v} := by
    ext x
    simp only [colorRegion, Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and,
      exists_prop]
    exact exists_congr fun v => and_congr_right fun _ =>
      ⟨fun h => ⟨support_mem _ x, h⟩, fun h => h.2⟩
  rw [this]
  exact isClosed_biUnion_finset fun v _ => isClosed_setOf_support_mem (hP v)

omit [Fintype V] in
/-- `𝒩̃(G) = 𝒩̃₁ ∪ ⋯ ∪ 𝒩̃ₖ`: the largest face in the carrier chain has a common neighbor, of some
color. -/
theorem exists_mem_colorRegion (c : G.Coloring ι) (x : Realization (neighborhoodSubdivision G)) :
    ∃ i, x ∈ colorRegion c i := by
  have hx := support_mem _ x
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image x.val.support (fun X => X.val.card)
    ((neighborhoodSubdivision G).isRelLowerSet_faces.prop_of_mem hx)
  obtain ⟨-, v, hv⟩ := X.property
  refine ⟨c v, v, rfl, fun Y hY w hw => hv w ?_⟩
  -- `Y` and `X` are nested; if `X ⊆ Y` then maximality of `|X|` forces `Y = X`.
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
    hx hY hX with h | h
  · exact h hw
  · exact (Finset.eq_of_subset_of_card_le h (hmax Y hY)) ▸ hw

/-- `𝒩̃ᵢ ∩ ν̃(𝒩̃ᵢ) = ∅`: if `x` and `ν̃ x` both lay in `𝒩̃ᵢ`, two adjacent vertices would have
color `i`. Uses `TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap`
(the carrier of `ν̃ x` is the image under `ν` of the carrier of `x`). -/
theorem nuReal_notMem_colorRegion (c : G.Coloring ι) {i : ι}
    {x : Realization (neighborhoodSubdivision G)} (hx : x ∈ colorRegion c i) :
    nuReal G x ∉ colorRegion c i := by
  classical
  obtain ⟨v, hv, hvx⟩ := hx
  rintro ⟨u, hu, hux⟩
  obtain ⟨X, hX⟩ := (neighborhoodSubdivision G).isRelLowerSet_faces.prop_of_mem (support_mem _ x)
  obtain ⟨w, hw⟩ := X.property.1
  -- `v` is a common neighbor of `X`, so `v ∈ ν(X)`, which lies in the carrier of `ν̃ x`.
  have hvν : (⟨v, w.val, hvx X hX w hw⟩ : G.support) ∈ (nu G X).val :=
    (mem_commonNeighbors G).2 fun w' hw' => hvx X hX w' hw'
  have hνX : nu G X ∈ (nuReal G x).val.support := by
    rw [nuReal, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact mem_image_of_mem _ hX
  exact c.valid (hux _ hνX _ hvν) (hu.trans hv.symm)

end Kneser
