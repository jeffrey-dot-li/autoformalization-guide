/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.AlgebraicTopology.Sphere.PointedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Induction
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

/-!
# Connectivity of spaces, in Lovász's indexing

Lovász calls a space `T` *`n`-connected* if every map `Sʳ → T` extends over the ball `Bʳ⁺¹` for
`r = 0, …, n`. The paper needs `n = -1` (for `k = 0` in Theorem 3, "`(k - 1)`-connected"), which
`ℕ` cannot express, so we shift the index by one: `ConnectedBelow X m` says that `X` is
`(m - 1)`-connected, i.e. nonempty with `πⱼ(X, x)` trivial for every `j < m` and every `x`.
`ConnectedBelow X 0` is nonemptiness and `ConnectedBelow X 1` is path-connectedness.

TauCeti has no space-level predicate: its `ContinuousMap.IsNConnected` is for maps, and its
Hurewicz theorems state the hypothesis inline as `∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k)
X x)`. Our definition is that hypothesis, quantified over all base points.

The ball-extension form used by Lovász is `ConnectedBelow.exists_extension_closedBall`, which is
TauCeti's `ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup` combined with
`ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`.

## Main declarations

* `Kneser.ConnectedBelow`: the predicate.
* `Kneser.ConnectedBelow.of_homeomorph`: invariance under homeomorphism.
* `Kneser.ConnectedBelow.exists_extension_closedBall`: maps `Sʳ → X` extend over `Bʳ⁺¹`.
* `Kneser.connectedBelow_of_nullhomotopic_skeleton`: if the inclusion of the `m`-skeleton of a
  simplicial complex is null-homotopic, the complex is `m`-connected.
* `Kneser.exists_carried_map`: the carrier lemma (a map can be built simplex by simplex when the
  carrier of each `r`-simplex is `(r - 1)`-connected).
-/

@[expose] public noncomputable section

open Metric TauCeti.SetLike AbstractSimplicialComplex

namespace Kneser

/-- `ConnectedBelow X m`: the space `X` is `(m - 1)`-connected in Lovász's sense, i.e. it is
nonempty and `πⱼ(X, x)` is trivial for every `j < m` and every base point `x`. -/
def ConnectedBelow (X : Type*) [TopologicalSpace X] (m : ℕ) : Prop :=
  Nonempty X ∧ ∀ j < m, ∀ x : X, Subsingleton (HomotopyGroup (Fin j) X x)

namespace ConnectedBelow

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}

theorem mono (h : ConnectedBelow X m) {m' : ℕ} (hm : m' ≤ m) : ConnectedBelow X m' :=
  ⟨h.1, fun j hj x => h.2 j (hj.trans_le hm) x⟩

/-- Connectivity is invariant under homeomorphism. -/
theorem of_homeomorph (h : ConnectedBelow X m) (e : X ≃ₜ Y) : ConnectedBelow Y m := by
  refine ⟨h.1.map e, fun j hj y => ?_⟩
  have := h.2 j hj (e.symm y)
  exact (HomotopyGroup.homeomorphEquivOfEq e (e.apply_symm_apply y)).symm.subsingleton

/-- `ConnectedBelow X 1` is path-connectedness. -/
theorem one_iff : ConnectedBelow X 1 ↔ PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  constructor
  · rintro ⟨⟨x⟩, h⟩
    have := h 0 one_pos x
    exact ⟨⟨ZerothHomotopy.mk x⟩,
      (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).symm.subsingleton⟩
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨⟨Quotient.out x⟩, fun j hj y => ?_⟩
    obtain rfl : j = 0 := by omega
    exact (HomotopyGroup.pi0EquivZerothHomotopy (x := y)).subsingleton

/-- A nonempty contractible space is `m`-connected for every `m`. -/
theorem of_contractibleSpace [ContractibleSpace X] (m : ℕ) : ConnectedBelow X m := by
  have hpc := one_iff.2 (inferInstance : PathConnectedSpace X)
  refine ⟨hpc.1, fun j _ x => ?_⟩
  rcases j with _ | j
  · exact hpc.2 0 one_pos x
  · -- Every map into `X` is null-homotopic, since `id_X` is.
    exact TauCeti.subsingleton_homotopyGroup_of_compact_nullhomotopic (Fin (j + 1)) x
      fun f => (id_nullhomotopic X).comp_left f

/-- **Lovász's form of connectivity.** If `X` is `r`-connected, every map from the unit sphere
`Sʳ ⊆ ℝʳ⁺¹` to `X` extends over the closed unit ball. For `r ≥ 1` this is
`ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup` followed by
`ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`; for `r = 0` it is
path-connectedness. -/
theorem exists_extension_closedBall {r : ℕ} (h : ConnectedBelow X (r + 1))
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, X)) :
    ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, X),
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1,
        g ⟨y, sphere_subset_closedBall y.property⟩ = f y := by
  rcases r with _ | r
  · -- `S⁰ = {±1}` and `B¹ = [-1, 1]`: run along a path from `f(-1)` to `f(1)`.
    have : PathConnectedSpace X := one_iff.1 h
    have hpt : ∀ s : ℝ, |s| = 1 →
        EuclideanSpace.single (0 : Fin 1) s ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      fun s hs => by simpa [EuclideanSpace.single, PiLp.norm_single] using hs
    let a : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨_, hpt (-1) (by simp)⟩
    let b : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨_, hpt 1 (by simp)⟩
    let γ := PathConnectedSpace.somePath (f a) (f b)
    have hcoord : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, |y.val 0| ≤ 1 := by
      intro y
      have hy := mem_closedBall_zero_iff.1 y.property
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] at hy
      exact hy
    have hmem : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (y.val 0 + 1) / 2 ∈ unitInterval := fun y => by
      have := abs_le.1 (hcoord y)
      constructor <;> linarith
    let t : C(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, unitInterval) :=
      ⟨fun y => ⟨(y.val 0 + 1) / 2, hmem y⟩,
        ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtypeVal).add
          continuous_const).div_const _).subtype_mk hmem⟩
    refine ⟨γ.toContinuousMap.comp t, fun y => ?_⟩
    -- A point of `S⁰` is `a` or `b`.
    have hy : |y.val 0| = 1 := by
      have := mem_sphere_zero_iff_norm.1 y.property
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] at this
    have hyext : ∀ s, y.val 0 = s → y.val = EuclideanSpace.single (0 : Fin 1) s := fun s hs => by
      ext i
      fin_cases i
      simpa using hs
    rcases abs_eq (zero_le_one' ℝ) |>.1 hy with h1 | h1
    · obtain rfl : y = b := Subtype.ext (hyext 1 h1)
      simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, t]
      convert γ.target using 2
      apply Subtype.ext
      change ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 + 1) / 2 = (1 : ℝ)
      norm_num
    · obtain rfl : y = a := Subtype.ext (hyext (-1) h1)
      simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, t]
      convert γ.source using 2
      apply Subtype.ext
      change ((EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 + 1) / 2 = (0 : ℝ)
      norm_num
  · obtain ⟨x⟩ := h.1
    refine (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall f).1 ?_
    exact ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup f
      (h.2 (r + 1) (by omega) _)

/-- Maps from the unit sphere of `ℝⁿ` with the sup norm (the boundary spheres of TauCeti's CW
cells) into an `(n - 1)`-connected space are null-homotopic. -/
theorem nullhomotopic_supSphere {n : ℕ} (h : ConnectedBelow X n)
    (g : C(sphere (0 : Fin n → ℝ) 1, X)) : g.Nullhomotopic := by
  obtain ⟨x⟩ := h.1
  rcases n with _ | r
  · -- `S⁻¹` is empty.
    have : IsEmpty (sphere (0 : Fin 0 → ℝ) 1) := ⟨fun y => by
      have := mem_sphere_zero_iff_norm.1 y.property
      rw [Subsingleton.elim (y : Fin 0 → ℝ) 0, norm_zero] at this
      exact zero_ne_one this⟩
    exact ⟨x, (ContinuousMap.ext fun y => isEmptyElim y : g = ContinuousMap.const _ x) ▸
      ContinuousMap.Homotopic.refl _⟩
  · -- Transport to the Euclidean sphere and extend over the ball there.
    let e := TauCeti.sphereHomeomorphOfFinrankEq (E := EuclideanSpace ℝ (Fin (r + 1)))
      (F := Fin (r + 1) → ℝ) (by simp)
    obtain ⟨G, hG⟩ := h.exists_extension_closedBall (g.comp ⟨e, e.continuous⟩)
    have := ((ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨G, hG⟩).comp_left
      ⟨e.symm, e.symm.continuous⟩
    convert this using 1
    ext y
    simp

end ConnectedBelow

variable {α β : Type*}

/-- **Skeleton criterion.** If the inclusion of the `m`-skeleton of a (nonempty) simplicial
complex into the complex is null-homotopic, then the complex is `m`-connected.

Proof plan: the inclusion is `m`-connected (`TauCeti.isNConnected_inclusion_skeletonLT` for
`realizationCWComplex`, whose `skeletonLT (m + 1)` is the realized `m`-skeleton by
`skeletonLT_realizationCWComplex`), so it is surjective on `πⱼ` for `j ≤ m`; a null-homotopic map
is trivial on `πⱼ`. -/
theorem connectedBelow_of_nullhomotopic_skeleton [Nonempty α] (K : AbstractSimplicialComplex α)
    (m : ℕ)
    (h : (⟨realizationMap (K.skeleton_le m), continuous_realizationMap _⟩ :
      C(Realization (K.skeleton m), Realization K)).Nullhomotopic) :
    ConnectedBelow (Realization K) (m + 1) := by
  classical
  -- Any linear order on the vertices gives TauCeti's CW structure on `|K|`.
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  set A : Set (Realization K) := {x | x.val.support.card ≤ m + 1}
  have hA : (Topology.RelCWComplex.skeletonLT (Set.univ : Set (Realization K)) (m + 1) :
      Set (Realization K)) = A := by
    rw [skeletonLT_realizationCWComplex]
    ext x
    simp only [Set.mem_ofPred_eq, A]
    exact_mod_cast Iff.rfl
  have hconn := TauCeti.isNConnected_inclusion_skeletonLT hA (Set.subset_univ A)
  let incl := ContinuousMap.inclusion (Set.subset_univ A)
  -- `A` is the image of the realized skeleton, so the inclusion `A ↪ |K|` is null-homotopic.
  have hemb := isClosedEmbedding_realizationMap (K.skeleton_le m)
  have hrange : Set.range (realizationMap (K.skeleton_le m)) = A :=
    range_realizationMap_skeleton K m
  have hmemr : ∀ a : A, a.val ∈ Set.range (realizationMap (K.skeleton_le m)) := fun a => by
    rw [hrange]; exact a.property
  let g : C(A, Realization (K.skeleton m)) :=
    ⟨fun a => hemb.toIsEmbedding.toHomeomorph.symm ⟨a.val, hmemr a⟩,
      hemb.toIsEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtypeVal.subtype_mk hmemr)⟩
  have hnull : incl.Nullhomotopic := by
    have := (h.comp_left g).comp_right
      ⟨(Homeomorph.Set.univ (Realization K)).symm, Homeomorph.continuous _⟩
    convert this using 1
    refine ContinuousMap.ext fun a => Subtype.ext ?_
    exact (congrArg Subtype.val (hemb.toIsEmbedding.toHomeomorph.apply_symm_apply
      ⟨a.val, hmemr a⟩)).symm
  obtain ⟨c, ⟨H⟩⟩ := hnull
  -- Every point of `univ` is joined to the base point `c`.
  have hjoin : ∀ q, Joined q c := by
    intro q
    obtain ⟨a, ha⟩ := hconn.exists_joined q
    exact ha.symm.trans ⟨H.evalAt a⟩
  obtain ⟨v⟩ := ‹Nonempty α›
  refine ⟨⟨vertex K v⟩, fun j hj y => ?_⟩
  -- Work in `univ`, homeomorphic to `|K|`.
  let e := Homeomorph.Set.univ (Realization K)
  suffices hU : ∀ q, Subsingleton (HomotopyGroup (Fin j) (Set.univ : Set (Realization K)) q) by
    have := hU (e.symm y)
    exact (HomotopyGroup.homeomorphEquivOfEq e (e.apply_symm_apply y)).symm.subsingleton
  intro q
  rcases j with _ | j
  · have : PathConnectedSpace (Set.univ : Set (Realization K)) :=
      ⟨⟨c⟩, fun p q => (hjoin p).trans (hjoin q).symm⟩
    exact (ConnectedBelow.one_iff.2 this).2 0 one_pos q
  · obtain ⟨a, ha⟩ := hconn.exists_joined q
    -- Move the base point to `incl a`, where `π_{j+1}(A) → π_{j+1}(|K|)` is onto and trivial.
    refine (TauCeti.homotopyGroupEquivOfPath (N := Fin (j + 1)) ha.somePath).subsingleton_congr.1 ?_
    refine ⟨fun b₁ b₂ => ?_⟩
    obtain ⟨a₁, rfl⟩ := hconn.surjective (j + 1) (by omega) a b₁
    obtain ⟨a₂, rfl⟩ := hconn.surjective (j + 1) (by omega) a b₂
    rw [HomotopyGroup.map_eq_one_of_nullhomotopic ⟨c, ⟨H⟩⟩ rfl,
      HomotopyGroup.map_eq_one_of_nullhomotopic ⟨c, ⟨H⟩⟩ rfl]

-- TODO(guide): the carrier lemma was the step we expected to be hardest, and it went through
-- TauCeti's CW machinery rather than a hand-made induction over simplices. Three adapters were
-- needed: an arbitrary well-order on the vertices (`realizationCWComplex` needs `LinearOrder`,
-- although the realization does not depend on it), `sphereHomeomorphOfFinrankEq` (CW cells are
-- sup-norm balls, our connectivity lemma is about Euclidean spheres), and
-- `restrictRealizationHomeomorph` to read the carrier condition as a map into a subcomplex.
/-- **Carrier lemma.** Let `s` assign to each face `σ` of a finite complex `K` a set `s σ` of
vertices of `L`, monotone in `σ`, such that the subcomplex of `L` induced on `s σ` is
`(dim σ - 1)`-connected (`dim σ = card σ - 1`). Then there is a map `|K| → |L|` sending each point
into the subcomplex induced on `s` of its carrier.

This is the step "extend `ψ` over the interior of `Ã`" of Lovász's proof of Theorem 3, done for all
simplices at once: induct on skeleta, and extend over each closed simplex (homeomorphic to a ball,
`PreAbstractSimplicialComplex.nonempty_homeomorph_simplex_closedBall`) using
`ConnectedBelow.exists_extension_closedBall`. -/
theorem exists_carried_map [Finite α] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (s : Face K → Set β)
    (hs : ∀ σ τ : Face K, σ.val ⊆ τ.val → s σ ⊆ s τ)
    (hconn : ∀ σ : Face K, ConnectedBelow (Realization (L.restrict (s σ))) (σ.val.card - 1)) :
    ∃ ψ : C(Realization K, Realization L),
      ∀ x, ((ψ x).val.support : Set β) ⊆ s (carrier K x) := by
  classical
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  -- Stage `m` of the CW filtration is the set of points with at most `m` nonzero coordinates.
  have hskel : ∀ (m : ℕ) (x : Realization K),
      x ∈ (Topology.RelCWComplex.skeletonLT (Set.univ : Set (Realization K)) (m : ℕ∞) :
        Set (Realization K)) ↔ x.val.support.card ≤ m := by
    intro m x
    rw [skeletonLT_realizationCWComplex]
    exact_mod_cast Iff.rfl
  have hcarrier_ne : ∀ x : Realization K, 0 < x.val.support.card := fun x =>
    Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem (support_mem K x))
  -- A map on stage `m` is *carried* if it sends each point into `s` of its carrier.
  let Good : ∀ m : ℕ, C(Unit × (Topology.RelCWComplex.skeletonLT (Set.univ : Set (Realization K))
      (m : ℕ∞) : Set (Realization K)), Realization L) → Prop :=
    fun m F => ∀ x hx, ((F ((), ⟨x, hx⟩)).val.support : Set β) ⊆ s (carrier K x)
  -- Stage `0` is empty.
  have base : ∃ F, Good 0 F := by
    have : IsEmpty (Unit × (Topology.RelCWComplex.skeletonLT (Set.univ : Set (Realization K))
        ((0 : ℕ) : ℕ∞) : Set (Realization K))) :=
      ⟨fun p => (hcarrier_ne p.2.val).ne' (Nat.le_zero.1 ((hskel 0 _).1 p.2.property))⟩
    exact ⟨⟨isEmptyElim, ⟨fun _ _ => by convert isOpen_empty; exact Set.eq_empty_of_isEmpty _⟩⟩,
      fun x hx => absurd ((hskel 0 x).1 hx) (by have := hcarrier_ne x; omega)⟩
  -- Extend a carried map over the `m`-cells: each cell's boundary lies in the subcomplex of `L`
  -- on `s σ`, which is `(m - 1)`-connected, so the boundary map extends over the ball there.
  have step : ∀ (m : ℕ) (F : C(Unit × (Topology.RelCWComplex.skeletonLT
      (Set.univ : Set (Realization K)) (m : ℕ∞) : Set (Realization K)), Realization L)),
      Good m F → ∃ F' : C(Unit × (Topology.RelCWComplex.skeletonLT
        (Set.univ : Set (Realization K)) ((m + 1 : ℕ) : ℕ∞) : Set (Realization K)), Realization L),
        Good (m + 1) F' ∧ ∀ z (x : Realization K) (hx : x ∈ (Topology.RelCWComplex.skeletonLT
          (Set.univ : Set (Realization K)) (m : ℕ∞) : Set (Realization K))),
          F' (z, ⟨x, Topology.RelCWComplex.skeletonLT_mono
            (by exact_mod_cast m.le_succ) hx⟩) = F (z, ⟨x, hx⟩) := by
    intro m F hF
    have hext : ∀ c : Topology.RelCWComplex.cell (Set.univ : Set (Realization K)) m,
        ∃ Kc : C(Unit × closedBall (0 : Fin m → ℝ) 1, Realization L),
          (∀ z (y : closedBall (0 : Fin m → ℝ) 1) (hy : (y : Fin m → ℝ) ∈ sphere 0 1),
            Kc (z, y) = F (z, ⟨Topology.RelCWComplex.map m c y,
              Topology.RelCWComplex.cellFrontier_subset_skeletonLT m c ⟨y, hy, rfl⟩⟩)) ∧
          ∀ p, ((Kc p).val.support : Set β) ⊆ s (realizationCellEquiv K m c).val := by
      intro c
      set σ : Face K := (realizationCellEquiv K m c).val
      have hσ : σ.val.card = m + 1 := (realizationCellEquiv K m c).property
      -- Boundary points of the cell are carried by faces of `σ`.
      have hbd : ∀ y : sphere (0 : Fin m → ℝ) 1,
          ((F ((), ⟨Topology.RelCWComplex.map m c y,
            Topology.RelCWComplex.cellFrontier_subset_skeletonLT m c
              ⟨y, y.property, rfl⟩⟩)).val.support : Set β) ⊆
            s σ := by
        intro y
        refine (hF _ _).trans (hs _ _ ?_)
        have hmem : Topology.RelCWComplex.map m c y ∈
            Topology.RelCWComplex.closedCell m c := ⟨y, sphere_subset_closedBall y.property, rfl⟩
        have := closedCell_realizationCellEquiv_symm K (realizationCellEquiv K m c)
        rw [Equiv.symm_apply_apply] at this
        rw [carrier_val]
        exact (this ▸ hmem : _)
      let e := restrictRealizationHomeomorph L (s σ)
      let g : C(sphere (0 : Fin m → ℝ) 1, Realization (L.restrict (s σ))) :=
        ⟨fun y => e.symm ⟨F ((), ⟨Topology.RelCWComplex.map m c y,
            Topology.RelCWComplex.cellFrontier_subset_skeletonLT m c ⟨y, y.property, rfl⟩⟩), hbd y⟩,
          e.symm.continuous.comp ((F.continuous.comp (continuous_const.prodMk
            (((Topology.RelCWComplex.continuousOn m c).comp_continuous continuous_subtypeVal
              fun y => sphere_subset_closedBall y.property).subtype_mk _))).subtype_mk _)⟩
      have hg : g.Nullhomotopic :=
        (hσ ▸ hconn σ : ConnectedBelow _ (m + 1 - 1)).nullhomotopic_supSphere g
      obtain ⟨G, hG⟩ := (g.nullhomotopic_iff_exists_extension_closedBall).1 hg
      refine ⟨⟨fun p => (e (G p.2)).val, continuous_subtypeVal.comp
        (e.continuous.comp (G.continuous.comp continuous_snd))⟩, fun z y hy => ?_,
        fun p => (e (G p.2)).property⟩
      have := hG ⟨y, hy⟩
      simp only [ContinuousMap.coe_mk]
      rw [this]
      simp only [g, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    choose Kc hKc hKs using hext
    obtain ⟨F', hF'1, hF'2⟩ := TauCeti.exists_continuousMap_prod_skeletonLT_succ F Kc hKc
    refine ⟨F', fun x hx => ?_, hF'1⟩
    rcases Nat.lt_or_ge x.val.support.card (m + 1) with hlt | hge
    · have hxm := (hskel m x).2 (by omega)
      rw [hF'1 () x hxm]
      exact hF x hxm
    · -- `x` lies in the open cell of its carrier, a face with `m + 1` vertices.
      have hcard : x.val.support.card = m + 1 := le_antisymm ((hskel (m + 1) x).1 hx) hge
      let c : RealizationCell K m := ⟨carrier K x, by rw [carrier_val]; exact hcard⟩
      have hmem : x ∈ Topology.RelCWComplex.closedCell m ((realizationCellEquiv K m).symm c) := by
        rw [closedCell_realizationCellEquiv_symm]
        exact (carrier_val K x).ge
      obtain ⟨y, hy, hyx⟩ := hmem
      rw [show (⟨x, hx⟩ : (Topology.RelCWComplex.skeletonLT (Set.univ : Set (Realization K))
            ((m + 1 : ℕ) : ℕ∞) : Set (Realization K))) =
          ⟨_, TauCeti.map_mem_skeletonLT_succ _ (mem_closedBall_zero_iff.1 hy)⟩ from
            Subtype.ext hyx.symm,
        hF'2 _ () ⟨y, hy⟩]
      simpa only [Equiv.apply_symm_apply] using hKs ((realizationCellEquiv K m).symm c) _
  -- Iterate the extension through all skeleta and glue.
  let seq : ∀ j : ℕ, {F : C(Unit × (Topology.RelCWComplex.skeletonLT
      (Set.univ : Set (Realization K)) ((0 + j : ℕ) : ℕ∞) : Set (Realization K)), Realization L) //
      Good (0 + j) F} := fun j =>
    Nat.rec ⟨base.choose, base.choose_spec⟩
      (fun j F => ⟨(step (0 + j) F.val F.property).choose,
        (step (0 + j) F.val F.property).choose_spec.1⟩) j
  obtain ⟨G, hG⟩ := TauCeti.exists_continuousMap_prod_complex_of_skeletonLT
    (k := 0) (fun j => (seq j).val) fun j z x hx =>
      (step (0 + j) _ (seq j).property).choose_spec.2 z x hx
  refine ⟨⟨fun x => G ((), ⟨x, Set.mem_univ x⟩), G.continuous.comp
    (continuous_const.prodMk (continuous_id.subtype_mk _))⟩, fun x => ?_⟩
  have hx : x ∈ (Topology.RelCWComplex.skeletonLT (Set.univ : Set (Realization K))
      ((0 + x.val.support.card : ℕ) : ℕ∞) : Set (Realization K)) :=
    (hskel _ x).2 (by omega)
  have := hG x.val.support.card () x hx
  simp only [ContinuousMap.coe_mk]
  rw [this]
  exact (seq _).property x hx

end Kneser
