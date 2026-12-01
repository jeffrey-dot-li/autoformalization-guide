/-
Copyright (c) 2025 Sebastian Kumar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Kumar
-/
module

public import Kneser.Basic
public import Kneser.BorsukUlam
public import Kneser.KneserCounterExample
public import Kneser.LovaszTheorem2
public import Kneser.LovaszTheorem3

/-!
# Kneser's Conjecture

This file derives Kneser's conjecture from Lovász's Theorems 2 and 3.

## Main Results

* `kneser_conjecture`: The main conjecture - any coloring with k + 1 colors has a monochromatic
  disjoint pair
* `KneserGraph.chromaticNumber`: The chromatic number of KG(n,k) is k + 2

## Proof outline

For `n ≥ 1`, `𝒩(KG(n,k))` is the complex `kneserComplex univ n k` of Theorem 3, up to relabeling
vertices (`nonempty_homeomorph_neighborhoodComplex_kneserGraph`): a set of `n`-subsets has a
common neighbor (an `n`-subset disjoint from all of them) iff its union has at most
`(2n + k) - n = n + k` elements. Theorem 3 makes it `(k - 1)`-connected, and Theorem 2 (with
`m = k`) shows `KG(n,k)` is not `(k + 1)`-colorable.

## References

* L. Lovász, "Kneser's Conjecture, Chromatic Number, and Homotopy",
  Journal of Combinatorial Theory, Series A 25 (1978), 319-324.
-/

@[expose] public noncomputable section

namespace Kneser

instance (n k : ℕ) : Fintype (KneserVertex n k) :=
  inferInstanceAs (Fintype {A : Finset (Fin (2 * n + k)) // A.card = n})

/-- There is an `n`-subset of `Fin (2n + k)` disjoint from `U` iff `|U| ≤ n + k`. -/
theorem exists_card_eq_disjoint_iff {n k : ℕ} (U : Finset (Fin (2 * n + k))) :
    (∃ B : Finset (Fin (2 * n + k)), B.card = n ∧ Disjoint B U) ↔ U.card ≤ n + k := by
  have hc : Uᶜ.card = 2 * n + k - U.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hU : U.card ≤ 2 * n + k := by simpa using U.card_le_univ
  constructor
  · rintro ⟨B, hB, hdisj⟩
    have := Finset.card_le_card (Finset.subset_compl_iff_disjoint_right.2 hdisj)
    omega
  · intro h
    obtain ⟨B, hBU, hB⟩ := Finset.exists_subset_card_eq (s := Uᶜ) (n := n) (by omega)
    exact ⟨B, hB, Finset.subset_compl_iff_disjoint_right.1 hBU⟩

/-- For `n ≥ 1`, disjoint `n`-sets are distinct, so disjointness alone is adjacency in `KG(n,k)`. -/
theorem kneserGraph_adj_iff {n k : ℕ} (hn : 0 < n) {A B : KneserVertex n k} :
    (KneserGraph n k).Adj A B ↔ Disjoint A.val B.val := by
  refine ⟨fun h => h.2, fun h => ⟨fun hAB => ?_, h⟩⟩
  -- `A = B` would make `A` disjoint from itself, hence empty, but `|A| = n ≥ 1`.
  subst hAB
  have hA := A.property
  rw [(Finset.disjoint_self_iff_empty _).1 h, Finset.card_empty] at hA
  omega

/-- Every vertex of `KG(n,k)` has a neighbor when `n ≥ 1`. -/
theorem kneserGraph_mem_support {n k : ℕ} (hn : 0 < n) (A : KneserVertex n k) :
    A ∈ (KneserGraph n k).support := by
  obtain ⟨B, hB, hdisj⟩ := (exists_card_eq_disjoint_iff A.val).2
    (by rw [A.property]; omega)
  exact ⟨⟨B, hB⟩, (kneserGraph_adj_iff hn).2 hdisj.symm⟩

/-- The vertices of `𝒩(KG(n,k))` as `n`-subsets of `Fin (2n + k)`. -/
def supportToNSubsets {n k : ℕ} (A : (KneserGraph n k).support) :
    nSubsets (Finset.univ : Finset (Fin (2 * n + k))) n :=
  ⟨A.val.val, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, A.val.property⟩⟩

/-- An `n`-subset of `Fin (2n + k)` as a vertex of `𝒩(KG(n,k))`. -/
def nSubsetsToSupport {n k : ℕ} (hn : 0 < n)
    (A : nSubsets (Finset.univ : Finset (Fin (2 * n + k))) n) : (KneserGraph n k).support :=
  ⟨⟨A.val, (Finset.mem_powersetCard.1 A.property).2⟩, kneserGraph_mem_support hn _⟩

/-- A set of vertices of `KG(n,k)` has a common neighbor iff its union has at most `n + k`
elements. -/
theorem mem_neighborhoodComplex_kneserGraph_iff {n k : ℕ} (hn : 0 < n)
    {σ : Finset (KneserGraph n k).support} :
    σ ∈ neighborhoodComplex (KneserGraph n k) ↔
      σ.image supportToNSubsets ∈ kneserComplex Finset.univ n k := by
  rw [mem_neighborhoodComplex, mem_kneserComplex, Finset.image_nonempty]
  refine and_congr_right fun _ => ?_
  have hU : kneserUnion (σ.image supportToNSubsets) = σ.biUnion fun w => w.val.val := by
    rw [kneserUnion, Finset.image_biUnion]; rfl
  rw [hU, ← exists_card_eq_disjoint_iff]
  simp only [kneserGraph_adj_iff hn, Finset.disjoint_biUnion_right]
  exact ⟨fun ⟨v, hv⟩ => ⟨v.val, v.property, hv⟩, fun ⟨B, hB, hv⟩ => ⟨⟨B, hB⟩, hv⟩⟩

/-- For `n ≥ 1`, the neighborhood complex of `KG(n,k)` is Lovász's complex of Theorem 3 on the
ground set `Fin (2n + k)`. Every vertex has a neighbor, so `KG(n,k).support` is everything, and
`KneserVertex n k ≃ nSubsets univ n` carries faces to faces in both directions; conclude with
`PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph`. -/
theorem nonempty_homeomorph_neighborhoodComplex_kneserGraph (n k : ℕ) (hn : 0 < n) :
    Nonempty (AbstractSimplicialComplex.Realization (neighborhoodComplex (KneserGraph n k)) ≃ₜ
      AbstractSimplicialComplex.Realization
        (kneserComplex (Finset.univ : Finset (Fin (2 * n + k))) n k)) := by
  classical
  have hKN : ∀ A, supportToNSubsets (nSubsetsToSupport (k := k) hn A) = A := fun _ => rfl
  have hNK : ∀ A, nSubsetsToSupport hn (supportToNSubsets (n := n) (k := k) A) = A :=
    fun _ => rfl
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (neighborhoodComplex (KneserGraph n k)).toPreAbstractSimplicialComplex
      (kneserComplex (Finset.univ : Finset (Fin (2 * n + k))) n k).toPreAbstractSimplicialComplex :=
    ⟨supportToNSubsets, fun _ hσ => (mem_neighborhoodComplex_kneserGraph_iff hn).1 hσ⟩
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (kneserComplex (Finset.univ : Finset (Fin (2 * n + k))) n k).toPreAbstractSimplicialComplex
      (neighborhoodComplex (KneserGraph n k)).toPreAbstractSimplicialComplex :=
    ⟨nSubsetsToSupport hn, fun τ hτ => by
      refine (mem_neighborhoodComplex_kneserGraph_iff hn).2 ?_
      rwa [Finset.image_image, show supportToNSubsets ∘ nSubsetsToSupport hn = id from
        funext hKN, Finset.image_id]⟩
  exact ⟨f.realizationHomeomorph g (DFunLike.ext _ _ fun A => by simpa [f, g] using hNK A)
    (DFunLike.ext _ _ fun B => by simpa [f, g] using hKN B)⟩

variable {α : Type*} [DecidableEq α]

/-! ### Kneser's Conjecture -/

/-- The Kneser graph is not (k+1)-colorable when n ≥ 1.
This is the lower bound, equivalent to `kneser_conjecture`. -/
theorem KneserGraph.not_colorable (n k : ℕ) (hn : 0 < n) :
    ¬ (KneserGraph n k).Colorable (k + 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_neighborhoodComplex_kneserGraph n k hn
  exact lovasz_theorem2 _
    ((lovasz_theorem3 Finset.univ n k (by simp; omega)).of_homeomorph e.symm)

omit [DecidableEq α] in
/-- Transport from `KG(n,k)` to the `n`-subsets of any `(2n + k)`-element set: a coloring without a
monochromatic disjoint pair would give a proper `(k + 1)`-coloring of `KG(n,k)`, via an
equivalence `S ≃ Fin (2n + k)`. -/
theorem exists_monochromatic_disjoint_of_not_colorable {n k : ℕ} {S : Finset α}
    (hS : S.card = 2 * n + k) (coloring : nSubsets S n → Fin (k + 1))
    (h : ¬ (KneserGraph n k).Colorable (k + 1)) :
    ∃ (A : nSubsets S n) (B : nSubsets S n),
      coloring A = coloring B ∧ Disjoint A.val B.val ∧ A ≠ B := by
  classical
  -- `S ≃ Fin (2n + k)`, as an embedding `Fin (2n + k) ↪ α` onto `S`.
  let e : Fin (2 * n + k) ↪ α :=
    ((S.equivFinOfCardEq hS).symm.toEmbedding).trans (Function.Embedding.subtype _)
  have he : ∀ i, e i ∈ S := fun i => ((S.equivFinOfCardEq hS).symm i).property
  let f : KneserVertex n k → nSubsets S n := fun A =>
    ⟨A.val.map e, Finset.mem_powersetCard.2 ⟨fun _ ha => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
      exact he i, by rw [Finset.card_map, A.property]⟩⟩
  by_contra hne
  push Not at hne
  refine h ⟨SimpleGraph.Coloring.mk (fun A => coloring (f A)) fun {A B} hAB hc => ?_⟩
  obtain ⟨hAB, hdisj⟩ := hAB
  refine hAB (Subtype.ext (Finset.map_injective e (congrArg Subtype.val
    (hne (f A) (f B) hc ((Finset.disjoint_map e).2 hdisj)))))

omit [DecidableEq α] in
/-- **Kneser's Conjecture (Set-Theoretic Formulation)**: If we partition the n-subsets of a
(2n + k)-element set into k + 1 classes, then one of the classes contains two disjoint n-subsets.

Equivalently: any coloring of n-subsets with k + 1 colors has a monochromatic disjoint pair. -/
theorem kneser_conjecture {n k : ℕ} (hn : 0 < n) (S : Finset α) (hS : S.card = 2 * n + k)
    (coloring : nSubsets S n → Fin (k + 1)) :
    ∃ (A : nSubsets S n) (B : nSubsets S n),
      coloring A = coloring B ∧ Disjoint A.val B.val ∧ A ≠ B :=
  exists_monochromatic_disjoint_of_not_colorable hS coloring (KneserGraph.not_colorable n k hn)

/-- **Kneser's Conjecture (Chromatic Number)**: The chromatic number of the Kneser graph
KG(n,k) is exactly k + 2 for n ≥ 1.

This was conjectured by Kneser in 1955 and proved by Lovász in 1978 using
the Borsuk-Ulam theorem. -/
theorem KneserGraph.chromaticNumber (n k : ℕ) (hn : 0 < n) :
    (KneserGraph n k).chromaticNumber = k + 2 := by
  rw [show (k + 2 : ℕ∞) = ↑(k + 1) + 1 by norm_cast]
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨KneserGraph.colorable n k, KneserGraph.not_colorable n k hn⟩

/-- The chromatic number being k+2 implies not (k+1)-colorable. -/
theorem KneserGraph.not_colorable_of_chromaticNumber (n k : ℕ)
    (h : (KneserGraph n k).chromaticNumber = k + 2) :
    ¬ (KneserGraph n k).Colorable (k + 1) := by
  rw [show (k + 2 : ℕ∞) = ↑(k + 1) + 1 by norm_cast] at h
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable] at h
  exact h.2

end Kneser
