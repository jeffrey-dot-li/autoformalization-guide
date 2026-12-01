/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import Kneser.Basic
public import Kneser.Connectivity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation

/-!
# Lovász's Theorem 3: connectivity of the Kneser complex

> **Theorem 3.** Let `S` be a finite set and `n, k` natural numbers. Consider the simplicial
> complex `𝒦` whose vertices are the `n`-subsets of `S` and whose simplices are those sets
> `A₀, …, Aₘ` of `n`-subsets for which `|A₀ ∪ ⋯ ∪ Aₘ| ≤ n + k`. Then `𝒦` is `(k - 1)`-connected.

In the shifted indexing of `Kneser.ConnectedBelow` this is `ConnectedBelow |𝒦| k`.

We add the hypothesis `n ≤ |S|`. Without it `𝒦` has no vertices, and an empty space is not
`(-1)`-connected; the paper's base case ("for `|S| ≤ n + k` … `𝒦` is a simplex") silently assumes
`𝒦` is nonempty. The application has `|S| = 2n + k`.

## Proof outline (Lovász §3), by strong induction on `|S|`, for all `k` at once

* `|S| ≤ n + k`: `𝒦` is the full simplex (`kneserComplex_eq_top`), which is contractible.
* `|S| > n + k`, `k ≥ 1`. The crowded simplices (`|U(A)| < n + k`) form exactly
  `kneserComplex S n (k - 1)`, a subcomplex `𝒦'` of `𝒦` on the same vertices.
  1. `exists_skeleton_deformation`: the realized `(k - 1)`-skeleton `𝒦₀` maps into `𝒦'` by a map
     `ψ` homotopic in `𝒦` to the inclusion. Built by `Kneser.exists_carried_map`, carrying each
     simplex `A` into the crowded simplices on the `n`-subsets of `U(A)`, which is
     `kneserComplex (U A) n (k - 1)` (`kneserComplex_restrict_homeomorph`) and is
     `(k - 2)`-connected by the induction hypothesis, since `|U(A)| ≤ n + k < |S|`.
  2. `nullhomotopic_crowded_inclusion`: `𝒦'` is contractible in `𝒦`, by composing the swap maps
     `φᵤᵥ` (`swap`), each contiguous to the identity in `𝒦` (`swap_contiguous`, Lovász's `(**)`).
  3. `Kneser.connectedBelow_of_nullhomotopic_skeleton` concludes.
* `|S| > n + k`, `k = 0`: `ConnectedBelow _ 0` is nonemptiness.
-/

@[expose] public noncomputable section

open Finset AbstractSimplicialComplex TauCeti.SetLike

namespace Kneser

variable {α : Type*} [DecidableEq α]

/-- The union `U(A) = A₀ ∪ ⋯ ∪ Aₘ` of a set of `n`-subsets. -/
def kneserUnion {S : Finset α} {n : ℕ} (σ : Finset (nSubsets S n)) : Finset α :=
  σ.biUnion fun A => A.val

/-- Lovász's complex `𝒦` of Theorem 3: vertices are the `n`-subsets of `S`; a nonempty set of them
is a simplex when its union has at most `n + k` elements. -/
def kneserComplex (S : Finset α) (n k : ℕ) : AbstractSimplicialComplex (nSubsets S n) where
  faces := {σ | σ.Nonempty ∧ (kneserUnion σ).card ≤ n + k}
  isRelLowerSet_faces := fun _ ⟨hne, hcard⟩ =>
    ⟨hne, fun _ hts htne =>
      ⟨htne, (card_le_card (biUnion_subset_biUnion_of_subset_left _ hts)).trans hcard⟩⟩
  singleton_mem A := by
    refine ⟨singleton_nonempty _, ?_⟩
    have := (mem_powersetCard.1 A.property).2
    simp [kneserUnion, this]

@[simp]
theorem mem_kneserComplex {S : Finset α} {n k : ℕ} {σ : Finset (nSubsets S n)} :
    σ ∈ kneserComplex S n k ↔ σ.Nonempty ∧ (kneserUnion σ).card ≤ n + k :=
  Iff.rfl

theorem kneserComplex_mono (S : Finset α) (n : ℕ) {k k' : ℕ} (h : k ≤ k') :
    kneserComplex S n k ≤ kneserComplex S n k' :=
  fun _ ⟨hne, hcard⟩ => ⟨hne, hcard.trans (by omega)⟩

/-- Base case: when `|S| ≤ n + k`, every nonempty set of `n`-subsets is a simplex. -/
theorem kneserComplex_eq_top {S : Finset α} {n k : ℕ} (h : S.card ≤ n + k) :
    kneserComplex S n k = ⊤ := by
  refine le_antisymm le_top fun σ hσ => ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.1 hσ, ?_⟩
  refine (card_le_card (biUnion_subset.2 fun A _ => ?_)).trans h
  exact (mem_powersetCard.1 A.property).1

/-- The base case of the induction: the full simplex is `(k - 1)`-connected (indeed contractible)
when it has a vertex. -/
theorem connectedBelow_kneserComplex_of_card_le {S : Finset α} {n k : ℕ} (hS : n ≤ S.card)
    (h : S.card ≤ n + k) (m : ℕ) : ConnectedBelow (Realization (kneserComplex S n k)) m := by
  obtain ⟨A⟩ : Nonempty (nSubsets S n) := ((powersetCard_nonempty (s := S)).2 hS).to_subtype
  have hcone : PreAbstractSimplicialComplex.IsCone
      (kneserComplex S n k).toPreAbstractSimplicialComplex A := by
    rw [kneserComplex_eq_top h]
    exact ⟨singleton_nonempty _, fun σ _ => insert_nonempty _ _⟩
  have := contractibleSpace_realization_of_isCone hcone
  exact ConnectedBelow.of_contractibleSpace m

/-- The full subcomplex of `kneserComplex S n k` on the `n`-subsets of `T ⊆ S` is
`kneserComplex T n k`. Used to apply the induction hypothesis to `𝒦'_A`, with `T = U(A)`. -/
theorem kneserComplex_restrict_homeomorph {S T : Finset α} (hT : T ⊆ S) (n k : ℕ) :
    Nonempty (Realization ((kneserComplex S n k).restrict {A | A.val ⊆ T}) ≃ₜ
      Realization (kneserComplex T n k)) := by
  let s : Set (nSubsets S n) := {A | A.val ⊆ T}
  let r : s → nSubsets T n := fun A =>
    ⟨A.val.val, mem_powersetCard.2 ⟨A.property, (mem_powersetCard.1 A.val.property).2⟩⟩
  let r' : nSubsets T n → s := fun B =>
    ⟨⟨B.val, mem_powersetCard.2 ⟨(mem_powersetCard.1 B.property).1.trans hT,
      (mem_powersetCard.1 B.property).2⟩⟩, (mem_powersetCard.1 B.property).1⟩
  have hrr' : ∀ B, r (r' B) = B := fun _ => rfl
  have hr'r : ∀ A, r' (r A) = A := fun _ => rfl
  -- Both unions are the union of the underlying subsets of `α`.
  have key : ∀ σ : Finset s,
      σ ∈ (kneserComplex S n k).restrict s ↔ σ.image r ∈ kneserComplex T n k := by
    intro σ
    simp only [mem_restrict_iff, mem_kneserComplex, kneserUnion, image_nonempty, image_biUnion]
    rfl
  let f : PreAbstractSimplicialComplex.SimplicialMap
      ((kneserComplex S n k).restrict s).toPreAbstractSimplicialComplex
      (kneserComplex T n k).toPreAbstractSimplicialComplex :=
    ⟨r, fun _ hσ => (key _).1 hσ⟩
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (kneserComplex T n k).toPreAbstractSimplicialComplex
      ((kneserComplex S n k).restrict s).toPreAbstractSimplicialComplex :=
    ⟨r', fun τ hτ => by
      refine (key _).2 ?_
      rwa [image_image, show r ∘ r' = id from funext hrr', image_id]⟩
  exact ⟨f.realizationHomeomorph g (DFunLike.ext _ _ fun A => by simpa [f, g] using hr'r A)
    (DFunLike.ext _ _ fun B => by simpa [f, g] using hrr' B)⟩

/-! ### The swap maps `φᵤᵥ` -/

/-- Lovász's `φᵤᵥ`: replace `u` by `v` in an `n`-subset containing `u` but not `v`. -/
def swap {S : Finset α} {n : ℕ} (u : α) {v : α} (hv : v ∈ S) (X : nSubsets S n) : nSubsets S n :=
  if h : u ∈ X.val ∧ v ∉ X.val then
    ⟨insert v (X.val.erase u), by
      obtain ⟨hXS, hXn⟩ := mem_powersetCard.1 X.property
      refine mem_powersetCard.2 ⟨insert_subset hv ((erase_subset _ _).trans hXS), ?_⟩
      rw [card_insert_of_notMem (fun h' => h.2 (mem_of_mem_erase h')), card_erase_of_mem h.1,
        hXn]
      have : 0 < (X.val).card := card_pos.2 ⟨u, h.1⟩
      omega⟩
  else X

/-- `φᵤᵥ(X) ⊆ X ∪ {v}`. -/
theorem swap_subset {S : Finset α} {n : ℕ} (u : α) {v : α} (hv : v ∈ S) (X : nSubsets S n) :
    (swap u hv X).val ⊆ insert v X.val := by
  unfold swap
  split_ifs
  · exact insert_subset_insert _ (erase_subset _ _)
  · exact subset_insert _ _

/-- `φᵤᵥ` only removes `u`: if `u ∈ X` and `v ∉ X` it is replaced by `v`. -/
theorem swap_of_mem {S : Finset α} {n : ℕ} {u v : α} (hv : v ∈ S) {X : nSubsets S n}
    (hu : u ∈ X.val) (hvX : v ∉ X.val) : (swap u hv X).val = insert v (X.val.erase u) := by
  simp [swap, hu, hvX]

theorem swap_of_not {S : Finset α} {n : ℕ} {u v : α} (hv : v ∈ S) {X : nSubsets S n}
    (h : ¬ (u ∈ X.val ∧ v ∉ X.val)) : swap u hv X = X := by
  simp [swap, h]

/-- `U(φᵤᵥ(σ)) ⊆ U(σ) ∪ {v}`. -/
theorem kneserUnion_image_swap_subset {S : Finset α} {n : ℕ} (u : α) {v : α} (hv : v ∈ S)
    (σ : Finset (nSubsets S n)) :
    kneserUnion (σ.image (swap u hv)) ⊆ insert v (kneserUnion σ) := by
  simp only [kneserUnion, biUnion_subset, mem_image]
  rintro _ ⟨X, hX, rfl⟩
  exact (swap_subset u hv X).trans
    (insert_subset_insert _ (subset_biUnion_of_mem (fun A : nSubsets S n => A.val) hX))

/-- Lovász: `|U(φᵤᵥ(σ))| ≤ |U(σ)|`. If `v ∈ U(σ)` this is `U(φᵤᵥ σ) ⊆ U(σ)`; otherwise every
member containing `u` is moved, so `u` disappears and `v` replaces it. -/
theorem card_kneserUnion_image_swap_le {S : Finset α} {n : ℕ} (u : α) {v : α} (hv : v ∈ S)
    (σ : Finset (nSubsets S n)) :
    (kneserUnion (σ.image (swap u hv))).card ≤ (kneserUnion σ).card := by
  by_cases hvU : v ∈ kneserUnion σ
  · exact card_le_card ((kneserUnion_image_swap_subset u hv σ).trans (insert_subset hvU le_rfl))
  · have hvσ : ∀ X ∈ σ, v ∉ X.val := fun X hX h =>
      hvU (mem_biUnion.2 ⟨X, hX, h⟩)
    have hsub : kneserUnion (σ.image (swap u hv)) ⊆ insert v ((kneserUnion σ).erase u) := by
      simp only [kneserUnion, biUnion_subset, mem_image]
      rintro _ ⟨X, hX, rfl⟩
      by_cases huX : u ∈ X.val
      · rw [swap_of_mem hv huX (hvσ X hX)]
        exact insert_subset_insert _ (erase_subset_erase _
          (subset_biUnion_of_mem (fun A : nSubsets S n => A.val) hX))
      · rw [swap_of_not hv (fun h => huX h.1)]
        intro a ha
        refine mem_insert_of_mem (mem_erase.2 ⟨fun h => huX (h ▸ ha), ?_⟩)
        exact mem_biUnion.2 ⟨X, hX, ha⟩
    by_cases huU : u ∈ kneserUnion σ
    · refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      rw [card_erase_of_mem huU]
      have := card_pos.2 ⟨u, huU⟩
      omega
    · -- `u` occurs in no member, so `φᵤᵥ` fixes every member.
      have : σ.image (swap u hv) = σ := by
        refine (image_congr fun X hX => ?_).trans image_id
        exact swap_of_not hv fun h => huU (mem_biUnion.2 ⟨X, hX, h.1⟩)
      rw [this]

/-- `φᵤᵥ` maps crowded simplices to crowded simplices (here for any `k`). -/
theorem swap_mem_kneserComplex {S : Finset α} {n k : ℕ} (u : α) {v : α} (hv : v ∈ S)
    {σ : Finset (nSubsets S n)} (hσ : σ ∈ kneserComplex S n k) :
    σ.image (swap u hv) ∈ kneserComplex S n k :=
  ⟨hσ.1.image _, (card_kneserUnion_image_swap_le u hv σ).trans hσ.2⟩

/-- Lovász's `(**)`: for a crowded simplex `A`, `φᵤᵥ(A) ∪ A` is a simplex of `𝒦` (it lies among
the `n`-subsets of `U(A) ∪ {v}`). So `φᵤᵥ` is contiguous to the identity in `𝒦`. -/
theorem swap_contiguous {S : Finset α} {n k : ℕ} (u : α) {v : α} (hv : v ∈ S)
    {σ : Finset (nSubsets S n)} (hσ : σ ∈ kneserComplex S n k) :
    σ.image (swap u hv) ∪ σ ∈ kneserComplex S n (k + 1) := by
  refine ⟨hσ.1.mono subset_union_right, ?_⟩
  have : kneserUnion (σ.image (swap u hv) ∪ σ) ⊆ insert v (kneserUnion σ) := by
    rw [kneserUnion, union_biUnion]
    exact union_subset (kneserUnion_image_swap_subset u hv σ) (subset_insert _ _)
  have := (card_le_card this).trans (card_insert_le _ _)
  have := hσ.2
  omega

/-- Some composite of swap maps sends every `n`-subset of `S` to one fixed `n`-subset `T`
(Lovász: `φ_{uₚu₁} ⋯ φ_{u₂u₁}`). Enumerate `S \ T` and, for each `w` in it, apply `φ_{wt}` for
every `t ∈ T`. -/
theorem exists_swaps_const {S : Finset α} {n : ℕ} (T : nSubsets S n) :
    ∃ l : List (α × S), ∀ X : nSubsets S n,
      (l.foldr (fun p f => swap p.1 p.2.property ∘ f) id) X = T := by
  set F : List (α × S) → nSubsets S n → nSubsets S n :=
    fun l => l.foldr (fun p f => swap p.1 p.2.property ∘ f) id with hF
  have F_cons : ∀ p l X, F (p :: l) X = swap p.1 p.2.property (F l X) := fun _ _ _ => rfl
  have F_append : ∀ l₁ l₂ X, F (l₁ ++ l₂) X = F l₁ (F l₂ X) := by
    intro l₁ l₂ X
    induction l₁ with
    | nil => rfl
    | cons p l ih => rw [List.cons_append, F_cons, F_cons, ih]
  -- Swaps towards `T` only add elements of `T`.
  have F_subset : ∀ l, (∀ p ∈ l, p.2.val ∈ T.val) → ∀ X, (F l X).val ⊆ X.val ∪ T.val := by
    intro l hl X
    induction l with
    | nil => exact subset_union_left
    | cons p l ih =>
      rw [F_cons]
      refine (swap_subset _ _ _).trans (insert_subset (mem_union_right _ (hl p (by simp))) ?_)
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  -- Swaps fixing `w`'s absence: if `w ∉ X ∪ T` then `w ∉ F l X`.
  have F_notMem : ∀ l, (∀ p ∈ l, p.2.val ∈ T.val) →
      ∀ X w, w ∉ X.val → w ∉ T.val → w ∉ (F l X).val :=
    fun l hl X w hX hT h => (mem_union.1 (F_subset l hl X h)).elim hX hT
  -- The block for `w`: `φ_{w t}` for each `t ∈ T`.
  let block : α → List (α × S) := fun w =>
    T.val.attach.toList.map fun t => (w, ⟨t.val, (mem_powersetCard.1 T.property).1 t.property⟩)
  have block_snd : ∀ w, ∀ p ∈ block w, p.2.val ∈ T.val := by
    intro w p hp
    simp only [block, List.mem_map, mem_toList, mem_attach, true_and] at hp
    obtain ⟨t, rfl⟩ := hp
    exact t.property
  -- Running a sub-list of the block on `X` with all its targets in `X` does nothing.
  have block_fix : ∀ w (L : List T.val), ∀ X : nSubsets S n, (∀ t ∈ L, t.val ∈ X.val) →
      F (L.map fun t => (w, ⟨t.val, (mem_powersetCard.1 T.property).1 t.property⟩)) X = X := by
    intro w L X hL
    induction L with
    | nil => rfl
    | cons t L ih =>
      rw [List.map_cons, F_cons, ih fun t' ht' => hL t' (List.mem_cons_of_mem _ ht')]
      exact swap_of_not _ fun h => h.2 (hL t (by simp))
  have block_removes : ∀ w, w ∉ T.val → ∀ (L : List T.val) (X : nSubsets S n),
      (w ∉ X.val ∨ ∃ t ∈ L, t.val ∉ X.val) →
      w ∉ (F (L.map fun t => (w, ⟨t.val, (mem_powersetCard.1 T.property).1 t.property⟩))
        X).val := by
    intro w hwT L X
    induction L with
    | nil =>
      rintro (h | ⟨_, h, _⟩)
      · exact h
      · simp at h
    | cons t L ih =>
      intro h
      rw [List.map_cons, F_cons]
      by_cases hrest : w ∉ X.val ∨ ∃ t' ∈ L, t'.val ∉ X.val
      · intro hw
        refine ih hrest (mem_of_mem_insert_of_ne (swap_subset _ _ _ hw) ?_)
        exact fun hwt => hwT (hwt ▸ t.property)
      · push Not at hrest
        rw [block_fix w L X hrest.2]
        have htX : t.val ∉ X.val := by
          rcases h with h | ⟨t', ht', h⟩
          · exact absurd hrest.1 h
          · rcases List.mem_cons.1 ht' with rfl | ht'
            · exact h
            · exact absurd (hrest.2 t' ht') h
        rw [swap_of_mem _ hrest.1 htX]
        simp only [mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
        exact fun hwt => hwT (hwt ▸ t.property)
  -- After the block for `w ∉ T`, `w` is gone: an `n`-set containing `w` misses some `t ∈ T`.
  have block_spec : ∀ w, w ∉ T.val → ∀ X, w ∉ (F (block w) X).val := by
    intro w hwT X
    refine block_removes w hwT _ X ?_
    by_contra! h
    have hTX : T.val ⊆ X.val := fun t ht => h.2 ⟨t, ht⟩ (by simp)
    have := eq_of_subset_of_card_le hTX
      (by rw [(mem_powersetCard.1 X.property).2, (mem_powersetCard.1 T.property).2])
    exact hwT (this ▸ h.1)
  -- Induct over the elements to remove.
  have main : ∀ W : Finset α, (∀ w ∈ W, w ∉ T.val) → ∃ l : List (α × S),
      (∀ p ∈ l, p.2.val ∈ T.val) ∧ ∀ X, ∀ w ∈ W, w ∉ (F l X).val := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨[], by simp, by simp⟩
    | insert w W _ ih =>
      intro hW
      obtain ⟨l, hl, hlW⟩ := ih fun w' hw' => hW w' (mem_insert_of_mem hw')
      refine ⟨block w ++ l, fun p hp => ?_, fun X w' hw' => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        exacts [block_snd w p hp, hl p hp]
      rw [F_append]
      rcases mem_insert.1 hw' with rfl | hw'
      · exact block_spec w' (hW w' (mem_insert_self _ _)) _
      · exact F_notMem _ (block_snd w) _ w' (hlW X w' hw') (hW w' (mem_insert_of_mem hw'))
  obtain ⟨l, hl, hlW⟩ := main (S \ T.val) fun w hw => (mem_sdiff.1 hw).2
  refine ⟨l, fun X => Subtype.ext (eq_of_subset_of_card_le (fun a ha => ?_) ?_)⟩
  · by_contra haT
    exact hlW X a (mem_sdiff.2 ⟨(mem_powersetCard.1 (F l X).property).1 ha, haT⟩) ha
  · rw [(mem_powersetCard.1 (F l X).property).2, (mem_powersetCard.1 T.property).2]

/-! ### The induction step -/

open PreAbstractSimplicialComplex in
/-- The realization of a simplicial map with constant vertex map `b` is constant at the vertex
`b`. -/
theorem _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_eq_vertex
    {ι κ : Type*} [DecidableEq κ] {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (b : κ)
    (hf : ∀ a, f a = b) (x : Realization K) : f.realizationMap x = vertex L b := by
  apply Subtype.ext
  rw [SimplicialMap.realizationMap_val, vertex_val, show ⇑f = fun _ => b from funext hf,
    Finsupp.mapDomain, ← Realization.sum_eq_one K x, Finsupp.sum, Finsupp.sum]
  exact (map_sum (Finsupp.singleAddHom b) _ _).symm

open PreAbstractSimplicialComplex in
/-- Step 2: the crowded subcomplex `𝒦' = kneserComplex S n k` is contractible inside
`𝒦 = kneserComplex S n (k + 1)`. -/
theorem nullhomotopic_crowded_inclusion {S : Finset α} (n k : ℕ) (hS : n ≤ S.card) :
    (⟨realizationMap (kneserComplex_mono S n (Nat.le_succ k)), continuous_realizationMap _⟩ :
      C(Realization (kneserComplex S n k), Realization (kneserComplex S n (k + 1)))).Nullhomotopic
      := by
  set K' := kneserComplex S n k
  set K := kneserComplex S n (k + 1)
  obtain ⟨T⟩ : Nonempty (nSubsets S n) := ((powersetCard_nonempty (s := S)).2 hS).to_subtype
  obtain ⟨l, hl⟩ := exists_swaps_const T
  -- The composite of swaps along `l`, as a simplicial self-map of `𝒦'`.
  let F : List (α × S) → SimplicialMap K'.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex := fun l =>
    l.foldr (fun p f => (⟨swap p.1 p.2.property, fun _ hσ => swap_mem_kneserComplex _ _ hσ⟩ :
      SimplicialMap K'.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex).comp f)
      (SimplicialMap.id _)
  have hF : ∀ l, ⇑(F l) = l.foldr (fun p f => swap p.1 p.2.property ∘ f) id := by
    intro l
    induction l with
    | nil => simp only [F, List.foldr_nil, SimplicialMap.coe_id]
    | cons p l ih => simp only [F, List.foldr_cons, SimplicialMap.coe_comp] at ih ⊢; rw [ih]; rfl
  let incl : SimplicialMap K'.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    SimplicialMap.inclusion (kneserComplex_mono S n (Nat.le_succ k))
  -- Each prefix of swaps, followed by the inclusion, is homotopic to the inclusion: consecutive
  -- composites are contiguous by `swap_contiguous`.
  have key : ∀ l, (incl.comp (F l)).realizationMap.Homotopic incl.realizationMap := by
    intro l
    induction l with
    | nil => simp only [F, List.foldr_nil, SimplicialMap.comp_id]; rfl
    | cons p l ih =>
      refine ContinuousMap.Homotopic.trans ?_ ih
      apply SimplicialMap.homotopic_realizationMap_of_image_union_image_mem
      intro σ hσ
      have := swap_contiguous p.1 p.2.property ((F l).map_face hσ)
      rw [Finset.image_image] at this
      simpa only [incl, F, List.foldr_cons, SimplicialMap.coe_comp, SimplicialMap.coe_inclusion,
        Function.id_comp, SimplicialMap.coe_mk] using this
  have hconst : (incl.comp (F l)).realizationMap =
      ContinuousMap.const _ (vertex K T) := by
    ext1 x
    exact SimplicialMap.realizationMap_eq_vertex _ T (fun X => by
      simp only [incl, SimplicialMap.coe_comp, SimplicialMap.coe_inclusion, Function.comp_apply,
        hF, hl, id_eq]) x
  have hι : incl.realizationMap = ⟨realizationMap (kneserComplex_mono S n (Nat.le_succ k)),
      continuous_realizationMap _⟩ := ContinuousMap.ext fun x =>
    congrFun (SimplicialMap.realizationMap_inclusion _) x
  exact ⟨vertex K T, hι ▸ (hconst ▸ key l).symm⟩

/-- Step 1: given the induction hypothesis for smaller ground sets, the `k`-skeleton of
`𝒦 = kneserComplex S n (k + 1)` deforms in `𝒦` into the crowded subcomplex
`𝒦' = kneserComplex S n k`. (Lovász's `𝒦₀` is the `(k' - 1)`-skeleton for `k' = k + 1`.) -/
theorem exists_skeleton_deformation {S : Finset α} (n k : ℕ) (hSk : n + k + 1 < S.card)
    (ih : ∀ T : Finset α, T.card < S.card → n ≤ T.card →
      ∀ k', ConnectedBelow (Realization (kneserComplex T n k')) k') :
    ∃ ψ : C(Realization ((kneserComplex S n (k + 1)).skeleton k),
        Realization (kneserComplex S n k)),
      ((⟨realizationMap (kneserComplex_mono S n (Nat.le_succ k)), continuous_realizationMap _⟩ :
        C(Realization (kneserComplex S n k), Realization (kneserComplex S n (k + 1)))).comp
          ψ).Homotopic
        ⟨realizationMap ((kneserComplex S n (k + 1)).skeleton_le k), continuous_realizationMap _⟩
      := by
  set K₀ := (kneserComplex S n (k + 1)).skeleton k
  -- Carry each simplex `A` of `𝒦₀` into the crowded simplices on the `n`-subsets of `U(A)`.
  let s : Face K₀ → Set (nSubsets S n) := fun σ => {A | A.val ⊆ kneserUnion σ.val}
  have hs : ∀ σ τ : Face K₀, σ.val ⊆ τ.val → s σ ⊆ s τ := fun σ τ h A hA =>
    hA.trans (biUnion_subset_biUnion_of_subset_left _ h)
  have hconn : ∀ σ : Face K₀, ConnectedBelow
      (Realization ((kneserComplex S n k).restrict (s σ))) (σ.val.card - 1) := by
    intro σ
    obtain ⟨hσK, hcard⟩ := AbstractSimplicialComplex.mem_skeleton.1 σ.property
    obtain ⟨hne, hU⟩ := mem_kneserComplex.1 hσK
    obtain ⟨A, hA⟩ := hne
    have hnU : n ≤ (kneserUnion σ.val).card := by
      have := card_le_card (subset_biUnion_of_mem (fun A : nSubsets S n => A.val) hA)
      rw [(mem_powersetCard.1 A.property).2] at this
      exact this
    obtain ⟨e⟩ := kneserComplex_restrict_homeomorph
      (biUnion_subset.2 fun (A : nSubsets S n) _ => (mem_powersetCard.1 A.property).1) n k
    exact ((ih _ (by omega) hnU k).of_homeomorph e.symm).mono (by omega)
  obtain ⟨ψ, hψ⟩ := exists_carried_map K₀ (kneserComplex S n k) s hs hconn
  refine ⟨ψ, ⟨affineHomotopy _ _ fun x => ?_⟩⟩
  -- Both points lie on the simplex spanned by the carrier of `x` and the `n`-subsets of its union.
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, realizationMap_val]
  obtain ⟨hne, hU⟩ := mem_kneserComplex.1 (AbstractSimplicialComplex.mem_skeleton.1
    (carrier K₀ x).property).1
  rw [carrier_val] at hne hU
  refine ⟨hne.mono subset_union_right, (card_le_card ?_).trans hU⟩
  rw [kneserUnion, union_biUnion]
  refine union_subset (biUnion_subset.2 fun A hA => ?_) le_rfl
  simpa only [s, Set.mem_ofPred_eq, carrier_val] using hψ x hA

/-- **Lovász's Theorem 3.** If `n ≤ |S|`, the complex of `n`-subsets of `S` whose simplices have
unions of size at most `n + k` is `(k - 1)`-connected. -/
theorem lovasz_theorem3 (S : Finset α) (n k : ℕ) (hS : n ≤ S.card) :
    ConnectedBelow (Realization (kneserComplex S n k)) k := by
  obtain ⟨N, hN⟩ : ∃ N, S.card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing S k with
  | _ N ih =>
  have ih' : ∀ T : Finset α, T.card < S.card → n ≤ T.card →
      ∀ k', ConnectedBelow (Realization (kneserComplex T n k')) k' :=
    fun T hT hnT k' => ih T.card (hN ▸ hT) T k' hnT rfl
  have : Nonempty (nSubsets S n) :=
    ((powersetCard_nonempty (s := S)).2 hS).to_subtype
  by_cases hbase : S.card ≤ n + k
  · exact connectedBelow_kneserComplex_of_card_le hS hbase k
  cases k with
  | zero => exact ⟨⟨vertex _ (Classical.arbitrary _)⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k =>
    obtain ⟨ψ, hψ⟩ := exists_skeleton_deformation n k (by omega) ih'
    obtain ⟨y, hy⟩ := (nullhomotopic_crowded_inclusion n k hS).comp_left ψ
    exact connectedBelow_of_nullhomotopic_skeleton _ k ⟨y, hψ.symm.trans hy⟩

end Kneser
