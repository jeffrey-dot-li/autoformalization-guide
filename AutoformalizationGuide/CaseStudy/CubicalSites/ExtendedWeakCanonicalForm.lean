/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedSite

/-!
# A corrected existence statement for Grandis–Mauri Theorem 8.1

Theorem 8.1 claims that every map of the extended site `K` factors as
`f = δ · γ · λ · ε` with a connection word `γ` whose indices *strictly* increase. That is
false (`ExtendedCanonicalFormCounterexample.lean`): a strict word computes only chains
`t ⊙ (t' ⊙ ⋯)`, and a `K`-map can compute a tree such as `(t₀ ∨ t₁) ∧ (t₂ ∨ t₃)`.

This file proves the weak form. The factorization exists when `γ` only satisfies the
`J`-canonical condition `(*)` of Theorem 5.1 (`ConnectionLettersCanonical`). In this
form `γ` is not unique.

## Main results

* `permute_comp_isJGen`: a permutation after a `J`-map is a `J`-map after a permutation.
* `IsKGen.exists_isJGen_comp_permute`: every `K`-map is a `J`-map after a permutation.
* `exists_kWeakCanonicalFactorization`: every `K`-map has a weak canonical factorization.
* `kWeakCanonicalFactorization_not_unique`: the connection word of a weak canonical
  factorization is not determined by the map.
-/

@[expose] public section

open CategoryTheory

namespace AutoformalizationGuide.CaseStudy.CubicalSites

namespace Cubical

/-!
## Moving a permutation from the output to the input of a `J`-map
-/

/-- The permutation of `Fin (n + 1)` that sends `a` to `b` and agrees with `π` on the
other coordinates: `a.succAbove k ↦ b.succAbove (π k)`. -/
def permInsert {n : Dim} (a b : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' a).trans (π.optionCongr.trans (finSuccEquiv' b).symm)

@[simp]
lemma permInsert_apply_self {n : Dim} (a b : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    permInsert a b π a = b := by
  simp [permInsert]

@[simp]
lemma permInsert_apply_succAbove {n : Dim} (a b : Fin (n + 1)) (π : Equiv.Perm (Fin n))
    (k : Fin n) : permInsert a b π (a.succAbove k) = b.succAbove (π k) := by
  simp [permInsert]

/-- `π · εᵢ = εᵢ · π'`, where `π'` fixes `i` and acts as `π` on the other coordinates. -/
lemma permute_comp_degeneracy {n : Dim} (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    permute π ∘ₒ ε[i] = ε[i] ∘ₒ permute (permInsert i i π) := by
  apply OrderHom.ext; funext y k
  change y (i.succAbove (π k)) = y (permInsert i i π (i.succAbove k))
  rw [permInsert_apply_succAbove]

/-- `π · γᵢ,α = γⱼ,α · π'` with `j = π⁻¹ i`. The permutation `π'` sends the merged pair
`j, j+1` to `i, i+1` and acts as `π` on the other coordinates. -/
lemma permute_comp_connection {n : Dim} (π : Equiv.Perm (Fin n)) (i : Fin n) (α : Fin 2) :
    permute π ∘ₒ γ[i, α] =
      γ[π.symm i, α] ∘ₒ permute (permInsert (π.symm i).succ i.succ π) := by
  apply OrderHom.ext; funext x k
  change γ[i, α] x (π k) = γ[π.symm i, α] (permute (permInsert (π.symm i).succ i.succ π) x) k
  rcases eq_or_ne k (π.symm i) with rfl | hk
  · rw [Equiv.apply_symm_apply, connection_apply_self, connection_apply_self, permute_apply,
      permute_apply, permInsert_apply_self]
    -- `j.castSucc = j.succ.succAbove j` puts the left input of `γⱼ` in `succAbove` form.
    rw [← Fin.succAbove_succ_self (π.symm i), permInsert_apply_succAbove,
      Equiv.apply_symm_apply, Fin.succAbove_succ_self]
  · have hk' : π k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    rw [connection_apply_of_ne _ _ _ _ _ hk', connection_apply_of_ne _ _ _ _ _ hk,
      permute_apply, permInsert_apply_succAbove]

/-- A permutation after a map of `I` is a map of `I` after a permutation. -/
lemma permute_comp_isGen {n m : Dim} {g : Cube n →o Cube m} (hg : IsGen n m g)
    (π : Equiv.Perm (Fin m)) :
    ∃ (g' : Cube n →o Cube m) (π' : Equiv.Perm (Fin n)), IsGen n m g' ∧
      permute π ∘ₒ g = g' ∘ₒ permute π' := by
  induction hg with
  | id n => exact ⟨OrderHom.id, π, .id n, rfl⟩
  | face n j α => exact ⟨_, _, .face n _ α, permute_comp_face π j α⟩
  | degeneracy n i => exact ⟨_, _, .degeneracy n i, permute_comp_degeneracy π i⟩
  | comp _ _ ihf ihg =>
      obtain ⟨g', π₁, hg', h₁⟩ := ihg π
      obtain ⟨f', π₂, hf', h₂⟩ := ihf π₁
      refine ⟨g' ∘ₒ f', π₂, .comp hf' hg', ?_⟩
      rw [← OrderHom.comp_assoc, h₁, OrderHom.comp_assoc, h₂, OrderHom.comp_assoc]

/-- A permutation after a map of `J` is a map of `J` after a permutation. This covers
the interchange relations of Grandis–Mauri eq. (29). -/
lemma permute_comp_isJGen {n m : Dim} {g : Cube n →o Cube m} (hg : IsJGen n m g)
    (π : Equiv.Perm (Fin m)) :
    ∃ (g' : Cube n →o Cube m) (π' : Equiv.Perm (Fin n)), IsJGen n m g' ∧
      permute π ∘ₒ g = g' ∘ₒ permute π' := by
  induction hg with
  | restricted hg =>
      obtain ⟨g', π', hg', h⟩ := permute_comp_isGen hg π
      exact ⟨g', π', .restricted hg', h⟩
  | connection n i α => exact ⟨_, _, .connection n _ α, permute_comp_connection π i α⟩
  | comp _ _ ihf ihg =>
      obtain ⟨g', π₁, hg', h₁⟩ := ihg π
      obtain ⟨f', π₂, hf', h₂⟩ := ihf π₁
      refine ⟨g' ∘ₒ f', π₂, .comp hf' hg', ?_⟩
      rw [← OrderHom.comp_assoc, h₁, OrderHom.comp_assoc, h₂, OrderHom.comp_assoc]

/-- Every `K`-map is a `J`-map after a coordinate permutation. -/
theorem IsKGen.exists_isJGen_comp_permute {n m : Dim} {f : Cube n →o Cube m}
    (hf : IsKGen n m f) :
    ∃ (g : Cube n →o Cube m) (π : Equiv.Perm (Fin n)), IsJGen n m g ∧
      f = g ∘ₒ permute π := by
  induction hf with
  | intermediate hf => exact ⟨_, 1, hf, rfl⟩
  | interchange n i => exact ⟨OrderHom.id, _, .restricted (.id _), rfl⟩
  | comp _ _ ihf ihg =>
      obtain ⟨g, π, hg, rfl⟩ := ihf
      obtain ⟨g', π', hg', rfl⟩ := ihg
      obtain ⟨g'', π'', hg'', h⟩ := permute_comp_isJGen hg π'
      refine ⟨g' ∘ₒ g'', π * π'', .comp hg'' hg', ?_⟩
      rw [permute_mul, OrderHom.comp_assoc, ← OrderHom.comp_assoc (permute π'), h]
      rfl

/-!
## Moving a permutation from the input to the output of a degeneracy block
-/

/-- `εᵢ · π = π' · ε_{π i}`. -/
lemma degeneracy_comp_permute {n : Dim} (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ε[i] ∘ₒ permute π = permute (permRemoveAt π (π i)) ∘ₒ ε[π i] := by
  apply OrderHom.ext; funext y k
  change y (π (i.succAbove k)) = y ((π i).succAbove (permRemoveAt π (π i) k))
  rw [succAbove_permRemoveAt, Equiv.symm_apply_apply]

/-- A degeneracy composite after a permutation is a permutation after a degeneracy
composite. -/
lemma IsDegeneracyComposite.comp_permute {m p : Dim} {ε : 𝕀 m ⟶ 𝕀 p}
    (hε : IsDegeneracyComposite ε) (π : Equiv.Perm (Fin m)) :
    ∃ (ε' : 𝕀 m ⟶ 𝕀 p) (π' : Equiv.Perm (Fin p)), IsDegeneracyComposite ε' ∧
      ε.toOrderHom ∘ₒ permute π = permute π' ∘ₒ ε'.toOrderHom := by
  induction hε with
  | id n => exact ⟨𝟙 _, π, .id n, rfl⟩
  | degeneracy n i =>
      exact ⟨degeneracyHom n (π i), _, .degeneracy n _, degeneracy_comp_permute π i⟩
  | @comp n m k f g hf hg ihf ihg =>
      obtain ⟨f', π₁, hf', h₁⟩ := ihf π
      obtain ⟨g', π₂, hg', h₂⟩ := ihg π₁
      refine ⟨f' ≫ g', π₂, .comp hf' hg', ?_⟩
      change (g.toOrderHom ∘ₒ f.toOrderHom) ∘ₒ permute π =
        permute π₂ ∘ₒ g'.toOrderHom ∘ₒ f'.toOrderHom
      rw [OrderHom.comp_assoc, h₁, ← OrderHom.comp_assoc, h₂, OrderHom.comp_assoc]

/-!
## The weak canonical form
-/

/-- A weak canonical factorization `f = δ · γ · λ · ε` of a `K`-map (Grandis–Mauri
eq. (37)), where `γ` satisfies the `J`-canonical condition `(*)` instead of strict
monotonicity. -/
structure KWeakCanonicalFactorization {m n : Dim} (f : Cube m →o Cube n) where
  /-- Dimension after deleting unused input coordinates. -/
  p : Dim
  /-- Dimension after applying connections and before inserting constants. -/
  q : Dim
  /-- The initial degeneracy composite. -/
  ε : 𝕀 m ⟶ 𝕀 p
  /-- The coordinate permutation `λ`. -/
  π : Equiv.Perm (Fin p)
  /-- The connection word. -/
  γ : ConnectionWord p q
  /-- The final face composite. -/
  δ : 𝕀 q ⟶ 𝕀 n
  /-- The four blocks compose to the original map. -/
  fac : δ.toOrderHom ∘ₒ γ.toOrderHom ∘ₒ permute π ∘ₒ ε.toOrderHom = f
  /-- The first block contains only degeneracies. -/
  hε : IsDegeneracyComposite ε
  /-- The connection letters satisfy condition `(*)` of Theorem 5.1. -/
  hγ : ConnectionLettersCanonical γ.letters
  /-- The final block contains only faces. -/
  hδ : IsFaceComposite δ

/-- **Grandis–Mauri Theorem 8.1, existence, corrected.** Every `K`-map factors as
`δ · γ · λ · ε` with `γ` satisfying the `J`-canonical condition `(*)`. Write the map as
a `J`-map after a permutation, factor the `J`-map by Theorem 5.1, and move the
permutation past the degeneracy block. -/
theorem exists_kWeakCanonicalFactorization {m n : Dim} {f : Cube m →o Cube n}
    (hf : IsKGen m n f) : Nonempty (KWeakCanonicalFactorization f) := by
  obtain ⟨g, π, hg, rfl⟩ := hf.exists_isJGen_comp_permute
  obtain ⟨F⟩ := exists_jCanonicalFactorization hg
  obtain ⟨ε', π', hε', h⟩ := F.hε.comp_permute π
  refine ⟨⟨F.p, F.q, ε', π', F.γ, F.δ, ?_, hε', F.hγ, F.hδ⟩⟩
  -- `rw [← F.fac]` fails: the motive mentions `F`, whose type mentions `g`.
  exact (congrArg (fun u => F.δ.toOrderHom ∘ₒ F.γ.toOrderHom ∘ₒ u) h.symm).trans
    (congrArg (· ∘ₒ permute π) F.fac)

/-!
## The weak canonical form is not unique
-/

/-- `(t₀ ∨ t₁) ∧ t₂`, as the `J`-canonical word `γ₀,₁ · γ₀,₀`. -/
def leftTreeWord : ConnectionWord 3 1 := .cons 0 0 (.cons 0 1 (.nil 1))

/-- `t₀ ∧ (t₁ ∨ t₂)`, as the `J`-canonical word `γ₀,₁ · γ₁,₀`. -/
def rightTreeWord : ConnectionWord 3 1 := .cons 1 0 (.cons 0 1 (.nil 1))

/-- The two words agree after the cyclic permutation `(t₀, t₁, t₂) ↦ (t₂, t₀, t₁)`. -/
lemma leftTreeWord_eq_rightTreeWord_comp :
    leftTreeWord.toOrderHom =
      rightTreeWord.toOrderHom ∘ₒ permute (Equiv.swap 0 2 * Equiv.swap 1 2) := by
  apply OrderHom.ext; funext x k
  revert x k
  decide

/-- The weak factorization of `(t₀ ∨ t₁) ∧ t₂` that uses the word `leftTreeWord`. -/
def leftTreeFactorization : KWeakCanonicalFactorization leftTreeWord.toOrderHom where
  p := 3
  q := 1
  ε := 𝟙 _
  π := 1
  γ := leftTreeWord
  δ := 𝟙 _
  fac := rfl
  hε := .id 3
  hγ := by simp [leftTreeWord, ConnectionWord.letters, ConnectionLettersCanonical]
  hδ := (IsFaceAtom.id 1).isComposite

/-- The weak factorization of `(t₀ ∨ t₁) ∧ t₂` that uses the word `rightTreeWord`. -/
def rightTreeFactorization : KWeakCanonicalFactorization leftTreeWord.toOrderHom where
  p := 3
  q := 1
  ε := 𝟙 _
  π := Equiv.swap 0 2 * Equiv.swap 1 2
  γ := rightTreeWord
  δ := 𝟙 _
  fac := leftTreeWord_eq_rightTreeWord_comp.symm
  hε := .id 3
  hγ := by simp [rightTreeWord, ConnectionWord.letters, ConnectionLettersCanonical]
  hδ := (IsFaceAtom.id 1).isComposite

/-- In the weak canonical form the connection word is not determined by the map:
`(t₀ ∨ t₁) ∧ t₂` has weak factorizations with the different words `γ₀,₁ · γ₀,₀` and
`γ₀,₁ · γ₁,₀`. -/
theorem kWeakCanonicalFactorization_not_unique :
    ∃ F G : KWeakCanonicalFactorization leftTreeWord.toOrderHom,
      F.γ.letters ≠ G.γ.letters :=
  ⟨leftTreeFactorization, rightTreeFactorization, by
    simp [leftTreeFactorization, rightTreeFactorization, leftTreeWord, rightTreeWord,
      ConnectionWord.letters]⟩

end Cubical

end AutoformalizationGuide.CaseStudy.CubicalSites
