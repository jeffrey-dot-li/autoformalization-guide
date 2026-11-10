/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedCanonicalForm
public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedWeakCanonicalForm
public import Mathlib.Data.List.Lex

/-!
# A canonical form for the extended site `K`

Grandis–Mauri Theorem 8.1 asks for a factorization `f = δ · γ · λ · ε` of every `K`-map
that exists and is unique up to a permutation subgroup. The paper's strict form has no
existence (`ExtendedCanonicalFormCounterexample.lean`). The weak form of
`ExtendedWeakCanonicalForm.lean` has no uniqueness, because the same tree of `∨` and `∧`
can be drawn in several orders.

This file selects one drawing. Order the connection words lexicographically, with the
letter `(i, α)` compared by the code `2i + α`. A weak factorization is *minimal* when no
`J`-canonical word that differs from `γ` by an input permutation is smaller than `γ`.

## Main results

* `exists_kMinimalFactorization`: every `K`-map has a minimal factorization.
* `kMinimalFactorization_unique`: two minimal factorizations of the same map differ only
  in `λ`, by an element of the stabilizer of `γ`.
-/

@[expose] public section

open CategoryTheory

namespace AutoformalizationGuide.CaseStudy.CubicalSites

namespace Cubical

/-!
## The order on connection words and the stabilizer
-/

/-- The code of a connection word: the letter `(i, α)` becomes `2i + α`. The lexicographic
order on codes is the lexicographic order on letters, by index first and sign second. -/
def ConnectionWord.code {p q : Dim} (γ : ConnectionWord p q) : List ℕ :=
  γ.letters.map fun l => 2 * l.1 + l.2

lemma ConnectionWord.eq_of_code_eq {p q : Dim} {γ γ' : ConnectionWord p q}
    (h : γ.code = γ'.code) : γ = γ' := by
  refine γ.eq_of_letters_eq γ' (List.map_injective_iff.mpr ?_ h)
  rintro ⟨i, α⟩ ⟨j, β⟩ hij
  have hα := α.isLt
  have hβ := β.isLt
  simp only at hij
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

/-- `γ` is *minimal* if every `J`-canonical word that equals `γ` after an input
permutation has a code at least as large as the code of `γ`. -/
def ConnectionWord.IsMinimal {p q : Dim} (γ : ConnectionWord p q) : Prop :=
  ∀ (γ' : ConnectionWord p q) (τ : Equiv.Perm (Fin p)),
    ConnectionLettersCanonical γ'.letters → γ'.toOrderHom = γ.toOrderHom ∘ₒ permute τ →
      γ.code ≤ γ'.code

/-- The input permutations that leave the map of `γ` unchanged. For a strict word this
contains `Sₚ(j, α)`. -/
def ConnectionWord.stabilizer {p q : Dim} (γ : ConnectionWord p q) :
    Subgroup (Equiv.Perm (Fin p)) where
  carrier := {τ | γ.toOrderHom ∘ₒ permute τ = γ.toOrderHom}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    change γ.toOrderHom ∘ₒ permute (σ * τ) = γ.toOrderHom
    rw [permute_mul, ← OrderHom.comp_assoc, hτ, hσ]
  inv_mem' {σ} hσ := by
    change γ.toOrderHom ∘ₒ permute σ⁻¹ = γ.toOrderHom
    -- `γ · σ⁻¹ = (γ · σ) · σ⁻¹ = γ`.
    conv_lhs => rw [← hσ]
    rw [OrderHom.comp_assoc, permute_comp_permute_inv, OrderHom.comp_id]

/-- `γ · (π'⁻¹ π) = γ'` when `γ · π = γ' · π'`. -/
lemma ConnectionWord.toOrderHom_comp_permute_eq {p q : Dim} {γ γ' : ConnectionWord p q}
    {π π' : Equiv.Perm (Fin p)} (h : γ.toOrderHom ∘ₒ permute π = γ'.toOrderHom ∘ₒ permute π') :
    γ.toOrderHom ∘ₒ permute (π'⁻¹ * π) = γ'.toOrderHom := by
  rw [permute_mul, ← OrderHom.comp_assoc, h, OrderHom.comp_assoc, permute_comp_permute_inv,
    OrderHom.comp_id]

/-!
## The minimal form
-/

/-- A minimal factorization `f = δ · γ · λ · ε`: a weak canonical factorization whose
word `γ` is minimal. -/
structure KMinimalFactorization {m n : Dim} (f : Cube m →o Cube n) extends
    KWeakCanonicalFactorization f where
  /-- No permuted `J`-canonical word is smaller than `γ`. -/
  hmin : γ.IsMinimal

/-- A `J`-canonical word has a minimal word among its input permutations. -/
lemma ConnectionWord.exists_isMinimal {p q : Dim} (γ : ConnectionWord p q)
    (hγ : ConnectionLettersCanonical γ.letters) :
    ∃ (γ₀ : ConnectionWord p q) (τ₀ : Equiv.Perm (Fin p)),
      ConnectionLettersCanonical γ₀.letters ∧ γ₀.toOrderHom = γ.toOrderHom ∘ₒ permute τ₀ ∧
        γ₀.IsMinimal := by
  classical
  let S : Set (ConnectionWord p q) := {γ' | ConnectionLettersCanonical γ'.letters ∧
    ∃ τ, γ'.toOrderHom = γ.toOrderHom ∘ₒ permute τ}
  -- `S` is finite: its maps lie in a finite set, and a canonical word is determined by
  -- its map (Theorem 5.1).
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := ConnectionWord.toOrderHom) ?_ ?_
    · refine (Set.finite_range fun τ : Equiv.Perm (Fin p) => γ.toOrderHom ∘ₒ permute τ).subset ?_
      rintro _ ⟨γ', ⟨_, τ, hτ⟩, rfl⟩
      exact ⟨τ, hτ.symm⟩
    · intro γ₁ h₁ γ₂ h₂ h
      exact ConnectionWord.eq_of_canonical_of_toOrderHom_eq γ₁ γ₂ h₁.1 h₂.1 h
  obtain ⟨γ₀, hγ₀, hmin⟩ := hS.toFinset.exists_min_image ConnectionWord.code
    ⟨γ, hS.mem_toFinset.mpr ⟨hγ, 1, rfl⟩⟩
  obtain ⟨hcan, τ₀, hτ₀⟩ := hS.mem_toFinset.mp hγ₀
  refine ⟨γ₀, τ₀, hcan, hτ₀, fun γ' τ hγ' h => hmin γ' (hS.mem_toFinset.mpr ⟨hγ', τ * τ₀, ?_⟩)⟩
  -- `γ' = γ₀ · τ = γ · τ₀ · τ`.
  rw [h, hτ₀, permute_mul]
  rfl

/-- **Grandis–Mauri Theorem 8.1, existence, in minimal form.** Every `K`-map has a
minimal factorization. Start from a weak factorization and replace `γ` by the minimal
word among its input permutations. -/
theorem exists_kMinimalFactorization {m n : Dim} {f : Cube m →o Cube n}
    (hf : IsKGen m n f) : Nonempty (KMinimalFactorization f) := by
  obtain ⟨F⟩ := exists_kWeakCanonicalFactorization hf
  obtain ⟨γ₀, τ₀, hcan, hτ₀, hmin⟩ := F.γ.exists_isMinimal F.hγ
  -- `γ = γ₀ · τ₀⁻¹`, so `γ · λ = γ₀ · (τ₀⁻¹ λ)`.
  have hγ : F.γ.toOrderHom = γ₀.toOrderHom ∘ₒ permute τ₀⁻¹ := by
    rw [hτ₀, OrderHom.comp_assoc, permute_comp_permute_inv, OrderHom.comp_id]
  refine ⟨⟨⟨F.p, F.q, F.ε, F.π * τ₀⁻¹, γ₀, F.δ, ?_, F.hε, hcan, F.hδ⟩, hmin⟩⟩
  -- `rw [← F.fac]` fails: the motive mentions `F`, whose type mentions `f`.
  refine Eq.trans ?_ F.fac
  rw [hγ, permute_mul]
  rfl

/-!
## Uniqueness
-/

/-- The degeneracy blocks of two weak factorizations agree. -/
lemma kWeakCanonicalFactorization_degeneracy_dim_eq_and_heq {m n : Dim}
    {f : Cube m →o Cube n} (F G : KWeakCanonicalFactorization f) :
    F.p = G.p ∧ HEq F.ε G.ε := by
  -- `δ · γ · λ` depends on every input, so `ε` deletes exactly the coordinates `f` ignores.
  have hu : ∀ H : KWeakCanonicalFactorization f,
      CoordinatewiseEssential (H.δ.toOrderHom ∘ₒ H.γ.toOrderHom ∘ₒ permute H.π) :=
    fun H => ((H.γ.coordinatewiseEssential.comp_permute H.π).comp_injective H.hδ.injective)
  exact F.hε.dim_eq_and_heq_of_essential_postcomp_eq G.hε (hu F) (hu G)
    (F.fac.trans G.fac.symm)

/-- The image of a map is the image of the face block of a weak factorization. -/
lemma KWeakCanonicalFactorization.range_eq {m n : Dim} {f : Cube m →o Cube n}
    (F : KWeakCanonicalFactorization f) : Set.range ⇑f = Set.range ⇑F.δ.toOrderHom := by
  have hs : Function.Surjective ⇑(F.γ.toOrderHom ∘ₒ permute F.π ∘ₒ F.ε.toOrderHom) :=
    F.γ.surjective.comp ((permute_surjective F.π).comp F.hε.surjective)
  exact (congrArg (fun v : Cube m →o Cube n => Set.range ⇑v) F.fac).symm.trans
    (range_comp_of_surjective hs ⇑F.δ.toOrderHom)

/-- The face blocks of two weak factorizations agree. -/
lemma kWeakCanonicalFactorization_face_dim_eq_and_heq {m n : Dim}
    {f : Cube m →o Cube n} (F G : KWeakCanonicalFactorization f) :
    F.q = G.q ∧ HEq F.δ G.δ :=
  F.hδ.dim_eq_and_heq_of_range_eq G.hδ (F.range_eq.symm.trans G.range_eq)

/-- Two minimal words that agree up to input permutations are equal. -/
lemma ConnectionWord.eq_of_isMinimal {p q : Dim} {γ γ' : ConnectionWord p q}
    (hγ : ConnectionLettersCanonical γ.letters) (hγ' : ConnectionLettersCanonical γ'.letters)
    (hmin : γ.IsMinimal) (hmin' : γ'.IsMinimal) {π π' : Equiv.Perm (Fin p)}
    (h : γ.toOrderHom ∘ₒ permute π = γ'.toOrderHom ∘ₒ permute π') : γ = γ' :=
  ConnectionWord.eq_of_code_eq <| le_antisymm
    (hmin γ' _ hγ' (ConnectionWord.toOrderHom_comp_permute_eq h).symm)
    (hmin' γ _ hγ (ConnectionWord.toOrderHom_comp_permute_eq h.symm).symm)

/-- Change the permutation of a minimal factorization by an element of the stabilizer
of `γ`. The result is again a minimal factorization of the same map. -/
def KMinimalFactorization.reperm {m n : Dim} {f : Cube m →o Cube n}
    (F : KMinimalFactorization f) (σ : Equiv.Perm (Fin F.p)) (hσ : σ ∈ F.γ.stabilizer) :
    KMinimalFactorization f where
  __ := F
  π := F.π * σ
  fac := by
    -- `γ · (σ · λ) = (γ · σ) · λ = γ · λ`.
    rw [permute_mul, OrderHom.comp_assoc (permute σ) (permute F.π),
      ← OrderHom.comp_assoc F.γ.toOrderHom (permute σ), show F.γ.toOrderHom ∘ₒ permute σ =
        F.γ.toOrderHom from hσ]
    exact F.fac

/-- **Grandis–Mauri Theorem 8.1, uniqueness, in minimal form.** Two minimal
factorizations of the same map differ only in `λ`, by an element of the stabilizer
of `γ`. -/
theorem kMinimalFactorization_unique {m n : Dim} {f : Cube m →o Cube n}
    (F G : KMinimalFactorization f) :
    ∃ (σ : Equiv.Perm (Fin F.p)) (hσ : σ ∈ F.γ.stabilizer), G = F.reperm σ hσ := by
  obtain ⟨hp, hε⟩ := kWeakCanonicalFactorization_degeneracy_dim_eq_and_heq F.1 G.1
  obtain ⟨hq, hδ⟩ := kWeakCanonicalFactorization_face_dim_eq_and_heq F.1 G.1
  rcases F with ⟨⟨p, q, ε, π, γ, δ, hfac, hεF, hγF, hδF⟩, hminF⟩
  rcases G with ⟨⟨p', q', ε', π', γ', δ', hfac', hεG, hγG, hδG⟩, hminG⟩
  dsimp only at hp hq hε hδ
  subst p' q'
  obtain rfl := eq_of_heq hε
  obtain rfl := eq_of_heq hδ
  -- Cancel the surjection `ε` and the injection `δ` from `hfac.trans hfac'.symm`.
  have hmap : γ.toOrderHom ∘ₒ permute π = γ'.toOrderHom ∘ₒ permute π' := by
    apply OrderHom.ext
    funext y
    obtain ⟨x, rfl⟩ := hεF.surjective y
    apply hδF.injective
    exact congrArg (fun u : Cube m →o Cube n => u x) (hfac.trans hfac'.symm)
  obtain rfl := ConnectionWord.eq_of_isMinimal hγF hγG hminF hminG hmap
  -- `γ · (π'⁻¹ π) = γ`, so `π⁻¹ π'` is in the stabilizer.
  have hσ : π⁻¹ * π' ∈ γ.stabilizer := by
    have h : π'⁻¹ * π ∈ γ.stabilizer := ConnectionWord.toOrderHom_comp_permute_eq hmap
    simpa [mul_inv_rev] using inv_mem h
  refine ⟨π⁻¹ * π', hσ, ?_⟩
  simp only [KMinimalFactorization.reperm, mul_inv_cancel_left]

end Cubical

end AutoformalizationGuide.CaseStudy.CubicalSites
