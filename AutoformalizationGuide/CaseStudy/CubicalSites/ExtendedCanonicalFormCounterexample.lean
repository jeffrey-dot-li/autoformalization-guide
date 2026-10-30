/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import AutoformalizationGuide.CaseStudy.CubicalSites.ExtendedSite

/-!
# The canonical form of Grandis–Mauri Theorem 8.1, and a counterexample

Grandis–Mauri Theorem 8.1 claims that every map of the extended site `K` factors as

  `f = δ · γ · λ · ε : 2ᵐ → 2ᵖ → 2ᵖ → 2ᵖ⁻ˢ → 2ⁿ`  (Grandis–Mauri eq. (37))

where `ε` is a degeneracy composite, `λ` a coordinate permutation, `γ` a connection
word with *strictly* monotone indices, and `δ` a face composite. This file states
that canonical form (`KCanonicalFactorization`) and shows that the existence half
is false.

A strictly monotone word computes, in each output coordinate, a right-nested chain
`t ⊙ (t' ⊙ (t'' ⊙ ⋯))` (compare the paper's example (32)). The `J`-map
`(t₀ ∨ t₁) ∧ (t₂ ∨ t₃)` is not such a chain under any permutation of its inputs, so it
has no canonical factorization (`[grandisMauri_kCanonicalFactorization_counterexample]`).
The paper's existence argument applies rule (38) to remove repeated indices. That
leaves a permutation inside the word, and moving it to the input side changes the
indices of the connections it passes.

## Conventions

* `γ` is a `ConnectionWord`, whose `letters` are in application order. The paper's
  strictly increasing written indices `j₁ < ⋯ < jₛ` become strictly *decreasing*
  letters (`KConnectionLettersCanonical`).
* `λ` acts by `permute`, and is applied after `ε` and before `γ`.
-/

@[expose] public section

open CategoryTheory

namespace AutoformalizationGuide.CaseStudy.CubicalSites

namespace Cubical

/-!
## The statement
-/

/-- Canonicality of a connection word in `K` (Grandis–Mauri eq. (37)): in
application order the indices strictly decrease. Unlike in `J`, there is no
condition on the signs. -/
def KConnectionLettersCanonical : List (ℕ × Fin 2) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.1 < a.1 ∧ KConnectionLettersCanonical (b :: rest)

/-- The weight `α` carried by the connection at index `i`, if `i` is an index. -/
def ConnectionWord.weight {p q : Dim} (γ : ConnectionWord p q) (i : ℕ) : Option (Fin 2) :=
  γ.letters.lookup i

/-- Condition (35): the transposition `(i, i+1)` is a generator of `Sₚ(j, α)` when
`i` is an index and `i+1` is either not an index or an index of the same weight. -/
def ConnectionWord.IsBlockSwap {p q : Dim} (γ : ConnectionWord p q) (i : ℕ) : Prop :=
  (γ.weight i).isSome ∧ (γ.weight (i + 1) = none ∨ γ.weight (i + 1) = γ.weight i)

/-- The subgroup `Sₚ(j, α) ⊆ Sₚ` of eq. (35): the permutations preserving the
blocks of the decomposition `Dₚ(j, α)`. -/
def ConnectionWord.blockSubgroup {p q : Dim} (γ : ConnectionWord p q) :
    Subgroup (Equiv.Perm (Fin p)) :=
  Subgroup.closure {σ | ∃ (i : ℕ) (h : i + 1 < p), γ.IsBlockSwap i ∧
    σ = Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩}

/-- The canonical factorization `f = δ · γ · λ · ε` of a `K`-map (eq. (37)). -/
structure KCanonicalFactorization {m n : Dim} (f : Cube m →o Cube n) where
  /-- Dimension after deleting unused input coordinates. -/
  p : Dim
  /-- Dimension after applying connections and before inserting constants. -/
  q : Dim
  /-- The initial degeneracy composite. -/
  ε : 𝕀 m ⟶ 𝕀 p
  /-- The coordinate permutation `λ`. -/
  π : Equiv.Perm (Fin p)
  /-- The canonical connection word. -/
  γ : ConnectionWord p q
  /-- The final face composite. -/
  δ : 𝕀 q ⟶ 𝕀 n
  /-- The four blocks compose to the original map. -/
  fac : δ.toOrderHom.comp (γ.toOrderHom.comp ((permute π).comp ε.toOrderHom)) = f
  /-- The first block contains only degeneracies. -/
  hε : IsDegeneracyComposite ε
  /-- The connection indices strictly decrease in application order. -/
  hγ : KConnectionLettersCanonical γ.letters
  /-- The final block contains only faces. -/
  hδ : IsFaceComposite δ

/-!
## The counterexample
-/

/-- Products of maps, read as in the paper: the rightmost factor is applied first. -/
local infixr:80 " ∘ₒ " => OrderHom.comp

/-- The connection `γ_i^α`. The dimension is inferred from the surrounding product. -/
local notation "γ[" i ", " α "]" => connection _ i α

/-- The interchange `σ_i` of the adjacent coordinates `i` and `i + 1`. -/
local notation "σ[" i "]" => permute (Equiv.swap i (i + 1))

/-- The transposition of the coordinates `i` and `j`. -/
local notation "τ[" i ", " j "]" => permute (Equiv.swap i j)

/-- The map `(t₀ ∨ t₁) ∧ (t₂ ∨ t₃) : 2⁴ → 2`: merge `t₂, t₃` by `max`, then `t₀, t₁`
by `max`, then the two results by `min`. -/
def balancedConnection : Cube 4 →o Cube 1 := γ[0, 1] ∘ₒ γ[0, 0] ∘ₒ γ[2, 0]

/-- Grandis–Mauri's rewriting of the balanced word, which does not reach a strict word.
Rule (38) removes the repeated index `0, 0` at the price of a permutation in the
middle. Moving that permutation to the input side turns `γ_{2,0}` into `γ_{0,0}`, so the
indices become `0, 1, 0` in application order, with a descent instead of a repeat. -/
lemma balancedConnection_eq :
    balancedConnection = γ[0, 1] ∘ₒ γ[1, 0] ∘ₒ γ[0, 0] ∘ₒ τ[1, 3] ∘ₒ τ[0, 2] := by
  calc balancedConnection
      = γ[0, 1] ∘ₒ γ[0, 0] ∘ₒ γ[2, 0] := rfl
    -- rule (38): `γ_{0,1} γ_{0,0} = γ_{0,1} γ_{1,0} σ₀ σ₁`; the permutation `σ₀ σ₁` sends
    -- `(x₀, x₁, x₂)` to `(x₂, x₀, x₁)`
    _ = γ[0, 1] ∘ₒ γ[1, 0] ∘ₒ σ[0] ∘ₒ σ[1] ∘ₒ γ[2, 0] := by
        refine OrderHom.ext _ _ (funext fun x => ?_)
        revert x
        decide
    -- move the permutation past `γ_{2,0}`: it becomes `γ_{0,0}` on the permuted inputs
    -- `(x₂, x₃, x₀, x₁)`, so the index `2` becomes `0`
    _ = γ[0, 1] ∘ₒ γ[1, 0] ∘ₒ γ[0, 0] ∘ₒ τ[1, 3] ∘ₒ τ[0, 2] := by
        refine OrderHom.ext _ _ (funext fun x => ?_)
        revert x
        decide

lemma balancedConnection_apply (x : Cube 4) :
    balancedConnection x 0 = min (max (x 0) (x 1)) (max (x 2) (x 3)) := by
  revert x
  decide

/-- The balanced map is a map of `J`, hence of `K`. -/
lemma isKGen_balancedConnection : IsKGen 4 1 balancedConnection :=
  .intermediate <| .comp (.comp (.connection 3 2 0) (.connection 2 0 0)) (.connection 1 0 1)

/-- The balanced map depends on each of its inputs. -/
lemma coordinatewiseEssential_balancedConnection :
    CoordinatewiseEssential balancedConnection := by
  unfold CoordinatewiseEssential CoordinateIndependent
  decide

/-- No strictly monotone word `γ : 2⁴ → 2`, after any permutation, is the balanced
map. Strictness forces the indices `2, 1, 0` in application order, which leaves
finitely many cases. -/
lemma ConnectionWord.toOrderHom_comp_permute_ne_balancedConnection
    (γ : ConnectionWord 4 1) (hγ : KConnectionLettersCanonical γ.letters)
    (π : Equiv.Perm (Fin 4)) :
    γ.toOrderHom.comp (permute π) ≠ balancedConnection := by
  rcases γ with _ | ⟨i, c, _ | ⟨j, b, _ | ⟨k, a, _ | ⟨l, _, _⟩⟩⟩⟩
  rotate_left
  · exact l.elim0
  simp only [ConnectionWord.letters, KConnectionLettersCanonical, and_true] at hγ
  -- Strictness `k < j < i` with `i < 3` forces `(i, j, k) = (2, 1, 0)`.
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  simp only at hγ
  obtain rfl : i = 2 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl : k = 0 := by omega
  have key : ∀ a b c : Fin 2, ∀ σ : Equiv.Perm (Fin 4), ∃ x : Cube 4,
      connection 1 0 a (connection 2 1 b (connection 3 2 c (permute σ x))) ≠
        balancedConnection x := by
    decide
  obtain ⟨x, hx⟩ := key a b c π
  exact fun h => hx (congrArg (fun u : Cube 4 →o Cube 1 => u x) h)

/-- **Grandis–Mauri Theorem 8.1 (existence) is false.** The `K`-map
`(t₀ ∨ t₁) ∧ (t₂ ∨ t₃) : 2⁴ → 2` has no canonical factorization `δ · γ · λ · ε` with
strictly monotone connection indices.

Since the map depends on every input, `ε` deletes nothing; since it is
surjective, `δ` inserts nothing. That leaves `γ · λ` with `γ : 2⁴ → 2` strict, which
`ConnectionWord.toOrderHom_comp_permute_ne_balancedConnection` rules out. -/
theorem grandisMauri_kCanonicalFactorization_counterexample :
    IsKGen 4 1 balancedConnection ∧ IsEmpty (KCanonicalFactorization balancedConnection) := by
  refine ⟨isKGen_balancedConnection, ⟨fun F => ?_⟩⟩
  obtain ⟨p, q, ε, π, γ, δ, fac, hε, hγ, hδ⟩ := F
  -- `ε` keeps every coordinate: a deleted coordinate would be ignored by the map.
  have hp : p = 4 := by
    obtain ⟨σ, hσ, hsel⟩ := hε.exists_coordinateSelector
    refine le_antisymm hε.dim_le (not_lt.mp fun hlt => ?_)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range σ := by
      by_contra! h
      have := Fintype.card_le_of_surjective σ fun i => h i
      simp only [Fintype.card_fin] at this
      exact absurd hlt (not_lt.mpr this)
    refine coordinatewiseEssential_balancedConnection i fun x y hxy => ?_
    rw [← fac]
    refine congrArg (fun z => δ.toOrderHom (γ.toOrderHom (permute π z))) (funext fun j => ?_)
    exact (hsel x j).trans ((hxy _ fun h => hi ⟨j, h⟩).trans (hsel y j).symm)
  subst hp
  obtain rfl : ε = 𝟙 (𝕀 4) := hε.eqToHom_of_dim_eq rfl
  -- `δ` inserts nothing: through `2⁰` the map would be constant.
  have hq : q = 1 := by
    refine le_antisymm hδ.dim_le (Nat.one_le_iff_ne_zero.mpr fun hq0 => ?_)
    subst hq0
    have h : balancedConnection 0 = balancedConnection 1 := by
      rw [← fac]
      exact congrArg δ.toOrderHom (Subsingleton.elim _ _)
    exact absurd h (by decide)
  subst hq
  obtain rfl : δ = 𝟙 (𝕀 1) := hδ.eqToHom_of_dim_eq rfl
  exact γ.toOrderHom_comp_permute_ne_balancedConnection hγ π fac

end Cubical

end AutoformalizationGuide.CaseStudy.CubicalSites
