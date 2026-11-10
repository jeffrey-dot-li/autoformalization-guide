# Cubical sites API notes

## Bundling a new site: use `GeneratedSite`

`GeneratedSite.lean`: give an `IsCubeFamily P` instance (id + comp closure) and a
`HasSplitFactorization P` instance (every map = split surjection ≫ injection, both in
`P`). The BM generalized Reedy instance on `GeneratedSite P` is then automatic. J and K
are three-line instantiations; the only real work is the split factorization.

- bijective endomorphism ⇒ `IsIso`: `GeneratedSite.isIso_of_bijective` (finite-order
  argument: `orderOf (Equiv.ofBijective _ hf)`, `Equiv.Perm.iterate_eq_pow`,
  `pow_orderOf_eq_one`). Works for any family; no generator knowledge needed.
- Moving a permutation past a face: `permute_comp_face` /
  `IsFaceComposite.permute_comp` (uniform; avoids the 4-case relation (29)).
- J split section: `JFactorization.exists_section`.

## The I site is `RestrictedSite := GeneratedSite IsGen`

There is no category instance on `Dim` any more (no `CubeHom`). Morphisms of I are
`𝕀 n ⟶ 𝕀 m`, where `𝕀 n : RestrictedSite` is an abbrev for `⟨n⟩`. Write `𝟙 (𝕀 n)` and
`𝕀 (n + 1)` (not `𝕀 n + 1`). The I predicates (`IsFaceAtom`, `IsFaceComposite`,
`IsDegeneracyComposite`) stay indexed by `Dim`, so `subst`/`le_antisymm` on dimensions
still work; `eqToHom_of_dim_eq` takes `h : n = m` and returns `eqToHom (congrArg 𝕀 h)`.
The underlying map is `f.toOrderHom` and its generation proof is `f.mem`. Ext is
`GeneratedSite.hom_ext`, and cancellation is `GeneratedSite.cancel_epi_of_surjective` /
`cancel_mono_of_injective`.

## Pointwise identities between connections/permutations (`Fin` index arithmetic)

Pattern that works (see `ExtendedCanonicalForm.lean`: `connection_comp_swap_of_lt`,
`connection_comp_connection_comp_swap`):
1. `decide`-check the identity at small `n` via `lean_run_code` first.
2. `apply OrderHom.ext; funext x k`, `change` to the applied form, `by_cases hk : k = i`.
3. Rewrite with `connection_apply_self` / `connection_apply_of_ne`, `permute_apply`,
   `Equiv.swap_apply_of_ne_of_ne`. Use `simp only` when the same lemma must fire at two
   nested positions (`rw` instantiates the metavariables once and stops).
4. Close index side goals on **values**: `simp only [ne_eq, Fin.ext_iff, val_succAbove,
   Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega`. `val_succAbove` is a local
   helper (Mathlib has no `Fin.val_succAbove`).
5. If the goal is `x idx₁ = x idx₂`, do `congr 1; rw [Fin.ext_iff, Equiv.swap_apply_def]`
   *before* splitting. A brute `split_ifs <;> simp_all [Fin.succAbove]` on the unreduced
   goal leaves nested `if`s inside `x (…)` that omega can't see.
- After `simp_all`, conditions may be in hypotheses: use `(try split_ifs at *) <;> omega`.
- Algebra of `connectionOp` (comm, left_comm): `revert α x y z; decide`.

## Pitfalls

- `if_pos`/`if_neg` are deprecated at this pin: use `simp only [h, ↓reduceIte] at hyp`.

- `ext x : 2` on a `GeneratedSite`/`CubeHom` equality does **not** introduce `x`
  (`OrderHom.ext` takes no binder pattern there). Write
  `apply hom_ext; apply OrderHom.ext; funext x`.
- Rewriting `F.fac : F.i ≫ F.p = f` for `F : MapFactorizationData _ _ f` fails with
  "motive is not type correct", because `F`'s type mentions `f`. Rewrite with
  `hFG : F.i ≫ F.p = G.i ≫ G.p := F.fac.trans G.fac.symm` instead.
- A `def Equiv.Perm.foo` declared inside `namespace …Cubical` becomes
  `Cubical.Equiv.Perm.foo`, so `π.foo` dot notation fails. Use a plain name (`permRemoveAt`).
- Faithfulness for a functor into a `GeneratedSite`: `map_injective h := hom_ext (by injection h)`.

## Notation (`∘ₒ`, `δ[i, ε]`, `ε[i]`, `γ[i, α]`, `σ[i]`, `τ[i, j]`)

All scoped in `…CubicalSites.Cubical`, declared next to the definition they abbreviate
(`GeneratedSite`, `CubicalSite`, `ExtendedSite`). Use them in new code.

- Use `scoped notation3`, not `scoped notation` + `@[scoped app_unexpander]`: the scoped
  unexpander never fired (Lean v4.35.0-rc3, tested in a module file); `notation3`
  generates a delaborator that respects scoping, so goals print as `γ[i, α]`.
- The dimension is `_`, inferred from the index type. Where the index type is
  `Fin (n + (t + 1))` but a lemma is stated at `n + t + 1`, `rw`/`simpa` fail on the
  syntactic mismatch. Keep the explicit `connection (n + t + 1) …` form there (done in
  `absorb`/`absorbAt` and one `change` in the staircase lemma, with comments).
- `∘ₒ` is `infixr:80`: `(a ∘ₒ b) ∘ₒ c` and `a ∘ₒ b ∘ₒ c` are different terms (`rfl`-equal,
  but not for `rw`). Keep the parentheses that the proof relies on.

## Theorem 8.1 uniqueness (StrictConnectionWord.lean, ExtendedCanonicalForm.lean)

- Strict (`KConnectionLettersCanonical`) letters are J-canonical (`.toJ`), so
  `ConnectionWord.eq_of_canonical_of_toOrderHom_eq` gives word = word from map = map.
- Closed form: `γ x k = chainVal γ.weight x (γ.blockStart k)`. Prove facts about strict
  words through it, not by induction on the word.
- Permutation arguments: transport map-defined relations (`DependsAt`, `Kills`,
  `Precedes`) along `x ↦ x ∘ τ`, then descent on `∑ j τ⁻¹(j)` (bounded by
  `Monovary.sum_mul_comp_perm_le_sum_mul`; `Equiv.Perm.monotone_iff` for the base case).
- Lemmas over `Fin p` positions recurse with `termination_by p - j` directly in the
  proof. Inside the recursion, section variables (`hw`) are not re-passed.
- `omega` treats `↑(⟨j + 1, h⟩ : Fin p)` as an atom: add `have : (⟨j+1,h⟩ : Fin p).val = j+1 := rfl`.

## Theorem 8.1 weak existence (ExtendedWeakCanonicalForm.lean)

- Moving permutations past generators: `permInsert a b π` (`a ↦ b`,
  `a.succAbove k ↦ b.succAbove (π k)`, built from `finSuccEquiv'` and `optionCongr`)
  handles both `π · εᵢ` and `π · γᵢ,α`. `permRemoveAt` handles `εᵢ · π` and `π · δⱼ`.
  Lift to composites by induction on `IsGen`/`IsJGen`/`IsDegeneracyComposite`. The `comp`
  case is always `rw [← comp_assoc, h₁, comp_assoc, h₂, comp_assoc]`.
- `permute_mul π ρ = permute ρ ∘ₒ permute π` (contravariant): pick `π * π''` when
  `permute π''` is applied first.
- A `ConnectionLettersCanonical` goal on a concrete word is not `Decidable`. Use
  `simp [word, ConnectionWord.letters, ConnectionLettersCanonical]`.

## Theorem 8.1 minimal canonical form (ExtendedMinimalCanonicalForm.lean)

- "Smallest representative" canonical forms: minimize a key over a `Set` shown finite by
  `Set.Finite.of_finite_image` (finite range of `τ ↦ γ ∘ₒ permute τ` + injectivity of
  canonical words on maps), then `hS.toFinset.exists_min_image`. Uniqueness is
  `le_antisymm` on the key plus an injective key.
- Lexicographic key on letters: map `(i, α) ↦ 2i + α` and use `List ℕ`'s
  `List.instLinearOrder`. `Lex (ℕ × Fin 2)` had no `LinearOrder` instance with the
  imports at hand.
- `ConnectionWord.eq_of_letters_eq` was `private`; it is public now.
