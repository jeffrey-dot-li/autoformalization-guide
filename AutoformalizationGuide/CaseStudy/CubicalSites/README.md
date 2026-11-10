# Case study: Grandis–Mauri cubical sites

The guide's running example, moved here from `lean-homology` and ported to this
project's pins.

## Source

| | |
| --- | --- |
| Paper | Marco Grandis and Luca Mauri, *Cubical sets and their site*, Theory and Applications of Categories **11** (2003), no. 8, 185–211 |
| URL | <http://www.tac.mta.ca/tac/volumes/11/8/11-08.pdf> |
| Abstract | <http://www.tac.mta.ca/tac/volumes/11/8/11-08abs.html> |
| MSC | 18G30, 55U10, 18D10, 18C10, 20F05, 20F10 |

The paper characterises the *extended cubical site* `K` (faces, degeneracies,
connections, interchanges) by generators and relations, and by being the
classifying category of a monoidal algebraic theory of symmetric cubical monoids.
Analogous results are given for the restricted site `I` (faces + degeneracies) and
the intermediate site `J` (+ connections).

## Where the code came from

Moved from `jeffrey-dot-li/lean-homology` at commit `4442fb84` (2026-09-09), from
`HomologyLean/InfinityCategories/`, where it was green at Lean/Mathlib `v4.31.0`
(`Build completed successfully (837 jobs)`, zero `sorry`, zero `admit`).

Moved (the dependency closure of the cubical sites):

| File | Lines |
| --- | --- |
| `CubicalSite.lean` | 4705 |
| `GeneralizedReedyCategory.lean` | 315 |
| `AbsoluteLimits.lean` | 63 |
| `WideSubcategory.lean` | 62 |
| `Imports.lean` | 27 (aggregate, new here) |

**Left behind, deliberately:** `EilenbergZilbergCategory.lean` (1100 lines) and
`Ch1.lean` (107 lines). Neither is imported by the cubical-sites closure.
`EilenbergZilbergCategory` carries the EZ `Presheaf` decomposition machinery that
the plan's Phase 5 payoff needs (skeleta, `existsUnique_minusDecomposition`), so
bring it in when that phase starts; `Ch1.lean` contains a real `sorry` and is not
part of this paper.

## What the port needed

Mathlib `v4.31.0` → `v4.35.0-rc3`: **one source change**.

`CubicalSite.lean:256` had a trailing `rfl` after an `rw` that now closes the goal
by itself (`rw` retries `rfl` internally in current Lean), which is a
`No goals to be solved` error. Removing the redundant line was the whole port.

That is a real result about this codebase, not luck: the development is built on
stable APIs (`Fin` arithmetic, `OrderHom`, `Category` basics, `Fintype.card`), and
the plan's deliberate decision to model objects as dimensions `ℕ` rather than
function types avoided the dependent-type transport that usually rots across
Mathlib bumps.

## Current status

- `lake build` green (1614 jobs), case study wired into the barrel via
  `AutoformalizationGuide.CaseStudy.CubicalSites.Imports`.
- Mathematical state, from `lean-homology/.claude/plans/cubical-sites-gr-ez.md`:
  - site `I`: complete, `RestrictedSite := GeneratedSite IsGen` with its Berger–Moerdijk
    generalized Reedy instance;
  - site `J`: connections defined, canonical factorization complete —
    `existsUnique_jCanonicalFactorization` (**Theorem 5.1**), axiom-clean
    (`propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`);
  - site `J` bundled (`IntermediateSite.lean`): `IntermediateSite := GeneratedSite IsJGen`,
    a BM generalized Reedy instance, and the faithful Reedy inclusion `I ⥤ J`;
  - site `K` (`ExtendedSite.lean`): interchanges, all coordinate permutations in `K`
    (`isKGen_permute`), `ExtendedSite := GeneratedSite IsKGen` with a BM generalized
    Reedy instance, the Reedy inclusion `J ⥤ K`, and `not_ordinaryReedy` (the
    interchange is a nontrivial automorphism, so no strict Reedy structure exists);
  - Theorem 8.1, existence: **false as printed**. See "Theorem 8.1 erratum" below and
    `ExtendedCanonicalFormCounterexample.lean`;
  - Theorem 8.1, existence, **weak form proved** (`exists_kWeakCanonicalFactorization`,
    `ExtendedWeakCanonicalForm.lean`, 2026-11-10): `f = δ · γ · λ · ε` with `γ` only
    J-canonical (condition `(*)` of Theorem 5.1). Route: every K-map is a J-map after a
    permutation (`IsKGen.exists_isJGen_comp_permute`), then Theorem 5.1. In this form `γ`
    is not unique (`kWeakCanonicalFactorization_not_unique`: `(t₀ ∨ t₁) ∧ t₂`);
  - Theorem 8.1, **corrected canonical form, both halves proved**
    (`ExtendedMinimalCanonicalForm.lean`, 2026-11-10): a weak factorization whose `γ` is
    lexicographically minimal (letter `(i, α)` ↦ `2i + α`) among the J-canonical words
    `γ · τ`. Existence: `exists_kMinimalFactorization`. Uniqueness:
    `kMinimalFactorization_unique`, `λ` up to the stabilizer `{τ | γ · τ = γ}`. The
    condition is "smallest", not an explicit rule on the word. An explicit rule (sorted
    subtrees) and the presentation of `K` by generators and relations are open;
  - Theorem 8.1, uniqueness: **proved** (`kCanonicalFactorization_unique`, 2026-10-31):
    two canonical factorizations differ only in `λ`, by an element of `Sₚ(j,α)`.
    Axiom-clean. The proof replaces the paper's steps (a)–(b) by a descent argument
    over a closed form for strict words (`StrictConnectionWord.lean`).

### Theorem 8.1 erratum (2026-10-30)

Theorem 8.1 says every `K`-map factors as `δ · γ · λ · ε` with *strictly* increasing
connection indices `j₁ < ⋯ < jₛ`. The `J`-map `f(t) = (t₀ ∨ t₁) ∧ (t₂ ∨ t₃) : 2⁴ → 2` has no
such factorization (`grandisMauri_kCanonicalFactorization_counterexample`, axiom-clean,
the finite part by kernel `decide`):
- `f` depends on every input, so `ε = id`.
- `f` is surjective, so `δ = id`.
- So `γ : 2⁴ → 2` has indices `(1,2,3)`, which computes `t ⊙ (t' ⊙ (t'' ⊙ t'''))`. No
  choice of weights and `λ ∈ S₄` gives `f`.

The paper's existence proof uses rule (38) to remove repeated indices. That leaves a
permutation in the middle of the word, and moving it to the input side changes the
indices of the connections it passes; the paper does not address this.

**This is not an encoding artifact.** The paper's own example (32) fixes the meaning of
a strict word as a right-nested chain (`γ₁⁻ γ₂⁺ ↦ t₁ ∨ (t₂ ∧ t₃)`), and Remark 8.3 relies
on exactly this: "ϕ should be of the form xᵢ ∧ (…) or xᵢ ∨ (…)". The counterexample
contradicts that sentence directly. Buchholtz–Morehouse (*Varieties of cubical sets*,
2017) identify `K` with `ℂ(we, ∨∧)`, whose terms include `(x₁ ∨ x₂) ∧ (x₃ ∨ x₄)`.

**Literature check (2026-10-30, not exhaustive):** no published erratum or later
correction was found. The TAC article page, Grandis's 2009 Cahiers paper on symmetries,
Campion's *Cubical sites as Eilenberg–Zilber categories*, Kapulkin–Lindsey–Wong (2019)
and arXiv:2508.14639 cite the paper, but none states the strict `K` normal form or
flags it. Campion's Fact 7.2 uses only a weak `i c s r p` factorization with `c` an
arbitrary connection composite, so it does not depend on the false claim.

### How `J` and `K` were bundled (2026-10-29)

`GeneratedSite.lean` builds the category once, for any family `P` of cube maps that is
closed under identities and composition. It proves the whole BM Reedy instance from a
single hypothesis, `HasSplitFactorization P`: every map is a split surjection of `P`
followed by an injection of `P`. Two observations made this generic:

- *bijective ⇒ iso needs no generators.* A bijection of the finite set `2ⁿ` has finite
  order `k + 1`, so `f^[k]` is its inverse, and it is a composite of copies of `f`. This
  replaced I's own factor-and-split argument.
- *K needs one relation, not table (29).* `K` contains every permutation (Mathlib's
  `mclosure_swap_castSucc_succ`), so `permute π ∘ δⱼ = δ_{π⁻¹ j} ∘ permute π'` covers all
  four interchange/face cases of (29) at once. Postcomposing the face block with a
  `J`-map is handled by `exists_jFactorization`. The four index cases of (29) were checked
  by `decide` at `n = 3` before this route was chosen, but they are not needed.

I was then moved onto the same construction: `RestrictedSite := GeneratedSite IsGen`, with
`𝕀 n` the `n`-cube. The I-site predicates (`IsFaceComposite`, `IsDegeneracyComposite`, …)
stay indexed by `Dim`, and only morphism types changed (`n ⟶ m` became `𝕀 n ⟶ 𝕀 m`), so
the J development needed no proof changes. The hand-written `CubeHom` category,
cancellation lemmas and Reedy instance were deleted, and `CubicalSite.lean` went from
4718 to 4440 lines. The full build was green on the first attempt after the rewrite.
- A corrected relation is recorded in the code: Grandis–Mauri's printed absorbing
  case of eq. (16) (`j = i-1`, `α ≠ β`) has an index error; the file proves the
  corrected version and carries a Lean-checked counterexample to the printed one
  (`grandisMauri_connection_face_counterexample`). That is a paper erratum found
  by formalization — prime material for the guide.

## State against the Lean Pool bar

`scripts/check-gates.sh AutoformalizationGuide` — **all local gates pass**:

```
ok    no banned constructs (sorry, axiom, set_option, #check, broad import Mathlib, ...)
ok    all files carry the copyright header
ok    all files declare 'module'
ok    no file over the 10000-line cap
ok    lake build clean
ok    build warning-free
```

`scripts/check-proof-lengths.py` — no proof body over the 200-line cap (largest 132).

Axiom audit (scratch `#print axioms`, never committed) — `existsUnique_jCanonicalFactorization`
(Theorem 5.1), `jCanonicalFactorization_unique`, `grandisMauri_connection_face_counterexample`,
`grandisMauri_kCanonicalFactorization_counterexample`,
`instBMGeneralizedReedyCategoryRestrictedSiteNat` (and the J/K instances) all depend only on
`propext`, `Classical.choice`, `Quot.sound`. The environment-wide audit (every compiled
declaration, including elaborator auxiliaries) is pool CI's job.

The 23 warnings recorded at the port are **cleaned** (see below); this section is kept as
the record of what the port left behind.
### The warning cleanup (done)

23 warnings → 0, in three passes, each verified by rebuilding:

| Kind | Count | Fix |
| --- | --- | --- |
| unused `simp` args | 6 | delete the listed argument (`Fin.val_mk` etc.) |
| deprecated aliases | 5 | `dif_pos`/`dif_neg`/`if_neg` → `dite_eq_left`/`dite_eq_right`/`ite_eq_right` (verified same signature argument-for-argument) |
| unused binders | 2 | rename to `_` |
| `letI` on a prop-valued binding | 3 | `linter.style.haveILetI`: `let` is preferred |
| flexible tactics | 7 | `simp?`/`simp_all?` to collect the suggestion, then `simp only [...]` |

The flexible tactics were the only ones needing care: suggestions were collected in a single
build (one `simp?` per site), unions taken where a `<;>` split produced four goals, and the
successive unused-argument warnings removed. Replacing a flexible `simp` with `simp only`
also hardens the proofs, which the pool's quality rubric favours.

### Historical notes

2. ~~Proof-length audit not yet run.~~ **PASSES.** `scripts/check-proof-lengths.py`
   (which reuses the pool's own `_check_proof_sizes` rather than reimplementing the
   rule) reports no proof body over the 200-line cap. Largest proof bodies:

   | Lines | Location |
   | --- | --- |
   | 132 | `CubicalSite.lean:1578` |
   | 125 | `CubicalSite.lean:889` |
   | 104 | `CubicalSite.lean:3522` |
   | 101 | `CubicalSite.lean:2153` |
   | 101 | `CubicalSite.lean:2433` |

   The audit is calibrated: with `PROOF_LINE_LIMIT=40` the same code path flags
   those five, so a green run means something. Note the pool's threshold is
   hardcoded at 200, so a non-default limit is necessarily decided locally.
3. **File size**: 4705 lines is within the 10,000-line cap, but the plan already
   anticipates splitting into site/maps and EZ-instance modules.
4. **Registry metadata**: a card at `LeanPool/projects/<slug>.yaml` (slug, `provenance`, source with
   `doi`/`url`, `main_declarations`, `main_results`, `tags`, `msc`) — see
   `guide/sections/08-registry-submission.tex`.

## Reuse audit: what Mathlib and Lean Pool already provide

Searched 2026-10-29 against Mathlib `v4.35.0-rc3` and the pinned pool
(`edbe5bd5`, 317 projects). Recorded because the answer is the novelty argument,
and because re-running the search is otherwise repeated work.

**Lean Pool: nothing reusable.** No project mentions any of our infrastructure
names (`GeneralizedReedyCategory`, `EilenbergZilberCategory`, `CampionEZ`,
`isIso_eqToHom`, `BergnerRezk`, `WideSubcategory`), and none formalizes cubical
sets, connections or Reedy categories --- the `cubical`/`reedy` keyword hits are
incidental words in unrelated analysis projects. Pool projects additionally may
not import each other, so pool code could never be a dependency here. It is
relevant only as prior art for the review.

**Mathlib: one instantiated, two identified.**

| Opportunity | Status |
| --- | --- |
| `Fin.succAbove_succAbove_succAbove_predAbove` (`Data/Fin/SuccPred.lean:937`) is the general two-hole embedding identity; our `succAbove_succAbove_comm` (13 uses) is its `j ≤ i` case | **done** --- instantiated via `succAbove_castSucc_of_le` and `predAbove_castSucc_of_le`; proof body 6 → 3 lines, statement unchanged |
| `SimplexCategory.isIso_of_bijective` (`AlgebraicTopology/SimplexCategory/Basic.lean:682`) proves in 3 lines what our ~70-line block proves, via `isIso_of_reflects_iso` + `ConcreteCategory.isIso_iff_bijective` | **identified** --- requires a `ConcreteCategory` instance plus a hand-proved `ReflectsIsomorphisms`, and that instance's proof contains the same "the inverse is generated" argument we already make. It relocates work into a reusable instance that would also yield `bijective_of_isIso` and the epi/mono characterisations |
| Mathlib's `AlgebraicTopology/Reedy/Basic.lean` (`ReedyStructure`, 226 lines) does *ordinary* Reedy via two `MorphismProperty`s --- shape-adjacent to our `WideSubcategory` + `GeneralizedReedyCategory` | **identified** --- site `I` is strict, so it could instance this and inherit `exists_fac`/`unique`/`degHom_*`, but `K`'s automorphisms force generalized Reedy, so our class stays regardless. Value is relating the two explicitly, since a reviewer will ask why both exist |

**Consequence for the project card:** our infrastructure classes have no
counterpart in Mathlib or the pool. That absence is the novelty argument, and the
card should state it rather than leave the reviewer to discover it.

## Note on the paper

The published article contains at least one wrong index in eq. (16), so the guide
should treat "the source is not always right" as a first-class outcome of
autoformalization rather than a curiosity. The counterexample theorem is the
evidence.
