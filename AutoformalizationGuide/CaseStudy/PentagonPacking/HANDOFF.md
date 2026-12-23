# Handoff: pentagon-packing formalization

Updated 2026-12-22, after the uniqueness of the ice-ray was proved. Read this, then `README.md` in
this directory, which lists what is assumed and what is proved.

## Goal

Formalize Hales–Kusner, *Packings of regular pentagons in the plane* (arXiv:1602.07220), working
from manuscript **v010**. The work is on branch `main` (Lean `v4.37.0-rc1`,
Mathlib at TauCeti's pin; see `lakefile.toml`). The user decided that the computer results may be
assumed as hypotheses and that the rest is to be formalized.

## State

- `upperDensity_le_iceRayDensity (H : Calculations)` and `iceRayUniqueness (H : Calculations)` are
  proved. No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. `Calculations` is the only
  part of Theorem 1.1 which is not proved.
- `lake build` passes, without warnings in this directory. The proof-length check passes; the
  longest proof body here has 191 lines (`CornerAngles.lean`), and the limit is 200.
- `scripts/check-gates.sh` still exits with 1, because of 7 linter warnings in
  `CubicalSites/`. They are older than this work.
- The conditional core and uniqueness were committed on 2026-12-22, at the user's request. Commit
  only on request.

## Uniqueness (finished 2026-12-22)

On 2026-12-22 the user decided to keep `Calculations` as a hypothesis, not to work on certificates
for it now, and to prove uniqueness of the ice-ray (`IceRayUniqueness` in `IceRay.lean`).

The hypothesis `near_gamma` was made stronger for this. Before, its second alternative said that the
two areas are those of a point of `Γ`. Now it says that the pair is a point of `Γ` up to an isometry
(`PTriangle.IsGammaPair`). This is what the paper states ("unless the pair is a point of `Γ`"). The
areas alone do not determine the pentagons, so the old form cannot give uniqueness. The density
bound now also depends on the stronger form.

The new form was tested numerically: among dimer pairs with all contacts and total area at most
`2 a_crit + ε`, the largest distance found from the ice-ray dimer was 0.41, 0.029, 0.0045 and
0.0013 for `ε` = 1e-2, 1e-3, 1e-4 and 1e-5 (377 feasible points in total). This is evidence, not
proof.

The steps of the proof of `iceRayUniqueness` (`Uniqueness.lean`):

1. `isGammaPair_of_isDimerPair`: Theorem 6.1 with uniqueness.
2. `exists_finset_strict_or_dimer`: Theorem 2.15 with its equality case. A cluster satisfies the
   strict inequality or is a dimer pair. No new hypothesis was needed for the strict inequalities.
3. `isSaturated_of_optimal`: a periodic packing of optimal density is saturated. Otherwise the
   translates of a hole give a positive density of additional pentagons.
4. `exists_good_disc`: there are arbitrarily large discs in which all triangles belong to dimer
   pairs. The strict clusters have a uniform excess, because `b` has finitely many values.
5. `exists_local_iceRay`: such a disc contains a piece of the ice-ray. For the vector `d` of an
   outer edge and the orientation `q` at its source, `d⁵/q` is the same from both sides, and it has
   four different values for the four outer edges.
6. `eq_image_iceRay`: large pieces of the ice-ray and the periods determine the packing.

This replaces the argument on the torus in the paper, because we have triangulations of the plane
and not of a torus.

## Checks of the hypotheses

A false hypothesis would make the theorem worthless, so the hypotheses were tested numerically
(random starts, SLSQP, nonoverlap by separating axes). This is evidence, not proof. The numbers are
the least areas found. The tests were made for the stronger statements in `ComputerResults`,
`DimerTheorem` and `DimerComputations`, which imply the corresponding fields of `Calculations`.

| Statement | Least value found | Bound |
| --- | --- | --- |
| Lemma 4.11 | 1.23719 | 1.237 |
| `pseudo_shared` | 2.5959 | 2.5807 |
| `pseudo_egressive` | 2.5878 | 2.5807 |
| `pseudo_area` | 2.57382 | 2.57272 |
| `pseudo_area3` | 3.9380 | 3.8791 |
| `pent3` | 3.8998 | 3.8791 |
| `not_large` | 2.5992 | 2.5887 |
| dimer theorem | 2.580716 | 2.580716 (equality expected) |

- Lemma 4.9 has no test in this form. The smallest longest edge found was 1.7226, so there seem to
  be no triangles with all edges at most 1.72, and the hypothesis would be vacuous. With 1.725
  instead of 1.72 it is false (area 1.2848, and `a_crit` is 1.2904). An early version of this test
  reported no violation because it had found no triangle at all.
- `pent4`: no configuration satisfying all assumptions was found. With the bound for the attached
  triangles relaxed by 0.02 to 0.15, the least total was 5.277, and the bound is 5.161.
- `squeeze`: 478,401 random samples, no violation. `isosceles`: least area 1.32, bound 1.2904.
- With the opposite convention for "large angle", `not_large` fails (2.5738). So the orientation in
  `LargeAngle` matters and the one in Lean is consistent with the paper.

The scripts were in a temporary directory and are not in the repository.

## Source material

The paper is in the authors' repository, not in this one:
`thalesant/publications-of-thomas-hales`, directory
`geometry/packings-of-regular-pentagons/pentagon_code`, commit `67d9aef6ef33`.

- `paper/pentagon_v010.tex`, the paper. Section line numbers: §2 at 350, §2.2 at
  596, the main inequality at 888, §3 at 1007, §4 at 1493, §5 (computer lemmas) at
  1800, §6 at 2025, §7 at 2730, §8 at 2897, §9 at 3213, §10 at 3870, App. A at 4190,
  App. B at 5121.
- `paper/label-map.json`, which maps labels to printed numbers.
- `docs/METHOD_AND_ASSURANCE.md`, `docs/CALCULATIONS.md`,
  `docs/pentagon_changes_2016v2_to_v010.md`.

Fetch a file with:

```bash
gh api 'repos/thalesant/publications-of-thomas-hales/contents/geometry/packings-of-regular-pentagons/pentagon_code/paper/pentagon_v010.tex' \
  -H 'Accept: application/vnd.github.raw' > pentagon_v010.tex
```

Put downloads in the session scratchpad, not in the repository. The prior-art survey is at
<https://formalization-survey.vercel.app/survey/0oqKWSD_wIW2>.

## Open decisions (ask the user)

1. **Whether to compare the coordinates of the ice-ray with other sources.** The user confirmed them
   from a picture (`IceRay.lean`).
   - Circumradius 1: down-pentagons at the lattice generated by `(0, 1+κ)` and `(6κσ, 0)`, and
     up-pentagons at `T = (3κσ, σ²−2κ²)` plus that lattice. This is the placement in the source of
     Figure 1.1, with the exact `T` from the ice-ray dimer (`gammaB` and `gammaC` at `t = 0`).
   - Lean proves that it is a periodic packing of density at least `(5−√5)/3`. The lattice
     generated by `(0, 1+κ)` and `2T`, which an earlier version of this file proposed, has
     overlapping pentagons.
   - The coordinates have not been compared with Kusner's thesis or the OCaml code.
2. **How to discharge `Calculations`.** The options are interval arithmetic in Lean or a
   certificate checker. The original jobs took about 18 CPU-hours, so a direct port is not
   realistic. `aZero_lt` and `acrit_lt_of_short` (one triangle in triple contact, three
   parameters) are the smallest cases to try first.
   - The recorded run times (`evidence/timings.json` in the authors' repository) show that about 99%
     of the time is in the meet-in-the-middle jobs. `acrit_lt_of_short`, `aZero_lt`, `isosceles`,
     `squeeze` and `near_gamma` do not need this method, and their jobs take about five minutes in
     total. The largest is `pent3`, with 8.7 hours.
   - These five still need the contact coordinates of the paper's Appendix A in Lean, and the first
     two and `near_gamma` need the classification of triangles in triple contact.
   - Proposed next step, not yet decided: count the boxes that each of the five needs, before writing
     any Lean.

## Possible next steps

- Reduce `pseudo_area3` further. The paper moves the outer pentagon of `T₂` and one pentagon of
  `T₀`. One first has to find the inequality for the larger class and test it numerically.
- Formalize the contact coordinates of Section 3. This would connect `Calculations` to the
  domains in the OCaml code.

## How the work was done

- Four self-contained lemmas were proved by DeepSeek V4.1 Flash, run through `pi`, each in its own
  file and in one attempt, with the statement fixed beforehand: `volume_tri`
  (`VolumeTriangle.lean`), `two_mul_volume_corners_le` (`CornerAngles.lean`),
  `exists_generic_height` (`GenericHeight.lean`) and `volume_stdPentagon` (`PentagonArea.lean`).
  Claude checked them. All definitions and the other proofs are by Claude.
- Friction is recorded as `TODO(guide):` in `MainTheorem.lean`, `Calculations.lean` and
  `ShortTriangle.lean`.

## Lean gotchas

- `𝒫` is Mathlib's powerset notation and cannot be a variable name. Use `𝔓`.
- Definitions that mention the inner product on `ℂ` must be `noncomputable`.
- `+ᵥ` on `Set ℂ` needs the pointwise import. `(u + ·) '' P` avoids it.
- Write `∀ᶠ t : ℝ in 𝓝[>] 0`. Without the type, `(t : ℂ)` in the body makes `t` complex.
- `nlinarith` on the coordinates of three or four points times out. Prove an identity in a
  frame first (`dot_frame`, `det_frame` in `ShortTriangle.lean`), and then the bounds.
- After `fin_cases`, `dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]` normalizes the indices
  without a flexible `simp`.
- The shell is fish. Wrap commands in `bash -c '…'` when the exit status matters.

## Working rules from the user (standing)

- Commit only when asked. Work on `main` (decided 2026-12-22). The remote is the private repository
  `jeffrey-dot-li/autoformalization-guide` on GitHub.
- Subagents only for self-contained proofs with fixed statements, never for definitions or for
  proofs that will be extended. One attempt, then take over. The only model is DeepSeek V4.1
  Flash through `pi`.
- Guide prose follows the plain register of arXiv:2608.23721 (see `assistants.md`).
- Record friction as `TODO(guide):` comments as it happens.
