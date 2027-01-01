# Memory Index

Cross-session knowledge for the autoformalization-guide project.

## Always read before proof work

- [`proof-strategies.md`](proof-strategies.md) — General tactic patterns, goal state discipline, and Lean gotchas

## Reference

- [`lean-pool-gates.md`](lean-pool-gates.md) — Lean Pool's mechanical CI gates and file conventions, i.e. the bar the case study must clear
- [`lake-dependency-pins.md`](lake-dependency-pins.md) — Lake's silent resolution rules (root wins) and the Mathlib olean-cache trap when depending on an archive
- [`porting-mathlib-bumps.md`](porting-mathlib-bumps.md) — what a Mathlib bump costs and why (1 error here vs 13 in the sibling project), the specific breakages seen, and the port-then-clean order
- [`tex-guide-build.md`](tex-guide-build.md) — LaTeX/texlive pitfalls for `guide/`: Perl `latexmkrc`, what `scheme-medium` is actually missing, listings Unicode, `$out_dir`

## Case study (the thing being formalized)

- [`../../AutoformalizationGuide/CaseStudy/CubicalSites/README.md`](../../AutoformalizationGuide/CaseStudy/CubicalSites/README.md) — Grandis–Mauri *Cubical sets and their site* (TAC 11(8), 2003): provenance (moved from `lean-homology@4442fb84`), what the v4.31 → v4.35.0-rc3 port needed (one source change), the eq. (16) erratum the formalization found, what remains (site `K`), and the outstanding gap to the pool bar (23 warnings, proof-length audit)

- [`../../AutoformalizationGuide/CaseStudy/PentagonPacking/HANDOFF.md`](../../AutoformalizationGuide/CaseStudy/PentagonPacking/HANDOFF.md) — Hales–Kusner pentagon packings (arXiv:1602.07220, v010): density bound and uniqueness of the ice-ray proved from one hypothesis `SeparatedCalculations` (the computer calculations), which `NativeCalculations.lean` proves with `native_decide`; which files must not change, because the searches would be repeated; numerical checks of the hypotheses, where the paper source is, open decisions. Read first when working on `PentagonPacking/`.

- [`../../AutoformalizationGuide/CaseStudy/DiscreteHomotopyHypothesis/HANDOFF.md`](../../AutoformalizationGuide/CaseStudy/DiscreteHomotopyHypothesis/HANDOFF.md) — Ivanov–Xu, *The discrete homotopy hypothesis fails for undirected graphs* (arXiv:2612.44664): target Corollary 6.4 only (S²∨S² is not a homotopy retract of any graph nerve), reusing `IntermediateSite` from `CubicalSites/` as the cube category; staged plan, the cited inputs to assume, survey page `rbEXTSNfmkxv` and how to update it. Read first when working on `DiscreteHomotopyHypothesis/`.

## API-specific files — search with rg

To find relevant entries, search the `api/` folder rather than reading files whole:

```bash
rg -i "keyword" .claude/memory/api/
```

Then read the full section from the matching file if needed. Files are created on
demand.

| File | Topics |
| ---- | ------ |
| [`api/cubical-sites.md`](api/cubical-sites.md) | `GeneratedSite` bundling recipe, finite-order iso trick, permutation/face commutation, `ext`/motive pitfalls |

## When to update memory

After completing a tricky proof, check whether the strategy generalizes:

- New general tactic pattern or Lean gotcha? → `proof-strategies.md`
- API-specific proof pattern, pitfall, or useful lemma? → an `api/` file (create one if nothing fits)
- New autoformalization pattern (how a piece of informal prose becomes a Lean statement)? → propose a new `autoformalization/` file and index it here
