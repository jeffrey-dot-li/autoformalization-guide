# Autoformalization Guide

> **Dependencies on `main`.** Since 2026-12-22, `main` drops Lean Pool and requires a pinned
> commit of TauCeti directly (Lean `v4.37.0-rc1`, Mathlib at TauCeti's revision), for the
> `Kneser/` library (Lovász's proof of Kneser's conjecture, `lake build Kneser`).
> The pin discussion below describes the earlier Lean Pool setup, which is still on the
> branch `cubical-sites-jk`. Do not restore those pins here. See `lakefile.toml`.

Companion Lean project for an autoformalization guide written in LaTeX
(`guide/`). The guide documents, step by step, how to take an informal
mathematical source and turn it into a checked Lean development that is clean
enough for an archive such as [Lean Pool](https://github.com/LeanPool/lean-pool).

This repo exists for two reasons:

1. **The case study.** `AutoformalizationGuide/CaseStudy/` holds the running
   example that the guide walks through. Everything the guide claims about the
   process is meant to be verifiable by building this directory.
2. **The workflow itself.** The agent-facing workflow (`.claude/`, `assistants.md`,
   `mcp.toml`, `devenv.nix`) is the thing being documented, so it is checked in
   rather than kept in a home directory.

## Pins

This project deliberately **tracks Lean Pool's own pins** rather than the newest
stable Lean/Mathlib:

| Component | Pin | Why |
| --- | --- | --- |
| Lean | `v4.35.0-rc3` | Lean Pool's toolchain. |
| Mathlib | `v4.35.0-rc3` | Lean Pool's Mathlib revision. |
| Lean Pool | `edbe5bd5` | Pinned commit, so the archive cannot move under a half-finished case study. |

The rule that decided this: **an archive's green CI means its code builds at the
archive's pins, not at yours.** Lean Pool's CI runs `lake build LeanPool` against
its own `lean-toolchain` and its own `lake-manifest.json`; no registry can test
its content against every Mathlib revision, because a Mathlib rev is bound to a
toolchain. Pinning to stable Mathlib meant building archive source that nothing
had tested, and it broke:

```text
error: LeanPool/FiveEighthsTheorem/Basic.lean:183:9: unknown tactic
```

That is transitive-import fragility across the `v4.35.0-rc3` → `v4.35.0`
boundary: the file imports only `Mathlib.Algebra.BigOperators.Field` and
`Mathlib.Tactic.Linarith.Frontend`, and in the release candidate that closure
reached `field_simp` while in the stable release it does not (the tactic still
exists in `Mathlib/Tactic/FieldSimp.lean`; it is simply no longer reachable
transitively). Adding `import Mathlib.Tactic.FieldSimp` to that file does fix it
at `v4.35.0` — verified — but a patch living in `.lake/packages/` is not
reproducible from a fresh clone, so matching pins is the supported route.

What we give up: the newest stable Lean and Mathlib, for the duration of the
case study. What we keep: `import LeanPool.…` works as published, which is the
whole point of depending on the archive.

`AutoformalizationGuide/Pool.lean` imports one accepted pool project as a smoke
test, so if a future pin bump breaks this, it fails in a one-line file.

## Three Lake behaviours behind that breakage

All three were reproduced locally. They are worth knowing because the first two
are completely silent, and the third is expensive rather than loud.

1. **Root's revision wins, silently.** When the root package and a dependency pin
   the *same* dependency at different revisions, Lake takes the root's. Pinning
   Mathlib `v4.35.0` overrode Lean Pool's `v4.35.0-rc3` with no warning.
2. **Root's toolchain wins, silently.** A dependency pinning a different
   toolchain does not change `lean-toolchain`; archive sources get compiled by
   whatever toolchain the root declares.
3. **Mismatched transitive pins break the olean cache.** Lake resolves each
   transitive dependency to one revision. If the root's and its dependency's
   Mathlib revs disagree, the shared-dependency revs (`aesop`, `batteries`,
   `plausible`, `Qq`, …) disagree too, and:

   ```text
   Warning: your project pins different versions of some dependencies than Mathlib.
   This will cause `lake exe cache get` to compute wrong hashes.
   error: mathlib: failed to fetch cache
   ```

   A bare `lake build` then falls back to **compiling all of Mathlib from
   source** — an hour of CPU and several GB. The fix, which Mathlib prints
   itself, is to require `mathlib` **last** in `lakefile.toml` so Mathlib's pins
   win; that is why the require sits at the bottom of the file. Confirm the cache
   actually landed rather than trusting `&&`:

   ```bash
   ls .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean   # must exist
   find .lake/packages/mathlib/.lake/build/lib/lean -name '*.olean' | wc -l
   ```

## Layout

```
AutoformalizationGuide.lean          Root module; imports everything (index)
AutoformalizationGuide/
  CaseStudy/CubicalSites/            THE CASE STUDY: Grandis-Mauri, *Cubical sets and their
                                     site* (TAC 11(8), 2003). Moved from lean-homology and
                                     ported to these pins; see its README.md
  CaseStudy/Basic.lean               toolchain sanity check (quoted in the guide)
  Pool.lean                          Lean Pool import smoke test
guide/                               The LaTeX guide itself
  main.tex                           Entry point; latexmk -pdf main.tex
  sections/                          One file per chapter
  listings/                          Lean excerpts, included verbatim
.claude/                             Skills + cross-session memory
assistants.md                        Agent workflow, conventions, gate list
CLAUDE.md                            Session-start reading requirements
```

## Quickstart

```bash
direnv allow            # or: devenv shell   (elan + texlive + node)
lake exe cache get      # prebuilt Mathlib oleans
lake build              # case study + pool smoke test

cd guide && latexmk -pdf main.tex   # or: make
```

## The case study

`AutoformalizationGuide/CaseStudy/CubicalSites/` formalizes Grandis–Mauri,
*Cubical sets and their site* (TAC 11(8), 2003): the restricted, intermediate and
extended cubical sites `I`, `J`, `K`. It was moved from
`jeffrey-dot-li/lean-homology@4442fb84` and ported from Mathlib `v4.31.0` to this
project's pins, which cost **one source change**. Full details, provenance, the
paper erratum the formalization found, and the remaining gap to the pool bar are
in `AutoformalizationGuide/CaseStudy/CubicalSites/README.md`.

## Submitting the case study to Lean Pool

Lean Pool accepts complete, `sorry`-free projects. The mapping from this repo:

| Here | In Lean Pool |
| --- | --- |
| `AutoformalizationGuide/CaseStudy/**` | `LeanPool/<ProjectSlug>/**` |
| (new) `AutoformalizationGuide/CaseStudy/Imports.lean` | `LeanPool/<ProjectSlug>/Imports.lean` (generated by `lake exe mk_all --module`) |
| (new) project card | one file, `LeanPool/projects/<slug>.yaml`, with `provenance: human \| AI \| mix` |

The mechanical gates are listed in `.claude/memory/lean-pool-gates.md`; the prose
version is in `guide/sections/08-registry-submission.tex`.
