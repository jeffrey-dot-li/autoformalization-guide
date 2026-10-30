# Porting Lean across Mathlib bumps

Measured on this project, 2026-10-29. Useful for sizing a bump before committing
to it, and for knowing what to expect.

## What a bump actually cost, twice

Two developments, same source version (`v4.31.0`) → same target (`v4.35.0-rc3`):

| Development | Size | Result |
| --- | --- | --- |
| Grandis–Mauri cubical sites | 4,700 lines, mostly `Fin`/`OrderHom`/`Category` basics | **1 error** (a redundant `rfl`), 23 warnings |
| Eilenberg–Zilber (sibling project) | ~7.3k lines, heavy `simp only` over `HomologicalComplex₂`, Dold–Kan `PInfty`, `SimplexCategory` | **13 errors**, ~890 warnings (pre-bump measurement) |

The predictor is not size, it is **how much of the code sits on churning API**.
Code built on stable primitives survives bumps almost untouched; code whose proofs
are walls of `simp only [...]` against a reorganising API does not.

Corollary for design: the cubical-sites development deliberately models object
types as *dimensions* (`ℕ`) rather than the function types `2ⁿ`, explicitly to
avoid dependent-type transport. That decision is why this port was one line.

## Specific breakages seen at v4.31.0 → v4.35.0-rc3

1. **`rw` now retries `rfl` itself.** `rw [..]; rfl` gives
   `error: No goals to be solved` at the `rfl`. Delete the trailing `rfl`.
2. **Deprecated aliases** (warnings, still work):
   `dif_pos` → `dite_eq_left`, `dif_neg` → `dite_eq_right`, `if_neg` → `ite_eq_right`.
3. **Flexible-tactic linter** (`linter.flexible`, on via
   `weak.linter.mathlibStandardSet`): `simp [..]`/`simp_all [..]` that modify `⊢`
   warn; use `simp only [...]` or `simp?` to get the suggestion.
4. **Unused `simp` arguments and unused variable bindings** are warnings under the
   same option; the pool's warning-free gate means cleaning these, not ignoring them.

## Method

1. Build *the development in its home project first* — establish that "it doesn't
   work" is not the baseline. (`Build completed successfully (837 jobs)`.)
2. Port mechanically (headers, module mode, namespace/import renames) with a
   script, then build and **count** errors; fix the cascade one file at a time.
3. Fix structural cleanup (warnings) *after* the port compiles, so a red build is
   never entangled with lint noise.

## Traps

- Porting script wrote `@[expose] public section` before the imports, because it
  rebranded `import` → `public import` *before* scanning the import block. Lean
  rejects any command before an import in module mode.
- A fresh aggregate/index file with a docstring above its imports hits the same
  rule ("invalid 'import' command, it must be used in the beginning of the file").
