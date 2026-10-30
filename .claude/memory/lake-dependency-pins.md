# Lake dependency pins when depending on an archive

Hard-won, non-obvious, and mostly silent. Recorded because it cost a full
Mathlib source build to discover (Oct 2026).

## Setup that produced it

A project pinned to latest stable (`lean-toolchain: leanprover/lean4:v4.35.0`,
`mathlib v4.35.0`) requiring `LeanPool/lean-pool` at a commit. Lean Pool itself
pins Lean `v4.35.0-rc3` and Mathlib `v4.35.0-rc3`, so its transitive dependency
revisions (`aesop`, `batteries`, `plausible`, `Qq`, `Cli`, `proofwidgets`,
`importGraph`, `LeanSearchClient`) are rc3-era.

## The three behaviours

1. **Same package pinned at two revisions → root wins, silently.** Verified:
   root requiring `mathlib v4.35.0` plus a dependency requiring
   `mathlib v4.35.0-rc3` resolves to the root's revision (fetched tag
   `v4.35.0`, rev `56a00585`). No warning.
2. **Dependency pins an older toolchain → root's `lean-toolchain` is kept.**
   Verified with a root at v4.35.0-rc3 and a dep at v4.31.0: Lake kept the root
   value. No warning.
3. **Transitive dependency revisions disagree with Mathlib's pins → the olean
   cache is unusable, and the failure mode is a silent hour-long source build.**

```text
Warning: your project pins different versions of some dependencies than Mathlib.
This will cause `lake exe cache get` to compute wrong hashes.
...
Some mismatched dependencies come transitively from other packages in your
lakefile. Try putting `require mathlib` last in your lakefile so that Mathlib's
versions take precedence, then run `lake update`.
error: mathlib: failed to fetch cache
```

## Rules

- **To import archive code, match the archive's pins** — toolchain *and* Mathlib
  revision. This project does (Lean and Mathlib `v4.35.0-rc3`, Lean Pool
  `edbe5bd5`). Mismatching is invisible until it isn't: at stable Mathlib the
  archive's `FiveEighthsTheorem` died with `unknown tactic` (`field_simp` no
  longer transitively reachable), which looks like an archive bug and is not.
- **Require `mathlib` last** in `lakefile.toml` whenever a dependency also
  requires Mathlib at a different revision. Otherwise the cache fetch fails.
- **Never chain `lake update && lake exe cache get && lake build` and trust the
  `&&`.** A bare `lake build` afterward happily compiles Mathlib from source.
  Confirm the cache actually landed: count oleans, e.g.
  `find .lake/packages/mathlib/.lake/build/lib/lean -name '*.olean' | wc -l`
  should be in the thousands (Mathlib `v4.35.0`), and
  `.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean` should exist.
- **Check `df` before fetching.** The Mathlib olean set is several GB; a full
  source build needs the same plus CPU time.

## Detecting it early

- `Mathlib.olean` missing while plenty of `Mathlib/...` oleans exist means
  Lake has been compiling from source.
- A build log full of `Running Mathlib.<Module>` lines for *base* modules like
  `Mathlib.Data.List.ProdSigma` is the same signal.
- `lake exe cache get` failing prints the warning above; grep the log for
  `failed to fetch cache`.
