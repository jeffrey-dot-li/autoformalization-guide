/-
Copyright (c) 2026 Jeffrey Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Li
-/
module

public import LeanPool.FiveEighthsTheorem

/-!
# Lean Pool import smoke test

Lean Pool is required as a package (see `lakefile.toml`), so its projects can be
imported and cited directly. This module imports one small accepted project as a
*wiring check*: if the pinned archive revision stops compiling against our pins,
this file fails rather than the case study failing later.

## Why this project matches the archive's pins

This compiled only after the project moved to Lean Pool's own pins (Lean and
Mathlib `v4.35.0-rc3`). At Mathlib `v4.35.0` (stable) the same import fails
inside the archive with:

```
error: LeanPool/FiveEighthsTheorem/Basic.lean:183:9: unknown tactic
```

The cause is transitive-import fragility across the `v4.35.0-rc3` → `v4.35.0`
boundary, not a removed API: the file imports only
`Mathlib.Algebra.BigOperators.Field` and `Mathlib.Tactic.Linarith.Frontend`, and
in the release candidate that closure happened to reach `field_simp`, while in
the stable release it does not (`Mathlib/Tactic/FieldSimp.lean` still exists, it
is simply no longer reachable transitively).

The lesson worth keeping: **an archive's green CI means its code builds at the
archive's pins, not at yours.** Overriding a dependency's Mathlib rev leaves the
configuration that anyone has tested, and nothing warns you. Adding
`import Mathlib.Tactic.FieldSimp` to that file does make it compile at
`v4.35.0`, but a patch inside `.lake/packages/` is not reproducible from a fresh
clone, so matching pins is the supported route.
-/
