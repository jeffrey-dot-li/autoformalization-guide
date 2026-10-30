# Lean Pool gates

What a project must satisfy to be accepted into
[Lean Pool](https://github.com/LeanPool/lean-pool). Source of truth:
`lean-pool/.github/CODE_QUALITY.md`, `lean-pool/CONTRIBUTING.md`,
`lean-pool/.github/workflows/lean_action_ci.yml`. Re-read those before a
submission; this file is a working summary, not the authority.

## File conventions

Every `.lean` content file (every file except `LeanPool.lean` itself) must have
the exact four-line header:

```lean
/-
Copyright (c) 2026 <Author>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <Author>
-/
```

followed by a `module` header, `public import`s, and `@[expose] public section`
before declarations. Module docstrings (`/-! ... -/`) carry the project card:
source, authors, status, main declarations, tags, MSC.

**Ordering gotcha.** Imports must come *immediately* after `module`. A module
docstring placed between `module` and the imports is rejected with
`invalid 'import' command, it must be used in the beginning of the file`, because
a docstring is an ordinary command in module mode. The order is always:
header comment, `module`, imports, docstring, `@[expose] public section`.

**Nested comments.** Lean block comments nest, so writing the module-docstring
open marker (`/-` followed by `!`) *literally inside* a comment opens a nested
comment. The file then fails with `unterminated comment` at EOF, far from the
real cause. Describe the marker in prose instead of writing it.

## Forbidden in content files

The quality checker (`python/lean_pool/quality.py`) rejects, in any content file:

- `sorry`, `admit`
- unchecked declarations: `axiom`, `constant`, `unsafe`, `partial`, `opaque`, `@[extern]`
- diagnostic commands: `#check`, `#print`, `#eval`, `#reduce`, `#guard_msgs`, `#lint`
- `set_option`, `nolint` waivers, and programmatic option manipulation
  (`withOptions`, `modifyOptions`, `withRecDepth`, `withCurrHeartbeats`,
  `KVMap`/`Options` setters, gated option names such as `maxRecDepth`,
  `maxHeartbeats`, `maxSynthPendingDepth`, `linter.*`) — comments are fine
- broad `import Mathlib` (import the specific modules you use)

**Comments are exempt.** `_forbidden_text_errors` runs `_strip_lean_comments`
*before* matching, so `sorry`/`set_option`/`#check` may appear freely in comments
and docstrings. (An earlier version of this note claimed the opposite — wrong, and
it made documenting the gate list needlessly awkward.) The bans apply to code,
including inside strings, which the stripper also masks.

Diagnostics are matched as `^\s*#(?:check|print|eval!?|reduce|guard_msgs|lint)\b`,
and broad imports as `^\s*(?:public\s+)?import\s+Mathlib\s*$` — **end-anchored**,
so `import Mathlib.CategoryTheory.…` is fine and only the bare barrel import is
banned. (`scripts/check-gates.sh` had this unanchored and false-positived on every
specific Mathlib import.)

## Size limits

- ≤ 10,000 non-blank, non-comment code lines per file
- ≤ 200 non-blank, non-comment code lines per theorem/lemma proof body
  (text heuristic today; the fix is to decompose, not to argue)

## Axioms

Public declarations may depend only on `Classical.choice`, `propext`,
`Quot.sound`. Audit with `#print axioms <decl>` in a scratch file (never inside
a content file — `#print` is banned there).

An environment audit also walks every compiled declaration, including
elaborator auxiliaries, and rejects option-manipulating constants and
axiom-injecting constants (`sorryAx`, `ofReduceBool`, ...). `native_decide` and
`addDecl`-of-an-axiom surface through this check.

## Structure and registration

- one `public import LeanPool.<Project>.Imports` per project in `LeanPool.lean`
- `LeanPool/<Project>/Imports.lean` publicly imports the project entry module and
  every source under it, each exactly once, sorted; regenerate with
  `lake exe mk_all --module` and commit the aggregate
- project entry module `LeanPool/<Project>.lean` mirrors the imports
- each project needs a card at **`LeanPool/projects/<slug>.yaml`** — one file per
  project. (Older checkouts have a single `LeanPool/projects.yml`; the quality
  checker validates whichever layout it finds, so check before writing.) Fields,
  verified against an accepted card: `slug`, `title`, `summary`, `branch`,
  `entry_module`, `authors`, `source` (at least one of `arxiv`/`doi`/`url`,
  plus `github_repo` and a pinned `commit`), `license`, `status: verified`,
  `provenance`, `main_declarations`, `main_results`, `tags`, `msc`
- `main_results` entries carry `declaration`, `informal` **and `source_ref`** —
  the numbered statement and page range the faithfulness reviewer checks. Vague
  provenance here is the commonest avoidable review finding
- `main_results[*].declaration` must cover every `main_declarations` entry
- `provenance` is `human` | `AI` | `mix` and records who wrote the *proofs*

## CI checks (run on every PR)

- `lake exe mk_all --module --check`
- `lake build LeanPool`
- warning scan over the build log
- `lake exe runLinter LeanPool`, `lake exe lint-style LeanPool`
- `python -m lean_pool.quality --repo ..` (also validates `LeanPool/projects/*.yaml`)
- PR scope: content PRs may touch only `LeanPool.lean`, `LeanPool/**/*.lean`,
  `LeanPool/projects/*.yaml`; never mix content and infra
- never modify the checks themselves (`.github/workflows/`, `CODE_QUALITY.md`,
  `quality.py`, `scripts/nolints-style.txt`, `[leanOptions]`); fix the code

## Making a build warning-free

Warnings block the pool's build gate, and the cheap ones hide the hard one. Order
of attack that worked (23 warnings → 0):

1. **Mechanical first** — unused `simp` arguments (delete the listed argument),
   deprecated aliases (`dif_pos`/`dif_neg`/`if_neg` →
   `dite_eq_left`/`dite_eq_right`/`ite_eq_right`; check the new signature is
   argument-compatible with `#check` in a scratch file, don't assume), unused
   binders (rename to `_`), and `letI` on a prop-valued binding
   (`linter.style.haveILetI` prefers `let`).
2. **Then flexible tactics** (`linter.flexible`): replace `simp [x]` with `simp? [x]`
   for *all* sites at once, make a single build, and read the `Try this:` messages
   from the log. Then rewrite each as `simp only [...]`.
   - A `<;>` case split yields one suggestion *per goal*; take the union of the
     lemma lists.
   - `simp only` with a union can over-simplify and break a following tactic, and
     it usually leaves 1–2 unused arguments — remove those and rebuild.
3. Re-run until the build log has zero `warning:` lines for your sources.

Command that reports the count (only your files count; dependency oleans are prebuilt):

```bash
lake build 2>&1 | grep -c "^warning: AutoformalizationGuide/"
```

## Verification commands to run locally

```bash
lake build LeanPool.<Project>        # after: lake exe cache get
lake exe runLinter LeanPool.<Project>
lake exe lint-style LeanPool.<Project>
```
