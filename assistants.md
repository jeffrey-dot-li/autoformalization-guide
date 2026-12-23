# assistants.md

> **Dependencies on `main`.** Since 2026-12-22, `main` drops Lean Pool and requires a pinned
> commit of TauCeti directly (Lean `v4.37.0-rc1`, Mathlib at TauCeti's revision), for the
> `Kneser/` library (Lovász's proof of Kneser's conjecture, `lake build Kneser`).
> The pin discussion below describes the earlier Lean Pool setup, which is still on the
> branch `cubical-sites-jk`. Do not restore those pins here. See `lakefile.toml`.
> Work happens on `main`.

Guidance for Code Assistant Agents working in this repository.

## Project Overview

Companion Lean project for an autoformalization guide written in LaTeX (`guide/`).
The repository has two deliverables that must stay in sync:

1. **The case study** — `AutoformalizationGuide/CaseStudy/`, a Lean development
   produced by following the guide's own process.
2. **The guide** — `guide/main.tex` plus `guide/sections/`, prose that documents
   that process for a reader who wants to reproduce it.

The rule that keeps them honest: **every Lean excerpt printed in the guide must
be copied verbatim from a compiling file in this repository.** No hand-edited
snippets, no "close enough" code. If the guide shows it, `lake build` proves it.

Lean Pool (https://github.com/LeanPool/lean-pool) is a required package, pinned in
`lakefile.toml`. It matters for two reasons: it is the intended destination for
the case study, and its accepted projects are the reference standard for style,
structure and proof size.

## Terminal Settings

The interactive shell is `fish`, and **background tasks (`task_start`) also run
in fish**. Two consequences, both of which have already cost a wasted run:

- `$?` is invalid in fish (`In fish, please use $status`), and the command fails
  immediately with exit 127. Wrap compound commands in `bash -c '...'` so that
  `$?`, `&&`, and `[[ ]]` behave normally.
- Bare `cmd | tail` reports `tail`'s exit status, so a failed build logs
  "exit 0". Run build commands unpiped (or use `set -o pipefail`) when the exit
  status is evidence.

## Session Start

Read `.claude/memory/MEMORY.md` (the index), then `proof-strategies.md`, then
`rg` the `.claude/memory/api/` folder for anything relevant to the current task.
Do this before proof work, every session.

## Workflow Modes

Modes are activated by slash commands (e.g. `/research`) or inferred from context.

### Modal behavior

- **Stay in the current mode** until the user explicitly switches (e.g. `/fill-sorry`) or the conversation ends.
- If the user's request fits a different mode, **ask before switching**: e.g., "This sounds like it needs `/refactor` — want me to switch modes?"
- If no mode has been set yet, infer from the first request. If ambiguous, ask.
- When in a read-only mode (`/research`, `/discuss`), **do not edit files** unless the user explicitly asks to switch to an editing mode.

### Mode 1: Research (`/research`)
Find whether a theorem/concept exists in Mathlib and locate building blocks for a new theorem. Full procedure: `.claude/skills/research/SKILL.md`.

### Mode 2: Draft (`/draft`)
Draft sorry'd theorem/lemma structure from a proof sketch. **Not the builtin `/plan`** — writes actual Lean code directly. Full procedure: `.claude/skills/draft/SKILL.md`.

### Mode 3: Fill Sorry (`/fill-sorry`)
Prove a specific sorry'd lemma iteratively using LSP tools. Before starting, read `.claude/memory/proof-strategies.md`. Full procedure: `.claude/skills/fill-sorry/SKILL.md`.

### Mode 4: Interactive (`/interactive`)
Work through a proof one step at a time, user-directed. The agent executes exactly what the user asks, shows the goal state, and waits. Full procedure: `.claude/skills/interactive/SKILL.md`.

### Mode 5: Refactor (`/refactor`)
Improve an existing working proof structurally: extract lemmas, simplify proof flow, improve naming, add documentation. Full procedure: `.claude/skills/refactor/SKILL.md`.

### Mode 6: Clean (`/clean`)
Fix warnings line by line and bring code into compliance with Mathlib style standards. Does **not** restructure proofs — use `/refactor` for that. Full procedure: `.claude/skills/clean/SKILL.md`.

### Mode 7: Discuss (`/discuss`)
Read and discuss proofs or math concepts. **No file edits.** Full procedure: `.claude/skills/discuss/SKILL.md`.

### Mode 8: Improve Workflow (`/improve-workflow`)
Improve the assistant setup — instructions, skills, memory, conventions. **All config must be git-tracked** (store under the repo, not `~/.claude/`). Full procedure: `.claude/skills/improve-workflow/SKILL.md`.

### Guide audience and style

The guide's reader is a math researcher with **no Lean experience** who wants to
check a result or support a submission. Archive submission (Lean Pool) is an
optional destination, not the goal. Keep it short. Write the prose in the register
of a human-written mathematics report, modelled on Carranza–Liu–Riehl–Rijke,
*Autoformalizing the calculation of π₃(S²)* (arXiv:2608.23721): first person plural
for what the authors did, plain declarative paragraphs of ordinary length, concrete
numbers and dates, candid mention of mistakes and limits, honest hedging ("it is hard
to say", "we made no controlled comparison"), no marketing words. Do not use bold
lead-ins on list items, one-line morals, or the same header template in every
section. Do not state a fact that the repository or the session does not show.

### Front matter is not a mode
Editing `guide/**` is ordinary editing work. Treat TeX prose like code: it is
reviewed, it must compile, and its Lean excerpts must be verifiable.

## Autoformalization Workflow

The guide is organized around seven phases. Agents working on the case study
should say which phase they are in, because the failure modes differ.

| Phase | Question | Deliverable | Guide chapter |
| --- | --- | --- | --- |
| 1. Source inventory | What is the source claiming, exactly? | List of numbered statements + informal→formal dictionary | `03-workflow.tex` |
| 2. Statement design | What are the *types and definitions*? | `def`/`structure`/`class` declarations, no theorems yet | `03-workflow.tex` |
| 3. Skeleton | What is the proof's shape? | `sorry`'d declarations, dependency DAG, top level reads as an outline | `03-workflow.tex` |
| 4. Filling | What closes each goal? | Sorry-free proofs, one lemma at a time | `03-workflow.tex` |
| 5. Hygiene | Is it clean? | No warnings, no `sorry`, axiom audit, docstrings, naming | `03-workflow.tex` |
| 6. Packaging | Is it acceptable to a registry? | Lean Pool layout, `Imports.lean`, `LeanPool/projects/<slug>.yaml` card | `05-sharing.tex` |
| 7. Write-up | How did it actually go? | Guide prose, including where the process failed | `04-case-study.tex` |

Two rules specific to this project:

- **Phase discipline.** Do not jump from "the paper says X" straight to tactics.
  Most autoformalization failures are phase-2 failures — a statement that is
  untrue, vacuous, or unfaithful — that no amount of proof effort can fix.
- **Record the friction.** Anywhere the process needed more than one attempt,
  the guide wants the story, not just the final artifact. Note it as you go
  (a `TODO(guide):` comment nearby), because it is unrecoverable afterwards.

## Lean Conventions

### Proof philosophy: decompose, then compose

Complex proofs should be structured as **compositions of obvious, standalone lemmas** that can each be proved independently. Concretely:

- **Extract general subgoals as lemmas.** If a subgoal involves only general types (no proof-specific local context), it should be a standalone lemma with a clear name — not proved inline. Sorry it first, finish the main proof assuming it, then fill it separately.
- **Main proofs should be plumbing.** The top-level proof of a complex theorem should mostly be `rw`, `simp`, `exact`, `apply` — composing named lemmas. If a step needs >5 lines of non-trivial tactics, a lemma is probably missing.
- **Name things for reuse.** A well-named lemma is a tool in the toolkit. Inline reasoning is disposable. Prefer building tools over solving problems ad hoc.
- **This applies in every mode.** `/draft` does the decomposition upfront. `/fill-sorry` should recognize when extraction is needed mid-proof. `/refactor` should extract inline reasoning into named lemmas.
- **Lean Pool hard limit.** A proof body may not exceed 200 non-blank,
  non-comment lines. Decompose long before you get there.

### Comments: explain *what* + *why* for non-obvious steps

Don't narrate obvious code. But **do** add a comment whenever a tactic step is non-obvious or a workaround. The comment must explain **both**:
1. **What** the rewrite/tactic achieves — describe it mathematically, showing the before → after transformation. Write it so someone unfamiliar with the helper lemma names can follow.
2. **Why** it's done this way (if non-obvious) — e.g., why the obvious tactic doesn't work.

This is especially important for `conv` blocks, `erw` instead of `rw`, `convert`, universe workarounds, and anything involving casts or `eqToHom`.

### `lemma` vs `theorem`

In Lean 4 + Mathlib, `lemma` is a macro that expands to `theorem` — no semantic difference. Use the keyword to signal the result's role:

- **`theorem`** — main results, the "point" of a file or section
- **`lemma`** — supporting/auxiliary results that exist to serve a theorem

When in doubt, use `lemma`. Reserve `theorem` for results a reader would want to find by scanning the file.

### File conventions (Lean Pool compatible)

Every content file starts with the exact four-line header, then `module`, then
`public import`s, then `@[expose] public section`. Files must not contain
`sorry`, `admit`, `set_option`, `nolint`, `axiom`, `constant`, `unsafe`,
`partial`, `opaque`, `@[extern]`, diagnostic commands (`#check`, `#print`,
`#eval`, `#reduce`, `#guard_msgs`, `#lint`), or a broad `import Mathlib`.
Full gate list: `.claude/memory/lean-pool-gates.md`.

## General Operating Rules

1. **At the start of every session**: Read `.claude/memory/MEMORY.md`, then `.claude/memory/proof-strategies.md`. Then `rg` `.claude/memory/api/` for concepts relevant to the current task and read matching sections.
2. **Always** verify the proof of a lemma or theorem upon completion before moving onto the next one.
3. Use `lean_diagnostic_messages` to check for errors after writing/editing proofs.
4. Use `lean_goal` to inspect proof states at specific positions.
5. Follow modal behavior rules: stay in the active mode, ask before switching.

## Gate scripts

```bash
scripts/check-gates.sh                      # pool's mechanical content gates (banned tokens, headers, module mode, size, build)
scripts/check-proof-lengths.py              # pool's own proof-size rule (imports their _check_proof_sizes)
scripts/check-proof-lengths.py <dir>        # audit a different subtree
PROOF_LINE_LIMIT=40 scripts/check-proof-lengths.py   # calibrate the audit; must flag proofs
```

`check-proof-lengths.py` prefers the pool checker and needs `pyyaml`; run it as
`uv run --with pyyaml python3 scripts/check-proof-lengths.py`. Without that it
falls back to a local reimplementation and says so.

## Build System: Lake

```bash
lake exe cache get   # prebuilt Mathlib oleans (do this first, once)
lake build           # build the case study + Lean Pool smoke test
lake build AutoformalizationGuide.CaseStudy.Basic   # one module
lake update          # re-resolve dependencies (bumps nothing on its own)
lake clean           # remove build artifacts
lake env <command>   # run a command in the project environment
```

Heads-up: `lake build` compiles Lean Pool's `FiveEighthsTheorem` project via
`AutoformalizationGuide/Pool.lean`. That is intentional — it is the smoke test
for the pool pin — but it means the first build after a Mathlib bump does real
work.

### Do not bump the pins to stable

The project pins Lean and Mathlib to `v4.35.0-rc3`, which is **Lean Pool's own
pin set**, deliberately. Newer stable Mathlib is not a supported configuration:
at Mathlib `v4.35.0` the archive's `FiveEighthsTheorem` fails with
`unknown tactic` because `field_simp` stops being transitively reachable from
the modules it imports. Matching the archive's pins is what makes
`import LeanPool.…` work as published. Reasoning: `README.md`, `.claude/memory/lake-dependency-pins.md`,
and `guide/sections/02-setup.tex`. If a bump is ever wanted, bump it *together
with* Lean Pool and expect the smoke test to tell you.

## MCP Lean LSP Tools — Essential Workflow

### 0. First step in any Lean task: verify the LSP targets *this* project (MANDATORY)

Make a trivial call (e.g. `lean_diagnostic_messages` on a file in this repo) to
confirm `lean-lsp` is reachable. **The LSP server is rooted at the directory
where the agent session started**, so if the session was launched in a different
project, diagnostics will be about *that* project, not this one — a silent and
confusing failure. If the server is rooted elsewhere, say so and ask the user to
relaunch in this directory; do **not** quietly substitute `lake build` for LSP
feedback on the wrong-project assumption.

If the server is unavailable entirely, say so explicitly and suggest checking
`.mcp.json` / restarting MCP or the editor.

### 1. Understanding Proof States

**`lean_goal`**: View proof goals at a specific position
- Omit `column` to see `goals_before` and `goals_after` at line start/end
- "no goals" means the proof is complete at that point
- **MOST IMPORTANT TOOL** - use frequently!

**`lean_diagnostic_messages`**: Get compiler errors and warnings
- Filter by line range to focus on specific proof sections
- **Use `severity` to filter**: `"error"`, `"warning"`, `"info"`, or `"hint"`. Omit for all levels.
  - **During proof filling** (`/fill-sorry`, `/interactive`, `/draft`): use `severity="error"` — you only care whether it compiles.
  - **During refactoring** (`/refactor`): use `severity="error"` — structural changes, not warning cleanup.
  - **During cleaning** (`/clean`): omit `severity` — you want all warnings, hints, and infos.
  - **For "Try this" suggestions**: use `severity="info"` after `simp?`/`exact?`/`apply?`/`decide?` to retrieve suggestions without the warning clutter. Also useful for `#check`/`#print`/`#eval` output — which must be done in a **scratch file outside content files** here, since those commands are banned in content files.
- **Always use this instead of `getDiagnostics`** — the IDE diagnostics tool returns cspell and other non-Lean noise.

### 2. Finding Lemmas and Definitions

**`lean_local_search`**: Fast search for declarations in the local project
- Use BEFORE trying a lemma name to verify it exists

**`lean_hover_info`**: Get type signature and documentation
- Column must be at START of identifier

**`lean_leansearch`** (rate limited: 3/30s): Natural language search in Mathlib

**`lean_loogle`** (rate limited: 3/30s): Search by type signature

**`lean_leanfinder`** (rate limited: 10/30s): Semantic/conceptual search

### 3. Exploring Code

**`lean_file_outline`**: imports and declarations with signatures (token-efficient but slow)
**`lean_completions`**: IDE autocompletions, on INCOMPLETE code (after `.` or a partial name)

### 4. Interactive Proof Development

**`lean_multi_attempt`**: Try multiple tactics without modifying the file
- **Do not use unless explicitly instructed by the user.**

**`lean_state_search`** (3/30s), **`lean_hammer_premise`** (3/30s): premise search

### 5. Advanced Tools (Use Sparingly)

**`lean_build`**: rebuild project and restart LSP — SLOW, only when new imports are added.
**`lean_profile_proof`**: per-line timing — SLOW.

### 6. Lemma Search Decision Tree

1. "Does X exist locally?" → `lean_local_search`
2. "I need a lemma that says X" → `lean_leansearch`
3. "Find lemma with type pattern" → `lean_loogle`
4. "What's the Lean name for concept X?" → `lean_leanfinder`
5. "What closes this goal?" → `lean_state_search`
6. "What to feed simp?" → `lean_hammer_premise`

After finding a name: verify with `lean_local_search`, then get details with `lean_hover_info`.

## Output Formatting

- When referencing Mathlib or Lean Pool declarations in ANY response (including research answers), use the `file_path:line_number` format so they are alt+clickable in VSCode. Use `lean_declaration_file` or `lean_hover_info` to find the source location. For pool files, cite them inside the package cache, e.g. `.lake/packages/lean-pool/LeanPool/FiveEighthsTheorem/Basic.lean:12`.

## Loogle Query Syntax

Loogle accepts several query forms, but **bare unquoted names silently return nothing**.

| Query form     | Example                            | Notes                                    |
| -------------- | ---------------------------------- | ---------------------------------------- |
| Name substring | `"comm"`, `"ProjectiveResolution"` | **Must be in double quotes**             |
| Exact constant | `Real.sin`, `List.map`             | Fully qualified, no quotes               |
| Type pattern   | `(?a → ?b) → List ?a → List ?b`    | `?` for metavariables, `_` for wildcards |
| Subexpression  | `_ * (_ ^ _)`                      | Wildcards match any term                 |
| Goal pattern   | `\|- _ < _ → _ + 1 < _ + 1`        | Prefix with `\|-`                        |

### Common mistakes

- `lean_loogle(query="ProjectiveResolution")` → **no results** (bare name)
- `lean_loogle(query="\"ProjectiveResolution\"")` → finds it (quoted substring)
- `lean_loogle(query="Measure.map")` → **no results** (unquoted partial name)
- `lean_loogle(query="\"Measure.map\"")` → finds it
- `lean_loogle(query="Measure ?X → (?X → ?Y) → Measure ?Y")` → type search

## Guide Authoring (TeX)

- Build: `cd guide && latexmk -pdf main.tex` (or `make`). `latexmk -pvc` for a
  live rebuild while writing.
- One chapter per file in `guide/sections/`, added to `main.tex` via `\input`.
  New chapters get added to `main.tex` *and* to the phase table above.
- Lean excerpts longer than ~3 lines live in `guide/listings/*.tex` and are
  `\input` verbatim, so they can be regenerated from the source of truth.
  Inline identifiers use `\lean{...}` / `\Lean{...}` from the preamble.
- Never state a mathematical claim in the guide that the repository does not
  prove; mark unproven claims as `TODO(case-study):` in prose so they are
  greppable.
- The guide documents *this* workflow, warts included. When something went
  wrong and was fixed, say so — that is the most valuable content in it.

## Learning and Memory

Project-specific patterns, useful APIs, and gotchas are stored in memory files at
`.claude/memory/` (git-tracked, not in this document).

- **Before starting proof work**: Read `.claude/memory/MEMORY.md` and
  `proof-strategies.md`. Then `rg` `.claude/memory/api/` for relevant concepts.
- **After completing a tricky proof**: proactively save reusable strategies.
- **Keep entries concise**: pattern, code snippet, one-line explanation of when to use it.
- **Don't save trivial things**: only patterns that were non-obvious or took multiple attempts.
