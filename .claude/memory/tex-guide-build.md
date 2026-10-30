# Building the LaTeX guide

Gotchas that cost time setting up `guide/`. All verified the hard way, 2026-10-29.

## `latexmkrc` is Perl, not TeX

Comments need `#`, not `%`. A leading `%` is the modulus operator and latexmk
aborts before doing anything:

```text
Bareword found where operator expected ... near "% latexmk configuration"
Latexmk: Initialization file 'latexmkrc' gave an error
```

## `scheme-medium` is not enough, and the name lies

Verified by listing the *realized* texmf tree of the nix texlive combination
(`/nix/store/<hash>-texlive-combined-<year>-texmfdist`), not by trusting scheme
names:

| Package | In scheme-medium? |
| --- | --- |
| amsmath, amssymb, amsthm, mathtools | yes |
| microtype, geometry, xcolor, hyperref, graphicx, lmodern | yes |
| booktabs, array, longtable, caption, url, listings | yes |
| pgf (tikz) | yes |
| **enumitem** | **no** |
| **csquotes** | **no** |
| **tcolorbox** | **no** |
| **cleveref** | **no** |
| **biblatex** | **no** |
| **biber** (binary) | **no** — separate package |
| **tikzfill** (for tcolorbox's `fill`) | **no** |
| **pdfcol** (for tcolorbox's `breakable`) | **no** |

(The checks above were run against a `scheme-medium` combination; the project now
uses `scheme-full`, so they are history rather than a current requirement.)

Also missing: **tikzfill** (`tikzfill.image.sty`, needed by tcolorbox's `fill`
library) and **pdfcol** (`pdfcol.sty`, needed by tcolorbox's `breakable`
library).

**Decision: `devenv.nix` uses `scheme-full`.** Three rounds of "File `X.sty`
not found" (enumitem → tikzfill → pdfcol) showed that enumerating scheme-medium's
gaps one failure at a time does not converge for a document that keeps growing.
`scheme-full` costs a few GB of Nix store and ends the failure class. `latexmk`
and `biber` are still named explicitly for the binaries.

### Don't load `\usepackage[most]{tcolorbox}`

`[most]` drags in `raster` and `fill`, and `fill` needs the separate `tikzfill`
package. Load only what you use:

```latex
\usepackage{tcolorbox}
\tcbuselibrary{breakable, skins}
```

`breakable` is needed for boxes that span a page break; `skins` for the
`colback`/`colframe`/`boxrule` styling used in `guide/preamble.tex`.

**How to check instead of guessing:**

```bash
TM=$(readlink -f /nix/store/*texlive-combined-*-texmfdist)
find -L "$TM" -name enumitem.sty -print -quit
```

`find` needs `-L`: the store path is a symlink, and without `-L` every package
looks missing, which is a misleading result.

## Inline Lean vs block Lean: two different rules (IMPORTANT)

Inline code goes through `\lean`, which is `\lstinline`-based (see
`preamble.tex`). That has two consequences, both learned the hard way:

1. **Underscores need no escaping**, because the content is verbatim. The
   opposite convention (`\texttt` plus hand-written `\_`) does not scale: the
   sources drifted into mixing `\lean{lean_goal}` with `\lean{lean\_goal}`, and
   every unescaped `_` is a TeX error (`Missing $ inserted`, 100-error cascade).
   Do **not** write `\_`, `\#` or `\&` inside `\lean`: verbatim means the
   backslash is printed literally.
2. **`∃` and `∀` break it.** Minimal repros: `\lean{→}` ✅, `\lean{α}` ✅,
   `\lean{alpha_1}` ✅, `\lean{!}` ✅, but `\lean{∃}` and `\lean{∀}` fail with
   `Package Listings Error: lstinline ended by EOL`. It is a listings
   inline-scanning quirk, not a font issue.

So the rule is:

| Context | Write |
| --- | --- |
| `\lean{...}` | ASCII identifiers only (`lean_goal`, `set_option`, `S.card`) |
| inline symbols | math mode: `$\to$`, `$\exists!$`, `$\alpha$` |
| real Lean code | a block `lstlisting` |

Block listings handle full Unicode: verified zero errors and zero
`Missing character` warnings for `∃ ∀ → ⟨⟩ ⦃⦄ α Γ ≤ ≠ ∈ ℕ`.

## Debug Unicode failures in a minimal document, not the full guide

`! Extra }, or forgotten \endgroup` in section 04 looked like a brace bug and was
actually the `\lstinline`/`∃` failure above. Similarly `exit 12` from latexmk
merely means "a previous run errored" and often reports *Nothing to do*.

A ~20-line document that `\input`s `preamble` and puts each suspect snippet on its
own line localises this in one compile (~10 s) instead of a full multi-pass
rebuild. Worth doing on the first `!` error, every time.

## Lean excerpts in listings: Unicode needs a `literate` table

Pdflatex's mathtext fonts have no glyphs for `→`, `∀`, `⟨⟩`, `≤`, … so
`guide/lean-style.tex` maps each character via `literate={→}{{$\rightarrow$}}1`.
A character missing from the table renders blank or errors — add it there rather
than switching the whole document to another engine. Duplicate keys in the table
are also worth avoiding.

## `$out_dir` and the Makefile

The rc sets `$out_dir = "_build"`, so the PDF lands in `guide/_build/main.pdf`
and the Makefile's target is `_build/main.pdf`, not `main.pdf`.

## Unmasked exit codes

`cmd | tail` reports `tail`'s exit status, so a failed build logs "exit 0".
Two "successful" builds here were actually failures. Run build commands without
a pipe, or add `set -o pipefail`.
