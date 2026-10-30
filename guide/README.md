# The guide

LaTeX source for the autoformalization guide.

```bash
direnv allow                 # elan + texlive (latexmk, biber, scheme-full)
make                         # -> _build/main.pdf
make watch                   # rebuild on save
make check                   # build + fail on undefined refs/citations or escapes inside \lean
make gates                   # run the Lean-side gate scripts (see ../scripts/)
make clean                   # remove intermediates
```

`make` needs the dev environment (texlive comes from devenv, not the bare
shell); the `require-tex` guard fails with a clear message if it is missing.

## Layout

| Path | Contents |
| --- | --- |
| `main.tex` | entry point; names the chapters and the appendix |
| `preamble.tex` | packages, theorem environments, boxes, macros |
| `lean-style.tex` | `listings` setup for Lean 4, including the Unicode table |
| `sections/` | one file per chapter; the file name tracks the phase table in `assistants.md` |
| `listings/` | verbatim Lean excerpts, `\input` by the sections |
| `refs.bib` | bibliography (verified entries only) |

## Conventions the build enforces

- **Excerpts must be verbatim.** Anything printed as Lean code comes from
  `guide/listings/`, copied from a file that `lake build` compiles.
- **Unproven claims are marked.** New claims about the case study are tagged
  `\todoC{...}`, so `rg 'todoC'` lists what the guide asserts but the repository
  does not yet prove.
- **No undefined references.** `make check` fails the build if a `\cref`,
  `\ref` or citation is unresolved.

## Writing it in one sitting

The chapters are ordered as the seven phases of the workflow, so the guide is
written in the same order as the development: inventory, statements, skeleton,
proofs, hygiene, packaging, then the case study and the pitfalls catalogue are
filled in from notes recorded *during* the earlier phases. Pitfalls recorded
after the fact tend to be retrospective fiction — record them as they happen,
in the `\todoC{}` markers or next to the code.
