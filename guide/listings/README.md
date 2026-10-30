# `guide/listings/` — verbatim Lean excerpts

Lean snippets printed in the guide live here, one file per excerpt, and are
`\input` from a section file. This keeps them out of the prose so they can be
checked mechanically, and it makes drift obvious: a listing whose declaration no
longer exists in the Lean sources is a broken build of the guide, not a
cosmetic problem.

Rules:

- The code between `\begin{lstlisting}` and `\end{lstlisting}` must match a
  compiling declaration in `AutoformalizationGuide/` **character for character**
  (apart from the leading indentation the listing adds).
- Name the file after the source location when the file holds one excerpt
  (`caseStudy-sanity.tex` ← `CaseStudy/Basic.lean`).
- Prefer short excerpts. If a listing needs more than ~25 lines to make its
  point, the section is probably trying to show two things.
- Every listing gets a `label=`, so sections can `\cref` it.

TODO(guide-tooling): a `guide/scripts/extract-listing.sh` that pulls a named
declaration out of a Lean file by line range would remove the copy step
entirely. Worth doing once there are more than a handful of listings.
