# Formalization survey

A tool that answers, for a paper, theorem or result: *how much of this is already
formalized in Lean, and how hard is the rest?* A math researcher should get an
estimate in about five minutes without installing or signing up for anything.

## Parts

| Part | Status |
| --- | --- |
| `SKILL.md`: the survey procedure, usable from the command line as an agent skill | drafted, not yet tested end to end |
| `report-template.md`: the fixed report format | drafted |
| `calibration/`: protocol and results for checking the skill against known answers | protocol only, no results |
| Search index (Mathlib declarations, Lean Pool, Tau Ceti), refreshed regularly | not started; the web agent uses Loogle and GitHub search instead |
| `web/`: web frontend and backend (Next.js, for Vercel) | scaffolded: runs in demo mode; real runs not yet tried. See `web/README.md` |

## Order of work

1. Test the skill from the command line on the case study's paper, in isolation (see
   `calibration/README.md`), and fix what the comparison shows.
2. Find two or more further calibration papers with documented formalizations.
3. Build the search index, so that the agent does not need a local Mathlib checkout.
4. Build the backend and a minimal page. Planned hosting: Vercel. Constraints to
   check first: maximum function duration (a run takes minutes), bundle size for the
   index, and where to cache reports by arXiv ID.
5. Write the guide material around it.

## Decisions taken

- Papers are treated as trusted input for now, because the tool is shared only with
  people the author trusts. Revisit before wider release.
- The author pays for model usage during this phase. A shared access code, a per-user
  rate limit and a daily spend cap should still be in place, because the deployed URL
  is public.

## Known limits of the method

- The effort estimate rests on one reference project and should be read as an order of
  magnitude.
- A "not found" in a search is only as good as the search. The report must say which
  searches finished.
- Stating a cited result as a hypothesis needs the objects of that result to exist in
  Lean. For geometric results this is usually the dominant cost, and the report must
  say so (`SKILL.md`, step 5).
