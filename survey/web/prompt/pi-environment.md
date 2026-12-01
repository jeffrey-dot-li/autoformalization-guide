# Running headless for the web page

You are running the formalization-survey skill above for a mathematician who is
watching your progress on a web page and waiting for the report. You have a shell
(`bash`) and `read`. Do not modify any file outside `./scratch/`.

The current directory holds local checkouts. Record the commit of each one you search
(`git -C <dir> rev-parse --short HEAD`) in the report header and search log.

- `mathlib/`: Mathlib. Search it with `rg` (for example
  `rg -n "mahlerMeasure" mathlib/Mathlib`).
- `TauCeti/`: Tau Ceti. Search it the same way. Do not skip it.
- `lean-pool/`: Lean Pool. Accepted projects are cards in `lean-pool/LeanPool/projects/*.yaml`
  and code in `lean-pool/LeanPool/`; the candidate list is
  `lean-pool/candidates/decisions.jsonl` (search it with `rg`, do not read it whole).
- `scratch/`: put downloads here (the paper's source, fetched files).

The checkouts may be some weeks old. For recent work use the network:

- The paper: `curl -sL https://arxiv.org/e-print/<id> -o scratch/src` and unpack it
  (`file scratch/src` tells a tar archive from a gzipped single file). Metadata:
  `curl -s "https://export.arxiv.org/api/query?id_list=<id>"`.
- Mathlib pull requests and issues:
  `gh search prs --repo leanprover-community/mathlib4 "<concept>" --limit 20`.
- Code on GitHub: `gh search code "<concept>" --language lean --limit 20`.
- Any other repository: `gh api repos/<owner>/<repo>/contents/<path>` or `curl` the
  raw file.
- Web pages: `curl -sL <url>`. There is no search engine; GitHub search is the main
  way to find other projects.

Cite files in the checkouts by their path from this directory, with the line, in
backticks: `mathlib/Mathlib/Analysis/Polynomial/MahlerMeasure.lean:81`,
`TauCeti/TauCeti/Topology/VirtuallyFibered.lean:56`,
`lean-pool/LeanPool/projects/lehmer-e10.yaml`. Always give the full path, never a
bare file name. These paths are turned into GitHub links pinned to the checked-out
commit after you finish, so do not write the URLs yourself. For files that are not in
a checkout, give the full `https://` URL. Refer to the paper's source as `main.tex:160`.

Budget: aim to finish in about ten minutes. Prefer one well-chosen search per concept
to many variations. If you run out of time, write the report with what you have and
mark the searches that did not finish.

Your final message is the report, in Markdown, following the report template, and
nothing else. Write mathematics in LaTeX between `$...$`, using only standard LaTeX:
the page cannot see the paper's own macros, so expand them (`\Aff` becomes
`\mathrm{Aff}`, `\Z` becomes `\mathbb{Z}`). Do not narrate your search
in the final message; the search log section is the place for that.
