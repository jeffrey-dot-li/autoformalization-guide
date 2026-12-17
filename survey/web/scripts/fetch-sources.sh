#!/usr/bin/env bash
# Clone or update the prior-art checkouts that are not Lake dependencies of this
# repository, into survey/web/.sources/. Each run's workspace links to them
# (lib/agent-pi.ts). Mathlib, Tau Ceti and Lean Pool come from ../../.lake/packages.
#
#   formal-conjectures/     Google DeepMind's formal statements of open (and some solved)
#                           problems, all without proofs: full shallow clone.
#   formal-papers/          PaperLib, Google DeepMind's shared library: full shallow clone.
#   formal-papers-<period>/ the formalized papers, one repository per period: only each
#                           work's formalization.yaml and README.md are checked out. The
#                           clone is blobless, so other files are fetched on demand with
#                           `git -C formal-papers-2024 show HEAD:<path>`.
#
# Run it again to update. Needs git and gh.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .sources
cd .sources

update() { # dir
  git -C "$1" fetch --quiet --depth 1 origin HEAD
  git -C "$1" reset --quiet --hard FETCH_HEAD
}

for repo in formal-conjectures formal-papers; do
  if [ -d "$repo/.git" ]; then
    update "$repo"
  else
    git clone --quiet --depth 1 "https://github.com/google-deepmind/$repo"
  fi
  echo "$repo $(git -C "$repo" rev-parse --short HEAD)"
done

for repo in $(gh repo list google-deepmind --limit 500 --json name --jq '.[].name | select(startswith("formal-papers-"))' | sort); do
  if [ -d "$repo/.git" ]; then
    update "$repo"
  else
    git clone --quiet --depth 1 --filter=blob:none --no-checkout "https://github.com/google-deepmind/$repo"
    git -C "$repo" sparse-checkout set --no-cone 'formalization.yaml' 'README.md'
    git -C "$repo" checkout --quiet
  fi
  echo "$repo $(git -C "$repo" rev-parse --short HEAD) $(git -C "$repo" ls-files '*formalization.yaml' | wc -l) works"
done
