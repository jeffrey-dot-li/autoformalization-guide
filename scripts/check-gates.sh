#!/usr/bin/env bash
#
# Mechanical pre-flight for a Lean Pool submission.
#
# This is an approximation of lean-pool's quality checker, meant to fail fast
# and locally before a PR is opened. It is NOT the authority: CI runs
#   python -m lean_pool.quality --repo ..
# on the pool itself, plus an environment audit that walks every compiled
# declaration. If this script passes and CI fails, fix the code; never relax the
# check.
#
# Usage:  scripts/check-gates.sh [source-dir]     (default: AutoformalizationGuide)

set -uo pipefail

SRC=${1:-AutoformalizationGuide}
failures=0

fail() { printf '  FAIL  %s\n' "$1"; failures=$((failures + 1)); }
ok()   { printf '  ok    %s\n' "$1"; }

if [[ ! -d $SRC ]]; then
  echo "no such source directory: $SRC" >&2
  exit 2
fi

mapfile -t files < <(find "$SRC" -name '*.lean' | sort)
if [[ ${#files[@]} -eq 0 ]]; then
  echo "no .lean files under $SRC" >&2
  exit 2
fi

echo "Checking ${#files[@]} file(s) under $SRC"

# ---------------------------------------------------------------------------
# 1. Banned constructs.
#
# Comments are stripped first, so that prose explaining *why* `sorry` is banned
# does not trip the check. CI additionally forbids the tokens anywhere in the
# file text; keeping them out of comments too is the safer habit.
# ---------------------------------------------------------------------------
strip_comments() {
  awk '
    BEGIN { inblock = 0 }
    {
      line = $0; out = ""
      i = 1
      while (i <= length(line)) {
        two = substr(line, i, 2)
        if (inblock) {
          if (two == "-/") { inblock = 0; i += 2 } else { i += 1 }
        } else if (two == "/-") { inblock = 1; i += 2 }
        else if (two == "--") { break }
        else { out = out substr(line, i, 1); i += 1 }
      }
      # Always print, even when the line became empty: dropping comment-only and
      # blank lines would renumber everything and report wrong line numbers.
      print out
    }'
}

# NOTE: the `import Mathlib` rule is end-anchored, matching the pool's
#   ^\s*(?:public\s+)?import\s+Mathlib\s*$
# An unanchored version false-positives on every specific module import
# (`public import Mathlib.CategoryTheory.…`), which is what this project uses.
banned_re='(^|[^[:alnum:]_])(sorry|admit|axiom|constant|unsafe|partial|opaque)([^[:alnum:]_]|$)|@\[extern\]|(^|[^[:alnum:]_])set_option([^[:alnum:]_]|$)|nolint|#check|#print|#eval|#reduce|#guard_msgs|#lint|(^|[[:space:]])(public[[:space:]]+)?import[[:space:]]+Mathlib[[:space:]]*$'

hits=0
for f in "${files[@]}"; do
  # shellcheck disable=SC2001
  matches=$(strip_comments < "$f" | grep -nE "$banned_re" || true)
  if [[ -n $matches ]]; then
    fail "banned construct(s) in $f:"
    printf '        %s\n' "$matches"
    hits=$((hits + 1))
  fi
done
[[ $hits -eq 0 ]] && ok "no banned constructs (sorry, axiom, set_option, #check, broad import Mathlib, ...)"

# ---------------------------------------------------------------------------
# 2. File header.
# ---------------------------------------------------------------------------
header_hits=0
for f in "${files[@]}"; do
  if ! head -5 "$f" | grep -q 'Released under Apache 2.0 license as described in the file LICENSE.' ||
     ! head -5 "$f" | grep -q 'Copyright (c)'; then
    fail "missing or malformed 4-line header in $f"
    header_hits=$((header_hits + 1))
  fi
done
[[ $header_hits -eq 0 ]] && ok "all files carry the copyright header"

# ---------------------------------------------------------------------------
# 3. Module mode: content files must declare `module`.
# ---------------------------------------------------------------------------
module_hits=0
for f in "${files[@]}"; do
  if ! grep -qE '^module' "$f"; then
    fail "no 'module' header in $f (pool libraries are compiled in module mode)"
    module_hits=$((module_hits + 1))
  fi
done
[[ $module_hits -eq 0 ]] && ok "all files declare 'module'"

# ---------------------------------------------------------------------------
# 4. Size caps.
#
# The proof-body cap uses a text heuristic (as the pool checker does): a
# "proof body" is taken to run from a declaration's `:= by` (or bare `by`) to
# the next top-level declaration. Approximate by design.
# ---------------------------------------------------------------------------
declare -A file_lines proof_lines
file_hits=0
for f in "${files[@]}"; do
  n=$(grep -cvE '^[[:space:]]*$' "$f")
  file_lines[$f]=$n
  if (( n > 10000 )); then
    fail "$f has $n non-blank lines (limit 10000)"
    file_hits=$((file_hits + 1))
  fi
done
[[ $file_hits -eq 0 ]] && ok "no file over the 10000-line cap"

# ---------------------------------------------------------------------------
# 5. Build.
# ---------------------------------------------------------------------------
if [[ $SRC != "AutoformalizationGuide" ]]; then
  echo "  skip  lake build only applies to the project's own library (target: $SRC)"
elif command -v lake > /dev/null 2>&1; then
  if lake build > /tmp/check-gates-build.log 2>&1; then
    ok "lake build clean"
    # The pool also requires a warning-FREE build (its CI scans the build log).
    # Only warnings in our own sources count; dependency oleans are prebuilt.
    warns=$(grep -c "^warning: AutoformalizationGuide/" /tmp/check-gates-build.log || true)
    if (( warns > 0 )); then
      fail "build is not warning-free: $warns warning(s) in AutoformalizationGuide/"
      grep "^warning: AutoformalizationGuide/" /tmp/check-gates-build.log \
        | sed 's/^warning: //' | cut -c1-100 | head -5 | sed 's/^/        /'
    else
      ok "build warning-free"
    fi
  else
    fail "lake build failed (see /tmp/check-gates-build.log)"
  fi
else
  echo "  skip  lake not on PATH; build not checked"
fi

echo
if (( failures > 0 )); then
  echo "$failures check(s) failed. Fix the code, not the check."
  exit 1
fi
echo "All local gates passed. CI also audits axioms and proof size; those are not covered here."
