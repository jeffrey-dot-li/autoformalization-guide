#!/usr/bin/env python3
"""Proof-length audit against Lean Pool's own gate.

The pool caps a proof body at 200 non-blank, non-comment code lines. Its rule is
textual and slightly surprising, so this script reuses the pool's implementation
verbatim instead of approximating it:

  * a "declaration start" is a line matching the pool's DECLARATION_PREFIX plus
    `theorem` or `lemma` (so `def`s are invisible as boundaries);
  * the body of a declaration runs from its first line containing `:=` to the
    line before the *next* declaration start -- intervening `def`s and comments
    are therefore counted into the preceding proof;
  * comments are stripped with the pool's nested-comment-aware stripper.

The pool's `_lean_content_files` hard-codes the layout `LeanPool/**/*.lean`, so we
temporarily point it at our case study instead of duplicating the rules.

Usage:  scripts/check-proof-lengths.py [dir ...]      (default: case study dir)
Exit:   0 under the cap, 1 if any proof exceeds 200 lines.
"""

from __future__ import annotations

import importlib
import os
import sys
from pathlib import Path

# Overridable so the audit itself can be calibrated: set PROOF_LINE_LIMIT=40 and
# confirm it actually flags proofs, rather than trusting a green run.
LIMIT = int(os.environ.get("PROOF_LINE_LIMIT", "200"))
REPO = Path(__file__).resolve().parent.parent
POOL_PY = REPO / ".lake" / "packages" / "lean-pool" / "python"
DEFAULT_TARGETS = [REPO / "AutoformalizationGuide"]


def load_pool_quality():
    """Import the pool's quality module, preferring the real one."""
    sys.path.insert(0, str(POOL_PY))
    try:
        return importlib.import_module("lean_pool.quality")
    except Exception as exc:  # noqa: BLE001 - report why and fall back
        print(f"warning: could not import the pool checker ({exc!r});")
        print("warning: falling back to a local reimplementation of the same rule.")
        return None


def local_sizes(paths: list[Path]) -> list[tuple[Path, int, int]]:
    """Faithful-enough reimplementation of the pool's proof-size rule.

    Only used when the pool's own code cannot be imported (e.g. a missing
    dependency). Differences here would show up as a different count, so treat
    the pool-imported path as authoritative.
    """
    import re

    prefix = r"(?:@\[[^\n\]]+\]\s+)*(?:(?:private|protected|noncomputable|scoped)\s+)*"
    decl = re.compile(rf"^\s*{prefix}(?:theorem|lemma)\b")

    def strip_comments(text: str) -> str:
        out, i, n = [], 0, len(text)
        while i < n:
            two = text[i : i + 2]
            if two == "--":
                j = text.find("\n", i)
                i = n if j == -1 else j
            elif two == "/-":
                depth, j = 1, i + 2
                while j < n and depth:
                    if text[j : j + 2] == "/-":
                        depth, j = depth + 1, j + 2
                    elif text[j : j + 2] == "-/":
                        depth, j = depth - 1, j + 2
                    else:
                        j += 1
                out.append("\n" * text[i:j].count("\n"))
                i = j
            elif text[i] == '"':
                j = i + 1
                while j < n and text[j] != '"':
                    j += 2 if text[j] == "\\" else 1
                out.append(" " * len(text[i : j + 1]))
                i = j + 1
            else:
                out.append(text[i])
                i += 1
        return "".join(out)

    sizes = []
    for path in paths:
        original = path.read_text().splitlines()
        stripped = strip_comments("\n".join(original)).splitlines()
        starts = [i for i, line in enumerate(stripped, 1) if decl.match(line)]
        for k, start in enumerate(starts):
            end = starts[k + 1] if k + 1 < len(starts) else len(original) + 1
            block = original[start - 1 : end - 1]
            body_start = next((o for o, line in enumerate(block) if ":=" in line), None)
            if body_start is None:
                continue
            body = strip_comments("\n".join(block[body_start:]))
            sizes.append((path, start, sum(1 for line in body.splitlines() if line.strip())))
    return sizes


def local_check(paths: list[Path]) -> list[tuple[Path, int, str]]:
    return [
        (path, line, f"proof has {count} code lines; limit is {LIMIT}")
        for path, line, count in local_sizes(paths)
        if count > LIMIT
    ]


def main() -> int:
    targets = [Path(a) for a in sys.argv[1:]] or DEFAULT_TARGETS
    files: list[Path] = []
    for target in targets:
        files.extend(sorted(target.rglob("*.lean")))
    if not files:
        print(f"no .lean files under {[str(t) for t in targets]}")
        return 2

    # The pool's threshold is hardcoded at 200 inside `_check_proof_sizes`, so a
    # non-default LIMIT must be decided by the local rule; otherwise a
    # calibration run would report the pool's verdict for the real limit and
    # calibrate nothing.
    quality = load_pool_quality() if LIMIT == 200 else None
    mode = "pool" if LIMIT == 200 else "local (calibration)"
    if quality is not None and hasattr(quality, "_check_proof_sizes"):
        # Point the pool's own glob at our files. Its private helper is used
        # deliberately: reimplementing the rule risks auditing a different gate.
        quality._lean_content_files = lambda _root: files  # type: ignore[attr-defined]
        raw = quality._check_proof_sizes(Path("/"))  # type: ignore[attr-defined]
        errors = [(e.path, e.line, e.message) for e in raw]
    else:
        mode = "local"
        errors = local_check(files)

    print(f"audited {len(files)} file(s) with the {mode} rule; limit {LIMIT} lines/proof")

    # Sizes are always measured locally so the report shows how close the
    # largest proofs are to the cap, not just pass/fail.
    sizes = sorted(local_sizes(files), key=lambda s: -s[2])
    if sizes:
        print("largest proof bodies:")
        for path, line, count in sizes[:5]:
            rel = path.relative_to(REPO) if str(path).startswith(str(REPO)) else path
            flag = "OVER" if count > LIMIT else "ok"
            print(f"  {count:4d}  {flag}  {rel}:{line}")

    over = sorted(errors, key=lambda e: -int(e[2].split()[2]))
    for path, line, message in over:
        rel = path.relative_to(REPO) if str(path).startswith(str(REPO)) else path
        print(f"  OVER  {rel}:{line}: {message}")
    if not over:
        print("  ok    no proof body exceeds the cap")
    return 1 if over else 0


if __name__ == "__main__":
    raise SystemExit(main())
