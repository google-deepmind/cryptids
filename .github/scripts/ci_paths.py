#!/usr/bin/env python3
# Copyright (c) 2026 Google LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Path classifier for pull-request CI gating.

Determines whether a pull request's changed files require running each CI suite
(`cryptids`, `busy_beaver`, or `docs`). All three workflows trigger on every
`pull_request` event (without top-level `on.pull_request.paths:` filters) so
their required gate checks always report a concrete `success` or `failure`
status instead of staying pending forever on Markdown-only PRs.

Unknown non-Markdown files fail safe by triggering both `cryptids` and
`busy_beaver` so new top-level code or scripts cannot silently bypass CI.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterable
import pathlib
import subprocess
import sys

SUITES = ("cryptids", "busy_beaver", "docs")

NON_CI_FILES = frozenset({
    ".gitignore",
    "LICENSE",
    "formalization.yaml",
    ".github/workflows/create-release.yml",
    ".github/workflows/update.yml",
})

SHARED_LEAN_FILES = frozenset({
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
})

PATH_HELPER_FILES = frozenset({
    ".github/scripts/ci_paths.py",
    ".github/scripts/test_ci_paths.py",
})

CRYPTIDS_PREFIXES = (
    "Cryptids/",
    "artifacts/",
    "baselines/",
    "comparator/",
    "third_party/",
)

CRYPTIDS_EXACT = (
    frozenset({
        "Cryptids.lean",
        "Challenge.lean",
        "ChessChallenge.lean",
        "docs/chess/m1/reference-v1.json",
        "docs/chess/m1/source/Chess.lean.txt",
        "scripts/RunChessM2.lean",
        "scripts/chess_table_full_20261022/Export.lean",
        "scripts/chess_table_full_20261022/check_export.py",
        "verify.py",
        ".github/workflows/lean_action_ci.yml",
    })
    | SHARED_LEAN_FILES
    | PATH_HELPER_FILES
)

BUSY_BEAVER_PREFIXES = (
    "BusyBeaver/",
    "tools/",
)

BUSY_BEAVER_EXACT = (
    frozenset({
        "BusyBeaver.lean",
        "BusyBeaverChallenge.lean",
        "Cryptids/Machines.lean",
        "comparator/busy_beaver.json",
        "CORE_MANIFEST.json",
        ".github/workflows/busy_beaver_ci.yml",
        ".github/scripts/busy_beaver_ci_shards.py",
    })
    | SHARED_LEAN_FILES
    | PATH_HELPER_FILES
)

DOCS_EXACT = (
    frozenset({
        "literate.toml",
        "literate-overrides.css",
        ".github/workflows/docs.yml",
        ".github/scripts/busy_beaver_ci_shards.py",
    })
    | PATH_HELPER_FILES
)


def normalize_path(path: str) -> str:
  """Normalize a repo-relative POSIX path."""
  norm = path.replace("\\", "/")
  while norm.startswith("./"):
    norm = norm[2:]
  return norm


def is_markdown(path: str) -> bool:
  """Return True if `path` is a Markdown documentation file."""
  return normalize_path(path).lower().endswith(".md")


def explicit_suites_for_path(path: str) -> frozenset[str] | None:
  """Return the explicitly configured suites for `path`, or None if unknown."""
  p = normalize_path(path)
  if not p or is_markdown(p) or p in NON_CI_FILES:
    return frozenset()

  matched: set[str] = set()
  if (
      p in CRYPTIDS_EXACT
      or (p.startswith(CRYPTIDS_PREFIXES) and p != "comparator/busy_beaver.json")
  ):
    matched.add("cryptids")

  if p in BUSY_BEAVER_EXACT or p.startswith(BUSY_BEAVER_PREFIXES):
    matched.add("busy_beaver")

  if p in DOCS_EXACT:
    matched.add("docs")

  return frozenset(matched) if matched else None


def suites_for_path(path: str) -> frozenset[str]:
  """Return the suites required for `path` (unknown non-Markdown fails safe)."""
  explicit = explicit_suites_for_path(path)
  if explicit is None:
    return frozenset({"cryptids", "busy_beaver"})
  return explicit


def triggering_files(paths: Iterable[str], suite: str) -> list[str]:
  """Return normalized paths from `paths` that require `suite` to run."""
  if suite not in SUITES:
    raise ValueError(f"Unknown suite {suite!r}; expected one of {SUITES}")
  result: list[str] = []
  for raw in paths:
    norm = normalize_path(raw)
    if norm and suite in suites_for_path(norm):
      result.append(norm)
  return result


def changed_files_from_pr_merge(repo_root: pathlib.Path | None = None) -> list[str] | None:
  """Return files changed in the checked-out GitHub PR merge commit (`HEAD^1..HEAD`).

  Uses `--no-renames` so both old and new paths of renamed files are inspected.
  Returns `None` if `HEAD` does not have a second parent (caller should fail safe
  and run CI).
  """
  cwd = str(repo_root) if repo_root is not None else None
  verify = subprocess.run(
      ["git", "rev-parse", "--verify", "-q", "HEAD^2"],
      cwd=cwd,
      stdout=subprocess.DEVNULL,
      stderr=subprocess.DEVNULL,
      check=False,
  )
  if verify.returncode != 0:
    return None

  diff = subprocess.run(
      ["git", "diff", "--name-only", "-z", "--no-renames", "HEAD^1", "HEAD"],
      cwd=cwd,
      stdout=subprocess.PIPE,
      stderr=subprocess.PIPE,
      check=True,
  )
  entries = diff.stdout.split(b"\x00")
  return [
      entry.decode("utf-8", errors="surrogateescape")
      for entry in entries
      if entry
  ]


def write_github_output(output_path: pathlib.Path, should_run: bool) -> None:
  """Append `run=true` or `run=false` to the GitHub Actions output file."""
  value = "true" if should_run else "false"
  with output_path.open("a", encoding="utf-8") as fh:
    fh.write(f"run={value}\n")


def main(argv: list[str] | None = None) -> int:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument(
      "--suite",
      required=True,
      choices=SUITES,
      help="CI suite to evaluate.",
  )
  parser.add_argument(
      "--github-output",
      type=pathlib.Path,
      default=None,
      help="Path to $GITHUB_OUTPUT file to append `run=true|false`.",
  )
  parser.add_argument(
      "--files",
      nargs="*",
      default=None,
      help="Explicit list of changed files (defaults to git diff HEAD^1 HEAD).",
  )
  parser.add_argument(
      "--repo-root",
      type=pathlib.Path,
      default=None,
      help="Optional git repository root directory.",
  )
  args = parser.parse_args(argv)

  if args.files is not None:
    changed = list(args.files)
  else:
    changed = changed_files_from_pr_merge(args.repo_root)

  if changed is None:
    print(
        f"[{args.suite}] HEAD is not a 2-parent PR merge commit; failing safe (run=true).",
        file=sys.stderr,
    )
    should_run = True
  else:
    matches = triggering_files(changed, args.suite)
    should_run = bool(matches)
    print(
        f"[{args.suite}] Inspected {len(changed)} changed file(s); "
        f"{len(matches)} require this suite -> run={'true' if should_run else 'false'}."
    )
    for path in matches[:20]:
      reason = " (unclassified non-Markdown fail-safe)" if explicit_suites_for_path(path) is None else ""
      print(f"  + {path}{reason}")
    if len(matches) > 20:
      print(f"  ... and {len(matches) - 20} more")

  if args.github_output is not None:
    write_github_output(args.github_output, should_run)

  return 0


if __name__ == "__main__":
  raise SystemExit(main())
