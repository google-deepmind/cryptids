#!/usr/bin/env python3
# Copyright (c) 2026 Google LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Unit tests for `.github/scripts/ci_paths.py`."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import ci_paths  # noqa: E402


class CiPathsTest(unittest.TestCase):

  def _suites(self, *paths: str) -> set[str]:
    return {
        suite
        for suite in ci_paths.SUITES
        if ci_paths.triggering_files(paths, suite)
    }

  def test_markdown_only_skips_all_suites(self) -> None:
    self.assertEqual(
        self._suites(
            "README.md",
            "CONTRIBUTING.md",
            "RELATED_WORK.md",
            "BusyBeaver/BB6/Accelerations/OdometerReduction/README.md",
            "comparator/README.md",
            "artifacts/goldbach_21/README.md",
            "third_party/jamesyc_busybeaver/README.md",
            "NOTES.MD",
        ),
        set(),
    )

  def test_empty_diff_skips_all_suites(self) -> None:
    self.assertEqual(self._suites(), set())

  def test_non_ci_metadata_files_skip_all_suites(self) -> None:
    self.assertEqual(self._suites(*sorted(ci_paths.NON_CI_FILES)), set())

  def test_cryptids_only_paths(self) -> None:
    for path in (
        "Cryptids/Goldbach.lean",
        "Cryptids.lean",
        "Challenge.lean",
        "artifacts/goldbach_21/machine.txt",
        "baselines/goldbach.txt",
        "verify.py",
        "comparator/all.json",
        "comparator/goldbach_21.json",
        "third_party/jamesyc_busybeaver/ZfThirdParty/Tree.lean",
        ".github/workflows/lean_action_ci.yml",
    ):
      with self.subTest(path=path):
        self.assertEqual(self._suites(path), {"cryptids"})

  def test_mixed_markdown_and_cryptids_runs_cryptids(self) -> None:
    self.assertEqual(
        self._suites("README.md", "Cryptids/Goldbach.lean"),
        {"cryptids"},
    )

  def test_busy_beaver_only_paths(self) -> None:
    for path in (
        "BusyBeaver/BB6/NonHalt/M_foo.lean",
        "BusyBeaver.lean",
        "BusyBeaverChallenge.lean",
        "comparator/busy_beaver.json",
        "tools/check_manifest.py",
        "CORE_MANIFEST.json",
        ".github/workflows/busy_beaver_ci.yml",
    ):
      with self.subTest(path=path):
        self.assertEqual(self._suites(path), {"busy_beaver"})

  def test_shared_lean_and_machines_paths(self) -> None:
    for path in (
        "Cryptids/Machines.lean",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    ):
      with self.subTest(path=path):
        self.assertEqual(self._suites(path), {"cryptids", "busy_beaver"})

  def test_docs_paths(self) -> None:
    for path in (
        "literate.toml",
        "literate-overrides.css",
        ".github/workflows/docs.yml",
        "BusyBeaver/BB6/blog/index.html",
        "BusyBeaver/BB6/blog/mapping.html",
        "BusyBeaver/BB6/blog/js/app.js",
        "BusyBeaver/BB6/blog/data/bb6_frontier.json",
        "BusyBeaver/BB6/blog/images/bb2_to_bb6_emergent_objects.png",
    ):
      with self.subTest(path=path):
        self.assertEqual(self._suites(path), {"docs"})

  def test_busy_beaver_shards_script_runs_bb_and_docs(self) -> None:
    self.assertEqual(
        self._suites(".github/scripts/busy_beaver_ci_shards.py"),
        {"busy_beaver", "docs"},
    )

  def test_ci_paths_scripts_run_all_suites(self) -> None:
    for path in (
        ".github/scripts/ci_paths.py",
        ".github/scripts/test_ci_paths.py",
    ):
      with self.subTest(path=path):
        self.assertEqual(
            self._suites(path),
            {"cryptids", "busy_beaver", "docs"},
        )

  def test_unknown_non_markdown_fails_safe(self) -> None:
    for path in ("NewTopLevel.lean", "scripts/new_tool.py"):
      with self.subTest(path=path):
        self.assertIsNone(ci_paths.explicit_suites_for_path(path))
        self.assertEqual(self._suites(path), {"cryptids", "busy_beaver"})

  def test_all_tracked_repo_files_are_explicitly_classified(self) -> None:
    tracked = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", "HEAD"],
        cwd=REPO_ROOT,
        text=True,
    ).splitlines()
    unclassified = [
        p for p in tracked if ci_paths.explicit_suites_for_path(p) is None
    ]
    self.assertEqual(
        unclassified,
        [],
        f"Unclassified tracked files (update ci_paths.py): {unclassified}",
    )

  def test_shallow_merge_diff_and_rename_detection(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      root = pathlib.Path(tmp)
      origin = root / "origin"
      clone = root / "clone"
      origin.mkdir()
      clone.mkdir()

      def git(cmd: list[str], cwd: pathlib.Path) -> str:
        return subprocess.check_output(
            ["git", *cmd], cwd=cwd, text=True, stderr=subprocess.DEVNULL
        ).strip()

      git(["init", "-b", "main"], origin)
      git(["config", "user.email", "test@example.com"], origin)
      git(["config", "user.name", "Test"], origin)
      (origin / "Cryptids").mkdir()
      (origin / "Cryptids" / "Old.lean").write_text("def x := 1\n")
      git(["add", "."], origin)
      git(["commit", "-m", "base"], origin)

      git(["checkout", "-b", "pr"], origin)
      git(["mv", "Cryptids/Old.lean", "README.md"], origin)
      git(["commit", "-m", "rename to md"], origin)

      git(["checkout", "main"], origin)
      (origin / "BusyBeaver.lean").write_text("-- main advance\n")
      git(["add", "."], origin)
      git(["commit", "-m", "main advance"], origin)
      git(["merge", "--no-ff", "pr", "-m", "merge pr"], origin)
      merge_sha = git(["rev-parse", "HEAD"], origin)
      git(["update-ref", "refs/pull/1/merge", merge_sha], origin)

      git(["init"], clone)
      git(["remote", "add", "origin", f"file://{origin}"], clone)
      git(
          [
              "fetch",
              "--no-tags",
              "--depth=2",
              "origin",
              "+refs/pull/1/merge:refs/remotes/pull/1/merge",
          ],
          clone,
      )
      git(["checkout", "--force", "refs/remotes/pull/1/merge"], clone)

      changed = ci_paths.changed_files_from_pr_merge(clone)
      self.assertEqual(changed, ["Cryptids/Old.lean", "README.md"])

      out_cryptids = root / "out_cryptids.txt"
      out_bb = root / "out_bb.txt"
      self.assertEqual(
          ci_paths.main([
              "--suite",
              "cryptids",
              "--repo-root",
              str(clone),
              "--github-output",
              str(out_cryptids),
          ]),
          0,
      )
      self.assertEqual(
          ci_paths.main([
              "--suite",
              "busy_beaver",
              "--repo-root",
              str(clone),
              "--github-output",
              str(out_bb),
          ]),
          0,
      )
      self.assertEqual(out_cryptids.read_text().strip(), "run=true")
      self.assertEqual(out_bb.read_text().strip(), "run=false")

  def test_non_merge_commit_fails_safe_to_true(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      repo = pathlib.Path(tmp) / "repo"
      repo.mkdir()
      subprocess.check_call(
          ["git", "init", "-b", "main"],
          cwd=repo,
          stdout=subprocess.DEVNULL,
          stderr=subprocess.DEVNULL,
      )
      subprocess.check_call(["git", "config", "user.email", "t@example.com"], cwd=repo)
      subprocess.check_call(["git", "config", "user.name", "Test"], cwd=repo)
      (repo / "README.md").write_text("hi\n")
      subprocess.check_call(["git", "add", "."], cwd=repo)
      subprocess.check_call(
          ["git", "commit", "-m", "single"],
          cwd=repo,
          stdout=subprocess.DEVNULL,
          stderr=subprocess.DEVNULL,
      )
      self.assertIsNone(ci_paths.changed_files_from_pr_merge(repo))
      out = pathlib.Path(tmp) / "out.txt"
      self.assertEqual(
          ci_paths.main([
              "--suite",
              "docs",
              "--repo-root",
              str(repo),
              "--github-output",
              str(out),
          ]),
          0,
      )
      self.assertEqual(out.read_text().strip(), "run=true")


if __name__ == "__main__":
  unittest.main()
