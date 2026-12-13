#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
"""Exercise Lake's incremental table loading with the repository's cached dependencies."""

from __future__ import annotations

import json
import pathlib
import re
import shutil
import subprocess
import tempfile
import tomllib

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
TABLE_LOAD = re.compile(r'\bload_(?:machine_rows|tm_bst)%\s+"([^"\n]+)"')


def check_declared_tables() -> None:
  config = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
  # Ask Lake which files match so the check uses the same filters as the build.
  targets = [target["name"] for target in config["input_dir"]]
  output = subprocess.check_output(
      ["lake", "query", "--json", *targets], cwd=REPO_ROOT, text=True
  )
  inputs = {
      name: {pathlib.Path(path).relative_to(REPO_ROOT).as_posix() for path in json.loads(line)}
      for name, line in zip(targets, output.splitlines(), strict=True)
  }
  sources_by_library = {
      "Cryptids": (REPO_ROOT / "Cryptids").rglob("*.lean"),
      "Challenge": (REPO_ROOT / "Challenge.lean",),
  }
  for library in config["lean_lib"]:
    name = library["name"]
    if name not in sources_by_library:
      continue
    declared = {
        path for target in library.get("needs", []) for path in inputs.get(target, ())
    }
    for source in sources_by_library[name]:
      loaded = TABLE_LOAD.findall(source.read_text(encoding="utf-8"))
      for table in loaded:
        if table not in declared:
          relative_source = source.relative_to(REPO_ROOT)
          raise SystemExit(f"{relative_source} loads {table!r} without a Lake input in {name}")


def build(project: pathlib.Path, *options: str) -> subprocess.CompletedProcess[str]:
  return subprocess.run(
      ["lake", "--no-ansi", *options, "build", "+Cryptids.Machines"],
      cwd=project,
      stdout=subprocess.PIPE,
      stderr=subprocess.STDOUT,
      text=True,
      check=False,
  )


def expect_success(result: subprocess.CompletedProcess[str]) -> None:
  if result.returncode:
    raise SystemExit(result.stdout)


def expect_failure(result: subprocess.CompletedProcess[str], diagnostic: str) -> None:
  if result.returncode == 0 or diagnostic not in result.stdout:
    raise SystemExit(f"Expected a build failure containing {diagnostic!r}\n{result.stdout}")


def main() -> None:
  check_declared_tables()
  with tempfile.TemporaryDirectory(prefix="cryptids-table-build-") as directory:
    project = pathlib.Path(directory)
    for name in ("lakefile.toml", "lean-toolchain"):
      shutil.copyfile(REPO_ROOT / name, project / name)
    for name in ("Cryptids", "artifacts", "baselines", "third_party"):
      shutil.copytree(REPO_ROOT / name, project / name)

    # Reuse the already materialized dependencies while keeping the test's
    # tables, manifests, and compiled Cryptids modules in the temporary directory.
    manifest = json.loads((REPO_ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages_dir = REPO_ROOT / manifest["packagesDir"]
    for package in manifest["packages"]:
      dependency_dir = packages_dir / package["name"]
      if not dependency_dir.is_dir():
        raise SystemExit(f"Run lake build first to materialize {dependency_dir}")
      for key in ("url", "rev", "inputRev", "subDir"):
        package.pop(key, None)
      package.update(type="path", dir=str(dependency_dir))
    (project / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

    expect_success(build(project))
    # Unrelated files in an input directory must not invalidate the build.
    (project / "artifacts/goldbach_19/README.md").write_text("edited", encoding="utf-8")
    expect_success(build(project, "--no-build"))

    table = project / "artifacts/goldbach_19/machine.txt"
    original = table.read_bytes()
    table.write_bytes(original + b"\nINVALID_TABLE_ROW\n")
    expect_failure(build(project), "Expected 2 columns in transition table line: INVALID_TABLE_ROW")

    table.write_bytes(original)
    expect_success(build(project))
    table.rename(table.with_name("renamed-machine.txt"))
    expect_failure(build(project), "artifacts/goldbach_19/machine.txt")

  print("Incremental transition-table checks passed.")


if __name__ == "__main__":
  main()
