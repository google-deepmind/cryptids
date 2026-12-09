#!/usr/bin/env python3
"""Check the native export against the sealed 769,344-state result."""

import argparse
import hashlib
import json
from pathlib import Path

STATES = 769_344
EXPECTED_SHA256 = "29989c45b9281c91f33349b23610a7e335a9e352f6647f10fedd61cb4497d086"
EXPECTED_PACKET = "ab1f8764749765bfb0d44b22a999d7907345d2648bf478092a276cf8df71c2d8"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    folder = parser.parse_args().directory
    data = json.loads((folder / "machine-export.json").read_text())
    for key in ("machine_states", "row_machine_states", "generated_states"):
        require(data["metadata"][key] == STATES, f"Wrong state count in {key}")
    rows = data["full_rows"]
    require(rows["rows"] == 2 * STATES, "Export must cover both symbols in every state")
    require(rows["missing_rows"] == 2, "Unexpected number of halting transitions")
    require(rows["native_machine_rowMachine_equal"] is True, "Row comparison missing")
    path = folder / "full-rows.bin"
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    require(path.stat().st_size == 2 * STATES * 6, "Incorrect transition table length")
    require(digest == EXPECTED_SHA256, f"Transition-stream hash did not match: {digest}")
    packet = data["packet"].encode("ascii")
    require(len(packet) == 173_641, "Incorrect packet length")
    require(hashlib.sha256(packet).hexdigest() == EXPECTED_PACKET, "Packet hash did not match")
    require(data["writer"]["steps"] == 173_642, "Writer replay missing")
    require(data["writer"]["tape"] == data["packet"], "Writer produced a different packet")
    fixtures = data["complete_startup_fixtures"]
    require(len(fixtures) == 14, "Complete startup fixture set missing")
    for fixture in fixtures:
        require(fixture["actual_native_executed"] is True, "Fixture was not executed")
        require(fixture["decoder_seed_checked"] is True, "Fixture did not check the decoder")
        require(fixture["both_exteriors_zero"] is True, "Fixture did not check the blank exterior")
    print(f"Checked {2 * STATES:,} transitions, the paid writer and {len(fixtures)} fixtures")
    print(f"Canonical transition stream SHA-256 {digest}")


if __name__ == "__main__":
    main()
