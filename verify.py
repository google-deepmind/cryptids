# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#    http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
# ==============================================================================

"""Zero-dependency first-principles verifier for Conjecture Machines.

This script uses only the Python 3 standard library.
It independently:
1. Verifies the SHA-256 digests of the verbatim published baseline source files
   (`baselines/sources/`) and re-compiles them from first principles into
   canonical transition tables, verifying byte-for-byte identity with
   `baselines/tables/`.
2. Verifies `Cryptids/Machines.lean` and checks that all 5 record candidate
   machines (`goldbach_21`, `zf_380`, `riemann_104`, `riemann_95`,
   `erdos_ternary_14`) are well-formed 2-symbol Turing machines matching their
   recorded state counts and SHA-256 digests, and that their `load_machine_rows%`
   tables in `Cryptids/Machines.lean` and `Challenge.lean` match
   `baselines/tables/` and `artifacts/*/machine.txt`. For `erdos_ternary_14` it
   also checks that `machine.txt` matches Stérin's published string
   (`artifacts/erdos_ternary_14/source_sterin.txt`).
3. Cross-checks the mathematical reduction invariants directly on the
   transition tables (`goldbach_21` table embedding in
   `Cryptids/Goldbach21.lean`, `zf_380` boot + outer-loop checkpoint
   equivalence against `zf_393`, and `riemann_104` boot + `main().0` stage
   equivalence against `riemann_120`).
4. Runs concrete blank-tape Turing machine simulations (`--steps`, default
   250,000 steps per machine) and verifies:
   - Goldbach (25 vs 21 states): 1-to-1 lockstep agreement on even stages
     `2w + 4` across all outer-loop stage checkpoints.
   - ZF (393 vs 380 states): identical bootstrap tape at `t = 39,753` and
     bit-exact tape agreement at every post-boot outer-loop checkpoint.
   - Riemann (120 vs 104 states): 9,037-step self-bootstrap to `rhRootCfg`
     (`state 19`) and >1,000 post-boot root register-machine dispatches.
   - Riemann (95 states): exact 3,634-step bootstrap, including the entire tape.
   - Erdos (15 states): at every stage the tape holds the base-3 digits of
     `2^k` and the count of powers without a digit 2 (`Cryptids/ErdosTernary15.lean`).
   - Erdos (14 states): at every entry to the division state `D` the tape is
     the configuration predicted by `Cryptids/ErdosTernary14.lean`.
   - Brocard (27 states): the 45-step start ends at the test of round 4, and at every later
     entry to the test state `TLx` the tape holds `n` cells of `N` and `n!/8 + 1` cells of `B`
     (`Cryptids/Brocard27.lean`), and from a prepared tape a triangular `B` with a
     multiple of `4` cells halts in `M0`.
   - Brocard (23 and 22 states): the first round ends after 50 and 56 steps respectively.
     At every later round end
     (`Ea` entered from `L3`) the tape holds `m` cells of `N`, `m!/8` cells of the template,
     `m * m!/8` copies, and the counter after `(m+1)!/8` pushes (`Cryptids/Brocard23.lean` and `Cryptids/Brocard22.lean`);
     from a prepared tape a triangular block with a multiple of `4` template cells halts in `E3`.
   - Legendre (21 states): the first test events are at steps 14 and 17, and at every test
     event (`q16` reading `0`) the tape is the block, separator, flag and walker area of
     `Cryptids/Legendre21.lean`; from a prepared tape an interval in which no prime was
     seen halts in `X`.
   - Kurepa (19 states): the 15-step start writes `11 0 11 0 1`, then at every round start
     (`S1` entered from `LNf`) the tape holds `S`, `!S/2 + S - 1` and `S!/2` ones
     (`Cryptids/Kurepa19.lean`), and from a prepared tape with `S` dividing the middle
     block plus one the machine halts in `K`.
   - Kurepa (18 states): the 35-step start writes `11 0 11 0 1`, then the same round starts as
     `kurepa_19` (`Cryptids/Kurepa18.lean`; `S1` is state `0`, `K` state `15`), and the
     same prepared tapes halt in `K` or reach the next round.
   - Oppermann (22 states): the first test events are at steps 9 and 12, and at every test
     event (`q16` reading `0`) the tape is the block, separator, flag and walker area of
     `Cryptids/Oppermann22.lean`; from a prepared tape a block in which no prime was seen
     halts in `X`.
   - Legendre (20 states): after 103 steps the tape is the test event of `4` (`start_ev`),
     and at every later test event (`D` on a `1`, not entered from `K`) the tape is the
     block, separator, flag and walker area of `Cryptids/Legendre20.lean`; the run uses
     every defined transition; from a prepared tape an interval in which no prime was seen
     halts in `X`.
   - Oppermann (21 states): the same check with the test event of `2` after 31 steps and
     the blocks of `Cryptids/Oppermann21.lean`; from a prepared tape a block in which no
     prime was seen halts in `X`.
   - Odd perfect (24 states): the first 125 steps reach the first trial of `N = 5`, and at
     every later trial start (`T` entered from `A`) the whole tape and the head are the
     trial layout of `Cryptids/OddPerfect24.lean`; from prepared first trials of
     `N = 3, ..., 40` the machine halts in `V` exactly for the perfect numbers `6` and `28`.
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import pathlib
import re
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent

PINNED_BASELINES = {
    "goldbach": {
        "source_file": "baselines/sources/goldbach_25_bbchallenge.txt",
        "source_sha256": (
            "3b8934a193ecb165a64dbf048332961fc7a62e7381e69095340a9a85d752380c"
        ),
        "table_file": "baselines/tables/goldbach_25.txt",
        "table_file_sha256": (
            "f5b995cb7917d9943431fc8f2554b0872b185ca81e14865307d26db2776b52a5"
        ),
        "canonical_machine_sha256": (
            "da5bdb63c1ad0d0e3e97f8ca75addc2b6622dea483b3e3cdfbd2fc55363a5a67"
        ),
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "goldbach25",
        "format": "standard",
        "states": 25,
        "symbols": 2,
    },
    "zf": {
        "source_file": "baselines/sources/zf_432_wade.tm",
        "source_sha256": (
            "68a9de26ef68ee9cdf085d201b996686ae55d9570822bcf040aca5999e4f4261"
        ),
        "table_file": "baselines/tables/zf_432.txt",
        "table_file_sha256": (
            "e662deaa52994e73413af37a434dbfb4e8c8204a8d972154ead2d839f442af66"
        ),
        "canonical_machine_sha256": (
            "cb9ffd320f7360b5e0e49181a6201286b408d1f8c168d61fafc51d1ca8b86702"
        ),
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "zf432",
        "format": "tursi",
        "states": 432,
        "symbols": 2,
    },
    "riemann": {
        "source_file": "baselines/sources/riemann_744_sorear.tm",
        "source_sha256": (
            "de0084433909f2600a5052eeb0bb2acd9b0ac315078abd1b92d4f3595601dd31"
        ),
        "table_file": "baselines/tables/riemann_744.txt",
        "table_file_sha256": (
            "9866af71143c85cceeaf2e05be8fef1c3ccb226fe04640b23b7b887f815a25d0"
        ),
        "canonical_machine_sha256": (
            "4f629ed5be1715747f3d467dbb35bded647a25dc740a80b5208c14f65d7d5f44"
        ),
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "riemann744",
        "format": "nql",
        "states": 744,
        "symbols": 2,
    },
    "zf_393": {
        "source_file": "baselines/sources/zf_393_wade.tm",
        "source_sha256": (
            "a1a777fb3994c5b098228f0bd6f27fefcb47a091f36ef8c723bb668c43caf135"
        ),
        "table_file": "baselines/tables/zf_393.txt",
        "table_file_sha256": (
            "f0acf81abb428d9407a9ddd837a1bee07a709634692862386dd6d3e25cc45a97"
        ),
        "canonical_machine_sha256": (
            "dcb8680665d4ec9667a1b6de6edf136e6bb0255a2f73a69c4d4f2e068dba23b2"
        ),
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "zf393",
        "format": "tursi",
        "states": 393,
        "symbols": 2,
    },
    "riemann_120": {
        "source_file": "baselines/sources/riemann_120_shunia.tm",
        "source_sha256": (
            "b4b0f07607fc92dae6940f6e6c2d184fec3c13bbfc8cd00a0253321be6009db5"
        ),
        "table_file": "baselines/tables/riemann_120.txt",
        "table_file_sha256": (
            "ec3d408bbeba415afb0666573354bb1e1f2b3f4290b84b8745a3d84c841ab6d0"
        ),
        "canonical_machine_sha256": (
            "a6f0c72649252257bf193268235d0cf9cd847d507d7b241627be7d818c3b86a8"
        ),
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "riemann120",
        "format": "tursi",
        "states": 120,
        "symbols": 2,
    },
    "erdos_ternary_15": {
        "source_file": "baselines/sources/erdos_ternary_15_sterin_woods.txt",
        "source_sha256": (
            "f9de29f3b3b06e55afbe61baddf317347b224a1a2203b4cf35f4027da1ecd9ac"
        ),
        "table_file": "baselines/tables/erdos_ternary_15.txt",
        "table_file_sha256": (
            "60aac571eb88e550fcfc056591918aedb030b90b5a364d0a8b4b46917beb2dd5"
        ),
        "canonical_machine_sha256": (
            "2c38f44a6b344291c1169c35f348ed29d9ee51c1e922e1c43ebba5aeb3326c37"
        ),
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "erdosTernary15",
        "format": "bbsim",
        "states": 15,
        "symbols": 2,
    },
}

CANDIDATES = [
    {
        "id": "goldbach_21",
        "instance": "goldbach",
        "path": "artifacts/goldbach_21",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "goldbach21",
        "proof_path": "Cryptids/Goldbach21.lean",
        "challenge_path": "Challenge.lean",
        "states": 21,
        "baseline_states": 25,
        "machine_sha256": (
            "b248827bd190d5aedcc9ed6eae5e85f58ed43df8208b0406a9f477fdb2607602"
        ),
    },
    {
        "id": "goldbach_19",
        "instance": "goldbach_21",
        "path": "artifacts/goldbach_19",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "goldbach19",
        "proof_path": "Cryptids/Goldbach19.lean",
        "challenge_path": "Challenge.lean",
        "states": 19,
        "baseline_states": 21,
        "machine_sha256": (
            "8380a046788e3187b6bef897c0bcadee934c8391b40203e3ceae456c6a970f44"
        ),
        "table_file_sha256": (
            "8380a046788e3187b6bef897c0bcadee934c8391b40203e3ceae456c6a970f44"
        ),
    },
    {
        "id": "zf_380",
        "instance": "zf_393",
        "path": "artifacts/zf_380",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "zf380",
        "proof_path": "Cryptids/Zf380.lean",
        "challenge_path": "Challenge.lean",
        "states": 380,
        "baseline_states": 393,
        "machine_sha256": (
            "c3b8b166f41bd731e6de552a0f9cf7bfa15938fa5165cb4ccd19ead3206b8784"
        ),
    },
    {
        "id": "zf_173",
        "instance": "zf_380",
        "path": "third_party/jamesyc_busybeaver",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "zf173",
        "definition_path": "Cryptids/Zf173/Bridge.lean",
        "proof_path": "Cryptids/Zf173.lean",
        "challenge_path": "Challenge.lean",
        "states": 173,
        "baseline_states": 380,
        "machine_sha256": (
            "e8e90230d6cb91fd57b8c608b6cf0fb4ff470f68c716b4a1684717e4367f64b4"
        ),
        "table_file_sha256": (
            "e8e90230d6cb91fd57b8c608b6cf0fb4ff470f68c716b4a1684717e4367f64b4"
        ),
    },
    {
        "id": "zf_157",
        "instance": "zf_173",
        "path": "third_party/jamesyc_busybeaver/zf_157",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "zf157",
        "proof_path": "Cryptids/Zf157.lean",
        "challenge_path": "Challenge.lean",
        "states": 157,
        "baseline_states": 173,
        "machine_sha256": (
            "6019f156e33302e039816cec67b4a14d9257bb4e00567097454953a4d45a575e"
        ),
        "table_file_sha256": (
            "6019f156e33302e039816cec67b4a14d9257bb4e00567097454953a4d45a575e"
        ),
    },
    {
        "id": "riemann_104",
        "instance": "riemann_120",
        "path": "artifacts/riemann_104",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "riemann104",
        "proof_path": "Cryptids/Riemann104.lean",
        "challenge_path": "Challenge.lean",
        "states": 104,
        "baseline_states": 120,
        "machine_sha256": (
            "ac0c7e8a76679ba2a3f2c1814166b392c8301e51110a08bcd2c06624be35f25d"
        ),
    },
    {
        "id": "riemann_95",
        "instance": "riemann_104",
        "path": "artifacts/riemann_95",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "riemann95",
        "definition_path": "Cryptids/Riemann95Definition.lean",
        "proof_path": "Cryptids/Riemann95.lean",
        "challenge_path": "Challenge.lean",
        "states": 95,
        "baseline_states": 104,
        "machine_sha256": (
            "7e9731ed1b7c63d4e67c0f8d646f8498d9645f26e237a8604d4b7f91a6ab398d"
        ),
        "table_file_sha256": (
            "7e9731ed1b7c63d4e67c0f8d646f8498d9645f26e237a8604d4b7f91a6ab398d"
        ),
    },
    {
        "id": "riemann_80",
        "instance": "riemann_95",
        "path": "artifacts/riemann_80",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "riemann80",
        "definition_path": "Cryptids/Riemann80Definition.lean",
        "proof_path": "Cryptids/Riemann80.lean",
        "challenge_path": "Challenge.lean",
        "states": 80,
        "baseline_states": 95,
        "machine_sha256": (
            "0a5b3edd9f54f15bbc6002c528eaeb1449a256f8e204e7cdfdcbc10771ae3b02"
        ),
        "table_file_sha256": (
            "0a5b3edd9f54f15bbc6002c528eaeb1449a256f8e204e7cdfdcbc10771ae3b02"
        ),
    },
    {
        "id": "erdos_ternary_14",
        "instance": "erdos_ternary_15",
        "path": "artifacts/erdos_ternary_14",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "erdosTernary14",
        "proof_path": "Cryptids/ErdosTernary14.lean",
        "challenge_path": "Challenge.lean",
        "states": 14,
        "baseline_states": 15,
        "machine_sha256": (
            "ce72a09211f6118caadd4ed3cbdfb309a56574f2c49a36f0d82aa75eb2376f70"
        ),
        # Stérin's published bbchallenge string (states `A`-`N`), verbatim.
        "source_file": "artifacts/erdos_ternary_14/source_sterin.txt",
        "source_sha256": (
            "c3519636b4351eb697b35a104de665a2e91a33f7b17300ec26675e2e963c3e0a"
        ),
        "source_format": "standard",
    },
    {
        "id": "brocard_26",
        "instance": "brocard_27",
        "path": "artifacts/brocard_26",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "brocard26",
        "proof_path": "Cryptids/Brocard26.lean",
        "challenge_path": "Challenge.lean",
        "states": 26,
        "baseline_states": 27,
        "machine_sha256": (
            "c8dcbf0f5cb26036357b671d970df1712e0972fa0dd47f616fee6253512a03ec"
        ),
        "table_file_sha256": (
            "c8dcbf0f5cb26036357b671d970df1712e0972fa0dd47f616fee6253512a03ec"
        ),
    },
    {
        "id": "weak_collatz_41",
        "instance": "weak_collatz_75",
        "path": "artifacts/weak_collatz_41",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "weakCollatz41",
        "proof_path": "Cryptids/WeakCollatz41.lean",
        "challenge_path": "Challenge.lean",
        "states": 41,
        "baseline_states": 75,
        "machine_sha256": (
            "154e80575f6229f4a8d3ec197561e749b216af7c3340e912de71d1315cc16aa5"
        ),
        "table_file_sha256": (
            "154e80575f6229f4a8d3ec197561e749b216af7c3340e912de71d1315cc16aa5"
        ),
    },
    {
        "id": "weak_collatz_27",
        "instance": "weak_collatz_41",
        "path": "artifacts/weak_collatz_27",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "weakCollatz27",
        "proof_path": "Cryptids/WeakCollatz27.lean",
        "challenge_path": "Challenge.lean",
        "states": 27,
        "baseline_states": 41,
        "machine_sha256": (
            "494e1a7aadbf86628ac1c56094919b4a0846113cea5f07096d040bea784a6cd6"
        ),
        "table_file_sha256": (
            "494e1a7aadbf86628ac1c56094919b4a0846113cea5f07096d040bea784a6cd6"
        ),
    },
    {
        "id": "weak_collatz_17",
        "instance": "weak_collatz_27",
        "path": "artifacts/weak_collatz_17",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "weakCollatz17",
        "proof_path": "Cryptids/WeakCollatz17.lean",
        "challenge_path": "Challenge.lean",
        "states": 17,
        "baseline_states": 27,
        "machine_sha256": (
            "e896555fd48db3b2d1ebc606ae6b53596b6fe5a1033588682f1c06fc1d434f01"
        ),
        "table_file_sha256": (
            "e896555fd48db3b2d1ebc606ae6b53596b6fe5a1033588682f1c06fc1d434f01"
        ),
    },
    {
        "id": "weak_collatz_16",
        "instance": "weak_collatz_17",
        "path": "artifacts/weak_collatz_16",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "weakCollatz16",
        "proof_path": "Cryptids/WeakCollatz16.lean",
        "challenge_path": "Challenge.lean",
        "states": 16,
        "baseline_states": 17,
        "machine_sha256": (
            "8deddb7f5a1cd0d17b7ea644c370178f3447a700dfbb2a99903e43da58dd9f3b"
        ),
        "table_file_sha256": (
            "8deddb7f5a1cd0d17b7ea644c370178f3447a700dfbb2a99903e43da58dd9f3b"
        ),
    },
    {
        "id": "weak_collatz_15",
        "instance": "weak_collatz_16",
        "path": "artifacts/weak_collatz_15",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "weakCollatz15",
        "proof_path": "Cryptids/WeakCollatz15.lean",
        "challenge_path": "Challenge.lean",
        "states": 15,
        "baseline_states": 16,
        "machine_sha256": (
            "123e838a700c39e5f7dd59ef1d9b88a504fb4868b071ca0ac58b531b4494a3ec"
        ),
        "table_file_sha256": (
            "123e838a700c39e5f7dd59ef1d9b88a504fb4868b071ca0ac58b531b4494a3ec"
        ),
    },
    {
        "id": "catalan_mersenne_16",
        "instance": "catalan_mersenne_18",
        "path": "artifacts/catalan_mersenne_16",
        "lean_file": "Cryptids/Machines.lean",
        "lean_def": "catalanMersenne16",
        "proof_path": "Cryptids/CatalanMersenne16.lean",
        "challenge_path": "Challenge.lean",
        "states": 16,
        "baseline_states": 18,
        "machine_sha256": (
            "43242b1fb60ec6f0c7b5238e065f8f47e35d855472a61fc1232a29187c0875ee"
        ),
        "table_file_sha256": (
            "43242b1fb60ec6f0c7b5238e065f8f47e35d855472a61fc1232a29187c0875ee"
        ),
    },
]


# A new machine with no reference: checked like a candidate (table, SHA-256, Lean
# definitions in `Machines.lean` and `Challenge.lean`) plus its own stage simulation.
BROCARD_27 = {
    "id": "brocard_27",
    "path": "artifacts/brocard_27",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "brocard27",
    "proof_path": "Cryptids/Brocard27.lean",
    "challenge_path": "Challenge.lean",
    "states": 27,
    "machine_sha256": (
        "97fe0a3e279374757975bada0c3e8d057cf4e47ecba28d0afa3013b3e7c439a6"
    ),
    "table_file_sha256": (
        "97fe0a3e279374757975bada0c3e8d057cf4e47ecba28d0afa3013b3e7c439a6"
    ),
}

# These two tables share the factorial blocks and triangular counter at each round end.
BROCARD_23 = {
    "id": "brocard_23",
    "path": "artifacts/brocard_23",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "brocard23",
    "proof_path": "Cryptids/Brocard23.lean",
    "challenge_path": "Challenge.lean",
    "states": 23,
    "machine_sha256": (
        "e63613e8dd50d034305ce5c3f6b755a5565dabcfa8f1bd4f9c0838c0e33e466b"
    ),
    "table_file_sha256": (
        "e63613e8dd50d034305ce5c3f6b755a5565dabcfa8f1bd4f9c0838c0e33e466b"
    ),
}

BROCARD_22 = {
    "id": "brocard_22",
    "path": "artifacts/brocard_22",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "brocard22",
    "proof_path": "Cryptids/Brocard22.lean",
    "challenge_path": "Challenge.lean",
    "states": 22,
    "machine_sha256": (
        "3c6e97cb1d1a63d2876f2f5de8b63f33dafcb41be3224fa7048d84e5fe1b323c"
    ),
    "table_file_sha256": (
        "3c6e97cb1d1a63d2876f2f5de8b63f33dafcb41be3224fa7048d84e5fe1b323c"
    ),
}

WEAK_COLLATZ_75 = {
    "id": "weak_collatz_75",
    "path": "artifacts/weak_collatz_75",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "weakCollatz75",
    "proof_path": "Cryptids/WeakCollatz75.lean",
    "challenge_path": "Challenge.lean",
    "states": 75,
    "machine_sha256": (
        "a4ff22c976b077d8afcc3f2db9589ea772a019f00d75ba35ad312fc9d82d549c"
    ),
    "table_file_sha256": (
        "a4ff22c976b077d8afcc3f2db9589ea772a019f00d75ba35ad312fc9d82d549c"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
LEGENDRE_21 = {
    "id": "legendre_21",
    "path": "artifacts/legendre_21",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "legendre21",
    "proof_path": "Cryptids/Legendre21.lean",
    "challenge_path": "Challenge.lean",
    "states": 21,
    "machine_sha256": (
        "5366c36eb3032c5bd10775874aeac0a4182a817eeaf51ad945b523099929c2f9"
    ),
    "table_file_sha256": (
        "5366c36eb3032c5bd10775874aeac0a4182a817eeaf51ad945b523099929c2f9"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
KUREPA_19 = {
    "id": "kurepa_19",
    "path": "artifacts/kurepa_19",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "kurepa19",
    "proof_path": "Cryptids/Kurepa19.lean",
    "challenge_path": "Challenge.lean",
    "states": 19,
    "machine_sha256": (
        "6e6334480338626349254c049f36bb5cc6250ca5cd80cc33f8734a687f1eb251"
    ),
    "table_file_sha256": (
        "6e6334480338626349254c049f36bb5cc6250ca5cd80cc33f8734a687f1eb251"
    ),
}

# A new machine with a reference (`kurepa_19`), checked like `kurepa_19` with its own round
# simulation.
KUREPA_18 = {
    "id": "kurepa_18",
    "path": "artifacts/kurepa_18",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "kurepa18",
    "proof_path": "Cryptids/Kurepa18.lean",
    "challenge_path": "Challenge.lean",
    "states": 18,
    "machine_sha256": (
        "2b1b405805694f258e0d50feca35df7a11d568197fa3025c6bbaaf25d4344161"
    ),
    "table_file_sha256": (
        "2b1b405805694f258e0d50feca35df7a11d568197fa3025c6bbaaf25d4344161"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
OPPERMANN_22 = {
    "id": "oppermann_22",
    "path": "artifacts/oppermann_22",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "oppermann22",
    "proof_path": "Cryptids/Oppermann22.lean",
    "challenge_path": "Challenge.lean",
    "states": 22,
    "machine_sha256": (
        "dfb9aff4c6a589692b32e5daece2a0eecab8e93b9595c579489da9b074b3314b"
    ),
    "table_file_sha256": (
        "dfb9aff4c6a589692b32e5daece2a0eecab8e93b9595c579489da9b074b3314b"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
LEGENDRE_20 = {
    "id": "legendre_20",
    "path": "artifacts/legendre_20",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "legendre20",
    "proof_path": "Cryptids/Legendre20.lean",
    "challenge_path": "Challenge.lean",
    "states": 20,
    "machine_sha256": (
        "bf47c312d1ac0d9daa3aef834f930fafe8065ebfecf057c31a354d38c81073eb"
    ),
    "table_file_sha256": (
        "bf47c312d1ac0d9daa3aef834f930fafe8065ebfecf057c31a354d38c81073eb"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
OPPERMANN_21 = {
    "id": "oppermann_21",
    "path": "artifacts/oppermann_21",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "oppermann21",
    "proof_path": "Cryptids/Oppermann21.lean",
    "challenge_path": "Challenge.lean",
    "states": 21,
    "machine_sha256": (
        "56230397c502df9f5e671e0719f8da39341ace859c806362df54300593a1898f"
    ),
    "table_file_sha256": (
        "56230397c502df9f5e671e0719f8da39341ace859c806362df54300593a1898f"
    ),
}


LEMOINE_25 = {
    "id": "lemoine_25",
    "path": "artifacts/lemoine_25",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "lemoine25",
    "proof_path": "Cryptids/Lemoine25.lean",
    "challenge_path": "Challenge.lean",
    "states": 25,
    "machine_sha256": (
        "01f7c013d697e0294628970e349fbbf8f863939f0926dbabf780e865290dcce9"
    ),
    "table_file_sha256": (
        "01f7c013d697e0294628970e349fbbf8f863939f0926dbabf780e865290dcce9"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
CATALAN_MERSENNE_18 = {
    "id": "catalan_mersenne_18",
    "path": "artifacts/catalan_mersenne_18",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "catalanMersenne18",
    "proof_path": "Cryptids/CatalanMersenne18.lean",
    "challenge_path": "Challenge.lean",
    "states": 18,
    "machine_sha256": (
        "0b47aae8523036f40aec5708d6291436a3095ba06a262953bac58fdcd7015d7a"
    ),
    "table_file_sha256": (
        "0b47aae8523036f40aec5708d6291436a3095ba06a262953bac58fdcd7015d7a"
    ),
}


# A new machine with no reference, checked like `brocard_27`.
ODD_PERFECT_24 = {
    "id": "odd_perfect_24",
    "path": "artifacts/odd_perfect_24",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "oddPerfect24",
    "proof_path": "Cryptids/OddPerfect24.lean",
    "challenge_path": "Challenge.lean",
    "states": 24,
    "machine_sha256": (
        "db44aeea24e1204ee0b7556e9f890d3aeaef470c319aa7ce6eba4dba5d8a78e5"
    ),
    "table_file_sha256": (
        "db44aeea24e1204ee0b7556e9f890d3aeaef470c319aa7ce6eba4dba5d8a78e5"
    ),
}

FERMAT_21 = {
    "id": "fermat_21",
    "path": "artifacts/fermat_21",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "fermat21",
    "proof_path": "Cryptids/Fermat21.lean",
    "challenge_path": "Challenge.lean",
    "states": 21,
    "machine_sha256": (
        "6180f78d88b1189ab7d12f9bc1c5c17ddb36c86e1543f482541b6036ce3009ca"
    ),
    "table_file_sha256": (
        "6180f78d88b1189ab7d12f9bc1c5c17ddb36c86e1543f482541b6036ce3009ca"
    ),
}


# A new machine with a reference (`lemoine_25`), checked like `lemoine_25` plus its own
# pair simulation.
LEMOINE_24 = {
    "id": "lemoine_24",
    "path": "artifacts/lemoine_24",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "lemoine24",
    "proof_path": "Cryptids/Lemoine24.lean",
    "challenge_path": "Challenge.lean",
    "states": 24,
    "machine_sha256": (
        "7f20d739ecaf2aa9b054488c0725a070a56762dd8902c2953ffd989eb5d394dd"
    ),
    "table_file_sha256": (
        "7f20d739ecaf2aa9b054488c0725a070a56762dd8902c2953ffd989eb5d394dd"
    ),
}


@dataclasses.dataclass(frozen=True)
class Transition:
  write: int
  direction: int  # -1 for L, +1 for R
  next_state: int | None  # None for halt


LEMOINE_25 = {
    "id": "lemoine_25",
    "path": "artifacts/lemoine_25",
    "lean_file": "Cryptids/Machines.lean",
    "lean_def": "lemoine25",
    "proof_path": "Cryptids/Lemoine25.lean",
    "challenge_path": "Challenge.lean",
    "states": 25,
    "machine_sha256": (
        "01f7c013d697e0294628970e349fbbf8f863939f0926dbabf780e865290dcce9"
    ),
    "table_file_sha256": (
        "01f7c013d697e0294628970e349fbbf8f863939f0926dbabf780e865290dcce9"
    ),
}


@dataclasses.dataclass(frozen=True)
class Machine:
  states: int
  symbols: int
  table: tuple[tuple[Transition | None, ...], ...]
  canonical_text: str
  sha256: str


def sha256_bytes(data: bytes) -> str:
  return hashlib.sha256(data).hexdigest()


def parse_canonical_machine(text: str) -> Machine:
  """Parses a canonical 2-symbol Turing machine transition table."""
  rows: list[tuple[Transition | None, ...]] = []
  for raw_line in text.splitlines():
    line = raw_line.split("#", 1)[0].strip()
    if not line:
      continue
    cells = line.split()
    if len(cells) != 2:
      raise ValueError(
          f"Expected 2 symbol columns, got {len(cells)}: {raw_line!r}"
      )
    row: list[Transition | None] = []
    for cell in cells:
      if cell == "---":
        row.append(None)
        continue
      if len(cell) < 3:
        raise ValueError(f"Malformed transition cell: {cell!r}")
      write = int(cell[0])
      if write not in (0, 1):
        raise ValueError(f"Invalid write symbol in {cell!r}")
      dir_char = cell[1]
      if dir_char not in ("L", "R"):
        raise ValueError(f"Invalid direction in {cell!r}")
      direction = -1 if dir_char == "L" else 1
      target_str = cell[2:]
      next_state = int(target_str)
      row.append(
          Transition(write=write, direction=direction, next_state=next_state)
      )
    rows.append(tuple(row))

  num_states = len(rows)
  for q, row in enumerate(rows):
    for sym, tr in enumerate(row):
      if (
          tr is not None
          and tr.next_state is not None
          and not (0 <= tr.next_state < num_states)
      ):
        raise ValueError(
            f"State {q} symbol {sym} targets out-of-range state {tr.next_state}"
            f" (states={num_states})"
        )

  canonical_lines = []
  for row in rows:
    cell_strs = []
    for tr in row:
      if tr is None:
        cell_strs.append("---")
      else:
        d = "L" if tr.direction == -1 else "R"
        cell_strs.append(f"{tr.write}{d}{tr.next_state}")
    canonical_lines.append(" ".join(cell_strs))
  canonical_text = "\n".join(canonical_lines) + "\n"
  return Machine(
      states=num_states,
      symbols=2,
      table=tuple(rows),
      canonical_text=canonical_text,
      sha256=sha256_bytes(canonical_text.encode("utf-8")),
  )


def derive_machine_from_source(source_text: str, fmt: str) -> Machine:
  """Re-derives canonical Machine from published source format.

  Formats: standard, tursi, nql, bbsim.
  """
  if fmt == "standard":
    blocks = source_text.strip().split("_")
    lines = []
    for blk in blocks:
      c0, c1 = blk[:3], blk[3:6]
      cells = []
      for c in (c0, c1):
        if c == "---" or c[2] == "Z" or c[2] == "-":
          cells.append("---")
        else:
          w = c[0]
          d = c[1]
          st = c[2]
          nxt = str(ord(st) - ord("A"))
          cells.append(f"{w}{d}{nxt}")
      lines.append(" ".join(cells))
    return parse_canonical_machine("\n".join(lines) + "\n")

  if fmt == "nql":
    order: list[str] = []
    table: dict[tuple[str, int], tuple[int, str, str | None]] = {}
    for line in source_text.splitlines():
      if not line.strip():
        continue
      name, _, rest = line.partition(" = ")
      fields = rest.split()
      order.append(name)
      for sym in (0, 1):
        w, move, nxt = fields[3 * sym : 3 * sym + 3]
        d = "L" if move.upper().startswith("L") else "R"
        table[(name, sym)] = (int(w), d, None if nxt == "HALT" else nxt)
    start = "!ENTRY"
  elif fmt == "tursi":
    start = ""
    order = []
    rows: list[tuple[str, int, int, str, str]] = []
    for line in source_text.splitlines():
      m_hdr = re.fullmatch(r"#!\s*start\s+(\S+)\s*", line)
      if m_hdr:
        start = m_hdr.group(1)
        continue
      if not line.strip() or line.startswith("#"):
        continue
      st, r_sym, w_sym, move, nxt = line.split()
      if st not in order:
        order.append(st)
      d = "L" if move.upper().startswith("L") else "R"
      rows.append((st, int(r_sym), int(w_sym), d, nxt))
    defined = set(order)
    table = {
        (st, r_sym): (w_sym, d, nxt if nxt in defined else None)
        for st, r_sym, w_sym, d, nxt in rows
    }
  elif fmt == "bbsim":
    # Stérin & Woods's `tcosmo/bbsim` machine files: `initial_state:` and
    # `blank_symbol:` headers, then a state name followed by
    # `read write move next` or `read HALT` lines, with letter symbols.
    start = ""
    blank = ""
    order = []
    named_rows: list[tuple[str, str, str | None, str, str]] = []
    current = ""
    for raw_line in source_text.splitlines():
      line = raw_line.split(";", 1)[0].strip()
      if not line:
        continue
      key, sep, value = line.partition(":")
      if sep:
        if key.strip() == "initial_state":
          start = value.strip()
        elif key.strip() == "blank_symbol":
          blank = value.strip()
        continue
      fields = line.split()
      if len(fields) == 1:
        current = fields[0]
        order.append(current)
      elif fields[1:] == ["HALT"]:
        named_rows.append((current, fields[0], None, "", ""))
      else:
        r_sym, w_sym, move, nxt = fields
        named_rows.append((current, r_sym, w_sym, move, nxt))
    letters = {r_sym for _, r_sym, _, _, _ in named_rows}
    if len(letters) != 2 or blank not in letters:
      raise ValueError(f"Expected 2 symbols including blank {blank!r}")
    symbol = {blank: 0, (letters - {blank}).pop(): 1}
    table = {
        (st, symbol[r_sym]): (
            symbol[w_sym],
            "L" if move.upper().startswith("L") else "R",
            nxt,
        )
        for st, r_sym, w_sym, move, nxt in named_rows
        if w_sym is not None
    }
  else:
    raise ValueError(f"Unknown format: {fmt}")

  numbering = {start: 0} if start else {}
  for name in order:
    numbering.setdefault(name, len(numbering))
  names = sorted(numbering, key=numbering.__getitem__)
  out_lines = []
  for name in names:
    cells = []
    for sym in (0, 1):
      if (name, sym) not in table:
        cells.append("---")
        continue
      w, d, nxt = table[(name, sym)]
      if nxt is None:
        cells.append("---")
      else:
        cells.append(f"{w}{d}{numbering[nxt]}")
    out_lines.append(" ".join(cells))
  return parse_canonical_machine("\n".join(out_lines) + "\n")


def parse_lean_machine_def(
    lean_text: str, def_name: str, expected_table_path: str | None = None
) -> Machine:
  """Parses a `Machine N 2` definition (`load_machine_rows%`, `Machine.ofRows <def_name>Rows`, or inline `Machine.ofRows [...]`) from a Lean file."""
  m_load = re.search(
      rf'def {def_name}Rows : List \(List \(Option \(Fin 2 × Dir × Fin (\d+)\)\)\) :=\s*load_machine_rows%\s*"([^"]+)"',
      lean_text,
  )
  if m_load is not None:
    expected_states = int(m_load.group(1))
    table_path = m_load.group(2)
    if expected_table_path is not None:
      assert table_path == expected_table_path, (
          f"{def_name}: expected load_machine_rows% {expected_table_path!r}, got"
          f" {table_path!r}"
      )
    assert (
        'elab "load_machine_rows% "' in lean_text
        or "import Cryptids.Machines" in lean_text
    ), f"{def_name}: missing load_machine_rows% elaborator"
    assert (
        f"def {def_name} : Machine {expected_states} 2 := Machine.ofRows {def_name}Rows"
        in lean_text
    ), f"Missing `def {def_name} : Machine {expected_states} 2 := Machine.ofRows {def_name}Rows`"
    loaded = parse_canonical_machine(
        (ROOT / table_path).read_text(encoding="utf-8")
    )
    assert (
        loaded.states == expected_states
    ), f"{def_name}: expected {expected_states} states, got {loaded.states} in {table_path}"
    return loaded

  m_rows = re.search(
      rf"def {def_name}Rows : List \(List \(Option \(Fin 2 × Dir × Fin (\d+)\)\)\) := \[\s*(.*?)\]\]",
      lean_text,
      re.DOTALL,
  )
  if m_rows is not None:
    expected_states = int(m_rows.group(1))
    assert (
        f"def {def_name} : Machine {expected_states} 2 := Machine.ofRows {def_name}Rows"
        in lean_text
    ), f"Missing `def {def_name} : Machine {expected_states} 2 := Machine.ofRows {def_name}Rows`"
    body = m_rows.group(2) + "]"
  else:
    m = re.search(
        rf"def {def_name} : Machine (\d+) 2 := Machine\.ofRows \[\s*(.*?)\]\s*\]",
        lean_text,
        re.DOTALL,
    )
    assert (
        m is not None
    ), f"Missing `def {def_name} : Machine _ 2 := Machine.ofRows [...]`"
    expected_states = int(m.group(1))
    body = m.group(2) + "]"
  row_matches = re.findall(
      r"\[\s*(none|some \(\d+, \.(?:left|right), \d+\))\s*,\s*(none|some \(\d+,"
      r" \.(?:left|right), \d+\))\s*\]",
      body,
  )
  assert (
      len(row_matches) == expected_states
  ), f"{def_name}: expected {expected_states} rows, parsed {len(row_matches)}"
  lines = []
  for c0, c1 in row_matches:
    cells = []
    for c in (c0, c1):
      if c == "none":
        cells.append("---")
      else:
        cm = re.fullmatch(r"some \((\d+), \.(left|right), (\d+)\)", c)
        assert cm is not None
        w, d_str, nxt = cm.group(1), cm.group(2), cm.group(3)
        d = "L" if d_str == "left" else "R"
        cells.append(f"{w}{d}{nxt}")
    lines.append(" ".join(cells))
  return parse_canonical_machine("\n".join(lines) + "\n")


def verify_goldbach_proof_tables(
    cand_machine: Machine, ref_machine: Machine
) -> None:
  """Verifies that goldbach_21 embeds homomorphically into `edited` (`Fin 21 -> Fin 25`)."""
  assert ref_machine.states == 25 and cand_machine.states == 21
  proof_text = (ROOT / "Cryptids/Goldbach21.lean").read_text(encoding="utf-8")
  assert (
      "theorem candidate_equivalent : Halts candidate ↔ Halts reference"
      in proof_text
  )
  edited_machine = parse_lean_machine_def(proof_text, "edited")
  assert edited_machine.states == 25

  def embed(q: int) -> int:
    if q == 0:
      return 2
    if q == 1:
      return 0
    if q == 2:
      return 23
    if q < 8:
      return q
    if q == 8:
      return 9
    if q < 15:
      return q + 2
    if q == 15:
      return 24
    return q + 2

  for q in range(21):
    eq = embed(q)
    for s in (0, 1):
      expected_ed = edited_machine.table[eq][s]
      cand_tr = cand_machine.table[q][s]
      if expected_ed is None:
        assert cand_tr is None, f"Expected halt at ({q}, {s})"
      else:
        assert cand_tr is not None
        assert (
            cand_tr.write == expected_ed.write
            and cand_tr.direction == expected_ed.direction
        )
        assert embed(cand_tr.next_state) == expected_ed.next_state, (
            f"Goldbach embed mismatch at ({q}, {s}):"
            f" embed({cand_tr.next_state}) != {expected_ed.next_state}"
        )


def verify_zf_380_simulation(
    ref_machine: Machine, cand_380: Machine, steps: int
) -> dict[str, object]:
  """Verifies Cryptids/Zf380.lean and simulates zf_393 vs zf_380 across boot + post-boot checkpoints."""
  proof_text = (ROOT / "Cryptids/Zf380.lean").read_text(encoding="utf-8")
  assert (
      "theorem candidate_equivalent : Halts candidate ↔ Halts reference"
      in proof_text
  )

  def run_to_checkpoints(
      m: Machine, boot_steps: int, boot_state: int
  ) -> tuple[tuple[int, dict[int, int]], list[tuple[int, dict[int, int]]], int]:
    tape: dict[int, int] = {}
    head = 0
    q = 0
    visited = {0}
    boot_snapshot: tuple[int, dict[int, int]] | None = None
    post_chks: list[tuple[int, dict[int, int]]] = []
    for step in range(1, steps + 1):
      tr = m.table[q][tape.get(head, 0)]
      assert tr is not None and tr.next_state is not None
      if tr.write == 0:
        tape.pop(head, None)
      else:
        tape[head] = 1
      head += tr.direction
      q = tr.next_state
      visited.add(q)
      if step == boot_steps:
        assert q == boot_state, (
            f"Unexpected boot state at step {step}: q={q}"
        )
        boot_snapshot = (step, {k - head: 1 for k in tape})
      elif step > boot_steps and q == boot_state:
        rel = {k - head: 1 for k in tape}
        post_chks.append((step, rel))
    assert boot_snapshot is not None
    return boot_snapshot, post_chks, len(visited)

  # Both zf_393 and zf_380 reach state 64 at step 39,753 with identical tapes (`boot_ref` / `boot_cand`)
  boot_r, chks_r, vis_r = run_to_checkpoints(ref_machine, 39_753, 64)
  boot_c, chks_c, vis_c = run_to_checkpoints(cand_380, 39_753, 64)
  assert boot_r[1] == boot_c[1], "zf_380 bootstrap tape mismatch vs zf_393"
  common = min(len(chks_r), len(chks_c))
  assert common >= 30, f"Too few ZF post-boot checkpoints: {common}"
  for i in range(common):
    assert chks_r[i][1] == chks_c[i][1], f"ZF checkpoint {i} tape mismatch"
  return {
      "steps_verified": steps,
      "boot_steps_ref": boot_r[0],
      "boot_steps_cand": boot_c[0],
      "checkpoints_verified": common,
      "visited_states_ref": vis_r,
      "visited_states_cand": vis_c,
  }


def verify_zf_173(machine: Machine, steps: int) -> dict[str, object]:
  """Verifies Cryptids/Zf173.lean theorem declarations and simulates zf_173 from blank tape."""
  assert machine.states == 173 and machine.symbols == 2
  halting_entries = [
      (q, a)
      for q, row in enumerate(machine.table)
      for a, tr in enumerate(row)
      if tr is None or tr.next_state is None
  ]
  assert halting_entries == [(122, 0)], f"Unexpected zf_173 halting entries: {halting_entries}"
  proof_text = (ROOT / "Cryptids/Zf173.lean").read_text(encoding="utf-8")
  equiv_text = (ROOT / "Cryptids/Zf173/Equiv.lean").read_text(encoding="utf-8")
  for decl in (
      "theorem candidate_fewer_states : candidate.states < reference.states",
      "theorem candidate_equivalent : Halts candidate ↔ Halts reference",
  ):
    assert decl in proof_text, f"Cryptids/Zf173.lean missing `{decl}`"
  for decl in (
      "theorem halts_candidate_iff_zfInconsistent :",
      "theorem not_halts_candidate : ¬ Halts candidate",
  ):
    assert decl in equiv_text, f"Cryptids/Zf173/Equiv.lean missing `{decl}`"
  tape: dict[int, int] = {}
  q = 0
  head = 0
  visited: set[int] = {0}
  boot_verified = False
  for t in range(1, steps + 1):
    tr = machine.table[q][tape.get(head, 0)]
    assert tr is not None and tr.next_state is not None, f"zf_173 halted early at step {t - 1}"
    if tr.write:
      tape[head] = 1
    else:
      tape.pop(head, None)
    head += tr.direction
    q = tr.next_state
    visited.add(q)
    if t == 7334:
      assert q == 106 and head == -8 and len(tape) == 64, (
          f"zf_173 boot mismatch at t=7334: q={q}, head={head}, ones={len(tape)}"
      )
      boot_verified = True
  if steps >= 7334:
    assert boot_verified
  return {
      "steps_simulated": steps,
      "boot_verified": boot_verified,
      "final_state": q,
      "final_head": head,
      "nonzero_cells": len(tape),
      "visited_states": len(visited),
  }


def verify_zf_157(machine: Machine, steps: int) -> dict[str, object]:
  """Verifies Cryptids/Zf157.lean theorem declarations and simulates zf_157 from blank tape."""
  assert machine.states == 157 and machine.symbols == 2
  halting_entries = [
      (q, a)
      for q, row in enumerate(machine.table)
      for a, tr in enumerate(row)
      if tr is None or tr.next_state is None
  ]
  assert halting_entries == [(100, 0)], f"Unexpected zf_157 halting entries: {halting_entries}"
  proof_text = (ROOT / "Cryptids/Zf157.lean").read_text(encoding="utf-8")
  pa_text = (ROOT / "Cryptids/Semantics/PA/Zf157.lean").read_text(encoding="utf-8")
  for decl in (
      "theorem candidate_fewer_states : candidate.states < reference.states",
      "theorem candidate_equivalent : Halts candidate ↔ Halts reference",
      "theorem halts_candidate_iff_zfInconsistent : Halts candidate ↔ ZFInconsistent",
      "theorem not_halts_candidate : ¬ Halts candidate",
  ):
    assert decl in proof_text, f"Cryptids/Zf157.lean missing `{decl}`"
  for decl in (
      "theorem paProvable_halts_zf157_iff_zfInconsistent :",
      "theorem paProvable_halts_zf157_iff_zf173 :",
  ):
    assert decl in pa_text, f"Cryptids/Semantics/PA/Zf157.lean missing `{decl}`"
  tape: dict[int, int] = {}
  q = 0
  head = 0
  visited: set[int] = {0}
  boot_verified = False
  for t in range(1, steps + 1):
    tr = machine.table[q][tape.get(head, 0)]
    assert tr is not None and tr.next_state is not None, f"zf_157 halted early at step {t - 1}"
    if tr.write:
      tape[head] = 1
    else:
      tape.pop(head, None)
    head += tr.direction
    q = tr.next_state
    visited.add(q)
    if t == 42714:
      assert q == 87 and head == -8 and len(tape) == 146, (
          f"zf_157 boot mismatch at t=42714: q={q}, head={head}, ones={len(tape)}"
      )
      boot_verified = True
  if steps >= 42714:
    assert boot_verified
  return {
      "steps_simulated": steps,
      "boot_verified": boot_verified,
      "final_state": q,
      "final_head": head,
      "nonzero_cells": len(tape),
      "visited_states": len(visited),
  }


def verify_riemann_104_simulation(
    ref_machine: Machine, cand_machine: Machine, steps: int
) -> dict[str, object]:
  """Verifies Cryptids/Riemann104.lean and simulates riemann_104 through its 9,037-step bootstrap to rhRootCfg (`state 19`) and post-boot register-machine instructions."""
  assert ref_machine.states == 120 and cand_machine.states == 104
  proof_text = (ROOT / "Cryptids/Riemann104.lean").read_text(encoding="utf-8")
  assert (
      "theorem candidate_equivalent : Halts candidate ↔ Halts reference"
      in proof_text
  )

  tape: dict[int, int] = {}
  head = 0
  state = 0
  visited = {0}
  root_dispatches = 0
  boot_verified = False
  for step in range(1, steps + 1):
    sym = tape.get(head, 0)
    tr = cand_machine.table[state][sym]
    assert tr is not None and tr.next_state is not None
    if tr.write == 0:
      tape.pop(head, None)
    else:
      tape[head] = 1
    head += tr.direction
    state = tr.next_state
    visited.add(state)
    if step == 9037:
      assert (
          state == 19 and head == -7 and len(tape) == 19
      ), f"Unexpected riemann_104 boot state at t=9037: q={state}, head={head}"
      boot_verified = True
    if step >= 9037 and state == 19:
      root_dispatches += 1

  assert boot_verified, "riemann_104 did not reach step 9037 bootstrap"
  assert (
      root_dispatches >= 1000
  ), f"Expected >=1000 post-boot root dispatches, got {root_dispatches}"
  return {
      "original_states": 120,
      "final_states": 104,
      "states_saved": 16,
      "boot_step_cand": 9037,
      "checkpoints_verified": root_dispatches,
      "visited_states_cand": len(visited),
  }


def verify_riemann_95_bootstrap(machine: Machine) -> dict[str, object]:
  """Check the exact blank initializer and its complete nonzero tape support."""
  assert machine.states == 95 and machine.symbols == 2
  halting_entries = [
      (q, a)
      for q, row in enumerate(machine.table)
      for a, transition in enumerate(row)
      if transition is None
  ]
  assert halting_entries == [(61, 1)]

  state = head = 0
  ones: set[int] = set()
  selector_one_visits = 0
  for _ in range(3634):
    symbol = int(head in ones)
    selector_one_visits += int(state == 41 and symbol == 1)
    transition = machine.table[state][symbol]
    assert transition is not None and transition.next_state is not None
    if transition.write:
      ones.add(head)
    else:
      ones.discard(head)
    head += transition.direction
    state = transition.next_state
  assert state == 15 and head == -4
  assert sorted(ones) == [-5, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]
  assert selector_one_visits == 0
  return {
      "original_states": 104,
      "final_states": 95,
      "states_saved": 9,
      "boot_step_cand": 3634,
      "boot_state": state,
      "boot_head": head,
      "nonzero_positions": sorted(ones),
      "halting_entries": halting_entries,
      "selector_one_visits": selector_one_visits,
  }


def verify_riemann_80_bootstrap(machine: Machine) -> dict[str, object]:
  """Check the exact blank-tape bootstrap and stage-5 boundary of `riemann_80`."""
  assert machine.states == 80 and machine.symbols == 2
  halting_entries = [
      (q, a)
      for q, row in enumerate(machine.table)
      for a, transition in enumerate(row)
      if transition is None
  ]
  assert halting_entries == [(70, 0)]

  state = head = 0
  ones: set[int] = set()
  for t in range(1, 25048):
    symbol = int(head in ones)
    transition = machine.table[state][symbol]
    assert transition is not None and transition.next_state is not None
    if transition.write:
      ones.add(head)
    else:
      ones.discard(head)
    head += transition.direction
    state = transition.next_state
    if t == 1769:
      assert state == 3 and head == -3
      assert sorted(ones) == [
          -46, -45, -43, -42, -41, -40, -38, -37, -36, -35, -34, -32, -30,
          -29, -28, -27, -26, -25, -23, -22, -21, -18, -17, -16, -15, -14,
          -13, -12, -11, -9, -7, -5, -3, -1, 0, 1, 2,
      ]
  assert state == 3 and head == -3 and len(ones) == 122
  return {
      "original_states": 95,
      "final_states": 80,
      "states_saved": 15,
      "boot_step_cand": 1769,
      "stage5_step_cand": 25047,
      "boot_state": state,
      "boot_head": head,
      "halting_entries": halting_entries,
  }


def verify_erdos_ternary_15_stages(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the stage layout of `Cryptids/ErdosTernary15.lean` on the blank tape.

  Whenever `erdos_ternary_15` is in state 1 (`mul2_F_sim`) on cell 0, cells 0, 1, ...
  hold the base-3 digits of `2^k` (least significant first, `0 -> 01`,
  `1 -> 10`, `2 -> 11`), cells -2, -1 hold `#` (`00`), and cells -4, -3 hold
  the number of `j <= k` such that `2^j` has no digit 2 (`00`, `01`, `10`,
  `11`).
  """
  proof_text = (ROOT / "Cryptids/ErdosTernary15.lean").read_text(encoding="utf-8")
  assert "theorem halts_erdosTernary15_iff_exists_free" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(14, 1)], f"erdos_ternary_15 halting entries: {halting}"

  pair = {(0, 1): 0, (1, 0): 1, (1, 1): 2}
  tape: dict[int, int] = {}
  head = 0
  state = 0
  stage = 0
  free = 0
  for _ in range(steps):
    if state == 1 and head == 0:
      power = 2**stage
      digits = []
      while power:
        digits.append(power % 3)
        power //= 3
      if 2 not in digits:
        free += 1
      read = []
      pos = 0
      while (tape.get(pos, 0), tape.get(pos + 1, 0)) in pair:
        read.append(pair[(tape.get(pos, 0), tape.get(pos + 1, 0))])
        pos += 2
      counter = 2 * tape.get(-4, 0) + tape.get(-3, 0)
      assert read == digits, f"erdos_ternary_15 stage {stage}: {read} != {digits}"
      assert counter == free, f"erdos_ternary_15 stage {stage}: counter {counter}"
      assert tape.get(-2, 0) == tape.get(-1, 0) == 0
      assert all(-4 <= cell < pos for cell in tape)
      stage += 1
    tr = machine.table[state][tape.get(head, 0)]
    assert tr is not None and tr.next_state is not None, "erdos_ternary_15 halted"
    if tr.write:
      tape[head] = 1
    else:
      tape.pop(head, None)
    head += tr.direction
    state = tr.next_state

  expected_free = len([k for k in (0, 2, 8) if k < stage])
  assert free == expected_free, f"Expected {expected_free} powers, got {free}"
  return {
      "steps_simulated": steps,
      "stages_verified": stage,
      "powers_without_digit_2": free,
  }


def verify_erdos_ternary_14_stages(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the division layout of `Cryptids/ErdosTernary14.lean` on the blank tape.

  Every time `erdos_ternary_14` enters state 3 (`D`), the head is on cell -1 and the
  tape is `divCfg c q r`: cells -1, 0, ... hold `q` ones, a `0` and `r` ones,
  cell -2 holds the separator `0`, and cells -3, -4, -5 hold the counter
  (`000`, `100`, `111`, nearest first). The stage for `2^n` starts with
  `q = 2^n, r = 0`; while `q % 3 != 2` and `q > 0` the next entry has
  `q // 3` ones before the `0`. The counter `c` is the number of `1 <= j < n`
  such that `2^j` has no digit 2, and the machine halts at the third.
  """
  proof_text = (ROOT / "Cryptids/ErdosTernary14.lean").read_text(encoding="utf-8")
  assert "theorem halts_erdosTernary14_iff_exists_free" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(12, 1)], f"erdos_ternary_14 halting entries: {halting}"

  counters = {0: (0, 0, 0), 1: (1, 0, 0), 2: (1, 1, 1)}

  def has_digit_2(m: int) -> bool:
    while m:
      if m % 3 == 2:
        return True
      m //= 3
    return False

  def expected_entries():
    c, n = 0, 1
    while True:
      size = 2**n
      q = size
      while True:
        yield c, n, q, size - q
        if q == 0:
          # Self-check of this model: the division finds a 2 iff 2^n has one.
          assert not has_digit_2(size), f"erdos_ternary_14 model: stage {n}"
          c += 1
          break
        if q % 3 == 2:
          assert has_digit_2(size), f"erdos_ternary_14 model: stage {n}"
          break
        q //= 3
      n += 1

  entries = expected_entries()
  ones: set[int] = set()
  head = 0
  state = 0
  entries_verified = 0
  stage = 0
  for _ in range(steps):
    tr = machine.table[state][int(head in ones)]
    assert tr is not None and tr.next_state is not None, "erdos_ternary_14 halted"
    if tr.write:
      ones.add(head)
    else:
      ones.discard(head)
    head += tr.direction
    state = tr.next_state
    if state == 3:
      c, stage, q, r = next(entries)
      expected = {-1 + i for i in range(q)} | {q + i for i in range(r)}
      expected |= {-3 - i for i, bit in enumerate(counters[c]) if bit}
      assert head == -1, f"erdos_ternary_14 stage {stage}: D entered at {head}"
      assert ones == expected, f"erdos_ternary_14 stage {stage}: tape mismatch at q={q}"
      entries_verified += 1

  # Stage 9 (after both counter steps) starts at step 208,865.
  if steps >= 210_000:
    assert stage >= 9, f"erdos_ternary_14 reached only stage {stage}"
  return {
      "steps_simulated": steps,
      "d_entries_verified": entries_verified,
      "last_stage": stage,
  }


def verify_brocard_27(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the round layout of `Cryptids/Brocard27.lean`.

  `brocard_27` starts in state 0 (`TLx`), the state that begins a test. On the blank
  tape the first 45 steps (the start, which enters `TLx` once more on a blank cell) end
  in `TLx` at the test of round 4. From then on, every time the machine enters state 0
  the head is on cell `p` with `B = n!/8 + 1` ones on cells `p, ..., p+B-1`, a `0` on
  `p-1`, the `n` cells of `N` on `p-n-1, ..., p-2`, and nothing else: `n = 4` at step 45
  and `n = 5` at step 391. Then, from a prepared tape with eight cells of `N` and
  `1 + T_8 = 37` cells of `B` in state 0 (`36 = T_8` is triangular and a multiple of
  `4`), the machine halts in state 22 (`M0`); with `2 + T_8` cells it reaches the next
  test with `9` cells of `N` and `9 * 37 + 1` cells of `B`. With `1 + T_3 = 7` cells
  (`6 = T_3` is triangular, but `6 % 4 = 2`) the gate (`M2` reading `0`) lets the machine
  go on: it reaches the next test with `9` cells of `N` and `9 * 6 + 1` cells of `B`.
  """
  proof_text = (ROOT / BROCARD_27["proof_path"]).read_text(encoding="utf-8")
  assert "theorem halts_brocard27_iff_exists_tri" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `M0` (state 22) on `0` halts.
  assert halting == [(22, 0)], f"brocard_27 halting entries: {halting}"

  def run(ones: set[int], head: int, state: int, limit: int, stop_state: int | None):
    """Runs until `stop_state` is entered (after a step), a halt, or `limit` steps."""
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      state = tr.next_state
      if state == stop_state:
        return "stop", state, head, t + 1
    return "limit", state, head, limit

  def factorial(n: int) -> int:
    f = 1
    for i in range(2, n + 1):
      f *= i
    return f

  def test_tape(head: int, n: int) -> set[int]:
    b = factorial(n) // 8 + 1
    return {head + i for i in range(b)} | {head - 2 - i for i in range(n)}

  # The start: 45 steps, no stop; it ends at the test of round 4.
  ones: set[int] = set()
  status, state, head, total = run(ones, 0, 0, 45, None)
  assert status == "limit" and state == 0, f"brocard_27 start: {status} in state {state}"
  assert ones == test_tape(head, 4), "brocard_27 start: tape is not the test of round 4"

  # Blank-tape rounds: n = 5, 6, ... as far as `steps` allows.
  n, tests = 4, 1
  while True:
    status, state, head, t = run(ones, head, state, steps - total, 0)
    total += t
    if status != "stop":
      assert status == "limit", f"brocard_27 halted at step {total}"
      break
    n += 1
    assert ones == test_tape(head, n), f"brocard_27 test n={n}: tape mismatch at step {total}"
    tests += 1
    if tests == 2:
      assert total == 391, f"brocard_27 test n=5 at step {total}"
  if steps >= 8_100:
    assert tests >= 3, f"brocard_27: only {tests} tests in {steps} steps"

  # Planted tests at a live round (eight cells of N): T_8 = 36 = 4 * 9.
  def planted(b: int):
    cells = {i for i in range(b)} | {-2 - i for i in range(8)}
    return run(cells, 0, 0, 3_000_000, 0), cells

  (status, state, _, _), _ = planted(1 + 36)
  assert (status, state) == ("halt", 22), f"brocard_27 planted square: {status} in {state}"
  (status, state, head, _), cells = planted(2 + 36)
  assert status == "stop", f"brocard_27 planted non-square: {status}"
  expected = {head + i for i in range(9 * 37 + 1)} | {head - 2 - i for i in range(9)}
  assert cells == expected, "brocard_27 planted non-square: wrong next tape"
  # A triangular value with residue 2: T_3 = 6. The gate (`M2` reading `0`) must not halt.
  (status, state, head, _), cells = planted(1 + 6)
  assert status == "stop", f"brocard_27 planted residue-2 triangular: {status} in {state}"
  expected = {head + i for i in range(9 * 6 + 1)} | {head - 2 - i for i in range(9)}
  assert cells == expected, "brocard_27 planted residue-2 triangular: wrong next tape"
  return {
      "steps_simulated": total,
      "tests_verified": tests,
      "last_n": n,
      "planted_square_halts": True,
  }


def verify_brocard_26(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the round layout, re-tests, and 51/51 edge coverage of `Cryptids/Brocard26.lean`.

  `brocard_26` starts in state 0 (`TLx`) on the blank tape and reaches `testCfg 4 4` in 70
  steps (`n = 4`, `B = 4! / 8 + 1 = 4`). Suppressed triangular rounds (`n = 4, 5, 7`, where
  `n! / 8 ≡ 2` or `3 (mod 4)`) bounce via `Bs(0) = 1L10 -> TLs -> TLx` to re-test at strictly
  larger chunk sizes before erasing the chunk block and advancing to `n + 1`; all 51 non-halting
  transitions are visited by step 1,460.
  """
  assert machine.states == 26 and machine.symbols == 2
  proof_text = (ROOT / "Cryptids/Brocard26.lean").read_text(encoding="utf-8")
  assert "theorem halts_brocard26_iff_exists_tri" in proof_text
  assert "theorem candidate_equivalent : Halts candidate ↔ Halts reference" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `M0` (state 21) on `0` halts.
  assert halting == [(21, 0)], f"brocard_26 halting entries: {halting}"

  def run(
      ones: set[int],
      head: int,
      state: int,
      limit: int,
      stop_state: int | None,
      visited_edges: set[tuple[int, int]] | None = None,
  ):
    """Runs until `stop_state` is entered (after a step), a halt, or `limit` steps."""
    for t in range(limit):
      sym = int(head in ones)
      tr = machine.table[state][sym]
      if tr is None:
        return "halt", state, head, t
      if visited_edges is not None:
        visited_edges.add((state, sym))
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      state = tr.next_state
      if state == stop_state:
        return "stop", state, head, t + 1
    return "limit", state, head, limit

  def factorial(n: int) -> int:
    f = 1
    for i in range(2, n + 1):
      f *= i
    return f

  def test_tape(head: int, n: int) -> set[int]:
    b = factorial(n) // 8 + 1
    return {head + i for i in range(b)} | {head - 2 - i for i in range(n)}

  # The start: 70 steps, no stop; it ends at the test of round 4.
  ones: set[int] = set()
  visited_edges: set[tuple[int, int]] = set()
  status, state, head, total = run(ones, 0, 0, 70, None, visited_edges)
  assert status == "limit" and state == 0, f"brocard_26 start: {status} in state {state}"
  assert ones == test_tape(head, 4), "brocard_26 start: tape is not the test of round 4"

  # Blank-tape rounds: n = 5, 6, ... as far as `steps` allows (allowing suppressed re-tests).
  n, tests, retests = 4, 1, 0
  while True:
    status, state, head, t = run(ones, head, state, steps - total, 0, visited_edges)
    total += t
    if status != "stop":
      assert status == "limit", f"brocard_26 halted at step {total}"
      break
    if ones == test_tape(head, n + 1):
      n += 1
      tests += 1
      if n == 5:
        assert total == 532, f"brocard_26 test n=5 at step {total}"
      elif n == 6:
        assert total == 8632, f"brocard_26 test n=6 at step {total}"
    else:
      # Must be a suppressed-success re-test for a known Brocard solution n in {4, 5, 7}:
      # tape is `test_tape(head, n)` plus a chunk block `1^S` separated by one zero
      # (`Bs` filled the first of the two zeros after `B`, leaving `1^b 0 1^S`).
      assert n in (4, 5, 7), f"brocard_26 unexpected re-test at n={n}, step {total}"
      base = test_tape(head, n)
      b = factorial(n) // 8 + 1
      extra = ones - base
      assert base.issubset(ones) and extra, (
          f"brocard_26 malformed re-test tape at n={n}, step {total}"
      )
      chunk_len = len(extra)
      expected_extra = {head + b + 1 + i for i in range(chunk_len)}
      assert extra == expected_extra, (
          f"brocard_26 re-test chunk layout mismatch at n={n}, step {total}"
      )
      retests += 1
  if steps >= 8_700:
    assert tests >= 3, f"brocard_26: only {tests} tests in {steps} steps"
  if steps >= 1_460:
    assert len(visited_edges) == 51, (
        f"brocard_26 visited {len(visited_edges)}/51 non-halting transitions"
    )

  # Planted tests at a live round (eight cells of N): T_8 = 36 = 4 * 9.
  def run_to_next_round(b: int):
    cells = {i for i in range(b)} | {-2 - i for i in range(8)}
    head, state, rem = 0, 0, 3_000_000
    bounces = 0
    while rem > 0:
      status, state, head, t = run(cells, head, state, rem, 0)
      rem -= t
      if status != "stop":
        return status, state, head, cells, bounces
      # Check if we are in a re-test (still 8 ones on the left of `head - 1`).
      if (head - 10) not in cells:
        bounces += 1
        continue
      return "next", state, head, cells, bounces
    return "limit", state, head, cells, bounces

  status, state, _, _, _ = run_to_next_round(1 + 36)
  assert (status, state) == ("halt", 21), f"brocard_26 planted square: {status} in {state}"
  status, state, head, cells, bounces = run_to_next_round(2 + 36)
  assert status == "next" and bounces == 0, f"brocard_26 planted non-square: {status}, {bounces}"
  expected = {head + i for i in range(9 * 37 + 1)} | {head - 2 - i for i in range(9)}
  assert cells == expected, "brocard_26 planted non-square: wrong next tape"
  # A triangular value with residue 2: T_3 = 6. The gate (`M2` reading `0`) suppresses via re-test.
  status, state, head, cells, bounces = run_to_next_round(1 + 6)
  assert status == "next" and bounces >= 1, (
      f"brocard_26 planted residue-2 triangular: {status}, bounces={bounces}"
  )
  expected = {head + i for i in range(9 * 6 + 1)} | {head - 2 - i for i in range(9)}
  assert cells == expected, "brocard_26 planted residue-2 triangular: wrong next tape"
  return {
      "steps_simulated": total,
      "boot_step": 70,
      "tests_verified": tests,
      "suppressed_retests": retests,
      "last_n": n,
      "visited_edges": len(visited_edges),
      "planted_square_halts": True,
  }


def verify_weak_collatz_75(machine: Machine, steps: int) -> dict[str, object]:
  """Verifies stage checkpoints of `weak_collatz_75` against `terras` plus planted cycle halt."""
  def terras_py(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

  tape: set[int] = set()
  head = 0
  state = 0
  exp_x, exp_c, exp_y = 3, 3, 3
  checkpoints = 0
  for step in range(steps):
    sym = 1 if head in tape else 0
    if state == 20 and sym == 1:
      ones = sorted(tape)
      runs: list[list[int]] = []
      for pos in ones:
        if not runs or pos != runs[-1][1] + 1:
          runs.append([pos, pos])
        else:
          runs[-1][1] = pos
      lengths = [b - a + 1 for a, b in runs]
      gaps = [runs[i + 1][0] - runs[i][1] - 1 for i in range(len(runs) - 1)]
      assert lengths == [exp_x, exp_c, exp_y], (
          f"weak_collatz_75 step {step}: {lengths} != {[exp_x, exp_c, exp_y]}"
      )
      assert gaps[0] == 2 and gaps[1] >= 2, f"weak_collatz_75 bad gaps {gaps}"
      assert head == runs[2][0], f"weak_collatz_75 bad head {head}"
      checkpoints += 1
      exp_y = terras_py(exp_y)
      exp_c -= 1
      if exp_c == 0:
        exp_x += 1
        exp_c = exp_x
        exp_y = exp_x
    tr = machine.table[state][sym]
    assert tr is not None, f"weak_collatz_75 unexpected halt at step {step}"
    if tr.write:
      tape.add(head)
    else:
      tape.discard(head)
    head += tr.direction
    assert tr.next_state is not None, f"weak_collatz_75 halt at step {step}"
    state = tr.next_state

  assert checkpoints >= 80, f"weak_collatz_75 too few checkpoints: {checkpoints}"

  # Planted cycle hit at stage x = 5, c = 2, y = 3 (`terras(3) = 5 == x` -> halts in state 56).
  ptape = {0, 1, 2, 3, 4, 7, 8, 11, 12, 13}
  phead, pstate = 11, 20
  halted = False
  for _ in range(10_000):
    psym = 1 if phead in ptape else 0
    ptr = machine.table[pstate][psym]
    if ptr is None:
      assert (pstate, psym) == (56, 0), f"wrong halt {(pstate, psym)}"
      halted = True
      break
    if ptr.write:
      ptape.add(phead)
    else:
      ptape.discard(phead)
    phead += ptr.direction
    assert ptr.next_state is not None
    pstate = ptr.next_state
  assert halted, "weak_collatz_75 planted cycle failed to halt"
  return {
      "steps_simulated": steps,
      "checkpoints_verified": checkpoints,
      "last_x": exp_x,
      "planted_cycle_halts": True,
  }


def verify_weak_collatz_41(machine: Machine, steps: int) -> dict[str, object]:
  """Verifies 77-step boot, stage checkpoints, transition coverage, and planted halts of `weak_collatz_41`."""
  proof_text = (ROOT / "Cryptids/WeakCollatz41.lean").read_text(encoding="utf-8")
  assert (
      "theorem halts_weakCollatz41_iff_bounded_cycle" in proof_text
      and "theorem candidate_equivalent : Halts candidate ↔ Halts reference"
      in proof_text
  )
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(25, 0)], f"weak_collatz_41 halting entries: {halting}"

  def terras_py(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

  tape: set[int] = set()
  head = 0
  state = 0
  visited: set[tuple[int, int]] = set()
  exp_x, exp_c, exp_y = 3, 3, 3
  checkpoints = 0
  boot_verified = False
  for step in range(steps):
    sym = 1 if head in tape else 0
    visited.add((state, sym))
    if step == 77:
      assert (
          state == 12
          and head == 5
          and sorted(tape) == [-3, -2, -1, 1, 2, 3, 5, 6, 7]
      ), f"weak_collatz_41 bad boot at step 77: q={state}, h={head}, tape={sorted(tape)}"
      boot_verified = True
    if state == 12 and sym == 1:
      ones = sorted(tape)
      runs: list[list[int]] = []
      for pos in ones:
        if not runs or pos != runs[-1][1] + 1:
          runs.append([pos, pos])
        else:
          runs[-1][1] = pos
      lengths = [b - a + 1 for a, b in runs]
      gaps = [runs[i + 1][0] - runs[i][1] - 1 for i in range(len(runs) - 1)]
      assert lengths == [exp_c, exp_x, exp_y], (
          f"weak_collatz_41 step {step}: {lengths} != {[exp_c, exp_x, exp_y]}"
      )
      assert gaps == [1, 1], f"weak_collatz_41 bad gaps {gaps}"
      assert head == runs[2][0], f"weak_collatz_41 bad head {head}"
      checkpoints += 1
      exp_y = terras_py(exp_y)
      exp_c -= 1
      if exp_c == 0:
        exp_x += 1
        exp_c = exp_x
        exp_y = exp_x
    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"weak_collatz_41 unexpected halt at step {step}"
    )
    if tr.write:
      tape.add(head)
    else:
      tape.discard(head)
    head += tr.direction
    state = tr.next_state

  assert boot_verified, "weak_collatz_41 did not verify step 77 bootstrap"
  assert checkpoints >= 300, f"weak_collatz_41 too few checkpoints: {checkpoints}"
  if steps >= 200_000:
    assert len(visited) == 81, (
        f"weak_collatz_41 transition coverage {len(visited)}/81"
    )

  # Planted odd (`y = 3, x = 5`) and even (`y = 10, x = 5`) cycle hits halting in `(25, 0)`.
  for x_val, c_val, y_val in ((5, 2, 3), (5, 1, 10)):
    ptape: set[int] = set()
    pos = 0
    for _ in range(c_val):
      ptape.add(pos)
      pos += 1
    pos += 1
    for _ in range(x_val):
      ptape.add(pos)
      pos += 1
    pos += 1
    phead = pos
    for _ in range(y_val):
      ptape.add(pos)
      pos += 1
    pstate = 12
    halted = False
    for _ in range(10_000):
      psym = 1 if phead in ptape else 0
      ptr = machine.table[pstate][psym]
      if ptr is None:
        assert (pstate, psym) == (25, 0), f"wrong halt {(pstate, psym)}"
        halted = True
        break
      if ptr.write:
        ptape.add(phead)
      else:
        ptape.discard(phead)
      phead += ptr.direction
      assert ptr.next_state is not None
      pstate = ptr.next_state
    assert halted, f"weak_collatz_41 planted cycle {(x_val, c_val, y_val)} failed to halt"

  return {
      "steps_simulated": steps,
      "boot_step_cand": 77,
      "checkpoints_verified": checkpoints,
      "last_x": exp_x,
      "active_transitions_visited": len(visited),
      "planted_cycle_halts": True,
  }


def verify_weak_collatz_27(machine: Machine, steps: int) -> dict[str, object]:
  """Simulates weak_collatz_27 on the blank tape and verifies 2-block checkpoints & cycle halts."""
  tape: set[int] = set()
  head = 0
  state = 0
  visited: set[tuple[int, int]] = set()
  checkpoints = 0
  boot_148_verified = False

  def expected_schedule():
    yield (1, 1)
    yield (2, 2)
    yield (2, 1)
    x = 3
    while True:
      y = x
      while True:
        yield (x, y)
        if y == 1:
          break
        z = y // 2 if y % 2 == 0 else (3 * y + 1) // 2
        if z > x:
          break
        assert z != x
        y = z
      x += 1

  sched = expected_schedule()
  exp_x, exp_y = next(sched)
  last_x = 1

  for step in range(steps):
    sym = 1 if head in tape else 0
    if state == 24 and sym == 1:
      assert len(tape) == exp_x + exp_y, (
          f"weak_collatz_27 popcount mismatch at step {step}: {len(tape)} vs"
          f" {exp_x + exp_y}"
      )
      for pos in range(head - 1 - exp_x, head - 1):
        assert pos in tape, f"weak_collatz_27 missing x cell at step {step}"
      assert (head - 1) not in tape, (
          f"weak_collatz_27 missing 0 separator at step {step}"
      )
      for pos in range(head, head + exp_y):
        assert pos in tape, f"weak_collatz_27 missing y cell at step {step}"
      if step == 148:
        assert (exp_x, exp_y) == (3, 3)
        boot_148_verified = True
      checkpoints += 1
      last_x = exp_x
      exp_x, exp_y = next(sched)

    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"weak_collatz_27 unexpectedly halted at step {step}"
    )
    visited.add((state, sym))
    if tr.write:
      tape.add(head)
    else:
      tape.discard(head)
    head += tr.direction
    state = tr.next_state

  assert boot_148_verified, "weak_collatz_27 did not verify step 148 stage (3, 3)"
  assert checkpoints >= 100, f"weak_collatz_27 too few checkpoints: {checkpoints}"
  if steps >= 1_000:
    assert len(visited) == 53, (
        f"weak_collatz_27 transition coverage {len(visited)}/53"
    )

  # Planted odd (`y = 3, x = 5`) and even (`y = 10, x = 5`) cycle hits halting in `(18, 0)`.
  for x_val, y_val in ((5, 3), (5, 10)):
    ptape: set[int] = set()
    pos = 0
    for _ in range(x_val):
      ptape.add(pos)
      pos += 1
    pos += 1
    phead = pos
    for _ in range(y_val):
      ptape.add(pos)
      pos += 1
    pstate = 24
    halted = False
    for _ in range(10_000):
      psym = 1 if phead in ptape else 0
      ptr = machine.table[pstate][psym]
      if ptr is None:
        assert (pstate, psym) == (18, 0), f"wrong halt {(pstate, psym)}"
        halted = True
        break
      if ptr.write:
        ptape.add(phead)
      else:
        ptape.discard(phead)
      phead += ptr.direction
      assert ptr.next_state is not None
      pstate = ptr.next_state
    assert halted, f"weak_collatz_27 planted cycle {(x_val, y_val)} failed to halt"

  return {
      "steps_simulated": steps,
      "boot_step_cand": 148,
      "checkpoints_verified": checkpoints,
      "last_x": last_x,
      "active_transitions_visited": len(visited),
      "planted_cycle_halts": True,
  }


def verify_weak_collatz_17(machine: Machine, steps: int) -> dict[str, object]:
  """Simulates weak_collatz_17 on the blank tape and verifies d+y=x checkpoints & cycle halts."""
  tape: set[int] = set()
  head = 0
  state = 0
  visited: set[tuple[int, int]] = set()
  checkpoints = 0
  boot_29_verified = False

  def expected_schedule():
    yield (1, 0, 1)
    yield (2, 0, 2)
    yield (2, 1, 1)
    x = 3
    while True:
      y = x
      while True:
        yield (x, x - y, y)
        if y == 1:
          break
        z = y // 2 if y % 2 == 0 else (3 * y + 1) // 2
        if z > x:
          break
        assert z != x
        y = z
      x += 1

  sched = expected_schedule()
  exp_x, exp_d, exp_y = next(sched)
  last_x = 1

  for step in range(steps):
    sym = 1 if head in tape else 0
    if state == 1 and sym == 0 and tape:
      hi = max(tape)
      if head < hi:
        left_ones = sorted(p for p in tape if p < head)
        right_ones = sorted(p for p in tape if p > head)
        if ((not left_ones or left_ones == list(range(head - len(left_ones), head)))
            and right_ones == list(range(head + 1, head + 1 + len(right_ones)))):
          assert len(tape) == exp_x, (
              f"weak_collatz_17 popcount mismatch at step {step}: {len(tape)} vs {exp_x}"
          )
          assert (len(left_ones), len(right_ones)) == (exp_d, exp_y), (
              f"weak_collatz_17 (d, y) mismatch at step {step}"
          )
          if step == 29:
            assert (exp_x, exp_d, exp_y) == (3, 0, 3)
            boot_29_verified = True
          checkpoints += 1
          last_x = exp_x
          exp_x, exp_d, exp_y = next(sched)

    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"weak_collatz_17 unexpectedly halted at step {step}"
    )
    visited.add((state, sym))
    if tr.write:
      tape.add(head)
    else:
      tape.discard(head)
    head += tr.direction
    state = tr.next_state

  assert boot_29_verified, "weak_collatz_17 did not verify step 29 stage (3, 0, 3)"
  assert checkpoints >= 150, f"weak_collatz_17 too few checkpoints: {checkpoints}"
  if steps >= 500:
    assert len(visited) == 33, (
        f"weak_collatz_17 transition coverage {len(visited)}/33"
    )

  # Planted cycle maxima `(x = 5, d = 2, y = 3)` and `(x = 8, d = 3, y = 5)` halting in `(16, 0)`.
  for x_val, y_val in ((5, 3), (8, 5)):
    d_val = x_val - y_val
    ptape = set(range(-d_val, 0)) | set(range(1, 1 + y_val))
    phead = 0
    pstate = 1
    halted = False
    for _ in range(1_000):
      psym = 1 if phead in ptape else 0
      ptr = machine.table[pstate][psym]
      if ptr is None:
        assert (pstate, psym) == (16, 0), f"wrong halt {(pstate, psym)}"
        halted = True
        break
      if ptr.write:
        ptape.add(phead)
      else:
        ptape.discard(phead)
      phead += ptr.direction
      assert ptr.next_state is not None
      pstate = ptr.next_state
    assert halted, f"weak_collatz_17 planted cycle {(x_val, y_val)} failed to halt"

  return {
      "steps_simulated": steps,
      "boot_step_cand": 29,
      "checkpoints_verified": checkpoints,
      "last_x": last_x,
      "active_transitions_visited": len(visited),
      "planted_cycle_halts": True,
  }


def verify_weak_collatz_16(machine: Machine, steps: int) -> dict[str, object]:
  """Simulates weak_collatz_16 on the blank tape and verifies even-stage d+y=x checkpoints & halts."""
  proof_text = (ROOT / "Cryptids/WeakCollatz16.lean").read_text(encoding="utf-8")
  assert (
      "theorem halts_weakCollatz16_iff_bounded_cycle" in proof_text
      and "theorem candidate_equivalent : Halts candidate ↔ Halts reference"
      in proof_text
  )
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(15, 0)], f"weak_collatz_16 halting entries: {halting}"

  tape: set[int] = set()
  head = 0
  state = 0
  visited: set[tuple[int, int]] = set()
  checkpoints = 0
  boot_9_verified = False
  boot_39_verified = False

  def expected_schedule():
    x = 2
    while True:
      y = x
      while True:
        yield (x, x - y, y)
        if y == 1:
          break
        z = y // 2 if y % 2 == 0 else (3 * y + 1) // 2
        if z > x:
          break
        assert z != x
        y = z
      x += 2

  sched = expected_schedule()
  exp_x, exp_d, exp_y = next(sched)
  last_x = 2

  for step in range(steps):
    sym = 1 if head in tape else 0
    if state == 1 and sym == 0 and tape:
      hi = max(tape)
      if head < hi:
        left_ones = sorted(p for p in tape if p < head)
        right_ones = sorted(p for p in tape if p > head)
        if ((not left_ones or left_ones == list(range(head - len(left_ones), head)))
            and right_ones == list(range(head + 1, head + 1 + len(right_ones)))):
          assert len(tape) == exp_x, (
              f"weak_collatz_16 popcount mismatch at step {step}: {len(tape)} vs {exp_x}"
          )
          assert (len(left_ones), len(right_ones)) == (exp_d, exp_y), (
              f"weak_collatz_16 (d, y) mismatch at step {step}"
          )
          if step == 9:
            assert (exp_x, exp_d, exp_y) == (2, 0, 2)
            boot_9_verified = True
          if step == 39:
            assert (exp_x, exp_d, exp_y) == (4, 0, 4)
            boot_39_verified = True
          checkpoints += 1
          last_x = exp_x
          exp_x, exp_d, exp_y = next(sched)

    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"weak_collatz_16 unexpectedly halted at step {step}"
    )
    visited.add((state, sym))
    if tr.write:
      tape.add(head)
    else:
      tape.discard(head)
    head += tr.direction
    state = tr.next_state

  assert boot_9_verified and boot_39_verified, (
      "weak_collatz_16 did not verify step 9 (2,0,2) and step 39 (4,0,4)"
  )
  assert checkpoints >= 100, f"weak_collatz_16 too few checkpoints: {checkpoints}"
  if steps >= 2_000:
    assert len(visited) == 31, (
        f"weak_collatz_16 transition coverage {len(visited)}/31"
    )

  # Planted cycle maxima `(x = 6, ...)` / `(x = 8, d = 3, y = 5)` and `(x = 14, d = 5, y = 9)`.
  for x_val, y_val in ((8, 5), (14, 9)):
    d_val = x_val - y_val
    ptape = set(range(-d_val, 0)) | set(range(1, 1 + y_val))
    phead = 0
    pstate = 1
    halted = False
    for _ in range(1_000):
      psym = 1 if phead in ptape else 0
      ptr = machine.table[pstate][psym]
      if ptr is None:
        assert (pstate, psym) == (15, 0), f"wrong halt {(pstate, psym)}"
        halted = True
        break
      if ptr.write:
        ptape.add(phead)
      else:
        ptape.discard(phead)
      phead += ptr.direction
      assert ptr.next_state is not None
      pstate = ptr.next_state
    assert halted, f"weak_collatz_16 planted cycle {(x_val, y_val)} failed to halt"

  return {
      "steps_simulated": steps,
      "boot_step_cand": 39,
      "checkpoints_verified": checkpoints,
      "last_x": last_x,
      "active_transitions_visited": len(visited),
      "planted_cycle_halts": True,
  }


def verify_weak_collatz_15(machine: Machine, steps: int) -> dict[str, object]:
  """Simulates weak_collatz_15 on the blank tape and verifies even-stage d+n=x-1 checkpoints & halts."""
  proof_text = (ROOT / "Cryptids/WeakCollatz15.lean").read_text(encoding="utf-8")
  assert (
      "theorem halts_weakCollatz15_iff_bounded_cycle" in proof_text
      and "theorem candidate_equivalent : Halts candidate ↔ Halts reference"
      in proof_text
  )
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(14, 0)], f"weak_collatz_15 halting entries: {halting}"

  tape: set[int] = set()
  head = 0
  state = 0
  visited: set[tuple[int, int]] = set()
  checkpoints = 0
  boot_6_verified = False
  boot_35_verified = False

  def expected_schedule():
    x = 4
    while True:
      yield ("stage", x, 0, x - 1)
      y = x // 2
      while True:
        yield ("round", x, x - y, y - 1)
        if y == 2:
          break
        z = y // 2 if y % 2 == 0 else (3 * y + 1) // 2
        if z > x:
          break
        assert z != x
        y = z
      x += 2

  sched = expected_schedule()
  exp_kind, exp_x, exp_d, exp_n = next(sched)
  last_x = 4

  for step in range(steps):
    sym = 1 if head in tape else 0
    if state == 3 and sym == 1 and tape and head == min(tape):
      ones_sorted = sorted(tape)
      if ones_sorted == list(range(head, head + len(ones_sorted))):
        assert exp_kind == "stage", (
            f"weak_collatz_15 unexpected stageCfg at step {step}: expected {(exp_kind, exp_x, exp_d, exp_n)}"
        )
        assert len(tape) == exp_x - 1, (
            f"weak_collatz_15 stage popcount mismatch at step {step}: {len(tape)} vs {exp_x - 1}"
        )
        if step == 6:
          assert exp_x == 4
          boot_6_verified = True
        if step == 35:
          assert exp_x == 6
          boot_35_verified = True
        checkpoints += 1
        last_x = exp_x
        exp_kind, exp_x, exp_d, exp_n = next(sched)
    elif state == 5 and sym == 1 and tape and head == max(tape):
      assert exp_kind == "round", (
          f"weak_collatz_15 unexpected roundCfg at step {step}: expected {(exp_kind, exp_x, exp_d, exp_n)}"
      )
      lo = min(tape)
      gaps = [p for p in range(lo, head + 1) if p not in tape]
      assert len(gaps) == 1, f"weak_collatz_15 roundCfg gap count {len(gaps)} at step {step}"
      sep = gaps[0]
      d_val = sep - lo
      n_val = head - sep
      assert (d_val, n_val) == (exp_d, exp_n), (
          f"weak_collatz_15 (d, n) mismatch at step {step}: {(d_val, n_val)} vs {(exp_d, exp_n)}"
      )
      checkpoints += 1
      last_x = exp_x
      exp_kind, exp_x, exp_d, exp_n = next(sched)

    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"weak_collatz_15 unexpectedly halted at step {step}"
    )
    visited.add((state, sym))
    if tr.write:
      tape.add(head)
    else:
      tape.discard(head)
    head += tr.direction
    state = tr.next_state

  assert boot_6_verified and boot_35_verified, (
      "weak_collatz_15 did not verify step 6 (stageCfg 4) and step 35 (stageCfg 6)"
  )
  assert checkpoints >= 200, f"weak_collatz_15 too few checkpoints: {checkpoints}"
  if steps >= 100:
    assert len(visited) == 29, (
        f"weak_collatz_15 transition coverage {len(visited)}/29"
    )

  # Planted cycle maxima: (x=8, y=5), (x=14, y=9), (x=20, y=13) starting at roundCfg (x-y) (y-1).
  for x_val, y_val in ((8, 5), (14, 9), (20, 13)):
    d_val = x_val - y_val
    n_val = y_val - 1
    ptape = set(range(-d_val - 1, -1)) | set(range(0, n_val))
    phead = n_val - 1
    pstate = 5
    halted = False
    for _ in range(2_000):
      psym = 1 if phead in ptape else 0
      ptr = machine.table[pstate][psym]
      if ptr is None:
        assert (pstate, psym) == (14, 0), f"wrong halt {(pstate, psym)}"
        halted = True
        break
      if ptr.write:
        ptape.add(phead)
      else:
        ptape.discard(phead)
      phead += ptr.direction
      assert ptr.next_state is not None
      pstate = ptr.next_state
    assert halted, f"weak_collatz_15 planted cycle {(x_val, y_val)} failed to halt"

  return {
      "steps_simulated": steps,
      "boot_step_cand": 6,
      "checkpoints_verified": checkpoints,
      "last_x": last_x,
      "active_transitions_visited": len(visited),
      "planted_cycle_halts": True,
  }


def verify_brocard_23(machine: Machine, steps: int) -> dict[str, object]:
  return verify_brocard_rounds(machine, steps, BROCARD_23, (12, 29, 50, 456, 9_350))


def verify_brocard_22(machine: Machine, steps: int) -> dict[str, object]:
  return verify_brocard_rounds(machine, steps, BROCARD_22, (14, 33, 56, 492, 9_544))


def verify_brocard_rounds(
    machine: Machine,
    steps: int,
    spec: dict,
    checkpoints: tuple[int, int, int, int, int],
) -> dict[str, object]:
  """Checks the factor blocks and triangular counter shared by brocard_23 and brocard_22.

  On the third entry from L3 (19) to Ea (3) the tape has N = 3, B = 2, C = 1
  and counter (0, 2). At each subsequent round end the head is on the first
  cell of B, N = m, B = m!/8, C = m * B, and the counter records (m+1)!/8
  pushes. The first five entry times depend on the machine.
  """
  machine_id = spec["id"]
  proof_text = (ROOT / spec["proof_path"]).read_text(encoding="utf-8")
  assert f"theorem halts_{spec['lean_def']}_iff_exists_tri" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `E3` (state 5) on `0` halts.
  assert halting == [(5, 0)], f"{machine_id} halting entries: {halting}"

  def run(ones: set[int], head: int, state: int, limit: int):
    """Runs until `Ea` is entered from `L3`, a halt, or `limit` steps."""
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      prev, state = state, tr.next_state
      if prev == 19 and state == 3:
        return "stop", state, head, t + 1
    return "limit", state, head, limit

  def push(uv: tuple[int, int]) -> tuple[int, int]:
    u, v = uv
    return (u - 1, v + 1) if u >= 1 else (v, 1)

  def s_of(c: int) -> tuple[int, int]:
    uv = (0, 0)
    for _ in range(c):
      uv = push(uv)
    return uv

  def factorial(n: int) -> int:
    f = 1
    for i in range(2, n + 1):
      f *= i
    return f

  def round_tape(p: int, n: int, b: int, c: int, u: int, v: int) -> set[int]:
    cells = {p - 2 - i for i in range(n)} | {p + i for i in range(b)}
    q = p + b + 1
    cells |= {q + i for i in range(c)}
    q += c + 1
    cells |= {q + i for i in range(u)}
    q += u + 1
    cells |= {q + i for i in range(v)}
    return cells

  # The first two entries build N. The third is the first complete round end.
  ones: set[int] = set()
  state, head, total = 0, 0, 0
  for expected_step in checkpoints[:3]:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    assert status == "stop" and total == expected_step, (
        f"{machine_id} start: {status} at step {total}, expected {expected_step}"
    )
  assert ones == round_tape(head, 3, 2, 1, 0, 2), f"{machine_id} start: wrong first round end"

  # Blank-tape rounds: stage m = 4, 5, ... as far as `steps` allows.
  m, rounds = 3, 1
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if status != "stop":
      assert status == "limit", f"{machine_id} halted at step {total}"
      break
    m += 1
    b = factorial(m) // 8
    u, v = s_of(factorial(m + 1) // 8)
    assert ones == round_tape(head, m, b, m * b, u, v), (
        f"{machine_id} stage m={m}: tape mismatch at step {total}"
    )
    rounds += 1
    if m in (4, 5):
      assert total == checkpoints[m - 1], f"{machine_id} stage m={m} at step {total}"
  if steps >= checkpoints[-1]:
    assert rounds >= 3, f"{machine_id}: only {rounds} round ends in {steps} steps"

  # Prepared round ends with three cells of `N`.
  def planted(b: int, c: int):
    u, v = s_of(b + c)
    cells = round_tape(0, 3, b, c, u, v)
    return run(cells, 0, 3, 3_000_000), cells

  # T_4 = 10 with a template of 4 cells: halts in `E3`.
  (status, state, _, _), _ = planted(4, 6)
  assert (status, state) == ("halt", 5), f"{machine_id} planted triangle: {status} in {state}"
  # 9 is not triangular: next round end, N = 4, B = 9, C = 36.
  (status, _, head, _), cells = planted(4, 5)
  assert status == "stop", f"{machine_id} planted non-triangle: {status}"
  u, v = s_of(45)
  assert cells == round_tape(head, 4, 9, 36, u, v), f"{machine_id} planted non-triangle: wrong tape"
  # T_4 = 10 with a template of 6 cells (residue 2) and T_3 = 6 with 3 cells (residue 3):
  # no test, next round end.
  for b, c in ((6, 4), (3, 3)):
    (status, state, head, _), cells = planted(b, c)
    assert status == "stop", f"{machine_id} planted residue {b % 4}: {status} in {state}"
    u, v = s_of(5 * (b + c))
    assert cells == round_tape(head, 4, b + c, 4 * (b + c), u, v), (
        f"{machine_id} planted residue {b % 4}: wrong tape"
    )
  return {
      "steps_simulated": total,
      "rounds_verified": rounds,
      "last_stage": m,
      "planted_triangle_halts": True,
  }


def verify_legendre_21(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the interval layout of `Cryptids/Legendre21.lean`.

  State numbers are those of `machine.txt`: `11` is `q16` and `20` is `X`. A test event is
  `q16` reading `0`. At a test event with the head on cell `p` the tape holds a block of
  `t` ones on `p+1, ..., p+t` (the number under test), a `0` on `p+t+1` (the separator),
  the flag `f` on `p+t+2`, and the walker area from `p+t+3` on: `h` ones, a hole, `r` ones;
  nothing else. On the blank tape the events follow the model of the Lean proof: `t < 2`
  goes to `t + 1`; the first prime of an interval (`f = 0`) is tested again with `f = 1`
  and `r + 1`; otherwise the hole moves one cell left (`h - 1`, `r + 1`) and `t` grows by
  one, and with `h = 0` and `f = 1` the next interval starts with `f = 0`, `h = r + 1`,
  `r = 0`. The first events are at steps 14 (`t = 0`) and 17 (`t = 1`), both with the
  walker area `1 0 1`. Then, from a prepared event tape with `t = 8`, `f = 0`, `h = 0`,
  `r = 4` (the end of an interval in which no prime was seen), the machine halts in state
  `20` (`X`); with `f = 1`, `r = 5` (the tape the blank-tape run has at `8`) it reaches
  the test of `9` with the flag clear and six ones in the walker area.
  """
  proof_text = (ROOT / LEGENDRE_21["proof_path"]).read_text(encoding="utf-8")
  assert "theorem halts_legendre21_iff" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `X` (state 20) on `0` halts.
  assert halting == [(20, 0)], f"legendre_21 halting entries: {halting}"
  q16 = 11

  def is_prime(x: int) -> bool:
    return x >= 2 and all(x % d for d in range(2, int(x**0.5) + 1))

  def layout(p: int, t: int, f: int, h: int, r: int) -> set[int]:
    a = p + t + 3
    cells = {p + 1 + i for i in range(t)}
    cells |= {a + i for i in range(h)} | {a + h + 1 + i for i in range(r)}
    if f:
      cells.add(p + t + 2)
    return cells

  def advance(t: int, f: int, h: int, r: int):
    """The next test event by the model, or `None` for a halt."""
    if t < 2:
      return (t + 1, f, h, r)
    if is_prime(t) and f == 0:
      return (t, 1, h, r + 1)
    if h > 0:
      return (t + 1, f, h - 1, r + 1)
    if f == 1:
      return (t + 1, 0, r + 1, 0)
    return None

  def run(ones: set[int], head: int, state: int, limit: int):
    """Runs until the next test event (after a step), a halt, or `limit` steps."""
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      state = tr.next_state
      if state == q16 and head not in ones:
        return "event", state, head, t + 1
    return "limit", state, head, limit

  # Blank tape: every test event as far as `steps` allows.
  ones: set[int] = set()
  head, state, total, events = 0, 0, 0, 0
  model = (0, 0, 1, 1)
  last = 0
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if model is None:
      # The model says the interval had no prime: the machine must halt, not go on.
      assert status != "event", "legendre_21: the model halts, the machine goes on"
      break
    if status != "event":
      assert status == "limit", f"legendre_21 halted at step {total}"
      break
    assert ones == layout(head, *model), (
        f"legendre_21 test event {events} (number {model[0]}): tape mismatch"
        f" at step {total}"
    )
    if events < 2:
      assert total == (14, 17)[events], f"legendre_21 event {events} at step {total}"
    last = model[0]
    events += 1
    model = advance(*model)
  if steps >= 250_000:
    assert events >= 40, f"legendre_21: only {events} test events in {steps} steps"

  # Planted: the end of interval 2 (the number 8) with and without a prime seen.
  cells = layout(0, 8, 0, 0, 4)
  status, state, _, _ = run(cells, 0, q16, 100_000)
  assert (status, state) == ("halt", 20), f"legendre_21 planted gap: {status} in {state}"
  cells = layout(0, 8, 1, 0, 5)
  status, state, head, _ = run(cells, 0, q16, 100_000)
  assert status == "event", f"legendre_21 planted interval end: {status}"
  assert cells == layout(head, 9, 0, 6, 0), "legendre_21 planted interval end: wrong tape"
  return {
      "steps_simulated": total,
      "events_verified": events,
      "last_number": last,
      "planted_gap_halts": True,
  }


def verify_kurepa_19(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the round layout of `Cryptids/Kurepa19.lean`.

  State numbers are those of `machine.txt`: `1` is `S1`, `17` is `K` and `18` is `LNf`. A
  round start is `S1` entered from `LNf`. On the blank tape the first round start is at
  step 15, and at the round start number `S - 1` (`S = 2, 3, ...`) the tape holds exactly
  three blocks of ones with single zeros between them: `N` with `S` cells, `A` with
  `!S/2 + S - 1` cells and `T` with `S!/2` cells, where `!S = 0! + ... + (S-1)!`; the head
  is on a cell of `N` or on the zero after it. Then, from prepared round starts with
  `S = 5` and `T` of `3` cells (head on the first cell of `N`):
  - `A` of `9` cells (`5` divides `9 + 1`): the machine halts in state `17` (`K`);
  - `A` of `10` cells: it reaches the next round start with the blocks `6`, `14 = 10 + 1 + 3`
    and `18 = 6 * 3`.
  """
  proof_text = (ROOT / str(KUREPA_19["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_kurepa19_iff " in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `K` (state 17) on `0` halts.
  assert halting == [(17, 0)], f"kurepa_19 halting entries: {halting}"

  def run(ones: set[int], head: int, state: int, limit: int):
    """Runs until the next round start (after a step), a halt, or `limit` steps."""
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      previous, state = state, tr.next_state
      if state == 1 and previous == 18:
        return "stop", state, head, t + 1
    return "limit", state, head, limit

  def layout(first: int, s: int, a: int, t: int) -> set[int]:
    cells = {first + i for i in range(s)}
    cells |= {first + s + 1 + i for i in range(a)}
    cells |= {first + s + a + 2 + i for i in range(t)}
    return cells

  def factorial(n: int) -> int:
    f = 1
    for i in range(2, n + 1):
      f *= i
    return f

  def left_factorial(n: int) -> int:
    return sum(factorial(k) for k in range(n))

  # Blank-tape rounds: S = 2, 3, ... as far as `steps` allows.
  ones: set[int] = set()
  head, state, total, s = 0, 0, 0, 1
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if status != "stop":
      assert status == "limit", f"kurepa_19 halted at step {total}"
      break
    s += 1
    first = min(ones)
    expected = layout(first, s, left_factorial(s) // 2 + s - 1, factorial(s) // 2)
    assert ones == expected, f"kurepa_19 round start S={s}: tape mismatch at step {total}"
    assert first <= head <= first + s, f"kurepa_19 round start S={s}: head outside N"
    if s == 2:
      assert total == 15, f"kurepa_19 first round start at step {total}"
  if steps >= 6_000:
    assert s >= 5, f"kurepa_19: only {s - 1} round starts in {steps} steps"

  # Planted rounds with S = 5: 5 divides 9 + 1, and does not divide 10 + 1.
  cells = layout(0, 5, 9, 3)
  status, state, _, _ = run(cells, 0, 1, 100_000)
  assert (status, state) == ("halt", 17), f"kurepa_19 planted divisor: {status} in {state}"
  cells = layout(0, 5, 10, 3)
  status, state, head, _ = run(cells, 0, 1, 100_000)
  assert status == "stop", f"kurepa_19 planted non-divisor: {status}"
  assert cells == layout(min(cells), 6, 14, 18), "kurepa_19 planted non-divisor: wrong next tape"
  return {
      "steps_simulated": total,
      "rounds_verified": s - 1,
      "last_s": s,
      "planted_divisor_halts": True,
  }


def verify_kurepa_18(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the round layout of `Cryptids/Kurepa18.lean`.

  State numbers are those of `machine.txt`: `0` is `S1`, `15` is `K` and `16` is `LNf`. A
  round start is `S1` entered from `LNf`. On the blank tape the first round start is at
  step 35, and at the round start number `S - 1` (`S = 2, 3, ...`) the tape holds exactly
  three blocks of ones with single zeros between them: `N` with `S` cells, `A` with
  `!S/2 + S - 1` cells and `T` with `S!/2` cells, where `!S = 0! + ... + (S-1)!`; the head
  is on a cell of `N` or on the zero after it. Then, from prepared round starts with
  `S = 5` and `T` of `3` cells (head on the first cell of `N`):
  - `A` of `9` cells (`5` divides `9 + 1`): the machine halts in state `15` (`K`);
  - `A` of `10` cells: it reaches the next round start with the blocks `6`, `14 = 10 + 1 + 3`
    and `18 = 6 * 3`.
  """
  proof_text = (ROOT / str(KUREPA_18["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_kurepa18_iff " in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `K` (state 15) on `0` halts.
  assert halting == [(15, 0)], f"kurepa_18 halting entries: {halting}"

  def run(ones: set[int], head: int, state: int, limit: int):
    """Runs until the next round start (after a step), a halt, or `limit` steps."""
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      previous, state = state, tr.next_state
      if state == 0 and previous == 16:
        return "stop", state, head, t + 1
    return "limit", state, head, limit

  def layout(first: int, s: int, a: int, t: int) -> set[int]:
    cells = {first + i for i in range(s)}
    cells |= {first + s + 1 + i for i in range(a)}
    cells |= {first + s + a + 2 + i for i in range(t)}
    return cells

  def factorial(n: int) -> int:
    f = 1
    for i in range(2, n + 1):
      f *= i
    return f

  def left_factorial(n: int) -> int:
    return sum(factorial(k) for k in range(n))

  # Blank-tape rounds: S = 2, 3, ... as far as `steps` allows.
  ones: set[int] = set()
  head, state, total, s = 0, 0, 0, 1
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if status != "stop":
      assert status == "limit", f"kurepa_18 halted at step {total}"
      break
    s += 1
    first = min(ones)
    expected = layout(first, s, left_factorial(s) // 2 + s - 1, factorial(s) // 2)
    assert ones == expected, f"kurepa_18 round start S={s}: tape mismatch at step {total}"
    assert first <= head <= first + s, f"kurepa_18 round start S={s}: head outside N"
    if s == 2:
      assert total == 35, f"kurepa_18 first round start at step {total}"
  if steps >= 6_000:
    assert s >= 5, f"kurepa_18: only {s - 1} round starts in {steps} steps"

  # Planted rounds with S = 5: 5 divides 9 + 1, and does not divide 10 + 1.
  cells = layout(0, 5, 9, 3)
  status, state, _, _ = run(cells, 0, 0, 100_000)
  assert (status, state) == ("halt", 15), f"kurepa_18 planted divisor: {status} in {state}"
  cells = layout(0, 5, 10, 3)
  status, state, head, _ = run(cells, 0, 0, 100_000)
  assert status == "stop", f"kurepa_18 planted non-divisor: {status}"
  assert cells == layout(min(cells), 6, 14, 18), "kurepa_18 planted non-divisor: wrong next tape"
  return {
      "steps_simulated": total,
      "rounds_verified": s - 1,
      "last_s": s,
      "planted_divisor_halts": True,
  }


def verify_oppermann_22(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the block layout of `Cryptids/Oppermann22.lean`.

  State numbers are those of `machine.txt`: `1` is `q16` and `21` is `X`. A test event is
  `q16` reading `0`. At a test event with the head on cell `p` the tape holds a block of
  `t` ones on `p+1, ..., p+t` (the number under test), a `0` on `p+t+1` (the separator),
  the flag `f` on `p+t+2`, and the walker area from `p+t+3` on: `h` ones, a hole, `r` ones;
  nothing else. On the blank tape the events follow the model of the Lean proof: `t < 2`
  goes to `t + 1`; a prime sets the flag; then the hole moves two cells left (`h - 2`,
  `r + 2`) and `t` grows by one. With the flag set and `h < 2` the next block starts with
  `f = 0`, the area full (`r + h + 1` ones) and `r = 0`. With the flag clear and `h = 1`
  the hole moves to cell `0`; with the flag clear and `h = 0` the machine halts. The first
  events are at steps 9 (`t = 0`) and 12 (`t = 1`), both with the walker area `0 1 1`.
  Then, from prepared event tapes:
  - `t = 15`, `f = 0`, `h = 0`, `r = 6` (the last number of the block `12, ..., 15` with no
    prime seen): the machine halts in state `21` (`X`);
  - `t = 55`, `f = 0`, `h = 1`, `r = 12` (the last number of the block `49, ..., 55` with no
    prime seen): the hole moves to cell `0`, the machine reaches the test of `56`, and
    halts in `X` after it;
  - `t = 15`, `f = 1`, `h = 0`, `r = 6` (the tape the blank-tape run has at `15`): it
    reaches the test of `16` with the flag clear and seven ones in the walker area.
  """
  proof_text = (ROOT / str(OPPERMANN_22["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_oppermann22_iff" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `X` (state 21) on `0` halts.
  assert halting == [(21, 0)], f"oppermann_22 halting entries: {halting}"
  q16 = 1

  def is_prime(x: int) -> bool:
    return x >= 2 and all(x % d for d in range(2, int(x**0.5) + 1))

  def layout(p: int, t: int, f: int, h: int, r: int) -> set[int]:
    a = p + t + 3
    cells = {p + 1 + i for i in range(t)}
    cells |= {a + i for i in range(h)} | {a + h + 1 + i for i in range(r)}
    if f:
      cells.add(p + t + 2)
    return cells

  def advance(t: int, f: int, h: int, r: int):
    """The next test event by the model, or `None` for a halt."""
    if t < 2:
      return (t + 1, f, h, r)
    if is_prime(t):
      f = 1
    if h >= 2:
      return (t + 1, f, h - 2, r + 2)
    if f == 1:
      return (t + 1, 0, r + h + 1, 0)
    if h == 1:
      return (t + 1, 0, 0, r + 1)
    return None

  def run(ones: set[int], head: int, state: int, limit: int):
    """Runs until the next test event (after a step), a halt, or `limit` steps."""
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      state = tr.next_state
      if state == q16 and head not in ones:
        return "event", state, head, t + 1
    return "limit", state, head, limit

  # Blank tape: every test event as far as `steps` allows.
  ones: set[int] = set()
  head, state, total, events = 0, 0, 0, 0
  model = (0, 0, 0, 2)
  last = 0
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if model is None:
      # The model says a block had no prime: the machine must halt, not go on.
      assert status != "event", "oppermann_22: the model halts, the machine goes on"
      break
    if status != "event":
      assert status == "limit", f"oppermann_22 halted at step {total}"
      break
    assert ones == layout(head, *model), (
        f"oppermann_22 test event {events} (number {model[0]}): tape mismatch"
        f" at step {total}"
    )
    if events < 2:
      assert total == (9, 12)[events], f"oppermann_22 event {events} at step {total}"
    last = model[0]
    events += 1
    model = advance(*model)
  if steps >= 250_000:
    assert events >= 40, f"oppermann_22: only {events} test events in {steps} steps"

  # Planted: the end of a block with and without a prime seen.
  cells = layout(0, 15, 0, 0, 6)
  status, state, _, _ = run(cells, 0, q16, 100_000)
  assert (status, state) == ("halt", 21), f"oppermann_22 planted gap: {status} in {state}"
  cells = layout(0, 55, 0, 1, 12)
  status, state, head, _ = run(cells, 0, q16, 100_000)
  assert status == "event", f"oppermann_22 planted late gap: {status}"
  assert cells == layout(head, 56, 0, 0, 13), "oppermann_22 planted late gap: wrong tape"
  status, state, _, _ = run(cells, head, q16, 100_000)
  assert (status, state) == ("halt", 21), f"oppermann_22 planted late gap: {status} in {state}"
  cells = layout(0, 15, 1, 0, 6)
  status, state, head, _ = run(cells, 0, q16, 100_000)
  assert status == "event", f"oppermann_22 planted block end: {status}"
  assert cells == layout(head, 16, 0, 7, 0), "oppermann_22 planted block end: wrong tape"
  return {
      "steps_simulated": total,
      "events_verified": events,
      "last_number": last,
      "planted_gap_halts": True,
  }


def _core12_event_layout(p: int, t: int, f: int, h: int, r: int) -> set[int]:
  """The ones of `ev t f h r` (`Cryptids/Legendre20.lean`, `Cryptids/Oppermann21.lean`).

  The head is on cell `p`, the last `1` of a block of `t` ones on `p-t+1, ..., p` (the
  number under test); a `0` on `p+1` (the separator), the flag `f` on `p+2`, and the walker
  area from `p+3` on: `h` ones, a hole, `r` ones; nothing else.
  """
  a = p + 3
  cells = {p - i for i in range(t)}
  cells |= {a + i for i in range(h)} | {a + h + 1 + i for i in range(r)}
  if f:
    cells.add(p + 2)
  return cells


def _core12_run(
    machine: Machine,
    d_state: int,
    k_state: int,
    ones: set[int],
    head: int,
    state: int,
    limit: int,
    stop: bool = True,
    used: set[tuple[int, int]] | None = None,
):
  """Runs until the next test event (after a step), a halt, or `limit` steps.

  A test event is `D` reading `1` and not entered from `K`. `D` is entered from `K` inside
  the core (`K : 1 -> 1 R D`), from `Z1` at the end of a pass, and from `D` itself
  (`D : 0 -> 0 L D`, when `Z1` hands over on the separator); the core never makes `D` read
  `0`. With `used`, every transition applied is recorded there as `(state, symbol)`.
  """
  for t in range(limit):
    symbol = int(head in ones)
    tr = machine.table[state][symbol]
    if tr is None:
      return "halt", state, head, t
    if used is not None:
      used.add((state, symbol))
    if tr.write:
      ones.add(head)
    else:
      ones.discard(head)
    head += tr.direction
    previous, state = state, tr.next_state
    if stop and state == d_state and previous != k_state and head in ones:
      return "event", state, head, t + 1
  return "limit", state, head, limit


def verify_legendre_20(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the interval layout of `Cryptids/Legendre20.lean`.

  State numbers are those of `machine.txt`: `1` is `D`, `9` is `K`, `18` is `Z1` and `19`
  is `X`. After 103 steps from the blank tape the machine is at the test event of `4` with
  the flag clear and a solid walker area of 4 cells (`start_ev`; the numbers 1, 2, 3 are
  tested during the start). From there every test event is checked against the event
  lemmas: the first prime of an interval (`f = 0`) is tested again with `f = 1` and
  `r + 1`; otherwise the hole moves one cell left (`h - 1`, `r + 1`) and `t` grows by one,
  and with `h = 0` and `f = 1` the next interval starts with `f = 0`, `h = r + 1`, `r = 0`.
  Then, from a prepared event tape with `t = 8`, `f = 0`, `h = 0`, `r = 4` (the end of an
  interval in which no prime was seen), the machine halts in state `19` (`X`); with
  `f = 1`, `r = 5` (the tape the blank-tape run has at `8`) it reaches the test of `9` with
  the flag clear and six ones in the walker area. With the default `steps`, the blank-tape
  run must also use every defined transition.
  """
  proof_text = (ROOT / str(LEGENDRE_20["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_iff_no_prime" in proof_text
  assert "theorem start_ev : nSteps legendre20 103 init = some (ev 4 0 4 0)" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `X` (state 19) on `0` halts.
  assert halting == [(19, 0)], f"legendre_20 halting entries: {halting}"
  d_state, k_state = 1, 9
  into_d = sorted(
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is not None and tr.next_state == d_state
  )
  # `D` is entered from `D` on `0`, `K` on `1` and `Z1` on `0` only.
  assert into_d == [(1, 0), (9, 1), (18, 0)], f"legendre_20 entries into D: {into_d}"
  layout = _core12_event_layout

  def run(
      ones: set[int],
      head: int,
      state: int,
      limit: int,
      stop: bool = True,
      used: set[tuple[int, int]] | None = None,
  ):
    return _core12_run(machine, d_state, k_state, ones, head, state, limit, stop, used)

  def is_prime(x: int) -> bool:
    return x >= 2 and all(x % d for d in range(2, int(x**0.5) + 1))

  def advance(t: int, f: int, h: int, r: int):
    """The next test event by the model, or `None` for a halt (`t >= 2`)."""
    if is_prime(t) and f == 0:
      return (t, 1, h, r + 1)
    if h > 0:
      return (t + 1, f, h - 1, r + 1)
    if f == 1:
      return (t + 1, 0, r + 1, 0)
    return None

  # The start, then every test event as far as `steps` allows.
  ones: set[int] = set()
  used: set[tuple[int, int]] = set()
  status, state, head, total = run(ones, 0, 0, 103, stop=False, used=used)
  assert (status, state) == ("limit", d_state), f"legendre_20 start: {status} in {state}"
  model = (4, 0, 4, 0)
  events, last = 0, 0
  while True:
    if events:
      status, state, head, t = run(ones, head, state, steps - total, used=used)
      total += t
    else:
      status = "event"
    if model is None:
      # The model says the interval had no prime: the machine must halt, not go on.
      assert status != "event", "legendre_20: the model halts, the machine goes on"
      break
    if status != "event":
      assert status == "limit", f"legendre_20 halted at step {total}"
      break
    assert ones == layout(head, *model), (
        f"legendre_20 test event {events} (number {model[0]}): tape mismatch"
        f" at step {total}"
    )
    last = model[0]
    events += 1
    model = advance(*model)
  defined = {
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is not None
  }
  if steps >= 250_000:
    assert events >= 40, f"legendre_20: only {events} test events in {steps} steps"
    # The blank-tape run uses every defined transition.
    assert used == defined, (
        f"legendre_20: transitions not used on the blank tape: {sorted(defined - used)}"
    )

  # Planted: the end of interval 2 (the number 8) with and without a prime seen.
  cells = layout(0, 8, 0, 0, 4)
  status, state, _, _ = run(cells, 0, d_state, 100_000)
  assert (status, state) == ("halt", 19), f"legendre_20 planted gap: {status} in {state}"
  cells = layout(0, 8, 1, 0, 5)
  status, state, head, _ = run(cells, 0, d_state, 100_000)
  assert status == "event", f"legendre_20 planted interval end: {status}"
  assert cells == layout(head, 9, 0, 6, 0), "legendre_20 planted interval end: wrong tape"
  return {
      "steps_simulated": total,
      "events_verified": events,
      "last_number": last,
      "planted_gap_halts": True,
      "transitions_used": len(used),
      "transitions_defined": len(defined),
  }


def verify_oppermann_21(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the block layout of `Cryptids/Oppermann21.lean`.

  State numbers are those of `machine.txt`: `0` is `K`, `1` is `D`, `19` is `Z1` and `20`
  is `X`. After 31 steps from the blank tape the machine is at the test event of `2` with
  the flag clear and a solid walker area of 2 cells (`start_ev`). From there every test
  event is checked against the event lemmas: a prime sets the flag; then the hole moves
  two cells left (`h - 2`, `r + 2`) and `t` grows by one. With the flag set and `h < 2` the
  next block starts with `f = 0`, the area full (`r + h + 1` ones) and `r = 0`. With the
  flag clear and `h = 1` the hole moves to cell `0`; with the flag clear and `h = 0` the
  machine halts. Then, from prepared event tapes:
  - `t = 15`, `f = 0`, `h = 0`, `r = 6` (the last number of the block `12, ..., 15` with no
    prime seen): the machine halts in state `20` (`X`);
  - `t = 55`, `f = 0`, `h = 1`, `r = 12` (the last number of the block `49, ..., 55` with no
    prime seen): the hole moves to cell `0`, the machine reaches the test of `56`, and
    halts in `X` after it;
  - `t = 15`, `f = 1`, `h = 0`, `r = 6` (the tape the blank-tape run has at `15`): it
    reaches the test of `16` with the flag clear and seven ones in the walker area.
  With the default `steps`, the blank-tape run must also use every defined transition.
  """
  proof_text = (ROOT / str(OPPERMANN_21["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_oppermann21_iff" in proof_text
  assert "theorem start_ev : nSteps oppermann21 31 init = some (ev 2 0 2 0)" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `X` (state 20) on `0` halts.
  assert halting == [(20, 0)], f"oppermann_21 halting entries: {halting}"
  d_state, k_state = 1, 0
  into_d = sorted(
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is not None and tr.next_state == d_state
  )
  # `D` is entered from `K` on `1`, `D` on `0` and `Z1` on `0` only.
  assert into_d == [(0, 1), (1, 0), (19, 0)], f"oppermann_21 entries into D: {into_d}"
  layout = _core12_event_layout

  def run(
      ones: set[int],
      head: int,
      state: int,
      limit: int,
      stop: bool = True,
      used: set[tuple[int, int]] | None = None,
  ):
    return _core12_run(machine, d_state, k_state, ones, head, state, limit, stop, used)

  def is_prime(x: int) -> bool:
    return x >= 2 and all(x % d for d in range(2, int(x**0.5) + 1))

  def advance(t: int, f: int, h: int, r: int):
    """The next test event by the model, or `None` for a halt (`t >= 2`)."""
    if is_prime(t):
      f = 1
    if h >= 2:
      return (t + 1, f, h - 2, r + 2)
    if f == 1:
      return (t + 1, 0, r + h + 1, 0)
    if h == 1:
      return (t + 1, 0, 0, r + 1)
    return None

  # The start, then every test event as far as `steps` allows.
  ones: set[int] = set()
  used: set[tuple[int, int]] = set()
  status, state, head, total = run(ones, 0, 0, 31, stop=False, used=used)
  assert (status, state) == ("limit", d_state), f"oppermann_21 start: {status} in {state}"
  model = (2, 0, 2, 0)
  events, last = 0, 0
  while True:
    if events:
      status, state, head, t = run(ones, head, state, steps - total, used=used)
      total += t
    else:
      status = "event"
    if model is None:
      # The model says a block had no prime: the machine must halt, not go on.
      assert status != "event", "oppermann_21: the model halts, the machine goes on"
      break
    if status != "event":
      assert status == "limit", f"oppermann_21 halted at step {total}"
      break
    assert ones == layout(head, *model), (
        f"oppermann_21 test event {events} (number {model[0]}): tape mismatch"
        f" at step {total}"
    )
    last = model[0]
    events += 1
    model = advance(*model)
  defined = {
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is not None
  }
  if steps >= 250_000:
    assert events >= 40, f"oppermann_21: only {events} test events in {steps} steps"
    # The blank-tape run uses every defined transition.
    assert used == defined, (
        f"oppermann_21: transitions not used on the blank tape: {sorted(defined - used)}"
    )

  # Planted: the end of a block with and without a prime seen.
  cells = layout(0, 15, 0, 0, 6)
  status, state, _, _ = run(cells, 0, d_state, 100_000)
  assert (status, state) == ("halt", 20), f"oppermann_21 planted gap: {status} in {state}"
  cells = layout(0, 55, 0, 1, 12)
  status, state, head, _ = run(cells, 0, d_state, 100_000)
  assert status == "event", f"oppermann_21 planted late gap: {status}"
  assert cells == layout(head, 56, 0, 0, 13), "oppermann_21 planted late gap: wrong tape"
  status, state, _, _ = run(cells, head, d_state, 100_000)
  assert (status, state) == ("halt", 20), f"oppermann_21 planted late gap: {status} in {state}"
  cells = layout(0, 15, 1, 0, 6)
  status, state, head, _ = run(cells, 0, d_state, 100_000)
  assert status == "event", f"oppermann_21 planted block end: {status}"
  assert cells == layout(head, 16, 0, 7, 0), "oppermann_21 planted block end: wrong tape"
  return {
      "steps_simulated": total,
      "events_verified": events,
      "last_number": last,
      "planted_gap_halts": True,
      "transitions_used": len(used),
      "transitions_defined": len(defined),
  }


def verify_lemoine_25(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the pair layout and transitions of `Cryptids/Lemoine25.lean`."""
  proof_text = (ROOT / str(LEMOINE_25["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_lemoine25_iff" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(2, 0)], f"lemoine_25 halting entries: {halting}"
  q14 = 14

  def is_prime(x: int) -> bool:
    return x >= 2 and all(x % d for d in range(2, int(x**0.5) + 1))

  def layout(h: int, p: int, q: int) -> set[int]:
    return {h + i for i in range(p + 1)} | {h + p + 2 + i for i in range(q + 1)}

  def advance(p: int, q: int):
    if p == 1:
      return None
    if is_prime(p) and is_prime(q):
      return (p + 2 * q - 2, 2)
    return (p - 2, q + 1)

  def run(ones: set[int], head: int, state: int, limit: int):
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      state = tr.next_state
      if state == q14 and head in ones and all(x >= head for x in ones):
        return "event", state, head, t + 1
    return "limit", state, head, limit

  ones: set[int] = set()
  head, state, total, events = 0, 0, 0, 0
  model: tuple[int, int] | None = (3, 2)
  last_n = 0
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if model is None:
      assert status != "event", "lemoine_25: model halts, machine continues"
      break
    if status != "event":
      assert status == "limit", f"lemoine_25 halted at step {total}"
      break
    p, q = model
    assert ones == layout(head, p, q), (
        f"lemoine_25 pair event {events} ({p}, {q}): tape mismatch at step {total}"
    )
    if events == 0:
      assert total == 74, f"lemoine_25 boot event at step {total} != 74"
    last_n = p + 2 * q
    events += 1
    model = advance(p, q)
  if steps >= 250_000:
    assert events >= 15 and last_n >= 27, f"lemoine_25: only {events} events / n={last_n}"

  for q_ce in (2, 3, 5):
    cells = layout(0, 1, q_ce)
    status, state, _, t = run(cells, 0, q14, 100)
    assert (status, state, t) == ("halt", 2, 2), (
        f"lemoine_25 planted (1, {q_ce}) expected halt in q2 after 2 steps, got {(status, state, t)}"
    )
  for pair, expected in [((9, 2), (7, 3)), ((7, 4), (5, 5)), ((3, 2), (5, 2))]:
    cells = layout(0, *pair)
    status, state, h, _ = run(cells, 0, q14, 50_000)
    assert status == "event" and cells == layout(h, *expected), (
        f"lemoine_25 planted {pair} expected {expected}, got status={status}"
    )
  return {
      "steps_simulated": total,
      "events_verified": events,
      "last_odd": last_n,
      "planted_counterexamples_halt": True,
  }


def verify_lemoine_24(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the pair layout and transitions of `Cryptids/Lemoine24.lean`."""
  proof_text = (ROOT / str(LEMOINE_24["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_lemoine24_iff" in proof_text
  assert "theorem candidate_equivalent" in proof_text
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  assert halting == [(21, 0)], f"lemoine_24 halting entries: {halting}"
  q21 = 21

  def is_prime(x: int) -> bool:
    return x >= 2 and all(x % d for d in range(2, int(x**0.5) + 1))

  def left_ok(a: int) -> bool:
    return a % 2 == 1 and is_prime(a)

  def right_ok(b: int) -> bool:
    return b % 2 == 0 and is_prime(b // 2)

  def layout(h: int, a: int, b: int) -> set[int]:
    return {h + i for i in range(a + 1)} | {h + a + 2 + i for i in range(b + 1)}

  def advance(a: int, b: int):
    if a == 0:
      return None
    if left_ok(a) and right_ok(b):
      return (a + b + 1, 1)
    return (a - 1, b + 1)

  def run(ones: set[int], head: int, state: int, limit: int):
    for t in range(limit):
      tr = machine.table[state][int(head in ones)]
      if tr is None:
        return "halt", state, head, t
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      state = tr.next_state
      if (
          state == q21
          and head in ones
          and all(x >= head for x in ones)
          and len(ones) >= 2
      ):
        return "event", state, head, t + 1
    return "limit", state, head, limit

  ones: set[int] = set()
  head, state, total, events = 0, 0, 0, 0
  model: tuple[int, int] | None = (6, 1)
  last_n = 0
  while True:
    status, state, head, t = run(ones, head, state, steps - total)
    total += t
    if model is None:
      assert status != "event", "lemoine_24: model halts, machine continues"
      break
    if status != "event":
      assert status == "limit", f"lemoine_24 halted at step {total}"
      break
    a, b = model
    assert ones == layout(head, a, b), (
        f"lemoine_24 pair event {events} ({a}, {b}): tape mismatch at step {total}"
    )
    if events == 0:
      assert total == 110, f"lemoine_24 boot event at step {total} != 110"
    last_n = a + b
    events += 1
    model = advance(a, b)
  if steps >= 250_000:
    assert events >= 15 and last_n >= 13, f"lemoine_24: only {events} events / n={last_n}"

  for b_ce in (7, 9, 13):
    cells = layout(0, 0, b_ce)
    status, state, _, t = run(cells, 0, q21, 100)
    assert (status, state, t) == ("halt", 21, 10), (
        f"lemoine_24 planted (0, {b_ce}) expected halt in state 21 after 10 steps,"
        f" got {(status, state, t)}"
    )
  for pair, expected in [
      ((9, 2), (8, 3)),
      ((7, 4), (12, 1)),
      ((4, 3), (3, 4)),
      ((3, 4), (8, 1)),
      ((5, 2), (4, 3)),
  ]:
    cells = layout(0, *pair)
    status, state, h, _ = run(cells, 0, q21, 50_000)
    assert status == "event" and cells == layout(h, *expected), (
        f"lemoine_24 planted {pair} expected {expected}, got status={status}"
    )
  return {
      "steps_simulated": total,
      "events_verified": events,
      "last_odd": last_n,
      "planted_counterexamples_halt": True,
  }


def extract_goldbach_chk0(
    machine: Machine, steps: int, is_candidate: bool
) -> dict[str, object]:
  """Runs Goldbach machine and extracts stage checkpoints `n = 2w + 4` (`stageCfg w` / `stageCfgE w`)."""
  tape: dict[int, int] = {}
  head = 0
  state = 0
  visited_states = {0}
  checkpoints: list[tuple[int, int]] = []

  def read(pos: int) -> int:
    return tape.get(pos, 0)

  def count_ones(pos: int, delta: int) -> int:
    c = 0
    while read(pos) == 1:
      c += 1
      pos += delta
    return c

  chk_state = 1 if is_candidate else 0
  for step in range(1, steps + 1):
    sym = read(head)
    tr = machine.table[state][sym]
    if tr.write == 0:
      tape.pop(head, None)
    else:
      tape[head] = 1
    head += tr.direction
    assert tr.next_state is not None, f"Unexpected halt at step {step}"
    state = tr.next_state
    visited_states.add(state)

    if state == chk_state and read(head) == 1 and read(head - 1) == 0:
      c_p = count_ones(head, 1)
      c_left = count_ones(head - 2, -1)
      c_right = count_ones(head + c_p + 1, 1)
      if not is_candidate and c_p == 1 and c_left >= 3 and c_right == 0:
        checkpoints.append((step, c_left + 1))
      elif is_candidate and c_left == 0 and c_right == 3 and c_p >= 3:
        checkpoints.append((step, c_p + 1))

  return {
      "visited_states": len(visited_states),
      "checkpoints": checkpoints,
  }


def verify_odd_perfect_24(machine: Machine, steps: int) -> dict[str, object]:
  """Checks the trial layout of `Cryptids/OddPerfect24.lean`.

  State numbers are those of `machine.txt`: `0` is `A`, `19` is `T` and `21` is `V`. After the
  first 125 steps, a trial start is `T` entered from `A`. At the start of trial `m` of `N` the
  tape is exactly `1^s 0 1^r 0 1^a 0 0 1^(m - 1)` with `s = sig N m` (the sum of the divisors
  `d < m` of `N`), `r = N - s` and `a = N - m`, and the head is on the last cell of `1^a` (on
  the zero before it when `a = 0`): `trial s r a 0 (m - 1)`. On the blank tape the first trial
  start is trial `2` of `N = 5`, at step 125 (`start`); every later one is checked against the
  model of `trials` and `restart`: trial `m + 1` follows if `m ∤ N`, or if `m ∣ N` and
  `m ≤ r` (then `s + m`); otherwise the trials of `N` end, with a halt in state `21` (`V`) if
  `m = N` and `r = 0`, else with trial `2` of `N + 2`. Then, from planted first trials of
  every `N` with `3 ≤ N ≤ 40`, all trial starts are checked the same way, and the machine
  halts in `V` exactly for the perfect numbers `6` and `28`, otherwise it reaches trial `2` of
  `N + 2`. With the default `steps`, the blank-tape run uses every defined transition except
  `U` on `1` and both cells of `W`: these run only when a charge fails before `m = N`, that
  is for an abundant `N`, and the first odd abundant number is `945`. The planted runs
  (abundant `12`, `18`, `20`, ...) use them.
  """
  proof_text = (ROOT / str(ODD_PERFECT_24["proof_path"])).read_text(encoding="utf-8")
  assert "theorem halts_iff_exists_sig" in proof_text
  assert (
      "theorem start : nSteps oddPerfect24 125 init = some (trial 1 4 3 0 1)" in proof_text
  )
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None
  ]
  # Only `V` (state 21) on `0` halts.
  assert halting == [(21, 0)], f"odd_perfect_24 halting entries: {halting}"
  a_state, t_state, v_state = 0, 19, 21

  def run(
      ones: set[int],
      head: int,
      state: int,
      limit: int,
      used: set[tuple[int, int]],
      stop: bool = True,
  ):
    """Runs until the next trial start (after a step, if `stop`), a halt, or `limit` steps."""
    for t in range(limit):
      sym = int(head in ones)
      tr = machine.table[state][sym]
      if tr is None:
        return "halt", state, head, t
      used.add((state, sym))
      if tr.write:
        ones.add(head)
      else:
        ones.discard(head)
      head += tr.direction
      previous, state = state, tr.next_state
      if stop and state == t_state and previous == a_state:
        return "trial", state, head, t + 1
    return "limit", state, head, limit

  def sig(n: int, m: int) -> int:
    return sum(d for d in range(1, m) if n % d == 0)

  def layout(first: int, s: int, r: int, a: int, m: int) -> set[int]:
    cells = {first + i for i in range(s)}
    cells |= {first + s + 1 + i for i in range(r)}
    cells |= {first + s + r + 2 + i for i in range(a)}
    cells |= {first + s + r + a + 4 + i for i in range(m - 1)}
    return cells

  def next_trial(n: int, m: int, s: int):
    """The next trial start by the model, or `None` for a halt."""
    r = n - s
    if m < n and (n % m != 0 or m <= r):
      return (n, m + 1, s + (m if n % m == 0 else 0))
    if m == n and r == 0:
      return None
    return (n + 2, 2, 1)

  def follow(ones, head, state, model, limit, used, end_n=None):
    """Checks every trial start from the one of `model` on. Returns at the first trial
    of `end_n`, at a halt, or after `limit` steps."""
    total, count = 0, 0
    while True:
      n, m, s = model
      assert s == sig(n, m), f"odd_perfect_24 model: s = {s} at N = {n}, m = {m}"
      first = min(ones)
      assert ones == layout(first, s, n - s, n - m, m), (
          f"odd_perfect_24 trial {m} of N = {n}: tape mismatch after {total} steps"
      )
      assert head == first + 2 * n - m + 1, (
          f"odd_perfect_24 trial {m} of N = {n}: head mismatch after {total} steps"
      )
      count += 1
      if n == end_n:
        return "trial", count, total, n
      model = next_trial(n, m, s)
      status, state, head, t = run(ones, head, state, limit - total, used)
      total += t
      if model is None:
        assert (status, state) == ("halt", v_state), (
            f"odd_perfect_24 N = {n}: the model halts, the machine gives {status} in {state}"
        )
        return "halt", count, total, n
      if status != "trial":
        assert status == "limit", f"odd_perfect_24 halted after {total} steps (N = {n})"
        return "limit", count, total, n

  # The start, then every trial start as far as `steps` allows.
  ones: set[int] = set()
  used: set[tuple[int, int]] = set()
  # The start also passes from `A` to `T`; the first trial starts after exactly 125 steps.
  status, state, head, total = run(ones, 0, 0, 125, used, stop=False)
  assert (status, state, total) == ("limit", t_state, 125), (
      f"odd_perfect_24 start: {status} in state {state} after {total} steps"
  )
  status, trials, rest, last_n = follow(ones, head, state, (5, 2, 1), steps - total, used)
  total += rest
  assert status == "limit", f"odd_perfect_24 blank tape: {status}"
  defined = {
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is not None
  }
  if steps >= 250_000:
    assert last_n >= 25, f"odd_perfect_24: only up to N = {last_n} in {steps} steps"
    # The blank-tape run uses every defined transition but `U` on `1` and `W` (abundant N).
    assert defined - used == {(20, 1), (22, 0), (22, 1)}, (
        f"odd_perfect_24: transitions not used on the blank tape: {sorted(defined - used)}"
    )

  # Planted first trials of N = 3, ..., 40: halt exactly for the perfect numbers.
  planted_used: set[tuple[int, int]] = set()
  halts = []
  for n in range(3, 41):
    cells = layout(0, 1, n - 1, n - 2, 2)
    p_status, _, _, _ = follow(
        cells, 2 * n - 1, t_state, (n, 2, 1), 10_000_000, planted_used, end_n=n + 2
    )
    if p_status == "halt":
      halts.append(n)
    else:
      assert p_status == "trial", f"odd_perfect_24 planted N = {n}: {p_status}"
  assert halts == [6, 28], f"odd_perfect_24 planted: halts for {halts}"
  # Together the runs use every defined transition.
  assert used | planted_used == defined, (
      f"odd_perfect_24: transitions never used: {sorted(defined - used - planted_used)}"
  )
  return {
      "steps_simulated": total,
      "trials_verified": trials,
      "last_number": last_n,
      "planted_halts": halts,
      "transitions_used_blank": len(used),
      "transitions_used_all": len(used | planted_used),
      "transitions_defined": len(defined),
  }


def verify_fermat_21(machine: Machine, steps: int) -> dict[str, object]:
  """Checks blank-tape boot, invariant checkpoints, and planted Fermat tests for `fermat_21`."""
  halting = [
      (q, a)
      for q in range(machine.states)
      for a in range(2)
      if machine.table[q][a] is None
  ]
  assert halting == [(13, 0)], f"fermat_21 halting entries: {halting}"
  defined = {
      (q, a)
      for q in range(machine.states)
      for a in range(2)
      if machine.table[q][a] is not None
  }
  assert len(defined) == 41, f"fermat_21 defined transitions: {len(defined)}"

  def is_prime(x: int) -> bool:
    if x < 2:
      return False
    dd = 2
    while dd * dd <= x:
      if x % dd == 0:
        return False
      dd += 1
    return True

  def is_fermat_even(n: int) -> bool:
    return n >= 4 and (n & (n - 1)) == 0 and is_prime(n + 1)

  def parse_inv(tape: dict[int, int], pos: int) -> tuple[int, int, int] | None:
    if tape.get(pos, 0) != 0 or not tape:
      return None
    lo, hi = min(tape), max(tape)
    if lo != pos + 1:
      return None
    i = lo
    m = g = r = 0
    while i <= hi and tape.get(i, 0) == 1:
      m += 1
      i += 1
    while i <= hi and tape.get(i, 0) == 0:
      g += 1
      i += 1
    while i <= hi and tape.get(i, 0) == 1:
      r += 1
      i += 1
    if i > hi and m >= 2 and g >= 1 and r >= 1:
      return (m, g, r)
    return None

  # 1. Blank-tape run up to max(steps, 1_000_000)
  limit = max(steps, 1_000_000)
  tape: dict[int, int] = {}
  lo, hi = 0, -1
  pos = state = 0
  used: set[tuple[int, int]] = set()
  boot_ok = False
  exp_m, exp_r = 2, 5
  checkpoints = 0
  last_m = 0
  for total in range(limit):
    sym = tape.get(pos, 0)
    used.add((state, sym))
    if state == 6 and sym == 0 and lo <= hi and lo == pos + 1:
      inv = parse_inv(tape, pos)
      if inv is not None:
        cm, _cg, cr = inv
        if not boot_ok:
          assert inv == (2, 1, 5) and total == 16, (
              f"fermat_21 boot mismatch at step {total}: {inv}"
          )
          boot_ok = True
        else:
          assert cm == exp_m and cr == exp_r, (
              f"fermat_21 checkpoint mismatch at step {total}: {inv} vs ({exp_m}, {exp_r})"
          )
        last_m = cm
        exp_m = cm + 2
        if is_fermat_even(cm + 2):
          exp_r -= 1
        checkpoints += 1
    tr = machine.table[state][sym]
    assert tr is not None, f"fermat_21 halted on blank tape at step {total}"
    w, d, ns = tr.write, tr.direction, tr.next_state
    if w:
      tape[pos] = 1
      if pos < lo:
        lo = pos
      if pos > hi:
        hi = pos
    else:
      tape.pop(pos, None)
      if pos == lo:
        while lo <= hi and lo not in tape:
          lo += 1
      if pos == hi:
        while hi >= lo and hi not in tape:
          hi -= 1
    pos += d
    state = ns
  assert boot_ok and checkpoints >= 50 and last_m >= 100
  assert used == defined, f"fermat_21 unused transitions: {sorted(defined - used)}"

  # 2. Planted round tests for all even m in 2..64 (r = 1 and r = 2)
  planted_halts: list[int] = []
  for m in range(2, 66, 2):
    mp = m + 2
    is_f = is_fermat_even(mp)
    for r in (1, 2):
      pt: dict[int, int] = {i: 1 for i in range(1, 1 + m)}
      for i in range(1 + m + m, 1 + m + m + r):
        pt[i] = 1
      plo, phi = 1, 1 + m + m + r - 1
      pp, ps = 0, 6
      halted = False
      returned = None
      for stp in range(200_000):
        sy = pt.get(pp, 0)
        if stp > 0 and ps == 6 and sy == 0 and plo == pp + 1:
          returned = parse_inv(pt, pp)
          break
        tr = machine.table[ps][sy]
        if tr is None:
          assert (ps, sy) == (13, 0)
          halted = True
          break
        w, d, ns = tr.write, tr.direction, tr.next_state
        if w:
          pt[pp] = 1
          if pp < plo:
            plo = pp
          if pp > phi:
            phi = pp
        else:
          pt.pop(pp, None)
          if pp == plo:
            while plo <= phi and plo not in pt:
              plo += 1
          if pp == phi:
            while phi >= plo and phi not in pt:
              phi -= 1
        pp += d
        ps = ns
      if is_f and r == 1:
        assert halted, f"fermat_21 planted mp+1={mp+1} did not halt"
        planted_halts.append(mp + 1)
      else:
        exp_rr = r - (1 if is_f else 0)
        assert not halted and returned is not None, (
            f"fermat_21 planted m={m}, r={r} failed: halted={halted} returned={returned}"
        )
        assert returned[0] == m + 2 and returned[2] == exp_rr, (
            f"fermat_21 planted m={m}, r={r} mismatch: {returned}"
        )
  assert planted_halts == [5, 17], f"fermat_21 planted halts: {planted_halts}"
  return {
      "steps_simulated": limit,
      "checkpoints": checkpoints,
      "last_m": last_m,
      "planted_halts": planted_halts,
      "transitions_used": len(used),
      "transitions_defined": len(defined),
  }


def verify_goldbach_19(
    machine: Machine, steps: int
) -> dict[str, object]:
  """Runs goldbach_19 from blank tape and verifies 50-step boot, stage checkpoints, and halt."""
  tape: dict[int, int] = {}
  head = 0
  state = 0
  visited_states = {0}
  visited_edges: set[tuple[int, int]] = set()
  checkpoints: list[tuple[int, int]] = []
  boot_50_ok = False

  def read(pos: int) -> int:
    return tape.get(pos, 0)

  def count_ones(pos: int, delta: int) -> int:
    c = 0
    while read(pos) == 1:
      c += 1
      pos += delta
    return c

  for step in range(1, steps + 1):
    sym = read(head)
    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"goldbach_19 unexpectedly halted at step {step}"
    )
    visited_edges.add((state, sym))
    if step == 252:
      assert len(visited_edges) == 37, (
          f"goldbach_19 visited {len(visited_edges)}/37 transitions by step 252"
      )
    if tr.write == 0:
      tape.pop(head, None)
    else:
      tape[head] = 1
    head += tr.direction
    state = tr.next_state
    visited_states.add(state)

    if state == 14 and read(head) == 1 and read(head - 1) == 0:
      c_p = count_ones(head, 1)
      c_left = count_ones(head - 2, -1)
      c_right = count_ones(head + c_p + 1, 1)
      if c_left == 0 and c_right == 3 and c_p >= 3:
        assert len(tape) == c_p + c_right, (
            f"goldbach_19 stray ones outside checkpoint blocks at step {step}"
        )
        expected_even = c_p + 1
        checkpoints.append((step, expected_even))
        if step == 50 and expected_even == 4:
          boot_50_ok = True

  assert boot_50_ok, "goldbach_19 did not reach stageCfg 0 (n=4) at step 50"
  assert len(checkpoints) >= 19, f"goldbach_19 too few checkpoints: {len(checkpoints)}"
  for i, (_, ev) in enumerate(checkpoints):
    assert ev == 2 * i + 4, f"goldbach_19 checkpoint {i} mismatch: {ev}"
  assert len(visited_states) == 19, f"goldbach_19 visited {len(visited_states)}/19 states"

  # Verify planted counterexample exit: pairCfg(1, q) halts in 2 steps at (2, 0).
  for q_val in (2, 5, 11):
    ptape: dict[int, int] = {0: 1, 1: 1}
    for j in range(q_val + 1):
      ptape[3 + j] = 1
    phead, pstate = 0, 14
    for _ in range(2):
      ptr = machine.table[pstate][ptape.get(phead, 0)]
      assert ptr is not None and ptr.next_state is not None
      if ptr.write:
        ptape[phead] = 1
      else:
        ptape.pop(phead, None)
      phead += ptr.direction
      pstate = ptr.next_state
    assert pstate == 2 and ptape.get(phead, 0) == 0
    halt_tr = machine.table[pstate][0]
    assert halt_tr is None or halt_tr.next_state is None

  return {
      "steps_simulated": steps,
      "boot_step": 50,
      "visited_states": len(visited_states),
      "visited_edges": len(visited_edges),
      "checkpoints": checkpoints,
  }


def verify_catalan_mersenne_18(
    machine: Machine, steps: int
) -> dict[str, object]:
  """Runs catalan_mersenne_18 from blank tape and verifies 3-step boot, stages, and planted halts."""
  tape: dict[int, int] = {}
  head = 0
  state = 0
  visited_states = {0}
  visited_edges: set[tuple[int, int]] = set()
  entries: list[tuple[int, int]] = []
  primes_confirmed: list[tuple[int, int]] = []

  for step in range(steps):
    sym = tape.get(head, 0)
    visited_edges.add((state, sym))
    if state == 14 and sym == 1:
      ones = sorted(k for k, v in tape.items() if v == 1)
      if ones and ones[0] == head and len(ones) == ones[-1] - ones[0] + 1:
        entries.append((step, len(ones)))
    if state == 8 and sym == 0:
      ones = sorted(k for k, v in tape.items() if v == 1)
      assert ones and ones[-1] + 1 == head and len(ones) == ones[-1] - ones[0] + 1
      primes_confirmed.append((step, len(ones)))
    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"catalan_mersenne_18 unexpectedly halted at step {step}"
    )
    if tr.write == 0:
      tape.pop(head, None)
    else:
      tape[head] = 1
    head += tr.direction
    state = tr.next_state
    visited_states.add(state)

  expected_entries = [(3, 2), (17, 3), (73, 7), (11009, 127)]
  expected_primes = [(5, 2), (34, 3), (318, 7)]
  assert entries[: len(expected_entries)] == expected_entries, (
      f"catalan_mersenne_18 entry mismatch: {entries}"
  )
  assert primes_confirmed[: len(expected_primes)] == expected_primes, (
      f"catalan_mersenne_18 prime confirmation mismatch: {primes_confirmed}"
  )
  assert len(visited_states) == 18, (
      f"catalan_mersenne_18 visited {len(visited_states)}/18 states"
  )
  assert len(visited_edges) == 34, (
      f"catalan_mersenne_18 visited {len(visited_edges)}/34 active transitions"
  )

  # Verify planted composites halt at (14, 0).
  for comp_n in (4, 6, 8, 9, 10, 15):
    ptape: dict[int, int] = {i: 1 for i in range(comp_n)}
    phead, pstate = 0, 14
    halted = False
    for _ in range(100_000):
      psym = ptape.get(phead, 0)
      ptr = machine.table[pstate][psym]
      if ptr is None or ptr.next_state is None:
        assert pstate == 14 and psym == 0
        halted = True
        break
      if ptr.write:
        ptape[phead] = 1
      else:
        ptape.pop(phead, None)
      phead += ptr.direction
      pstate = ptr.next_state
    assert halted, f"catalan_mersenne_18 did not halt on composite {comp_n}"

  return {
      "steps_simulated": steps,
      "boot_step": 3,
      "entries": entries,
      "primes_confirmed": primes_confirmed,
      "visited_states": len(visited_states),
      "visited_edges": len(visited_edges),
      "planted_composites_halt": True,
  }


def verify_catalan_mersenne_16(
    machine: Machine, steps: int
) -> dict[str, object]:
  """Runs catalan_mersenne_16 from blank tape and verifies 2-step boot, stages, 31/31 coverage, and planted halts."""
  halting = [
      (q, sym)
      for q, row in enumerate(machine.table)
      for sym, tr in enumerate(row)
      if tr is None or tr.next_state is None
  ]
  assert halting == [(15, 1)], f"catalan_mersenne_16 halting entries: {halting}"

  tape: dict[int, int] = {}
  head = 0
  state = 0
  visited_states = {0}
  visited_edges: set[tuple[int, int]] = set()
  entries: list[tuple[int, int]] = []
  primes_confirmed: list[tuple[int, int]] = []

  for step in range(steps):
    sym = tape.get(head, 0)
    visited_edges.add((state, sym))
    if state == 2 and sym == 0:
      ones = sorted(k for k, v in tape.items() if v == 1)
      if ones and ones[-1] + 1 == head and len(ones) == ones[-1] - ones[0] + 1:
        entries.append((step, len(ones)))
    if state == 15 and sym == 0:
      ones = sorted(k for k, v in tape.items() if v == 1)
      if ones and ones[0] - 3 == head and len(ones) == ones[-1] - ones[0] + 1:
        primes_confirmed.append((step, len(ones) + 1))
    tr = machine.table[state][sym]
    assert tr is not None and tr.next_state is not None, (
        f"catalan_mersenne_16 unexpectedly halted at step {step}"
    )
    if tr.write == 0:
      tape.pop(head, None)
    else:
      tape[head] = 1
    head += tr.direction
    state = tr.next_state
    visited_states.add(state)

  expected_entries = [(2, 2), (23, 3), (94, 7), (11097, 127)]
  expected_primes = [(13, 2), (57, 3), (408, 7)]
  assert entries[: len(expected_entries)] == expected_entries, (
      f"catalan_mersenne_16 entry mismatch: {entries}"
  )
  assert primes_confirmed[: len(expected_primes)] == expected_primes, (
      f"catalan_mersenne_16 prime confirmation mismatch: {primes_confirmed}"
  )
  assert len(visited_states) == 16, (
      f"catalan_mersenne_16 visited {len(visited_states)}/16 states"
  )
  assert len(visited_edges) == 31, (
      f"catalan_mersenne_16 visited {len(visited_edges)}/31 active transitions"
  )

  # Verify planted composites halt at (15, 1).
  for comp_n in (4, 6, 8, 9, 10, 15, 21, 25, 63):
    ptape: dict[int, int] = {i: 1 for i in range(comp_n)}
    phead, pstate = comp_n, 2
    halted = False
    for _ in range(150_000):
      psym = ptape.get(phead, 0)
      ptr = machine.table[pstate][psym]
      if ptr is None or ptr.next_state is None:
        assert pstate == 15 and psym == 1
        halted = True
        break
      if ptr.write:
        ptape[phead] = 1
      else:
        ptape.pop(phead, None)
      phead += ptr.direction
      pstate = ptr.next_state
    assert halted, f"catalan_mersenne_16 did not halt on composite {comp_n}"

  return {
      "steps_simulated": steps,
      "boot_step": 2,
      "entries": entries,
      "primes_confirmed": primes_confirmed,
      "visited_states": len(visited_states),
      "visited_edges": len(visited_edges),
      "planted_composites_halt": True,
  }


def run_verification(
    steps: int = 250_000, verbose: bool = True
) -> dict[str, object]:
  """Runs all first-principles baseline, candidate, and simulation verifications."""
  t0 = time.perf_counter()
  report: dict[str, object] = {
      "baselines": {},
      "candidates": {},
      "simulations": {},
  }

  if verbose:
    print("=" * 78)
    print("CONJECTURE MACHINES: ZERO-DEPENDENCY FIRST-PRINCIPLES VERIFICATION")
    print("=" * 78)

  # 1. Verify Cryptids/Machines.lean formal Halts definition and FromFile.lean elaborator
  machines_lean_bytes = (ROOT / "Cryptids/Machines.lean").read_bytes()
  machines_lean_sha = sha256_bytes(machines_lean_bytes)
  machines_lean_text = machines_lean_bytes.decode("utf-8")
  assert (
      "def Halts (M : Machine states symbols) : Prop := (StateTransition.eval"
      " (step M) init).Dom"
      in machines_lean_text
  )
  assert 'elab "load_machine_rows% " path:str : term' in machines_lean_text
  if verbose:
    print(
        f"[PASS] Cryptids/Machines.lean verified ({machines_lean_sha[:16]}...)"
    )

  # 2. Verify published baseline sources and re-derive canonical tables
  baseline_machines: dict[str, Machine] = {}
  for inst_name, spec in PINNED_BASELINES.items():
    src_bytes = (ROOT / str(spec["source_file"])).read_bytes()
    src_sha = sha256_bytes(src_bytes)
    assert (
        src_sha == spec["source_sha256"]
    ), f"{inst_name} source SHA-256 mismatch"

    tbl_bytes = (ROOT / str(spec["table_file"])).read_bytes()
    tbl_sha = sha256_bytes(tbl_bytes)
    assert (
        tbl_sha == spec["table_file_sha256"]
    ), f"{inst_name} table file SHA-256 mismatch"

    src_text = src_bytes.decode("utf-8")
    tbl_text = tbl_bytes.decode("utf-8")
    m_from_src = derive_machine_from_source(src_text, str(spec["format"]))
    m_from_tbl = parse_canonical_machine(tbl_text)
    assert m_from_src.table == m_from_tbl.table, (
        f"{inst_name}: derived machine from published source does not match"
        " pinned table"
    )
    m = m_from_tbl
    assert (
        m.sha256 == spec["canonical_machine_sha256"]
    ), f"{inst_name}: canonical machine SHA-256 mismatch: {m.sha256}"
    assert m.states == spec["states"] and m.symbols == spec["symbols"]
    ref_lean_text = (ROOT / str(spec["lean_file"])).read_text(encoding="utf-8")
    assert (
        parse_lean_machine_def(
            ref_lean_text,
            str(spec["lean_def"]),
            expected_table_path=str(spec["table_file"]),
        ).table
        == m.table
    ), f"{spec['lean_file']} table mismatch"
    baseline_machines[inst_name] = m
    report["baselines"][inst_name] = {
        "states": m.states,
        "symbols": m.symbols,
        "source_sha256": src_sha,
        "table_sha256": tbl_sha,
        "canonical_machine_sha256": m.sha256,
    }
    if verbose:
      print(
          f"[PASS] Baseline {inst_name:<8}: {m.states:>3} states | "
          f"source->table->Lean verified ({spec['lean_file']})"
      )

  # 3. Verify all candidate tables, independent declarations, and Lean proof files.
  cand_machines: dict[str, Machine] = {}
  reference_specs = dict(PINNED_BASELINES)
  reference_specs["brocard_27"] = BROCARD_27
  reference_specs["weak_collatz_75"] = WEAK_COLLATZ_75
  reference_specs["catalan_mersenne_18"] = CATALAN_MERSENNE_18
  reference_specs.update({str(spec["id"]): spec for spec in CANDIDATES})
  for cspec in CANDIDATES:
    cid = str(cspec["id"])
    inst = str(cspec["instance"])
    cdir = ROOT / str(cspec["path"])
    m_bytes = (cdir / "machine.txt").read_bytes()
    m_text = m_bytes.decode("utf-8")
    if "table_file_sha256" in cspec:
      assert sha256_bytes(m_bytes) == cspec["table_file_sha256"], (
          f"{cid} table file SHA-256 mismatch"
      )
    m_lean_text = (ROOT / str(cspec["lean_file"])).read_text(encoding="utf-8")
    p_path = ROOT / str(cspec["proof_path"])
    p_bytes = p_path.read_bytes()
    p_text = p_bytes.decode("utf-8")
    definition_path = str(cspec.get("definition_path", cspec["proof_path"]))
    definition_text = (ROOT / definition_path).read_text(encoding="utf-8")
    c_path = ROOT / str(cspec["challenge_path"])
    c_text = c_path.read_text(encoding="utf-8")
    m = parse_canonical_machine(m_text)
    p_sha = sha256_bytes(p_bytes)
    if "source_file" in cspec:
      src_bytes = (ROOT / str(cspec["source_file"])).read_bytes()
      assert sha256_bytes(src_bytes) == cspec["source_sha256"], (
          f"{cid} source SHA-256 mismatch"
      )
      assert (
          derive_machine_from_source(
              src_bytes.decode("utf-8"), str(cspec["source_format"])
          ).table
          == m.table
      ), f"{cid} machine.txt does not match {cspec['source_file']}"

    assert (
        m.states == cspec["states"]
    ), f"{cid} state count mismatch: {m.states}"
    assert (
        m.sha256 == cspec["machine_sha256"]
    ), f"{cid} machine SHA-256 mismatch: {m.sha256}"
    assert (
        parse_lean_machine_def(
            m_lean_text,
            str(cspec["lean_def"]),
            expected_table_path=f"{cspec['path']}/machine.txt",
        ).table
        == m.table
    ), f"{cspec['lean_file']} candidate table mismatch"

    assert (
        parse_lean_machine_def(
            c_text,
            str(cspec["lean_def"]),
            expected_table_path=f"{cspec['path']}/machine.txt",
        ).table
        == m.table
    ), f"{cspec['challenge_path']} candidate table mismatch"

    ref_def = str(reference_specs[inst]["lean_def"])
    cand_def = str(cspec["lean_def"])
    b_states = int(cspec["baseline_states"])
    assert b_states == reference_specs[inst]["states"]
    expected_ref_alias = (
        f"abbrev reference : BundledMachine 2 := Machines.{ref_def}.bundle"
    )
    expected_cand_alias = (
        f"abbrev candidate : BundledMachine 2 := Machines.{cand_def}.bundle"
    )
    expected_fewer_states = (
        "theorem candidate_fewer_states : candidate.states < reference.states"
    )
    assert (
        expected_ref_alias in definition_text
    ), f"{definition_path} missing `{expected_ref_alias}`"
    assert (
        expected_cand_alias in definition_text
    ), f"{definition_path} missing `{expected_cand_alias}`"
    assert (
        expected_fewer_states in p_text
    ), f"{cspec['proof_path']} missing `{expected_fewer_states}`"
    assert (
        expected_ref_alias in c_text
    ), f"{cspec['challenge_path']} missing `{expected_ref_alias}`"
    assert (
        expected_cand_alias in c_text
    ), f"{cspec['challenge_path']} missing `{expected_cand_alias}`"
    assert (
        expected_fewer_states in c_text
    ), f"{cspec['challenge_path']} missing `{expected_fewer_states}`"
    cand_machines[cid] = m

    delta = b_states - m.states
    pct = round(100.0 * delta / b_states, 2)
    report["candidates"][cid] = {
        "instance": cspec["instance"],
        "states": m.states,
        "baseline_states": b_states,
        "states_saved": delta,
        "reduction_percent": pct,
        "machine_sha256": m.sha256,
        "proof_sha256": p_sha,
        "proof_lines": len(p_text.splitlines()),
    }
    if verbose:
      print(
          f"[PASS] Candidate {cid:<11}: {m.states:>3} states (-{delta:>3},"
          f" -{pct:>5.2f}%) | SHA-256 {m.sha256[:16]}... |"
          f" {cspec['proof_path']} ({len(p_text.splitlines())} lines)"
      )
      if "source_file" in cspec:
        print(
            f"[PASS] Candidate {cid}: machine.txt matches published source"
            f" {cspec['source_file']} ({cspec['source_format']})"
        )

  # 4. Mathematical transition-table & invariant cross-checks
  verify_goldbach_proof_tables(
      cand_machines["goldbach_21"], baseline_machines["goldbach"]
  )
  if verbose:
    print(
        "[PASS] Goldbach 21 Cryptids/Goldbach21.lean table cross-check: all 42"
        " candidate + 50 edited cells match"
    )

  zf_sim = verify_zf_380_simulation(
      baseline_machines["zf_393"], cand_machines["zf_380"], steps
  )
  report["simulations"]["zf_380"] = zf_sim
  if verbose:
    print(
        f"[PASS] ZF 380 simulation ({steps:,} steps):"
        " boot tape identical at t=39,753 +"
        f" {zf_sim['checkpoints_verified']}/{zf_sim['checkpoints_verified']}"
        " post-boot checkpoints match 1-to-1"
    )

  zf173_sim = verify_zf_173(cand_machines["zf_173"], steps)
  report["simulations"]["zf_173"] = zf173_sim
  if verbose:
    boot_msg = " boot at t=7,334 (state 106, head -8, 64 ones) verified;" if zf173_sim["boot_verified"] else ""
    print(
        f"[PASS] ZF 173 simulation ({steps:,} steps):{boot_msg}"
        f" halted=False, state={zf173_sim['final_state']},"
        f" {zf173_sim['visited_states']}/173 states visited,"
        f" {zf173_sim['nonzero_cells']} active cells"
    )

  zf157_sim = verify_zf_157(cand_machines["zf_157"], steps)
  report["simulations"]["zf_157"] = zf157_sim
  if verbose:
    boot_msg = " boot at t=42,714 (state 87, head -8, 146 ones) verified;" if zf157_sim["boot_verified"] else ""
    print(
        f"[PASS] ZF 157 simulation ({steps:,} steps):{boot_msg}"
        f" halted=False, state={zf157_sim['final_state']},"
        f" {zf157_sim['visited_states']}/157 states visited,"
        f" {zf157_sim['nonzero_cells']} active cells"
    )

  riemann_sim = verify_riemann_104_simulation(
      baseline_machines["riemann_120"],
      cand_machines["riemann_104"],
      steps,
  )
  report["simulations"]["riemann_104"] = riemann_sim
  if verbose:
    print(
        f"[PASS] Riemann 104 simulation ({steps:,} steps):"
        " boot at t=9,037 (`state 19`) +"
        f" {riemann_sim['checkpoints_verified']} post-boot root dispatches"
        f" verified ({riemann_sim['visited_states_cand']}/104 states visited)"
    )

  riemann95_sim = verify_riemann_95_bootstrap(cand_machines["riemann_95"])
  report["simulations"]["riemann_95"] = riemann95_sim
  if verbose:
    print(
        "[PASS] Riemann 95 bootstrap: all 190 cells + complete tape at"
        " t=3,634 (state 15, head -4) verified"
    )

  riemann80_sim = verify_riemann_80_bootstrap(cand_machines["riemann_80"])
  report["simulations"]["riemann_80"] = riemann80_sim
  if verbose:
    print(
        "[PASS] Riemann 80 bootstrap: all 160 cells + canonical pc=47 at"
        " t=1,769 + stage-5 boundary at t=25,047 (state 3, head -3) verified"
    )

  erdos_sim = verify_erdos_ternary_15_stages(baseline_machines["erdos_ternary_15"], steps)
  report["simulations"]["erdos_ternary_15"] = erdos_sim
  if verbose:
    print(
        f"[PASS] Erdos 15 stage simulation ({steps:,} steps):"
        f" digits of 2^k and counter verified for k <"
        f" {erdos_sim['stages_verified']}"
    )

  erdosTernary14_sim = verify_erdos_ternary_14_stages(cand_machines["erdos_ternary_14"], steps)
  report["simulations"]["erdos_ternary_14"] = erdosTernary14_sim
  if verbose:
    print(
        f"[PASS] Erdos 14 stage simulation ({steps:,} steps):"
        f" {erdosTernary14_sim['d_entries_verified']} division entries verified"
        f" up to the start of stage n = {erdosTernary14_sim['last_stage']}"
    )

  # Brocard: table, SHA-256, Lean definitions, and simulation.
  bspec = BROCARD_27
  b_text = (ROOT / str(bspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(b_text.encode("utf-8")) == bspec["table_file_sha256"], (
      "brocard_27 table file SHA-256 mismatch"
  )
  bm = parse_canonical_machine(b_text)
  assert bm.states == bspec["states"], f"brocard_27 state count mismatch: {bm.states}"
  assert bm.sha256 == bspec["machine_sha256"], (
      f"brocard_27 machine SHA-256 mismatch: {bm.sha256}"
  )
  for lean_path in (bspec["lean_file"], bspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(bspec["lean_def"]),
            expected_table_path=f"{bspec['path']}/machine.txt",
        ).table
        == bm.table
    ), f"{lean_path} brocard_27 table mismatch"
  assert "theorem halts_brocard27_iff_exists_square" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  brocard_sim = verify_brocard_27(bm, steps)
  report["candidates"]["brocard_27"] = {
      "states": bm.states,
      "machine_sha256": bm.sha256,
  }
  report["simulations"]["brocard_27"] = brocard_sim
  if verbose:
    print(
        f"[PASS] Brocard 27 ({bm.states} states, SHA-256 {bm.sha256[:16]}...):"
        f" {brocard_sim['tests_verified']} tests verified on the blank tape"
        f" ({brocard_sim['steps_simulated']:,} steps, up to n = {brocard_sim['last_n']});"
        " planted square halts in M0"
    )

  brocard26_sim = verify_brocard_26(cand_machines["brocard_26"], steps)
  report["simulations"]["brocard_26"] = brocard26_sim
  if verbose:
    print(
        f"[PASS] Brocard 26 simulation ({brocard26_sim['steps_simulated']:,} steps):"
        f" boot at t={brocard26_sim['boot_step']} + {brocard26_sim['tests_verified']} tests"
        f" verified up to n = {brocard26_sim['last_n']}"
        f" ({brocard26_sim['suppressed_retests']} suppressed re-tests);"
        f" {brocard26_sim['visited_edges']}/51 edges visited; planted square halts in M0"
    )

  # The 23- and 22-state Brocard machines have the same round layout.
  for spec, verify_rounds in ((BROCARD_23, verify_brocard_23), (BROCARD_22, verify_brocard_22)):
    machine_id = spec["id"]
    table_path = f"{spec['path']}/machine.txt"
    raw_table = (ROOT / table_path).read_bytes()
    assert sha256_bytes(raw_table) == spec["table_file_sha256"], (
        f"{machine_id} table file SHA-256 mismatch"
    )
    machine = parse_canonical_machine(raw_table.decode("utf-8"))
    assert machine.states == spec["states"], f"{machine_id} state count mismatch: {machine.states}"
    assert machine.sha256 == spec["machine_sha256"], f"{machine_id} machine SHA-256 mismatch"
    for lean_path in (spec["lean_file"], spec["challenge_path"]):
      lean_text = (ROOT / lean_path).read_text(encoding="utf-8")
      assert parse_lean_machine_def(
          lean_text, spec["lean_def"], expected_table_path=table_path
      ).table == machine.table, f"{lean_path} {machine_id} table mismatch"

    challenge = (ROOT / spec["challenge_path"]).read_text(encoding="utf-8")
    namespace = f"Brocard{machine.states}"
    section = re.search(rf"^namespace {namespace}$.*?^end {namespace}$", challenge, re.M | re.S)
    assert section and "theorem halts_candidate_iff_exists_square" in section.group(), (
        f"{machine_id} square theorem missing from {spec['challenge_path']}"
    )
    simulation = verify_rounds(machine, steps)
    report["candidates"][machine_id] = {"states": machine.states, "machine_sha256": machine.sha256}
    report["simulations"][machine_id] = simulation
    if verbose:
      print(
          f"[PASS] Brocard {machine.states} ({machine.states} states, SHA-256 {machine.sha256[:16]}...):"
          f" {simulation['rounds_verified']} round ends verified on the blank tape"
          f" ({simulation['steps_simulated']:,} steps, up to stage m = {simulation['last_stage']});"
          " planted triangle halts in E3"
      )

  # Weak Collatz 75: table, SHA-256, Lean definitions, and simulation.
  wcspec = WEAK_COLLATZ_75
  wc_text = (ROOT / str(wcspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(wc_text.encode("utf-8")) == wcspec["table_file_sha256"], (
      "weak_collatz_75 table file SHA-256 mismatch"
  )
  wcm = parse_canonical_machine(wc_text)
  assert wcm.states == wcspec["states"], f"weak_collatz_75 state count mismatch: {wcm.states}"
  assert wcm.sha256 == wcspec["machine_sha256"], (
      f"weak_collatz_75 machine SHA-256 mismatch: {wcm.sha256}"
  )
  for lean_path in (wcspec["lean_file"], wcspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(wcspec["lean_def"]),
            expected_table_path=f"{wcspec['path']}/machine.txt",
        ).table
        == wcm.table
    ), f"{lean_path} weak_collatz_75 table mismatch"
  assert "theorem halts_weakCollatz75_iff_exists_cycle" in (
      ROOT / "Challenge.lean"
    ).read_text(encoding="utf-8")
  wc_sim = verify_weak_collatz_75(wcm, steps)
  report["candidates"]["weak_collatz_75"] = {
      "states": wcm.states,
      "machine_sha256": wcm.sha256,
  }
  report["simulations"]["weak_collatz_75"] = wc_sim
  if verbose:
    print(
        f"[PASS] Weak Collatz 75 ({wcm.states} states, SHA-256 {wcm.sha256[:16]}...):"
        f" {wc_sim['checkpoints_verified']} Terras checkpoints verified on the blank tape"
        f" ({wc_sim['steps_simulated']:,} steps, up to x = {wc_sim['last_x']});"
        " planted cycle halts in state 56"
    )

  wc41_sim = verify_weak_collatz_41(cand_machines["weak_collatz_41"], steps)
  report["simulations"]["weak_collatz_41"] = wc41_sim
  if verbose:
    print(
        f"[PASS] Weak Collatz 41 stage simulation ({steps:,} steps):"
        f" boot at t=77 + {wc41_sim['checkpoints_verified']} Terras checkpoints"
        f" verified (up to x = {wc41_sim['last_x']}, {wc41_sim['active_transitions_visited']}/81"
        " transitions visited); planted cycles halt in state 25"
    )

  wc27_sim = verify_weak_collatz_27(cand_machines["weak_collatz_27"], steps)
  report["simulations"]["weak_collatz_27"] = wc27_sim
  if verbose:
    print(
        f"[PASS] Weak Collatz 27 stage simulation ({steps:,} steps):"
        f" boot at t=148 + {wc27_sim['checkpoints_verified']} Terras checkpoints"
        f" verified (up to x = {wc27_sim['last_x']}, {wc27_sim['active_transitions_visited']}/53"
        " transitions visited); planted cycles halt in state 18"
    )

  wc17_sim = verify_weak_collatz_17(cand_machines["weak_collatz_17"], steps)
  report["simulations"]["weak_collatz_17"] = wc17_sim
  if verbose:
    print(
        f"[PASS] Weak Collatz 17 stage simulation ({steps:,} steps):"
        f" boot at t=29 + {wc17_sim['checkpoints_verified']} Terras checkpoints"
        f" verified (up to x = {wc17_sim['last_x']}, {wc17_sim['active_transitions_visited']}/33"
        " transitions visited); planted cycles halt in state 16"
    )

  wc16_sim = verify_weak_collatz_16(cand_machines["weak_collatz_16"], steps)
  report["simulations"]["weak_collatz_16"] = wc16_sim
  if verbose:
    print(
        f"[PASS] Weak Collatz 16 stage simulation ({steps:,} steps):"
        f" boot at t=39 + {wc16_sim['checkpoints_verified']} Terras checkpoints"
        f" verified (up to x = {wc16_sim['last_x']}, {wc16_sim['active_transitions_visited']}/31"
        " transitions visited); planted cycles halt in state 15"
    )

  wc15_sim = verify_weak_collatz_15(cand_machines["weak_collatz_15"], steps)
  report["simulations"]["weak_collatz_15"] = wc15_sim
  if verbose:
    print(
        f"[PASS] Weak Collatz 15 stage simulation ({steps:,} steps):"
        f" boot at t=6 + {wc15_sim['checkpoints_verified']} Terras checkpoints"
        f" verified (up to x = {wc15_sim['last_x']}, {wc15_sim['active_transitions_visited']}/29"
        " transitions visited); planted cycles halt in state 14"
    )

  # Legendre: table, SHA-256, Lean definitions, and simulation.
  lspec = LEGENDRE_21
  l_text = (ROOT / str(lspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(l_text.encode("utf-8")) == lspec["table_file_sha256"], (
      "legendre_21 table file SHA-256 mismatch"
  )
  lm = parse_canonical_machine(l_text)
  assert lm.states == lspec["states"], f"legendre_21 state count mismatch: {lm.states}"
  assert lm.sha256 == lspec["machine_sha256"], (
      f"legendre_21 machine SHA-256 mismatch: {lm.sha256}"
  )
  for lean_path in (lspec["lean_file"], lspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(lspec["lean_def"]),
            expected_table_path=f"{lspec['path']}/machine.txt",
        ).table
        == lm.table
    ), f"{lean_path} legendre_21 table mismatch"
  assert "theorem halts_legendre21_iff_exists_gap" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  legendre_sim = verify_legendre_21(lm, steps)
  report["candidates"]["legendre_21"] = {
      "states": lm.states,
      "machine_sha256": lm.sha256,
  }
  report["simulations"]["legendre_21"] = legendre_sim
  if verbose:
    print(
        f"[PASS] Legendre 21 ({lm.states} states, SHA-256 {lm.sha256[:16]}...):"
        f" {legendre_sim['events_verified']} test events verified on the blank tape"
        f" ({legendre_sim['steps_simulated']:,} steps, up to the number"
        f" {legendre_sim['last_number']}); planted gap halts in X"
    )

  # Kurepa: table, SHA-256, Lean definitions, and simulation.
  kspec = KUREPA_19
  k_text = (ROOT / str(kspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(k_text.encode("utf-8")) == kspec["table_file_sha256"], (
      "kurepa_19 table file SHA-256 mismatch"
  )
  km = parse_canonical_machine(k_text)
  assert km.states == kspec["states"], f"kurepa_19 state count mismatch: {km.states}"
  assert km.sha256 == kspec["machine_sha256"], (
      f"kurepa_19 machine SHA-256 mismatch: {km.sha256}"
  )
  for lean_path in (kspec["lean_file"], kspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(kspec["lean_def"]),
            expected_table_path=f"{kspec['path']}/machine.txt",
        ).table
        == km.table
    ), f"{lean_path} kurepa_19 table mismatch"
  assert "theorem halts_kurepa19_iff_exists_dvd" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  kurepa_sim = verify_kurepa_19(km, steps)
  report["candidates"]["kurepa_19"] = {
      "states": km.states,
      "machine_sha256": km.sha256,
  }
  report["simulations"]["kurepa_19"] = kurepa_sim
  if verbose:
    print(
        f"[PASS] Kurepa 19 ({km.states} states, SHA-256 {km.sha256[:16]}...):"
        f" {kurepa_sim['rounds_verified']} round starts verified on the blank tape"
        f" ({kurepa_sim['steps_simulated']:,} steps, up to S = {kurepa_sim['last_s']});"
        f" a planted divisor halts in K"
    )

  # Kurepa 18: table, SHA-256, Lean definitions, and simulation.
  k18spec = KUREPA_18
  k18_text = (ROOT / str(k18spec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(k18_text.encode("utf-8")) == k18spec["table_file_sha256"], (
      "kurepa_18 table file SHA-256 mismatch"
  )
  k18m = parse_canonical_machine(k18_text)
  assert k18m.states == k18spec["states"], f"kurepa_18 state count mismatch: {k18m.states}"
  assert k18m.sha256 == k18spec["machine_sha256"], (
      f"kurepa_18 machine SHA-256 mismatch: {k18m.sha256}"
  )
  for lean_path in (k18spec["lean_file"], k18spec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(k18spec["lean_def"]),
            expected_table_path=f"{k18spec['path']}/machine.txt",
        ).table
        == k18m.table
    ), f"{lean_path} kurepa_18 table mismatch"
  assert "theorem halts_candidate_iff_exists_dvd" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  kurepa18_sim = verify_kurepa_18(k18m, steps)
  report["candidates"]["kurepa_18"] = {
      "states": k18m.states,
      "machine_sha256": k18m.sha256,
  }
  report["simulations"]["kurepa_18"] = kurepa18_sim
  if verbose:
    print(
        f"[PASS] Kurepa 18 ({k18m.states} states, SHA-256 {k18m.sha256[:16]}...):"
        f" {kurepa18_sim['rounds_verified']} round starts verified on the blank tape"
        f" ({kurepa18_sim['steps_simulated']:,} steps, up to S = {kurepa18_sim['last_s']});"
        f" a planted divisor halts in K"
    )

  # Oppermann: table, SHA-256, Lean definitions, and simulation.
  ospec = OPPERMANN_22
  o_text = (ROOT / str(ospec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(o_text.encode("utf-8")) == ospec["table_file_sha256"], (
      "oppermann_22 table file SHA-256 mismatch"
  )
  om = parse_canonical_machine(o_text)
  assert om.states == ospec["states"], f"oppermann_22 state count mismatch: {om.states}"
  assert om.sha256 == ospec["machine_sha256"], (
      f"oppermann_22 machine SHA-256 mismatch: {om.sha256}"
  )
  for lean_path in (ospec["lean_file"], ospec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(ospec["lean_def"]),
            expected_table_path=f"{ospec['path']}/machine.txt",
        ).table
        == om.table
    ), f"{lean_path} oppermann_22 table mismatch"
  assert "theorem halts_oppermann22_iff_exists_gap" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  oppermann_sim = verify_oppermann_22(om, steps)
  report["candidates"]["oppermann_22"] = {
      "states": om.states,
      "machine_sha256": om.sha256,
  }
  report["simulations"]["oppermann_22"] = oppermann_sim
  if verbose:
    print(
        f"[PASS] Oppermann 22 ({om.states} states, SHA-256 {om.sha256[:16]}...):"
        f" {oppermann_sim['events_verified']} test events verified on the blank tape"
        f" ({oppermann_sim['steps_simulated']:,} steps, up to the number"
        f" {oppermann_sim['last_number']}); planted gaps halt in X"
    )

  # Legendre 20 and Oppermann 21: table, SHA-256, Lean definitions, and simulation.
  for cspec, verify_fn, label, gap_theorem in (
      (LEGENDRE_20, verify_legendre_20, "Legendre 20", "halts_legendre20_iff_exists_gap"),
      (OPPERMANN_21, verify_oppermann_21, "Oppermann 21", "halts_oppermann21_iff_exists_gap"),
  ):
    cid = str(cspec["id"])
    c_text = (ROOT / str(cspec["path"]) / "machine.txt").read_text(encoding="utf-8")
    assert sha256_bytes(c_text.encode("utf-8")) == cspec["table_file_sha256"], (
        f"{cid} table file SHA-256 mismatch"
    )
    cm = parse_canonical_machine(c_text)
    assert cm.states == cspec["states"], f"{cid} state count mismatch: {cm.states}"
    assert cm.sha256 == cspec["machine_sha256"], (
        f"{cid} machine SHA-256 mismatch: {cm.sha256}"
    )
    for lean_path in (cspec["lean_file"], cspec["challenge_path"]):
      assert (
          parse_lean_machine_def(
              (ROOT / str(lean_path)).read_text(encoding="utf-8"),
              str(cspec["lean_def"]),
              expected_table_path=f"{cspec['path']}/machine.txt",
          ).table
          == cm.table
      ), f"{lean_path} {cid} table mismatch"
    assert f"theorem {gap_theorem}" in (ROOT / "Challenge.lean").read_text(
        encoding="utf-8"
    )
    c_sim = verify_fn(cm, steps)
    report["candidates"][cid] = {
        "states": cm.states,
        "machine_sha256": cm.sha256,
    }
    report["simulations"][cid] = c_sim
    if verbose:
      print(
          f"[PASS] {label} ({cm.states} states, SHA-256 {cm.sha256[:16]}...):"
          f" {c_sim['events_verified']} test events verified on the blank tape"
          f" ({c_sim['steps_simulated']:,} steps, up to the number"
          f" {c_sim['last_number']}; {c_sim['transitions_used']}/"
          f"{c_sim['transitions_defined']} transitions used); planted gaps halt in X"
      )

  # Lemoine: table, SHA-256, Lean definitions, and simulation.
  lspec = LEMOINE_25
  l_text = (ROOT / str(lspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(l_text.encode("utf-8")) == lspec["table_file_sha256"], (
      "lemoine_25 table file SHA-256 mismatch"
  )
  lm = parse_canonical_machine(l_text)
  assert lm.states == lspec["states"], f"lemoine_25 state count mismatch: {lm.states}"
  assert lm.sha256 == lspec["machine_sha256"], (
      f"lemoine_25 machine SHA-256 mismatch: {lm.sha256}"
  )
  for lean_path in (lspec["lean_file"], lspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(lspec["lean_def"]),
            expected_table_path=f"{lspec['path']}/machine.txt",
        ).table
        == lm.table
    ), f"{lean_path} lemoine_25 table mismatch"
  assert "theorem halts_lemoine25_iff_exists_counterexample" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  lemoine_sim = verify_lemoine_25(lm, steps)
  report["candidates"]["lemoine_25"] = {
      "states": lm.states,
      "machine_sha256": lm.sha256,
  }
  report["simulations"]["lemoine_25"] = lemoine_sim
  if verbose:
    print(
        f"[PASS] Lemoine 25 ({lm.states} states, SHA-256 {lm.sha256[:16]}...):"
        f" {lemoine_sim['events_verified']} pair events verified on the blank tape"
        f" ({lemoine_sim['steps_simulated']:,} steps, up to odd n={lemoine_sim['last_odd']});"
        " planted counterexamples halt in q2"
    )

  # Lemoine 24: table, SHA-256, Lean definitions, and simulation.
  l24spec = LEMOINE_24
  l24_text = (ROOT / str(l24spec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(l24_text.encode("utf-8")) == l24spec["table_file_sha256"], (
      "lemoine_24 table file SHA-256 mismatch"
  )
  l24m = parse_canonical_machine(l24_text)
  assert l24m.states == l24spec["states"], f"lemoine_24 state count mismatch: {l24m.states}"
  assert l24m.sha256 == l24spec["machine_sha256"], (
      f"lemoine_24 machine SHA-256 mismatch: {l24m.sha256}"
  )
  for lean_path in (l24spec["lean_file"], l24spec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(l24spec["lean_def"]),
            expected_table_path=f"{l24spec['path']}/machine.txt",
        ).table
        == l24m.table
    ), f"{lean_path} lemoine_24 table mismatch"
  assert "theorem halts_candidate_iff_exists_counterexample" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  lemoine24_sim = verify_lemoine_24(l24m, steps)
  report["candidates"]["lemoine_24"] = {
      "states": l24m.states,
      "machine_sha256": l24m.sha256,
  }
  report["simulations"]["lemoine_24"] = lemoine24_sim
  if verbose:
    print(
        f"[PASS] Lemoine 24 ({l24m.states} states, SHA-256 {l24m.sha256[:16]}...):"
        f" {lemoine24_sim['events_verified']} pair events verified on the blank tape"
        f" ({lemoine24_sim['steps_simulated']:,} steps, up to odd n={lemoine24_sim['last_odd']});"
        " planted counterexamples halt in state 21"
    )

  # Catalan-Mersenne: table, SHA-256, Lean definitions, and simulation.
  cmspec = CATALAN_MERSENNE_18
  cm_text = (ROOT / str(cmspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(cm_text.encode("utf-8")) == cmspec["table_file_sha256"], (
      "catalan_mersenne_18 table file SHA-256 mismatch"
  )
  cmm = parse_canonical_machine(cm_text)
  assert cmm.states == cmspec["states"], (
      f"catalan_mersenne_18 state count mismatch: {cmm.states}"
  )
  assert cmm.sha256 == cmspec["machine_sha256"], (
      f"catalan_mersenne_18 machine SHA-256 mismatch: {cmm.sha256}"
  )
  for lean_path in (cmspec["lean_file"], cmspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(cmspec["lean_def"]),
            expected_table_path=f"{cmspec['path']}/machine.txt",
        ).table
        == cmm.table
    ), f"{lean_path} catalan_mersenne_18 table mismatch"
  assert "theorem halts_catalanMersenne18_iff_exists_composite" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  cm_sim = verify_catalan_mersenne_18(cmm, steps)
  report["candidates"]["catalan_mersenne_18"] = {
      "states": cmm.states,
      "machine_sha256": cmm.sha256,
  }
  report["simulations"]["catalan_mersenne_18"] = cm_sim
  if verbose:
    print(
        f"[PASS] Catalan-Mersenne 18 ({cmm.states} states, SHA-256"
        f" {cmm.sha256[:16]}...): 3-step boot + stages c_0=2, c_1=3, c_2=7,"
        f" c_3=127 verified ({cm_sim['steps_simulated']:,} steps,"
        f" {cm_sim['visited_edges']}/34 active edges); planted composites halt"
        " at (14, 0)"
    )

  cm16_sim = verify_catalan_mersenne_16(cand_machines["catalan_mersenne_16"], steps)
  report["simulations"]["catalan_mersenne_16"] = cm16_sim
  if verbose:
    print(
        f"[PASS] Catalan-Mersenne 16 (16 states, SHA-256"
        f" {cand_machines['catalan_mersenne_16'].sha256[:16]}...): 2-step boot"
        f" + stages c_0=2, c_1=3, c_2=7, c_3=127 verified"
        f" ({cm16_sim['steps_simulated']:,} steps,"
        f" {cm16_sim['visited_edges']}/31 active edges); planted composites halt"
        " at (15, 1)"
    )

  # Odd perfect: table, SHA-256, Lean definitions, and simulation.
  pspec = ODD_PERFECT_24
  opn_text = (ROOT / str(pspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(opn_text.encode("utf-8")) == pspec["table_file_sha256"], (
      "odd_perfect_24 table file SHA-256 mismatch"
  )
  pm = parse_canonical_machine(opn_text)
  assert pm.states == pspec["states"], f"odd_perfect_24 state count mismatch: {pm.states}"
  assert pm.sha256 == pspec["machine_sha256"], (
      f"odd_perfect_24 machine SHA-256 mismatch: {pm.sha256}"
  )
  for lean_path in (pspec["lean_file"], pspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(pspec["lean_def"]),
            expected_table_path=f"{pspec['path']}/machine.txt",
        ).table
        == pm.table
    ), f"{lean_path} odd_perfect_24 table mismatch"
  assert "theorem halts_oddPerfect24_iff_exists_divisorSum" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  odd_perfect_sim = verify_odd_perfect_24(pm, steps)
  report["candidates"]["odd_perfect_24"] = {
      "states": pm.states,
      "machine_sha256": pm.sha256,
  }
  report["simulations"]["odd_perfect_24"] = odd_perfect_sim
  if verbose:
    print(
        f"[PASS] Odd perfect 24 ({pm.states} states, SHA-256 {pm.sha256[:16]}...):"
        f" {odd_perfect_sim['trials_verified']} trial starts verified on the blank tape"
        f" ({odd_perfect_sim['steps_simulated']:,} steps, up to N ="
        f" {odd_perfect_sim['last_number']}); planted N = 3..40 halt in V exactly for"
        f" {odd_perfect_sim['planted_halts']}"
    )

  # Fermat: table, SHA-256, Lean definitions, and simulation.
  fspec = FERMAT_21
  fm_text = (ROOT / str(fspec["path"]) / "machine.txt").read_text(encoding="utf-8")
  assert sha256_bytes(fm_text.encode("utf-8")) == fspec["table_file_sha256"], (
      "fermat_21 table file SHA-256 mismatch"
  )
  fm = parse_canonical_machine(fm_text)
  assert fm.states == fspec["states"], f"fermat_21 state count mismatch: {fm.states}"
  assert fm.sha256 == fspec["machine_sha256"], (
      f"fermat_21 machine SHA-256 mismatch: {fm.sha256}"
  )
  for lean_path in (fspec["lean_file"], fspec["challenge_path"]):
    assert (
        parse_lean_machine_def(
            (ROOT / str(lean_path)).read_text(encoding="utf-8"),
            str(fspec["lean_def"]),
            expected_table_path=f"{fspec['path']}/machine.txt",
        ).table
        == fm.table
    ), f"{lean_path} fermat_21 table mismatch"
  assert "theorem halts_fermat21_iff_exists_fermat_prime" in (
      ROOT / "Challenge.lean"
  ).read_text(encoding="utf-8")
  fermat_sim = verify_fermat_21(fm, steps)
  report["candidates"]["fermat_21"] = {
      "states": fm.states,
      "machine_sha256": fm.sha256,
  }
  report["simulations"]["fermat_21"] = fermat_sim
  if verbose:
    print(
        f"[PASS] Fermat 21 ({fm.states} states, SHA-256 {fm.sha256[:16]}...):"
        f" {fermat_sim['checkpoints']} checkpoints verified on the blank tape"
        f" ({fermat_sim['steps_simulated']:,} steps, up to m = {fermat_sim['last_m']});"
        f" planted Fermat primes {fermat_sim['planted_halts']} halt at N(0)"
    )

  # 5. Concrete blank-tape lockstep simulations
  gb_ref_sim = extract_goldbach_chk0(
      baseline_machines["goldbach"], steps, is_candidate=False
  )
  gb_cand_sim = extract_goldbach_chk0(
      cand_machines["goldbach_21"], steps, is_candidate=True
  )
  common_gb = min(
      len(gb_ref_sim["checkpoints"]), len(gb_cand_sim["checkpoints"])
  )
  assert common_gb >= 15
  for i in range(common_gb):
    _, r_even = gb_ref_sim["checkpoints"][i]
    _, c_even = gb_cand_sim["checkpoints"][i]
    assert (
        r_even == c_even == 2 * i + 4
    ), f"Goldbach stage checkpoint {i} mismatch: {r_even} vs {c_even}"
  report["simulations"]["goldbach_21"] = {
      "steps_simulated": steps,
      "checkpoints_matched": common_gb,
      "ref_visited_states": gb_ref_sim["visited_states"],
      "cand_visited_states": gb_cand_sim["visited_states"],
      "ref_steps_at_checkpoint": gb_ref_sim["checkpoints"][common_gb - 1][0],
      "cand_steps_at_checkpoint": gb_cand_sim["checkpoints"][common_gb - 1][0],
  }
  if verbose:
    print(
        f"[PASS] Goldbach 21 stage simulation ({steps:,} steps):"
        f" {common_gb}/{common_gb} even stages `2w+4` match 1-to-1;"
        f" {gb_cand_sim['visited_states']}/21 candidate states visited"
    )

  gb19_sim = verify_goldbach_19(cand_machines["goldbach_19"], steps)
  gb19_ckpts = gb19_sim["checkpoints"]
  common_gb19 = min(len(gb_ref_sim["checkpoints"]), len(gb19_ckpts))
  assert common_gb19 >= 19
  for i in range(common_gb19):
    _, r_even = gb_ref_sim["checkpoints"][i]
    _, c_even = gb19_ckpts[i]
    assert (
        r_even == c_even == 2 * i + 4
    ), f"Goldbach 19 stage checkpoint {i} mismatch: {r_even} vs {c_even}"
  report["simulations"]["goldbach_19"] = {
      "steps_simulated": steps,
      "boot_step": gb19_sim["boot_step"],
      "checkpoints_matched": common_gb19,
      "cand_visited_states": gb19_sim["visited_states"],
      "cand_visited_edges": gb19_sim["visited_edges"],
      "cand_steps_at_checkpoint": gb19_ckpts[common_gb19 - 1][0],
  }
  if verbose:
    print(
        f"[PASS] Goldbach 19 stage simulation ({steps:,} steps):"
        f" boot at t=50 + {common_gb19}/{common_gb19} even stages `2w+4` match 1-to-1;"
        f" {gb19_sim['visited_states']}/19 states visited; planted (1, q) halts in 2 steps"
    )

  for extra_id, boot_step, boot_state in (
      ("zf", None, None),
      ("zf_393", 39773, 99),
      ("riemann", None, None),
      ("riemann_120", None, None),
  ):
    em = baseline_machines[extra_id]
    tape: dict[int, int] = {}
    q = 0
    head = 0
    boot_ok = False
    for t in range(steps):
      if boot_step is not None and t == boot_step:
        boot_ok = (q == boot_state)
      tr = em.table[q][tape.get(head, 0)]
      assert tr is not None and tr.next_state is not None, (
          f"{extra_id} unexpectedly halted at step {t}"
      )
      if tr.write:
        tape[head] = 1
      else:
        tape.pop(head, None)
      head += tr.direction
      q = tr.next_state
    if boot_step is not None and steps >= boot_step:
      assert (
          boot_ok
      ), f"{extra_id} did not reach boot state {boot_state} at step {boot_step}"
    report["simulations"][extra_id] = {
        "steps_simulated": steps,
        "boot_step_verified": boot_step if boot_step is not None else None,
        "final_state": q,
        "final_head": head,
        "nonzero_cells": len(tape),
    }
    if verbose:
      detail = (
          f"boot checkpoint at t={boot_step:,} (`state {boot_state}`) verified; "
          if boot_step is not None
          else f"state={q}, head={head}; "
      )
      print(
          f"[PASS] {extra_id} blank-tape simulation ({steps:,} steps):"
          f" {detail}{len(tape)} active cells"
      )

  elapsed = time.perf_counter() - t0
  report["elapsed_seconds"] = round(elapsed, 3)
  if verbose:
    print("=" * 78)
    print(
        f"ALL FIRST-PRINCIPLES VERIFICATION CHECKS PASSED IN {elapsed:.2f}s"
        " (EXIT 0)"
    )
    print("=" * 78)
  return report


def main() -> int:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument(
      "--steps",
      type=int,
      default=250_000,
      help=(
          "Number of blank-tape simulation steps per machine (default: 250000)."
      ),
  )
  parser.add_argument(
      "--json",
      type=pathlib.Path,
      default=None,
      help="Optional path to write structured verification report JSON.",
  )
  args = parser.parse_args()
  report = run_verification(steps=args.steps, verbose=True)
  if args.json is not None:
    args.json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
  return 0


if __name__ == "__main__":
  sys.exit(main())
