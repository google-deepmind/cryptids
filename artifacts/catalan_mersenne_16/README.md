# `catalan_mersenne_16`: 16-State Turing Machine for the Catalan–Mersenne Conjecture

This artifact contains a 16-state, 2-symbol blank-tape Turing machine (`machine.txt`) that halts
if and only if the **Catalan–Mersenne conjecture** (Eugène Catalan, 1876) is false: starting from
$c_0 = 2$ and iterating $c_{n+1} = 2^{c_n} - 1$, some term $c_n$ is composite. It reduces the
18-state baseline [`catalan_mersenne_18`](../catalan_mersenne_18/README.md) by **2 states**
(`18 → 16`, `-11.11%`).

## Machine Overview

- **States / Symbols:** `16` states (`0`–`15`), `2` symbols (`0`, `1`), standard blank-tape start
  in state `0`.
- **Unique halting transition:** `(15, 1) = ---` (`31/31` defined transitions and `16/16` states
  are visited during the blank-tape run; zero unreachable transitions).
- **`bbchallenge` standard format:**
  `1RB1RA_1RC0LE_0LF0LD_0RB1LD_1RA1LE_0RG1LL_1RG0RH_1RI1RH_0LM0LJ_1LK1LJ_1RF0LK_0RF0LL_0LN1LM_0LP1LO_0LL0LO_0RD---`
- **SHA-256 (`machine.txt`):**
  `43242b1fb60ec6f0c7b5238e065f8f47e35d855472a61fc1232a29187c0875ee`

### Architecture (`18 → 16` States)

1. **2-Step Zero-State Self-Boot:** Started in state `0` on the all-blank tape, the machine writes
   `11` and enters state `2` (`D'`) on the blank cell immediately right of `11` at step `2`,
   testing $c_0 = 2$.
2. **11-State Composite-Halting Downward Primality Core (`states 5..15`):** Compresses the
   12-state downward trial-division core of [`Cryptids/Core12.lean`](../../Cryptids/Core12.lean)
   by eliminating states `qD` and `qE`:
   - At the end of a divisor round, `12` (`qA`) leaves the marker cell as `0` (`0 → 0L 13`)
     instead of filling and immediately re-opening it.
   - When the counter cell left of the marker is `1` (not divisible), `13` (`qK`) steps directly
     into the counter eraser `14` (`1 → 1L 14`), preserving the new marker cell in place.
   - When the counter cell left of the marker is `0` (divisible), `13` transitions to `15`
     (`0 → 0L 15`), which halts at `(15, 1) = ---` if a proper divisor $d \ge 2$ divided $p$ and
     exits at `(15, 0) → 0R 3` on cell `-1` with `0 0 1^(p-1)` to its right when $p$ is prime.
   - Stage entry `2(0) → 0L 5` enters `qM` directly on the rightmost `1` of `1^p`, setting up the
     initial divisor $d = p - 1$ without dedicated entry states.
3. **5-State Mirrored `p ↦ 2^p - 1` Outer Engine (`states 0..4`):** From prime exit
   `[15:0] 0 0 1^(p-1)`, three steps `15(0) → 3(0) → 1(0)` initialize `dCfg 1 (p - 1)`
   (`1 [2:1] 1^(p-2)`), and `states 0..4` iterate $y \mapsto 2y + 1$ for $p - 1$ leftward-growing
   rounds ($2^{p-1}(1 + 1) - 1 = 2^p - 1$), arriving directly at `1^(2^p - 1) [2:0]`.

## Blank-Tape Milestones

| Stage | Term $c_n$ | Stage Entry (`state 2` on `0`) | Prime Exit (`state 15` on `0`) |
| :---: | :---: | :---: | :---: |
| `0` | `2` | `2` | `13` |
| `1` | `3` | `23` | `57` |
| `2` | `7` | `94` | `408` |
| `3` | `127` | `11,097` | `1,175,345` |

## Formal Proofs

- [`Cryptids/CatalanMersenne16.lean`](../../Cryptids/CatalanMersenne16.lean) — Zero-axiom proof of
  `candidate_fewer_states` (`16 < 18`) and constructive (`["propext", "Quot.sound"]`, zero
  `Classical.choice`) proofs of `halts_catalanMersenne16_iff` and
  `candidate_equivalent : Halts candidate ↔ Halts reference`.
- [`Cryptids/Semantics/CatalanMersenne16.lean`](../../Cryptids/Semantics/CatalanMersenne16.lean) —
  Constructive `Halts candidate ↔ ∃ n, ¬ (catalanMersenne n).Prime` and classical
  `Halts candidate ↔ ¬ CatalanMersenneConjecture`.
