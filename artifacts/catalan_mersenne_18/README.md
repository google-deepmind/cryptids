# `catalan_mersenne_18`: 18-State Turing Machine for the Catalan–Mersenne Conjecture

This artifact contains an 18-state, 2-symbol blank-tape Turing machine (`machine.txt`) that halts if and only if the **Catalan–Mersenne conjecture** (Eugène Catalan, 1876) is false: starting from $c_0 = 2$ and iterating $c_{n+1} = 2^{c_n} - 1$, some term $c_n$ is composite.

## Conjecture

The Catalan–Mersenne sequence is defined by

$$c_0 = 2, \qquad c_{n+1} = 2^{c_n} - 1.$$

The first five terms $c_0 = 2$, $c_1 = 3$, $c_2 = 7$, $c_3 = 127$, and $c_4 = 2^{127} - 1$ are all prime (Lucas 1876); whether $c_5 = 2^{2^{127} - 1} - 1$ is prime or composite is a classic open problem in number theory.

## Machine Overview

- **States / Symbols:** `18` states (`0`–`17`), `2` symbols (`0`, `1`), standard blank-tape start in state `0`.
- **Unique halting transition:** `(14, 0) = ---` (`34/35` defined transitions are visited during the blank-tape run; `(9, 0)` is an unreachable wildcard).
- **`bbchallenge` RLE:** `1LB1LA_1LC0RE_0RO0RD_0LB1RD_1LA1RE_0LO1LF_0RQ0LG_1RH1RI_0LC0LJ_0RJ1LR_1RQ0LK_1RL0RM_1RN1RM_0LF0LP_---1RH_1LK1LP_0RL1LG_0LG0LR`
- **SHA-256 (`machine.txt`):** `0b47aae8523036f40aec5708d6291436a3095ba06a262953bac58fdcd7015d7a`

### Architecture

1. **3-Step Zero-State Self-Boot:** Started in state `0` (`B`) on the all-blank tape, the machine writes `11` and enters state `14` on the leftmost `1` at step `3`, immediately testing `c_0 = 2`.
2. **13-State Single-Zero-Safe Primality Kernel (states `5`–`17`):** Compresses `goldbach_19`'s 14-state primality kernel by 1 state (`14 → 13`) by leaving the internal zero unfilled on `5(0) → 0L14` and folding the two-step advance into `7(0) → 1R7, 7(1) → 1R8`. Given `0^∞ [14:1] 1^(p-1) 0^∞` for any `p ≥ 2`, it halts at `(14, 0)` if `p` is composite and exits at `0^∞ 1^p [8:0] 0^∞` if `p` is prime.
3. **5-State `p ↦ 2^p - 1` Outer Engine (states `0`–`4`):** Upon prime exit `8(0) → 0L2`, states `0` (`B`), `1` (`C`), `2` (`D`), `3` (`G`), and `4` (`A`) iterate `y ↦ 2y + 1` for `p` rounds starting from `y = 0` (`1^k 0 1^y ↦ 1^(k-1) 0 1^(2y+1)`), shifting the separator left by one cell on every round without bridge states. When `k = 0`, `2(0) → 0R14` enters the primality kernel on `1^(2^p - 1)`.

## Blank-Tape Milestones

| Stage | Term $c_n$ | Primality Entry Step | Prime Confirmation Step |
| :---: | :---: | :---: | :---: |
| `0` | `2` | `3` | `5` |
| `1` | `3` | `17` | `34` |
| `2` | `7` | `73` | `318` |
| `3` | `127` | `11,009` | `1,158,748` |

## Formal Proofs

- [`Cryptids/CatalanMersenne18.lean`](../../Cryptids/CatalanMersenne18.lean) — Constructive (`["propext", "Quot.sound"]`) proof of `Halts catalanMersenne18 ↔ ∃ n, ¬ IsPrime (catalanMersenne n)`.
- [`Cryptids/Semantics/CatalanMersenne18.lean`](../../Cryptids/Semantics/CatalanMersenne18.lean) — Constructive `Halts catalanMersenne18 ↔ ∃ n, ¬ (catalanMersenne n).Prime` and classical `Halts catalanMersenne18 ↔ ¬ CatalanMersenneConjecture`.
