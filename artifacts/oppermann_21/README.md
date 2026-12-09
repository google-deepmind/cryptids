# 21-state Oppermann machine

This binary Turing machine has **21 states** and 41 defined transitions. It halts only in state
`20` (`X`) reading `0`, its one undefined cell. It starts in state `0` (`K`) on the blank tape.
Lean proves that it halts if and only if Oppermann's conjecture is false, i.e. if some `n ≥ 2` has
no prime strictly between `n^2 - n` and `n^2`, or none strictly between `n^2` and `n^2 + n`.

The machine was designed by Daniel Veljjanoski, with Claude (Anthropic) as assistant (December
2026). It is the walker and block logic of [`oppermann_22`](../oppermann_22/README.md), by the same
author, around a smaller primality test: the 12-state core of
[`Core12.lean`](../../Cryptids/Core12.lean), shared with [`legendre_20`](../legendre_20/README.md).
The core is a variant of the 14-state primality kernel of [`goldbach_19`](../goldbach_19/README.md)
by Teruhashisama. Twenty of the core's 21 cells are cells of that kernel; the one new cell is
`K : 1 → 1 R D`, so the divisors run downward and the test has a single exit. That kernel builds on
the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
`goldbach_25`, and [`goldbach_21`](../goldbach_21/README.md) by Maxence Faldor and Moritz Firsching.

Earlier machines for the same conjecture, all with Lean proofs:

- [`oppermann_22`](../oppermann_22/README.md), 22 states, in this repository (November 2026).
- Joseph Jabbour and Ralph Razzouk, 28 states ([`ralphrazzouk/busybeaver`](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/oppermann), September
  2026).
- Charlie Reams, 45 states ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/oppermann), November
  2026).

All of them walk the blocks between consecutive quarter-squares `⌊j²/4⌋`, as this machine does.

## How it works

Everything is in unary. The tape holds, left to right, a block of `m` ones for the number under
test, a separator `0`, a flag cell, and a walker area of ones with one hole. The tape left of
the block stays blank. States `0`–`20` are
`K, D, M, G, H, I, L, F, B, A, N, E, V, AP, A1, S0, WB, WC, WC2, Z1, X`; the first twelve
(`K`–`E`) are the core, under the state letters of the `goldbach_19` kernel.

* **Test** (the core): entered by `D` on the last `1` of the block. It ends with `K` reading a
  `0`: on the cell left of the block if `m` is prime, with the block unchanged; inside the
  block if `m` is composite.
* **Next number** (`K` reading `0`, and `V`): `K` writes a `1` there, so the block is `m + 1`
  in both cases; `V` reads the cell on its left: a blank after a prime, a `1` after a composite.
* **Walker** (`WB`, `WC`, `WC2`, `Z1`): `WB` runs right to the hole and fills it, `WC` steps one
  cell left, `WC2` opens a hole on the next cell left, `Z1` runs back, and `D` is on the last
  `1` of the block again. So the hole moves two cells per number.
* **Prime** (`AP`): `AP` runs right over the block and the separator; with the flag clear, `WB`
  sets it first. **Composite** (`A1`, `S0`): `A1` runs right over the block and `S0` steps over
  the flag cell. Then the walker moves the hole. No number is tested twice.
* **Blocks**: block `j` is `⌊j²/4⌋, …, ⌊(j+1)²/4⌋ - 1`. Block `2n` is `n^2, …, n^2 + n - 1` and
  block `2n + 1` is `n^2 + n, …, (n + 1)^2 - 1`; the first number of a block is not prime (from
  block `4` on), so the block holds the same primes as the open half-interval of the
  conjecture. It starts with the flag clear and `j - 1` ones in the walker area; the blank
  beyond them is the hole. With the flag set when the hole reaches the left end, the flag is
  cleared and the walker area has `j` ones, the start of block `j + 1`.
* **Halt**: with the flag clear and `j` odd, the hole is at the left end at the last number of
  the block, a composite; `WC` reads the flag, `X` reads the separator, and `X` reading `0` is
  undefined. With the flag clear and `j` even, the hole moves one cell only and the machine
  halts one number later, at the first number of the next block, which is not prime.
* **Start**: `K` on the blank tape. After 31 steps the machine is at the test of `2` with the
  flag clear and two ones in the walker area, the start of block `3` (the numbers `2, 3`). The
  cell `E` reading `0` is used only there. The half-intervals of `n = 2, 3` hold the primes
  `3, 5, 7, 11`.

In the bbchallenge standard text format (states `0`–`20` written `A`–`U`):

```
1LM1RB_0LB0LL_0RD1LI_1RD0RE_1RF1RE_0LJ0LG_1LH1LG_1RC0LH_0RC0LI_1LA1LJ_0LI0LK_1LA1LK_0RN1RO_0RQ1RN_0RP1RO_0RQ1RQ_1LR1RQ_0LU1LS_0RS0LT_0LB1LT_---1RN
```

## Review entry points

- [`Core12.lean`](../../Cryptids/Core12.lean): the core (`Core M`, its 21 cells) and its
  lemmas `Core.test_prime` and `Core.test_composite`, for any machine that contains it.
- [`Oppermann21.lean`](../../Cryptids/Oppermann21.lean): the machine (loaded from
  `machine.txt`), `core : Core oppermann21`, the start (`start_ev`), the states outside the
  core, the event lemmas, the blocks, the quarter-squares `qs`, and `halts_oppermann21_iff`.
- [`Semantics/Oppermann21.lean`](../../Cryptids/Semantics/Oppermann21.lean):
  `halts_oppermann21_iff_exists_gap` (without `Classical.choice`) and
  `halts_oppermann21_iff_not_oppermann`.

## Verification

`python3 verify.py` simulates the machine on the blank tape: after 31 steps it checks the tape
against the test of `2` (`start_ev`), and then the whole tape at every test event (`D` on a `1`,
not entered from `K`) against the block, separator, flag and walker area of the proof; the
default `--steps 250000` covers 40 test events, up to the number 41, and uses all 41 defined
transitions. It also checks that from prepared tapes at the end of a block in which no prime was
seen the machine halts in state `20` (at once for a block of odd index, one number later for a
block of even index), while with the flag set it goes on to the next block with the expected
tape.
