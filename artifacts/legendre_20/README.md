# 20-state Legendre machine

This binary Turing machine has **20 states** and 39 defined transitions. It halts only in state
`19` (`X`) reading `0`, its one undefined cell. It starts in state `0` (`A`) on the blank tape.
Lean proves that it halts if and only if Legendre's conjecture is false, i.e. if some `n ≥ 1` has
no prime strictly between `n^2` and `(n + 1)^2` (one of Landau's four problems, 1912).

The machine was designed by Daniel Veljjanoski, with Claude (Anthropic) as assistant (December
2026). It is the interval logic of [`legendre_21`](../legendre_21/README.md), by the same author,
around a smaller primality test: the 12-state core of [`Core12.lean`](../../Cryptids/Core12.lean).
The core is a variant of the 14-state primality kernel of [`goldbach_19`](../goldbach_19/README.md)
by Teruhashisama. Twenty of the core's 21 cells are cells of that kernel; the one new cell is
`K : 1 → 1 R D`, so the divisors run downward and the test has a single exit. That kernel builds on
the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
`goldbach_25`, and [`goldbach_21`](../goldbach_21/README.md) by Maxence Faldor and Moritz Firsching.

Earlier machines for the same conjecture, all with Lean proofs:

- [`legendre_21`](../legendre_21/README.md), 21 states, in this repository (November 2026).
- Joseph Jabbour and Ralph Razzouk, 26 states ([`ralphrazzouk/busybeaver`](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/legendre), September
  2026).
- Charlie Reams, 44 states ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/legendre), November
  2026).

## How it works

Everything is in unary. The tape holds, left to right, a block of `m` ones for the number under
test, a separator `0`, a flag cell, and a walker area of ones with one hole. The tape left of
the block stays blank. States `0`–`19` are
`A, D, M, G, H, I, L, F, B, K, N, E, V, AP, A1, S0, WB, WC, Z1, X`; the first twelve
(`A`–`E`) are the core, under the state letters of the `goldbach_19` kernel.

* **Test** (the core): entered by `D` on the last `1` of the block. It ends with `K` reading a
  `0`: on the cell left of the block if `m` is prime, with the block unchanged; inside the
  block if `m` is composite.
* **Next number** (`K` reading `0`, and `V`): `K` writes a `1` there, so the block is `m + 1`
  in both cases; `V` reads the cell on its left: a blank after a prime, a `1` after a composite.
* **Composite** (`A1`, `S0`, and the walker `WB`, `WC`, `Z1`): `A1` runs right over the block,
  `S0` steps over the flag cell, `WB` runs to the hole and fills it, `WC` opens a hole one cell
  further left, `Z1` runs back, and `D` is on the last `1` of the block again.
* **Prime** (`AP`): `AP` runs right over the block and the separator. With the flag set the
  walker goes on as after a composite. With the flag clear (the first prime of the interval)
  `WB` sets the flag, and `WC` and `X` move the separator one cell left: the block gives its
  last cell to the walker area, so the same prime is tested once more, now with the flag set.
* **Intervals**: interval `n` is `n^2, …, n^2 + 2n`. It starts with the flag clear and `2n`
  ones in the walker area; the blank beyond them is the hole. When the hole reaches the left end
  with the flag set, `WC` clears the flag: the walker area has `2n + 2` ones, the start of
  interval `n + 1`.
* **Halt**: when the hole reaches the left end with the flag clear, at the last number of the
  interval, a composite, no prime was seen; `WC` reads the flag, `X` reads the separator, and
  `X` reading `0` is undefined.
* **Start**: `A` on the blank tape. After 103 steps the machine is at the test of `4` with the
  flag clear and four ones in the walker area, the start of interval `2`; interval `1` (the
  numbers `1, 2, 3`) runs through these steps. The cell `E` reading `0` is used only there.

In the bbchallenge standard text format (states `0`–`19` written `A`–`T`):

```
1LJ1LA_0LB0LL_0RD1LI_1RD0RE_1RF1RE_0LA0LG_1LH1LG_1RC0LH_0RC0LI_1LM1RB_0LI0LK_1LA1LK_0RN1RO_0RQ1RN_0RP1RO_0RQ1RQ_1LR1RQ_1LT0LS_0LB1LS_---0RQ
```

## Review entry points

- [`Core12.lean`](../../Cryptids/Core12.lean): the core (`Core M`, its 21 cells) and its
  lemmas `Core.test_prime` and `Core.test_composite`, for any machine that contains it.
- [`Legendre20.lean`](../../Cryptids/Legendre20.lean): the machine (loaded from `machine.txt`),
  `core : Core legendre20`, the start (`start_ev`), the states outside the core, the event
  lemmas, the intervals, and `halts_iff_no_prime`.
- [`Semantics/Legendre20.lean`](../../Cryptids/Semantics/Legendre20.lean):
  `halts_legendre20_iff_exists_gap` (without `Classical.choice`) and
  `halts_legendre20_iff_not_legendre`.

## Verification

`python3 verify.py` simulates the machine on the blank tape: after 103 steps it checks the tape
against the test of `4` (`start_ev`), and then the whole tape at every test event (`D` on a `1`,
not entered from `K`) against the block, separator, flag and walker area of the proof; the
default `--steps 250000` covers 41 test events, up to the number 39, and uses all 39 defined
transitions. It also checks that from a prepared tape at the end of an interval in which no
prime was seen the machine halts in state `19`, while with the flag set it goes on to the next
interval with the expected tape.
