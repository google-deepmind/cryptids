# 24-state odd perfect number machine

This binary Turing machine has **24 states** and 47 defined transitions. It halts only in state
`21` (`V`) reading `0`, its one undefined cell. It starts in state `0` (`A`) on the blank tape.
Lean proves that it halts if and only if an odd perfect number exists, i.e. if some odd `n` is
the sum of its proper divisors.

The machine was found by GPT 6.2 Astra and published by Pascal Ochem (November 2026;
[`opn24.py`](https://www.lirmm.fr/~ochem/opn/opn24.py)), together with a Lean proof
([`OddPerfect24.lean`](https://www.lirmm.fr/~ochem/opn/OddPerfect24.lean)). Adam R Sophie has
another Lean proof of it
([`adamrsophie/OddPerfectNumber`](https://github.com/adamrsophie/OddPerfectNumber), November
2026). The Lean proof in this repository is a separate one, by Daniel Veljjanoski with Claude
(Anthropic) as assistant, first published in
[`veljjanoski/odd-perfect-machine`](https://github.com/veljjanoski/odd-perfect-machine).

Earlier machines for the same conjecture, both with Lean proofs:

- Joseph Jabbour and Ralph Razzouk, 29 states ([`ralphrazzouk/busybeaver`](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/oddperfect), September
  2026; 30-, 34- and 43-state versions before it). It tests odd numbers only, with a budget
  from which the proper divisors are subtracted.
- Charlie Reams, 37 states ([`calr3/tinycryptids`](https://github.com/calr3/tinycryptids/tree/main/oddperfect), October 2026), an exact SAT merge of
  a 50-state design. A hole walks cyclically through the block of the candidate divisor to
  test divisibility, and a second hole counts the divisor sum.

## How it works

Everything is in unary. The machine tests the odd numbers `N = 5, 7, 9, …` in turn, each by
the trials `m = 2, …, N`. States `0`–`23` are `A`–`X`. At the start of trial `m` the tape is
`1^s 0 1^r 0 1^a 0 F`: a budget `1^s 0 1^r` with `s + r = N`, where `s` is the sum of the
divisors `d` of `N` with `d < m`; a block `1^a` with `a + m = N`; and a field
`F = 0 1^(m - 1)` of `m` cells, whose `0` is the hole. The head is on the last cell of `1^a`
(on the separator before it when `a = 0`), in state `T`.

* **Walk** (`T`, `B`–`H`): for each cell of `1^a` the hole moves one cell to the right, or from
  the last cell of `F` back to the first, so it ends on the first cell exactly when `m ∣ a`,
  i.e. when `m ∣ N`.
* **Choice** (`I`, `J`): if the hole is not on the first cell, `J` fills it, and `S`, `A` move
  the separator one cell to the left: `1^a` loses its last cell and the old separator is the
  hole of trial `m + 1`.
* **Charge** (`K`–`S`): if `m ∣ N`, `m` units pass from `1^r` to `1^s`, one for each cell of
  `F`, while the hole moves along `F`; then `S`, `A` start trial `m + 1`.
* **Failed charge** (`U`, `V`, `W`, `X`): a unit that finds `1^r` empty ends the trials of `N`.
  If `1^a` is empty (`m = N`) and the failed unit is the first of the charge, then `s = N`:
  the proper divisors of `N` add up to `N`, and `V` reads `0`, the one undefined cell.
  Otherwise `N` is not perfect: `V` (if `1^a` is empty) or `W` (if not), then `X` and the
  restart write the tape of the first trial of `N + 2`. `W` and `U` reading `1` run only when
  a charge fails before `m = N`, which happens exactly for an abundant `N`; the first odd one
  is `945`.
* **Start**: from the blank tape the machine reaches the first trial of `N = 5` after 125
  steps (`T` entered from `A`; `opn24.py` counts 129 steps, up to `B` four steps later),
  through states of the loop; no state or cell is used for the start only. The
  numbers `1` and `3` are not tested, and neither is perfect.

In the bbchallenge standard text format:

```
1RO0LT_0RI0RC_0RD1RC_1RE1RD_0LG0LF_0LH1LF_0RE1LG_1RB1LH_0LK1RJ_1LS1RJ_0LL1LK_0LM1LL_1RN1LM_0RU0RO_0RP1RO_0RQ1RP_1RR1RQ_0LS0LK_0LA1LS_0RB1LT_0RV0RW_---1RX_1RX1RW_1LK1RX
```

## Review entry points

- [`OddPerfect24.lean`](../../Cryptids/OddPerfect24.lean): the machine (loaded from
  `machine.txt`), `start` (the first 125 steps), the walk, choice, charge and failed-charge
  lemmas, `trials` and `number` (the outcome for one `N`), `reach`, and
  `halts_iff_exists_sig : Halts oddPerfect24 ↔ ∃ n, Odd n ∧ sig n n = n`, where `sig` is a
  divisor sum defined by recursion. It uses only `propext` and `Quot.sound`;
  `halts_iff_exists_odd_perfect` turns it into Mathlib's `Nat.Perfect`.
- [`Semantics/OddPerfect24.lean`](../../Cryptids/Semantics/OddPerfect24.lean):
  `halts_oddPerfect24_iff_exists_divisorSum` (with `divisorSumBelow` of `Propositions.lean`,
  without `Classical.choice`), `halts_oddPerfect24_iff_exists_odd_perfect` and
  `halts_oddPerfect24_iff_not_oddPerfect`.

## Verification

`python3 verify.py` runs the first 125 steps from the blank tape, then checks the whole tape
and the head at every later trial start (`T` entered from `A`) against the trial layout above,
with `s`, `r` and `a` taken from a model written from the definition; the default
`--steps 250000` covers 431 trial starts, up to `N = 43`. From planted first trials of every
`N` with `3 ≤ N ≤ 40`, the machine halts in state `21` exactly for the perfect numbers `6` and
`28`, and otherwise reaches the first trial of `N + 2`. Together these runs use all 47 defined
transitions.
