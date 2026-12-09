# 25-state Lemoine machine (`lemoine_25`)

This binary Turing machine has **25 states** (`0` to `24`) and 49 defined transitions. It halts
only in state `2` reading `0`, its one undefined cell, and starts in state `0` on the all-blank
tape. Lean proves constructively in [`Cryptids/Lemoine25.lean`](../../Cryptids/Lemoine25.lean) and
semantically in [`Cryptids/Semantics/Lemoine25.lean`](../../Cryptids/Semantics/Lemoine25.lean)
that it halts if and only if Lemoine's conjecture is false, i.e. if some odd integer `n >= 7`
cannot be written as `p + 2 * q` with `p` and `q` prime.

The machine and Lean 4 proofs were contributed by Anas Elghoudane, with Gemini as assistant,
reusing the 14-state single-zero-safe primality kernel of [`goldbach_19`](../goldbach_19/README.md).
For comparison, Charlie Reams's earlier Lemoine machine in `calr3/tinycryptids` uses 54 states.

## How it works

1. **Start**: From the all-blank tape in state `0` (corresponding to internal kernel state `7`),
   the machine takes 74 steps to reach `0 1^4 0 1^3 0` with the head on the leftmost `1` in
   state `14`.
2. **Pair representation**: An odd integer `n >= 7` and candidate decomposition `(p, q)` with
   `p + 2 * q = n` (`1 <= p` odd, `2 <= q`) are represented in unary as `0 1^(p+1) 0 1^(q+1) 0`
   with the head at the leftmost `1` in state `14`. The start configuration after boot is `(3, 2)`
   for `n = 7`.
3. **Primality test (`states 0..13`, swapped `0 <-> 7`)**: Reuses the 14-state single-zero-safe
   primality kernel of [`goldbach_19`](../goldbach_19/README.md), with three of its cells changed:
   `(4, 0)`, `(9, 0)`, and the composite exit `(10, 0)`, which now enters state `18`. First `p`
   is tested: if `p = 1`, the machine halts in
   2 steps at `(2, 0)` (no valid `(p, q)` exists for this `n`); if `p` is composite, it exits at
   `(10, 0)`; if `p` is prime, it proceeds across the separator to test `q`. If `q` is composite,
   it also exits at `(10, 0)`; if both `p` and `q` are prime, it reaches `(14, 0)`.
4. **Composite step (`states 15..19`)**: From `(10, 0)` on either composite `p` or composite `q`,
   a 4-state composite controller (`15..18`) and shared left-rewind (`19`) transform `(p, q)` into
   `(p - 2, q + 1)` at `14`, preserving `p + 2 * q = n`. Transition `(15, 0)` is unreached during
   the main search loop and is used during the 74-step blank-tape boot.
5. **Double-prime advance (`states 20..24`)**: From `(14, 0)` when both `p` and `q` are prime,
   states `20..24` rewrite the tape, then the run finishes through the kernel and the
   composite-step states and reaches `(p + 2 * q - 2, 2)` at `14`, advancing `n` to `n + 2`.

In the bbchallenge standard text format (states `0` to `24` written `A` to `Y`):

```
1RI1RA_0RM0LB_---1RD_0RO0LE_0RJ1LN_1RM0LF_1RG0RA_1LK1LH_0LH0LL_0RP1RC_1RS1RJ_1LF1LL_0RG1LB_0LB0LN_0LU0RJ_0LD0RR_0RD0LT_0RS1RR_1LQ1LS_0RO1LT_1LU1LV_0RX1RW_1LU0RW_0RY1RX_1LY0LH
```

SHA-256 of `machine.txt`: `01f7c013d697e0294628970e349fbbf8f863939f0926dbabf780e865290dcce9`.

## Review entry points

- [`Cryptids/Lemoine25.lean`](../../Cryptids/Lemoine25.lean): machine definition, state-swap
  embedding into the `Goldbach19` kernel numbering, boot, composite step, double-prime advance,
  halting on `p = 1`, and `halts_lemoine25_iff` (axioms `propext`, `Quot.sound` only).
- [`Cryptids/Semantics/Lemoine25.lean`](../../Cryptids/Semantics/Lemoine25.lean):
  `halts_lemoine25_iff_exists_counterexample` and `halts_lemoine25_iff_not_lemoine`.

## Verification

`python3 verify.py` checks `machine.txt`, simulates `lemoine_25` from the all-blank tape, checks
the 74-step boot to `(3, 2)` and subsequent `(p, q)` test events, verifies prepared counterexample
pairs `(1, q)` halt, and checks composite and double-prime macro-transitions.
