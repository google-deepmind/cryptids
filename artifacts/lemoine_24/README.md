# 24-state Lemoine machine

This binary Turing machine has **24 states** and 47 defined transitions. It halts only in state
`21` reading `0`, its one undefined cell. It starts in state `0` on the blank tape. Lean proves
that it halts if and only if Lemoine's conjecture is false, i.e. if some odd integer `n ≥ 7`
cannot be written as `p + 2 * q` with `p` and `q` prime. Proofs:
[`Cryptids/Lemoine24.lean`](../../Cryptids/Lemoine24.lean) and
[`Cryptids/Semantics/Lemoine24.lean`](../../Cryptids/Semantics/Lemoine24.lean).

The machine and its Lean proofs were obtained by Alex Gu with an internal agent harness using
Claude Opus 5.5.

Earlier machines for the same conjecture: [`lemoine_25`](../lemoine_25/README.md) (Anas
Elghoudane, 25 states, Lean proof in this repository) and Charlie Reams's 54-state machine.

## How it works

Everything is in unary. A candidate pair `(a, b)` with `a + b = n` is `0 1^(a+1) 0 1^(b+1) 0`
with the head on the leftmost `1` in state `21`. Stage `n` starts at `(n - 1, 1)` and moves the
separator one cell left per pair, so it scans `a = n - 1, n - 2, …, 0`. Both `(x, n - x)` and
`(n - x, x)` are scanned, and for odd `n` one block is odd and the other even, so it is enough
to accept exactly the pairs where the left block is an odd prime and the right block is twice a
prime.

* **Kernel.** The counter-tape trial-division kernel of [`goldbach_21`](../goldbach_21/README.md)
  (states `0`–`20`, with `0` and `10` swapped in this table), with one extra cell between
  rounds (state `22`), so the divisor goes up by `2` each round. The left block is entered in
  state `21` and tries `3, 5, 7, …`; the right block is entered in state `1`, which skips one
  more cell, and tries `4, 6, 8, …`. A block passes when the last round lands exactly on its end
  (state `6` reading the `0` after it); when a divisor divides, or when the next divisor would
  pass the end (state `22` reading `0`), it fails (state `14` reading the `0` before it). So the
  left test passes exactly on odd primes and the right test exactly on twice a prime.
* **Outer loop.** A failed pair moves the separator one cell left (`14`, `16`, `10`, `5`, `17`).
  A passing left block hands over to the right block (`6`, `7`, `20`, `1`). A passing pair fills
  the separator, writes a single `1` two cells after the right block and goes through the
  failure path once more, which gives `(n + 1, 1)`, the start of stage `n + 2`. At `a = 0` the
  failure path erases the last cell of the left block and state `21` reads `0`: halt.
* **Start.** In the loop, the cell to the left of state `13` reading `0` always holds a `1`. A
  24th state `23` sits on that transition and copies state `14` when it reads `1`; reading `0`,
  which happens only on the blank tape, it writes `1` and enters the fill state `9`. After 110
  steps the tape is `(6, 1)`, the start of stage `7`.

In the bbchallenge standard text format (states `0`–`23` written `A`–`X`):

```
1RL1RA_0RJ1RV_1RP1LC_0LO1RE_0LO1RW_1LQ1RF_0RH0LH_1LK1LU_1RB0LI_1RJ0RA_0LN0RF_0LM0LS_1LN1LM_1LX0LC_1LQ1LO_1RD1RP_0RK0LR_0RV1LR_1LT1LS_0LU0LI_0RB0LU_---1RD_0LO1RG_1LJ1LO
```

## Review entry points

- [`Lemoine24.lean`](../../Cryptids/Lemoine24.lean): the kernel rounds (`cfg6_dvd`,
  `cfg6_ndvd`, `cfg6_zero`) and their outcome (`KP`, `cfg6_eval`), what the two tests decide
  (`KP_one_iff`, `KP_two_iff`, `left_eval`, `right_eval`), the pair steps (`left_fail`,
  `left_pass`, `right_fail`, `right_pass`), a stage (`search`), the start (`boot_110`),
  `halts_lemoine24_iff`, `candidate_equivalent` and `candidate_fewer_states`.
- [`Semantics/Lemoine24.lean`](../../Cryptids/Semantics/Lemoine24.lean):
  `halts_candidate_iff_exists_counterexample` and `halts_candidate_iff_not_lemoine`.

`halts_lemoine24_iff`, `candidate_equivalent` and
`Semantics.halts_candidate_iff_exists_counterexample` use only `propext` and `Quot.sound`;
`candidate_fewer_states` uses no axioms.

## Verification

`python3 verify.py` simulates the machine on the blank tape and checks the whole tape at every
pair (state `21` on the leftmost `1`) against the model above: the first at step 110 (`(6, 1)`),
then each next pair. It also checks that prepared pairs `(0, b)` halt in state `21` after 10
steps and that prepared pairs move to the expected next pair.
