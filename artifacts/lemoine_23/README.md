# 23-state Lemoine machine (`lemoine_23`)

This binary Turing machine has **23 states** and 45 defined transitions. It halts only in state
`21` reading `0`, its one undefined cell. It starts in state `0` on the blank tape. Lean proves
that it halts if and only if Lemoine's conjecture is false, i.e. if some odd integer `n ≥ 7`
cannot be written as `p + 2 * q` with `p` and `q` prime. Proofs:
[`Cryptids/Lemoine23.lean`](../../Cryptids/Lemoine23.lean) and
[`Cryptids/Semantics/Lemoine23.lean`](../../Cryptids/Semantics/Lemoine23.lean).

The machine and its Lean 4 proofs were contributed by **375612+Gemini**.

Earlier machines for the same conjecture: [`lemoine_24`](../lemoine_24/README.md) (Alex Gu,
24 states), [`lemoine_25`](../lemoine_25/README.md) (Anas Elghoudane, 25 states), and Charlie
Reams's 54-state machine.

## How it works

Everything is in unary. Under the 3-cycle `perm23` (`0 ↦ 10 ↦ 12 ↦ 0`), states `0..22` match
the numbering of `Lemoine24.raw24` (the `goldbach_21` counter-tape kernel `0..20`, left-block
entry `21`, and divisor-step-2 state `22`), eliminating the 24th boot helper state `23` by
merging two half-used outer-loop states and reusing one dead half-slot:

* **22-state steady state (`states 1..22` + `0(1)`).** Rewriting `D(0) = 1L16`, `F(0) = 0L4`,
  `N(0) = 1L5`, `W(0) = 0R5`, and `O(0) = 0L21` removes the need for `Q(0) = 0R0` and `K(1) = 0R5`
  (since `a = 1` now halts cleanly at `21(0)` via `O(0) = 0L21`, and `a = 0` halts directly at
  `21(0)`). The remaining halves `K(0) = 0L13` and `Q(1) = 0L17` merge into the single state
  `16 = [0L13, 0L17]` (with `7(0) = 1L16`), leaving the entire 23rd state `0` unused in the
  steady-state loop.
* **Single-transition boot hook (`0 = [0L1, 1L14]`).** In steady state, `4(0) = 0L0` always
  moves left onto a `1` (`0(1) = 1L14`, copying `14(1)`). On the blank tape starting in state
  `12` (`0` in `lemoine_23`), step `4` hits `0(0) = 0L1` instead, which fills the tape and
  reaches `(6, 1)` (`0 1^7 0 1^2 0`, the start of stage `7`) in **54 steps** (down from 110 in
  `lemoine_24`).
* **Unified failure bounce.** On failure (`22(0) → 0R5` or `13(0) → 1L5`), state `5` scans right
  across the block to `0`, bounces `5(0) → 0L4 → 4(1) → 1R22 → 22(0) → 0R5`, and crosses the right
  block if present before bouncing back in `14` to the separator `0` and shifting it one cell
  left via `21(1) → 3(0) → 16(1) → 17(1)* → 17(0) → 21(1)`.
* **Note on `b = 1`.** Every stage `n = 2w + 7` starts at `(2w + 6, 1)` with `a` even, so
  `LeftOK a` is false and the right test is only ever entered with `b ≥ 2`.

In the bbchallenge standard text format (states `0`–`22` written `A`–`W`):

```
1LN1LA_0RJ1RV_1RP1LC_1LQ1RE_0LK1RW_0LE1RF_0RH0LH_1LQ1LU_1RB0LI_1RJ0RM_0LB1LO_0LA0LS_1RL1RM_1LF0LC_0LV1LO_1RD1RP_0LN0LR_0RV1LR_1LT1LS_0LU0LI_0RB0LU_---1RD_0RF1RG
```

SHA-256 of `machine.txt`: `ed3fd15509fa453ca078f1b34cbfb710bd98bdb5a35a8322adba8cd7e8dfb03f`.

## Review entry points

- [`Cryptids/Lemoine23.lean`](../../Cryptids/Lemoine23.lean): machine definition, `perm23`,
  kernel rounds, unified failure bounce (`failExit_left_to_pair`, `failExit_right_to_pair`),
  `shift_back`, `right_pass`, `search`, `boot_54`, `halts_lemoine23_iff`,
  `candidate_equivalent`, and `candidate_fewer_states`.
- [`Cryptids/Semantics/Lemoine23.lean`](../../Cryptids/Semantics/Lemoine23.lean):
  `halts_candidate_iff_exists_counterexample` and `halts_candidate_iff_not_lemoine`.

`halts_lemoine23_iff`, `candidate_equivalent`, and
`Semantics.halts_candidate_iff_exists_counterexample` use only `propext` and `Quot.sound`;
`candidate_fewer_states` uses no axioms.
