# Transducer Reductions (`TransducerReduction/`)

In a transducer reduction, the tape holds arbitrary words of bits (or short blocks), and each macro-step sends the head sweeping across a long stretch of one side as a small finite-state machine, rewriting symbols as it passes until it hits a stopping pattern or the blank edge.

Each file in this directory formalizes a bidirectional finite-mode word-stack transducer reduction (`HasTransducerReduction` from [`BusyBeaver/Defs/Transducer.lean`](../../../Defs/Transducer.lean)), showing that the machine's blank-tape trajectory enters a closed bidirectional macro-word transducer (`IsValidTransducerModes`, `iterTransducerMacro`) over strict-sub-Kraft block alphabets with a halting-verified exit gate and unbounded sweeps in both directions.

## Contents

This directory holds **`12` `HasTransducerReduction` `BB(6)` holdout problems** (all novel `HasTransducerReduction` proofs).

## Machines (12 Total)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | State Space / Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RAHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RAHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH.lean) |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RAHHH.lean`](./M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RAHHH.lean) |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH.lean`](./M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH.lean) |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH.lean`](./M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH.lean) |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LAHHH.lean`](./M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LAHHH.lean) |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH.lean`](./M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LAHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LAHHH.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LBHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LBHHH.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LBHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LBHHH.lean) |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` | Ours (Novel) | `HasTransducerReduction` | Bidirectional finite-mode word-stack transducer | [`M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LDHHH.lean`](./M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LDHHH.lean) |

## Lifts (3 Total: 0 `IsHalt`, 3 `IsNotHalt`)

Machines from this reduction class with resolved halting or non-halting proofs (`2` direct lifts, `1` standalone/co-occurring). All `3` multi-shard pure-kernel proofs are omitted for repository size and CI limits.

| Machine (`bbchallenge` RLE) | Outcome | Lift | Ref | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- |
| `1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA` | `IsNotHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#54](https://github.com/ccz181078/busycoq/pull/54) | Omitted&nbsp;(multi-shard) |
| `1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF` | `IsNotHalt` | Direct&nbsp;(reduction) | [`busycoq`&nbsp;#54](https://github.com/ccz181078/busycoq/pull/54) | Omitted&nbsp;(multi-shard) |
| `1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA` | `IsNotHalt` | Standalone | [`busycoq`&nbsp;#43](https://github.com/ccz181078/busycoq/pull/43) | Omitted&nbsp;(multi-shard) |
