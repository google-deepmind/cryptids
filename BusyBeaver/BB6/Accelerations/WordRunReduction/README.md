# Word-Run Stack Reductions (`WordRunReduction/`)

<!-- TODO (Marco): Expand overview for word-run stack reductions (`IsWordRunCryptid`). -->

This directory holds **`23` potential cryptids** (`BB(6)` hard holdouts, all novel reductions) whose blank-tape trajectories enter closed invariant-relative word-run stack systems (`IsWordRunCryptid`) with bottom accumulator registers and Kraft–McMillan nowhere-dense half-tape block families defined in [`BusyBeaver/Defs/WordRun.lean`](../../../Defs/WordRun.lean).

## Machines (23 Total: 0 Wiki, 23 Ours)

| Machine (`bbchallenge` RLE) | Origin | Proved Properties | Notes | Lean 4 Proof |
| :--- | :--- | :--- | :--- | :--- |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean`](./M_1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LAHHH.lean) |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean`](./M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean) |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean`](./M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean) |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD.lean`](./M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD.lean) |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean`](./M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean) |
| `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.lean`](./M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC.lean) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH.lean`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LCHHH.lean) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean`](./M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean) |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean`](./M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean) |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean`](./M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean) |
| `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean`](./M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean) |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.lean`](./M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.lean) |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean`](./M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean) |
| `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.lean`](./M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.lean) |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.lean`](./M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.lean) |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean`](./M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean) |
| `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB.lean`](./M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB.lean) |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean`](./M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean) |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean`](./M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.lean) |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.lean`](./M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.lean) |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.lean`](./M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.lean) |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | Ours (Novel) | `IsWordRunCryptid` | Potential cryptid (word-run stack + accumulator registers) | [`M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD.lean`](./M_1RBHHH_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD.lean) |

## Lifts (1 Total: 0 `IsHalt`, 1 `IsNotHalt`)

Machine from this reduction class with a resolved non-halting proof (`1` direct lift). The upstreamed file in [`NonHalt/`](../../NonHalt/) is self-contained.

| Machine (`bbchallenge` RLE) | Outcome | Lift | Ref | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- |
| `1RB0LE_1RC---_1RD1RE_1LA0RF_0RC0LA_0LC0RB` | `IsNotHalt` | Direct&nbsp;(acceleration) | [`busycoq`&nbsp;#44](https://github.com/ccz181078/busycoq/pull/44) | [`M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.lean`](../../NonHalt/M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.lean) |
