# Segmented Half-Tape Reductions (`BB(2, 5)` `SegmentedReduction/`)

This directory formalizes **`32` `BB(2, 5)` potential cryptids** whose blank-tape trajectories
enter closed dynamic schemas over partitioned `≤ 3`-region half-tapes (`IsClosedSegmentedSystem`,
`HasSegmentedReduction`) built from register, word-run, finite-word, and bounded-gadget regions in
[`BusyBeaver/Defs/Segmented.lean`](../../../Defs/Segmented.lean).

This includes [*Bonus Cryptid*](./M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB.lean) (Holdout `#29`, the
1-cell neighbor of *Hydra* analyzed by Daniel Yuan in May 2024 on
[Wiki: `Bonus_Cryptid`](https://wiki.bbchallenge.org/wiki/Bonus_Cryptid)), for which we formalize an
unconditional `HasSegmentedReduction` closure, together with `31` novel segmented reductions across the
canonical 37-holdout list (including the exact conjugate pairs `#16`/`#28` and `#19`/`#23`).

## Machines (32 Total: 1 Wiki, 31 Ours)

| Machine (`bbchallenge` RLE) | Holdout | Origin | Proved Properties | Notes | Lean 4 Proof |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `1RB2LA0RB0LB3LB_2LA4RB3RA0RA---` | `#16` | Ours (Novel) | `HasSegmentedReduction` | Exact conjugate of `#28` (`1RB3LB4LA0LB---_2LA0LA1RB0RA3RA`) | [`M_1RB2LA0RB0LB3LB_2LA4RB3RA0RAHHH.lean`](./M_1RB2LA0RB0LB3LB_2LA4RB3RA0RAHHH.lean) |
| `1RB2LA0RB4LB1RA_1LA3RA1RA---0LA` | `#33` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2LA0RB4LB1RA_1LA3RA1RAHHH0LA.lean`](./M_1RB2LA0RB4LB1RA_1LA3RA1RAHHH0LA.lean) |
| `1RB2LA1LA4RA2LA_0LA3RB3LB2RB---` | `#36` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.lean`](./M_1RB2LA1LA4RA2LA_0LA3RB3LB2RBHHH.lean) |
| `1RB2LA3LA4RA1LA_0LA3LB3RB1RB---` | `#37` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2LA3LA4RA1LA_0LA3LB3RB1RBHHH.lean`](./M_1RB2LA3LA4RA1LA_0LA3LB3RB1RBHHH.lean) |
| `1RB2LA4LA1RA1LA_2LB3RB4RB---2RA` | `#11` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2LA4LA1RA1LA_2LB3RB4RBHHH2RA.lean`](./M_1RB2LA4LA1RA1LA_2LB3RB4RBHHH2RA.lean) |
| `1RB2LA4RA1LA3LA_0LA2RB3RB2LB---` | `#34` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2LA4RA1LA3LA_0LA2RB3RB2LBHHH.lean`](./M_1RB2LA4RA1LA3LA_0LA2RB3RB2LBHHH.lean) |
| `1RB2LA4RA1LA3LA_0LA3RB3LB2RB---` | `#35` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2LA4RA1LA3LA_0LA3RB3LB2RBHHH.lean`](./M_1RB2LA4RA1LA3LA_0LA3RB3LB2RBHHH.lean) |
| `1RB2RA3LA4LA2RB_2LA3RA---0RA1LA` | `#22` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA.lean`](./M_1RB2RA3LA4LA2RB_2LA3RAHHH0RA1LA.lean) |
| `1RB2RA3LA4LA2RB_2LA3RB---0RA1LA` | `#21` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RA3LA4LA2RB_2LA3RBHHH0RA1LA.lean`](./M_1RB2RA3LA4LA2RB_2LA3RBHHH0RA1LA.lean) |
| `1RB2RA3LA4LA2RB_2LA---3LB1RA3RA` | `#20` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RA3LA4LA2RB_2LAHHH3LB1RA3RA.lean`](./M_1RB2RA3LA4LA2RB_2LAHHH3LB1RA3RA.lean) |
| `1RB2RA3LA---2LB_2LA4RA4RB0RB0LA` | `#19` | Ours (Novel) | `HasSegmentedReduction` | Exact conjugate of `#23` (`1RB3LA3LB0RB0LA_2LA4RB1LB1RA---`) | [`M_1RB2RA3LAHHH2LB_2LA4RA4RB0RB0LA.lean`](./M_1RB2RA3LAHHH2LB_2LA4RA4RB0RB0LA.lean) |
| `1RB2RA3LB4LA---_2LA0RB1LA2RB0RA` | `#18` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RA3LB4LAHHH_2LA0RB1LA2RB0RA.lean`](./M_1RB2RA3LB4LAHHH_2LA0RB1LA2RB0RA.lean) |
| `1RB2RA3LB---2LB_2LA0LA4RB0RB1LA` | `#17` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RA3LBHHH2LB_2LA0LA4RB0RB1LA.lean`](./M_1RB2RA3LBHHH2LB_2LA0LA4RB0RB1LA.lean) |
| `1RB2RA4LA1RB4RB_1LB2LA3RA---0LB` | `#14` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RA4LA1RB4RB_1LB2LA3RAHHH0LB.lean`](./M_1RB2RA4LA1RB4RB_1LB2LA3RAHHH0LB.lean) |
| `1RB2RB3LA4LA1LA_2LB3RA---4RA1RB` | `#10` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RB3LA4LA1LA_2LB3RAHHH4RA1RB.lean`](./M_1RB2RB3LA4LA1LA_2LB3RAHHH4RA1RB.lean) |
| `1RB2RB4LA2RA1LA_2LA4RA3LA---3RA` | `#26` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB2RB4LA2RA1LA_2LA4RA3LAHHH3RA.lean`](./M_1RB2RB4LA2RA1LA_2LA4RA3LAHHH3RA.lean) |
| `1RB3LA1LA2RB2RA_2LA4RA3LB1RA---` | `#24` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB3LA1LA2RB2RA_2LA4RA3LB1RAHHH.lean`](./M_1RB3LA1LA2RB2RA_2LA4RA3LB1RAHHH.lean) |
| `1RB3LA3LB0RB0LA_2LA4RB1LB1RA---` | `#23` | Ours (Novel) | `HasSegmentedReduction` | Exact conjugate of `#19` (`1RB2RA3LA---2LB_2LA4RA4RB0RB0LA`) | [`M_1RB3LA3LB0RB0LA_2LA4RB1LB1RAHHH.lean`](./M_1RB3LA3LB0RB0LA_2LA4RB1LB1RAHHH.lean) |
| `1RB3LB4LA0LB---_2LA0LA1RB0RA3RA` | `#28` | Ours (Novel) | `HasSegmentedReduction` | Exact conjugate of `#16` (`1RB2LA0RB0LB3LB_2LA4RB3RA0RA---`) | [`M_1RB3LB4LA0LBHHH_2LA0LA1RB0RA3RA.lean`](./M_1RB3LB4LA0LBHHH_2LA0LA1RB0RA3RA.lean) |
| `1RB3LB---4LA1RB_2LA4LA4LB3RB1RA` | `#27` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB3LBHHH4LA1RB_2LA4LA4LB3RB1RA.lean`](./M_1RB3LBHHH4LA1RB_2LA4LA4LB3RB1RA.lean) |
| `1RB3RA3RB4LA1LA_1LB2LA1LA---1RB` | `#13` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB3RA3RB4LA1LA_1LB2LA1LAHHH1RB.lean`](./M_1RB3RA3RB4LA1LA_1LB2LA1LAHHH1RB.lean) |
| `1RB3RB1LA2LA3RA_1LB2RA4RB0LA---` | `#15` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB3RB1LA2LA3RA_1LB2RA4RB0LAHHH.lean`](./M_1RB3RB1LA2LA3RA_1LB2RA4RB0LAHHH.lean) |
| `1RB3RB1LB2RA---_2LA2RB1LA4LB0RA` | `#32` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB3RB1LB2RAHHH_2LA2RB1LA4LB0RA.lean`](./M_1RB3RB1LB2RAHHH_2LA2RB1LA4LB0RA.lean) |
| `1RB3RB---3LA1RA_2LA3RA4LB0LB1LB` | `#29` | Wiki | `HasSegmentedReduction` | [Wiki (`Bonus_Cryptid`)](https://wiki.bbchallenge.org/wiki/Bonus_Cryptid) (*Bonus Cryptid*, D. Yuan, May 2024; first Lean 4 `HasSegmentedReduction` proof) | [`M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB.lean`](./M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB.lean) |
| `1RB3RB---4RA2RA_2LA2RA3LB4LB1LB` | `#31` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB3RBHHH4RA2RA_2LA2RA3LB4LB1LB.lean`](./M_1RB3RBHHH4RA2RA_2LA2RA3LB4LB1LB.lean) |
| `1RB4LA1RA1RB1LA_2LB3LA---4RA2RB` | `#08` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB4LA1RA1RB1LA_2LB3LAHHH4RA2RB.lean`](./M_1RB4LA1RA1RB1LA_2LB3LAHHH4RA2RB.lean) |
| `1RB4RB4RA1LA3LA_1LB2LA3RB2RB---` | `#12` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RB4RB4RA1LA3LA_1LB2LA3RB2RBHHH.lean`](./M_1RB4RB4RA1LA3LA_1LB2LA3RB2RBHHH.lean) |
| `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB` | `#03` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB.lean`](./M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB.lean) |
| `1RB---3LB4RB0LA_2LB3LA3RB4RA0RA` | `#06` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA.lean`](./M_1RBHHH3LB4RB0LA_2LB3LA3RB4RA0RA.lean) |
| `1RB---4LB0LA4RA_2LB2LA3RA4LB0RB` | `#02` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH4LB0LA4RA_2LB2LA3RA4LB0RB.lean`](./M_1RBHHH4LB0LA4RA_2LB2LA3RA4LB0RB.lean) |
| `1RB---4LB1RA4RA_2LB2LA3RA4LB0RB` | `#01` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH4LB1RA4RA_2LB2LA3RA4LB0RB.lean`](./M_1RBHHH4LB1RA4RA_2LB2LA3RA4LB0RB.lean) |
| `1RB---4RB2RB4LA_2LB3LA3LB0RA0RB` | `#09` | Ours (Novel) | `HasSegmentedReduction` | Potential cryptid (≤ 3-region segmented tape schema) | [`M_1RBHHH4RB2RB4LA_2LB3LA3LB0RA0RB.lean`](./M_1RBHHH4RB2RB4LA_2LB3LA3LB0RA0RB.lean) |

## Lifts (`1` resolved machine)

The holdout below also has a formal `SegmentedReduction` schema and has been lifted to an
unconditional `IsNotHalt` certificate in [`../../NonHalt/`](../../NonHalt/):

| Machine (`bbchallenge` RLE) | Holdout | Status | Lift Type | Community Reference | Proof File |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---` | `#25` | `IsNotHalt` | Direct&nbsp;(acceleration) | Analyzed by `@nerdyjoe` | [`M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.lean`](../../NonHalt/M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.lean) |
