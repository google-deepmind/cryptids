# `BB(2, 5)` Accelerations & Behavioral Reductions (`BusyBeaver/BB25/Accelerations/`)

This directory organizes all **`35` unresolved and acceleration-based `BB(2, 5)` holdout
machines** in this repository (from the 37 canonical community holdouts in
[Holdouts_lists#BB(2,5)](https://wiki.bbchallenge.org/wiki/Holdouts_lists#BB(2,5)), omitting
unresolved holdout `#07`) by dynamical family, mirroring
[`BusyBeaver/BB6/Accelerations/`](../../BB6/Accelerations/README.md). Resolved `IsNotHalt` proofs live in
[`../NonHalt/`](../NonHalt/).

## Contents

| Subdirectory | Dynamical Family & Goal Definitions | Machines | Wiki / Community | Ours (Novel) | Lifts | Details & Examples |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| [`FixedArityReduction/`](./FixedArityReduction/README.md) | Fixed-arity `TapePatternSet` / counter reductions (`IsClosedPatternSet`, `HasCollatzReduction`, `IsValidAcceleration`, `IsCryptid`) | `3` | `2` | `1` | `0` | [`FixedArityReduction/README.md`](./FixedArityReduction/README.md) |
| [`SegmentedReduction/`](./SegmentedReduction/README.md) | Partitioned `≤ 3`-region segmented half-tape schemas (`IsSegmentedCryptid`) | `32` | `1` | `31` | `1`&nbsp;(`0H`,&nbsp;`1NH`) | [`SegmentedReduction/README.md`](./SegmentedReduction/README.md) |
| **Total** | | **`35`** | **`3`** | **`32`** | **`1`**&nbsp;(**`0H`**,&nbsp;**`1NH`**) | |

Here **Wiki / Community** counts machines with a prior documented analysis on the `bbchallenge` wiki
(`#05` *Suspect 52*, `#29` *Bonus Cryptid*, and `#30` *Hydra*; `#29`'s Lean 4 `IsSegmentedCryptid`
reduction is also new here), and **Lifts** counts `#25` (`1RB2LB3LA0RA1LB_2LA4RA3RB3LA---`),
which also admits a `SegmentedReduction` schema and has its standalone `IsNotHalt` proof in
[`../NonHalt/`](../NonHalt/M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.lean).
