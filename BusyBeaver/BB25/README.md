# Busy Beaver (2, 5) Holdouts (`BusyBeaver/BB25/`)

This directory formalizes **36 distinct `BB(2, 5)` (2-state, 5-symbol) Turing machines** out of the
37 canonical [community holdouts](https://wiki.bbchallenge.org/wiki/Holdouts_lists#BB(2,5))
(`BB2x5_Rocq_holdouts_37.txt`): **`35`** behavioral reductions and potential cryptids organized
by dynamical family in **[`BusyBeaver/BB25/Accelerations/`](./Accelerations/README.md)**, together
with **`1`** resolved non-halting holdout proof in **[`BusyBeaver/BB25/NonHalt/`](./NonHalt/)**
(`IsNotHalt` for `BB(2,5):#25`, `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---`). One remaining canonical holdout
(`BB(2,5):#07`, `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA`) has no closed formal reduction yet and is
omitted.

## Directory Structure

| Subdirectory / File | Scope | Count | Link |
| :--- | :--- | :---: | :--- |
| [`Accelerations/FixedArityReduction/`](./Accelerations/FixedArityReduction/README.md) | Fixed-arity `TapePatternSet` / counter reductions (`IsClosedPatternSet`, `HasCollatzReduction`, `IsValidAcceleration`, `IsCryptid`) | `3` | [`FixedArityReduction/README.md`](./Accelerations/FixedArityReduction/README.md) |
| [`Accelerations/SegmentedReduction/`](./Accelerations/SegmentedReduction/README.md) | Partitioned `≤ 3`-region segmented half-tape schemas (`IsSegmentedCryptid`) | `32` | [`SegmentedReduction/README.md`](./Accelerations/SegmentedReduction/README.md) |
| [`NonHalt/`](./NonHalt/) | Kernel-verified non-halting holdouts (`IsNotHalt`) via `BusyBeaver.Calculi.RuleTableHalt` | `1` | See table below |

## Resolved `BB(2, 5)` Machines

| Machine (`bbchallenge` RLE) | Holdout | States | Symbols | Proved Property | Origin / Notes | Lean 4 Proof |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| `1RB2LB3LA0RA1LB_2LA4RA3RB3LA---` | `#25` | `2` | `5` | `IsNotHalt` | Community analysis by `@nerdyjoe`; closed-invariant proof here via `RuleTableHalt` (also lifts a `SegmentedReduction` schema) | [`M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.lean`](./NonHalt/M_1RB2LB3LA0RA1LB_2LA4RA3RB3LAHHH.lean) |

## Highlighted `BB(2, 5)` Cryptids & Counter Reductions

1. ***Hydra* (`1RB3RB---3LA1RA_2LA3RA4LB0LB0LA`, Holdout `#30`)** — Analyzed by Daniel Yuan in
   April 2024 ([Wiki: `Hydra`](https://wiki.bbchallenge.org/wiki/Hydra)). Reaches
   `C(a, b) = 0^∞ A> 0 2 0^a 3^b 2 0^∞` at `C(3, 0)` in 20 steps with the classic Mahler-`3/2`
   2-counter map (`IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`, `IsValidAcceleration`).
2. ***Suspect 52* (`1RB3LA1LA1RA1RA_2LB2RA---4RB1LB`, Holdout `#05`) & Near-Twin (`#04`)** —
   *Suspect 52* ([Wiki](https://wiki.bbchallenge.org/wiki/1RB3LA1LA1RA1RA_2LB2RA---4RB1LB)) reduces
   to 2-counter state `A(x + 1, b, c)` governed by the exponential thresholds
   $B_k = 2^{k+1} - k - 7$ and $S_k = 2^{k+1} - 2k - 10$ (`IsValidAcceleration`, `IsCryptid`); its
   single-cell neighbor `1RB3LA1LA1RA3RA_2LB2RA---4RB1LB` (`#04`) admits a 5-pattern Level A
   closure (`IsClosedPatternSet`, `HasCollatzReduction`, `IsCryptid`).
3. ***Bonus Cryptid* (`1RB3RB---3LA1RA_2LA3RA4LB0LB1LB`, Holdout `#29`) & Segmented Family** —
   Neighbor of *Hydra* (`B4 = 1LB` vs `0LA`; [Wiki: `Bonus_Cryptid`](https://wiki.bbchallenge.org/wiki/Bonus_Cryptid))
   and 31 novel segmented-reduction proofs (`IsSegmentedCryptid`), including the two exact conjugate
   pairs `#16`/`#28` and `#19`/`#23`.
