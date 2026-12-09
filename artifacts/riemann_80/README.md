# 80-state Riemann Hypothesis machine

This binary Turing machine has **80 states**, 159 defined transitions, and one
halting transition (`70/ZERO`). It starts in state 0 on the all-blank tape. Lean proves
unconditionally that it halts if and only if Mathlib's `RiemannHypothesis` is false,
beating the 95-state record by **15 states** (`80 < 95`).

## Architecture

The machine compiles Shunia's 5-register `ShuniaCounterexample(n)` search onto
`ZfThirdParty`'s parametric leftward-shifting unary register VM (`LeftShiftArithHW`,
`W = 15`, `GUARD = [false, true, true, true, true]`) with a 91-site binary-tree
control DAG (`DAGTree 5`), register permutation `perm = [0, 2, 4, 3, 1]`
(`m ↦ 0, j ↦ 2, x ↦ 4, f ↦ 3, v ↦ 1`), contextual R-bounce state merging, and a
3-state blank-tape bootloader:

- **Bootloader (`3` states, states `0..2`)**: exits at step 13 into `chainD_6`
  (state `9`) and reaches canonical `LeftShiftArithHW` root configuration
  `(W = 15, n_pad = 0, pc = 47, lregs = [2, 0, 3, 4, 5], extra = [1])` at step `1,769`
  (and reaches the stage boundary `end_pc = 90`, `lregs = [0, 0, 0, 5, 0]`, `M = 5`,
  `n = 7` at step `25,047`).
- **`LeftShiftArithHW` backend (`26` states)**: 7-state arithmetic core
  (`copy0, copy1, delBegin, delTest, gateArith, retS, retZ`), 12-state selector chains
  (`chainI[1..6]`, `chainD[1..6]`), 3-state return (`readSuccess, readZero, rz_back`),
  and 4-state `GO_HOME` (`gh_0..gh_3`).
- **Control DAG & jump helpers (`51` states)**: 52 unmerged DAG nodes + 5 jump helpers
  compressed via 6 contextual R-bounce merges.

## Review entry points

- [`Machines.lean`](../../Cryptids/Machines.lean): transition table loaded from `machine.txt`.
- [`Riemann80Definition.lean`](../../Cryptids/Riemann80Definition.lean): machine aliases
  (`reference := riemann95.bundle`, `candidate := riemann80.bundle`).
- [`Riemann80/ExtraFrame.lean`](../../Cryptids/Riemann80/ExtraFrame.lean):
  parametric `LeftShiftArithHW` simulation theorem with inert extra register tail.
- [`Riemann80/VM.lean`](../../Cryptids/Riemann80/VM.lean):
  kernel-checked `checkArithHW`, 91-site `checkTreeSite`, 1,769-step `FastBoot`, and
  constructive TM-to-RM equivalence (`Halts candidate ↔ RMHalts logicalProg stage5`).
- [`Riemann80/Program.lean`](../../Cryptids/Riemann80/Program.lean):
  constructive 5-register verification of Shunia's self-sieving product, offset digit
  deficit, quartering clock, and comparison loop.
- [`Riemann80.lean`](../../Cryptids/Riemann80.lean):
  `halts_candidate_iff_counterexample`, `candidate_equivalent`, and
  `candidate_fewer_states` relative to `Riemann95`.
- [`Semantics/Riemann80.lean`](../../Cryptids/Semantics/Riemann80.lean):
  `halts_candidate_iff_not_riemannHypothesis`.

## Verification

From the repository root:

```sh
lake build
lake comparator --config comparator/riemann_80_reduction.json
lake comparator --config comparator/riemann_80.json
python3 verify.py
```

`comparator/riemann_80_reduction.json` verifies `candidate_fewer_states` and
`candidate_equivalent` constructively (allowing only `propext` and `Quot.sound`), and
`candidate_fewer_states` is also checked with zero axioms in `comparator/zero_axioms.json`.
`comparator/riemann_80.json` checks all three public theorems—including the analytic
`halts_candidate_iff_not_riemannHypothesis`—against independent challenge definitions.
