# 78-state Riemann Hypothesis machine

This binary Turing machine has **78 states**, 155 defined transitions, and one
halting transition (`68/ZERO`). It starts in state 0 on the all-blank tape. Lean proves
unconditionally that it halts if and only if Mathlib's `RiemannHypothesis` is false,
beating the 80-state record by **2 states** (`78 < 80`).

## What changed from `riemann_80`

The machine is [`riemann_80`](../riemann_80/README.md) with a one-state bootloader. The
91-site Shunia program (`shuniaDAG`), the register permutation, the 26-state
`LeftShiftArithHW` backend and the 51 control states are reused, and so is the
program proof (`Cryptids/Riemann80/Program.lean`).

- **States `3..79` of `riemann_80` become states `1..77`** (every index shifted down
  by two), with exactly two rows changed (old numbering):
  - state `30` on `0`: `1R26` → `1L26` (direction flip only);
  - `rz_back` (state `79`) on `1`: `0R21` → `0R75` (now hands off to `readSuccess`
    instead of `gh_0`).

  All 91 `checkTreeSite` checks and `checkArithHW` still pass with both rows changed;
  together they let the one-state bootloader reach a canonical frame.
- **Bootloader (`1` state, state `0`)**: `0: 1L28 1L28`. It writes `1`, steps left and
  enters old state `30` (new state `28`). Its `1` row is never read (it is a copy of
  the `0` row), so 155 of the 156 table cells are read.
- **Canonical frame at step `5,776`**: `LeftShiftArithHW` root configuration with
  `W = 15`, `n_pad = 0`, `pc = 58`, `lregs = [0, 2, 1, 2, 5]`, a 13-cell `extra` file
  `[6, 4, 2, 2, 2, 3, 2, 8, 2, 3, 2, 3, 1]`, and a non-blank tail `ρ` right of the
  guard (the simulation theorem quantifies over `ρ` and `extra`).
- **Stage boundary `M = 7`**: a 113-step abstract RM run takes that frame to
  `end_pc = 90`, `lregs = [0, 0, 0, 7, 0]` (`n = 9`), reached by the machine at step
  `43,954`. `Riemann80.Program.rmHalts_stage_iff 7` covers every `n ≥ 9`; the cases
  `n ≤ 6` come from `Riemann80.Program.rmHalts_stage5_iff_exists_counterexample`, and
  `n = 7, 8` are excluded in `Riemann78.lean` (`Δ_7 = Δ_8 = 0`: `A_7 - 1 = 1058399`
  and `A_8 - 1 = 8467199` both have 8 offset digits).

The bootloader and the two row changes were found by exhaustive search: every boot
of at most one state (start in a shared state, or one write-move-goto step into it)
against every pair of the 128 single-row changes that keep all 91 site checks and
the backend check passing, restricted to rows the run actually reads; each hit was then
re-checked against all site checks. Starting directly in a shared state (a 77-state
machine) gave no hit in this search; that does not rule out a 77-state machine, since
the search only tried up to two changes drawn from the individually safe ones, with a
30,000-step boot cap.

## Review entry points

- [`Machines.lean`](../../Cryptids/Machines.lean): transition table loaded from `machine.txt`.
- [`Riemann78Definition.lean`](../../Cryptids/Riemann78Definition.lean): machine aliases
  (`reference := riemann80.bundle`, `candidate := riemann78.bundle`).
- [`Riemann78/VM.lean`](../../Cryptids/Riemann78/VM.lean):
  kernel-checked `checkArithHW`, 91-site `checkTreeSite` (against the unchanged
  `Riemann80` program), 5,776-step `FastBoot`, the 113-step RM bridge, and the
  constructive TM-to-RM equivalence (`Halts candidate ↔ RMHalts logicalProg stage7`).
- [`Riemann78.lean`](../../Cryptids/Riemann78.lean): the `n = 7, 8` cases,
  `halts_candidate_iff_counterexample`, `candidate_equivalent`, and
  `candidate_fewer_states` relative to `Riemann80`.
- [`Semantics/Riemann78.lean`](../../Cryptids/Semantics/Riemann78.lean):
  `halts_candidate_iff_not_riemannHypothesis`.

## Verification

From the repository root:

```sh
lake build
lake comparator --config comparator/riemann_78_reduction.json
lake comparator --config comparator/riemann_78.json
python3 verify.py
```
