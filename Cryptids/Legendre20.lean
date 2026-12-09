/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Core12

/-!
# Legendre20

The 20-state Turing machine `legendre_20` halts on the blank tape if and only if Legendre's
conjecture fails: some `n ≥ 1` has no prime strictly between `n ^ 2` and `(n + 1) ^ 2`. This file
proves `halts_iff_no_prime`; the statements with `n ^ 2` and with `LegendreConjecture` are in
`Cryptids/Semantics/Legendre20.lean`.

## Provenance and Attribution

The machine and the proofs are by Daniel Veljjanoski, with Claude (Anthropic) as assistant (December
2026). The primality test is the 12-state core of `Cryptids/Core12.lean`, a variant of the primality
kernel of the 19-state Goldbach machine `goldbach_19` by Teruhashisama (`Cryptids/Goldbach19.lean`).
The interval logic is the one of `legendre_21` (`Cryptids/Legendre21.lean`, by the same author). The
section "Outer logic" with its part "Events" follows the sections "Interval logic" and "Events" of
that file (layout, lemma names, statements restated for this machine, parts of the docstrings; `AT`
is its `walkerTape`, `walkW` its `walkB`, `ev` its `evCfg` with the head on the block's last `1`);
its proofs are new. The sections "Intervals" and "Start and main theorem" are those of that file,
written for this machine with `Run` / `Run1` and Mathlib's `Nat.Prime` in place of `IsPrime`
(`not_prime_sq` for `not_isPrime_sq`); "Intervals" also restates that file's `ev_congr` and its
event lemmas for a number `t ≥ 2` (`evt_*` for `ev_*`). `stage` is its `intervalCfg`
(`stage_advance`, `stage_halt`, `stage_iter_bounded`, `stage_reach_or_halt` and `halts_iff_no_prime`
for `interval_advance`, `interval_halt`, `interval_iter_bounded`, `interval_reach_or_halt` and
`halts_leg25_iff`). There are no boot lemmas: the start is `stage 0` itself (`start_stage`). Earlier
machines for the same conjecture, both with Lean proofs: the 26-state machine of Joseph Jabbour and
Ralph Razzouk (`ralphrazzouk/busybeaver`, September 2026) and Charlie Reams's 44-state machine
(`calr3/tinycryptids`, November 2026).

## Machine Layout

States `0`–`19` of `artifacts/legendre_20/machine.txt` are `A, D, M, G, H, I, L, F, B, K, N, E,
V, AP, A1, S0, WB, WC, Z1, X`. The first twelve are the core, `A` is the start state. The tape
holds the number under test as a block of ones, a separator `0`, a flag cell and a walker area
(section "Outer logic"). The one undefined cell is `X` reading `0`.
-/

@[expose] public section

namespace ConjectureMachines.Legendre20

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The 20-state Legendre machine (`legendre_20`), loaded from
`artifacts/legendre_20/machine.txt` in `Machines.lean`. State `i` is row `i` of the table; `A`
(`0`) is the start state. -/
abbrev legendre20 : Machine 20 2 := Machines.legendre20

/-! ## State names -/

abbrev qA : Fin 20 := 0
abbrev qD : Fin 20 := 1
abbrev qM : Fin 20 := 2
abbrev qG : Fin 20 := 3
abbrev qH : Fin 20 := 4
abbrev qI : Fin 20 := 5
abbrev qL : Fin 20 := 6
abbrev qF : Fin 20 := 7
abbrev qB : Fin 20 := 8
abbrev qK : Fin 20 := 9
abbrev qN : Fin 20 := 10
abbrev qE : Fin 20 := 11
abbrev qV : Fin 20 := 12
abbrev qAP : Fin 20 := 13
abbrev qA1 : Fin 20 := 14
abbrev qS0 : Fin 20 := 15
abbrev qWB : Fin 20 := 16
abbrev qWC : Fin 20 := 17
abbrev qZ1 : Fin 20 := 18
abbrev qX : Fin 20 := 19

/-! ## Transition table, one lemma per cell -/

theorem sA_0 (L R) : step legendre20 ⟨qA, ⟨0, L, R⟩⟩ = some ⟨qK, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sA_1 (L R) : step legendre20 ⟨qA, ⟨1, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD_0 (L R) : step legendre20 ⟨qD, ⟨0, L, R⟩⟩ = some ⟨qD, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sD_1 (L R) : step legendre20 ⟨qD, ⟨1, L, R⟩⟩ = some ⟨qE, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sM_0 (L R) : step legendre20 ⟨qM, ⟨0, L, R⟩⟩ = some ⟨qG, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_1 (L R) : step legendre20 ⟨qM, ⟨1, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sG_0 (L R) : step legendre20 ⟨qG, ⟨0, L, R⟩⟩ = some ⟨qG, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sG_1 (L R) : step legendre20 ⟨qG, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_0 (L R) : step legendre20 ⟨qH, ⟨0, L, R⟩⟩ = some ⟨qI, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sH_1 (L R) : step legendre20 ⟨qH, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sI_0 (L R) : step legendre20 ⟨qI, ⟨0, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sI_1 (L R) : step legendre20 ⟨qI, ⟨1, L, R⟩⟩ = some ⟨qL, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL_0 (L R) : step legendre20 ⟨qL, ⟨0, L, R⟩⟩ = some ⟨qF, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL_1 (L R) : step legendre20 ⟨qL, ⟨1, L, R⟩⟩ = some ⟨qL, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_0 (L R) : step legendre20 ⟨qF, ⟨0, L, R⟩⟩ = some ⟨qM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_1 (L R) : step legendre20 ⟨qF, ⟨1, L, R⟩⟩ = some ⟨qF, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sB_0 (L R) : step legendre20 ⟨qB, ⟨0, L, R⟩⟩ = some ⟨qM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sB_1 (L R) : step legendre20 ⟨qB, ⟨1, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sK_0 (L R) : step legendre20 ⟨qK, ⟨0, L, R⟩⟩ = some ⟨qV, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sK_1 (L R) : step legendre20 ⟨qK, ⟨1, L, R⟩⟩ = some ⟨qD, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sN_0 (L R) : step legendre20 ⟨qN, ⟨0, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sN_1 (L R) : step legendre20 ⟨qN, ⟨1, L, R⟩⟩ = some ⟨qN, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sE_0 (L R) : step legendre20 ⟨qE, ⟨0, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sE_1 (L R) : step legendre20 ⟨qE, ⟨1, L, R⟩⟩ = some ⟨qN, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sV_0 (L R) : step legendre20 ⟨qV, ⟨0, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sV_1 (L R) : step legendre20 ⟨qV, ⟨1, L, R⟩⟩ = some ⟨qA1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sAP_0 (L R) : step legendre20 ⟨qAP, ⟨0, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sAP_1 (L R) : step legendre20 ⟨qAP, ⟨1, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sA1_0 (L R) : step legendre20 ⟨qA1, ⟨0, L, R⟩⟩ = some ⟨qS0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sA1_1 (L R) : step legendre20 ⟨qA1, ⟨1, L, R⟩⟩ = some ⟨qA1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS0_0 (L R) : step legendre20 ⟨qS0, ⟨0, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS0_1 (L R) : step legendre20 ⟨qS0, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sWB_0 (L R) : step legendre20 ⟨qWB, ⟨0, L, R⟩⟩ = some ⟨qWC, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sWB_1 (L R) : step legendre20 ⟨qWB, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sWC_0 (L R) : step legendre20 ⟨qWC, ⟨0, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sWC_1 (L R) : step legendre20 ⟨qWC, ⟨1, L, R⟩⟩ = some ⟨qZ1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sZ1_0 (L R) : step legendre20 ⟨qZ1, ⟨0, L, R⟩⟩ = some ⟨qD, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sZ1_1 (L R) : step legendre20 ⟨qZ1, ⟨1, L, R⟩⟩ = some ⟨qZ1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sX_0 (L R : ListBlank (Fin 2)) : step legendre20 ⟨qX, ⟨0, L, R⟩⟩ = none :=
  stepN rfl L R
theorem sX_1 (L R) : step legendre20 ⟨qX, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

/-! ## The core's cells -/

/-- The 12-state primality core sits in `legendre20`. -/
def core : Core legendre20 :=
  { qM := qM, qG := qG, qH := qH, qI := qI, qL := qL, qF := qF,
    qB := qB, qA := qA, qK := qK, qN := qN, qD := qD, qE := qE,
    cM0 := rfl, cM1 := rfl, cG0 := rfl, cG1 := rfl, cH0 := rfl, cH1 := rfl,
    cI0 := rfl, cI1 := rfl, cL0 := rfl, cL1 := rfl, cF0 := rfl, cF1 := rfl,
    cB0 := rfl, cB1 := rfl, cA0 := rfl, cA1 := rfl, cK1 := rfl, cN0 := rfl,
    cN1 := rfl, cD1 := rfl, cE1 := rfl }

/-! ## The core in this machine -/

example : core.qH = qH := rfl

/-- The shared scan lemmas apply to `legendre20`: `H` runs right over `k` ones. -/
theorem H_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps legendre20 k ⟨qH, Tape.mk' L (rep 1 k R)⟩ = some ⟨qH, Tape.mk' (rep 1 k L) R⟩ :=
  core.H_ones k L R

/-! ## Start: from the blank tape to the first test entry of the loop -/

/-- From the blank tape the machine reaches, after 103 steps, the first test entry of the loop:
state `D` on the last `1` of the block `1111` (the number 4), then the separator `0`, a clear flag
cell `0` and the walker area `1111`; everything else is blank. The left part is listed nearest
first. -/
theorem start_103 : nSteps legendre20 103 init =
    some ⟨qD, ⟨1, ListBlank.mk [1, 1, 1], ListBlank.mk [0, 0, 1, 1, 1, 1]⟩⟩ := by
  rfl

/-!
## Outer logic

Right of the block under test: the separator `0`, the flag cell `f` ("a prime was seen in this
interval") and the walker area `AT h r` (`h` ones, a hole, `r` ones; when the area is solid the hole
is the blank past its right end). Left of the block the tape is blank.

The test (the core, `Cryptids/Core12.lean`) ends with `K` reading a `0`. `K : 0 → 1 L V` fills that
cell, which makes the block one cell longer: the next number. `V` looks one cell further left: a
blank means the hole was left of the block (prime), a `1` means it was inside (composite).

* prime: `AP` runs right over the block and steps over the separator; `WB` is on the flag cell.
  * flag set: `WB` runs to the hole and fills it, `WC` opens a hole one cell further left, `Z1` runs
    back to the separator, `D` is on the block's last `1`: next number;
  * flag clear: `WB` sets the flag, `WC` writes a `1` on the separator, `X` erases the block's last
    cell: the separator has moved one cell left, the block is the same number again and the walker
    area has one cell more. Then as with the flag set: the same number is tested once more.
* composite: `A1` runs right over the block, `S0` steps over the flag cell, `WB` is on the walker
  area.
  * hole not at the left end: `WB`, `WC`, `Z1` as above; with the flag clear `Z1` stops on the flag
    cell and `D : 0 → 0 L D` steps over the separator;
  * hole at the left end, flag set: `WC` clears the flag, the walker area is solid: next interval;
  * hole at the left end, flag clear: `WC` reads the clear flag, `X` reads the separator: **halt**.
-/

/-! ### Scans of the outer states -/

theorem AP_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps legendre20 k ⟨qAP, Tape.mk' L (rep 1 k R)⟩ = some ⟨qAP, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sAP_1 k L R

theorem A1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps legendre20 k ⟨qA1, Tape.mk' L (rep 1 k R)⟩ = some ⟨qA1, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sA1_1 k L R

theorem WB_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps legendre20 k ⟨qWB, Tape.mk' L (rep 1 k R)⟩ = some ⟨qWB, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sWB_1 k L R

theorem Z1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps legendre20 k ⟨qZ1, mkL (rep 1 k L) R⟩ = some ⟨qZ1, mkL L (rep 1 k R)⟩ :=
  sweepL sZ1_1 k L R

/-! ### After the test: from the exit of the core to the flag cell -/

/-- After a prime (`K` on the blank left of the block of `b + 2` ones): `K` fills that cell, `V`
reads the blank left of it, `AP` runs right over the `b + 3` ones and steps over the separator. `WB`
is on the flag cell. -/
theorem prime_exit (b : ℕ) (R : ListBlank (Fin 2)) :
    Run1 legendre20 (core.exitCfg 0 (b + 1) B0 R)
      ⟨qWB, Tape.mk' ((rep 1 (b + 3) B0).cons 0) R⟩ := by
  unfold Core.exitCfg
  rw [rep_zero 1 (B0.cons 0), B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sV_0 _ _) ?_
  rw [B0_cons_zero, ← rep_succ 1 (b + 1 + 1) (R.cons 0)]
  refine Run.sweep (AP_ones (b + 1 + 1 + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sAP_0 _ _) ?_
  exact Run.eq rfl

/-- After a composite (`K` on a hole inside the block, `j + 1` ones on its left, `s + 1` on its
right): `K` fills the hole, `V` reads a `1`, `A1` runs right to the separator. `S0` is on the flag
cell; the block has `j + s + 3` ones. -/
theorem comp_exit (j s : ℕ) (R : ListBlank (Fin 2)) :
    Run1 legendre20 (core.exitCfg (j + 1) s B0 R)
      ⟨qS0, Tape.mk' ((rep 1 (j + s + 3) B0).cons 0) R⟩ := by
  unfold Core.exitCfg
  rw [B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [rep_succ 1 j B0, mkL_cons]
  refine Run.step (sV_1 _ _) ?_
  rw [← rep_succ 1 j B0, ← rep_succ 1 (s + 1) (R.cons 0)]
  refine Run.sweep (A1_ones (s + 1 + 1) _ _) ?_
  rw [← rep_add 1 (s + 1 + 1) (j + 1) B0, mk'_cons]
  refine Run.step (sA1_0 _ _) ?_
  have e : s + 1 + 1 + (j + 1) = j + s + 3 := by omega
  rw [e]
  exact Run.eq rfl

/-! ### The walker -/

/-- `WB` runs right over `k + 1` ones and fills the hole behind them, `WC` opens a hole on the last
of the ones, `Z1` runs back over the other `k` and stops on the cell left of them. -/
theorem walkW (k : ℕ) (Lf Rr : ListBlank (Fin 2)) :
    Run legendre20 ⟨qWB, Tape.mk' Lf (rep 1 (k + 1) (Rr.cons 0))⟩
      ⟨qZ1, mkL Lf (rep 1 k ((Rr.cons 1).cons 0))⟩ := by
  refine Run.sweep (WB_ones (k + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [rep_succ 1 k Lf, mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  refine Run.sweep (Z1_ones k _ _) ?_
  exact Run.eq rfl

/-- The walker area: `h` ones, a hole, `r` ones, then blank. -/
def AT (h r : ℕ) : ListBlank (Fin 2) := rep 1 h ((rep 1 r B0).cons 0)

theorem AT_zero (h : ℕ) : AT h 0 = rep 1 h B0 :=
  congrArg (fun l : ListBlank (Fin 2) => rep 1 h l) B0_cons_zero

/-- `WB` on the set flag, the separator and a block of `m + 1` ones on its left: the hole moves one
cell left and `D` is back on the block's last `1`. With `h = 0` the hole moves into the flag cell:
the flag is clear and the walker area solid. -/
theorem flag1_pass (m h r : ℕ) :
    Run legendre20 ⟨qWB, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, (rep 1 h ((rep 1 (r + 1) B0).cons 0)).cons 0⟩⟩ := by
  unfold AT
  rw [← rep_succ 1 h ((rep 1 r B0).cons 0)]
  refine Run.trans (walkW h _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- `S0` on the set flag after a composite, hole not at the left end. -/
theorem comp_f1_succ (m h r : ℕ) :
    Run legendre20 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT (h + 1) r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 1)).cons 1).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sS0_1 _ _) ?_
  unfold AT
  refine Run.trans (walkW h _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- `S0` on the set flag after a composite, hole at the left end: `WC` clears the flag and the
walker area is solid. -/
theorem comp_f1_zero (m r : ℕ) :
    Run legendre20 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT 0 r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((rep 1 (r + 1) B0).cons 0).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sS0_1 _ _) ?_
  unfold AT
  rw [rep_zero 1 ((rep 1 r B0).cons 0), mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- `S0` on the clear flag after a composite, hole not at the left end: `Z1` stops on the flag cell
and `D` steps over the separator. -/
theorem comp_f0_succ (m h r : ℕ) :
    Run legendre20 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT (h + 1) r).cons 0)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 1)).cons 0).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sS0_0 _ _) ?_
  unfold AT
  refine Run.trans (walkW h _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- `S0` on the clear flag after a composite, hole at the left end: `WC` reads the clear flag, `X`
reads the separator, and the machine halts. -/
theorem comp_f0_zero (m r : ℕ) :
    ∃ c, Run legendre20 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT 0 r).cons 0)⟩ c ∧
      step legendre20 c = none := by
  refine ⟨⟨qX, ⟨0, rep 1 (m + 1) B0, ((rep 1 r B0).cons 1).cons 1⟩⟩, ?_, sX_0 _ _⟩
  rw [mk'_cons]
  refine Run.step (sS0_0 _ _) ?_
  unfold AT
  rw [rep_zero 1 ((rep 1 r B0).cons 0), mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_0 _ _) ?_
  rw [mkL_cons]
  exact Run.eq rfl

/-- `WB` on the clear flag after a prime: the flag is set, the block gives its last cell to the
walker area (the separator moves one cell left), the hole moves one cell left, and `D` is on the
last `1` of the block, which has `m + 1` ones again. -/
theorem prime_f0 (m h r : ℕ) :
    Run legendre20 ⟨qWB, Tape.mk' ((rep 1 (m + 1 + 1) B0).cons 0) ((AT h r).cons 0)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 1)).cons 1).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_0 _ _) ?_
  rw [rep_succ 1 (m + 1) B0, mkL_cons]
  refine Run.step (sX_1 _ _) ?_
  unfold AT
  rw [← rep_succ 1 h ((rep 1 r B0).cons 0), ← rep_succ 1 (h + 1) ((rep 1 r B0).cons 0)]
  refine Run.trans (walkW (h + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-!
### Events

`ev t f h r`, for `t ≥ 1`: state `D` on the last `1` of a block of `t` ones (the number under test),
blank left of the block; right of it the separator, the flag `f` and the walker area `AT h r`. It is
used for `t ≥ 2` only.
-/

def ev (t : ℕ) (f : Fin 2) (h r : ℕ) : Cfg 20 2 :=
  ⟨qD, ⟨1, rep 1 (t - 1) B0, ((AT h r).cons f).cons 0⟩⟩

/-- An event is a test entry of the core. -/
theorem ev_entry (b : ℕ) (f : Fin 2) (h r : ℕ) :
    ev (b + 2) f h r = core.roundCfg 0 b 0 B0 ((AT h r).cons f) := by
  rw [Core.roundCfg_entry, B0_cons_zero, B0_cons_zero]
  rfl

/-- An event with a clear flag and a solid walker area, written out. -/
theorem ev_solid (t r : ℕ) :
    ev (t + 1) 0 r 0 = ⟨qD, ⟨1, rep 1 t B0, ((rep 1 r B0).cons 0).cons 0⟩⟩ :=
  congrArg (fun l : ListBlank (Fin 2) => (⟨qD, ⟨1, rep 1 t B0, (l.cons 0).cons 0⟩⟩ : Cfg 20 2))
    (AT_zero r)

/-- The start: after 103 steps from the blank tape the machine is at the test event of the number 4
with a clear flag and a solid walker area of 4 cells. -/
theorem start_ev : nSteps legendre20 103 init = some (ev 4 0 4 0) := by
  have e : ev 4 0 4 0 = ⟨qD, ⟨1, rep 1 3 B0, ((rep 1 4 B0).cons 0).cons 0⟩⟩ := ev_solid 3 4
  rw [e]
  exact start_103

/-- A composite with the flag clear, hole not at the left end: next number, the hole one cell
left. -/
theorem ev_comp_f0_succ (b h r : ℕ) (hnp : ¬ (b + 2).Prime) :
    Run1 legendre20 (ev (b + 2) 0 (h + 1) r) (ev (b + 3) 0 h (r + 1)) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 ((AT (h + 1) r).cons 0)
  rw [ev_entry b 0 (h + 1) r]
  refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
  have e : j + s + 3 = b + 2 + 1 := by omega
  rw [e]
  exact comp_f0_succ (b + 2) h r

/-- A composite with the flag clear and the hole at the left end: the machine halts. -/
theorem ev_comp_f0_zero (b r : ℕ) (hnp : ¬ (b + 2).Prime) :
    ∃ c, Run legendre20 (ev (b + 2) 0 0 r) c ∧ step legendre20 c = none := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 ((AT 0 r).cons 0)
  obtain ⟨c, hc1, hc2⟩ := comp_f0_zero (b + 2) r
  refine ⟨c, ?_, hc2⟩
  rw [ev_entry b 0 0 r]
  refine Run.trans hrun (Run.trans (comp_exit j s _).run ?_)
  have e : j + s + 3 = b + 2 + 1 := by omega
  rw [e]
  exact hc1

/-- Flag set, hole not at the left end (prime or composite): next number, the hole one cell left. -/
theorem ev_f1_succ (b h r : ℕ) :
    Run1 legendre20 (ev (b + 2) 1 (h + 1) r) (ev (b + 3) 1 h (r + 1)) := by
  rw [ev_entry b 1 (h + 1) r]
  by_cases hp : (b + 2).Prime
  · refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
    exact flag1_pass (b + 2) (h + 1) r
  · obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hp B0 ((AT (h + 1) r).cons 1)
    refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
    have e : j + s + 3 = b + 2 + 1 := by omega
    rw [e]
    exact comp_f1_succ (b + 2) h r

/-- Flag set, hole at the left end (prime or composite): next number, the flag is cleared and the
walker area is solid, one cell longer: the next interval starts. -/
theorem ev_f1_zero (b r : ℕ) :
    Run1 legendre20 (ev (b + 2) 1 0 r) (ev (b + 3) 0 (r + 1) 0) := by
  have e0 : ev (b + 3) 0 (r + 1) 0 =
      ⟨qD, ⟨1, rep 1 (b + 2) B0, ((rep 1 (r + 1) B0).cons 0).cons 0⟩⟩ :=
    ev_solid (b + 2) (r + 1)
  rw [e0, ev_entry b 1 0 r]
  by_cases hp : (b + 2).Prime
  · refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
    exact flag1_pass (b + 2) 0 r
  · obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hp B0 ((AT 0 r).cons 1)
    refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
    have e : j + s + 3 = b + 2 + 1 := by omega
    rw [e]
    exact comp_f1_zero (b + 2) r

/-- A prime with the flag clear (the first prime of an interval): the flag is set, the walker area
gets one more cell, and the same number is tested once more. -/
theorem ev_prime_f0 (b h r : ℕ) (hp : (b + 2).Prime) :
    Run1 legendre20 (ev (b + 2) 0 h r) (ev (b + 2) 1 h (r + 1)) := by
  rw [ev_entry b 0 h r]
  refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
  exact prime_f0 (b + 1) h r

/-!
## Intervals

Interval `n` is `n ^ 2, …, n ^ 2 + 2 n`. It starts at the event `ev (n * n) 0 (2 * n) 0`: flag
clear, walker area solid with `2 n` cells. Every test moves the hole one cell left, except the first
test of the first prime: it sets the flag and adds a cell to the walker area instead, and the same
prime is then tested again. With a prime, the hole reaches the left end with the flag set at the
last number and the next interval starts with `2 n + 2` cells. Without a prime the hole reaches the
left end with the flag clear at the last number, a composite: the machine halts.

This part is adapted from the proof of `legendre_21` (google-deepmind/cryptids,
`Cryptids/Legendre21.lean`, Apache 2.0; see the file header for the changes).
-/

theorem not_prime_sq (n : ℕ) (hn : 2 ≤ n) : ¬ (n * n).Prime := by
  intro hp
  have h := (Nat.dvd_prime hp).1 (Dvd.intro n rfl)
  have h2 : n * 2 ≤ n * n := Nat.mul_le_mul_left n hn
  omega

theorem sq_succ (n : ℕ) : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
  rw [Nat.add_mul, Nat.mul_add]; omega

theorem ev_congr {t t' : ℕ} (f : Fin 2) {h h' r r' : ℕ}
    (ht : t = t') (hh : h = h') (hr : r = r') : ev t f h r = ev t' f h' r' := by
  subst ht hh hr; rfl

/-! ### The event lemmas for a number `t ≥ 2` -/

theorem evt_comp_f0_succ (t h r : ℕ) (ht : 2 ≤ t) (hnp : ¬ t.Prime) :
    Run1 legendre20 (ev t 0 (h + 1) r) (ev (t + 1) 0 h (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_comp_f0_succ b h r hnp

theorem evt_comp_f0_zero (t r : ℕ) (ht : 2 ≤ t) (hnp : ¬ t.Prime) :
    ∃ c, Run legendre20 (ev t 0 0 r) c ∧ step legendre20 c = none := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_comp_f0_zero b r hnp

theorem evt_f1_succ (t h r : ℕ) (ht : 2 ≤ t) :
    Run1 legendre20 (ev t 1 (h + 1) r) (ev (t + 1) 1 h (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_f1_succ b h r

theorem evt_f1_zero (t r : ℕ) (ht : 2 ≤ t) :
    Run1 legendre20 (ev t 1 0 r) (ev (t + 1) 0 (r + 1) 0) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_f1_zero b r

theorem evt_prime_f0 (t h r : ℕ) (ht : 2 ≤ t) (hp : t.Prime) :
    Run1 legendre20 (ev t 0 h r) (ev t 1 h (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_prime_f0 b h r hp

/-! ### One interval -/

/-- `j` composites in a row with the flag clear: the hole moves `j` cells left. -/
theorem walk0 (h j : ℕ) : ∀ (t r : ℕ), 2 ≤ t → (∀ i, i < j → ¬ (t + i).Prime) →
    Run legendre20 (ev t 0 (h + j) r) (ev (t + j) 0 h (r + j)) := by
  induction j with
  | zero => intro t r _ _; exact Run.refl _
  | succ j ih =>
    intro t r ht hnp
    have h1 := evt_comp_f0_succ t (h + j) r ht (hnp 0 (Nat.succ_pos j))
    have h2 := ih (t + 1) (r + 1) (by omega) (fun i hi => by
      have h' := hnp (i + 1) (by omega)
      have e : t + 1 + i = t + (i + 1) := by omega
      rw [e]; exact h')
    have e2 : ev (t + 1 + j) 0 h (r + 1 + j) = ev (t + (j + 1)) 0 h (r + (j + 1)) :=
      ev_congr 0 (by omega) rfl (by omega)
    rw [e2] at h2
    exact Run.trans h1.run h2

/-- `j` numbers in a row with the flag set: the hole moves `j` cells left. -/
theorem walk1 (h j : ℕ) : ∀ (t r : ℕ), 2 ≤ t →
    Run legendre20 (ev t 1 (h + j) r) (ev (t + j) 1 h (r + j)) := by
  induction j with
  | zero => intro t r _; exact Run.refl _
  | succ j ih =>
    intro t r ht
    have h1 := evt_f1_succ t (h + j) r ht
    have h2 := ih (t + 1) (r + 1) (by omega)
    have e2 : ev (t + 1 + j) 1 h (r + 1 + j) = ev (t + (j + 1)) 1 h (r + (j + 1)) :=
      ev_congr 1 (by omega) rfl (by omega)
    rw [e2] at h2
    exact Run.trans h1.run h2

/-- Interval `n` has a prime: some prime lies strictly between `n ^ 2` and `(n + 1) ^ 2`. -/
def HasPrime (n : ℕ) : Prop := ∃ x, n * n < x ∧ x < (n + 1) * (n + 1) ∧ x.Prime

/-- `HasPrime n` by a bounded search, free of `Classical.choice`. -/
instance decHasPrime (n : ℕ) : Decidable (HasPrime n) :=
  decidable_of_iff (∃ x, x < (n + 1) * (n + 1) ∧ n * n < x ∧ x.Prime)
    ⟨fun ⟨x, h1, h2, h3⟩ => ⟨x, h2, h1, h3⟩, fun ⟨x, h1, h2, h3⟩ => ⟨x, h2, h1, h3⟩⟩

/-- An interval with a prime: from the start of interval `n` to the start of interval `n + 1`. -/
theorem cycle_adv (n : ℕ) (hn : 2 ≤ n) (hp : HasPrime n) :
    Run1 legendre20 (ev (n * n) 0 (2 * n) 0) (ev ((n + 1) * (n + 1)) 0 (2 * (n + 1)) 0) := by
  have hsq := sq_succ n
  have h4 : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
  have hex : ∃ j, (n * n + j).Prime := by
    obtain ⟨x, hx1, _, hx3⟩ := hp
    have e : n * n + (x - n * n) = x := by omega
    exact ⟨x - n * n, by rw [e]; exact hx3⟩
  obtain ⟨j0, hj0, hmin⟩ : ∃ j0, (n * n + j0).Prime ∧ ∀ i, i < j0 → ¬ (n * n + i).Prime :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hj0_pos : 1 ≤ j0 := by
    rcases Nat.eq_zero_or_pos j0 with hz | hpos
    · subst hz; exact absurd hj0 (not_prime_sq n hn)
    · exact hpos
  have hj0_le : j0 ≤ 2 * n := by
    obtain ⟨x, hx1, hx2, hx3⟩ := hp
    have hle : j0 ≤ x - n * n := Nat.le_of_not_lt (fun hlt => hmin (x - n * n) hlt (by
      have e : n * n + (x - n * n) = x := by omega
      rw [e]; exact hx3))
    omega
  obtain ⟨h0, hh0⟩ : ∃ h0, 2 * n = h0 + j0 := ⟨2 * n - j0, by omega⟩
  have r1 := walk0 h0 j0 (n * n) 0 (by omega) hmin
  have r2 := evt_prime_f0 (n * n + j0) h0 (0 + j0) (by omega) hj0
  have r3 := walk1 0 h0 (n * n + j0) (0 + j0 + 1) (by omega)
  have r4 := evt_f1_zero (n * n + j0 + h0) (0 + j0 + 1 + h0) (by omega)
  have e1 : ev (n * n) 0 (2 * n) 0 = ev (n * n) 0 (h0 + j0) 0 := ev_congr 0 rfl hh0 rfl
  have e3 : ev (n * n + j0) 1 h0 (0 + j0 + 1) = ev (n * n + j0) 1 (0 + h0) (0 + j0 + 1) :=
    ev_congr 1 rfl (by omega) rfl
  have e4 : ev (n * n + j0 + h0 + 1) 0 (0 + j0 + 1 + h0 + 1) 0 =
      ev ((n + 1) * (n + 1)) 0 (2 * (n + 1)) 0 := ev_congr 0 (by omega) (by omega) rfl
  rw [e1]
  rw [e3] at r2
  rw [e4] at r4
  exact Run.trans_run1 r1 (Run1.trans_run r2 (Run.trans r3 r4.run))

/-- An interval without a prime: the machine halts. -/
theorem cycle_halt (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ HasPrime n) :
    ∃ c, Run legendre20 (ev (n * n) 0 (2 * n) 0) c ∧ step legendre20 c = none := by
  have hsq := sq_succ n
  have h4 : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
  have hno : ∀ i, i < 2 * n + 1 → ¬ (n * n + i).Prime := by
    intro i hi hpi
    rcases Nat.eq_zero_or_pos i with hz | hpos
    · subst hz; exact not_prime_sq n hn hpi
    · exact hnp ⟨n * n + i, by omega, by omega, hpi⟩
  have r1 := walk0 0 (2 * n) (n * n) 0 (by omega) (fun i hi => hno i (by omega))
  obtain ⟨c, r2, hc⟩ :=
    evt_comp_f0_zero (n * n + 2 * n) (0 + 2 * n) (by omega) (hno (2 * n) (by omega))
  have e1 : ev (n * n) 0 (2 * n) 0 = ev (n * n) 0 (0 + 2 * n) 0 := ev_congr 0 rfl (by omega) rfl
  rw [e1]
  exact ⟨c, Run.trans r1 r2, hc⟩

/-!
## Start and main theorem
-/

/-- Start of interval `w + 2`. -/
def stage (w : ℕ) : Cfg 20 2 := ev ((w + 2) * (w + 2)) 0 (2 * (w + 2)) 0

theorem stage_advance (w : ℕ) (h : HasPrime (w + 2)) : Run1 legendre20 (stage w) (stage (w + 1)) :=
  cycle_adv (w + 2) (by omega) h

theorem stage_halt (w : ℕ) (h : ¬ HasPrime (w + 2)) :
    ∃ c, Run legendre20 (stage w) c ∧ step legendre20 c = none :=
  cycle_halt (w + 2) (by omega) h

/-- From the blank tape the machine reaches the start of interval `2` in `103` steps. (Interval `1`,
the numbers `1, 2, 3`, runs through the start; see `artifacts/legendre_20/README.md`.) -/
theorem start_stage : nSteps legendre20 103 init = some (stage 0) := start_ev

theorem empty_or_all (N : ℕ) : (∃ w, ¬ HasPrime (w + 2)) ∨ ∀ w, w < N → HasPrime (w + 2) := by
  induction N with
  | zero => exact Or.inr (fun w hw => absurd hw (Nat.not_lt_zero w))
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · by_cases hN : HasPrime (N + 2)
      · refine Or.inr (fun w hw => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with h | h
        · exact hall w h
        · subst h; exact hN
      · exact Or.inl ⟨N, hN⟩

theorem stage_iter_bounded (N : ℕ) (hall : ∀ w, w < N → HasPrime (w + 2)) :
    ∃ s, N ≤ s ∧ nSteps legendre20 s (stage 0) = some (stage N) := by
  induction N with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem stage_reach_or_halt (w : ℕ) :
    Run legendre20 (stage 0) (stage w) ∨
      ∃ c, Run legendre20 (stage 0) c ∧ step legendre20 c = none := by
  induction w with
  | zero => exact Or.inl (Run.refl _)
  | succ w ih =>
    rcases ih with h1 | hhalt
    · by_cases hw : HasPrime (w + 2)
      · exact Or.inl (Run.trans h1 (stage_advance w hw).run)
      · obtain ⟨c, h2, hnone⟩ := stage_halt w hw
        exact Or.inr ⟨c, Run.trans h1 h2, hnone⟩
    · exact Or.inr hhalt

/-- The machine halts on the blank tape if and only if some interval `w + 2` has no prime. -/
theorem halts_iff_no_prime : ConjectureMachines.Halts legendre20 ↔ ∃ w : ℕ, ¬ HasPrime (w + 2) := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases empty_or_all (k + 1) with hce | hall
    · exact hce
    · obtain ⟨s, hks, hs⟩ := stage_iter_bounded (k + 1) hall
      have h2 := nSteps_bind_eq start_stage hs
      rw [nSteps_eq_none_of_step_none (103 + s) hk hnone (by omega)] at h2
      cases h2
  · rintro ⟨w, hw⟩
    have h_halt : ∃ c, Run legendre20 (stage 0) c ∧ step legendre20 c = none := by
      rcases stage_reach_or_halt w with h1 | hhalt
      · obtain ⟨c, h2, hnone⟩ := stage_halt w hw
        exact ⟨c, Run.trans h1 h2, hnone⟩
      · exact hhalt
    obtain ⟨c, ⟨s, hs⟩, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq start_stage hs), hnone⟩⟩

end ConjectureMachines.Legendre20
