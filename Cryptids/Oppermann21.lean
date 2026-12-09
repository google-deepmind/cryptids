/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Core12

/-!
# Oppermann21

The 21-state Turing machine `oppermann_21` halts on the blank tape if and only if Oppermann's
conjecture fails: some `n ≥ 2` has no prime strictly between `n ^ 2 - n` and `n ^ 2`, or none
strictly between `n ^ 2` and `n ^ 2 + n`. This file proves `halts_oppermann21_iff`; the statements
with `n ^ 2` and with `OppermannConjecture` are in `Cryptids/Semantics/Oppermann21.lean`.

## Provenance and Attribution

The machine and the proofs are by Daniel Veljjanoski, with Claude (Anthropic) as assistant (December
2026). The primality test is the 12-state core of `Cryptids/Core12.lean`, a variant of the primality
kernel of the 19-state Goldbach machine `goldbach_19` by Teruhashisama (`Cryptids/Goldbach19.lean`).
The walker and the block logic are those of `oppermann_22` (`Cryptids/Oppermann22.lean`, by the same
author). The section "Outer logic" with its part "Events" follows the sections "Walker" and "Events"
of that file (layout, lemma names, statements restated for this machine, parts of the docstrings;
`AT` is its `walkerTape`, `walkW2` its `walkB`, `wf1` its `onFlagCfg` with the head one cell further
right, so its `onFlag_*` lemmas are `wf1_*` here, `ev` its `evCfg` with the head on the block's last
`1`); its proofs are new. The sections "Blocks", "Quarter-squares" and "Start and main theorem" are
those of that file, written for this machine with `Run` / `Run1` and Mathlib's `Nat.Prime` in place
of `IsPrime` (`not_prime_qs` for `not_isPrime_qs`, `finish_wf1` for `finish_onFlag`); `stage` is its
`blockCfg` (`stage_advance`, `stage_halt`, `qs_stage` for `blockCfg_advance`, `blockCfg_halt`,
`qs_block`), from block `3` on, which is the start itself, so there are no boot lemmas. Earlier
machines for the same conjecture, both with Lean proofs and both walking the blocks between
consecutive quarter-squares as this one does: the 28-state machine of Joseph Jabbour and Ralph
Razzouk (`ralphrazzouk/busybeaver`, September 2026) and Charlie Reams's 45-state machine
(`calr3/tinycryptids`, November 2026). Reams's machine also tracks the block with a register of
cells whose hole moves two cells per tested number, and with a flag set by a prime.

## Machine Layout

States `0`–`20` of `artifacts/oppermann_21/machine.txt` are `K, D, M, G, H, I, L, F, B, A, N, E,
V, AP, A1, S0, WB, WC, WC2, Z1, X`. The first twelve are the core, `K` is the start state. The
tape holds the number under test as a block of ones, a separator `0`, a flag cell and a walker
area (section "Outer logic"). The one undefined cell is `X` reading `0`.
-/

@[expose] public section

namespace ConjectureMachines.Oppermann21

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The 21-state Oppermann machine (`oppermann_21`), loaded from
`artifacts/oppermann_21/machine.txt` in `Machines.lean`. State `i` is row `i` of the table; `K`
(`0`) is the start state. -/
abbrev oppermann21 : Machine 21 2 := Machines.oppermann21

/-! ## State names -/

abbrev qK : Fin 21 := 0
abbrev qD : Fin 21 := 1
abbrev qM : Fin 21 := 2
abbrev qG : Fin 21 := 3
abbrev qH : Fin 21 := 4
abbrev qI : Fin 21 := 5
abbrev qL : Fin 21 := 6
abbrev qF : Fin 21 := 7
abbrev qB : Fin 21 := 8
abbrev qA : Fin 21 := 9
abbrev qN : Fin 21 := 10
abbrev qE : Fin 21 := 11
abbrev qV : Fin 21 := 12
abbrev qAP : Fin 21 := 13
abbrev qA1 : Fin 21 := 14
abbrev qS0 : Fin 21 := 15
abbrev qWB : Fin 21 := 16
abbrev qWC : Fin 21 := 17
abbrev qWC2 : Fin 21 := 18
abbrev qZ1 : Fin 21 := 19
abbrev qX : Fin 21 := 20

/-! ## Transition table, one lemma per cell -/

theorem sK_0 (L R) : step oppermann21 ⟨qK, ⟨0, L, R⟩⟩ = some ⟨qV, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sK_1 (L R) : step oppermann21 ⟨qK, ⟨1, L, R⟩⟩ = some ⟨qD, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sD_0 (L R) : step oppermann21 ⟨qD, ⟨0, L, R⟩⟩ = some ⟨qD, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sD_1 (L R) : step oppermann21 ⟨qD, ⟨1, L, R⟩⟩ = some ⟨qE, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sM_0 (L R) : step oppermann21 ⟨qM, ⟨0, L, R⟩⟩ = some ⟨qG, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_1 (L R) : step oppermann21 ⟨qM, ⟨1, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sG_0 (L R) : step oppermann21 ⟨qG, ⟨0, L, R⟩⟩ = some ⟨qG, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sG_1 (L R) : step oppermann21 ⟨qG, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_0 (L R) : step oppermann21 ⟨qH, ⟨0, L, R⟩⟩ = some ⟨qI, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sH_1 (L R) : step oppermann21 ⟨qH, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sI_0 (L R) : step oppermann21 ⟨qI, ⟨0, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sI_1 (L R) : step oppermann21 ⟨qI, ⟨1, L, R⟩⟩ = some ⟨qL, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL_0 (L R) : step oppermann21 ⟨qL, ⟨0, L, R⟩⟩ = some ⟨qF, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL_1 (L R) : step oppermann21 ⟨qL, ⟨1, L, R⟩⟩ = some ⟨qL, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_0 (L R) : step oppermann21 ⟨qF, ⟨0, L, R⟩⟩ = some ⟨qM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_1 (L R) : step oppermann21 ⟨qF, ⟨1, L, R⟩⟩ = some ⟨qF, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sB_0 (L R) : step oppermann21 ⟨qB, ⟨0, L, R⟩⟩ = some ⟨qM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sB_1 (L R) : step oppermann21 ⟨qB, ⟨1, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sA_0 (L R) : step oppermann21 ⟨qA, ⟨0, L, R⟩⟩ = some ⟨qK, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sA_1 (L R) : step oppermann21 ⟨qA, ⟨1, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sN_0 (L R) : step oppermann21 ⟨qN, ⟨0, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sN_1 (L R) : step oppermann21 ⟨qN, ⟨1, L, R⟩⟩ = some ⟨qN, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sE_0 (L R) : step oppermann21 ⟨qE, ⟨0, L, R⟩⟩ = some ⟨qK, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sE_1 (L R) : step oppermann21 ⟨qE, ⟨1, L, R⟩⟩ = some ⟨qN, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sV_0 (L R) : step oppermann21 ⟨qV, ⟨0, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sV_1 (L R) : step oppermann21 ⟨qV, ⟨1, L, R⟩⟩ = some ⟨qA1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sAP_0 (L R) : step oppermann21 ⟨qAP, ⟨0, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sAP_1 (L R) : step oppermann21 ⟨qAP, ⟨1, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sA1_0 (L R) : step oppermann21 ⟨qA1, ⟨0, L, R⟩⟩ = some ⟨qS0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sA1_1 (L R) : step oppermann21 ⟨qA1, ⟨1, L, R⟩⟩ = some ⟨qA1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS0_0 (L R) : step oppermann21 ⟨qS0, ⟨0, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS0_1 (L R) : step oppermann21 ⟨qS0, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sWB_0 (L R) : step oppermann21 ⟨qWB, ⟨0, L, R⟩⟩ = some ⟨qWC, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sWB_1 (L R) : step oppermann21 ⟨qWB, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sWC_0 (L R) : step oppermann21 ⟨qWC, ⟨0, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sWC_1 (L R) : step oppermann21 ⟨qWC, ⟨1, L, R⟩⟩ = some ⟨qWC2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sWC2_0 (L R) : step oppermann21 ⟨qWC2, ⟨0, L, R⟩⟩ = some ⟨qWC2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sWC2_1 (L R) : step oppermann21 ⟨qWC2, ⟨1, L, R⟩⟩ = some ⟨qZ1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sZ1_0 (L R) : step oppermann21 ⟨qZ1, ⟨0, L, R⟩⟩ = some ⟨qD, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sZ1_1 (L R) : step oppermann21 ⟨qZ1, ⟨1, L, R⟩⟩ = some ⟨qZ1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sX_0 (L R : ListBlank (Fin 2)) : step oppermann21 ⟨qX, ⟨0, L, R⟩⟩ = none :=
  stepN rfl L R
theorem sX_1 (L R) : step oppermann21 ⟨qX, ⟨1, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

/-! ## The core's cells -/

/-- The 12-state primality core sits in `oppermann21`. -/
def core : Core oppermann21 :=
  { qM := qM, qG := qG, qH := qH, qI := qI, qL := qL, qF := qF,
    qB := qB, qA := qA, qK := qK, qN := qN, qD := qD, qE := qE,
    cM0 := rfl, cM1 := rfl, cG0 := rfl, cG1 := rfl, cH0 := rfl, cH1 := rfl,
    cI0 := rfl, cI1 := rfl, cL0 := rfl, cL1 := rfl, cF0 := rfl, cF1 := rfl,
    cB0 := rfl, cB1 := rfl, cA0 := rfl, cA1 := rfl, cK1 := rfl, cN0 := rfl,
    cN1 := rfl, cD1 := rfl, cE1 := rfl }

/-! ## The core in this machine -/

example : core.qK = qK := rfl

/-! ## Start: from the blank tape to the first test entry -/

/-- From the blank tape the machine reaches, after 31 steps, its first test entry: state `D` on the
last `1` of the block `11` (the number 2), then the separator `0`, a clear flag cell `0` and the
walker area `11`; everything else is blank. The left part is listed nearest first. -/
theorem start_31 : nSteps oppermann21 31 init =
    some ⟨qD, ⟨1, ListBlank.mk [1], ListBlank.mk [0, 0, 1, 1]⟩⟩ := by
  rfl

/-!
## Outer logic

Right of the block under test: the separator `0`, the flag cell `f` ("a prime was seen in this block
of numbers") and the walker area `AT h r` (`h` ones, a hole, `r` ones; when the area is solid the
hole is the blank past its right end). Left of the block the tape is blank.

The test (the core, `Cryptids/Core12.lean`) ends with `K` reading a `0`. `K : 0 → 1 L V` fills that
cell, which makes the block one cell longer: the next number. `V` looks one cell further left: a
blank means prime, a `1` means composite. `AP` (prime) or `A1` and `S0` (composite) take the head to
the right.

The walker moves the hole two cells per tested number: `WB` runs right to the hole and fills it,
`WC` steps one cell left, `WC2` opens a hole on the next cell left, `Z1` runs back.

* flag set, or a prime with the flag clear (then `WB` sets the flag first, and `WC`, `X`, `AP` turn
  round): `WB` stands on the first cell of the walker area with the set flag on its left (`wf1`).
  * hole at cell `≥ 2`: next number, the hole two cells left;
  * hole at cell `1`: the new hole is the flag cell: the flag is clear and the area solid;
  * hole at cell `0`: `WC` reads the set flag, `WC2` reads the separator, steps right and clears the
    flag: again the flag is clear and the area solid. In both cases the next block of numbers
    starts.
* composite, flag clear:
  * hole at cell `≥ 2`: next number, the hole two cells left (`Z1` stops on the flag cell and
    `D : 0 → 0 L D` steps over the separator);
  * hole at cell `1`: `WC2` reads the clear flag, steps right and opens the hole at cell `0` (the
    hole moves one cell only);
  * hole at cell `0`: `WC` reads the clear flag, `X` reads the separator: **halt**.
-/

theorem rep_one (a : Fin 2) (L : ListBlank (Fin 2)) : rep a 1 L = L.cons a := rfl

/-! ### Scans of the outer states -/

theorem AP_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps oppermann21 k ⟨qAP, Tape.mk' L (rep 1 k R)⟩ = some ⟨qAP, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sAP_1 k L R

theorem A1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps oppermann21 k ⟨qA1, Tape.mk' L (rep 1 k R)⟩ = some ⟨qA1, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sA1_1 k L R

theorem WB_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps oppermann21 k ⟨qWB, Tape.mk' L (rep 1 k R)⟩ = some ⟨qWB, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sWB_1 k L R

theorem Z1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps oppermann21 k ⟨qZ1, mkL (rep 1 k L) R⟩ = some ⟨qZ1, mkL L (rep 1 k R)⟩ :=
  sweepL sZ1_1 k L R

/-! ### After the test: from the exit of the core to the flag cell -/

/-- After a prime (`K` on the blank left of the block of `b + 2` ones): `K` fills that cell, `V`
reads the blank left of it, `AP` runs right over the `b + 3` ones and steps over the separator. `WB`
is on the flag cell. -/
theorem prime_exit (b : ℕ) (R : ListBlank (Fin 2)) :
    Run1 oppermann21 (core.exitCfg 0 (b + 1) B0 R)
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
    Run1 oppermann21 (core.exitCfg (j + 1) s B0 R)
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

/-- `WB` runs right over `k + 2` ones and fills the hole behind them, `WC` steps one cell left,
`WC2` opens a hole on the next cell left, `Z1` runs back over the other `k` ones and stops on the
cell left of them. The hole has moved two cells. -/
theorem walkW2 (k : ℕ) (Lf Rr : ListBlank (Fin 2)) :
    Run oppermann21 ⟨qWB, Tape.mk' Lf (rep 1 (k + 2) (Rr.cons 0))⟩
      ⟨qZ1, mkL Lf (rep 1 k (((Rr.cons 1).cons 1).cons 0))⟩ := by
  refine Run.sweep (WB_ones (k + 2) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [rep_succ 1 (k + 1) Lf, mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  rw [rep_succ 1 k Lf, mkL_cons]
  refine Run.step (sWC2_1 _ _) ?_
  refine Run.sweep (Z1_ones k _ _) ?_
  exact Run.eq rfl

/-- The walker area: `h` ones, a hole, `r` ones, then blank. -/
def AT (h r : ℕ) : ListBlank (Fin 2) := rep 1 h ((rep 1 r B0).cons 0)

theorem AT_zero (h : ℕ) : AT h 0 = rep 1 h B0 :=
  congrArg (fun l : ListBlank (Fin 2) => rep 1 h l) B0_cons_zero

/-! ### `WB` on the walker area, the set flag on its left -/

/-- `WB` on the first cell of the walker area; left of it the set flag, the separator and the block,
which has `m + 1` ones (the number `m` has just been tested). -/
def wf1 (m h r : ℕ) : Cfg 21 2 :=
  ⟨qWB, Tape.mk' (((rep 1 (m + 1) B0).cons 0).cons 1) (AT h r)⟩

/-- Hole at cell `≥ 2`: the hole moves two cells left, `D` is on the block's last `1`. -/
theorem wf1_ge2 (m h r : ℕ) :
    Run oppermann21 (wf1 m (h + 2) r) ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 2)).cons 1).cons 0⟩⟩ := by
  unfold wf1 AT
  refine Run.trans (walkW2 h _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- Hole at cell `1`: the new hole is the flag cell. The flag is clear and the area solid. -/
theorem wf1_one (m r : ℕ) :
    Run oppermann21 (wf1 m 1 r) ⟨qD, ⟨1, rep 1 m B0, ((rep 1 (r + 2) B0).cons 0).cons 0⟩⟩ := by
  unfold wf1 AT
  rw [rep_one 1 ((rep 1 r B0).cons 0), mk'_cons]
  refine Run.step (sWB_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- Hole at cell `0`: `WC` reads the set flag, `WC2` reads the separator, steps right and clears the
flag. The flag is clear and the area solid. -/
theorem wf1_zero (m r : ℕ) :
    Run oppermann21 (wf1 m 0 r) ⟨qD, ⟨1, rep 1 m B0, ((rep 1 (r + 1) B0).cons 0).cons 0⟩⟩ := by
  unfold wf1 AT
  rw [rep_zero 1 ((rep 1 r B0).cons 0), mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWC2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-! ### From the flag cell to `wf1` -/

/-- After a prime with the flag set: `WB` steps over the flag. -/
theorem prime_f1 (m h r : ℕ) :
    Run oppermann21 ⟨qWB, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 1)⟩ (wf1 m h r) := by
  rw [mk'_cons]
  refine Run.step (sWB_1 _ _) ?_
  exact Run.eq rfl

/-- After a prime with the flag clear: `WB` sets the flag, `WC` reads the separator, `X` reads the
block's last `1`, `AP` steps over the separator again, and `WB` steps over the flag, now set. -/
theorem prime_f0 (m h r : ℕ) :
    Run oppermann21 ⟨qWB, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 0)⟩ (wf1 m h r) := by
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  refine Run.step (sX_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sAP_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWB_1 _ _) ?_
  exact Run.eq rfl

/-- After a composite with the flag set: `S0` steps over the flag. -/
theorem comp_f1 (m h r : ℕ) :
    Run oppermann21 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 1)⟩ (wf1 m h r) := by
  rw [mk'_cons]
  refine Run.step (sS0_1 _ _) ?_
  exact Run.eq rfl

/-! ### Composite, flag clear -/

/-- Hole at cell `≥ 2`: the hole moves two cells left; `Z1` stops on the flag cell and `D` steps
over the separator. -/
theorem comp_f0_ge2 (m h r : ℕ) :
    Run oppermann21 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT (h + 2) r).cons 0)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 2)).cons 0).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sS0_0 _ _) ?_
  unfold AT
  refine Run.trans (walkW2 h _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- Hole at cell `1`: `WC2` reads the clear flag, steps right and opens the hole at cell `0`. The
hole moves one cell only. -/
theorem comp_f0_one (m r : ℕ) :
    Run oppermann21 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT 1 r).cons 0)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT 0 (r + 1)).cons 0).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sS0_0 _ _) ?_
  unfold AT
  rw [rep_one 1 ((rep 1 r B0).cons 0), mk'_cons]
  refine Run.step (sWB_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWC2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- Hole at cell `0`: `WC` reads the clear flag, `X` reads the separator, and the machine halts. -/
theorem comp_f0_zero (m r : ℕ) :
    ∃ c, Run oppermann21 ⟨qS0, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT 0 r).cons 0)⟩ c ∧
      step oppermann21 c = none := by
  refine ⟨⟨qX, ⟨0, rep 1 (m + 1) B0, ((rep 1 r B0).cons 1).cons 0⟩⟩, ?_, sX_0 _ _⟩
  rw [mk'_cons]
  refine Run.step (sS0_0 _ _) ?_
  unfold AT
  rw [rep_zero 1 ((rep 1 r B0).cons 0), mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sWC_0 _ _) ?_
  rw [mkL_cons]
  exact Run.eq rfl

/-!
### Events

`ev t f h r`, for `t ≥ 1`: state `D` on the last `1` of a block of `t` ones (the number under test),
blank left of the block; right of it the separator, the flag `f` and the walker area `AT h r`. It is
used for `t ≥ 2` only.
-/

def ev (t : ℕ) (f : Fin 2) (h r : ℕ) : Cfg 21 2 :=
  ⟨qD, ⟨1, rep 1 (t - 1) B0, ((AT h r).cons f).cons 0⟩⟩

/-- An event is a test entry of the core. -/
theorem ev_entry (b : ℕ) (f : Fin 2) (h r : ℕ) :
    ev (b + 2) f h r = core.roundCfg 0 b 0 B0 ((AT h r).cons f) := by
  rw [Core.roundCfg_entry, B0_cons_zero, B0_cons_zero]
  rfl

/-- An event with a clear flag and a solid walker area, written out. -/
theorem ev_solid (t r : ℕ) :
    ev (t + 1) 0 r 0 = ⟨qD, ⟨1, rep 1 t B0, ((rep 1 r B0).cons 0).cons 0⟩⟩ :=
  congrArg (fun l : ListBlank (Fin 2) => (⟨qD, ⟨1, rep 1 t B0, (l.cons 0).cons 0⟩⟩ : Cfg 21 2))
    (AT_zero r)

/-- The start: after 31 steps from the blank tape the machine is at the test event of the number 2
with a clear flag and a solid walker area of 2 cells. -/
theorem start_ev : nSteps oppermann21 31 init = some (ev 2 0 2 0) := by
  have e : ev 2 0 2 0 = ⟨qD, ⟨1, rep 1 1 B0, ((rep 1 2 B0).cons 0).cons 0⟩⟩ := ev_solid 1 2
  rw [e]
  exact start_31

/-- A composite with the flag clear, hole at cell `≥ 2`: next number, the hole two cells left. -/
theorem ev_comp_f0_ge2 (b h r : ℕ) (hnp : ¬ (b + 2).Prime) :
    Run1 oppermann21 (ev (b + 2) 0 (h + 2) r) (ev (b + 3) 0 h (r + 2)) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 ((AT (h + 2) r).cons 0)
  rw [ev_entry b 0 (h + 2) r]
  refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
  have e : j + s + 3 = b + 2 + 1 := by omega
  rw [e]
  exact comp_f0_ge2 (b + 2) h r

/-- A composite with the flag clear, hole at cell `1`: next number, the hole at cell `0`. -/
theorem ev_comp_f0_one (b r : ℕ) (hnp : ¬ (b + 2).Prime) :
    Run1 oppermann21 (ev (b + 2) 0 1 r) (ev (b + 3) 0 0 (r + 1)) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 ((AT 1 r).cons 0)
  rw [ev_entry b 0 1 r]
  refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
  have e : j + s + 3 = b + 2 + 1 := by omega
  rw [e]
  exact comp_f0_one (b + 2) r

/-- A composite with the flag clear and the hole at cell `0`: the machine halts. -/
theorem ev_comp_f0_zero (b r : ℕ) (hnp : ¬ (b + 2).Prime) :
    ∃ c, Run oppermann21 (ev (b + 2) 0 0 r) c ∧ step oppermann21 c = none := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 ((AT 0 r).cons 0)
  obtain ⟨c, hc1, hc2⟩ := comp_f0_zero (b + 2) r
  refine ⟨c, ?_, hc2⟩
  rw [ev_entry b 0 0 r]
  refine Run.trans hrun (Run.trans (comp_exit j s _).run ?_)
  have e : j + s + 3 = b + 2 + 1 := by omega
  rw [e]
  exact hc1

/-- Flag set (prime or composite): `WB` reaches the walker area with the set flag on its left. -/
theorem ev_f1_wf1 (b h r : ℕ) :
    Run1 oppermann21 (ev (b + 2) 1 h r) (wf1 (b + 2) h r) := by
  rw [ev_entry b 1 h r]
  by_cases hp : (b + 2).Prime
  · refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
    exact prime_f1 (b + 2) h r
  · obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hp B0 ((AT h r).cons 1)
    refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
    have e : j + s + 3 = b + 2 + 1 := by omega
    rw [e]
    exact comp_f1 (b + 2) h r

/-- A prime with the flag clear: the flag is set and `WB` reaches the walker area. -/
theorem ev_p0_wf1 (b h r : ℕ) (hp : (b + 2).Prime) :
    Run1 oppermann21 (ev (b + 2) 0 h r) (wf1 (b + 2) h r) := by
  rw [ev_entry b 0 h r]
  refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
  exact prime_f0 (b + 2) h r

/-- From `wf1`, hole at cell `≥ 2`: next number, flag set, the hole two cells left. -/
theorem wf1_ev_ge2 (t h r : ℕ) :
    Run oppermann21 (wf1 t (h + 2) r) (ev (t + 1) 1 h (r + 2)) :=
  wf1_ge2 t h r

/-- From `wf1`, hole at cell `1`: next number, flag clear, the area solid with `r + 2` cells. -/
theorem wf1_ev_one (t r : ℕ) :
    Run oppermann21 (wf1 t 1 r) (ev (t + 1) 0 (r + 2) 0) := by
  rw [ev_solid t (r + 2)]
  exact wf1_one t r

/-- From `wf1`, hole at cell `0`: next number, flag clear, the area solid with `r + 1` cells. -/
theorem wf1_ev_zero (t r : ℕ) :
    Run oppermann21 (wf1 t 0 r) (ev (t + 1) 0 (r + 1) 0) := by
  rw [ev_solid t (r + 1)]
  exact wf1_zero t r

/-!
## Blocks

`qs j = ⌊j² / 4⌋`. Block `j` is `qs j, …, qs (j + 1) - 1`; it has `(j + 1) / 2` numbers. Block `2 n`
is `n², …, n² + n - 1` and block `2 n + 1` is `n² + n, …, (n + 1)² - 1`.

A block starts at the event `ev T 0 L 0` with `T = qs j` and `L = j - 1`: flag clear, walker area
solid with `L` cells. Every test moves the hole two cells left. The hole would land on the flag cell
or pass it at test number `L / 2 + 1`. With a prime in the block the flag is set by then; it is
cleared, the area has `L + 1` cells, and the next block starts. Without a prime:
* `L` even: the hole is at cell `0` at the last number of the block, a composite: halt;
* `L` odd: the hole is at cell `1` at the last number; it moves to cell `0`, and the next number,
  `qs (j + 1)`, is not prime: halt one test later.

This part is adapted from the proof of `oppermann_22` (google-deepmind/cryptids,
`Cryptids/Oppermann22.lean`, Apache 2.0; see the file header for the changes).
-/

theorem ev_congr {t t' : ℕ} (f : Fin 2) {h h' r r' : ℕ}
    (ht : t = t') (hh : h = h') (hr : r = r') : ev t f h r = ev t' f h' r' := by
  subst ht hh hr; rfl

/-! ### The event lemmas for a number `t ≥ 2` -/

theorem evt_comp_f0_ge2 (t h r : ℕ) (ht : 2 ≤ t) (hnp : ¬ t.Prime) :
    Run1 oppermann21 (ev t 0 (h + 2) r) (ev (t + 1) 0 h (r + 2)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_comp_f0_ge2 b h r hnp

theorem evt_comp_f0_one (t r : ℕ) (ht : 2 ≤ t) (hnp : ¬ t.Prime) :
    Run1 oppermann21 (ev t 0 1 r) (ev (t + 1) 0 0 (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_comp_f0_one b r hnp

theorem evt_comp_f0_zero (t r : ℕ) (ht : 2 ≤ t) (hnp : ¬ t.Prime) :
    ∃ c, Run oppermann21 (ev t 0 0 r) c ∧ step oppermann21 c = none := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_comp_f0_zero b r hnp

theorem evt_f1_wf1 (t h r : ℕ) (ht : 2 ≤ t) :
    Run1 oppermann21 (ev t 1 h r) (wf1 t h r) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_f1_wf1 b h r

theorem evt_p0_wf1 (t h r : ℕ) (ht : 2 ≤ t) (hp : t.Prime) :
    Run1 oppermann21 (ev t 0 h r) (wf1 t h r) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_p0_wf1 b h r hp

/-! ### One block -/

/-- `j` composites in a row with the flag clear: the hole moves `2 j` cells left. -/
theorem walk0 (h j : ℕ) : ∀ (t r : ℕ), 2 ≤ t → (∀ i, i < j → ¬ (t + i).Prime) →
    Run oppermann21 (ev t 0 (h + 2 * j) r) (ev (t + j) 0 h (r + 2 * j)) := by
  induction j with
  | zero => intro t r _ _; exact Run.refl _
  | succ j ih =>
    intro t r ht hnp
    have h1 := evt_comp_f0_ge2 t (h + 2 * j) r ht (hnp 0 (Nat.succ_pos j))
    have h2 := ih (t + 1) (r + 2) (by omega) (fun i hi => by
      have h' := hnp (i + 1) (by omega)
      have e : t + 1 + i = t + (i + 1) := by omega
      rw [e]; exact h')
    have e1 : ev t 0 (h + 2 * (j + 1)) r = ev t 0 (h + 2 * j + 2) r := ev_congr 0 rfl (by omega) rfl
    have e2 : ev (t + 1 + j) 0 h (r + 2 + 2 * j) = ev (t + (j + 1)) 0 h (r + 2 * (j + 1)) :=
      ev_congr 0 (by omega) rfl (by omega)
    rw [e1]
    rw [e2] at h2
    exact Run.trans h1.run h2

/-- From `wf1` to the start of the next block: `h / 2 + 1` numbers, counting the one under test. -/
theorem finish_wf1 : ∀ (h t r : ℕ), 2 ≤ t →
    Run oppermann21 (wf1 t h r) (ev (t + h / 2 + 1) 0 (h + r + 1) 0)
  | 0, t, r, _ => by
    have h1 := wf1_ev_zero t r
    have e : ev (t + 1) 0 (r + 1) 0 = ev (t + 0 / 2 + 1) 0 (0 + r + 1) 0 :=
      ev_congr 0 (by omega) (by omega) rfl
    rw [e] at h1
    exact h1
  | 1, t, r, _ => by
    have h1 := wf1_ev_one t r
    have e : ev (t + 1) 0 (r + 2) 0 = ev (t + 1 / 2 + 1) 0 (1 + r + 1) 0 :=
      ev_congr 0 (by omega) (by omega) rfl
    rw [e] at h1
    exact h1
  | h + 2, t, r, ht => by
    have h1 := wf1_ev_ge2 t h r
    have h2 := evt_f1_wf1 (t + 1) h (r + 2) (by omega)
    have h3 := finish_wf1 h (t + 1) (r + 2) (by omega)
    have e : ev (t + 1 + h / 2 + 1) 0 (h + (r + 2) + 1) 0 =
        ev (t + (h + 2) / 2 + 1) 0 (h + 2 + r + 1) 0 := ev_congr 0 (by omega) (by omega) rfl
    rw [e] at h3
    exact Run.trans h1 (Run.trans h2.run h3)

/-- A prime with the flag clear: the block ends `h / 2 + 1` numbers later. -/
theorem finish_p0 (t h r : ℕ) (ht : 2 ≤ t) (hp : t.Prime) :
    Run1 oppermann21 (ev t 0 h r) (ev (t + h / 2 + 1) 0 (h + r + 1) 0) :=
  Run1.trans_run (evt_p0_wf1 t h r ht hp) (finish_wf1 h t r ht)

/-- The first prime of a block with a prime, as an offset from the block's first number. -/
theorem first_prime (T L : ℕ) (hp : ∃ x, x < T + L / 2 + 1 ∧ T ≤ x ∧ x.Prime) :
    ∃ j0, (T + j0).Prime ∧ ∀ i, i < j0 → ¬ (T + i).Prime := by
  have hex : ∃ j, (T + j).Prime := by
    obtain ⟨x, _, hx2, hx3⟩ := hp
    have e : T + (x - T) = x := by omega
    exact ⟨x - T, by rw [e]; exact hx3⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩

theorem first_prime_le (T L j0 : ℕ) (hp : ∃ x, x < T + L / 2 + 1 ∧ T ≤ x ∧ x.Prime)
    (hmin : ∀ i, i < j0 → ¬ (T + i).Prime) : j0 ≤ L / 2 := by
  obtain ⟨x, hx1, hx2, hx3⟩ := hp
  have hle : j0 ≤ x - T := Nat.le_of_not_lt (fun hlt => hmin (x - T) hlt (by
    have e : T + (x - T) = x := by omega
    rw [e]; exact hx3))
  omega

/-- A block with a prime: from its start to the start of the next block. -/
theorem block_adv (T L : ℕ) (hT : 2 ≤ T)
    (hp : ∃ x, x < T + L / 2 + 1 ∧ T ≤ x ∧ x.Prime) :
    Run1 oppermann21 (ev T 0 L 0) (ev (T + L / 2 + 1) 0 (L + 1) 0) := by
  obtain ⟨j0, hj0, hmin⟩ := first_prime T L hp
  have hj0_le : j0 ≤ L / 2 := first_prime_le T L j0 hp hmin
  clear hp
  obtain ⟨h0, hh0⟩ : ∃ h0, L = h0 + 2 * j0 := ⟨L - 2 * j0, by omega⟩
  have r1 := walk0 h0 j0 T 0 hT hmin
  have r2 := finish_p0 (T + j0) h0 (0 + 2 * j0) (by omega) hj0
  have e1 : ev T 0 L 0 = ev T 0 (h0 + 2 * j0) 0 := ev_congr 0 rfl hh0 rfl
  have e2 : ev (T + j0 + h0 / 2 + 1) 0 (h0 + (0 + 2 * j0) + 1) 0 =
      ev (T + L / 2 + 1) 0 (L + 1) 0 := ev_congr 0 (by omega) (by omega) rfl
  rw [e1]
  rw [e2] at r2
  exact Run.trans_run1 r1 r2

/-- A block without a prime, followed by a number that is not prime: the machine halts. -/
theorem block_halt (T L : ℕ) (hT : 2 ≤ T)
    (hnp : ∀ i, i < L / 2 + 1 → ¬ (T + i).Prime) (hq : ¬ (T + L / 2 + 1).Prime) :
    ∃ c, Run oppermann21 (ev T 0 L 0) c ∧ step oppermann21 c = none := by
  rcases Nat.mod_two_eq_zero_or_one L with hpar | hpar
  · -- `L` even: the hole reaches cell `0` at the last number of the block
    have r1 := walk0 0 (L / 2) T 0 hT (fun i hi => hnp i (by omega))
    obtain ⟨c, r2, hc⟩ :=
      evt_comp_f0_zero (T + L / 2) (0 + 2 * (L / 2)) (by omega) (hnp (L / 2) (by omega))
    have e1 : ev T 0 L 0 = ev T 0 (0 + 2 * (L / 2)) 0 := ev_congr 0 rfl (by omega) rfl
    rw [e1]
    exact ⟨c, Run.trans r1 r2, hc⟩
  · -- `L` odd: cell `1` at the last number, cell `0` one number later
    have r1 := walk0 1 (L / 2) T 0 hT (fun i hi => hnp i (by omega))
    have r2 := evt_comp_f0_one (T + L / 2) (0 + 2 * (L / 2)) (by omega) (hnp (L / 2) (by omega))
    obtain ⟨c, r3, hc⟩ :=
      evt_comp_f0_zero (T + L / 2 + 1) (0 + 2 * (L / 2) + 1) (by omega) hq
    have e1 : ev T 0 L 0 = ev T 0 (1 + 2 * (L / 2)) 0 := ev_congr 0 rfl (by omega) rfl
    rw [e1]
    exact ⟨c, Run.trans r1 (Run.trans r2.run r3), hc⟩

/-!
## Quarter-squares
-/

/-- `qs j = ⌊j² / 4⌋`, by its recursion `qs (j + 1) = qs j + (j + 1) / 2`. -/
def qs : ℕ → ℕ
  | 0 => 0
  | j + 1 => qs j + (j + 1) / 2

theorem qs_succ (j : ℕ) : qs (j + 1) = qs j + (j + 1) / 2 := rfl

theorem sq_succ (n : ℕ) : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
  rw [Nat.add_mul, Nat.mul_add]; omega

theorem qs_even_odd (n : ℕ) : qs (2 * n) = n * n ∧ qs (2 * n + 1) = n * n + n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hsq := sq_succ n
    have e1 : qs (2 * (n + 1)) = (n + 1) * (n + 1) := by
      have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [e, qs_succ, ih.2]
      omega
    refine ⟨e1, ?_⟩
    rw [qs_succ, e1]
    omega

theorem qs_even (n : ℕ) : qs (2 * n) = n * n := (qs_even_odd n).1

theorem qs_odd (n : ℕ) : qs (2 * n + 1) = n * n + n := (qs_even_odd n).2

/-- Quarter-squares from the fourth on are `n * n` or `n * (n + 1)` with `n ≥ 2`: not prime. -/
theorem not_prime_qs (j : ℕ) (hj : 4 ≤ j) : ¬ (qs j).Prime := by
  obtain ⟨n, hn⟩ : ∃ n, j = 2 * n ∨ j = 2 * n + 1 := ⟨j / 2, by omega⟩
  have hn2 : 2 ≤ n := by omega
  rcases hn with rfl | rfl
  · rw [qs_even]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [qs_odd]
    have e : n * n + n = n * (n + 1) := (Nat.mul_succ n n).symm
    rw [e]
    exact Nat.not_prime_mul (by omega) (by omega)

theorem qs_ge (w : ℕ) : 2 ≤ qs (w + 3) := by
  induction w with
  | zero => exact Nat.le_refl 2
  | succ w ih =>
    have e : qs (w + 1 + 3) = qs (w + 3) + (w + 3 + 1) / 2 := rfl
    rw [e]; omega

/-- Block `j` has a prime. -/
def HasPrime (j : ℕ) : Prop := ∃ x, x < qs (j + 1) ∧ qs j ≤ x ∧ x.Prime

/-- `HasPrime j` by a bounded search, free of `Classical.choice`. -/
instance decHasPrime (j : ℕ) : Decidable (HasPrime j) :=
  inferInstanceAs (Decidable (∃ x, x < qs (j + 1) ∧ qs j ≤ x ∧ x.Prime))

/-!
## Start and main theorem
-/

/-- Start of block `w + 3`. -/
def stage (w : ℕ) : Cfg 21 2 := ev (qs (w + 3)) 0 (w + 2) 0

theorem qs_stage (w : ℕ) : qs (w + 4) = qs (w + 3) + (w + 2) / 2 + 1 := by
  have e : qs (w + 4) = qs (w + 3) + (w + 3 + 1) / 2 := rfl
  rw [e]; omega

theorem stage_advance (w : ℕ) (h : HasPrime (w + 3)) :
    Run1 oppermann21 (stage w) (stage (w + 1)) := by
  have hq := qs_stage w
  have hge := qs_ge w
  obtain ⟨x, hx1, hx2, hx3⟩ := h
  have hx1' : x < qs (w + 4) := hx1
  have r := block_adv (qs (w + 3)) (w + 2) hge ⟨x, by omega, hx2, hx3⟩
  have e : stage (w + 1) = ev (qs (w + 3) + (w + 2) / 2 + 1) 0 (w + 2 + 1) 0 := by
    unfold stage
    exact ev_congr 0 hq rfl rfl
  rw [e]
  exact r

theorem stage_halt (w : ℕ) (h : ¬ HasPrime (w + 3)) :
    ∃ c, Run oppermann21 (stage w) c ∧ step oppermann21 c = none := by
  have hq := qs_stage w
  have hge := qs_ge w
  refine block_halt (qs (w + 3)) (w + 2) hge (fun i hi hpi => ?_) ?_
  · exact h ⟨qs (w + 3) + i, by
      have e : qs (w + 3 + 1) = qs (w + 4) := rfl
      rw [e]; omega, by omega, hpi⟩
  · rw [← hq]
    exact not_prime_qs (w + 4) (by omega)

/-- From the blank tape the machine reaches the start of block `3` (the numbers `2, 3`) in `31`
steps. -/
theorem start_stage : nSteps oppermann21 31 init = some (stage 0) := start_ev

theorem empty_or_all (N : ℕ) : (∃ w, ¬ HasPrime (w + 3)) ∨ ∀ w, w < N → HasPrime (w + 3) := by
  induction N with
  | zero => exact Or.inr (fun w hw => absurd hw (Nat.not_lt_zero w))
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · by_cases hN : HasPrime (N + 3)
      · refine Or.inr (fun w hw => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with h | h
        · exact hall w h
        · subst h; exact hN
      · exact Or.inl ⟨N, hN⟩

theorem stage_iter_bounded (N : ℕ) (hall : ∀ w, w < N → HasPrime (w + 3)) :
    ∃ s, N ≤ s ∧ nSteps oppermann21 s (stage 0) = some (stage N) := by
  induction N with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem stage_reach_or_halt (w : ℕ) :
    Run oppermann21 (stage 0) (stage w) ∨
      ∃ c, Run oppermann21 (stage 0) c ∧ step oppermann21 c = none := by
  induction w with
  | zero => exact Or.inl (Run.refl _)
  | succ w ih =>
    rcases ih with h1 | hhalt
    · by_cases hw : HasPrime (w + 3)
      · exact Or.inl (Run.trans h1 (stage_advance w hw).run)
      · obtain ⟨c, h2, hnone⟩ := stage_halt w hw
        exact Or.inr ⟨c, Run.trans h1 h2, hnone⟩
    · exact Or.inr hhalt

/-- The machine halts on the blank tape if and only if some block `w + 3` has no prime. -/
theorem halts_iff_no_prime :
    ConjectureMachines.Halts oppermann21 ↔ ∃ w : ℕ, ¬ HasPrime (w + 3) := by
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
      rw [nSteps_eq_none_of_step_none (31 + s) hk hnone (by omega)] at h2
      cases h2
  · rintro ⟨w, hw⟩
    have h_halt : ∃ c, Run oppermann21 (stage 0) c ∧ step oppermann21 c = none := by
      rcases stage_reach_or_halt w with h1 | hhalt
      · obtain ⟨c, h2, hnone⟩ := stage_halt w hw
        exact ⟨c, Run.trans h1 h2, hnone⟩
      · exact hhalt
    obtain ⟨c, ⟨s, hs⟩, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq start_stage hs), hnone⟩⟩

/-- No prime strictly between `n ^ 2 - n` and `n ^ 2`. -/
def EmptyLeft (n : ℕ) : Prop := ∀ x, n * n - n < x → x < n * n → ¬ x.Prime

/-- No prime strictly between `n ^ 2` and `n ^ 2 + n`. -/
def EmptyRight (n : ℕ) : Prop := ∀ x, n * n < x → x < n * n + n → ¬ x.Prime

/-- The two half-intervals of `n = 2` and `n = 3` have the primes `3`, `5`, `7`, `11`. -/
theorem small_cases (n : ℕ) (hn : 2 ≤ n) (h : EmptyLeft n ∨ EmptyRight n) : 4 ≤ n := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · exfalso
    obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    · rcases h with h | h
      · exact h 3 (by decide) (by decide) (by decide)
      · exact h 5 (by decide) (by decide) (by decide)
    · rcases h with h | h
      · exact h 7 (by decide) (by decide) (by decide)
      · exact h 11 (by decide) (by decide) (by decide)
  · exact hge

/-- The machine halts on the blank tape if and only if some `n ≥ 2` has no prime strictly between
`n * n - n` and `n * n`, or none strictly between `n * n` and `n * n + n`. -/
theorem halts_oppermann21_iff :
    ConjectureMachines.Halts oppermann21 ↔ ∃ n, 2 ≤ n ∧ (EmptyLeft n ∨ EmptyRight n) := by
  rw [halts_iff_no_prime]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨m, hm⟩ : ∃ m, w + 3 = 2 * m ∨ w + 3 = 2 * m + 1 := ⟨(w + 3) / 2, by omega⟩
    have hsq := sq_succ m
    rcases hm with hm | hm
    · -- block `2 m` is `m², …, m² + m - 1`: the right half-interval of `m`
      refine ⟨m, by omega, Or.inr (fun x hx1 hx2 hx3 => hw ⟨x, ?_, ?_, hx3⟩)⟩
      · rw [hm, qs_odd]; exact hx2
      · rw [hm, qs_even]; omega
    · -- block `2 m + 1` is `m² + m, …, (m + 1)² - 1`: the left half-interval of `m + 1`
      refine ⟨m + 1, by omega, Or.inl (fun x hx1 hx2 hx3 => hw ⟨x, ?_, ?_, hx3⟩)⟩
      · have e : w + 3 + 1 = 2 * (m + 1) := by omega
        rw [e, qs_even]; exact hx2
      · rw [hm, qs_odd]; omega
  · rintro ⟨n, hn, hE⟩
    have hn4 := small_cases n hn hE
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsq := sq_succ m
    rcases hE with hE | hE
    · -- left half-interval of `m + 1` = block `2 m + 1`
      refine ⟨2 * m + 1 - 3, ?_⟩
      have e : 2 * m + 1 - 3 + 3 = 2 * m + 1 := by omega
      rw [e]
      rintro ⟨x, hx1, hx2, hx3⟩
      have e2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [e2, qs_even] at hx1
      rw [qs_odd] at hx2
      rcases Nat.eq_or_lt_of_le hx2 with heq | hlt
      · have hnp := not_prime_qs (2 * m + 1) (by omega)
        rw [qs_odd, heq] at hnp
        exact hnp hx3
      · exact hE x (by omega) hx1 hx3
    · -- right half-interval of `m + 1` = block `2 (m + 1)`
      refine ⟨2 * (m + 1) - 3, ?_⟩
      have e : 2 * (m + 1) - 3 + 3 = 2 * (m + 1) := by omega
      rw [e]
      rintro ⟨x, hx1, hx2, hx3⟩
      rw [qs_odd] at hx1
      rw [qs_even] at hx2
      rcases Nat.eq_or_lt_of_le hx2 with heq | hlt
      · have hnp := not_prime_qs (2 * (m + 1)) (by omega)
        rw [qs_even, heq] at hnp
        exact hnp hx3
      · exact hE x hlt hx1 hx3

end ConjectureMachines.Oppermann21
