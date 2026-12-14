/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE.SolutionPart0

/-!
# Orbit Certification & Unboundedness Witnesses (`SolutionPart3`) for `797:#676 / 608:#511`

Pure-kernel proofs (zero `sorry`, zero `set_option`, zero warnings) against locked `SolutionPart0`:
1. Blank-tape entry reachability `(init []) [tm676]⊢⁺ evalStackCfg startState` (2 raw steps),
   `startState_valid`, and `startState_compact`.
2. Balanced binary-tree chunked `iterGuardedStack` orbit trace through macro step `16,114`:
   - `orbit_modes_visited`: all 5 modes (`lC@0`, `rD@1`, `rB@4`, `rA@7`, `lE@301 ≤ 2048`)
   - `orbit_growth_witness`: `17 -> 62` (total bit-len `12 -> 24`, `5` frames)
   - `orbit_nd_growth_witness`: `26 -> 95` (`L` length `5 ≥ 2`, `L` bit-len `12 -> 26`)
   - `orbit_word_sweep_R_witness`: `k_orbR = 238` pops `(.RT, 3)` (`PopsTop`)
   - `orbit_word_sweep_L_witness`: `k_orbL = 16,114` pops `(.LW, 3)` (`PopsTop`)
3. Unbounded valid depth family (`audit_unbounded_depth`), unbounded single-step sweep
   (`audit_unbounded_sweep_tm676`), and finite mode/token/elimination audit lemmas.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

private theorem iterStack_trans_eq (a b c : ℕ)
    (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hsum : a + b = c)
    (ha : iterGuardedStack stepStack a s = some s₁)
    (hb : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack c s = some s₂ := by
  rw [← hsum, GuardedStack.iterGuardedStack_add, ha]
  exact hb

theorem startState_valid : evalOneSidedValid guardSpec startState = true := rfl

theorem startState_compact : startState.L.length + startState.R.length ≤ 6 := by decide

theorem init_reaches_tm676 : (init []) [tm676]⊢⁺ evalStackCfg startState := by
  refine ⟨2, by decide, ?_⟩
  have h1 := tm676_step_A0 default default
  have h2 := tm676_step_B0 ((1 : Fin 2) >> default) default
  have h12 := tm676_step_add h1 h2
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) =
      (default {{(0 : Fin 6)}}> ((0 : Fin 2) >> default)) := by
    change (⟨some 0, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) =
      ⟨some 0, ⟨((0 : Fin 2) >> (default : ListBlank (Fin 2))).head,
        default, ((0 : Fin 2) >> (default : ListBlank (Fin 2))).tail⟩⟩
    simp [ListBlank.head_cons, ListBlank.tail_cons]
  have hst : evalStackCfg startState =
      (((1 : Fin 2) >> default) <{{(2 : Fin 6)}} ((1 : Fin 2) >> default)) := by
    simp only [evalStackCfg, startState, encL_LO_zero, encR_RO_zero, encL_nil, encR_nil]
  rw [hinit, hst]
  simpa [zero_cons_default_lb] using h12

/-! ### Chunked Blank-Tape Orbit Trace (`0` to `16,114`) -/

private def st_0 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 0)], [(.RO, 0)]⟩
private def st_1 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0)], [(.RZ, 0), (.RO, 0)]⟩
private def st_4 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0)], []⟩
private def st_7 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 0), (.LO, 2)], []⟩
private def st_17 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0)], [(.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_26 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1)]⟩
private def st_62 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_95 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], []⟩
private def st_238 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 3)]⟩
private def st_301 : GuardedStackState StackMode TokL TokR := ⟨.lE, [(.LO, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RT, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 0), (.RO, 1), (.RZ, 11), (.RT, 0)]⟩
private def st_601 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_701 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0), (.RT, 0)]⟩
private def st_801 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 1)]⟩
private def st_901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 5), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 3), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_1001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 4), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_1101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_1201 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LZ, 0), (.LW, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 1), (.RT, 2)]⟩
private def st_1301 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 8), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_1401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LW, 0), (.LO, 4), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 0)]⟩
private def st_1501 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LW, 0), (.LO, 4), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 0)]⟩
private def st_1601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_1701 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 9), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0)]⟩
private def st_1801 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 6), (.LW, 0), (.LO, 4), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0)]⟩
private def st_1901 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_2001 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 5), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1)]⟩
private def st_2101 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 8), (.RT, 0)]⟩
private def st_2201 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_2301 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 1)]⟩
private def st_2401 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 2)]⟩
private def st_2501 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 5), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RZ, 11), (.RT, 0)]⟩
private def st_2601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_2701 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_2801 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_2901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_3001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 8), (.RT, 1)]⟩
private def st_3101 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 1)]⟩
private def st_3201 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 3)]⟩
private def st_3301 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 5), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 14), (.RT, 0)]⟩
private def st_3401 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 8), (.RT, 0)]⟩
private def st_3501 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_3601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RZ, 5), (.RT, 0)]⟩
private def st_3701 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LZ, 1), (.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_3801 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_3901 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_4001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_4101 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 3), (.RZ, 2), (.RT, 0)]⟩
private def st_4201 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 11), (.RT, 1)]⟩
private def st_4301 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 5), (.RT, 1)]⟩
private def st_4401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RZ, 2), (.RT, 1)]⟩
private def st_4501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RZ, 2), (.RT, 1)]⟩
private def st_4601 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 2)]⟩
private def st_4701 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 3), (.RT, 0), (.RO, 1), (.RT, 3)]⟩
private def st_4801 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 2), (.RT, 3)]⟩
private def st_4901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 6), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0)]⟩
private def st_5001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0)]⟩
private def st_5101 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 2), (.RZ, 8), (.RT, 0)]⟩
private def st_5201 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 2), (.RZ, 8), (.RT, 0)]⟩
private def st_5301 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 2), (.RZ, 8), (.RT, 0)]⟩
private def st_5401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 5), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RT, 0)]⟩
private def st_5501 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RT, 0)]⟩
private def st_5601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RT, 0)]⟩
private def st_5701 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 2), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RT, 0)]⟩
private def st_5801 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 0)]⟩
private def st_5901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 5), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 0)]⟩
private def st_6001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 2), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 0)]⟩
private def st_6101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 0)]⟩
private def st_6201 : GuardedStackState StackMode TokL TokR := ⟨.lE, [(.LO, 0), (.LW, 1), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 0)]⟩
private def st_6301 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 2), (.RZ, 5), (.RT, 0), (.RO, 0)]⟩
private def st_6401 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 2), (.RZ, 5), (.RT, 0), (.RO, 0)]⟩
private def st_6501 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1)]⟩
private def st_6601 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1)]⟩
private def st_6701 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1)]⟩
private def st_6801 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1)]⟩
private def st_6901 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1)]⟩
private def st_7001 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 5), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1)]⟩
private def st_7101 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LZ, 1), (.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1)]⟩
private def st_7201 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1)]⟩
private def st_7301 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 1), (.RT, 1), (.RO, 1)]⟩
private def st_7401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0)]⟩
private def st_7501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0)]⟩
private def st_7601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0)]⟩
private def st_7701 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0)]⟩
private def st_7801 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0)]⟩
private def st_7901 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 2), (.LO, 1), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 0)]⟩
private def st_8001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 6), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8101 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8201 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8301 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 1), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 0), (.RZ, 2), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8601 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 2), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8701 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8801 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_8901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RZ, 9), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_9001 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_9101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 5), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_9201 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_9301 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 5), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_9401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_9501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 5), (.LZ, 1), (.LO, 1), (.LW, 1), (.LO, 5), (.LZ, 0), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RT, 0)]⟩
private def st_9601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1)]⟩
private def st_9701 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 4), (.LW, 1), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1)]⟩
private def st_9801 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1)]⟩
private def st_9901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 2), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1)]⟩
private def st_10001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LW, 0), (.LO, 2), (.LW, 0), (.LO, 5), (.LW, 1), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10201 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10301 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 3)], [(.RZ, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10701 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10801 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_10901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0)]⟩
private def st_11001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0)]⟩
private def st_11101 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0)]⟩
private def st_11201 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0)]⟩
private def st_11301 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 1), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0)]⟩
private def st_11401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 0)]⟩
private def st_11501 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 0)]⟩
private def st_11601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1)]⟩
private def st_11701 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 1)]⟩
private def st_11801 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1)]⟩
private def st_11901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0)]⟩
private def st_12001 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 8), (.RT, 0)]⟩
private def st_12101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 2), (.LO, 1)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 8), (.RT, 0)]⟩
private def st_12201 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 4), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_12301 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RZ, 0), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_12401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_12501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 2), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_12601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 5), (.RT, 1)]⟩
private def st_12701 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 5), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 1)]⟩
private def st_12801 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 5), (.RT, 1)]⟩
private def st_12901 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 2)]⟩
private def st_13001 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 2)]⟩
private def st_13101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 2)]⟩
private def st_13201 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LW, 1), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RZ, 11), (.RT, 0)]⟩
private def st_13301 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 11), (.RT, 0)]⟩
private def st_13401 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LO, 5), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LZ, 0), (.LW, 1), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 11), (.RT, 0)]⟩
private def st_13501 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_13601 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 5), (.LW, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 3), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 2), (.RT, 1), (.RZ, 2), (.RT, 0)]⟩
private def st_13701 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LW, 1), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RT, 1)]⟩
private def st_13801 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0), (.RT, 0)]⟩
private def st_13901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 0), (.LZ, 0), (.LO, 5), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0), (.RT, 0)]⟩
private def st_14001 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0), (.RO, 0), (.RT, 0)]⟩
private def st_14101 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0), (.RT, 0)]⟩
private def st_14201 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0), (.RT, 0)]⟩
private def st_14301 : GuardedStackState StackMode TokL TokR := ⟨.rA, [(.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 1), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 2), (.RO, 0), (.RT, 0)]⟩
private def st_14401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1)]⟩
private def st_14501 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1)]⟩
private def st_14601 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 0), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 3), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 1)]⟩
private def st_14701 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LO, 4), (.LW, 1), (.LO, 1), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 1)]⟩
private def st_14801 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 1)]⟩
private def st_14901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 1), (.LW, 0), (.LZ, 1), (.LO, 1)], [(.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 1)]⟩
private def st_15001 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 1)]⟩
private def st_15101 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_15201 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_15301 : GuardedStackState StackMode TokL TokR := ⟨.rD, [(.LO, 3), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_15401 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RZ, 0), (.RO, 2), (.RT, 1), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_15501 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 2), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_15601 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 2), (.LO, 1), (.LW, 1), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 3), (.RT, 1), (.RO, 1), (.RZ, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RZ, 2), (.RT, 0)]⟩
private def st_15701 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 0), (.LW, 0), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 3), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 2)]⟩
private def st_15801 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 1), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 2)]⟩
private def st_15901 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LZ, 1), (.LO, 1), (.LZ, 1), (.LO, 1), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 2), (.RT, 0), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 2)]⟩
private def st_16001 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 2), (.LW, 1), (.LZ, 0), (.LW, 2), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 1), (.RZ, 0), (.RO, 2), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RZ, 4), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 1), (.RZ, 0), (.RO, 2), (.RT, 2)]⟩
private def st_16101 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LO, 2), (.LW, 1), (.LO, 4), (.LW, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RO, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_16114 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LW, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩
private def st_239 : GuardedStackState StackMode TokL TokR := ⟨.rB, [(.LZ, 0), (.LO, 11), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 1), (.LO, 1), (.LW, 0), (.LZ, 1), (.LW, 0)], []⟩
private def st_16115 : GuardedStackState StackMode TokL TokR := ⟨.lC, [(.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], [(.RZ, 0), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 1), (.RT, 0), (.RO, 1), (.RT, 0), (.RZ, 5), (.RT, 0)]⟩

private theorem hop_0_1 : iterGuardedStack stepStack 1 st_0 = some st_1 := rfl
private theorem hop_1_4 : iterGuardedStack stepStack 3 st_1 = some st_4 := rfl
private theorem hop_4_7 : iterGuardedStack stepStack 3 st_4 = some st_7 := rfl
private theorem hop_7_17 : iterGuardedStack stepStack 10 st_7 = some st_17 := rfl
private theorem hop_17_26 : iterGuardedStack stepStack 9 st_17 = some st_26 := rfl
private theorem hop_26_62 : iterGuardedStack stepStack 36 st_26 = some st_62 := rfl
private theorem hop_62_95 : iterGuardedStack stepStack 33 st_62 = some st_95 := rfl
private theorem hop_95_238 : iterGuardedStack stepStack 143 st_95 = some st_238 := rfl
private theorem hop_238_301 : iterGuardedStack stepStack 63 st_238 = some st_301 := rfl
private theorem hop_301_401 : iterGuardedStack stepStack 100 st_301 = some st_401 := rfl
private theorem hop_401_501 : iterGuardedStack stepStack 100 st_401 = some st_501 := rfl
private theorem hop_501_601 : iterGuardedStack stepStack 100 st_501 = some st_601 := rfl
private theorem hop_601_701 : iterGuardedStack stepStack 100 st_601 = some st_701 := rfl
private theorem hop_701_801 : iterGuardedStack stepStack 100 st_701 = some st_801 := rfl
private theorem hop_801_901 : iterGuardedStack stepStack 100 st_801 = some st_901 := rfl
private theorem hop_901_1001 : iterGuardedStack stepStack 100 st_901 = some st_1001 := rfl
private theorem hop_1001_1101 : iterGuardedStack stepStack 100 st_1001 = some st_1101 := rfl
private theorem hop_1101_1201 : iterGuardedStack stepStack 100 st_1101 = some st_1201 := rfl
private theorem hop_1201_1301 : iterGuardedStack stepStack 100 st_1201 = some st_1301 := rfl
private theorem hop_1301_1401 : iterGuardedStack stepStack 100 st_1301 = some st_1401 := rfl
private theorem hop_1401_1501 : iterGuardedStack stepStack 100 st_1401 = some st_1501 := rfl
private theorem hop_1501_1601 : iterGuardedStack stepStack 100 st_1501 = some st_1601 := rfl
private theorem hop_1601_1701 : iterGuardedStack stepStack 100 st_1601 = some st_1701 := rfl
private theorem hop_1701_1801 : iterGuardedStack stepStack 100 st_1701 = some st_1801 := rfl
private theorem hop_1801_1901 : iterGuardedStack stepStack 100 st_1801 = some st_1901 := rfl
private theorem hop_1901_2001 : iterGuardedStack stepStack 100 st_1901 = some st_2001 := rfl
private theorem hop_2001_2101 : iterGuardedStack stepStack 100 st_2001 = some st_2101 := rfl
private theorem hop_2101_2201 : iterGuardedStack stepStack 100 st_2101 = some st_2201 := rfl
private theorem hop_2201_2301 : iterGuardedStack stepStack 100 st_2201 = some st_2301 := rfl
private theorem hop_2301_2401 : iterGuardedStack stepStack 100 st_2301 = some st_2401 := rfl
private theorem hop_2401_2501 : iterGuardedStack stepStack 100 st_2401 = some st_2501 := rfl
private theorem hop_2501_2601 : iterGuardedStack stepStack 100 st_2501 = some st_2601 := rfl
private theorem hop_2601_2701 : iterGuardedStack stepStack 100 st_2601 = some st_2701 := rfl
private theorem hop_2701_2801 : iterGuardedStack stepStack 100 st_2701 = some st_2801 := rfl
private theorem hop_2801_2901 : iterGuardedStack stepStack 100 st_2801 = some st_2901 := rfl
private theorem hop_2901_3001 : iterGuardedStack stepStack 100 st_2901 = some st_3001 := rfl
private theorem hop_3001_3101 : iterGuardedStack stepStack 100 st_3001 = some st_3101 := rfl
private theorem hop_3101_3201 : iterGuardedStack stepStack 100 st_3101 = some st_3201 := rfl
private theorem hop_3201_3301 : iterGuardedStack stepStack 100 st_3201 = some st_3301 := rfl
private theorem hop_3301_3401 : iterGuardedStack stepStack 100 st_3301 = some st_3401 := rfl
private theorem hop_3401_3501 : iterGuardedStack stepStack 100 st_3401 = some st_3501 := rfl
private theorem hop_3501_3601 : iterGuardedStack stepStack 100 st_3501 = some st_3601 := rfl
private theorem hop_3601_3701 : iterGuardedStack stepStack 100 st_3601 = some st_3701 := rfl
private theorem hop_3701_3801 : iterGuardedStack stepStack 100 st_3701 = some st_3801 := rfl
private theorem hop_3801_3901 : iterGuardedStack stepStack 100 st_3801 = some st_3901 := rfl
private theorem hop_3901_4001 : iterGuardedStack stepStack 100 st_3901 = some st_4001 := rfl
private theorem hop_4001_4101 : iterGuardedStack stepStack 100 st_4001 = some st_4101 := rfl
private theorem hop_4101_4201 : iterGuardedStack stepStack 100 st_4101 = some st_4201 := rfl
private theorem hop_4201_4301 : iterGuardedStack stepStack 100 st_4201 = some st_4301 := rfl
private theorem hop_4301_4401 : iterGuardedStack stepStack 100 st_4301 = some st_4401 := rfl
private theorem hop_4401_4501 : iterGuardedStack stepStack 100 st_4401 = some st_4501 := rfl
private theorem hop_4501_4601 : iterGuardedStack stepStack 100 st_4501 = some st_4601 := rfl
private theorem hop_4601_4701 : iterGuardedStack stepStack 100 st_4601 = some st_4701 := rfl
private theorem hop_4701_4801 : iterGuardedStack stepStack 100 st_4701 = some st_4801 := rfl
private theorem hop_4801_4901 : iterGuardedStack stepStack 100 st_4801 = some st_4901 := rfl
private theorem hop_4901_5001 : iterGuardedStack stepStack 100 st_4901 = some st_5001 := rfl
private theorem hop_5001_5101 : iterGuardedStack stepStack 100 st_5001 = some st_5101 := rfl
private theorem hop_5101_5201 : iterGuardedStack stepStack 100 st_5101 = some st_5201 := rfl
private theorem hop_5201_5301 : iterGuardedStack stepStack 100 st_5201 = some st_5301 := rfl
private theorem hop_5301_5401 : iterGuardedStack stepStack 100 st_5301 = some st_5401 := rfl
private theorem hop_5401_5501 : iterGuardedStack stepStack 100 st_5401 = some st_5501 := rfl
private theorem hop_5501_5601 : iterGuardedStack stepStack 100 st_5501 = some st_5601 := rfl
private theorem hop_5601_5701 : iterGuardedStack stepStack 100 st_5601 = some st_5701 := rfl
private theorem hop_5701_5801 : iterGuardedStack stepStack 100 st_5701 = some st_5801 := rfl
private theorem hop_5801_5901 : iterGuardedStack stepStack 100 st_5801 = some st_5901 := rfl
private theorem hop_5901_6001 : iterGuardedStack stepStack 100 st_5901 = some st_6001 := rfl
private theorem hop_6001_6101 : iterGuardedStack stepStack 100 st_6001 = some st_6101 := rfl
private theorem hop_6101_6201 : iterGuardedStack stepStack 100 st_6101 = some st_6201 := rfl
private theorem hop_6201_6301 : iterGuardedStack stepStack 100 st_6201 = some st_6301 := rfl
private theorem hop_6301_6401 : iterGuardedStack stepStack 100 st_6301 = some st_6401 := rfl
private theorem hop_6401_6501 : iterGuardedStack stepStack 100 st_6401 = some st_6501 := rfl
private theorem hop_6501_6601 : iterGuardedStack stepStack 100 st_6501 = some st_6601 := rfl
private theorem hop_6601_6701 : iterGuardedStack stepStack 100 st_6601 = some st_6701 := rfl
private theorem hop_6701_6801 : iterGuardedStack stepStack 100 st_6701 = some st_6801 := rfl
private theorem hop_6801_6901 : iterGuardedStack stepStack 100 st_6801 = some st_6901 := rfl
private theorem hop_6901_7001 : iterGuardedStack stepStack 100 st_6901 = some st_7001 := rfl
private theorem hop_7001_7101 : iterGuardedStack stepStack 100 st_7001 = some st_7101 := rfl
private theorem hop_7101_7201 : iterGuardedStack stepStack 100 st_7101 = some st_7201 := rfl
private theorem hop_7201_7301 : iterGuardedStack stepStack 100 st_7201 = some st_7301 := rfl
private theorem hop_7301_7401 : iterGuardedStack stepStack 100 st_7301 = some st_7401 := rfl
private theorem hop_7401_7501 : iterGuardedStack stepStack 100 st_7401 = some st_7501 := rfl
private theorem hop_7501_7601 : iterGuardedStack stepStack 100 st_7501 = some st_7601 := rfl
private theorem hop_7601_7701 : iterGuardedStack stepStack 100 st_7601 = some st_7701 := rfl
private theorem hop_7701_7801 : iterGuardedStack stepStack 100 st_7701 = some st_7801 := rfl
private theorem hop_7801_7901 : iterGuardedStack stepStack 100 st_7801 = some st_7901 := rfl
private theorem hop_7901_8001 : iterGuardedStack stepStack 100 st_7901 = some st_8001 := rfl
private theorem hop_8001_8101 : iterGuardedStack stepStack 100 st_8001 = some st_8101 := rfl
private theorem hop_8101_8201 : iterGuardedStack stepStack 100 st_8101 = some st_8201 := rfl
private theorem hop_8201_8301 : iterGuardedStack stepStack 100 st_8201 = some st_8301 := rfl
private theorem hop_8301_8401 : iterGuardedStack stepStack 100 st_8301 = some st_8401 := rfl
private theorem hop_8401_8501 : iterGuardedStack stepStack 100 st_8401 = some st_8501 := rfl
private theorem hop_8501_8601 : iterGuardedStack stepStack 100 st_8501 = some st_8601 := rfl
private theorem hop_8601_8701 : iterGuardedStack stepStack 100 st_8601 = some st_8701 := rfl
private theorem hop_8701_8801 : iterGuardedStack stepStack 100 st_8701 = some st_8801 := rfl
private theorem hop_8801_8901 : iterGuardedStack stepStack 100 st_8801 = some st_8901 := rfl
private theorem hop_8901_9001 : iterGuardedStack stepStack 100 st_8901 = some st_9001 := rfl
private theorem hop_9001_9101 : iterGuardedStack stepStack 100 st_9001 = some st_9101 := rfl
private theorem hop_9101_9201 : iterGuardedStack stepStack 100 st_9101 = some st_9201 := rfl
private theorem hop_9201_9301 : iterGuardedStack stepStack 100 st_9201 = some st_9301 := rfl
private theorem hop_9301_9401 : iterGuardedStack stepStack 100 st_9301 = some st_9401 := rfl
private theorem hop_9401_9501 : iterGuardedStack stepStack 100 st_9401 = some st_9501 := rfl
private theorem hop_9501_9601 : iterGuardedStack stepStack 100 st_9501 = some st_9601 := rfl
private theorem hop_9601_9701 : iterGuardedStack stepStack 100 st_9601 = some st_9701 := rfl
private theorem hop_9701_9801 : iterGuardedStack stepStack 100 st_9701 = some st_9801 := rfl
private theorem hop_9801_9901 : iterGuardedStack stepStack 100 st_9801 = some st_9901 := rfl
private theorem hop_9901_10001 : iterGuardedStack stepStack 100 st_9901 = some st_10001 := rfl
private theorem hop_10001_10101 : iterGuardedStack stepStack 100 st_10001 = some st_10101 := rfl
private theorem hop_10101_10201 : iterGuardedStack stepStack 100 st_10101 = some st_10201 := rfl
private theorem hop_10201_10301 : iterGuardedStack stepStack 100 st_10201 = some st_10301 := rfl
private theorem hop_10301_10401 : iterGuardedStack stepStack 100 st_10301 = some st_10401 := rfl
private theorem hop_10401_10501 : iterGuardedStack stepStack 100 st_10401 = some st_10501 := rfl
private theorem hop_10501_10601 : iterGuardedStack stepStack 100 st_10501 = some st_10601 := rfl
private theorem hop_10601_10701 : iterGuardedStack stepStack 100 st_10601 = some st_10701 := rfl
private theorem hop_10701_10801 : iterGuardedStack stepStack 100 st_10701 = some st_10801 := rfl
private theorem hop_10801_10901 : iterGuardedStack stepStack 100 st_10801 = some st_10901 := rfl
private theorem hop_10901_11001 : iterGuardedStack stepStack 100 st_10901 = some st_11001 := rfl
private theorem hop_11001_11101 : iterGuardedStack stepStack 100 st_11001 = some st_11101 := rfl
private theorem hop_11101_11201 : iterGuardedStack stepStack 100 st_11101 = some st_11201 := rfl
private theorem hop_11201_11301 : iterGuardedStack stepStack 100 st_11201 = some st_11301 := rfl
private theorem hop_11301_11401 : iterGuardedStack stepStack 100 st_11301 = some st_11401 := rfl
private theorem hop_11401_11501 : iterGuardedStack stepStack 100 st_11401 = some st_11501 := rfl
private theorem hop_11501_11601 : iterGuardedStack stepStack 100 st_11501 = some st_11601 := rfl
private theorem hop_11601_11701 : iterGuardedStack stepStack 100 st_11601 = some st_11701 := rfl
private theorem hop_11701_11801 : iterGuardedStack stepStack 100 st_11701 = some st_11801 := rfl
private theorem hop_11801_11901 : iterGuardedStack stepStack 100 st_11801 = some st_11901 := rfl
private theorem hop_11901_12001 : iterGuardedStack stepStack 100 st_11901 = some st_12001 := rfl
private theorem hop_12001_12101 : iterGuardedStack stepStack 100 st_12001 = some st_12101 := rfl
private theorem hop_12101_12201 : iterGuardedStack stepStack 100 st_12101 = some st_12201 := rfl
private theorem hop_12201_12301 : iterGuardedStack stepStack 100 st_12201 = some st_12301 := rfl
private theorem hop_12301_12401 : iterGuardedStack stepStack 100 st_12301 = some st_12401 := rfl
private theorem hop_12401_12501 : iterGuardedStack stepStack 100 st_12401 = some st_12501 := rfl
private theorem hop_12501_12601 : iterGuardedStack stepStack 100 st_12501 = some st_12601 := rfl
private theorem hop_12601_12701 : iterGuardedStack stepStack 100 st_12601 = some st_12701 := rfl
private theorem hop_12701_12801 : iterGuardedStack stepStack 100 st_12701 = some st_12801 := rfl
private theorem hop_12801_12901 : iterGuardedStack stepStack 100 st_12801 = some st_12901 := rfl
private theorem hop_12901_13001 : iterGuardedStack stepStack 100 st_12901 = some st_13001 := rfl
private theorem hop_13001_13101 : iterGuardedStack stepStack 100 st_13001 = some st_13101 := rfl
private theorem hop_13101_13201 : iterGuardedStack stepStack 100 st_13101 = some st_13201 := rfl
private theorem hop_13201_13301 : iterGuardedStack stepStack 100 st_13201 = some st_13301 := rfl
private theorem hop_13301_13401 : iterGuardedStack stepStack 100 st_13301 = some st_13401 := rfl
private theorem hop_13401_13501 : iterGuardedStack stepStack 100 st_13401 = some st_13501 := rfl
private theorem hop_13501_13601 : iterGuardedStack stepStack 100 st_13501 = some st_13601 := rfl
private theorem hop_13601_13701 : iterGuardedStack stepStack 100 st_13601 = some st_13701 := rfl
private theorem hop_13701_13801 : iterGuardedStack stepStack 100 st_13701 = some st_13801 := rfl
private theorem hop_13801_13901 : iterGuardedStack stepStack 100 st_13801 = some st_13901 := rfl
private theorem hop_13901_14001 : iterGuardedStack stepStack 100 st_13901 = some st_14001 := rfl
private theorem hop_14001_14101 : iterGuardedStack stepStack 100 st_14001 = some st_14101 := rfl
private theorem hop_14101_14201 : iterGuardedStack stepStack 100 st_14101 = some st_14201 := rfl
private theorem hop_14201_14301 : iterGuardedStack stepStack 100 st_14201 = some st_14301 := rfl
private theorem hop_14301_14401 : iterGuardedStack stepStack 100 st_14301 = some st_14401 := rfl
private theorem hop_14401_14501 : iterGuardedStack stepStack 100 st_14401 = some st_14501 := rfl
private theorem hop_14501_14601 : iterGuardedStack stepStack 100 st_14501 = some st_14601 := rfl
private theorem hop_14601_14701 : iterGuardedStack stepStack 100 st_14601 = some st_14701 := rfl
private theorem hop_14701_14801 : iterGuardedStack stepStack 100 st_14701 = some st_14801 := rfl
private theorem hop_14801_14901 : iterGuardedStack stepStack 100 st_14801 = some st_14901 := rfl
private theorem hop_14901_15001 : iterGuardedStack stepStack 100 st_14901 = some st_15001 := rfl
private theorem hop_15001_15101 : iterGuardedStack stepStack 100 st_15001 = some st_15101 := rfl
private theorem hop_15101_15201 : iterGuardedStack stepStack 100 st_15101 = some st_15201 := rfl
private theorem hop_15201_15301 : iterGuardedStack stepStack 100 st_15201 = some st_15301 := rfl
private theorem hop_15301_15401 : iterGuardedStack stepStack 100 st_15301 = some st_15401 := rfl
private theorem hop_15401_15501 : iterGuardedStack stepStack 100 st_15401 = some st_15501 := rfl
private theorem hop_15501_15601 : iterGuardedStack stepStack 100 st_15501 = some st_15601 := rfl
private theorem hop_15601_15701 : iterGuardedStack stepStack 100 st_15601 = some st_15701 := rfl
private theorem hop_15701_15801 : iterGuardedStack stepStack 100 st_15701 = some st_15801 := rfl
private theorem hop_15801_15901 : iterGuardedStack stepStack 100 st_15801 = some st_15901 := rfl
private theorem hop_15901_16001 : iterGuardedStack stepStack 100 st_15901 = some st_16001 := rfl
private theorem hop_16001_16101 : iterGuardedStack stepStack 100 st_16001 = some st_16101 := rfl
private theorem hop_16101_16114 : iterGuardedStack stepStack 13 st_16101 = some st_16114 := rfl
private theorem orb_238_step : stepStack st_238 = some st_239 := rfl
private theorem orb_16114_step : stepStack st_16114 = some st_16115 := rfl

private theorem seg_0_4 : iterGuardedStack stepStack 4 st_0 = some st_4 :=
  iterStack_trans_eq 1 3 4 st_0 st_1 st_4 rfl hop_0_1 hop_1_4
private theorem seg_7_26 : iterGuardedStack stepStack 19 st_7 = some st_26 :=
  iterStack_trans_eq 10 9 19 st_7 st_17 st_26 rfl hop_7_17 hop_17_26
private theorem seg_4_26 : iterGuardedStack stepStack 22 st_4 = some st_26 :=
  iterStack_trans_eq 3 19 22 st_4 st_7 st_26 rfl hop_4_7 seg_7_26
private theorem seg_0_26 : iterGuardedStack stepStack 26 st_0 = some st_26 :=
  iterStack_trans_eq 4 22 26 st_0 st_4 st_26 rfl seg_0_4 seg_4_26
private theorem seg_26_95 : iterGuardedStack stepStack 69 st_26 = some st_95 :=
  iterStack_trans_eq 36 33 69 st_26 st_62 st_95 rfl hop_26_62 hop_62_95
private theorem seg_238_401 : iterGuardedStack stepStack 163 st_238 = some st_401 :=
  iterStack_trans_eq 63 100 163 st_238 st_301 st_401 rfl hop_238_301 hop_301_401
private theorem seg_95_401 : iterGuardedStack stepStack 306 st_95 = some st_401 :=
  iterStack_trans_eq 143 163 306 st_95 st_238 st_401 rfl hop_95_238 seg_238_401
private theorem seg_26_401 : iterGuardedStack stepStack 375 st_26 = some st_401 :=
  iterStack_trans_eq 69 306 375 st_26 st_95 st_401 rfl seg_26_95 seg_95_401
private theorem seg_0_401 : iterGuardedStack stepStack 401 st_0 = some st_401 :=
  iterStack_trans_eq 26 375 401 st_0 st_26 st_401 rfl seg_0_26 seg_26_401
private theorem seg_401_601 : iterGuardedStack stepStack 200 st_401 = some st_601 :=
  iterStack_trans_eq 100 100 200 st_401 st_501 st_601 rfl hop_401_501 hop_501_601
private theorem seg_701_901 : iterGuardedStack stepStack 200 st_701 = some st_901 :=
  iterStack_trans_eq 100 100 200 st_701 st_801 st_901 rfl hop_701_801 hop_801_901
private theorem seg_601_901 : iterGuardedStack stepStack 300 st_601 = some st_901 :=
  iterStack_trans_eq 100 200 300 st_601 st_701 st_901 rfl hop_601_701 seg_701_901
private theorem seg_401_901 : iterGuardedStack stepStack 500 st_401 = some st_901 :=
  iterStack_trans_eq 200 300 500 st_401 st_601 st_901 rfl seg_401_601 seg_601_901
private theorem seg_1001_1201 : iterGuardedStack stepStack 200 st_1001 = some st_1201 :=
  iterStack_trans_eq 100 100 200 st_1001 st_1101 st_1201 rfl hop_1001_1101 hop_1101_1201
private theorem seg_901_1201 : iterGuardedStack stepStack 300 st_901 = some st_1201 :=
  iterStack_trans_eq 100 200 300 st_901 st_1001 st_1201 rfl hop_901_1001 seg_1001_1201
private theorem seg_1301_1501 : iterGuardedStack stepStack 200 st_1301 = some st_1501 :=
  iterStack_trans_eq 100 100 200 st_1301 st_1401 st_1501 rfl hop_1301_1401 hop_1401_1501
private theorem seg_1201_1501 : iterGuardedStack stepStack 300 st_1201 = some st_1501 :=
  iterStack_trans_eq 100 200 300 st_1201 st_1301 st_1501 rfl hop_1201_1301 seg_1301_1501
private theorem seg_901_1501 : iterGuardedStack stepStack 600 st_901 = some st_1501 :=
  iterStack_trans_eq 300 300 600 st_901 st_1201 st_1501 rfl seg_901_1201 seg_1201_1501
private theorem seg_401_1501 : iterGuardedStack stepStack 1100 st_401 = some st_1501 :=
  iterStack_trans_eq 500 600 1100 st_401 st_901 st_1501 rfl seg_401_901 seg_901_1501
private theorem seg_0_1501 : iterGuardedStack stepStack 1501 st_0 = some st_1501 :=
  iterStack_trans_eq 401 1100 1501 st_0 st_401 st_1501 rfl seg_0_401 seg_401_1501
private theorem seg_1501_1701 : iterGuardedStack stepStack 200 st_1501 = some st_1701 :=
  iterStack_trans_eq 100 100 200 st_1501 st_1601 st_1701 rfl hop_1501_1601 hop_1601_1701
private theorem seg_1801_2001 : iterGuardedStack stepStack 200 st_1801 = some st_2001 :=
  iterStack_trans_eq 100 100 200 st_1801 st_1901 st_2001 rfl hop_1801_1901 hop_1901_2001
private theorem seg_1701_2001 : iterGuardedStack stepStack 300 st_1701 = some st_2001 :=
  iterStack_trans_eq 100 200 300 st_1701 st_1801 st_2001 rfl hop_1701_1801 seg_1801_2001
private theorem seg_1501_2001 : iterGuardedStack stepStack 500 st_1501 = some st_2001 :=
  iterStack_trans_eq 200 300 500 st_1501 st_1701 st_2001 rfl seg_1501_1701 seg_1701_2001
private theorem seg_2001_2201 : iterGuardedStack stepStack 200 st_2001 = some st_2201 :=
  iterStack_trans_eq 100 100 200 st_2001 st_2101 st_2201 rfl hop_2001_2101 hop_2101_2201
private theorem seg_2301_2501 : iterGuardedStack stepStack 200 st_2301 = some st_2501 :=
  iterStack_trans_eq 100 100 200 st_2301 st_2401 st_2501 rfl hop_2301_2401 hop_2401_2501
private theorem seg_2201_2501 : iterGuardedStack stepStack 300 st_2201 = some st_2501 :=
  iterStack_trans_eq 100 200 300 st_2201 st_2301 st_2501 rfl hop_2201_2301 seg_2301_2501
private theorem seg_2001_2501 : iterGuardedStack stepStack 500 st_2001 = some st_2501 :=
  iterStack_trans_eq 200 300 500 st_2001 st_2201 st_2501 rfl seg_2001_2201 seg_2201_2501
private theorem seg_1501_2501 : iterGuardedStack stepStack 1000 st_1501 = some st_2501 :=
  iterStack_trans_eq 500 500 1000 st_1501 st_2001 st_2501 rfl seg_1501_2001 seg_2001_2501
private theorem seg_2501_2701 : iterGuardedStack stepStack 200 st_2501 = some st_2701 :=
  iterStack_trans_eq 100 100 200 st_2501 st_2601 st_2701 rfl hop_2501_2601 hop_2601_2701
private theorem seg_2801_3001 : iterGuardedStack stepStack 200 st_2801 = some st_3001 :=
  iterStack_trans_eq 100 100 200 st_2801 st_2901 st_3001 rfl hop_2801_2901 hop_2901_3001
private theorem seg_2701_3001 : iterGuardedStack stepStack 300 st_2701 = some st_3001 :=
  iterStack_trans_eq 100 200 300 st_2701 st_2801 st_3001 rfl hop_2701_2801 seg_2801_3001
private theorem seg_2501_3001 : iterGuardedStack stepStack 500 st_2501 = some st_3001 :=
  iterStack_trans_eq 200 300 500 st_2501 st_2701 st_3001 rfl seg_2501_2701 seg_2701_3001
private theorem seg_3101_3301 : iterGuardedStack stepStack 200 st_3101 = some st_3301 :=
  iterStack_trans_eq 100 100 200 st_3101 st_3201 st_3301 rfl hop_3101_3201 hop_3201_3301
private theorem seg_3001_3301 : iterGuardedStack stepStack 300 st_3001 = some st_3301 :=
  iterStack_trans_eq 100 200 300 st_3001 st_3101 st_3301 rfl hop_3001_3101 seg_3101_3301
private theorem seg_3401_3601 : iterGuardedStack stepStack 200 st_3401 = some st_3601 :=
  iterStack_trans_eq 100 100 200 st_3401 st_3501 st_3601 rfl hop_3401_3501 hop_3501_3601
private theorem seg_3301_3601 : iterGuardedStack stepStack 300 st_3301 = some st_3601 :=
  iterStack_trans_eq 100 200 300 st_3301 st_3401 st_3601 rfl hop_3301_3401 seg_3401_3601
private theorem seg_3001_3601 : iterGuardedStack stepStack 600 st_3001 = some st_3601 :=
  iterStack_trans_eq 300 300 600 st_3001 st_3301 st_3601 rfl seg_3001_3301 seg_3301_3601
private theorem seg_2501_3601 : iterGuardedStack stepStack 1100 st_2501 = some st_3601 :=
  iterStack_trans_eq 500 600 1100 st_2501 st_3001 st_3601 rfl seg_2501_3001 seg_3001_3601
private theorem seg_1501_3601 : iterGuardedStack stepStack 2100 st_1501 = some st_3601 :=
  iterStack_trans_eq 1000 1100 2100 st_1501 st_2501 st_3601 rfl seg_1501_2501 seg_2501_3601
private theorem seg_0_3601 : iterGuardedStack stepStack 3601 st_0 = some st_3601 :=
  iterStack_trans_eq 1501 2100 3601 st_0 st_1501 st_3601 rfl seg_0_1501 seg_1501_3601
private theorem seg_3601_3801 : iterGuardedStack stepStack 200 st_3601 = some st_3801 :=
  iterStack_trans_eq 100 100 200 st_3601 st_3701 st_3801 rfl hop_3601_3701 hop_3701_3801
private theorem seg_3901_4101 : iterGuardedStack stepStack 200 st_3901 = some st_4101 :=
  iterStack_trans_eq 100 100 200 st_3901 st_4001 st_4101 rfl hop_3901_4001 hop_4001_4101
private theorem seg_3801_4101 : iterGuardedStack stepStack 300 st_3801 = some st_4101 :=
  iterStack_trans_eq 100 200 300 st_3801 st_3901 st_4101 rfl hop_3801_3901 seg_3901_4101
private theorem seg_3601_4101 : iterGuardedStack stepStack 500 st_3601 = some st_4101 :=
  iterStack_trans_eq 200 300 500 st_3601 st_3801 st_4101 rfl seg_3601_3801 seg_3801_4101
private theorem seg_4101_4301 : iterGuardedStack stepStack 200 st_4101 = some st_4301 :=
  iterStack_trans_eq 100 100 200 st_4101 st_4201 st_4301 rfl hop_4101_4201 hop_4201_4301
private theorem seg_4401_4601 : iterGuardedStack stepStack 200 st_4401 = some st_4601 :=
  iterStack_trans_eq 100 100 200 st_4401 st_4501 st_4601 rfl hop_4401_4501 hop_4501_4601
private theorem seg_4301_4601 : iterGuardedStack stepStack 300 st_4301 = some st_4601 :=
  iterStack_trans_eq 100 200 300 st_4301 st_4401 st_4601 rfl hop_4301_4401 seg_4401_4601
private theorem seg_4101_4601 : iterGuardedStack stepStack 500 st_4101 = some st_4601 :=
  iterStack_trans_eq 200 300 500 st_4101 st_4301 st_4601 rfl seg_4101_4301 seg_4301_4601
private theorem seg_3601_4601 : iterGuardedStack stepStack 1000 st_3601 = some st_4601 :=
  iterStack_trans_eq 500 500 1000 st_3601 st_4101 st_4601 rfl seg_3601_4101 seg_4101_4601
private theorem seg_4601_4801 : iterGuardedStack stepStack 200 st_4601 = some st_4801 :=
  iterStack_trans_eq 100 100 200 st_4601 st_4701 st_4801 rfl hop_4601_4701 hop_4701_4801
private theorem seg_4901_5101 : iterGuardedStack stepStack 200 st_4901 = some st_5101 :=
  iterStack_trans_eq 100 100 200 st_4901 st_5001 st_5101 rfl hop_4901_5001 hop_5001_5101
private theorem seg_4801_5101 : iterGuardedStack stepStack 300 st_4801 = some st_5101 :=
  iterStack_trans_eq 100 200 300 st_4801 st_4901 st_5101 rfl hop_4801_4901 seg_4901_5101
private theorem seg_4601_5101 : iterGuardedStack stepStack 500 st_4601 = some st_5101 :=
  iterStack_trans_eq 200 300 500 st_4601 st_4801 st_5101 rfl seg_4601_4801 seg_4801_5101
private theorem seg_5201_5401 : iterGuardedStack stepStack 200 st_5201 = some st_5401 :=
  iterStack_trans_eq 100 100 200 st_5201 st_5301 st_5401 rfl hop_5201_5301 hop_5301_5401
private theorem seg_5101_5401 : iterGuardedStack stepStack 300 st_5101 = some st_5401 :=
  iterStack_trans_eq 100 200 300 st_5101 st_5201 st_5401 rfl hop_5101_5201 seg_5201_5401
private theorem seg_5501_5701 : iterGuardedStack stepStack 200 st_5501 = some st_5701 :=
  iterStack_trans_eq 100 100 200 st_5501 st_5601 st_5701 rfl hop_5501_5601 hop_5601_5701
private theorem seg_5401_5701 : iterGuardedStack stepStack 300 st_5401 = some st_5701 :=
  iterStack_trans_eq 100 200 300 st_5401 st_5501 st_5701 rfl hop_5401_5501 seg_5501_5701
private theorem seg_5101_5701 : iterGuardedStack stepStack 600 st_5101 = some st_5701 :=
  iterStack_trans_eq 300 300 600 st_5101 st_5401 st_5701 rfl seg_5101_5401 seg_5401_5701
private theorem seg_4601_5701 : iterGuardedStack stepStack 1100 st_4601 = some st_5701 :=
  iterStack_trans_eq 500 600 1100 st_4601 st_5101 st_5701 rfl seg_4601_5101 seg_5101_5701
private theorem seg_3601_5701 : iterGuardedStack stepStack 2100 st_3601 = some st_5701 :=
  iterStack_trans_eq 1000 1100 2100 st_3601 st_4601 st_5701 rfl seg_3601_4601 seg_4601_5701
private theorem seg_5701_5901 : iterGuardedStack stepStack 200 st_5701 = some st_5901 :=
  iterStack_trans_eq 100 100 200 st_5701 st_5801 st_5901 rfl hop_5701_5801 hop_5801_5901
private theorem seg_6001_6201 : iterGuardedStack stepStack 200 st_6001 = some st_6201 :=
  iterStack_trans_eq 100 100 200 st_6001 st_6101 st_6201 rfl hop_6001_6101 hop_6101_6201
private theorem seg_5901_6201 : iterGuardedStack stepStack 300 st_5901 = some st_6201 :=
  iterStack_trans_eq 100 200 300 st_5901 st_6001 st_6201 rfl hop_5901_6001 seg_6001_6201
private theorem seg_5701_6201 : iterGuardedStack stepStack 500 st_5701 = some st_6201 :=
  iterStack_trans_eq 200 300 500 st_5701 st_5901 st_6201 rfl seg_5701_5901 seg_5901_6201
private theorem seg_6201_6401 : iterGuardedStack stepStack 200 st_6201 = some st_6401 :=
  iterStack_trans_eq 100 100 200 st_6201 st_6301 st_6401 rfl hop_6201_6301 hop_6301_6401
private theorem seg_6501_6701 : iterGuardedStack stepStack 200 st_6501 = some st_6701 :=
  iterStack_trans_eq 100 100 200 st_6501 st_6601 st_6701 rfl hop_6501_6601 hop_6601_6701
private theorem seg_6401_6701 : iterGuardedStack stepStack 300 st_6401 = some st_6701 :=
  iterStack_trans_eq 100 200 300 st_6401 st_6501 st_6701 rfl hop_6401_6501 seg_6501_6701
private theorem seg_6201_6701 : iterGuardedStack stepStack 500 st_6201 = some st_6701 :=
  iterStack_trans_eq 200 300 500 st_6201 st_6401 st_6701 rfl seg_6201_6401 seg_6401_6701
private theorem seg_5701_6701 : iterGuardedStack stepStack 1000 st_5701 = some st_6701 :=
  iterStack_trans_eq 500 500 1000 st_5701 st_6201 st_6701 rfl seg_5701_6201 seg_6201_6701
private theorem seg_6701_6901 : iterGuardedStack stepStack 200 st_6701 = some st_6901 :=
  iterStack_trans_eq 100 100 200 st_6701 st_6801 st_6901 rfl hop_6701_6801 hop_6801_6901
private theorem seg_7001_7201 : iterGuardedStack stepStack 200 st_7001 = some st_7201 :=
  iterStack_trans_eq 100 100 200 st_7001 st_7101 st_7201 rfl hop_7001_7101 hop_7101_7201
private theorem seg_6901_7201 : iterGuardedStack stepStack 300 st_6901 = some st_7201 :=
  iterStack_trans_eq 100 200 300 st_6901 st_7001 st_7201 rfl hop_6901_7001 seg_7001_7201
private theorem seg_6701_7201 : iterGuardedStack stepStack 500 st_6701 = some st_7201 :=
  iterStack_trans_eq 200 300 500 st_6701 st_6901 st_7201 rfl seg_6701_6901 seg_6901_7201
private theorem seg_7301_7501 : iterGuardedStack stepStack 200 st_7301 = some st_7501 :=
  iterStack_trans_eq 100 100 200 st_7301 st_7401 st_7501 rfl hop_7301_7401 hop_7401_7501
private theorem seg_7201_7501 : iterGuardedStack stepStack 300 st_7201 = some st_7501 :=
  iterStack_trans_eq 100 200 300 st_7201 st_7301 st_7501 rfl hop_7201_7301 seg_7301_7501
private theorem seg_7601_7801 : iterGuardedStack stepStack 200 st_7601 = some st_7801 :=
  iterStack_trans_eq 100 100 200 st_7601 st_7701 st_7801 rfl hop_7601_7701 hop_7701_7801
private theorem seg_7501_7801 : iterGuardedStack stepStack 300 st_7501 = some st_7801 :=
  iterStack_trans_eq 100 200 300 st_7501 st_7601 st_7801 rfl hop_7501_7601 seg_7601_7801
private theorem seg_7201_7801 : iterGuardedStack stepStack 600 st_7201 = some st_7801 :=
  iterStack_trans_eq 300 300 600 st_7201 st_7501 st_7801 rfl seg_7201_7501 seg_7501_7801
private theorem seg_6701_7801 : iterGuardedStack stepStack 1100 st_6701 = some st_7801 :=
  iterStack_trans_eq 500 600 1100 st_6701 st_7201 st_7801 rfl seg_6701_7201 seg_7201_7801
private theorem seg_5701_7801 : iterGuardedStack stepStack 2100 st_5701 = some st_7801 :=
  iterStack_trans_eq 1000 1100 2100 st_5701 st_6701 st_7801 rfl seg_5701_6701 seg_6701_7801
private theorem seg_3601_7801 : iterGuardedStack stepStack 4200 st_3601 = some st_7801 :=
  iterStack_trans_eq 2100 2100 4200 st_3601 st_5701 st_7801 rfl seg_3601_5701 seg_5701_7801
private theorem seg_0_7801 : iterGuardedStack stepStack 7801 st_0 = some st_7801 :=
  iterStack_trans_eq 3601 4200 7801 st_0 st_3601 st_7801 rfl seg_0_3601 seg_3601_7801
private theorem seg_7801_8001 : iterGuardedStack stepStack 200 st_7801 = some st_8001 :=
  iterStack_trans_eq 100 100 200 st_7801 st_7901 st_8001 rfl hop_7801_7901 hop_7901_8001
private theorem seg_8101_8301 : iterGuardedStack stepStack 200 st_8101 = some st_8301 :=
  iterStack_trans_eq 100 100 200 st_8101 st_8201 st_8301 rfl hop_8101_8201 hop_8201_8301
private theorem seg_8001_8301 : iterGuardedStack stepStack 300 st_8001 = some st_8301 :=
  iterStack_trans_eq 100 200 300 st_8001 st_8101 st_8301 rfl hop_8001_8101 seg_8101_8301
private theorem seg_7801_8301 : iterGuardedStack stepStack 500 st_7801 = some st_8301 :=
  iterStack_trans_eq 200 300 500 st_7801 st_8001 st_8301 rfl seg_7801_8001 seg_8001_8301
private theorem seg_8301_8501 : iterGuardedStack stepStack 200 st_8301 = some st_8501 :=
  iterStack_trans_eq 100 100 200 st_8301 st_8401 st_8501 rfl hop_8301_8401 hop_8401_8501
private theorem seg_8601_8801 : iterGuardedStack stepStack 200 st_8601 = some st_8801 :=
  iterStack_trans_eq 100 100 200 st_8601 st_8701 st_8801 rfl hop_8601_8701 hop_8701_8801
private theorem seg_8501_8801 : iterGuardedStack stepStack 300 st_8501 = some st_8801 :=
  iterStack_trans_eq 100 200 300 st_8501 st_8601 st_8801 rfl hop_8501_8601 seg_8601_8801
private theorem seg_8301_8801 : iterGuardedStack stepStack 500 st_8301 = some st_8801 :=
  iterStack_trans_eq 200 300 500 st_8301 st_8501 st_8801 rfl seg_8301_8501 seg_8501_8801
private theorem seg_7801_8801 : iterGuardedStack stepStack 1000 st_7801 = some st_8801 :=
  iterStack_trans_eq 500 500 1000 st_7801 st_8301 st_8801 rfl seg_7801_8301 seg_8301_8801
private theorem seg_8801_9001 : iterGuardedStack stepStack 200 st_8801 = some st_9001 :=
  iterStack_trans_eq 100 100 200 st_8801 st_8901 st_9001 rfl hop_8801_8901 hop_8901_9001
private theorem seg_9101_9301 : iterGuardedStack stepStack 200 st_9101 = some st_9301 :=
  iterStack_trans_eq 100 100 200 st_9101 st_9201 st_9301 rfl hop_9101_9201 hop_9201_9301
private theorem seg_9001_9301 : iterGuardedStack stepStack 300 st_9001 = some st_9301 :=
  iterStack_trans_eq 100 200 300 st_9001 st_9101 st_9301 rfl hop_9001_9101 seg_9101_9301
private theorem seg_8801_9301 : iterGuardedStack stepStack 500 st_8801 = some st_9301 :=
  iterStack_trans_eq 200 300 500 st_8801 st_9001 st_9301 rfl seg_8801_9001 seg_9001_9301
private theorem seg_9401_9601 : iterGuardedStack stepStack 200 st_9401 = some st_9601 :=
  iterStack_trans_eq 100 100 200 st_9401 st_9501 st_9601 rfl hop_9401_9501 hop_9501_9601
private theorem seg_9301_9601 : iterGuardedStack stepStack 300 st_9301 = some st_9601 :=
  iterStack_trans_eq 100 200 300 st_9301 st_9401 st_9601 rfl hop_9301_9401 seg_9401_9601
private theorem seg_9701_9901 : iterGuardedStack stepStack 200 st_9701 = some st_9901 :=
  iterStack_trans_eq 100 100 200 st_9701 st_9801 st_9901 rfl hop_9701_9801 hop_9801_9901
private theorem seg_9601_9901 : iterGuardedStack stepStack 300 st_9601 = some st_9901 :=
  iterStack_trans_eq 100 200 300 st_9601 st_9701 st_9901 rfl hop_9601_9701 seg_9701_9901
private theorem seg_9301_9901 : iterGuardedStack stepStack 600 st_9301 = some st_9901 :=
  iterStack_trans_eq 300 300 600 st_9301 st_9601 st_9901 rfl seg_9301_9601 seg_9601_9901
private theorem seg_8801_9901 : iterGuardedStack stepStack 1100 st_8801 = some st_9901 :=
  iterStack_trans_eq 500 600 1100 st_8801 st_9301 st_9901 rfl seg_8801_9301 seg_9301_9901
private theorem seg_7801_9901 : iterGuardedStack stepStack 2100 st_7801 = some st_9901 :=
  iterStack_trans_eq 1000 1100 2100 st_7801 st_8801 st_9901 rfl seg_7801_8801 seg_8801_9901
private theorem seg_9901_10101 : iterGuardedStack stepStack 200 st_9901 = some st_10101 :=
  iterStack_trans_eq 100 100 200 st_9901 st_10001 st_10101 rfl hop_9901_10001 hop_10001_10101
private theorem seg_10201_10401 : iterGuardedStack stepStack 200 st_10201 = some st_10401 :=
  iterStack_trans_eq 100 100 200 st_10201 st_10301 st_10401 rfl hop_10201_10301 hop_10301_10401
private theorem seg_10101_10401 : iterGuardedStack stepStack 300 st_10101 = some st_10401 :=
  iterStack_trans_eq 100 200 300 st_10101 st_10201 st_10401 rfl hop_10101_10201 seg_10201_10401
private theorem seg_9901_10401 : iterGuardedStack stepStack 500 st_9901 = some st_10401 :=
  iterStack_trans_eq 200 300 500 st_9901 st_10101 st_10401 rfl seg_9901_10101 seg_10101_10401
private theorem seg_10401_10601 : iterGuardedStack stepStack 200 st_10401 = some st_10601 :=
  iterStack_trans_eq 100 100 200 st_10401 st_10501 st_10601 rfl hop_10401_10501 hop_10501_10601
private theorem seg_10701_10901 : iterGuardedStack stepStack 200 st_10701 = some st_10901 :=
  iterStack_trans_eq 100 100 200 st_10701 st_10801 st_10901 rfl hop_10701_10801 hop_10801_10901
private theorem seg_10601_10901 : iterGuardedStack stepStack 300 st_10601 = some st_10901 :=
  iterStack_trans_eq 100 200 300 st_10601 st_10701 st_10901 rfl hop_10601_10701 seg_10701_10901
private theorem seg_10401_10901 : iterGuardedStack stepStack 500 st_10401 = some st_10901 :=
  iterStack_trans_eq 200 300 500 st_10401 st_10601 st_10901 rfl seg_10401_10601 seg_10601_10901
private theorem seg_9901_10901 : iterGuardedStack stepStack 1000 st_9901 = some st_10901 :=
  iterStack_trans_eq 500 500 1000 st_9901 st_10401 st_10901 rfl seg_9901_10401 seg_10401_10901
private theorem seg_10901_11101 : iterGuardedStack stepStack 200 st_10901 = some st_11101 :=
  iterStack_trans_eq 100 100 200 st_10901 st_11001 st_11101 rfl hop_10901_11001 hop_11001_11101
private theorem seg_11201_11401 : iterGuardedStack stepStack 200 st_11201 = some st_11401 :=
  iterStack_trans_eq 100 100 200 st_11201 st_11301 st_11401 rfl hop_11201_11301 hop_11301_11401
private theorem seg_11101_11401 : iterGuardedStack stepStack 300 st_11101 = some st_11401 :=
  iterStack_trans_eq 100 200 300 st_11101 st_11201 st_11401 rfl hop_11101_11201 seg_11201_11401
private theorem seg_10901_11401 : iterGuardedStack stepStack 500 st_10901 = some st_11401 :=
  iterStack_trans_eq 200 300 500 st_10901 st_11101 st_11401 rfl seg_10901_11101 seg_11101_11401
private theorem seg_11501_11701 : iterGuardedStack stepStack 200 st_11501 = some st_11701 :=
  iterStack_trans_eq 100 100 200 st_11501 st_11601 st_11701 rfl hop_11501_11601 hop_11601_11701
private theorem seg_11401_11701 : iterGuardedStack stepStack 300 st_11401 = some st_11701 :=
  iterStack_trans_eq 100 200 300 st_11401 st_11501 st_11701 rfl hop_11401_11501 seg_11501_11701
private theorem seg_11801_12001 : iterGuardedStack stepStack 200 st_11801 = some st_12001 :=
  iterStack_trans_eq 100 100 200 st_11801 st_11901 st_12001 rfl hop_11801_11901 hop_11901_12001
private theorem seg_11701_12001 : iterGuardedStack stepStack 300 st_11701 = some st_12001 :=
  iterStack_trans_eq 100 200 300 st_11701 st_11801 st_12001 rfl hop_11701_11801 seg_11801_12001
private theorem seg_11401_12001 : iterGuardedStack stepStack 600 st_11401 = some st_12001 :=
  iterStack_trans_eq 300 300 600 st_11401 st_11701 st_12001 rfl seg_11401_11701 seg_11701_12001
private theorem seg_10901_12001 : iterGuardedStack stepStack 1100 st_10901 = some st_12001 :=
  iterStack_trans_eq 500 600 1100 st_10901 st_11401 st_12001 rfl seg_10901_11401 seg_11401_12001
private theorem seg_9901_12001 : iterGuardedStack stepStack 2100 st_9901 = some st_12001 :=
  iterStack_trans_eq 1000 1100 2100 st_9901 st_10901 st_12001 rfl seg_9901_10901 seg_10901_12001
private theorem seg_7801_12001 : iterGuardedStack stepStack 4200 st_7801 = some st_12001 :=
  iterStack_trans_eq 2100 2100 4200 st_7801 st_9901 st_12001 rfl seg_7801_9901 seg_9901_12001
private theorem seg_12001_12201 : iterGuardedStack stepStack 200 st_12001 = some st_12201 :=
  iterStack_trans_eq 100 100 200 st_12001 st_12101 st_12201 rfl hop_12001_12101 hop_12101_12201
private theorem seg_12301_12501 : iterGuardedStack stepStack 200 st_12301 = some st_12501 :=
  iterStack_trans_eq 100 100 200 st_12301 st_12401 st_12501 rfl hop_12301_12401 hop_12401_12501
private theorem seg_12201_12501 : iterGuardedStack stepStack 300 st_12201 = some st_12501 :=
  iterStack_trans_eq 100 200 300 st_12201 st_12301 st_12501 rfl hop_12201_12301 seg_12301_12501
private theorem seg_12001_12501 : iterGuardedStack stepStack 500 st_12001 = some st_12501 :=
  iterStack_trans_eq 200 300 500 st_12001 st_12201 st_12501 rfl seg_12001_12201 seg_12201_12501
private theorem seg_12501_12701 : iterGuardedStack stepStack 200 st_12501 = some st_12701 :=
  iterStack_trans_eq 100 100 200 st_12501 st_12601 st_12701 rfl hop_12501_12601 hop_12601_12701
private theorem seg_12801_13001 : iterGuardedStack stepStack 200 st_12801 = some st_13001 :=
  iterStack_trans_eq 100 100 200 st_12801 st_12901 st_13001 rfl hop_12801_12901 hop_12901_13001
private theorem seg_12701_13001 : iterGuardedStack stepStack 300 st_12701 = some st_13001 :=
  iterStack_trans_eq 100 200 300 st_12701 st_12801 st_13001 rfl hop_12701_12801 seg_12801_13001
private theorem seg_12501_13001 : iterGuardedStack stepStack 500 st_12501 = some st_13001 :=
  iterStack_trans_eq 200 300 500 st_12501 st_12701 st_13001 rfl seg_12501_12701 seg_12701_13001
private theorem seg_12001_13001 : iterGuardedStack stepStack 1000 st_12001 = some st_13001 :=
  iterStack_trans_eq 500 500 1000 st_12001 st_12501 st_13001 rfl seg_12001_12501 seg_12501_13001
private theorem seg_13001_13201 : iterGuardedStack stepStack 200 st_13001 = some st_13201 :=
  iterStack_trans_eq 100 100 200 st_13001 st_13101 st_13201 rfl hop_13001_13101 hop_13101_13201
private theorem seg_13301_13501 : iterGuardedStack stepStack 200 st_13301 = some st_13501 :=
  iterStack_trans_eq 100 100 200 st_13301 st_13401 st_13501 rfl hop_13301_13401 hop_13401_13501
private theorem seg_13201_13501 : iterGuardedStack stepStack 300 st_13201 = some st_13501 :=
  iterStack_trans_eq 100 200 300 st_13201 st_13301 st_13501 rfl hop_13201_13301 seg_13301_13501
private theorem seg_13001_13501 : iterGuardedStack stepStack 500 st_13001 = some st_13501 :=
  iterStack_trans_eq 200 300 500 st_13001 st_13201 st_13501 rfl seg_13001_13201 seg_13201_13501
private theorem seg_13601_13801 : iterGuardedStack stepStack 200 st_13601 = some st_13801 :=
  iterStack_trans_eq 100 100 200 st_13601 st_13701 st_13801 rfl hop_13601_13701 hop_13701_13801
private theorem seg_13501_13801 : iterGuardedStack stepStack 300 st_13501 = some st_13801 :=
  iterStack_trans_eq 100 200 300 st_13501 st_13601 st_13801 rfl hop_13501_13601 seg_13601_13801
private theorem seg_13901_14101 : iterGuardedStack stepStack 200 st_13901 = some st_14101 :=
  iterStack_trans_eq 100 100 200 st_13901 st_14001 st_14101 rfl hop_13901_14001 hop_14001_14101
private theorem seg_13801_14101 : iterGuardedStack stepStack 300 st_13801 = some st_14101 :=
  iterStack_trans_eq 100 200 300 st_13801 st_13901 st_14101 rfl hop_13801_13901 seg_13901_14101
private theorem seg_13501_14101 : iterGuardedStack stepStack 600 st_13501 = some st_14101 :=
  iterStack_trans_eq 300 300 600 st_13501 st_13801 st_14101 rfl seg_13501_13801 seg_13801_14101
private theorem seg_13001_14101 : iterGuardedStack stepStack 1100 st_13001 = some st_14101 :=
  iterStack_trans_eq 500 600 1100 st_13001 st_13501 st_14101 rfl seg_13001_13501 seg_13501_14101
private theorem seg_12001_14101 : iterGuardedStack stepStack 2100 st_12001 = some st_14101 :=
  iterStack_trans_eq 1000 1100 2100 st_12001 st_13001 st_14101 rfl seg_12001_13001 seg_13001_14101
private theorem seg_14101_14301 : iterGuardedStack stepStack 200 st_14101 = some st_14301 :=
  iterStack_trans_eq 100 100 200 st_14101 st_14201 st_14301 rfl hop_14101_14201 hop_14201_14301
private theorem seg_14401_14601 : iterGuardedStack stepStack 200 st_14401 = some st_14601 :=
  iterStack_trans_eq 100 100 200 st_14401 st_14501 st_14601 rfl hop_14401_14501 hop_14501_14601
private theorem seg_14301_14601 : iterGuardedStack stepStack 300 st_14301 = some st_14601 :=
  iterStack_trans_eq 100 200 300 st_14301 st_14401 st_14601 rfl hop_14301_14401 seg_14401_14601
private theorem seg_14101_14601 : iterGuardedStack stepStack 500 st_14101 = some st_14601 :=
  iterStack_trans_eq 200 300 500 st_14101 st_14301 st_14601 rfl seg_14101_14301 seg_14301_14601
private theorem seg_14601_14801 : iterGuardedStack stepStack 200 st_14601 = some st_14801 :=
  iterStack_trans_eq 100 100 200 st_14601 st_14701 st_14801 rfl hop_14601_14701 hop_14701_14801
private theorem seg_14901_15101 : iterGuardedStack stepStack 200 st_14901 = some st_15101 :=
  iterStack_trans_eq 100 100 200 st_14901 st_15001 st_15101 rfl hop_14901_15001 hop_15001_15101
private theorem seg_14801_15101 : iterGuardedStack stepStack 300 st_14801 = some st_15101 :=
  iterStack_trans_eq 100 200 300 st_14801 st_14901 st_15101 rfl hop_14801_14901 seg_14901_15101
private theorem seg_14601_15101 : iterGuardedStack stepStack 500 st_14601 = some st_15101 :=
  iterStack_trans_eq 200 300 500 st_14601 st_14801 st_15101 rfl seg_14601_14801 seg_14801_15101
private theorem seg_14101_15101 : iterGuardedStack stepStack 1000 st_14101 = some st_15101 :=
  iterStack_trans_eq 500 500 1000 st_14101 st_14601 st_15101 rfl seg_14101_14601 seg_14601_15101
private theorem seg_15101_15301 : iterGuardedStack stepStack 200 st_15101 = some st_15301 :=
  iterStack_trans_eq 100 100 200 st_15101 st_15201 st_15301 rfl hop_15101_15201 hop_15201_15301
private theorem seg_15401_15601 : iterGuardedStack stepStack 200 st_15401 = some st_15601 :=
  iterStack_trans_eq 100 100 200 st_15401 st_15501 st_15601 rfl hop_15401_15501 hop_15501_15601
private theorem seg_15301_15601 : iterGuardedStack stepStack 300 st_15301 = some st_15601 :=
  iterStack_trans_eq 100 200 300 st_15301 st_15401 st_15601 rfl hop_15301_15401 seg_15401_15601
private theorem seg_15101_15601 : iterGuardedStack stepStack 500 st_15101 = some st_15601 :=
  iterStack_trans_eq 200 300 500 st_15101 st_15301 st_15601 rfl seg_15101_15301 seg_15301_15601
private theorem seg_15701_15901 : iterGuardedStack stepStack 200 st_15701 = some st_15901 :=
  iterStack_trans_eq 100 100 200 st_15701 st_15801 st_15901 rfl hop_15701_15801 hop_15801_15901
private theorem seg_15601_15901 : iterGuardedStack stepStack 300 st_15601 = some st_15901 :=
  iterStack_trans_eq 100 200 300 st_15601 st_15701 st_15901 rfl hop_15601_15701 seg_15701_15901
private theorem seg_16001_16114 : iterGuardedStack stepStack 113 st_16001 = some st_16114 :=
  iterStack_trans_eq 100 13 113 st_16001 st_16101 st_16114 rfl hop_16001_16101 hop_16101_16114
private theorem seg_15901_16114 : iterGuardedStack stepStack 213 st_15901 = some st_16114 :=
  iterStack_trans_eq 100 113 213 st_15901 st_16001 st_16114 rfl hop_15901_16001 seg_16001_16114
private theorem seg_15601_16114 : iterGuardedStack stepStack 513 st_15601 = some st_16114 :=
  iterStack_trans_eq 300 213 513 st_15601 st_15901 st_16114 rfl seg_15601_15901 seg_15901_16114
private theorem seg_15101_16114 : iterGuardedStack stepStack 1013 st_15101 = some st_16114 :=
  iterStack_trans_eq 500 513 1013 st_15101 st_15601 st_16114 rfl seg_15101_15601 seg_15601_16114
private theorem seg_14101_16114 : iterGuardedStack stepStack 2013 st_14101 = some st_16114 :=
  iterStack_trans_eq 1000 1013 2013 st_14101 st_15101 st_16114 rfl seg_14101_15101 seg_15101_16114
private theorem seg_12001_16114 : iterGuardedStack stepStack 4113 st_12001 = some st_16114 :=
  iterStack_trans_eq 2100 2013 4113 st_12001 st_14101 st_16114 rfl seg_12001_14101 seg_14101_16114
private theorem seg_7801_16114 : iterGuardedStack stepStack 8313 st_7801 = some st_16114 :=
  iterStack_trans_eq 4200 4113 8313 st_7801 st_12001 st_16114 rfl seg_7801_12001 seg_12001_16114
private theorem seg_0_16114 : iterGuardedStack stepStack 16114 st_0 = some st_16114 :=
  iterStack_trans_eq 7801 8313 16114 st_0 st_7801 st_16114 rfl seg_0_7801 seg_7801_16114
private theorem orb_7 : iterGuardedStack stepStack 7 st_0 = some st_7 :=
  iterStack_trans_eq 4 3 7 st_0 st_4 st_7 rfl seg_0_4 hop_4_7
private theorem orb_17 : iterGuardedStack stepStack 17 st_0 = some st_17 :=
  iterStack_trans_eq 7 10 17 st_0 st_7 st_17 rfl orb_7 hop_7_17
private theorem orb_62 : iterGuardedStack stepStack 62 st_0 = some st_62 :=
  iterStack_trans_eq 26 36 62 st_0 st_26 st_62 rfl seg_0_26 hop_26_62
private theorem orb_95 : iterGuardedStack stepStack 95 st_0 = some st_95 :=
  iterStack_trans_eq 26 69 95 st_0 st_26 st_95 rfl seg_0_26 seg_26_95
private theorem orb_238 : iterGuardedStack stepStack 238 st_0 = some st_238 :=
  iterStack_trans_eq 95 143 238 st_0 st_95 st_238 rfl orb_95 hop_95_238
private theorem orb_301 : iterGuardedStack stepStack 301 st_0 = some st_301 :=
  iterStack_trans_eq 238 63 301 st_0 st_238 st_301 rfl orb_238 hop_238_301

private theorem orb_0 : iterGuardedStack stepStack 0 startState = some st_0 := rfl

theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 startState = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 startState = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨17, 62, st_17, st_62, by decide, by decide, by decide, orb_17, orb_62,
    by decide, by decide, by decide⟩

theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 startState = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 startState = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) :=
  ⟨26, 95, st_26, st_95, by decide, by decide, by decide, seg_0_26, orb_95,
    by decide, by decide, by decide⟩

theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL startState = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.LW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨16114, st_16114, st_16115, by decide, seg_0_16114, orb_16114_step,
    3, [(.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 6), (.LW, 1), (.LO, 2), (.LW, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 6), (.LZ, 0), (.LO, 2), (.LW, 0), (.LZ, 0), (.LO, 2), (.LZ, 0), (.LO, 3), (.LZ, 0), (.LO, 2)], rfl, by decide, ⟨(.LW, 3), rfl⟩⟩

theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR startState = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.RT, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨238, st_238, st_239, by decide, orb_238, orb_238_step,
    3, [], rfl, by decide, ⟨(.RT, 3), rfl⟩⟩

theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m startState = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | lC => exact ⟨0, st_0, by decide, orb_0, rfl⟩
  | rD => exact ⟨1, st_1, by decide, hop_0_1, rfl⟩
  | rB => exact ⟨4, st_4, by decide, seg_0_4, rfl⟩
  | rA => exact ⟨7, st_7, by decide, orb_7, rfl⟩
  | lE => exact ⟨301, st_301, by decide, orb_301, rfl⟩

/-! ### Unbounded Depth & Unbounded Single-Step Sweep Witnesses -/

private def altL : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.LO, 2) :: (.LW, 0) :: altL k

private theorem altL_length : ∀ k, (altL k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [altL, altL_length k]; omega

private theorem altL_winOk : ∀ k, checkWordStackWindows winOkL (altL k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have ih := altL_winOk (k + 1)
      simpa [altL, checkWordStackWindows, winOkL] using ih

private theorem altL_tailOk : ∀ k, checkWordStackTail tailOkL (altL k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have ih := altL_tailOk (k + 1)
      simpa [altL, checkWordStackTail] using ih

private def sDepth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.lC, altL D, []⟩

theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨sDepth, fun D => ⟨?_, ?_⟩⟩
  · rw [evalOneSidedValid_iff]
    refine ⟨rfl, ⟨altL_winOk D, altL_tailOk D⟩, ⟨rfl, rfl⟩, ?_⟩
    refine ⟨fun hRO => (by rcases hRO with ⟨_, _, h⟩; cases h), fun _ d rest _ h => ?_,
      fun hRZ => (by rcases hRZ with ⟨_, _, h⟩; cases h)⟩
    cases D <;> cases h
  · simp [sDepth, altL_length D]; omega

private def sSweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.lC, [(.LW, D)], []⟩

theorem audit_unbounded_sweep_tm676 :
    ∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_sweep D) = true ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir tm676 (evalStackCfg (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir tm676 (evalStackCfg (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg (s_sweep D)) [tm676]⊢^{n} evalStackCfg s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨sSweep, fun D => ⟨?_, ?_⟩⟩
  · rw [evalOneSidedValid_iff]
    refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    exact ⟨fun hRO => (by rcases hRO with ⟨_, _, h⟩; cases h),
      fun _ _ _ _ h => (by cases h),
      fun hRZ => (by rcases hRZ with ⟨_, _, h⟩; cases h)⟩
  · let R' : List (TokR × ℕ) := (.RZ, 0) :: pushR00111Rep (D + 1) []
    let s' : GuardedStackState StackMode TokL TokR := ⟨.lC, [], R'⟩
    have hblR' : guardedStackBitLen specR R' = 5 * (D + 1) + 1 := by
      change guardedFrameBitLen specR (.RZ, 0) + guardedStackBitLen specR (pushR00111Rep (D + 1) []) = _
      rw [bitLen_pushR00111Rep]; simp [guardedFrameBitLen, specR]; omega
    refine ⟨s', 7 * (D + 1), rfl, by omega, ?_, by simp [sSweep, s', modeIsRight],
      by simp [sSweep, s', modeIsRight], ?_, Or.inl ⟨[(.LW, D)], [], [], rfl, rfl, ?_⟩⟩
    · have hL : HalfUpdate specL [(.LW, D)] [] (5 * (D + 1)) 0 false := by
        have h := halfUpdate_prefix specL [(.LW, D)] [] []
        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.mul_comm] using h
      have hR : HalfUpdate specR [] R' 0 (5 * (D + 1) + 1) false := by
        have h := halfUpdate_prefix specR [] R' []
        simpa [hblR'] using h
      change UnifiedJBLU specL specR false false 0 0 0 0 [(.LW, D)] [] [] R' (7 * (D + 1))
      refine jblu_mk (by omega) hL hR (by omega) (by omega) (by simp) ?_ (by simp) (by simp)
      intro _
      simp [hblR']
    · have hsrc : evalStackCfg (sSweep D) =
          (((([0, 0, 1, 1, 1] : List (Fin 2)) ^ (D + 1)) +> default) <{{(2 : Fin 6)}} ((0 : Fin 2) >> default)) := by
        simp only [evalStackCfg, sSweep, encL_LW, encL_nil, encR_nil, zero_cons_default_lb]
      have hdst : evalStackCfg s' =
          (default <{{(2 : Fin 6)}} ((0 : Fin 2) >> ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ (D + 1)) +> default))) := by
        simp only [evalStackCfg, s', R', encL_nil, encR_RZ_zero, encR_pushR00111Rep, encR_nil]
      rw [hsrc, hdst]
      exact sweep_lC_00111 (D + 1) default default
    · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

/-! ### Finite Alphabet, Mode Validity, & Control-State Elimination Audit Lemmas -/

theorem specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> simp [specL] at h ⊢

theorem specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> simp [specR] at h ⊢

theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.rA, .rB, .lC, .rD, .lE], by decide, by decide, by decide, fun m => by cases m <;> decide⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) := by
  refine ⟨[.LZ, .LO, .LW], [.RZ, .RO, .RT], by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · intro t; cases t <;> decide
  · intro t; cases t <;> decide

theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | rA => exact ⟨(0 : Fin 6), [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | rB => exact ⟨(1 : Fin 6), [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | lC => exact ⟨(2 : Fin 6), [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | rD => exact ⟨(3 : Fin 6), [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | lE => exact ⟨(4 : Fin 6), [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim :=
  ⟨(5 : Fin 6), fun s _ => by rcases s with ⟨m, L, R⟩; cases m <;> simp [evalStackCfg]⟩

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
