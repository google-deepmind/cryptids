/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.Part0
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.Part1
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.Part2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Busy Beaver Holdout `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private theorem tm_eq_target_tm : tm = target_tm := by
  funext q a
  match q, a with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

private theorem word_run_step_sound :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [target_tm]⊢^{n} (evalCfg s')) := by
  intro s s' hv hsm
  rcases stepMacro_tm_sound s s' hv hsm with ⟨hv', n, hp, hr⟩
  rw [tm_eq_target_tm] at hr
  exact ⟨hv', n, hp, hr⟩

private theorem stepMacro_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧
          (step target_tm cfg_h).isNone := by
  intro s hv hsm
  rcases stepMacro_tm_none_halts s hv hsm with ⟨n_h, cfg_h, h1, h32, hr, hh⟩
  rw [tm_eq_target_tm] at hr hh
  exact ⟨n_h, cfg_h, h1, h32, hr, hh⟩

private theorem init_reaches_word_system : ((init []) [target_tm]⊢⁺ (evalCfg s0)) :=
  ⟨59, by decide, tm_eq_target_tm ▸ init_reaches_s0_tm⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.BR, .CL, .ER, .FR], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.O1, .O01], [.W001, .Z00, .W01, .D011, .D0011],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .O1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .O01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩),
      (fun t => match t with
        | .W001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .Z00 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .W01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .D011 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .D0011 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => match m with
      | .BR => ⟨1, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩
      | .CL => ⟨2, .id [], .id [], by decide, by decide, Or.inr (Or.inl fun _ _ _ _ => rfl)⟩
      | .ER => ⟨4, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩
      | .FR => ⟨5, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, hv.2.2.1⟩),
    nd_L, nd_R,
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .ER ((.O1, 0) :: altFrames D) [], valid_s_depth⟩,
    ⟨s0, valid_s0,
    by decide,
    init_reaches_word_system,
    ⟨127, 1478, s127, s1478, by decide, by decide, by decide, reach_s127, reach_s1478,
      by decide, by decide, by decide, by decide⟩,
    ⟨836, 1477, 27, 30, s836, s837, s1477, s1478,
      by
        decide, by decide, by decide, by decide, by decide, reach_s836, step_s836, reach_s1477,
          step_s1477,
      Or.inl ⟨fin0_eq _, ⟨(.O1, 26), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.O1, 29), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨836, s836, s837, by decide, by decide, reach_s836, step_s836,
      fin0_eq _, ⟨(.O1, 26), rfl⟩, by decide⟩),
    (fun _ => ⟨352, s352, s353, by decide, by decide, reach_s352, step_s352,
      fin0_eq _, ⟨(.W001, 5), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .BR => ⟨0, s0, by decide, rfl, rfl⟩
      | .ER => ⟨1, s1, by decide, reach_s1, rfl⟩
      | .FR => ⟨2, s2, by decide, reach_s2, rfl⟩
      | .CL => ⟨4, s4, by decide, reach_s4, rfl⟩),
    (fun t => match t with
      | .O01 => ⟨0, s0, 2, by decide, rfl, by decide⟩
      | .O1 => ⟨0, s0, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .W001 => ⟨0, s0, 0, by decide, rfl, by decide⟩
      | .W01 => ⟨1, s1, 0, by decide, reach_s1, by decide⟩
      | .Z00 => ⟨4, s4, 0, by decide, reach_s4, by decide⟩
      | .D011 => ⟨8, s8, 0, by decide, reach_s8, by decide⟩
      | .D0011 => ⟨9, s9, 0, by decide, reach_s9, by decide⟩),
    Or.inr ⟨.W001, s_fam, by decide,
      ⟨20, s20, 1, by decide, reach_s20, by decide, by decide⟩,
      fun d => ⟨valid_s_fam d, ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .ER [(.O1, 3 * d + 3), (.O01, d + 2), (.O1, 0)] [],
          step_s_fam d, ⟨(.W001, d), rfl⟩, bitlen_s_fam d⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH
