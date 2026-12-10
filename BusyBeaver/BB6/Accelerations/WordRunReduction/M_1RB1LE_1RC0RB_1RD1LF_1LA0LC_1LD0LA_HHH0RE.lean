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
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.Part0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Busy Beaver Holdout `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)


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
  ⟨80, by decide, tm_eq_target_tm ▸ init_reaches_s0_tm⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.EL, .BR, .AL0], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.W001, .Z00, .W01, .D011, .D0011], [.O1, .O01],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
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
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .O1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .O01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩)⟩,
    (fun m => match m with
      | .EL => ⟨4, .id [], .id [], by decide, by decide, Or.inr (Or.inl fun _ _ _ _ => rfl)⟩
      | .BR => ⟨1, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩
      | .AL0 => ⟨0, .id [], .id [0], by decide, by decide, Or.inr (Or.inl fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, hv.2.2.1, anchoredR_all s.R⟩),
    nd_L, nd_R,
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .EL [] ((.O1, 0) :: altFrames D), valid_s_depth⟩,
    ⟨s0, valid_s0,
    by decide,
    init_reaches_word_system,
    ⟨64, 1893, s64, s1893, by decide, by decide, by decide, reach_s64, reach_s1893,
      by decide, by decide, by decide, by decide⟩,
    ⟨547, 995, 28, 31, s547, s548, s995, s996,
      by
        decide, by decide, by decide, by decide, by decide, reach_s547, step_s547, reach_s995,
          step_s995,
      Or.inr ⟨fin0_eq _, ⟨(.O1, 27), rfl⟩, by decide⟩,
      Or.inr ⟨fin0_eq _, ⟨(.O1, 30), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨154, s154, s155, by decide, by decide, reach_s154, step_s154,
      fin0_eq _, ⟨(.W001, 5), rfl⟩, by decide⟩),
    (fun _ => ⟨547, s547, s548, by decide, by decide, reach_s547, step_s547,
      fin0_eq _, ⟨(.O1, 27), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .EL => ⟨0, s0, by decide, rfl, rfl⟩
      | .BR => ⟨2, s2, by decide, reach_s2, rfl⟩
      | .AL0 => ⟨5, s5, by decide, reach_s5, rfl⟩),
    (fun t => match t with
      | .W01 => ⟨0, s0, 0, by decide, rfl, by decide⟩
      | .Z00 => ⟨2, s2, 0, by decide, reach_s2, by decide⟩
      | .W001 => ⟨2, s2, 0, by decide, reach_s2, by decide⟩
      | .D011 => ⟨15, s15, 0, by decide, reach_s15, by decide⟩
      | .D0011 => ⟨17, s17, 0, by decide, reach_s17, by decide⟩),
    (fun t => match t with
      | .O1 => ⟨0, s0, 0, by decide, rfl, by decide⟩
      | .O01 => ⟨0, s0, 1, by decide, rfl, by decide⟩),
    Or.inl ⟨.W001, s_fam, by decide,
      ⟨36, s36, 1, by decide, reach_s36, by decide, by decide⟩,
      fun d => ⟨valid_s_fam d, ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .EL [] [(.O1, 3 * d + 3), (.O01, d + 4), (.O1, 0)],
          step_s_fam d, ⟨(.W001, d), rfl⟩, bitlen_s_fam d⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE
