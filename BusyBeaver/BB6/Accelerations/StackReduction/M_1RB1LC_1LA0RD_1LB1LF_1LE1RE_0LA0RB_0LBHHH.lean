/-
Copyright (c) 2026 Yijun Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`

Formal `IsValidAcceleration` equivalence proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` (one of the `open_ended` holdouts on the active
`BB(6)` frontier).

This machine is the transition table of `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` restarted from
its state `C` with left/right tape reflection, brought to tree normal form via the state bijection
`f = ![2, 1, 0, 3, 4, 5]` and tape mirror. Thus both machines execute the identical 4-mode two-sided
stack transition system `next`, starting from `.A [2] []` after 3 raw TM steps.
-/

@[expose] public section

namespace BusyBeaver.M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH

open SixState Turing Stack
open M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH (State encLeft encRight)

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-- Initial symbolic state `A [2] []`, reached from `init []` in 3 raw steps. -/
def start : State := .A [2] []

/-- Decode a symbolic `State` into a concrete mirrored configuration of `target`. -/
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  State.casesOn s
    (fun L R => Cfg.headRight D (encRight R) (encLeft L))
    (fun L R => Cfg.headLeft D (ListBlank.cons 0 (encRight R)) (encLeft L))
    (fun L R => Cfg.headLeft C (encRight R) (encLeft L))
    (fun L R => Cfg.headLeft F (encRight R) (encLeft L))

/-- Shared accelerated transition function inherited from
`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`. -/
abbrev next : State → Option State :=
  M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.next

private def f : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]

private theorem hM : ∀ (q : Fin 6) (a : Fin 2),
    target (f q) a =
      (M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target q a).map
        fun ⟨q', Stmt.write b d⟩ => ⟨q'.map f, Stmt.write b (reflectDir d)⟩ := by
  intro q a
  fin_cases q <;> fin_cases a <;> rfl

private theorem encode_eq_mirrorCfg (s : State) :
    encode s = mirrorCfg f (M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.encode s) := by
  cases s <;> rfl

private theorem reachesStar_mirrorCfg {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : ReachesStar M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target c₁ c₂) :
    ReachesStar target (mirrorCfg f c₁) (mirrorCfg f c₂) := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change multiStep target (mapCfg (Option.map f) reflectTape c₁) n =
    some (mapCfg (Option.map f) reflectTape c₂)
  rw [multiStep_mapCfg M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target target f reflectDir
    reflectTape (fun _ => rfl) reflectTape_step_tape hM, hn]
  rfl

private theorem init_reaches_start : (init []) [target]⊢* (encode start) := by
  have h : (init []) [target]⊢⁺ (encode start) := by
    have hst : encode start =
        Cfg.headLeft C default (ListBlank.append [1, 1] (ListBlank.cons 0 default)) := rfl
    rw [hst]
    bb_steps
  exact h.to_star

/-- `next` is a valid accelerated transition function for `target` from `start` (3 entry steps). -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next :=
  IsValidAcceleration.of_step init_reaches_start fun s => by
    have hs := M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.step_accel s
    dsimp only [next]
    cases h : M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.next s with
    | some s' =>
      rw [h] at hs
      dsimp only at hs ⊢
      rw [encode_eq_mirrorCfg s, encode_eq_mirrorCfg s']
      exact reachesPlus_mirrorCfg M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target target f hM hs
    | none =>
      rw [h] at hs
      dsimp only at hs ⊢
      rcases hs with ⟨cfg', hstar, hnone⟩
      refine ⟨mirrorCfg f cfg', ?_, ?_⟩
      · rw [encode_eq_mirrorCfg s]
        exact reachesStar_mirrorCfg hstar
      · rw [step_isNone_mirrorCfg M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target target f hM]
        exact hnone

/-- `target` halts from the blank tape iff iterating `next` from `start` reaches `none`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

end BusyBeaver.M_1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LBHHH
