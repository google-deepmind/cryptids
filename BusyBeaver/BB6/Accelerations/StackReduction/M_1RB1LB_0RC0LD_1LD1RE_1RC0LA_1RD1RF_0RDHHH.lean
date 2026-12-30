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
# Busy Beaver Holdout `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`

Formal `IsValidAcceleration` equivalence proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` (one of the `open_ended` holdouts on the active
`BB(6)` frontier).

This machine is the transition table of `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` restarted from
its state `D` and brought to tree normal form via the state bijection
`f = ![4, 3, 2, 0, 1, 5]` (same tape orientation). Thus both machines execute the identical 4-mode
two-sided stack transition system `next`, starting from `.D0 [] []` in 0 raw steps.
-/

@[expose] public section

namespace BusyBeaver.M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH

open SixState Turing Stack
open M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH (State encLeft encRight)

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

/-- Initial blank-tape state `D0 [] []` (0 raw steps from `init []`). -/
def start : State := .D0 [] []

/-- Decode a symbolic `State` into a concrete configuration of `target`. -/
def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  State.casesOn s
    (fun L R => Cfg.headLeft A (encLeft L) (encRight R))
    (fun L R => Cfg.headRight A (encLeft L) (ListBlank.cons 0 (encRight R)))
    (fun L R => Cfg.headRight E (encLeft L) (encRight R))
    (fun L R => Cfg.headRight F (encLeft L) (encRight R))

/-- Shared accelerated transition function inherited from
`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`. -/
abbrev next : State → Option State :=
  M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.next

private def f : Fin 6 → Fin 6 := ![4, 3, 2, 0, 1, 5]

private theorem hM : ∀ (q : Fin 6) (a : Fin 2),
    target (f q) a =
      (M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target q a).map
        fun ⟨q', Stmt.write b d⟩ => ⟨q'.map f, Stmt.write b d⟩ := by
  intro q a
  fin_cases q <;> fin_cases a <;> rfl

private theorem encode_eq_mapState (s : State) :
    encode s = mapState f (M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.encode s) := by
  cases s <;> rfl

private theorem reachesStar_mapState {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : ReachesStar M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target c₁ c₂) :
    ReachesStar target (mapState f c₁) (mapState f c₂) := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change multiStep target (mapCfg (Option.map f) id c₁) n = some (mapCfg (Option.map f) id c₂)
  rw [multiStep_mapCfg M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target target f id id
    (fun _ => rfl) (fun _ _ _ => rfl) hM, hn]
  rfl

private theorem init_reaches_start : (init []) [target]⊢* (encode start) := by
  have hEq : encode start = init [] := by
    simp [start, encode, encLeft, encRight, init, Cfg.headRight, Tape.mk₁, Tape.mk₂, Tape.mk']
  rw [hEq]

/-- `next` is a valid accelerated transition function for `target` from `start` (0 entry steps). -/
theorem is_valid_acceleration : IsValidAcceleration target start encode next :=
  IsValidAcceleration.of_step init_reaches_start fun s => by
    have hs := M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.step_accel s
    dsimp only [next]
    cases h : M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.next s with
    | some s' =>
      rw [h] at hs
      dsimp only at hs ⊢
      rw [encode_eq_mapState s, encode_eq_mapState s']
      exact reachesPlus_mapState M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target target f hM hs
    | none =>
      rw [h] at hs
      dsimp only at hs ⊢
      rcases hs with ⟨cfg', hstar, hnone⟩
      refine ⟨mapState f cfg', ?_, ?_⟩
      · rw [encode_eq_mapState s]
        exact reachesStar_mapState hstar
      · rw [step_isNone_mapState M_1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RBHHH.target target f hM]
        exact hnone

/-- `target` halts from the blank tape iff iterating `next` from `start` reaches `none`. -/
theorem isHalt_iff_acceleration : IsHalt target ↔ CollatzHalts next start :=
  is_valid_acceleration.isHalt_iff

end BusyBeaver.M_1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RDHHH
