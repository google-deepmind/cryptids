/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BusyBeaver.Basic
public import BusyBeaver.Bridge
import BusyBeaver.Calculi.Counter
import BusyBeaver.BB6.NonHalt.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA

/-!
# `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` does not halt

This is the table of `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` started in state `B`, with the
states renamed, so the result follows from `is_not_halt_from_B` of that machine.
-/

open Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB

@[expose] public section

/-- `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` as a `ConjectureMachines.Machine`. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB"

/-- `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` as a `BusyBeaver.Machine`. -/
abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

end

/-- The state of this machine for each state of the other one. -/
def stateMap : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4

public section

/-- `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` does not halt from the blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  exact Counter.does_not_halt_of_conj_stem
    (M_tgt := target)
    (M_src := BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.target)
    (σ := stateMap) (f := false)
    (c₁ := (default : ListBlank (Fin 2)) {{1}}> default)
    (by decide) (Counter.init_reaches_conjCfg_default rfl)
    BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.is_not_halt_from_B

end

end BusyBeaver.M_1RB0RF_1LC1LF_1RD1LC_HHH1RE_0RC1RF_1RA0LB
