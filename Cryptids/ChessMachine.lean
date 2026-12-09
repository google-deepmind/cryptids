/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Chess.Optimisation.FieldTableSeed
public import Cryptids.Machines

/-! The chess machine in the upstream transition-table interface. -/

@[expose] public section
namespace ConjectureMachines.Machines

/-- The 769,344-state binary chess machine, with state zero and an all-zero initial tape. -/
def chess_table_seed : Machine 769344 2 :=
  ⟨_root_.Chess.Optimisation.FieldTableSeed.machine.transition⟩

end ConjectureMachines.Machines

namespace ConjectureMachines.Semantics.ChessTableSeed

/-- The exact claim checked by the proof and the comparator. -/
def statement : Prop :=
  Halts Machines.chess_table_seed ↔
    ¬(_root_.Chess.WhiteCanAvoidLoss ∧ _root_.Chess.BlackCanAvoidLoss)

end ConjectureMachines.Semantics.ChessTableSeed
