/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ChessMachine
public import Cryptids.Chess.MachineBridge

/-! Blank-tape halting semantics for the certified chess machine. -/

@[expose] public section
namespace ConjectureMachines.Semantics.ChessTableSeed

/-- Halting is equivalent to the failure of at least one player's avoid-loss strategy. -/
theorem halts_iff_not_draw :
    Halts Machines.chess_table_seed ↔
      ¬(_root_.Chess.WhiteCanAvoidLoss ∧ _root_.Chess.BlackCanAvoidLoss) :=
  (ChessTM.Machine.halts_toUpstream _).trans _root_.Chess.Optimisation.FieldTableSeed.halts_iff

end ConjectureMachines.Semantics.ChessTableSeed
