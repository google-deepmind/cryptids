/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ChessMachine

/-!
# Chess challenge

State the target against the public executable machine and frozen rules. The comparison
uses the same machine and halting definitions in both modules. The full transition hash
is checked separately, and the public proof and tape bridge are outside the challenge imports.
-/

@[expose] public section
namespace ConjectureMachines.Semantics.ChessTableSeed

/-- The game-theoretic draw conjecture is equivalent to nonhalting from the blank tape. -/
theorem halts_iff_not_draw :
    Halts Machines.chess_table_seed ↔
      ¬(_root_.Chess.WhiteCanAvoidLoss ∧ _root_.Chess.BlackCanAvoidLoss) := by sorry

end ConjectureMachines.Semantics.ChessTableSeed
