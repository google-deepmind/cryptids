/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge
public import Cryptids.Chess.Optimisation.FieldTableSeed

/-!
# Chess challenge

State the target with the frozen chess definitions, the upstream challenge's execution model,
and the shared executable transition source. The published full transition hash is verified
separately. This module does not import the public chess solution or the tape bridge.
-/

@[expose] public section
namespace ConjectureMachines

namespace Machines

/-- The certified chess transition function expressed in the challenge model. -/
def chess_table_seed : Machine 769344 2 :=
  ⟨_root_.Chess.Optimisation.FieldTableSeed.machine.transition⟩

end Machines

namespace Semantics.ChessTableSeed

/-- The game-theoretic draw conjecture is equivalent to nonhalting from the blank tape. -/
theorem halts_iff_not_draw :
    Halts Machines.chess_table_seed ↔
      ¬(_root_.Chess.WhiteCanAvoidLoss ∧ _root_.Chess.BlackCanAvoidLoss) := by sorry

end Semantics.ChessTableSeed
end ConjectureMachines
