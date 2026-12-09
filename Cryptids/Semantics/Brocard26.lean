/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard26
public import Cryptids.Semantics.Brocard27

/-!
# Semantics of `brocard_26` (`Brocard26.Semantics`)

Composes the constructive state-reduction equivalence `Brocard26.candidate_equivalent`
(`26 < 27` states) with the mathematical semantics of `brocard_27`
(`Cryptids/Semantics/Brocard27.lean`), proving constructively that `brocard_26` halts on the blank
tape if and only if there exists `n > 7` with `IsSquare (n! + 1)`, and classically (via Markov's
Principle) if and only if Brocard's conjecture is false.
-/

@[expose] public section

namespace ConjectureMachines.Brocard26.Semantics

/-- The 26-state candidate machine (`brocard_26`) halts on the blank tape if and only if Brocard's
problem has a solution beyond `n = 4, 5, 7` (constructive, zero `Classical.choice`). -/
theorem halts_candidate_iff_exists_square :
    Halts ConjectureMachines.Brocard26.candidate ↔ ∃ n, 7 < n ∧ IsSquare (n.factorial + 1) :=
  ConjectureMachines.Brocard26.candidate_equivalent.trans
    ConjectureMachines.Brocard27.halts_brocard27_iff_exists_square

/-- The 26-state candidate machine (`brocard_26`) halts on the blank tape if and only if Brocard's
conjecture is false. -/
theorem halts_candidate_iff_not_brocard :
    Halts ConjectureMachines.Brocard26.candidate ↔ ¬ BrocardConjecture :=
  ConjectureMachines.Brocard26.candidate_equivalent.trans
    ConjectureMachines.Brocard27.halts_brocard27_iff_not_brocard

end ConjectureMachines.Brocard26.Semantics
