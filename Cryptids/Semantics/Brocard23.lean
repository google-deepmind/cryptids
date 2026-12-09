/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard23
public import Cryptids.Semantics.Brocard27

/-!
# Semantics of `brocard_23` (`Brocard23.Semantics`)

Composes the constructive equivalence `Brocard23.candidate_equivalent` (`23 < 27` states) with the
mathematical semantics of `brocard_27` (`Cryptids/Semantics/Brocard27.lean`): `brocard_23` halts
on the blank tape if and only if there exists `n > 7` with `IsSquare (n! + 1)` (constructive), and
if and only if Brocard's conjecture is false (Markov's Principle).
-/

@[expose] public section

namespace ConjectureMachines.Brocard23.Semantics

/-- The 23-state candidate machine (`brocard_23`) halts on the blank tape if and only if Brocard's
problem has a solution beyond `n = 4, 5, 7` (constructive, zero `Classical.choice`). -/
theorem halts_candidate_iff_exists_square :
    Halts ConjectureMachines.Brocard23.candidate ↔ ∃ n, 7 < n ∧ IsSquare (n.factorial + 1) :=
  ConjectureMachines.Brocard23.candidate_equivalent.trans
    ConjectureMachines.Brocard27.halts_brocard27_iff_exists_square

/-- The 23-state candidate machine (`brocard_23`) halts on the blank tape if and only if Brocard's
conjecture is false. -/
theorem halts_candidate_iff_not_brocard :
    Halts ConjectureMachines.Brocard23.candidate ↔ ¬ BrocardConjecture :=
  ConjectureMachines.Brocard23.candidate_equivalent.trans
    ConjectureMachines.Brocard27.halts_brocard27_iff_not_brocard

end ConjectureMachines.Brocard23.Semantics
