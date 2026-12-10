/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard22
public import Cryptids.Semantics.Brocard23

/-!
# Semantics of `brocard_22` (`Brocard22.Semantics`)

Composes the constructive equivalence `Brocard22.candidate_equivalent` (`22 < 23` states) with the
mathematical semantics of `brocard_23` (`Cryptids/Semantics/Brocard23.lean`): `brocard_22` halts
on the blank tape if and only if there exists `n > 7` with `IsSquare (n! + 1)` (constructive), and
if and only if Brocard's conjecture is false (Markov's Principle).
-/

@[expose] public section

namespace ConjectureMachines.Brocard22.Semantics

/-- The 22-state candidate machine (`brocard_22`) halts on the blank tape if and only if Brocard's
problem has a solution beyond `n = 4, 5, 7` (constructive, zero `Classical.choice`). -/
theorem halts_candidate_iff_exists_square :
    Halts ConjectureMachines.Brocard22.candidate ↔ ∃ n, 7 < n ∧ IsSquare (n.factorial + 1) :=
  ConjectureMachines.Brocard22.candidate_equivalent.trans
    ConjectureMachines.Brocard23.Semantics.halts_candidate_iff_exists_square

/-- The 22-state candidate machine (`brocard_22`) halts on the blank tape if and only if Brocard's
conjecture is false. -/
theorem halts_candidate_iff_not_brocard :
    Halts ConjectureMachines.Brocard22.candidate ↔ ¬ BrocardConjecture :=
  ConjectureMachines.Brocard22.candidate_equivalent.trans
    ConjectureMachines.Brocard23.Semantics.halts_candidate_iff_not_brocard

end ConjectureMachines.Brocard22.Semantics
