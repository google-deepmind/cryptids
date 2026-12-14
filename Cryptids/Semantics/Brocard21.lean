/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Brocard21
public import Cryptids.Semantics.Brocard22

/-!
# Semantics of `brocard_21` (`Brocard21.Semantics`)

Composes the constructive equivalence `Brocard21.candidate_equivalent` (`21 < 22` states) with the
mathematical semantics of `brocard_22` (`Cryptids/Semantics/Brocard22.lean`): `brocard_21` halts
on the blank tape if and only if there exists `n > 7` with `IsSquare (n! + 1)` (constructive), and
if and only if Brocard's conjecture is false (Markov's Principle).
-/

@[expose] public section

namespace ConjectureMachines.Brocard21.Semantics

/-- The 21-state candidate machine (`brocard_21`) halts on the blank tape if and only if Brocard's
problem has a solution beyond `n = 4, 5, 7` (constructive, zero `Classical.choice`). -/
theorem halts_candidate_iff_exists_square :
    Halts ConjectureMachines.Brocard21.candidate ↔ ∃ n, 7 < n ∧ IsSquare (n.factorial + 1) :=
  ConjectureMachines.Brocard21.candidate_equivalent.trans
    ConjectureMachines.Brocard22.Semantics.halts_candidate_iff_exists_square

/-- The 21-state candidate machine (`brocard_21`) halts on the blank tape if and only if Brocard's
conjecture is false. -/
theorem halts_candidate_iff_not_brocard :
    Halts ConjectureMachines.Brocard21.candidate ↔ ¬ BrocardConjecture :=
  ConjectureMachines.Brocard21.candidate_equivalent.trans
    ConjectureMachines.Brocard22.Semantics.halts_candidate_iff_not_brocard

end ConjectureMachines.Brocard21.Semantics
