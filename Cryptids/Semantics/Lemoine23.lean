/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Lemoine23
public import Cryptids.Semantics.Lemoine24

/-!
# Semantics of `lemoine_23` (`Lemoine23.Semantics`)

Composes the constructive equivalence `Lemoine23.candidate_equivalent` (`23 < 24` states) with the
mathematical semantics of `lemoine_24` (`Cryptids/Semantics/Lemoine24.lean`): `lemoine_23` halts
on the blank tape if and only if some odd integer `n ≥ 7` is not of the form `p + 2 * q` with `p`
and `q` prime (constructive), and if and only if Lemoine's conjecture is false.
-/

@[expose] public section

namespace ConjectureMachines.Lemoine23.Semantics

/-- The 23-state candidate machine (`lemoine_23`) halts on the blank tape if and only if some odd
integer `n ≥ 7` is not of the form `p + 2 * q` with `p` and `q` prime (constructive, zero
`Classical.choice`). -/
theorem halts_candidate_iff_exists_counterexample :
    Halts ConjectureMachines.Lemoine23.candidate ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧ ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q :=
  ConjectureMachines.Lemoine23.candidate_equivalent.trans
    ConjectureMachines.Lemoine24.Semantics.halts_candidate_iff_exists_counterexample

/-- The 23-state candidate machine (`lemoine_23`) halts on the blank tape if and only if Lemoine's
conjecture is false. -/
theorem halts_candidate_iff_not_lemoine :
    Halts ConjectureMachines.Lemoine23.candidate ↔ ¬ LemoineConjecture :=
  ConjectureMachines.Lemoine23.candidate_equivalent.trans
    ConjectureMachines.Lemoine24.Semantics.halts_candidate_iff_not_lemoine

end ConjectureMachines.Lemoine23.Semantics
