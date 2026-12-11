/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Lemoine24
public import Cryptids.Semantics.Lemoine25

/-!
# Semantics of `lemoine_24` (`Lemoine24.Semantics`)

Composes the constructive equivalence `Lemoine24.candidate_equivalent` (`24 < 25` states) with the
mathematical semantics of `lemoine_25` (`Cryptids/Semantics/Lemoine25.lean`): `lemoine_24` halts
on the blank tape if and only if some odd integer `n ≥ 7` is not of the form `p + 2 * q` with `p`
and `q` prime (constructive), and if and only if Lemoine's conjecture is false.
-/

@[expose] public section

namespace ConjectureMachines.Lemoine24.Semantics

/-- The 24-state candidate machine (`lemoine_24`) halts on the blank tape if and only if some odd
integer `n ≥ 7` is not of the form `p + 2 * q` with `p` and `q` prime (constructive, zero
`Classical.choice`). -/
theorem halts_candidate_iff_exists_counterexample :
    Halts ConjectureMachines.Lemoine24.candidate ↔
      ∃ n : ℕ, 7 ≤ n ∧ Odd n ∧ ∀ p q : ℕ, p.Prime → q.Prime → n ≠ p + 2 * q :=
  ConjectureMachines.Lemoine24.candidate_equivalent.trans
    ConjectureMachines.Lemoine25.halts_lemoine25_iff_exists_counterexample

/-- The 24-state candidate machine (`lemoine_24`) halts on the blank tape if and only if Lemoine's
conjecture is false. -/
theorem halts_candidate_iff_not_lemoine :
    Halts ConjectureMachines.Lemoine24.candidate ↔ ¬ LemoineConjecture :=
  ConjectureMachines.Lemoine24.candidate_equivalent.trans
    ConjectureMachines.Lemoine25.halts_lemoine25_iff_not_lemoine

end ConjectureMachines.Lemoine24.Semantics
