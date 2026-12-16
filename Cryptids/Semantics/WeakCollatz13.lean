/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.WeakCollatz13
public import Cryptids.Semantics.WeakCollatz15

/-!
# Semantics of `weak_collatz_13`

Cycle existence and the Böhm–Sontacchi equation are constructive. Only the
equivalence with `¬ WeakCollatzConjecture` uses classical reasoning, inherited
from the 15-state reference.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13.Semantics

/-- Blank-tape halting is equivalent to a nontrivial positive `terras` cycle. -/
theorem halts_candidate_iff_exists_cycle :
    Halts candidate ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 :=
  halts_weakCollatz13_iff_exists_cycle

/-- The same machine recognizes the Böhm–Sontacchi cycle equation. -/
theorem halts_candidate_iff_bohmSontacchi :
    Halts candidate ↔
      ∃ x n : ℕ, 3 ≤ x ∧ 1 ≤ n ∧
        3 ^ (terrasParityWord n x).sum < 2 ^ n ∧
        (2 ^ n - 3 ^ (terrasParityWord n x).sum) * x =
          collatzCycleNum (terrasParityWord n x) :=
  candidate_equivalent.trans
    WeakCollatz15.Semantics.halts_candidate_iff_bohmSontacchi

/-- The 13-state machine halts on blank tape exactly when the Weak Collatz
    Conjecture, concerning nontrivial positive cycles, is false. -/
theorem halts_candidate_iff_not_weakCollatz :
    Halts candidate ↔ ¬ WeakCollatzConjecture :=
  candidate_equivalent.trans
    WeakCollatz15.Semantics.halts_candidate_iff_not_weakCollatz

end ConjectureMachines.WeakCollatz13.Semantics
