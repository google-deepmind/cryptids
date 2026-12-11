/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Kurepa18
public import Cryptids.Semantics.Kurepa19

/-!
# Semantics of `kurepa_18` (`Kurepa18.Semantics`)

Composes the constructive equivalence `Kurepa18.candidate_equivalent` (`18 < 19` states) with the
mathematical semantics of `kurepa_19` (`Cryptids/Semantics/Kurepa19.lean`): `kurepa_18` halts on
the blank tape if and only if some `n > 2` divides the left factorial `!n` (constructive),
if and only if some odd prime `p` divides `!p`, and if and only if Kurepa's conjecture is
false.
-/

@[expose] public section

namespace ConjectureMachines.Kurepa18.Semantics

/-- The 18-state candidate machine (`kurepa_18`) halts on the blank tape if and only if some
`n > 2` divides the left factorial `!n = 0! + 1! + ⋯ + (n - 1)!` (constructive, zero
`Classical.choice`). -/
theorem halts_candidate_iff_exists_dvd :
    Halts ConjectureMachines.Kurepa18.candidate ↔ ∃ n : ℕ, 2 < n ∧ n ∣ leftFactorial n :=
  ConjectureMachines.Kurepa18.candidate_equivalent.trans
    ConjectureMachines.Kurepa19.halts_kurepa19_iff_exists_dvd

/-- The 18-state candidate machine (`kurepa_18`) halts on the blank tape if and only if some odd
prime `p` divides the left factorial `!p`. -/
theorem halts_candidate_iff_exists_prime :
    Halts ConjectureMachines.Kurepa18.candidate ↔
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ leftFactorial p :=
  ConjectureMachines.Kurepa18.candidate_equivalent.trans
    ConjectureMachines.Kurepa19.halts_kurepa19_iff_exists_prime

/-- The 18-state candidate machine (`kurepa_18`) halts on the blank tape if and only if Kurepa's
conjecture is false. -/
theorem halts_candidate_iff_not_kurepa :
    Halts ConjectureMachines.Kurepa18.candidate ↔ ¬ KurepaConjecture :=
  ConjectureMachines.Kurepa18.candidate_equivalent.trans
    ConjectureMachines.Kurepa19.halts_kurepa19_iff_not_kurepa

end ConjectureMachines.Kurepa18.Semantics
