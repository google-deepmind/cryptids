/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.CatalanMersenne18
public import Cryptids.Semantics.Goldbach

/-!
# Semantics of `catalan_mersenne_18`

`Halts catalanMersenne18 ↔ ∃ n, ¬ (catalanMersenne n).Prime` (constructive, using only `propext`
and `Quot.sound`, via `Goldbach21.Semantics.isPrime_iff_prime`), and via Markov's Principle
`Halts catalanMersenne18 ↔ ¬ CatalanMersenneConjecture`.
-/

@[expose] public section

namespace ConjectureMachines.CatalanMersenne18

/-- The 18-state machine `catalan_mersenne_18` halts on the blank tape if and only if some term of
the Catalan–Mersenne sequence `c 0 = 2`, `c (n + 1) = 2 ^ (c n) - 1` is not prime
(constructive, zero `Classical.choice`). -/
theorem halts_catalanMersenne18_iff_exists_composite :
    ConjectureMachines.Halts catalanMersenne18 ↔ ∃ n : ℕ, ¬ (catalanMersenne n).Prime := by
  rw [halts_catalanMersenne18_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun hp => hn ((Goldbach21.Semantics.isPrime_iff_prime _).mpr hp)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, fun hp => hn ((Goldbach21.Semantics.isPrime_iff_prime _).mp hp)⟩

/-- The 18-state machine `catalan_mersenne_18` halts on the blank tape if and only if the
Catalan–Mersenne conjecture is false. -/
theorem halts_catalanMersenne18_iff_not_catalanMersenne :
    ConjectureMachines.Halts catalanMersenne18 ↔ ¬ CatalanMersenneConjecture := by
  rw [halts_catalanMersenne18_iff_exists_composite]
  exact ⟨fun ⟨n, hn⟩ hC => hn (hC n),
    fun h => by_contra fun hne => h fun n => by_contra fun hnp => hne ⟨n, hnp⟩⟩

end ConjectureMachines.CatalanMersenne18
