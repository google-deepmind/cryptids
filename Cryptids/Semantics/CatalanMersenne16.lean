/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.CatalanMersenne16
public import Cryptids.Semantics.CatalanMersenne18

/-!
# Semantics of `catalan_mersenne_16` (`CatalanMersenne16.Semantics`)

Composes the constructive state-reduction equivalence `CatalanMersenne16.candidate_equivalent`
(`16 < 18` states) with the mathematical semantics of `catalan_mersenne_18`
(`Cryptids/Semantics/CatalanMersenne18.lean`), proving that `catalan_mersenne_16` halts on the
blank tape if and only if some term of the Catalan–Mersenne sequence is composite (constructive,
using only `propext` and `Quot.sound`), and if and only if the Catalan–Mersenne conjecture is
false.
-/

@[expose] public section

namespace ConjectureMachines.CatalanMersenne16.Semantics

/-- The 16-state candidate machine (`catalan_mersenne_16`) halts on the blank tape if and only if
some term of the Catalan–Mersenne sequence `c 0 = 2`, `c (n + 1) = 2 ^ (c n) - 1` is not prime
(constructive, zero `Classical.choice`). -/
theorem halts_candidate_iff_exists_composite :
    Halts ConjectureMachines.CatalanMersenne16.candidate ↔
      ∃ n : ℕ, ¬ (catalanMersenne n).Prime :=
  ConjectureMachines.CatalanMersenne16.candidate_equivalent.trans
    ConjectureMachines.CatalanMersenne18.halts_catalanMersenne18_iff_exists_composite

/-- The 16-state candidate machine (`catalan_mersenne_16`) halts on the blank tape if and only if
the Catalan–Mersenne conjecture is false. -/
theorem halts_candidate_iff_not_catalanMersenne :
    Halts ConjectureMachines.CatalanMersenne16.candidate ↔ ¬ CatalanMersenneConjecture :=
  ConjectureMachines.CatalanMersenne16.candidate_equivalent.trans
    ConjectureMachines.CatalanMersenne18.halts_catalanMersenne18_iff_not_catalanMersenne

end ConjectureMachines.CatalanMersenne16.Semantics
