/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Beal102
public import Cryptids.Propositions

/-!
# Semantics of `beal_102` (`Cryptids.Semantics.Beal102`)

Connects the constructive halting theorem `halts_beal102_iff_exists_counterexample` of
`Cryptids/Beal102.lean` (`[propext, Quot.sound]` only) to `¬ BealConjecture` from
`Cryptids/Propositions.lean`.
-/

@[expose] public section

namespace ConjectureMachines.Beal102

/-- The 102-state machine `beal102` halts on the blank tape if and only if Beal's conjecture is
false (`¬ BealConjecture`). -/
theorem halts_beal102_iff_not_beal :
    ConjectureMachines.Halts beal102 ↔ ¬ BealConjecture := by
  rw [halts_beal102_iff_exists_counterexample]
  unfold BealConjecture
  constructor
  · rintro ⟨A, B, C, x, y, z, hA, hB, hC, hx, hy, hz, hEq, hgcd⟩ hbeal
    have hgt := hbeal A B C x y z hA hB hC hx hy hz hEq
    omega
  · intro hnot
    by_contra hno
    apply hnot
    intro A B C x y z hA hB hC hx hy hz hEq
    have hg_pos : 0 < Nat.gcd A (Nat.gcd B C) := by
      by_cases hg0 : Nat.gcd A (Nat.gcd B C) = 0
      · have hA0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
        omega
      · omega
    by_cases hg1 : Nat.gcd A (Nat.gcd B C) = 1
    · exfalso
      exact hno ⟨A, B, C, x, y, z, hA, hB, hC, hx, hy, hz, hEq, hg1⟩
    · omega

end ConjectureMachines.Beal102
