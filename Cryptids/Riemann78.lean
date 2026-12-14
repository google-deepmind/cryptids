/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann78.VM
public import Cryptids.Riemann80

/-!
# A 78-State Riemann Hypothesis Turing Machine (`Cryptids.Riemann78`)

Combines the verified 78-state `LeftShiftArithHW` VM and 5,776-step blank-tape boot
(`Cryptids.Riemann78.VM`) with the unchanged constructive verification of Shunia's
`ShuniaCounterexample` loop (`Cryptids.Riemann80.Program`). The boot lands at stage `M = 7`
(first tested `n = 9`), so the cases `n = 7, 8` are discharged here (`Δ_7 = Δ_8 = 0`), on top of
the `n ≤ 6` cases already handled by `Riemann80.Program.rmHalts_stage5_iff_exists_counterexample`.

1. `candidate_fewer_states : candidate.states < reference.states` (`78 < 80`, zero axioms `[]`).
2. `halts_candidate_iff_counterexample`: `Halts candidate ↔ ∃ M, ShuniaCounterexample (M + 2)`
   (constructive: `[propext, Quot.sound]`).
3. `candidate_equivalent : Halts candidate ↔ Halts reference` (against `Riemann80`, constructive:
   `[propext, Quot.sound]`).

`Cryptids.Semantics.Riemann78` then supplies the unconditional equivalence to
`¬ RiemannHypothesis`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann78

open ConjectureMachines.Riemann120
  (shuniaProd offsetDigits shuniaDeficit quarterClock ShuniaCounterexample)

/-- `Δ_7 = Δ_8 = 0`: `A_7 - 1 = 1058399` and `A_8 - 1 = 8467199` both have 8 offset digits. -/
private theorem shuniaDeficit_seven_eight : shuniaDeficit 7 = 0 ∧ shuniaDeficit 8 = 0 := by
  have h7 : offsetDigits 7 1058399 = 8 := by
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h8 : offsetDigits 8 8467199 = 8 := by
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have hp7 : shuniaProd 7 - 1 = 1058399 := by decide
  have hp8 : shuniaProd 8 - 1 = 8467199 := by decide
  exact ⟨by simp only [shuniaDeficit, hp7, h7], by simp only [shuniaDeficit, hp8, h8]⟩

private theorem not_counterexample_of_deficit_zero {n : ℕ} (h : shuniaDeficit n = 0) :
    ¬ ShuniaCounterexample n := by
  unfold ShuniaCounterexample
  rw [h]
  have hpos : 0 < (quarterClock (n - 1) + 1) * 2 ^ quarterClock (n - 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  omega

/-- Complete blank-tape execution detects precisely Shunia's counterexamples
(constructive: `[propext, Quot.sound]`). -/
theorem halts_candidate_iff_counterexample :
    Halts candidate ↔ ∃ M : Nat, ShuniaCounterexample (M + 2) := by
  refine halts_candidate_iff_rmHalts.trans ((Riemann80.Program.rmHalts_stage_iff 7).trans ?_)
  refine Iff.trans ?_ ((Riemann80.Program.rmHalts_stage_iff 5).symm.trans
    Riemann80.Program.rmHalts_stage5_iff_exists_counterexample)
  obtain ⟨h7, h8⟩ := shuniaDeficit_seven_eight
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 2, ?_⟩
    show ShuniaCounterexample (5 + (k + 2) + 2)
    rw [show 5 + (k + 2) + 2 = 7 + k + 2 by omega]
    exact hk
  · rintro ⟨k, hk⟩
    match k, hk with
    | 0, hk => exact False.elim (not_counterexample_of_deficit_zero h7 hk)
    | 1, hk => exact False.elim (not_counterexample_of_deficit_zero h8 hk)
    | j + 2, hk =>
      refine ⟨j, ?_⟩
      show ShuniaCounterexample (7 + j + 2)
      rw [show 7 + j + 2 = 5 + (j + 2) + 2 by omega]
      exact hk

/-- The 78-state machine is equivalent to the 80-state reference machine
(constructive: `[propext, Quot.sound]`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_candidate_iff_counterexample.trans
    ConjectureMachines.Riemann80.halts_candidate_iff_counterexample.symm

/-- The new machine has 2 fewer states than the 80-state reference (`78 < 80`, `[]`). -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide +kernel

end ConjectureMachines.Riemann78
