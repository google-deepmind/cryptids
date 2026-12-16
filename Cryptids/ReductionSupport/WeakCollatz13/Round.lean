/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ReductionSupport.WeakCollatz13.Step

/-!
# Original-value rounds of the native 13-state machine

The proved tape macros are translated from encoded values v=n-2 to this
repository's shortcut map `terras`. The proof uses native configurations
and literal finite reaches of `Machines.weakCollatz13`.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

/-- Reinterpret the physical encoding using original Collatz numbers. -/
def OS (N x : Nat) : Cfg 13 2 := ES (N - 2) (x - 2)

/-- Original candidate maximum N, initialized after its first halving. -/
def OR (N : Nat) : Cfg 13 2 := RS (N - 2)

theorem round_as_original (N : Nat) (hN : 8 ≤ N) (heven : N % 2 = 0) :
    OR N = OS N (N / 2) := by
  unfold OR OS RS
  rw [show (N - 2) / 2 - 1 = N / 2 - 2 by omega]

theorem next_round_as_original (N : Nat) (hN : 8 ≤ N) :
    RS (N - 2 + 6) = OR (N + 6) := by
  unfold OR
  rw [show N - 2 + 6 = N + 6 - 2 by omega]

theorem blank_reaches_original_round_eight : Rch startBlank (OR 8) :=
  blank_reaches_round_six

/-- The proved physical contract, translated to the original shortcut map.
Stopping at original 4 is safe: its next value is 2 in the trivial orbit. -/
theorem original_step_cases (n x : Nat) (hn : 8 ≤ n) (hmod : n % 6 = 2)
    (h3 : 3 ≤ x) (hx : x < n) :
    (Stop n (tc x) → tc x ≠ n → Rch1 (OS n x) (OR (n + 6))) ∧
    (tc x = n → HaltAt (OS n x)) ∧
    (¬ Stop n (tc x) → Rch1 (OS n x) (OS n (tc x))) := by
  have s := shifted_step (n - 2) (x - 2) (by omega) (by omega)
    (by omega) (by omega)
  have hround := next_round_as_original n hn
  rw [hround] at s
  have hconj : f (x - 2) + 2 = tc x := by
    have h := conjugacy (v := x - 2) (by omega)
    rw [show x - 2 + 2 = x by omega] at h
    exact h
  refine ⟨fun hc hne => ?_, fun heq => ?_, fun hcont => ?_⟩
  · rcases hc with hsmall | hlarge
    · have hx4 := (tc_small_iff_four h3).1 hsmall
      exact s.1 (by omega)
    · exact s.2.1 (by omega)
  · exact s.2.2.1 (by omega)
  · have hne4 : x ≠ 4 := by
      intro heq
      have hsmall := (tc_small_iff_four h3).2 heq
      exact hcont (Or.inl hsmall)
    have hnext := s.2.2.2 (by omega) (by unfold Stop at hcont; omega)
    rw [show f (x - 2) = tc x - 2 by omega] at hnext
    exact hnext

/-- A finite first-stop path of original values is simulated literally. -/
theorem round_run (n : Nat) (hn : 8 ≤ n) (hmod : n % 6 = 2) :
    ∀ i x, 3 ≤ x → x < n →
      (∀ j, j < i → ¬ Stop n (it (j + 1) x)) →
      Stop n (it (i + 1) x) →
      (it (i + 1) x = n → HaltAt (OS n x)) ∧
      (it (i + 1) x ≠ n → Rch1 (OS n x) (OR (n + 6))) := by
  intro i
  induction i with
  | zero =>
    intro x h3 hx _ hc
    have s := original_step_cases n x hn hmod h3 hx
    exact ⟨s.2.1, s.1 hc⟩
  | succ i ih =>
    intro x h3 hx hfirst hc
    have h0 : ¬ Stop n (tc x) := hfirst 0 (by omega)
    have s := (original_step_cases n x hn hmod h3 hx).2.2 h0
    have hy : 3 ≤ tc x ∧ tc x < n :=
      ⟨Nat.lt_of_not_ge (fun h => h0 (.inl h)), Nat.lt_of_not_ge (fun h => h0 (.inr h))⟩
    have h := ih (tc x) hy.1 hy.2
      (fun j hj => by rw [← it_succ']; exact hfirst (j + 1) (by omega))
      (by rw [← it_succ']; exact hc)
    rw [← it_succ'] at h
    exact ⟨fun he => HaltAt.back s.reach (h.1 he),
      fun he => Rch1.trans_reach s (h.2 he).reach⟩

theorem round_half (n : Nat) (hn : 8 ≤ n) (hmod : n % 6 = 2)
    (i : Nat) (hfirst : ∀ j, j < i → ¬ Stop n (it (j + 1) (n / 2)))
    (hc : Stop n (it (i + 1) (n / 2))) :
    (it (i + 1) (n / 2) = n → HaltAt (OR n)) ∧
    (it (i + 1) (n / 2) ≠ n → Rch1 (OR n) (OR (n + 6))) := by
  have h := round_run n hn hmod i (n / 2) (by omega) (by omega) hfirst hc
  rw [← round_as_original n hn (by omega)] at h
  exact h

end ConjectureMachines.WeakCollatz13
