/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ReductionSupport.WeakCollatz13.Round

/-!
# Blank-tape correctness of the native 13-state machine

A cycle gives a least maximum by a bounded search. Conversely, a trace
halting after k steps must encounter a cycle within the first k+1 rounds,
since every completed round takes at least one transition.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

open StateTransition
open ErdosTernary15 (nSteps reaches_imp_nSteps nSteps_bind_eq nSteps_eq_none_of_step_none)

theorem half_iterate (n j : ℕ) (heven : n % 2 = 0) :
    it j (n / 2) = it (j + 1) n := by
  rw [it_succ', tc_even n heven]

/-- If no cycle has maximum at most n, the round advances. A return to n
    would itself be a cycle, and all values before the return are at most n. -/
theorem round_advance (n : ℕ) (hn : 8 ≤ n) (hmod : n % 6 = 2)
    (hc : NoCyc (n + 1)) : Rch1 (OR n) (OR (n + 6)) := by
  obtain ⟨i, hstop, hfirst⟩ :=
    first_stop (reach_stop n hn (hc.mono (Nat.le_succ n)) (n / 2))
  apply (round_half n hn hmod i hfirst hstop).2
  intro heq
  have heven : n % 2 = 0 := by omega
  rw [half_iterate n (i + 1) heven] at heq
  obtain ⟨M, hM, j, hj, hmax⟩ := cycle_max_of_return (by omega) (by omega) heq
  apply hc M _ hM
  rw [← hmax]
  rcases j with _ | j
  · rw [it_zero]
    exact Nat.lt_succ_self n
  rw [← half_iterate n j heven]
  rcases j with _ | j
  · rw [it_zero]
    omega
  · exact Nat.lt_succ_of_lt (Nat.lt_of_not_ge (fun h => hfirst j (by omega) (.inr h)))

/-- Excluding maxima below the next round guarantees at least r native steps. -/
theorem reach_round (r : ℕ) (hc : NoCyc (8 + 6 * r)) :
    ∃ s, r ≤ s ∧ nSteps weakCollatz13 s startBlank = some (OR (8 + 6 * r)) := by
  induction r with
  | zero =>
    obtain ⟨s, hs⟩ := reaches_imp_nSteps blank_reaches_original_round_eight
    exact ⟨s, Nat.zero_le _, hs⟩
  | succ r ih =>
    obtain ⟨s, hrs, hs⟩ := ih (hc.mono (by omega))
    obtain ⟨t, ht⟩ := round_advance (8 + 6 * r) (by omega) (by omega) (hc.mono (by omega))
    rw [show 8 + 6 * r + 6 = 8 + 6 * (r + 1) by omega] at ht
    exact ⟨s + (t + 1), by omega, nSteps_bind_eq hs ht⟩

theorem haltAt_of_counter (h : Counter) : HaltAt startBlank := by
  obtain ⟨M, hM, hres, hminimal, k, hk, hcycle, hbound⟩ := exists_top_eligible h
  have heven : M % 2 = 0 := by omega
  have hk2 : 2 ≤ k := by
    have hne : k ≠ 1 := by
      intro hk1
      subst k
      exact tc_ne_self M (by omega) hcycle
    omega
  have hreturn : it (k - 1) (M / 2) = M := by
    rw [half_iterate M (k - 1) heven, show k - 1 + 1 = k by omega, hcycle]
  have htarget : HaltAt (OR M) := by
    have hwitness : Stop M (it (k - 2 + 1) (M / 2)) := by
      rw [show k - 2 + 1 = k - 1 by omega, hreturn]
      exact Or.inr le_rfl
    obtain ⟨i, hstop, hfirst⟩ :=
      first_stop (n := M) (x := M / 2) ⟨k - 2, hwitness⟩
    have hik : i + 2 ≤ k := by
      have hle : i ≤ k - 2 := Nat.le_of_not_gt (fun h => hfirst _ h hwitness)
      omega
    have hhit : it (i + 1) (M / 2) = M := by
      have hb := hbound (i + 2) hik
      rw [← half_iterate M (i + 1) heven] at hb
      rcases hstop with hsmall | hlarge <;> omega
    exact (round_half M hM hres i hfirst hstop).1 hhit
  have hsum : 8 + 6 * ((M - 8) / 6) = M := by omega
  have hc : NoCyc (8 + 6 * ((M - 8) / 6)) := hsum.symm ▸ hminimal
  obtain ⟨_, _, hs⟩ := reach_round _ hc
  rw [hsum] at hs
  exact HaltAt.back (ErdosTernary15.nSteps_reaches hs) htarget

/-- A finite halting trace supplies a finite bound on the search for a witness. -/
theorem halts_iff_counter : ConjectureMachines.Halts weakCollatz13 ↔ Counter := by
  constructor
  · intro hhalts
    unfold ConjectureMachines.Halts at hhalts
    rw [Part.dom_iff_mem] at hhalts
    obtain ⟨terminal, hterminal⟩ := hhalts
    obtain ⟨hreach, hnone⟩ := mem_eval'.mp hterminal
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    by_cases h : ∃ M < 8 + 6 * (k + 1), CycleMax M
    · obtain ⟨M, _, j, _, hj, heq, hb⟩ := h
      exact ⟨M, j, (hb 0 (Nat.zero_le _)).1, hj, heq⟩
    · obtain ⟨s, hlong, hs⟩ := reach_round (k + 1) (fun M hm hM => h ⟨M, hm, hM⟩)
      change nSteps weakCollatz13 s init = _ at hs
      rw [nSteps_eq_none_of_step_none s hk hnone hlong] at hs
      cases hs
  · exact fun h => (haltAt_of_counter h).halts

/-- The same bounded-period criterion as for the 15-state reference. -/
theorem halts_weakCollatz13_iff_bounded_cycle :
    ConjectureMachines.Halts weakCollatz13 ↔
      ∃ x j : ℕ, 3 ≤ x ∧ 1 ≤ j ∧ j ≤ x ∧ terras^[j] x = x := by
  rw [halts_iff_counter]
  constructor
  · rintro ⟨x, k, hx, hk, hcycle⟩
    obtain ⟨M, ⟨j, hjM, hj, heq, hb⟩, _⟩ := cycle_max_of_return hx hk hcycle
    exact ⟨M, j, (hb 0 (Nat.zero_le _)).1, hj, hjM, heq⟩
  · rintro ⟨x, j, hx, hj, _, heq⟩
    exact ⟨x, j, hx, hj, heq⟩

theorem halts_weakCollatz13_iff_exists_cycle :
    ConjectureMachines.Halts weakCollatz13 ↔
      ∃ x k : ℕ, 1 ≤ x ∧ 1 ≤ k ∧ terras^[k] x = x ∧ x ≠ 1 ∧ x ≠ 2 :=
  halts_iff_counter.trans counter_iff_exists_cycle

end ConjectureMachines.WeakCollatz13
