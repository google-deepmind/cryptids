/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Beal102.IsPow3

/-!
# `beal_102` — Constructive Halting Equivalence for Beal's Conjecture (`Cryptids.Beal102`)

Proves constructively (`[propext, Quot.sound]` only, zero `Classical.choice`, zero `sorry`) that
the 102-state, 2-symbol blank-tape Turing machine `beal102` halts if and only if there exists a
coprime counterexample to Beal's conjecture:
`∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧`
`  A ^ x + B ^ y = C ^ z ∧ Nat.gcd A (Nat.gcd B C) = 1`.

## Machine Overview

From the all-blank tape (`init`), `beal102` boots in 2 steps (`boot_two`) to stage `S = 2`
(`pEntry B0 2`) and tests stages `S = 2, 3, 4, …` in increasing value order:
1. **Phase 0 (`IsPow3(S)`):** If `isPow3 S = false`, `phase0_false` increments `S ↦ S + 1`.
   If `isPow3 S = true`, `phase0_true` splits `1^S` into `1^(S-1) 0 1^1` (`U = S - 1, V = 1`).
2. **Phase 1 (`IsPow3(V)`):** For each split `(U, V) = (S - V, V)` (`V = 1, …, S - 1`),
   if `isPow3 V = false`, `phase1_false` advances `(U, V) ↦ (U - 1, V + 1)` (or `S + 1` when
   `U = 1`). If `isPow3 V = true`, `copyPrev_phase1` non-destructively appends `0 1^U`.
3. **Phase 2 (`IsPow3(U)` & `GCD(U, V) = 1`):** Tests `IsPow3(U)` on the right copy of `1^U`.
   If `false`, `phase2_false` erases the workspace copy and advances the split. If `true`,
   `copyPrev_phase2` appends `0 1^V` and runs symmetric Euclidean subtraction `GCD(U, V)`:
   - if `Nat.gcd U V = 1`, `gcd_coprime` reaches the unique halting configuration `haltCfg`;
   - if `Nat.gcd U V ≠ 1`, `gcd_not_coprime` cleans up the workspace and advances the split.
-/

@[expose] public section

namespace ConjectureMachines.Beal102

open StateTransition

/-! ## Single-Split and Full-Stage Simulation -/

private theorem split_step_true (S V : ℕ)
    (hV1 : 1 ≤ V) (hVS : V < S) (hsp : IsBealSplit S V = true) :
    ∃ L_h, Run (pEntry (ones (S - V) B0) V) (haltCfg L_h) := by
  unfold IsBealSplit at hsp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsp
  rcases hsp with ⟨⟨⟨⟨_, _⟩, hV3⟩, hU3⟩, hgcd⟩
  have hU1 : 1 ≤ S - V := by omega
  have h1 := isPow3_run_true (ones (S - V) B0) V hV1 hV3
  have h2 := copyPrev_phase1 (S - V) V hU1 hV1
  have h3 := isPow3_run_true (ones V ((ones (S - V) B0).cons 0)) (S - V) hU1 hU3
  have h4 := copyPrev_phase2 (S - V) V hU1 hV1
  obtain ⟨L_h, h5⟩ := gcd_coprime (S - V) V hU1 hV1 hgcd
  exact ⟨L_h, ((((h1.toRun.trans h2.toRun).trans h3.toRun).trans h4.toRun).trans h5)⟩

private theorem split_step_false (S V : ℕ)
    (hS3 : isPow3 S = true) (hV1 : 1 ≤ V) (hVS : V < S) (hsp : IsBealSplit S V = false) :
    Run1 (pEntry (ones (S - V) B0) V) (asDuCfg (S - V) V) := by
  have hU1 : 1 ≤ S - V := by omega
  cases hV3 : isPow3 V with
  | false =>
    exact (isPow3_run_false (ones (S - V) B0) V hV1 hV3).trans (phase1_false (S - V) V hU1 hV1)
  | true =>
    have hpre1 : Run1 (pEntry (ones (S - V) B0) V)
        (pEntry (ones V ((ones (S - V) B0).cons 0)) (S - V)) :=
      (isPow3_run_true (ones (S - V) B0) V hV1 hV3).trans (copyPrev_phase1 (S - V) V hU1 hV1)
    cases hU3 : isPow3 (S - V) with
    | false =>
      exact (hpre1.trans
        (isPow3_run_false (ones V ((ones (S - V) B0).cons 0)) (S - V) hU1 hU3)).trans
        (phase2_false (S - V) V hU1 hV1)
    | true =>
      have hgn1 : Nat.gcd (S - V) V ≠ 1 := by
        intro hg1
        have htrue : IsBealSplit S V = true := by
          unfold IsBealSplit
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨⟨⟨by omega, hVS⟩, hS3⟩, hV3⟩, hU3⟩, hg1⟩
        rw [htrue] at hsp
        cases hsp
      exact ((hpre1.trans
        (isPow3_run_true (ones V ((ones (S - V) B0).cons 0)) (S - V) hU1 hU3)).trans
        (copyPrev_phase2 (S - V) V hU1 hV1)).trans
        (gcd_not_coprime (S - V) V hU1 hV1 hgn1)

private theorem splits_loop (S : ℕ) (hS3 : isPow3 S = true) :
    ∀ fuel V : ℕ, 1 ≤ V → V < S → S - V ≤ fuel →
      ((hasBealSplitFrom S V fuel = true →
          ∃ L_h, Run (pEntry (ones (S - V) B0) V) (haltCfg L_h)) ∧
       (hasBealSplitFrom S V fuel = false →
          Run1 (pEntry (ones (S - V) B0) V) (pEntry B0 (S + 1)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro V _ hVS hfuel
    exfalso; omega
  | succ fuel ih =>
    intro V hV1 hVS hfuel
    rw [hasBealSplitFrom_succ]
    have hnge : ¬ (S ≤ V) := by omega
    simp only [hnge, ↓reduceIte]
    cases hsp : IsBealSplit S V with
    | true =>
      simp only [↓reduceIte]
      constructor
      · intro _; exact split_step_true S V hV1 hVS hsp
      · intro h; cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfalse_step := split_step_false S V hS3 hV1 hVS hsp
      by_cases hlast : V + 1 = S
      · have hzero_after : hasBealSplitFrom S (V + 1) fuel = false := by
          cases fuel with
          | zero => rfl
          | succ fuel' =>
            rw [hasBealSplitFrom_succ]
            have hle : S ≤ V + 1 := by omega
            simp [hle]
        rw [hzero_after]
        constructor
        · intro h; cases h
        · intro _
          have hU_eq : S - V = 1 := by omega
          rw [hU_eq] at hfalse_step ⊢
          have hend := asDu_one V
          rw [show V + 2 = S + 1 by omega] at hend
          exact hfalse_step.trans hend
      · have hVnext_lt : V + 1 < S := by omega
        have hU_ge2 : 2 ≤ S - V := by omega
        have hadv := asDu_ge_two (S - V) V hU_ge2
        rw [show S - V - 1 = S - (V + 1) by omega] at hadv
        have hstep_next : Run1 (pEntry (ones (S - V) B0) V)
            (pEntry (ones (S - (V + 1)) B0) (V + 1)) :=
          hfalse_step.trans hadv
        obtain ⟨ih_t, ih_f⟩ := ih (V + 1) (by omega) hVnext_lt (by omega)
        constructor
        · intro ht
          obtain ⟨L_h, hrun⟩ := ih_t ht
          exact ⟨L_h, hstep_next.toRun.trans hrun⟩
        · intro hf
          exact hstep_next.trans (ih_f hf)

/-- Full execution of stage `S ≥ 2`: halts if `hasBealSplitBool S = true`, otherwise advances in
`≥ 1` steps to `pEntry B0 (S + 1)`. -/
theorem stage_run (S : ℕ) (hS2 : 2 ≤ S) :
    (hasBealSplitBool S = true → ∃ L_h, Run (pEntry B0 S) (haltCfg L_h)) ∧
    (hasBealSplitBool S = false → Run1 (pEntry B0 S) (pEntry B0 (S + 1))) := by
  constructor
  · intro htrue
    obtain ⟨V, hsp⟩ := (hasBealSplitBool_eq_true_iff S).mp htrue
    have hS3 : isPow3 S = true := by
      unfold IsBealSplit at hsp
      simp only [Bool.and_eq_true] at hsp
      exact hsp.1.1.1.2
    have h0 := (isPow3_run_true B0 S (by omega) hS3).trans (phase0_true S hS2)
    obtain ⟨L_h, hloop⟩ :=
      (splits_loop S hS3 S 1 le_rfl (by omega) (by omega)).1 htrue
    exact ⟨L_h, h0.toRun.trans hloop⟩
  · intro hfalse
    cases hS3 : isPow3 S with
    | false =>
      exact (isPow3_run_false B0 S (by omega) hS3).trans (phase0_false S (by omega))
    | true =>
      have h0 := (isPow3_run_true B0 S (by omega) hS3).trans (phase0_true S hS2)
      have hloop := (splits_loop S hS3 S 1 le_rfl (by omega) (by omega)).2 hfalse
      exact h0.trans hloop

/-! ## Blank-Tape Stage Iteration and Constructive Halting Equivalence -/

/-- No stage `2, 3, …, 2 + (i - 1)` admits a coprime 3-power split. -/
def Clear (i : ℕ) : Prop :=
  ∀ j < i, hasBealSplitBool (2 + j) = false

theorem clear_or_witness (i : ℕ) :
    Clear i ∨ ∃ j < i, hasBealSplitBool (2 + j) = true := by
  induction i with
  | zero => exact Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih =>
    rcases ih with hc | ⟨j, hj, hw⟩
    · cases hcur : hasBealSplitBool (2 + i) with
      | true => exact Or.inr ⟨i, Nat.lt_succ_self i, hcur⟩
      | false =>
        refine Or.inl fun j hj => ?_
        by_cases hji : j < i
        · exact hc j hji
        · rw [show j = i by omega]; exact hcur
    · exact Or.inr ⟨j, by omega, hw⟩

/-- If `Clear i`, `beal102` reaches `pEntry B0 (2 + i)` from `init` in `t ≥ i + 2` steps. -/
theorem reach_stage (i : ℕ) (hc : Clear i) :
    ∃ t, i + 2 ≤ t ∧ nSteps beal102 t init = some (pEntry B0 (2 + i)) := by
  induction i with
  | zero => exact ⟨2, le_rfl, boot_two⟩
  | succ i ih =>
    obtain ⟨t, hti, ht⟩ := ih fun j hj => hc j (by omega)
    have hnext := (stage_run (2 + i) (by omega)).2 (hc i (Nat.lt_succ_self i))
    rw [show 2 + i + 1 = 2 + (i + 1) by omega] at hnext
    obtain ⟨k, hk_pos, hrun⟩ := hnext
    exact ⟨t + k, by omega, nSteps_bind_eq ht hrun⟩

/-- Least-witness extraction without `Classical.choice`. -/
theorem first_witness (i : ℕ) (hw : hasBealSplitBool (2 + i) = true) :
    ∃ j, Clear j ∧ hasBealSplitBool (2 + j) = true := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases clear_or_witness i with hc | ⟨j, hj, hw'⟩
    · exact ⟨i, hc, hw⟩
    · exact ih j hj hw'

/-- Constructive (`[propext, Quot.sound]` only) equivalence between `Halts beal102` and `∃ S ≥ 2,
HasBealSplit S`. -/
theorem halts_iff_exists_hasBealSplit :
    ConjectureMachines.Halts beal102 ↔ ∃ S : ℕ, 2 ≤ S ∧ HasBealSplit S := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clear_or_witness k with hc | ⟨j, -, hw⟩
    · obtain ⟨t, hkt, ht⟩ := reach_stage k hc
      rw [nSteps_eq_none_of_step_none t hk hnone (by omega)] at ht
      cases ht
    · exact ⟨2 + j, by omega, (hasBealSplitBool_eq_true_iff (2 + j)).mp hw⟩
  · rintro ⟨S, hS2, hsp⟩
    have hw : hasBealSplitBool (2 + (S - 2)) = true := by
      rw [show 2 + (S - 2) = S by omega]
      exact (hasBealSplitBool_eq_true_iff S).mpr hsp
    obtain ⟨j, hc, hj⟩ := first_witness (S - 2) hw
    obtain ⟨t, -, ht⟩ := reach_stage j hc
    obtain ⟨L_h, k, hk⟩ := (stage_run (2 + j) (by omega)).1 hj
    rw [Part.dom_iff_mem]
    exact ⟨haltCfg L_h, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq ht hk), step_haltCfg L_h⟩⟩

/-- **Main constructive theorem (`[propext, Quot.sound]` only, zero `Classical.choice`):**
`beal102` halts on the blank tape if and only if there exist positive integers `A, B, C` and
exponents `x, y, z ≥ 3` with `A ^ x + B ^ y = C ^ z` and `Nat.gcd A (Nat.gcd B C) = 1`. -/
theorem halts_beal102_iff_exists_counterexample :
    ConjectureMachines.Halts beal102 ↔
      ∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧
        A ^ x + B ^ y = C ^ z ∧ Nat.gcd A (Nat.gcd B C) = 1 :=
  halts_iff_exists_hasBealSplit.trans exists_hasBealSplit_iff_exists_counterexample

end ConjectureMachines.Beal102
