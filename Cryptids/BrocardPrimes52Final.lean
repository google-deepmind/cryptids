/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52Walk
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Max

/-!
# Final assembly for `brocard_primes_52`

This file bridges the stage walk with Brocard's conjecture.  It contains the prime sequence used
when the conjecture holds (giving an infinite non-halting run) and the minimal-counterexample
argument used when the conjecture fails (giving a halting run).
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (Run Run1 nSteps nSteps_bind_eq nSteps_zero nSteps_reaches reaches_imp_nSteps
  nSteps_eq_none_of_step_none rep rep_zero rep_succ)

/-- A local copy of Brocard's conjecture (definitionally the same as in the semantics file). -/
def BrocardStatement : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) →
    4 ≤ ((Finset.Ioo (p * p) (q * q)).filter Nat.Prime).card

/-- A pair of consecutive primes whose square interval has at most three primes. -/
structure Bad (p q : ℕ) : Prop where
  prime_p : p.Prime
  prime_q : q.Prime
  three_le : 3 ≤ p
  lt : p < q
  gap : ∀ r, p < r → r < q → ¬ r.Prime
  count : primeCount (p * p + 1) (q * q) ≤ 3

/-- The countdown prime count is the cardinality of the primes in the corresponding open
interval. -/
theorem primeCount_sq_eq {p q : ℕ} (_hpq : p < q) :
    primeCount (p * p + 1) (q * q) =
      ((Finset.Ioo (p * p) (q * q)).filter Nat.Prime).card := by
  unfold primeCount
  congr 1

theorem exists_bad_of_not_brocard (h : ¬ BrocardStatement) :
    ∃ p q, Bad p q := by
  unfold BrocardStatement at h
  push Not at h
  obtain ⟨p, q, hp, hq, hp3, hpq, hgap, hcard⟩ := h
  refine ⟨p, q, hp, hq, hp3, hpq, hgap, ?_⟩
  rw [primeCount_sq_eq hpq]
  omega

theorem not_brocard_of_bad {p q : ℕ} (h : Bad p q) : ¬ BrocardStatement := by
  intro H
  have h4 := H p q h.prime_p h.prime_q h.three_le h.lt h.gap
  rw [← primeCount_sq_eq h.lt] at h4
  have hc := h.count
  omega

theorem exists_min_bad (h : ∃ p q, Bad p q) :
    ∃ p q, Bad p q ∧ ∀ r, r < p → ¬ ∃ q', Bad r q' := by
  classical
  let P : ℕ → Prop := fun p => ∃ q, Bad p q
  have hP : ∃ p, P p := h
  let p := Nat.find hP
  obtain ⟨q, hq⟩ := Nat.find_spec hP
  refine ⟨p, q, hq, ?_⟩
  intro r hr ⟨q', hq'⟩
  exact Nat.find_min hP hr ⟨q', hq'⟩

/-- `p` is strictly above `n` and prime. -/
def Above (n p : ℕ) : Prop := n < p ∧ p.Prime

theorem above_nonempty (n : ℕ) : ∃ p, Above n p := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by omega, hpp⟩

/-- The least prime strictly above `n`. -/
noncomputable def nextPrime (n : ℕ) : ℕ :=
  letI := Classical.propDecidable
  Nat.find (above_nonempty n)

theorem nextPrime_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime := by
  classical
  exact Nat.find_spec (above_nonempty n)

theorem nextPrime_gt (n : ℕ) : n < nextPrime n := (nextPrime_spec n).1

theorem nextPrime_prime (n : ℕ) : (nextPrime n).Prime := (nextPrime_spec n).2

theorem nextPrime_le {n r : ℕ} (h : n < r) (hr : r.Prime) : nextPrime n ≤ r := by
  classical
  exact Nat.find_min' (above_nonempty n) ⟨h, hr⟩

theorem nextPrime_gap {n r : ℕ} (h1 : n < r) (h2 : r < nextPrime n) : ¬ r.Prime := by
  intro hr
  have hle := nextPrime_le h1 hr
  omega

/-- Sequence of primes starting with `3` and taking least primes above. -/
noncomputable def primeSeq : ℕ → ℕ
  | 0 => 3
  | k + 1 => nextPrime (primeSeq k)

theorem primeSeq_ge_three : ∀ k, 3 ≤ primeSeq k
  | 0 => by simp [primeSeq]
  | k + 1 => by
      have := nextPrime_gt (primeSeq k)
      have hk := primeSeq_ge_three k
      simp only [primeSeq]
      omega

theorem primeSeq_prime : ∀ k, (primeSeq k).Prime
  | 0 => by
      change Nat.Prime 3
      decide
  | k + 1 => nextPrime_prime (primeSeq k)

theorem primeSeq_lt_succ (k : ℕ) : primeSeq k < primeSeq (k + 1) :=
  nextPrime_gt (primeSeq k)

theorem primeSeq_gap {k r : ℕ} (h1 : primeSeq k < r) (h2 : r < primeSeq (k + 1)) :
    ¬ r.Prime :=
  nextPrime_gap h1 h2

theorem boot_init : Run M init (S 3 4 0 3) := by
  simpa [init_eq] using (boot : Run M c0 (S 3 4 0 3))

theorem stage3_continue : Run M (stageStart 3 3) (stageStart 4 5) := by
  refine stage_run_prime_continue (N := 3) (c := 3) (by norm_num) (by decide)
    (by norm_num) ?_
  decide

theorem init_to_stage4 : Run M init (stageStart 4 5) := by
  have h2 : Run M (S 3 4 0 3) (stageStart 4 5) := by
    simpa [stageStart] using stage3_continue
  exact Run.trans boot_init h2

theorem not_halts_of_brocard (hB : BrocardStatement) : ¬ ConjectureMachines.Halts M := by
  intro hH
  have hchain : ∀ k, ∃ t, k ≤ t ∧
      nSteps M t init = some (stageStart (primeSeq k + 1) 5) := by
    intro k
    induction k with
    | zero =>
        obtain ⟨t, ht⟩ := init_to_stage4
        exact ⟨t, by omega, by simpa [primeSeq] using ht⟩
    | succ k ih =>
        obtain ⟨t, htk, ht⟩ := ih
        let p := primeSeq k
        let q := primeSeq (k + 1)
        have hp3 : 3 ≤ p := primeSeq_ge_three k
        have hpP : p.Prime := primeSeq_prime k
        have hqP : q.Prime := primeSeq_prime (k + 1)
        have hpq : p < q := primeSeq_lt_succ k
        have hgap : ∀ r, p < r → r < q → ¬ r.Prime := by
          intro r h1 h2
          exact primeSeq_gap h1 h2
        have hk4 : 4 ≤ primeCount (p * p + 1) (q * q) := by
          rw [primeCount_sq_eq hpq]
          exact hB p q hpP hqP hp3 hpq hgap
        obtain ⟨j, hj1, hj⟩ := block_prime_continue hp3 hpq hgap hqP hk4
        refine ⟨t + j, by omega, ?_⟩
        have h := nSteps_bind_eq (M := M) ht hj
        simpa [q, p] using h
  change (eval (step M) init).Dom at hH
  rw [Part.dom_iff_mem] at hH
  obtain ⟨b, hb⟩ := hH
  rw [mem_eval'] at hb
  obtain ⟨hreach, hhalt⟩ := hb
  obtain ⟨kt, hkt⟩ := reaches_imp_nSteps (M := M) hreach
  obtain ⟨t, htk, ht⟩ := hchain (kt + 1)
  have hnone := nSteps_eq_none_of_step_none (M := M) (a := init) (b := b) (k := kt)
    t hkt hhalt (by omega)
  rw [ht] at hnone
  simp at hnone

theorem halts_of_not_brocard (h : ¬ BrocardStatement) : ConjectureMachines.Halts M := by
  obtain ⟨p, q, hbad, hmin⟩ := exists_min_bad (exists_bad_of_not_brocard h)
  have hprime_stage : ∀ N, 3 ≤ N → N ≤ p → N.Prime →
      Run M init (stageStart (N + 1) 5) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
        intro hN3 hNle hNp
        by_cases hN : N = 3
        · subst hN
          simpa using init_to_stage4
        · have hNgt : 3 < N := by omega
          let S : Finset ℕ := (Finset.Icc 3 (N - 1)).filter Nat.Prime
          have h3mem : 3 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨le_rfl, by omega⟩, by decide⟩
          have hSne : S.Nonempty := ⟨3, h3mem⟩
          let r := S.max' hSne
          have hrmem : r ∈ S := by
            dsimp [r]
            exact Finset.max'_mem S hSne
          have hrI := (Finset.mem_filter.mp hrmem).1
          have hrP : r.Prime := (Finset.mem_filter.mp hrmem).2
          have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hrI).1
          have hrle : r ≤ N - 1 := (Finset.mem_Icc.mp hrI).2
          have hrlt : r < N := by omega
          have hrp : r < p := by omega
          have hrgap : ∀ s, r < s → s < N → ¬ s.Prime := by
            intro s hrs hsn hsP
            have hs3 : 3 ≤ s := by omega
            have hsle : s ≤ N - 1 := by omega
            have hsmem : s ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hs3, hsle⟩, hsP⟩
            have hle : s ≤ r := by
              have := Finset.le_max' S s hsmem
              simpa [r] using this
            omega
          have hrunr : Run M init (stageStart (r + 1) 5) := by
            by_cases hr3eq : r = 3
            · have hreq : stageStart (r + 1) 5 = stageStart 4 5 := by rw [hr3eq]
              rw [hreq]
              simpa using init_to_stage4
            · have hrgt : 3 < r := by omega
              exact ih r hrlt hr3 (by omega) hrP
          have hcount : 4 ≤ primeCount (r * r + 1) (N * N) := by
            by_contra hnot
            have hle : primeCount (r * r + 1) (N * N) ≤ 3 := by omega
            have hbadRN : Bad r N :=
              { prime_p := hrP, prime_q := hNp, three_le := hr3, lt := hrlt, gap := hrgap,
                count := hle }
            exact hmin r hrp ⟨N, hbadRN⟩
          have hcont := block_prime_continue (p := r) (q := N) hr3 hrlt hrgap hNp hcount
          exact Run.trans hrunr hcont.run
  have hstagep : Run M init (stageStart (p + 1) 5) :=
    hprime_stage p hbad.three_le le_rfl hbad.prime_p
  obtain ⟨C, hC, hhalt⟩ := block_prime_halt hbad.three_le hbad.lt hbad.gap
    hbad.prime_q hbad.count
  have hRunC : Run M init C := Run.trans hstagep hC
  obtain ⟨k, hk⟩ := hRunC
  have hreach : Reaches (step M) init C := nSteps_reaches (M := M) hk
  change (eval (step M) init).Dom
  rw [Part.dom_iff_mem]
  exact ⟨C, mem_eval'.2 ⟨hreach, hhalt⟩⟩

theorem halts_iff_not_brocard :
    ConjectureMachines.Halts brocardPrimes52 ↔ ¬ BrocardStatement := by
  refine ⟨?_, ?_⟩
  · intro hh hB
    exact not_halts_of_brocard hB hh
  · exact halts_of_not_brocard

end ConjectureMachines.BrocardPrimes52
