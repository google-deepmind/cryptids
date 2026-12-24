/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52Stage
public import Cryptids.BrocardPrimes52Boot
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Walking through a stage of `brocard_primes_52`

This file turns the single-candidate lemmas into a whole-stage walk.  The countdown is
decremented once for every prime candidate, and is clamped at one.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 Run Run1 rep rep_zero rep_succ nSteps_zero)

/-- Decrement a countdown by `k`, clamping at one. -/
def cd (k c : ℕ) : ℕ := max 1 (c - k)

/-- Number of primes in `[lo, hi)`. -/
def primeCount (lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter Nat.Prime).card

theorem one_le_cd (k c : ℕ) : 1 ≤ cd k c := by
  unfold cd
  exact Nat.le_max_left 1 (c - k)

theorem cd_zero {c : ℕ} (hc : 1 ≤ c) : cd 0 c = c := by
  unfold cd
  omega

theorem cd_succ (k c : ℕ) : cd (k + 1) c = max 1 (cd k c - 1) := by
  unfold cd
  omega

theorem cd_add (k₁ k₂ c : ℕ) : cd k₂ (cd k₁ c) = cd (k₁ + k₂) c := by
  unfold cd
  omega

theorem primeCount_add {lo mid hi : ℕ} (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    primeCount lo hi = primeCount lo mid + primeCount mid hi := by
  unfold primeCount
  have hU : Finset.Ico lo mid ∪ Finset.Ico mid hi = Finset.Ico lo hi :=
    Finset.Ico_union_Ico_eq_Ico h₁ h₂
  rw [← hU, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi))

theorem primeCount_split {n hi : ℕ} (h : n < hi) :
    primeCount n hi = (if n.Prime then 1 else 0) + primeCount (n + 1) hi := by
  unfold primeCount
  have hI : insert n (Finset.Ico (n + 1) hi) = Finset.Ico n hi := by
    simpa [Nat.succ_eq_add_one] using
      (Finset.insert_Ico_succ_left_eq_Ico (a := n) (b := hi) h)
  rw [← hI]
  rw [Finset.filter_insert]
  by_cases hn : n.Prime
  · simp [hn]
    omega
  · simp [hn]

theorem primeCount_empty (lo : ℕ) : primeCount lo lo = 0 := by
  simp [primeCount]

theorem primeCount_succ_of_not_prime {lo n : ℕ} (hlo : lo ≤ n) (hn : ¬ n.Prime) :
    primeCount lo (n + 1) = primeCount lo n := by
  have h := primeCount_add (lo := lo) (mid := n) (hi := n + 1) hlo (by omega)
  rw [h]
  have h2 := primeCount_split (n := n) (hi := n + 1) (by omega)
  rw [h2, if_neg hn, primeCount_empty]
  omega

theorem rep_nth (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) (i : ℕ) :
    (rep a k L).nth i = if i < k then a else L.nth (i - k) := by
  induction k generalizing i with
  | zero => simp [rep_zero]
  | succ k ih =>
      rw [rep_succ]
      cases i with
      | zero => simp
      | succ i =>
          simp only [ListBlank.nth_succ, ListBlank.tail_cons]
          rw [ih i]
          by_cases h : i < k
          · have h1 : i + 1 < k + 1 := Nat.succ_lt_succ h
            rw [if_pos h, if_pos h1]
          · have h1 : ¬ i + 1 < k + 1 := by omega
            rw [if_neg h, if_neg h1]
            rw [show i + 1 - (k + 1) = i - k by omega]

/-- From any position `a` in stage `N`, the machine reaches the square branch, with the
countdown decreased by the primes in the remaining candidate interval. -/
theorem stage_tail {N : ℕ} (hN : 3 ≤ N) :
    ∀ {a c : ℕ}, a ≤ 2 * N - 2 → 1 ≤ c →
      Run M (S (N * N - a - 2) a (2 * N - 2 - a) c)
        (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (N * N - a) (N * N)) c)) := by
  intro a
  induction a with
  | zero =>
      intro c _ hc
      have h0 : primeCount (N * N) (N * N) = 0 := primeCount_empty _
      simp only [Nat.sub_zero]
      rw [h0, cd_zero hc]
      exact Run.refl _
  | succ k ih =>
      intro c ha hc
      have hk : k ≤ 2 * N - 2 := by omega
      have h2N : 2 * N - 2 ≤ N * N := by
        have h2Nle : 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
        omega
      have hk1N : k + 1 ≤ N * N := le_trans ha h2N
      have hnlt : N * N - (k + 1) < N * N := by omega
      have hpc := primeCount_split (n := N * N - (k + 1)) (hi := N * N) hnlt
      have hnn : N * N - (k + 1) + 1 = N * N - k := by omega
      by_cases hp : (N * N - (k + 1)).Prime
      · let c' := max 1 (c - 1)
        have hstep := stage_prime_step (N := N) (a := k + 1) (c := c)
          hN (by omega) ha hc hp
        have htail := ih (c := c') hk (show 1 ≤ c' from Nat.le_max_left _ _)
        have hrun : Run M (S (N * N - (k + 1) - 2) (k + 1) (2 * N - 2 - (k + 1)) c)
            (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (N * N - k) (N * N)) c')) := by
          refine Run.trans ?_ htail
          simpa [c'] using hstep
        have hcdeq : cd (primeCount (N * N - (k + 1)) (N * N)) c =
            cd (primeCount (N * N - k) (N * N)) c' := by
          rw [hpc, if_pos hp, hnn]
          rw [← cd_add 1 (primeCount (N * N - k) (N * N)) c]
          rfl
        rw [hcdeq]
        exact hrun
      · have hstep := stage_composite_step (N := N) (a := k + 1) (c := c)
          hN (by omega) ha hc hp
        have htail := ih (c := c) hk hc
        have hrun : Run M (S (N * N - (k + 1) - 2) (k + 1) (2 * N - 2 - (k + 1)) c)
            (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (N * N - k) (N * N)) c)) := by
          refine Run.trans ?_ htail
          simpa using hstep
        have hcdeq : cd (primeCount (N * N - (k + 1)) (N * N)) c =
            cd (primeCount (N * N - k) (N * N)) c := by
          rw [hpc, if_neg hp, zero_add, hnn]
        rw [hcdeq]
        exact hrun

/-- The first candidate processed in stage `N`, after the square `(N - 1)^2`. -/
def intervalStart (N : ℕ) : ℕ := N * N - (2 * N - 2)

/-- The configuration at the start of stage `N` with countdown `c`. -/
def stageStart (N c : ℕ) : Cfg 52 2 := S (N * N - 2 * N) (2 * N - 2) 0 c

theorem intervalStart_succ {N : ℕ} (hN : 2 ≤ N) :
    intervalStart (N + 1) = N * N + 1 := by
  unfold intervalStart
  have h : 2 * (N + 1) - 2 = 2 * N := by omega
  rw [h, show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
  omega

theorem intervalStart_prime_succ (p : ℕ) : intervalStart (p + 1) = p * p + 1 := by
  unfold intervalStart
  have h : 2 * (p + 1) - 2 = 2 * p := by omega
  rw [h, show (p + 1) * (p + 1) = p * p + 2 * p + 1 by ring]
  omega

/-- A whole composite-root stage: the square is skipped without changing the countdown. -/
theorem stage_run_composite {N c : ℕ} (hN : 3 ≤ N) (hNc : ¬ N.Prime) (hc : 1 ≤ c) :
    Run M (stageStart N c)
      (stageStart (N + 1) (cd (primeCount (intervalStart N) (N * N)) c)) := by
  have htail := stage_tail (N := N) hN (a := 2 * N - 2) (c := c) (by omega) hc
  let c' := cd (primeCount (intervalStart N) (N * N)) c
  have hsq := stage_square_composite (N := N) (c := c') hN hNc (one_le_cd _ _)
  have hN1 : 2 * N - 2 ≤ N * N := by
    have h2 : 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hstart : N * N - (2 * N - 2) - 2 = N * N - 2 * N := by omega
  have htarget : (N + 1) * (N + 1) - 2 * (N + 1) = N * N - 1 := by
    rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
    omega
  have htarget2 : 2 * (N + 1) - 2 = 2 * N := by omega
  have htail' : Run M (stageStart N c)
      (S (N * N - 2) 0 (2 * N - 2) c') := by
    simpa [stageStart, intervalStart, c', hstart, Nat.sub_self, hN1] using htail
  refine Run.trans htail' ?_
  simpa [stageStart, show (N + 1) * (N + 1) - 2 * (N + 1) = N * N - 1 by
      rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]; omega,
    htarget2] using hsq

/-- A prime-root stage that resets the countdown (the square interval had at least four primes). -/
theorem stage_run_prime_continue {N c : ℕ} (hN : 3 ≤ N) (hNp : N.Prime)
    (hc0 : 1 ≤ c) (hc : cd (primeCount (intervalStart N) (N * N)) c = 1) :
    Run M (stageStart N c) (stageStart (N + 1) 5) := by
  have htail := stage_tail (N := N) hN (a := 2 * N - 2) (c := c) (by omega) hc0
  have hN1 : 2 * N - 2 ≤ N * N := by
    have h2 : 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hstart : N * N - (2 * N - 2) - 2 = N * N - 2 * N := by omega
  have htail' : Run M (stageStart N c)
      (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (intervalStart N) (N * N)) c)) := by
    simpa [stageStart, intervalStart, hstart, Nat.sub_self, hN1] using htail
  have hsq := stage_square_prime_continue (N := N) (c :=
    cd (primeCount (intervalStart N) (N * N)) c) hN hNp hc
  have htarget : (N + 1) * (N + 1) - 2 * (N + 1) = N * N - 1 := by
    rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
    omega
  have htarget2 : 2 * (N + 1) - 2 = 2 * N := by omega
  refine Run.trans htail' ?_
  simpa [stageStart, htarget, htarget2] using hsq

/-- A prime-root stage that halts (the square interval had at most three primes). -/
theorem stage_run_prime_halt {N c : ℕ} (hN : 3 ≤ N) (hNp : N.Prime)
    (hc0 : 1 ≤ c) (hc : 2 ≤ cd (primeCount (intervalStart N) (N * N)) c) :
    ∃ C, Run M (stageStart N c) C ∧ step M C = none := by
  have htail := stage_tail (N := N) hN (a := 2 * N - 2) (c := c) (by omega) hc0
  have hN1 : 2 * N - 2 ≤ N * N := by
    have h2 : 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hstart : N * N - (2 * N - 2) - 2 = N * N - 2 * N := by omega
  have htail' : Run M (stageStart N c)
      (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (intervalStart N) (N * N)) c)) := by
    simpa [stageStart, intervalStart, hstart, Nat.sub_self, hN1] using htail
  obtain ⟨C, hC, hhalt⟩ := stage_square_prime_halt (N := N) (c :=
    cd (primeCount (intervalStart N) (N * N)) c) hN hNp hc
  exact ⟨C, Run.trans htail' hC, hhalt⟩

theorem stageStart_left (N c : ℕ) :
    (stageStart N c).tape.left =
      rep 1 (N * N - 2 * N + 1) ((B0.cons 0).cons 0) := rfl

theorem stageStart_left_nth {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    (stageStart (p + 1) 5).tape.left.nth (p * p) = 0 ∧
      (stageStart (q + 1) 5).tape.left.nth (p * p) = 1 := by
  constructor
  · rw [stageStart_left]
    have hk : p * p = (p + 1) * (p + 1) - 2 * (p + 1) + 1 := by
      set P := p * p
      have hP : 1 ≤ P := by dsimp [P]; nlinarith
      have hA : (p + 1) * (p + 1) = (P - 1) + 2 * (p + 1) := by
        rw [show (p + 1) * (p + 1) = P + 2 * p + 1 by dsimp [P]; ring]
        omega
      rw [hA, Nat.add_sub_cancel]
      omega
    rw [hk, rep_nth]
    simp [ListBlank.nth_zero]
  · rw [stageStart_left]
    have hq : 2 ≤ q := by omega
    have hk : (q + 1) * (q + 1) - 2 * (q + 1) + 1 = q * q := by
      set Q := q * q
      have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
      have hA : (q + 1) * (q + 1) = (Q - 1) + 2 * (q + 1) := by
        rw [show (q + 1) * (q + 1) = Q + 2 * q + 1 by dsimp [Q]; ring]
        omega
      rw [hA, Nat.add_sub_cancel]
      omega
    rw [hk, rep_nth]
    have hlt : p * p < q * q := by nlinarith
    simp [hlt]

theorem stageStart_ne_prime {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    stageStart (p + 1) 5 ≠ stageStart (q + 1) 5 := by
  intro heq
  have hleft := congrArg (fun C => C.tape.left.nth (p * p)) heq
  have h := (stageStart_left_nth hp hpq).1
  have h' := (stageStart_left_nth hp hpq).2
  rw [h] at hleft
  rw [h'] at hleft
  omega

theorem Run.run1_of_ne {c c' : Cfg 52 2} (h : Run M c c') (hne : c ≠ c') : Run1 M c c' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_, hk⟩
  cases k with
  | zero =>
      simp only [nSteps_zero, Option.some.injEq] at hk
      exact absurd hk hne
  | succ k => omega

/-- The stage `N` tail, in the notation used by the block induction. -/
theorem stage_tail_from_start {N c : ℕ} (hN : 3 ≤ N) (hc : 1 ≤ c) :
    Run M (stageStart N c)
      (S (N * N - 2) 0 (2 * N - 2)
        (cd (primeCount (intervalStart N) (N * N)) c)) := by
  have htail := stage_tail (N := N) hN (a := 2 * N - 2) (c := c) (by omega) hc
  have h1 : 2 * N - 2 ≤ N * N := by
    have h2 : 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hstart : N * N - (2 * N - 2) - 2 = N * N - 2 * N := by omega
  simpa [stageStart, intervalStart, hstart, Nat.sub_self, h1] using htail

/-- Reach the square state at the prime `q`, starting just after the square of `p`. -/
theorem block_square_reach {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) :
    Run M (stageStart (p + 1) 5)
      (S (q * q - 2) 0 (2 * q - 2) (cd (primeCount (p * p + 1) (q * q)) 5)) := by
  have aux : ∀ N, p + 1 ≤ N → N ≤ q →
      Run M (stageStart (p + 1) 5)
        (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (p * p + 1) (N * N)) 5)) := by
    intro N hNp hNq
    revert hNq
    refine Nat.le_induction (m := p + 1)
      (P := fun N _ => N ≤ q → Run M (stageStart (p + 1) 5)
        (S (N * N - 2) 0 (2 * N - 2) (cd (primeCount (p * p + 1) (N * N)) 5))) ?base ?step N hNp
    · intro _
      have htail := stage_tail_from_start (N := p + 1) (c := 5) (by omega) (by omega)
      have hI : intervalStart (p + 1) = p * p + 1 := intervalStart_prime_succ p
      simpa [stageStart, hI] using htail
    · intro N hNp ih hNq
      have hNlt : N < q := by omega
      have hN3 : 3 ≤ N := by omega
      have hNcomp : ¬ N.Prime := hgap N (by omega) hNlt
      have hNnot : ¬ (N * N).Prime := not_prime_sq (by omega)
      let c := cd (primeCount (p * p + 1) (N * N)) 5
      have h1 : Run M (stageStart (p + 1) 5) (S (N * N - 2) 0 (2 * N - 2) c) := ih (by omega)
      have hsq := stage_square_composite (N := N) (c := c) hN3 hNcomp (one_le_cd _ _)
      have hstage : Run M (stageStart (p + 1) 5)
          (S ((N + 1) * (N + 1) - (2 * (N + 1) - 2) - 2) (2 * (N + 1) - 2) 0 c) := by
        refine Run.trans h1 ?_
        have hstartN : N * N - 1 = (N + 1) * (N + 1) - (2 * (N + 1) - 2) - 2 := by
          rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
          omega
        have h2N : 2 * (N + 1) - 2 = 2 * N := by omega
        simpa [hstartN, h2N] using hsq
      have htail := stage_tail (N := N + 1) (by omega) (a := 2 * (N + 1) - 2) (c := c)
        (by omega) (one_le_cd _ _)
      have hI : (N + 1) * (N + 1) - (2 * (N + 1) - 2) = N * N + 1 :=
        intervalStart_succ (by omega)
      have hsplit : primeCount (p * p + 1) ((N + 1) * (N + 1)) =
          primeCount (p * p + 1) (N * N) + primeCount (N * N + 1) ((N + 1) * (N + 1)) := by
        calc
          primeCount (p * p + 1) ((N + 1) * (N + 1))
              = primeCount (p * p + 1) (N * N + 1) +
                  primeCount (N * N + 1) ((N + 1) * (N + 1)) := by
                refine primeCount_add (by nlinarith) (by nlinarith)
          _ = primeCount (p * p + 1) (N * N) +
                  primeCount (N * N + 1) ((N + 1) * (N + 1)) := by
                rw [primeCount_succ_of_not_prime (by nlinarith) hNnot]
      have hcount : cd (primeCount (N * N + 1) ((N + 1) * (N + 1))) c =
          cd (primeCount (p * p + 1) ((N + 1) * (N + 1))) 5 := by
        dsimp [c]
        rw [cd_add, hsplit]
      have htail' : Run M (S ((N + 1) * (N + 1) - (2 * (N + 1) - 2) - 2)
            (2 * (N + 1) - 2) 0 c)
          (S ((N + 1) * (N + 1) - 2) 0 (2 * (N + 1) - 2)
            (cd (primeCount (p * p + 1) ((N + 1) * (N + 1))) 5)) := by
        simpa [hI, hcount] using htail
      exact Run.trans hstage htail'
  exact aux q (by omega) (le_refl q)

/-- A strong Brocard gap makes the machine continue to the next prime's square. -/
theorem block_prime_continue {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) (hq : q.Prime)
    (hk : 4 ≤ primeCount (p * p + 1) (q * q)) :
    Run1 M (stageStart (p + 1) 5) (stageStart (q + 1) 5) := by
  have hsq := block_square_reach hp hpq hgap
  let k := primeCount (p * p + 1) (q * q)
  have hc : cd k 5 = 1 := by
    dsimp [k]; unfold cd; omega
  have hcont := stage_square_prime_continue (N := q) (c := cd k 5) (by omega) hq hc
  have htarget : q * q - 1 = (q + 1) * (q + 1) - 2 * (q + 1) := by
    rw [show (q + 1) * (q + 1) = q * q + 2 * q + 1 by ring]; omega
  have htarget2 : 2 * q = 2 * (q + 1) - 2 := by omega
  have hrun : Run M (stageStart (p + 1) 5) (stageStart (q + 1) 5) := by
    refine Run.trans hsq ?_
    simpa [stageStart, htarget, htarget2] using hcont
  exact Run.run1_of_ne hrun (stageStart_ne_prime (by omega) hpq)

/-- A weak Brocard gap makes the machine halt at the prime square `q ^ 2`. -/
theorem block_prime_halt {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) (hq : q.Prime)
    (hk : primeCount (p * p + 1) (q * q) ≤ 3) :
    ∃ C, Run M (stageStart (p + 1) 5) C ∧ step M C = none := by
  have hsq := block_square_reach hp hpq hgap
  let k := primeCount (p * p + 1) (q * q)
  have hc : 2 ≤ cd k 5 := by
    dsimp [k]; unfold cd; omega
  obtain ⟨C, hC, hhalt⟩ := stage_square_prime_halt (N := q) (c := cd k 5) (by omega) hq hc
  exact ⟨C, Run.trans hsq hC, hhalt⟩

end ConjectureMachines.BrocardPrimes52
