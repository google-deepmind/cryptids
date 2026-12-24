/-
Copyright 2026 The Cryptids contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.BrocardPrimes52SquareMacros
public import Cryptids.BrocardPrimes52Composite

/-!
# One candidate step of `brocard_primes_52`

This file packages the prime, composite, and square macro steps into the stage invariant
`S (N*N - a - 2) a (2*N - 2 - a) c`, with candidate `N*N - a`.
-/

@[expose] public section

namespace ConjectureMachines.BrocardPrimes52

open Turing (Dir)
open StateTransition
open Core12 (B0 Run)

/-- The square of an integer at least two is composite. -/
theorem not_prime_sq {N : ℕ} (hN : 2 ≤ N) : ¬ (N * N).Prime := by
  intro hp
  have hdvd : N ∣ N * N := ⟨N, by ring⟩
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h2
  · omega
  · nlinarith

/-- For prime `N`, every proper divisor of `N*N` exceeding one equals `N`. -/
theorem prime_sq_divisor {N D : ℕ} (hN : N.Prime) (hD2 : 2 ≤ D) (hDlt : D < N * N)
    (hDdvd : D ∣ N * N) : D = N := by
  have hdvd' : D ∣ N ^ 2 := by simpa [pow_two] using hDdvd
  rcases (Nat.dvd_prime_pow hN).1 hdvd' with ⟨k, hk, hkD⟩
  interval_cases k
  · simp at hkD
    omega
  · simpa using hkD
  · exfalso
    have hD : D = N * N := by simpa [pow_two] using hkD
    omega

/-- A composite integer at least two has a divisor strictly between one and itself. -/
theorem exists_factor_of_not_prime {N : ℕ} (hN : 2 ≤ N) (h : ¬ N.Prime) :
    ∃ f, 2 ≤ f ∧ f < N ∧ f ∣ N := by
  rw [Nat.prime_def_lt] at h
  have h1 : ¬ ∀ m, m < N → m ∣ N → m = 1 := by
    intro hall
    exact h ⟨hN, hall⟩
  push_neg at h1
  obtain ⟨f, hfM, hfd, hf1⟩ := h1
  have hf0 : f ≠ 0 := by
    intro h0
    subst h0
    have := Nat.eq_zero_of_zero_dvd hfd
    omega
  have hf2 : 2 ≤ f := by
    by_contra hlt
    have : f = 0 ∨ f = 1 := by omega
    rcases this with rfl | rfl <;> contradiction
  exact ⟨f, hf2, hfM, hfd⟩

/-- A prime candidate at a non-square stage advances the countdown by one. -/
theorem stage_prime_step {N a c : ℕ} (hN : 3 ≤ N) (ha1 : 1 ≤ a) (ha : a ≤ 2 * N - 2)
    (hc : 1 ≤ c) (hp : (N * N - a).Prime) :
    Run M (S (N * N - a - 2) a (2 * N - 2 - a) c)
      (S (N * N - (a - 1) - 2) (a - 1) (2 * N - 2 - (a - 1)) (max 1 (c - 1))) := by
  have hNN : 2 * N ≤ N * N := by nlinarith
  have hb : N * N - a - 2 + 2 = N * N - a := by omega
  have hpb : (N * N - a - 2 + 2).Prime := by rwa [hb]
  have hrun := prime_macro (b := N * N - a - 2) (a := a) (d := 2 * N - 2 - a)
    (c := c) hpb ha1 hc
  have hb1 : N * N - a - 2 + 1 = N * N - (a - 1) - 2 := by omega
  have hd1 : 2 * N - 2 - a + 1 = 2 * N - 2 - (a - 1) := by omega
  simpa [hb1, hd1] using hrun

/-- A composite candidate at a non-square stage advances without changing the countdown. -/
theorem stage_composite_step {N a c : ℕ} (hN : 3 ≤ N) (ha1 : 1 ≤ a) (ha : a ≤ 2 * N - 2)
    (hc : 1 ≤ c) (hcomp : ¬ (N * N - a).Prime) :
    Run M (S (N * N - a - 2) a (2 * N - 2 - a) c)
      (S (N * N - (a - 1) - 2) (a - 1) (2 * N - 2 - (a - 1)) c) := by
  have hNN : 2 * N ≤ N * N := by nlinarith
  have hb : N * N - a - 2 + 2 = N * N - a := by omega
  have hcomp' : ¬ (N * N - a - 2 + 2).Prime := by rwa [hb]
  obtain ⟨j, s, hjs, hD2, hDle, hDdvd, hDmax, hcore⟩ :=
    core_composite_data (N * N - a - 2) hcomp' B0 (Rcore a (2 * N - 2 - a) c)
  have hrun : Run M (S (N * N - a - 2) a (2 * N - 2 - a) c)
      (C12 j s a (2 * N - 2 - a) c) :=
    S_to_C12 (j := j) (s := s) (by simpa [S] using hcore)
  have hs : 1 ≤ s := by omega
  have hrun2 : Run M (S (N * N - a - 2) a (2 * N - 2 - a) c)
      (S (N * N - a - 2 + 1) (a - 1) (2 * N - 2 - a + 1) c) := by
    by_cases haeq : a = 1
    · subst haeq
      have h := composite_macro_one (b := N * N - 1 - 2) (d := 2 * N - 2 - 1)
        (c := c) (j := j) (s := s) (by omega) hs (by simpa using hrun)
      simpa using h
    · have ha2 : 2 ≤ a := by omega
      have h := composite_macro (b := N * N - a - 2) (a := a)
        (d := 2 * N - 2 - a) (c := c) (j := j) (s := s) hjs.symm hs ha2 hrun
      simpa using h
  have hb1 : N * N - a - 2 + 1 = N * N - (a - 1) - 2 := by omega
  have hd1 : 2 * N - 2 - a + 1 = 2 * N - 2 - (a - 1) := by omega
  simpa [hb1, hd1] using hrun2

/-- At `a = 0` the candidate is the square `N*N`; a prime root either decrements the
countdown (and resets it to five when it reaches one) or halts. -/
theorem stage_square_prime_continue {N c : ℕ} (hN : 3 ≤ N) (hNp : N.Prime) (hc : c = 1) :
    Run M (S (N * N - 2) 0 (2 * N - 2) c)
      (S (N * N - 1) (2 * N) 0 5) := by
  have hNN : 2 ≤ N * N := by nlinarith
  have hcomp : ¬ (N * N).Prime := not_prime_sq (by omega)
  have hcomp' : ¬ (N * N - 2 + 2).Prime := by
    have hb : N * N - 2 + 2 = N * N := by omega
    rwa [hb]
  obtain ⟨j, s, hjs, hD2, hDle, hDdvd, hDmax, hcore⟩ :=
    core_composite_data (N * N - 2) hcomp' B0 (Rcore 0 (2 * N - 2) c)
  have hrun : Run M (S (N * N - 2) 0 (2 * N - 2) c) (C12 j s 0 (2 * N - 2) c) :=
    S_to_C12 (j := j) (s := s) (by simpa [S] using hcore)
  have hDdvdM : j + 2 ∣ N * N := by
    have hb : N * N - 2 + 2 = N * N := by omega
    rwa [hb] at hDdvd
  have hD : j + 2 = N := by
    apply prime_sq_divisor hNp hD2
    · omega
    · exact hDdvdM
  have hjd : j < 2 * N - 2 := by omega
  have hd1 : 1 ≤ 2 * N - 2 - j - 1 := by omega
  have hb1 : 1 ≤ N * N - 2 := by nlinarith
  subst hc
  have hrun2 := square_prime_continue (b := N * N - 2) (d := 2 * N - 2)
    (j := j) (s := s) hjs.symm hjd hd1 hb1 (by simpa using hrun)
  simpa [show N * N - 2 + 1 = N * N - 1 by omega, show 2 * N - 2 + 2 = 2 * N by omega] using hrun2

/-- At a prime square with countdown at least two, the machine halts. -/
theorem stage_square_prime_halt {N c : ℕ} (hN : 3 ≤ N) (hNp : N.Prime) (hc : 2 ≤ c) :
    ∃ C, Run M (S (N * N - 2) 0 (2 * N - 2) c) C ∧ step M C = none := by
  have hNN : 2 ≤ N * N := by nlinarith
  have hcomp : ¬ (N * N).Prime := not_prime_sq (by omega)
  have hcomp' : ¬ (N * N - 2 + 2).Prime := by
    have hb : N * N - 2 + 2 = N * N := by omega
    rwa [hb]
  obtain ⟨j, s, hjs, hD2, hDle, hDdvd, hDmax, hcore⟩ :=
    core_composite_data (N * N - 2) hcomp' B0 (Rcore 0 (2 * N - 2) c)
  have hrun : Run M (S (N * N - 2) 0 (2 * N - 2) c) (C12 j s 0 (2 * N - 2) c) :=
    S_to_C12 (j := j) (s := s) (by simpa [S] using hcore)
  have hDdvdM : j + 2 ∣ N * N := by
    have hb : N * N - 2 + 2 = N * N := by omega
    rwa [hb] at hDdvd
  have hD : j + 2 = N := by
    apply prime_sq_divisor hNp hD2
    · omega
    · exact hDdvdM
  have hjd : j < 2 * N - 2 := by omega
  have hd1 : 1 ≤ 2 * N - 2 - j - 1 := by omega
  have hb1 : 1 ≤ N * N - 2 := by nlinarith
  obtain ⟨C, hC, hhalt⟩ :=
    square_prime_halt (b := N * N - 2) (d := 2 * N - 2) (c := c)
      (j := j) (s := s) hjs.symm hjd hd1 hc (by simpa using hrun)
  exact ⟨C, hC, hhalt⟩

/-- At a composite square the next root stage is reached with the countdown unchanged. -/
theorem stage_square_composite {N c : ℕ} (hN : 3 ≤ N) (hNc : ¬ N.Prime) (hc : 1 ≤ c) :
    Run M (S (N * N - 2) 0 (2 * N - 2) c)
      (S (N * N - 1) (2 * N) 0 c) := by
  have hNN : 2 ≤ N * N := by nlinarith
  have hcomp : ¬ (N * N).Prime := not_prime_sq (by omega)
  have hcomp' : ¬ (N * N - 2 + 2).Prime := by
    have hb : N * N - 2 + 2 = N * N := by omega
    rwa [hb]
  obtain ⟨j, s, hjs, hD2, hDle, hDdvd, hDmax, hcore⟩ :=
    core_composite_data (N * N - 2) hcomp' B0 (Rcore 0 (2 * N - 2) c)
  have hrun : Run M (S (N * N - 2) 0 (2 * N - 2) c) (C12 j s 0 (2 * N - 2) c) :=
    S_to_C12 (j := j) (s := s) (by simpa [S] using hcore)
  obtain ⟨f, hf2, hfN, hfd⟩ := exists_factor_of_not_prime (by omega) hNc
  have hDge : 2 * N ≤ j + 2 := by
    by_contra hlt
    have hMf_dvd : N * f ∣ N * N := by
      rcases hfd with ⟨g, rfl⟩
      exact ⟨g, by ring⟩
    have hMf_lt : N * f < N * N := by nlinarith
    have hMf_le : N * f ≤ N * N - 2 + 1 := by omega
    have hMf_ge : 2 * N ≤ N * f := by nlinarith
    have hMf_dvd' : N * f ∣ N * N - 2 + 2 := by
      have hb : N * N - 2 + 2 = N * N := by omega
      rwa [hb]
    exact hDmax (N * f) (by omega) hMf_le hMf_dvd'
  have hjd : 2 * N - 2 ≤ j := by omega
  have hd : 1 ≤ 2 * N - 2 := by omega
  have hb1 : 1 ≤ N * N - 2 := by nlinarith
  have hrun2 := square_composite_macro (b := N * N - 2) (d := 2 * N - 2)
    (c := c) (j := j) (s := s) hjs.symm hjd hd hc (by simpa using hrun)
  simpa [show N * N - 2 + 1 = N * N - 1 by omega, show 2 * N - 2 + 2 = 2 * N by omega] using hrun2

end ConjectureMachines.BrocardPrimes52
