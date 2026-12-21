/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Fermat21
public import Cryptids.Propositions
public import Mathlib.Tactic

/-!
# Semantics of `fermat_21`

Connects `ConjectureMachines.Fermat21.halts_fermat21_iff` (`Cryptids/Fermat21.lean`) to
`Nat.Prime` and `FermatConjecture` (`Cryptids/Propositions.lean`):
* `halts_fermat21_iff_exists_fermat_prime` (constructive, `propext` and `Quot.sound` only):
  `Halts fermat21 ↔ ∃ n : ℕ, 5 ≤ n ∧ (2 ^ 2 ^ n + 1).Prime`.
* `halts_fermat21_iff_not_fermat`:
  `Halts fermat21 ↔ ¬ FermatConjecture`.
-/

@[expose] public section

namespace ConjectureMachines.Fermat21

private theorem two_pow_lt_two_pow {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction h with
  | refl =>
    rw [Nat.pow_succ]
    have hp : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  | step _ ih =>
    rw [Nat.pow_succ]
    omega

private theorem odd_add_one_dvd_pow_add_one {x : ℕ} (hx : 1 ≤ x) :
    ∀ j : ℕ, x + 1 ∣ x ^ (2 * j + 1) + 1 := by
  intro j; induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    have hdiff : (x + 1) * (x - 1) + 1 = x * x := by
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have heq : x ^ (2 * (j + 1) + 1) + 1 + (x + 1) * (x - 1) =
        x * x * (x ^ (2 * j + 1) + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, Nat.pow_add, Nat.pow_two,
        Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 1 ((x + 1) * (x - 1)), hdiff,
        Nat.mul_comm (x ^ (2 * j + 1)) (x * x)]
    have hrhs : x + 1 ∣ x * x * (x ^ (2 * j + 1) + 1) := dvd_mul_of_dvd_right ih _
    rw [← heq] at hrhs
    exact (Nat.dvd_add_left ⟨x - 1, rfl⟩).mp hrhs

/-- If `2 ^ k + 1` is prime (with `k ≥ 1`), then `k` is a power of 2. -/
private theorem exp_eq_two_pow_of_prime {k : ℕ} (hk : 1 ≤ k) (hp : (2 ^ k + 1).Prime) :
    ∃ t : ℕ, k = 2 ^ t := by
  obtain ⟨t, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd_c k hk
  cases Nat.decEq m 1 with
  | isTrue hm1 => exact ⟨t, by simp [hm1]⟩
  | isFalse hm1 =>
    exfalso
    rcases hm_odd with ⟨j, rfl⟩
    have hm3 : 3 ≤ 2 * j + 1 := by omega
    have ha_pos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hx_ge1 : 1 ≤ 2 ^ 2 ^ t := Nat.one_le_two_pow
    have hdvd : 2 ^ 2 ^ t + 1 ∣ (2 ^ 2 ^ t) ^ (2 * j + 1) + 1 :=
      odd_add_one_dvd_pow_add_one hx_ge1 j
    rw [← pow_mul] at hdvd
    have hlo : 1 < 2 ^ 2 ^ t + 1 := by omega
    have hhi : 2 ^ 2 ^ t + 1 < 2 ^ (2 ^ t * (2 * j + 1)) + 1 := by
      have hmul : 2 ^ t < 2 ^ t * (2 * j + 1) := calc
        2 ^ t = 2 ^ t * 1 := (mul_one _).symm
        _ < 2 ^ t * (2 * j + 1) := Nat.mul_lt_mul_of_pos_left (by omega) ha_pos
      have hpow : 2 ^ 2 ^ t < 2 ^ (2 ^ t * (2 * j + 1)) := two_pow_lt_two_pow hmul
      omega
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

/-- An even `n ≥ 4` satisfies `FermatCandidate n` iff `n = 2 ^ (2 ^ t)` for some `t ≥ 1` with
`2 ^ (2 ^ t) + 1` prime. -/
private theorem fermatCandidate_iff (n : ℕ) (hn : 4 ≤ n) :
    FermatCandidate n ↔ ∃ t : ℕ, 1 ≤ t ∧ n = 2 ^ 2 ^ t ∧ (2 ^ 2 ^ t + 1).Prime := by
  constructor
  · rintro ⟨_, heven, hno_n, hno_n1⟩
    obtain ⟨k, m, hm_odd, hkm⟩ := exists_eq_two_pow_mul_odd_c n (by omega)
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero =>
        rw [Nat.pow_zero, one_mul] at hkm; rw [hkm] at heven
        rcases heven with ⟨q, hq⟩; rcases hm_odd with ⟨j, hj⟩; omega
      | succ k' => omega
    have hm1 : m = 1 := by
      cases Nat.decEq m 1 with
      | isTrue h => exact h
      | isFalse hne =>
        exfalso
        have hm3 : 3 ≤ m := by rcases hm_odd with ⟨j, rfl⟩; omega
        have hlt : m < n := by
          rw [hkm]
          have h2 : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
          exact calc m = 1 * m := (one_mul m).symm
            _ < 2 ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        exact hno_n m hm3 hm_odd hlt ⟨2 ^ k, by rw [hkm, mul_comm]⟩
    have hnk : n = 2 ^ k := by rw [hkm, hm1, mul_one]
    have hprime : (2 ^ k + 1).Prime := by
      rw [← hnk, Nat.prime_def_lt']
      refine ⟨by omega, ?_⟩
      intro d hd2 hdlt hdvd
      have hd_odd : Odd d := by
        rcases heven with ⟨q, hq⟩
        refine ⟨d / 2, ?_⟩
        cases Nat.mod_two_eq_zero_or_one d with
        | inl he =>
          rcases hdvd with ⟨s, hs⟩
          have hd2' : d = 2 * (d / 2) := by omega
          have : 2 * q + 1 = 2 * ((d / 2) * s) := by
            calc 2 * q + 1 = n + 1 := by omega
              _ = d * s := hs
              _ = 2 * (d / 2) * s := by conv_lhs => rw [hd2']
              _ = 2 * ((d / 2) * s) := Nat.mul_assoc 2 (d / 2) s
          omega
        | inr ho => omega
      have hd3 : 3 ≤ d := by rcases hd_odd with ⟨j, rfl⟩; omega
      have hd_lt_n : d < n := by
        cases Nat.lt_or_ge d n with
        | inl h => exact h
        | inr hge =>
          exfalso
          have : d = n := by omega
          subst this
          have h1 : d ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hdvd
          have hle := Nat.le_of_dvd (by omega) h1
          omega
      exact hno_n1 d hd3 hd_odd hd_lt_n hdvd
    obtain ⟨t, rfl⟩ := exp_eq_two_pow_of_prime hk_pos hprime
    have ht1 : 1 ≤ t := by
      cases t with
      | zero => rw [show 2 ^ 2 ^ 0 = 2 from rfl] at hnk; omega
      | succ t' => omega
    exact ⟨t, ht1, hnk, hprime⟩
  · rintro ⟨t, ht1, rfl, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht1
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ 2 ^ t := Nat.pow_le_pow_right (by omega) this
    · exact even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos t)))
    · exact fun d hd3 hd_odd _ => no_odd_dvd_two_pow (2 ^ t) d hd3 hd_odd
    · intro d hd3 _ hdlt hdvd
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

/-- The 21-state Fermat machine (`fermat_21`) halts on the blank tape if and only if there exists
a Fermat prime `F_n = 2 ^ (2 ^ n) + 1` with `n ≥ 5` (constructive, zero `Classical.choice`). -/
theorem halts_fermat21_iff_exists_fermat_prime :
    ConjectureMachines.Halts fermat21 ↔ ∃ n : ℕ, 5 ≤ n ∧ (2 ^ 2 ^ n + 1).Prime := by
  rw [halts_fermat21_iff]
  constructor
  · rintro ⟨m, hm, hcand⟩
    obtain ⟨t, _, rfl, hp⟩ := (fermatCandidate_iff m (by omega)).mp hcand
    have ht5 : 5 ≤ t := by
      cases Nat.lt_or_ge t 5 with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have hle : 2 ^ 2 ^ t ≤ 2 ^ 2 ^ 4 :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
        have h16 : 2 ^ 2 ^ 4 = 65536 := rfl
        omega
    exact ⟨t, ht5, hp⟩
  · rintro ⟨t, ht5, hp⟩
    have hgt : 65536 < 2 ^ 2 ^ t := by
      have h1 : 2 ^ 4 < 2 ^ t := two_pow_lt_two_pow (by omega)
      have h2 : 2 ^ 2 ^ 4 < 2 ^ 2 ^ t := two_pow_lt_two_pow h1
      have h16 : 2 ^ 2 ^ 4 = 65536 := rfl
      omega
    exact ⟨2 ^ 2 ^ t, hgt, (fermatCandidate_iff _ (by omega)).mpr ⟨t, by omega, rfl, hp⟩⟩

/-- The 21-state Fermat machine (`fermat_21`) halts on the blank tape if and only if the Fermat
prime conjecture is false. -/
theorem halts_fermat21_iff_not_fermat :
    ConjectureMachines.Halts fermat21 ↔ ¬ FermatConjecture := by
  rw [halts_fermat21_iff_exists_fermat_prime]
  constructor
  · rintro ⟨n, hn, hp⟩ hconj
    exact hconj n hn hp
  · intro hnot
    by_contra hnone
    apply hnot
    intro n hn hp
    exact hnone ⟨n, hn, hp⟩

end ConjectureMachines.Fermat21
