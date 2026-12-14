/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.SolutionPart0

/-!
# Holdout `797:#626 / 608:#472` (`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`): `SolutionPart2`

Canonical frame hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`,
`NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`),
bilateral `GuardedCoalescedWord`, and global `evalCfg626_inj`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA

/-! ### Proper-Power Exclusion (`NoAdjNonPrimRawNonComm`) -/

private theorem len_list_pow {α : Type*} (w : List α) :
    ∀ n : ℕ, (w ^ n).length = n * w.length
  | 0 => by simp [list_pow_zero]
  | n + 1 => by
      rw [list_pow_succ, List.length_append, len_list_pow w n, Nat.succ_mul]
      omega

private lemma not_pp_of_shift {w : List (Fin 2)}
    (h : ∀ p : ℕ, 1 ≤ p → 2 * p ≤ w.length → p ∣ w.length →
      w.drop p ++ w.take p = w → False) :
    gsIsProperPower w = true → False := by
  intro hp
  unfold gsIsProperPower at hp
  dsimp only at hp
  split at hp
  · exact Bool.false_ne_true hp
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hp
    rcases hp with ⟨i, hi, hmod, hrot⟩
    have hdvd : (i + 1) ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      match k with
      | 0 => rw [Nat.mul_zero] at hk; omega
      | 1 => rw [Nat.mul_one] at hk; omega
      | _ + 2 => omega
    have h2p : 2 * (i + 1) ≤ w.length := by
      rw [hk]
      calc 2 * (i + 1) = (i + 1) * 2 := Nat.mul_comm 2 (i + 1)
        _ ≤ (i + 1) * k := Nat.mul_le_mul_left (i + 1) hk2
    exact h (i + 1) (by omega) h2p ⟨k, hk⟩ hrot

private lemma rot_shift {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : p + i < w.length) :
    w[p + i]? = w[i]? := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop] at hq
  exact hq

private lemma getElem?_pow0 (a i : ℕ) (hi : i < a) :
    (([0] : List (Fin 2)) ^ a)[i]? = some (0 : Fin 2) := by
  induction a generalizing i with
  | zero => omega
  | succ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

private lemma getElem?_pow1 (a i : ℕ) (hi : i < a) :
    (([1] : List (Fin 2)) ^ a)[i]? = some (1 : Fin 2) := by
  induction a generalizing i with
  | zero => omega
  | succ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

private lemma getElem?_pow01 (a i : ℕ) (hi : i < 2 * a) :
    (([0, 1] : List (Fin 2)) ^ a)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i' + 2 =>
          change (([0, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 2) % 2 = i' % 2 by omega]

private lemma getElem?_pow10 (a i : ℕ) (hi : i < 2 * a) :
    (([1, 0] : List (Fin 2)) ^ a)[i]? = some (if i % 2 = 0 then (1 : Fin 2) else 0) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i' + 2 =>
          change (([1, 0] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 2) % 2 = i' % 2 by omega]

private lemma len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [len_list_pow]; change a * 1 = a; omega

private lemma len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [len_list_pow]; change a * 1 = a; omega

private lemma len_pow01 (a : ℕ) : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [len_list_pow]; change a * 2 = 2 * a; omega

private lemma len_pow10 (a : ℕ) : (([1, 0] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [len_list_pow]; change a * 2 = 2 * a; omega

private lemma not_pp_1_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, len_pow1, len_pow0]
  by_cases hpa : p ≤ a
  · have h := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega,
      List.getElem?_append_right (by rw [len_pow1]),
      List.getElem?_append_left (by rw [len_pow1]; omega),
      len_pow1, getElem?_pow1 a (a - p) (by omega),
      getElem?_pow0 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [len_pow1]; omega),
      List.getElem?_append_left (by rw [len_pow1]; omega),
      len_pow1, getElem?_pow1 a 0 (by omega),
      getElem?_pow0 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

private lemma not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b
    rw [List.length_append, len_pow1, len_pow01]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 2 * b →
      w[j]? = some (if (j - a) % 2 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow01 b (j - a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [show 1 + a = a + 1 by omega,
      hwR (a + 1) (by omega) (by omega), hwR a (by omega) (by omega),
      if_neg (by omega : (a + 1 - a) % 2 ≠ 0), if_pos (by omega : (a - a) % 2 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwR (p + 1) (by omega) (by omega), hwR 1 (by omega) (by omega),
        if_pos (by omega : (1 - 1) % 2 = 0)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 1 - 1) % 2 = 0 := by
          by_cases hc : (p + 1 - 1) % 2 = 0
          · exact hc
          · rw [if_neg hc] at hs; exact absurd hs (by decide)
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 1 + 2 * b = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpb : p ≤ 2 * b - 1
      · have hs1 := rot_shift hrot (i := a - 2) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        rw [hwR (p + (a - 2)) (by omega) (by omega), hwL (a - 2) (by omega)] at hs1
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs2
        have hmod : (p + (a - 2) - a) % 2 = 0 ∨ (p + (a - 1) - a) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
        rw [show p + (a - p) = a by omega,
          hwR a (by omega) (by omega), if_pos (by omega : (a - a) % 2 = 0),
          hwL (a - p) (by omega)] at hs
        exact absurd hs (by decide)

private lemma not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, len_pow01, len_pow1]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow01]; exact hj)]
    exact getElem?_pow01 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow01]; exact hj1), len_pow01]
    exact getElem?_pow1 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs
      have hp2 : p % 2 = 0 := by
        by_cases hc : p % 2 = 0
        · exact hc
        · rw [if_neg hc] at hs; exact absurd hs (by decide)
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 2 * a + 1 = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpa : p ≤ 2 * a
      · have hs1 := rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (2 * a - p) = 2 * a by omega,
          hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega)] at hs1
        rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
          hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega)] at hs2
        have hmod : (2 * a - p) % 2 = 0 ∨ (2 * a + 1 - p) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs
        exact absurd hs (by decide)

private lemma not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, len_pow01, len_pow0]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow01]; exact hj)]
    exact getElem?_pow01 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (0 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow01]; exact hj1), len_pow01]
    exact getElem?_pow0 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwL (p + 1) (by omega), hwL 1 (by omega)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 1) % 2 ≠ 0 := by
          by_cases hc : (p + 1) % 2 = 0
          · rw [if_pos hc] at hs; exact absurd hs (by decide)
          · exact hc
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 2 * a + 1 = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpa : p ≤ 2 * a
      · have hs1 := rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (2 * a - p) = 2 * a by omega,
          hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega)] at hs1
        rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
          hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega)] at hs2
        have hmod : (2 * a - p) % 2 ≠ 0 ∨ (2 * a + 1 - p) % 2 ≠ 0 := by omega
        rcases hmod with hm | hm
        · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
        exact absurd hs (by decide)

private lemma not_pp_0_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by
    change ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b
    rw [List.length_append, len_pow0, len_pow01]
  have hwL : ∀ j, j < a → w[j]? = some (0 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow0]; exact hj)]; exact getElem?_pow0 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 2 * b →
      w[j]? = some (if (j - a) % 2 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow0]; exact hj1), len_pow0]
    exact getElem?_pow01 b (j - a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [show 1 + a = a + 1 by omega,
      hwR (a + 1) (by omega) (by omega), hwR a (by omega) (by omega),
      if_neg (by omega : (a + 1 - a) % 2 ≠ 0), if_pos (by omega : (a - a) % 2 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 2) (by rw [hlen]; omega)
      rw [hwR (p + 2) (by omega) (by omega), hwR 2 (by omega) (by omega),
        if_neg (by omega : (2 - 1) % 2 ≠ 0)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 2 - 1) % 2 ≠ 0 := by
          by_cases hc : (p + 2 - 1) % 2 = 0
          · rw [if_pos hc] at hs; exact absurd hs (by decide)
          · exact hc
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 1 + 2 * b = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpb : p ≤ 2 * b - 1
      · have hs1 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := a) (by rw [hlen]; omega)
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs1
        rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
          if_pos (by omega : (a - a) % 2 = 0)] at hs2
        have hmod : (p + (a - 1) - a) % 2 ≠ 0 ∨ (p + a - a) % 2 ≠ 0 := by omega
        rcases hmod with hm | hm
        · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (a + 1 - p) = a + 1 by omega,
          hwR (a + 1) (by omega) (by omega),
          if_neg (by omega : (a + 1 - a) % 2 ≠ 0),
          hwL (a + 1 - p) (by omega)] at hs
        exact absurd hs (by decide)

private lemma not_pp_1_10 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)).length = a + 2 * b
    rw [List.length_append, len_pow1, len_pow10]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 2 * b →
      w[j]? = some (if (j - a) % 2 = 0 then (1 : Fin 2) else 0) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow10 b (j - a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [show 1 + a = a + 1 by omega,
      hwR (a + 1) (by omega) (by omega), hwR a (by omega) (by omega),
      if_neg (by omega : (a + 1 - a) % 2 ≠ 0), if_pos (by omega : (a - a) % 2 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 2) (by rw [hlen]; omega)
      rw [hwR (p + 2) (by omega) (by omega), hwR 2 (by omega) (by omega),
        if_neg (by omega : (2 - 1) % 2 ≠ 0)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 2 - 1) % 2 ≠ 0 := by
          by_cases hc : (p + 2 - 1) % 2 = 0
          · rw [if_pos hc] at hs; exact absurd hs (by decide)
          · exact hc
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 1 + 2 * b = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpb : p ≤ 2 * b - 1
      · have hs1 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := a) (by rw [hlen]; omega)
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs1
        rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
          if_pos (by omega : (a - a) % 2 = 0)] at hs2
        have hmod : (p + (a - 1) - a) % 2 ≠ 0 ∨ (p + a - a) % 2 ≠ 0 := by omega
        rcases hmod with hm | hm
        · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (a + 1 - p) = a + 1 by omega,
          hwR (a + 1) (by omega) (by omega),
          if_neg (by omega : (a + 1 - a) % 2 ≠ 0),
          hwL (a + 1 - p) (by omega)] at hs
        exact absurd hs (by decide)

private lemma not_pp_10_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, len_pow10, len_pow1]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (1 : Fin 2) else 0) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow10]; exact hj)]
    exact getElem?_pow10 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow10]; exact hj1), len_pow10]
    exact getElem?_pow1 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwL (p + 1) (by omega), hwL 1 (by omega)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 1) % 2 ≠ 0 := by
          by_cases hc : (p + 1) % 2 = 0
          · rw [if_pos hc] at hs; exact absurd hs (by decide)
          · exact hc
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 2 * a + 1 = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpa : p ≤ 2 * a
      · have hs1 := rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (2 * a - p) = 2 * a by omega,
          hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega)] at hs1
        rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
          hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega)] at hs2
        have hmod : (2 * a - p) % 2 ≠ 0 ∨ (2 * a + 1 - p) % 2 ≠ 0 := by omega
        rcases hmod with hm | hm
        · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
        exact absurd hs (by decide)

/-! ### Canonical Hygiene (`valid_frames`) -/

private theorem no3_L : ∀ L : List (TokL × ℕ), No3DistinctNonPrimGe2 specL L
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      rintro ⟨h1, h2, h3, h12, h23, h13, _⟩
      cases t₁ <;> cases t₂ <;> simp [specL] at h1 h2 h12

private theorem no3_R : ∀ R : List (TokR × ℕ), No3DistinctNonPrimGe2 specR R
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      rintro ⟨h1, h2, h3, h12, h23, h13, _⟩
      cases t₁ <;> cases t₂ <;> simp [specR] at h1 h2 h12

theorem validL_frames_live : ∀ L : List (TokL × ℕ), validL L = true →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
    NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧
    GuardedAnchoredFrames specL L
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(.w10, _)], _ => ⟨by simp [GuardedMergedFrames, specL], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | [(.o1, _)], h => by simp [validL] at h
  | (.o1, d₁) :: (.w10, d₂) :: rest, h => by
      have ih := validL_frames_live ((.w10, d₂) :: rest) h
      refine ⟨⟨by simp [specL], by simp [specL], ih.1⟩,
        ⟨by simp [specL], ih.2.1⟩,
        ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_1_10 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specL, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_L _, ih.2.2.2.2.2⟩
      cases rest with
      | nil => trivial
      | cons z zs =>
          refine ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.w10, d₁) :: (.o1, d₂) :: rest, h => by
      have ih := validL_frames_live ((.o1, d₂) :: rest) h
      refine ⟨⟨by simp [specL], by simp [specL], ih.1⟩,
        ⟨by simp [specL], ih.2.1⟩,
        ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_10_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specL, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_L _, ih.2.2.2.2.2⟩
      cases rest with
      | nil => trivial
      | cons z zs =>
          refine ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.o1, _) :: (.o1, _) :: _, h => by simp [validL] at h
  | (.w10, _) :: (.w10, _) :: _, h => by simp [validL] at h

theorem validR_frames_live : ∀ R : List (TokR × ℕ), validR R = true →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
    NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧
    GuardedAnchoredFrames specR R
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(.t0, _)], h => by simp [validR] at h
  | [(.t1, _)], _ => ⟨by simp [GuardedMergedFrames, specR], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | [(.t01, _)], _ => ⟨by simp [GuardedMergedFrames, specR], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | (.t0, d₁) :: (.t01, d₂) :: rest, h => by
      have ih := validR_frames_live ((.t01, d₂) :: rest) h
      refine ⟨⟨by simp [specR], by simp [specR], ih.1⟩, ⟨by simp [specR], ih.2.1⟩, ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_0_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specR, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_R _, ih.2.2.2.2.2⟩
      cases rest with | nil => trivial | cons _ _ => exact ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.t1, d₁) :: (.t0, d₂) :: rest, h => by
      have ih := validR_frames_live ((.t0, d₂) :: rest) h
      refine ⟨⟨by simp [specR], by simp [specR], ih.1⟩, ⟨by simp [specR], ih.2.1⟩, ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specR, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_R _, ih.2.2.2.2.2⟩
      cases rest with | nil => trivial | cons _ _ => exact ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.t1, d₁) :: (.t01, d₂) :: rest, h => by
      have ih := validR_frames_live ((.t01, d₂) :: rest) h
      refine ⟨⟨by simp [specR], by simp [specR], ih.1⟩, ⟨by simp [specR], ih.2.1⟩, ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specR, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_R _, ih.2.2.2.2.2⟩
      cases rest with | nil => trivial | cons _ _ => exact ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.t01, d₁) :: (.t1, d₂) :: rest, h => by
      have ih := validR_frames_live ((.t1, d₂) :: rest) h
      refine ⟨⟨by simp [specR], by simp [specR], ih.1⟩, ⟨by simp [specR], ih.2.1⟩, ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specR, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_R _, ih.2.2.2.2.2⟩
      cases rest with | nil => trivial | cons _ _ => exact ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.t01, d₁) :: (.t0, d₂) :: rest, h => by
      have ih := validR_frames_live ((.t0, d₂) :: rest) h
      refine ⟨⟨by simp [specR], by simp [specR], ih.1⟩, ⟨by simp [specR], ih.2.1⟩, ?_,
        ⟨fun ⟨_, hp⟩ => not_pp_01_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega)
          (by simpa [specR, Nat.one_mul] using hp), ih.2.2.2.1⟩,
        no3_R _, ih.2.2.2.2.2⟩
      cases rest with | nil => trivial | cons _ _ => exact ⟨fun ⟨hc, _⟩ => absurd hc (by simp [specL, specR]), ih.2.2.1⟩
  | (.t0, _) :: (.t0, _) :: _, h => by simp [validR] at h
  | (.t0, _) :: (.t1, _) :: _, h => by simp [validR] at h
  | (.t1, _) :: (.t1, _) :: _, h => by simp [validR] at h
  | (.t01, _) :: (.t01, _) :: _, h => by simp [validR] at h

/-! ### Bilateral `GuardedCoalescedWord` (`L` with `.w10 = [1, 0]` AND `R` with `.t01 = [0, 1]`) -/

private theorem mem_repeat_singleton {α : Type*} {a x : α} :
    ∀ {m : ℕ}, x ∈ ([a] : List α) ^ m → x = a
  | 0, h => by cases h
  | m + 1, h => by
      rw [list_pow_succ, List.mem_append] at h
      rcases h with h1 | hm
      · simp at h1; exact h1
      · exact mem_repeat_singleton hm

private theorem all_ones_takeNonTwL :
    ∀ (xs : List (TokL × ℕ)) (fuel : ℕ) (x : Fin 2),
      x ∈ takeNonTwPrefix specL .w10 xs fuel → x = 1 := by
  intro xs
  induction xs with
  | nil => intro fuel x hx; cases fuel <;> simp [takeNonTwPrefix] at hx
  | cons f rest ih =>
      intro fuel x hx
      cases fuel with
      | zero => simp [takeNonTwPrefix] at hx
      | succ fl =>
          rcases f with ⟨t, d⟩
          cases t with
          | w10 => simp [takeNonTwPrefix] at hx
          | o1 =>
              have hne : specL.word .o1 ≠ specL.word .w10 := by decide
              simp only [takeNonTwPrefix, hne, ne_eq, not_false_eq_true, ↓reduceIte,
                List.mem_append] at hx
              rcases hx with hchunk | hrest
              · have hm := List.mem_of_mem_take hchunk
                simp only [specL, Nat.one_mul] at hm
                exact mem_repeat_singleton hm
              · exact ih _ x hrest

theorem validL_coalesced_live (L : List (TokL × ℕ)) :
    GuardedCoalescedWord specL .w10 L := by
  induction L with
  | nil => trivial
  | cons f rest ih =>
      refine ⟨?_, ih⟩
      intro ⟨l, r, hEq⟩
      have h0mem : (0 : Fin 2) ∈ (specL.word .w10) ^ 2 := by decide
      have hmem : (0 : Fin 2) ∈ takeNonTwPrefix specL .w10 (f :: rest)
          (3 * (specL.word .w10).length) := by
        rw [← hEq]; simp [h0mem]
      exact absurd (all_ones_takeNonTwL (f :: rest) _ 0 hmem) (by decide)

private theorem no_01_in_zeros {a : List (Fin 2)} (h0 : ∀ x ∈ a, x = 0) :
    ¬ (([0, 1] : List (Fin 2)) <:+: a) := by
  rintro ⟨l, r, heq⟩
  have hmem : (1 : Fin 2) ∈ a := by rw [← heq]; simp
  exact absurd (h0 1 hmem) (by decide)

private theorem no_01_in_ones_append_zeros {a b : List (Fin 2)}
    (h1 : ∀ x ∈ a, x = 1) (h0 : ∀ x ∈ b, x = 0) :
    ¬ (([0, 1] : List (Fin 2)) <:+: (a ++ b)) := by
  rintro ⟨l, r, heq⟩
  by_cases hlen : l.length < a.length
  · have hget := congrArg (fun xs => xs[l.length]?) heq
    rw [List.getElem?_append_left hlen] at hget
    have hl : (l ++ [0, 1] ++ r)[l.length]? = some (0 : Fin 2) := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [hl] at hget
    have hmem : (0 : Fin 2) ∈ a := List.mem_of_getElem? hget.symm
    exact absurd (h1 0 hmem) (by decide)
  · have hge : a.length ≤ l.length := Nat.le_of_not_lt hlen
    have hget := congrArg (fun xs => xs[l.length + 1]?) heq
    have hge1 : a.length ≤ l.length + 1 := by omega
    rw [List.getElem?_append_right hge1] at hget
    have hr : (l ++ [0, 1] ++ r)[l.length + 1]? = some (1 : Fin 2) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp [show l.length + 1 - l.length = 1 by omega]
    rw [hr] at hget
    have hmem : (1 : Fin 2) ∈ b := List.mem_of_getElem? hget.symm
    exact absurd (h0 1 hmem) (by decide)

private theorem validR_take_zero_of_t01 (d : ℕ) (xs : List (TokR × ℕ)) (fl : ℕ) :
    takeNonTwPrefix specR .t01 ((.t01, d) :: xs) fl = [] := by
  cases fl with
  | zero => rfl
  | succ _ => simp [takeNonTwPrefix]

private theorem validR_coalesced_head (R : List (TokR × ℕ)) (h : validR R = true) :
    match R with
    | [] => True
    | f :: rest =>
        ¬ (((specR.word .t01) ^ 2) <:+:
          takeNonTwPrefix specR .t01 (f :: rest) (3 * (specR.word .t01).length)) := by
  cases R with
  | nil => trivial
  | cons f rest =>
      rcases f with ⟨t, d⟩
      change ¬ (([0, 1, 0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specR .t01 ((t, d) :: rest) 6)
      intro ⟨l, r, heq⟩
      have h01 : ([0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specR .t01 ((t, d) :: rest) 6 :=
        ⟨l, [0, 1] ++ r, by simpa [List.append_assoc] using heq⟩
      cases t with
      | t01 =>
          rw [validR_take_zero_of_t01] at heq
          have hl := congrArg List.length heq; simp at hl
      | t0 =>
          cases rest with
          | nil => simp [validR] at h
          | cons x xs =>
              rcases x with ⟨t2, d2⟩
              cases t2 with
              | t0 => simp [validR] at h
              | t1 => simp [validR] at h
              | t01 =>
                  have hne0 : specR.word .t0 ≠ specR.word .t01 := by decide
                  have hall0 : ∀ z ∈ takeNonTwPrefix specR .t01 ((.t0, d) :: (.t01, d2) :: xs) 6, z = 0 := by
                    intro z hz
                    simp only [takeNonTwPrefix, hne0, ne_eq, not_false_eq_true, ↓reduceIte,
                      validR_take_zero_of_t01, List.append_nil] at hz
                    have hm := List.mem_of_mem_take hz
                    simp only [specR, Nat.one_mul] at hm
                    exact mem_repeat_singleton hm
                  exact no_01_in_zeros hall0 h01
      | t1 =>
          have hne1 : specR.word .t1 ≠ specR.word .t01 := by decide
          cases rest with
          | nil =>
              have h1 : ∀ z ∈ takeNonTwPrefix specR .t01 [(.t1, d)] 6, z = 1 := by
                intro z hz
                simp only [takeNonTwPrefix, hne1, ne_eq, not_false_eq_true, ↓reduceIte,
                  List.mem_append] at hz
                rcases hz with hc | hr
                · have hm := List.mem_of_mem_take hc
                  simp only [specR, Nat.one_mul] at hm
                  exact mem_repeat_singleton hm
                · generalize 6 - (((specR.word .t1) ^ (specR.stride .t1 * d + specR.offset .t1)).take 6).length = fl at hr
                  cases fl <;> simp [takeNonTwPrefix] at hr
              exact @no_01_in_ones_append_zeros _ [] h1 (fun _ hx => by cases hx) (by simpa using h01)
          | cons x xs =>
              rcases x with ⟨t2, d2⟩
              cases t2 with
              | t1 => simp [validR] at h
              | t01 =>
                  have h1 : ∀ z ∈ takeNonTwPrefix specR .t01 ((.t1, d) :: (.t01, d2) :: xs) 6, z = 1 := by
                    intro z hz
                    simp only [takeNonTwPrefix, hne1, ne_eq, not_false_eq_true, ↓reduceIte,
                      validR_take_zero_of_t01, List.append_nil] at hz
                    have hm := List.mem_of_mem_take hz
                    simp only [specR, Nat.one_mul] at hm
                    exact mem_repeat_singleton hm
                  exact @no_01_in_ones_append_zeros _ [] h1 (fun _ hx => by cases hx) (by simpa using h01)
              | t0 =>
                  cases xs with
                  | nil => simp [validR] at h
                  | cons y ys =>
                      rcases y with ⟨t3, d3⟩
                      cases t3 with
                      | t0 => simp [validR] at h
                      | t1 => simp [validR] at h
                      | t01 =>
                          have hne0 : specR.word .t0 ≠ specR.word .t01 := by decide
                          simp only [takeNonTwPrefix, hne1, ne_eq, not_false_eq_true, ↓reduceIte] at h01
                          have h1 : ∀ z ∈ ((specR.word .t1) ^ (specR.stride .t1 * d + specR.offset .t1)).take 6, z = 1 := by
                            intro z hz
                            have hm := List.mem_of_mem_take hz
                            simp only [specR, Nat.one_mul] at hm
                            exact mem_repeat_singleton hm
                          have h0 : ∀ z ∈ takeNonTwPrefix specR .t01 ((.t0, d2) :: (.t01, d3) :: ys)
                              (6 - (((specR.word .t1) ^ (specR.stride .t1 * d + specR.offset .t1)).take 6).length), z = 0 := by
                            intro z hz
                            generalize 6 - (((specR.word .t1) ^ (specR.stride .t1 * d + specR.offset .t1)).take 6).length = fl at hz
                            cases fl with
                            | zero => simp [takeNonTwPrefix] at hz
                            | succ fl' =>
                                simp only [takeNonTwPrefix, hne0, ne_eq, not_false_eq_true,
                                  ↓reduceIte, validR_take_zero_of_t01, List.append_nil] at hz
                                have hm := List.mem_of_mem_take hz
                                simp only [specR, Nat.one_mul] at hm
                                exact mem_repeat_singleton hm
                          exact no_01_in_ones_append_zeros h1 h0 h01

theorem validR_coalesced_live (R : List (TokR × ℕ)) (h : validR R = true) :
    GuardedCoalescedWord specR .t01 R := by
  induction R with
  | nil => trivial
  | cons f rest ih =>
      have hhead := validR_coalesced_head (f :: rest) h
      have htail : validR rest = true := validR_tail h
      exact ⟨hhead, ih htail⟩

/-! ### Global Injectivity of `encGuardedHalf specL`, `encGuardedHalf specR`, `evalCfg204`, `evalCfg626` -/

private theorem cons_inj_lb {Γ : Type*} [Inhabited Γ] {a b : Γ} {s t : ListBlank Γ}
    (h : a >> s = b >> t) : a = b ∧ s = t := by
  have hh := congrArg ListBlank.head h
  have ht := congrArg ListBlank.tail h
  rw [ListBlank.head_cons, ListBlank.head_cons] at hh
  rw [ListBlank.tail_cons, ListBlank.tail_cons] at ht
  exact ⟨hh, ht⟩

private theorem headLeft_inj {Γ Λ : Type*} [Inhabited Γ] {q : Λ} {l₁ l₂ r₁ r₂ : ListBlank Γ}
    (h : (l₁ <{{q}} r₁) = (l₂ <{{q}} r₂)) : l₁ = l₂ ∧ r₁ = r₂ := by
  have ht : (⟨l₁.head, l₁.tail, r₁⟩ : Tape Γ) = ⟨l₂.head, l₂.tail, r₂⟩ := by
    injection h
  injection ht with hh htl hr
  exact ⟨by rw [← ListBlank.cons_head_tail l₁, ← ListBlank.cons_head_tail l₂, hh, htl], hr⟩

private theorem headRight_inj {Γ Λ : Type*} [Inhabited Γ] {q : Λ} {l₁ l₂ r₁ r₂ : ListBlank Γ}
    (h : (l₁ {{q}}> r₁) = (l₂ {{q}}> r₂)) : l₁ = l₂ ∧ r₁ = r₂ := by
  have ht : (⟨r₁.head, l₁, r₁.tail⟩ : Tape Γ) = ⟨r₂.head, l₂, r₂.tail⟩ := by
    injection h
  injection ht with hh hl htr
  exact ⟨hl, by rw [← ListBlank.cons_head_tail r₁, ← ListBlank.cons_head_tail r₂, hh, htr]⟩

private theorem rep1_cancel : ∀ {k₁ k₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)},
    rep1 k₁ t₁ = rep1 k₂ t₂ → t₁.head = 0 → t₂.head = 0 → k₁ = k₂ ∧ t₁ = t₂
  | 0, 0, _, _, h, _, _ => ⟨rfl, h⟩
  | 0, k₂ + 1, t₁, t₂, h, h1, _ => by
      have hh := congrArg ListBlank.head h
      simp only [rep1, ListBlank.head_cons] at hh
      rw [h1] at hh; exact absurd hh (by decide)
  | k₁ + 1, 0, t₁, t₂, h, _, h2 => by
      have hh := congrArg ListBlank.head h
      simp only [rep1, ListBlank.head_cons] at hh
      rw [h2] at hh; exact absurd hh (by decide)
  | k₁ + 1, k₂ + 1, t₁, t₂, h, h1, h2 => by
      have ⟨_, ht⟩ := cons_inj_lb h
      have ⟨hk, he⟩ := rep1_cancel ht h1 h2
      exact ⟨congrArg Nat.succ hk, he⟩

private theorem rep0_cancel : ∀ {k₁ k₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)},
    rep0 k₁ t₁ = rep0 k₂ t₂ → t₁.head = 1 → t₂.head = 1 → k₁ = k₂ ∧ t₁ = t₂
  | 0, 0, _, _, h, _, _ => ⟨rfl, h⟩
  | 0, k₂ + 1, t₁, t₂, h, h1, _ => by
      have hh := congrArg ListBlank.head h
      simp only [rep0, ListBlank.head_cons] at hh
      rw [h1] at hh; exact absurd hh (by decide)
  | k₁ + 1, 0, t₁, t₂, h, _, h2 => by
      have hh := congrArg ListBlank.head h
      simp only [rep0, ListBlank.head_cons] at hh
      rw [h2] at hh; exact absurd hh (by decide)
  | k₁ + 1, k₂ + 1, t₁, t₂, h, h1, h2 => by
      have ⟨_, ht⟩ := cons_inj_lb h
      have ⟨hk, he⟩ := rep0_cancel ht h1 h2
      exact ⟨congrArg Nat.succ hk, he⟩

private theorem rep10_cancel : ∀ {k₁ k₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)},
    rep10 k₁ t₁ = rep10 k₂ t₂ →
    (t₁.head = 0 ∨ (t₁.head = 1 ∧ t₁.tail.head = 1)) →
    (t₂.head = 0 ∨ (t₂.head = 1 ∧ t₂.tail.head = 1)) →
    k₁ = k₂ ∧ t₁ = t₂
  | 0, 0, _, _, h, _, _ => ⟨rfl, h⟩
  | 0, k₂ + 1, t₁, t₂, h, h1, _ => by
      have hh := congrArg ListBlank.head h
      have ht := congrArg (fun x => x.tail.head) h
      simp only [rep10, ListBlank.head_cons, ListBlank.tail_cons] at hh ht
      rcases h1 with h0 | ⟨_, h11⟩
      · rw [h0] at hh; exact absurd hh (by decide)
      · rw [h11] at ht; exact absurd ht (by decide)
  | k₁ + 1, 0, t₁, t₂, h, _, h2 => by
      have hh := congrArg ListBlank.head h
      have ht := congrArg (fun x => x.tail.head) h
      simp only [rep10, ListBlank.head_cons, ListBlank.tail_cons] at hh ht
      rcases h2 with h0 | ⟨_, h11⟩
      · rw [h0] at hh; exact absurd hh (by decide)
      · rw [h11] at ht; exact absurd ht (by decide)
  | k₁ + 1, k₂ + 1, t₁, t₂, h, h1, h2 => by
      have ⟨_, h'⟩ := cons_inj_lb h
      have ⟨_, h''⟩ := cons_inj_lb h'
      have ⟨hk, he⟩ := rep10_cancel h'' h1 h2
      exact ⟨congrArg Nat.succ hk, he⟩

private theorem rep01_cancel : ∀ {k₁ k₂ : ℕ} {t₁ t₂ : ListBlank (Fin 2)},
    rep01 k₁ t₁ = rep01 k₂ t₂ →
    (t₁.head = 1 ∨ (t₁.head = 0 ∧ t₁.tail.head = 0)) →
    (t₂.head = 1 ∨ (t₂.head = 0 ∧ t₂.tail.head = 0)) →
    k₁ = k₂ ∧ t₁ = t₂
  | 0, 0, _, _, h, _, _ => ⟨rfl, h⟩
  | 0, k₂ + 1, t₁, t₂, h, h1, _ => by
      have hh := congrArg ListBlank.head h
      have ht := congrArg (fun x => x.tail.head) h
      simp only [rep01, ListBlank.head_cons, ListBlank.tail_cons] at hh ht
      rcases h1 with h1' | ⟨_, h00⟩
      · rw [h1'] at hh; exact absurd hh (by decide)
      · rw [h00] at ht; exact absurd ht (by decide)
  | k₁ + 1, 0, t₁, t₂, h, _, h2 => by
      have hh := congrArg ListBlank.head h
      have ht := congrArg (fun x => x.tail.head) h
      simp only [rep01, ListBlank.head_cons, ListBlank.tail_cons] at hh ht
      rcases h2 with h1' | ⟨_, h00⟩
      · rw [h1'] at hh; exact absurd hh (by decide)
      · rw [h00] at ht; exact absurd ht (by decide)
  | k₁ + 1, k₂ + 1, t₁, t₂, h, h1, h2 => by
      have ⟨_, h'⟩ := cons_inj_lb h
      have ⟨_, h''⟩ := cons_inj_lb h'
      have ⟨hk, he⟩ := rep01_cancel h'' h1 h2
      exact ⟨congrArg Nat.succ hk, he⟩

private theorem encL_o1_starts_11 {d : ℕ} {r : List (TokL × ℕ)} (h : validL ((.o1, d) :: r) = true) :
    (encGuardedHalf specL ((.o1, d) :: r)).head = 1 ∧
    (encGuardedHalf specL ((.o1, d) :: r)).tail.head = 1 := by
  cases r with
  | nil => simp [validL] at h
  | cons x xs =>
      rcases x with ⟨t, dm⟩
      cases t with
      | o1 => simp [validL] at h
      | w10 =>
          rw [encL_o1]
          cases d with
          | zero =>
              rw [rep1, rep1, encL_w10, rep10]
              exact ⟨ListBlank.head_cons _ _, by rw [ListBlank.tail_cons, ListBlank.head_cons]⟩
          | succ d' =>
              rw [rep1, rep1]
              exact ⟨ListBlank.head_cons _ _, by rw [ListBlank.tail_cons, ListBlank.head_cons]⟩

private theorem encL_w10_starts_10 (d : ℕ) (r : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.w10, d) :: r)).head = 1 ∧
    (encGuardedHalf specL ((.w10, d) :: r)).tail.head = 0 := by
  rw [encL_w10, rep10]
  exact ⟨ListBlank.head_cons _ _, by rw [ListBlank.tail_cons, ListBlank.head_cons]⟩

private theorem encL_nonempty_ne_default : ∀ {L : List (TokL × ℕ)},
    L ≠ [] → encGuardedHalf specL L ≠ default
  | [], h => absurd rfl h
  | (.o1, d) :: r, _ => by
      intro h
      have hh := congrArg ListBlank.head h
      rw [encL_o1, rep1, ListBlank.head_cons] at hh
      have hd : (default : ListBlank (Fin 2)).head = 0 := ListBlank.head_mk []
      rw [hd] at hh; exact absurd hh (by decide)
  | (.w10, d) :: r, _ => by
      intro h
      have hh := congrArg ListBlank.head h
      rw [encL_w10, rep10, ListBlank.head_cons] at hh
      have hd : (default : ListBlank (Fin 2)).head = 0 := ListBlank.head_mk []
      rw [hd] at hh; exact absurd hh (by decide)

theorem encL_inj {L₁ L₂ : List (TokL × ℕ)}
    (h1 : validL L₁ = true) (h2 : validL L₂ = true)
    (heq : encGuardedHalf specL L₁ = encGuardedHalf specL L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons x xs => exact absurd heq.symm (encL_nonempty_ne_default (List.cons_ne_nil _ _))
  | cons x₁ r₁ ih =>
      cases L₂ with
      | nil => exact absurd heq (encL_nonempty_ne_default (List.cons_ne_nil _ _))
      | cons x₂ r₂ =>
          rcases x₁ with ⟨t₁, d₁⟩; rcases x₂ with ⟨t₂, d₂⟩
          cases t₁ <;> cases t₂
          · -- o1, o1
            cases r₁ with
            | nil => simp [validL] at h1
            | cons y₁ ys₁ =>
                rcases y₁ with ⟨ty₁, m₁⟩
                cases ty₁ with
                | o1 => simp [validL] at h1
                | w10 =>
                    cases r₂ with
                    | nil => simp [validL] at h2
                    | cons y₂ ys₂ =>
                        rcases y₂ with ⟨ty₂, m₂⟩
                        cases ty₂ with
                        | o1 => simp [validL] at h2
                        | w10 =>
                            rw [encL_o1, encL_o1, encL_w10, encL_w10] at heq
                            have rew : ∀ d m (xs : List (TokL × ℕ)),
                                rep1 (d + 1) (rep10 (m + 1) (encGuardedHalf specL xs)) =
                                  rep1 (d + 2) ((0 : Fin 2) >> rep10 m (encGuardedHalf specL xs)) := by
                              intro d m xs
                              have hadd := rep1_add (d + 1) 1 ((0 : Fin 2) >> rep10 m (encGuardedHalf specL xs))
                              simpa [rep1, rep10] using hadd.symm
                            rw [rew, rew] at heq
                            have ⟨hd, ht⟩ := rep1_cancel heq (ListBlank.head_cons _ _) (ListBlank.head_cons _ _)
                            have hd_eq : d₁ = d₂ := by omega
                            subst hd_eq
                            have hrest : encGuardedHalf specL ((.w10, m₁) :: ys₁) =
                                encGuardedHalf specL ((.w10, m₂) :: ys₂) := by
                              rw [encL_w10, encL_w10, rep10, rep10]
                              exact congrArg (ListBlank.cons (1 : Fin 2)) ht
                            have htail := @ih ((.w10, m₂) :: ys₂) h1 h2 hrest
                            rw [htail]
          · -- o1, w10
            have h2nd := congrArg (fun tb => tb.tail.head) heq
            rw [(encL_o1_starts_11 h1).2, (encL_w10_starts_10 d₂ r₂).2] at h2nd
            exact absurd h2nd (by decide)
          · -- w10, o1
            have h2nd := congrArg (fun tb => tb.tail.head) heq
            rw [(encL_w10_starts_10 d₁ r₁).2, (encL_o1_starts_11 h2).2] at h2nd
            exact absurd h2nd (by decide)
          · -- w10, w10
            have tail_cond : ∀ d (r : List (TokL × ℕ)), validL ((.w10, d) :: r) = true →
                ((encGuardedHalf specL r).head = 0 ∨
                 ((encGuardedHalf specL r).head = 1 ∧ (encGuardedHalf specL r).tail.head = 1)) := by
              intro d r hr
              cases r with
              | nil => left; exact ListBlank.head_mk []
              | cons y ys =>
                  rcases y with ⟨ty, dm⟩
                  cases ty with
                  | w10 => simp [validL] at hr
                  | o1 => right; exact encL_o1_starts_11 hr
            rw [encL_w10, encL_w10] at heq
            have ⟨hd, ht⟩ := rep10_cancel heq (tail_cond d₁ r₁ h1) (tail_cond d₂ r₂ h2)
            have hd_eq : d₁ = d₂ := by omega
            subst hd_eq
            have hv1 : validL r₁ = true := by
              cases r₁ with
              | nil => rfl
              | cons y ys => rcases y with ⟨ty, _⟩; cases ty with | w10 => simp [validL] at h1 | o1 => exact h1
            have hv2 : validL r₂ = true := by
              cases r₂ with
              | nil => rfl
              | cons y ys => rcases y with ⟨ty, _⟩; cases ty with | w10 => simp [validL] at h2 | o1 => exact h2
            rw [ih hv1 hv2 ht]

private theorem encR_nonempty_ne_default : ∀ {R : List (TokR × ℕ)},
    validR R = true → R ≠ [] → encGuardedHalf specR R ≠ default
  | [], _, hne => absurd rfl hne
  | (.t1, d) :: r, _, _ => by
      intro h
      have hh := congrArg ListBlank.head h
      rw [encR_t1, rep1, ListBlank.head_cons] at hh
      have hd : (default : ListBlank (Fin 2)).head = 0 := ListBlank.head_mk []
      rw [hd] at hh; exact absurd hh (by decide)
  | (.t01, d) :: r, _, _ => by
      intro h
      have ht := congrArg (fun x => x.tail.head) h
      rw [encR_t01, rep01, ListBlank.tail_cons, ListBlank.head_cons] at ht
      have hd : (default : ListBlank (Fin 2)).tail.head = 0 := by
        have h1 : (default : ListBlank (Fin 2)).tail = default := ListBlank.tail_mk []
        rw [h1]; exact ListBlank.head_mk []
      rw [hd] at ht; exact absurd ht (by decide)
  | (.t0, d) :: r, hv, _ => by
      intro h
      have hnth := congrArg (fun x => x.nth (d + 2)) h
      rw [nth_default] at hnth
      cases r with
      | nil => simp [validR] at hv
      | cons x xs =>
          rcases x with ⟨t, m⟩
          cases t with
          | t0 => simp [validR] at hv
          | t1 => simp [validR] at hv
          | t01 =>
              rw [encR_t0, encR_t01] at hnth
              have hstep : ∀ k (tb : ListBlank (Fin 2)), (rep0 k tb).nth (k + 1) = tb.nth 1 := by
                intro k tb
                induction k with
                | zero => rfl
                | succ k' ih => rw [rep0, Nat.succ_add, nth_cons_succ]; exact ih
              have hval := hstep (d + 1) (rep01 (m + 1) (encGuardedHalf specR xs))
              rw [show d + 2 = (d + 1) + 1 by omega, hval, rep01, nth_cons_succ, nth_cons_zero] at hnth
              exact absurd hnth (by decide)

private theorem encR_valid_starts_00 {d : ℕ} {r : List (TokR × ℕ)} (hv : validR ((.t0, d) :: r) = true) :
    (encGuardedHalf specR ((.t0, d) :: r)).head = 0 ∧
    (encGuardedHalf specR ((.t0, d) :: r)).tail.head = 0 := by
  cases r with
  | nil => simp [validR] at hv
  | cons x xs =>
      rcases x with ⟨t, m⟩
      cases t with
      | t0 => simp [validR] at hv
      | t1 => simp [validR] at hv
      | t01 =>
          rw [encR_t0]
          cases d with
          | zero =>
              rw [rep0, rep0, encR_t01, rep01]
              exact ⟨ListBlank.head_cons _ _, by rw [ListBlank.tail_cons, ListBlank.head_cons]⟩
          | succ d' =>
              rw [rep0, rep0]
              exact ⟨ListBlank.head_cons _ _, by rw [ListBlank.tail_cons, ListBlank.head_cons]⟩

theorem encR_inj {R₁ R₂ : List (TokR × ℕ)}
    (h1 : validR R₁ = true) (h2 : validR R₂ = true)
    (heq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂) : R₁ = R₂ := by
  induction R₁ generalizing R₂ with
  | nil =>
      cases R₂ with
      | nil => rfl
      | cons x xs => exact absurd heq.symm (encR_nonempty_ne_default h2 (List.cons_ne_nil _ _))
  | cons x₁ r₁ ih =>
      cases R₂ with
      | nil => exact absurd heq (encR_nonempty_ne_default h1 (List.cons_ne_nil _ _))
      | cons x₂ r₂ =>
          rcases x₁ with ⟨t₁, d₁⟩; rcases x₂ with ⟨t₂, d₂⟩
          cases t₁ <;> cases t₂
          · -- t1, t1
            have hhead0 : ∀ d (r : List (TokR × ℕ)), validR ((.t1, d) :: r) = true →
                (encGuardedHalf specR r).head = 0 := by
              intro d r hr
              cases r with
              | nil => exact ListBlank.head_mk []
              | cons y ys =>
                  rcases y with ⟨ty, _⟩
                  cases ty with
                  | t1 => simp [validR] at hr
                  | t01 => rw [encR_t01, rep01, ListBlank.head_cons]
                  | t0 => rw [encR_t0, rep0, ListBlank.head_cons]
            rw [encR_t1, encR_t1] at heq
            have ⟨hd, ht⟩ := rep1_cancel heq (hhead0 d₁ r₁ h1) (hhead0 d₂ r₂ h2)
            have hd_eq : d₁ = d₂ := by omega
            subst hd_eq
            have hv1 : validR r₁ = true := by
              cases r₁ with
              | nil => rfl
              | cons y ys => rcases y with ⟨ty, _⟩; cases ty with | t1 => simp [validR] at h1 | t01 => exact h1 | t0 => exact h1
            have hv2 : validR r₂ = true := by
              cases r₂ with
              | nil => rfl
              | cons y ys => rcases y with ⟨ty, _⟩; cases ty with | t1 => simp [validR] at h2 | t01 => exact h2 | t0 => exact h2
            rw [ih hv1 hv2 ht]
          · -- t1, t01
            have hh := congrArg ListBlank.head heq
            rw [encR_t1, rep1, encR_t01, rep01, ListBlank.head_cons, ListBlank.head_cons] at hh
            exact absurd hh (by decide)
          · -- t1, t0
            have hh := congrArg ListBlank.head heq
            rw [encR_t1, rep1, encR_t0, rep0, ListBlank.head_cons, ListBlank.head_cons] at hh
            exact absurd hh (by decide)
          · -- t01, t1
            have hh := congrArg ListBlank.head heq
            rw [encR_t01, rep01, encR_t1, rep1, ListBlank.head_cons, ListBlank.head_cons] at hh
            exact absurd hh (by decide)
          · -- t01, t01
            have hcond : ∀ d (r : List (TokR × ℕ)), validR ((.t01, d) :: r) = true →
                ((encGuardedHalf specR r).head = 1 ∨
                 ((encGuardedHalf specR r).head = 0 ∧ (encGuardedHalf specR r).tail.head = 0)) := by
              intro d r hr
              cases r with
              | nil =>
                  right
                  have hd : (default : ListBlank (Fin 2)).head = 0 := ListBlank.head_mk []
                  have ht : (default : ListBlank (Fin 2)).tail = default := ListBlank.tail_mk []
                  exact ⟨hd, by change (default : ListBlank (Fin 2)).tail.head = 0; rw [ht, hd]⟩
              | cons y ys =>
                  rcases y with ⟨ty, _⟩
                  cases ty with
                  | t01 => simp [validR] at hr
                  | t1 => left; rw [encR_t1, rep1, ListBlank.head_cons]
                  | t0 => right; exact encR_valid_starts_00 hr
            rw [encR_t01, encR_t01] at heq
            have ⟨hd, ht⟩ := rep01_cancel heq (hcond d₁ r₁ h1) (hcond d₂ r₂ h2)
            have hd_eq : d₁ = d₂ := by omega
            subst hd_eq
            have hv1 : validR r₁ = true := by
              cases r₁ with
              | nil => rfl
              | cons y ys => rcases y with ⟨ty, _⟩; cases ty with | t01 => simp [validR] at h1 | t1 => exact h1 | t0 => exact h1
            have hv2 : validR r₂ = true := by
              cases r₂ with
              | nil => rfl
              | cons y ys => rcases y with ⟨ty, _⟩; cases ty with | t01 => simp [validR] at h2 | t1 => exact h2 | t0 => exact h2
            rw [ih hv1 hv2 ht]
          · -- t01, t0
            have ht := congrArg (fun x => x.tail.head) heq
            rw [encR_t01, rep01, ListBlank.tail_cons, ListBlank.head_cons] at ht
            rw [(encR_valid_starts_00 h2).2] at ht
            exact absurd ht (by decide)
          · -- t0, t1
            have hh := congrArg ListBlank.head heq
            rw [encR_t0, rep0, encR_t1, rep1, ListBlank.head_cons, ListBlank.head_cons] at hh
            exact absurd hh (by decide)
          · -- t0, t01
            have ht := congrArg (fun x => x.tail.head) heq
            rw [(encR_valid_starts_00 h1).2, encR_t01, rep01, ListBlank.tail_cons, ListBlank.head_cons] at ht
            exact absurd ht (by decide)
          · -- t0, t0
            cases r₁ with
            | nil => simp [validR] at h1
            | cons y₁ ys₁ =>
                rcases y₁ with ⟨ty₁, m₁⟩
                cases ty₁ with
                | t0 => simp [validR] at h1
                | t1 => simp [validR] at h1
                | t01 =>
                    cases r₂ with
                    | nil => simp [validR] at h2
                    | cons y₂ ys₂ =>
                        rcases y₂ with ⟨ty₂, m₂⟩
                        cases ty₂ with
                        | t0 => simp [validR] at h2
                        | t1 => simp [validR] at h2
                        | t01 =>
                            rw [encR_t0, encR_t0, encR_t01, encR_t01] at heq
                            have rew : ∀ d m (xs : List (TokR × ℕ)),
                                rep0 (d + 1) (rep01 (m + 1) (encGuardedHalf specR xs)) =
                                  rep0 (d + 2) ((1 : Fin 2) >> rep01 m (encGuardedHalf specR xs)) := by
                              intro d m xs
                              have hadd := rep0_add (d + 1) 1 ((1 : Fin 2) >> rep01 m (encGuardedHalf specR xs))
                              simpa [rep0, rep01] using hadd.symm
                            rw [rew, rew] at heq
                            have ⟨hd, ht⟩ := rep0_cancel heq (ListBlank.head_cons _ _) (ListBlank.head_cons _ _)
                            have hd_eq : d₁ = d₂ := by omega
                            subst hd_eq
                            have hrest : encGuardedHalf specR ((.t01, m₁) :: ys₁) =
                                encGuardedHalf specR ((.t01, m₂) :: ys₂) := by
                              rw [encR_t01, encR_t01, rep01, rep01]
                              exact congrArg (ListBlank.cons (0 : Fin 2)) ht
                            have htail := @ih ((.t01, m₂) :: ys₂) h1 h2 hrest
                            rw [htail]

theorem evalCfg204_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (h1 : validState s₁ = true) (h2 : validState s₂ = true)
    (heq : evalCfg204 s₁ = evalCfg204 s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [validState, Bool.and_eq_true] at h1 h2
  cases m₁ <;> cases m₂
  all_goals simp only [evalCfg204] at heq
  all_goals first
    | (have hq := congrArg Cfg.q heq; simp at hq; done)
    | (have ⟨hL, hR⟩ := headLeft_inj heq
       rw [encL_inj h1.1 h2.1 hL, encR_inj h1.2 h2.2 hR])
    | (have ⟨hL, hR⟩ := headRight_inj heq
       rw [encL_inj h1.1 h2.1 hL, encR_inj h1.2 h2.2 hR])

theorem evalCfg626_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (h1 : validState s₁ = true) (h2 : validState s₂ = true)
    (heq : evalCfg626 s₁ = evalCfg626 s₂) : s₁ = s₂ := by
  apply evalCfg204_inj s₁ s₂ h1 h2
  rcases h1' : evalCfg204 s₁ with ⟨q₁, t₁⟩
  rcases h2' : evalCfg204 s₂ with ⟨q₂, t₂⟩
  simp only [evalCfg626, mapCfg, h1', h2'] at heq
  injection heq with hq ht
  subst ht
  cases q₁ <;> cases q₂
  · rfl
  · simp at hq
  · simp at hq
  · simp at hq; rw [perm_inj hq]


end BusyBeaver.M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA
