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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH.SolutionPart0

/-!
# Frame Hygiene (`valid_frames_of_validLR`, `valid_frames_all`) & Bilateral `GuardedCoalescedWord`
(`SolutionPart5`) for locked `TokL4 + TokR3` on `E1-143` (`#735`, `#339`, `#587`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

private lemma validL_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)} (h : validL (f :: rest) = true) :
    validL rest = true := by
  rcases f with ⟨t, d⟩
  cases rest with
  | nil => rfl
  | cons f2 rs =>
      rcases f2 with ⟨t2, d2⟩
      cases t <;> cases t2 <;> simp [validL] at h ⊢ <;> exact h

private lemma validR_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)} (h : validR (f :: rest) = true) :
    validR rest = true := by
  rcases f with ⟨t, d⟩
  cases rest with
  | nil => rfl
  | cons f2 rs =>
      rcases f2 with ⟨t2, d2⟩
      cases t <;> cases t2
      · simp [validR] at h
      · cases d with | zero => exact h | succ _ => simp [validR] at h
      · exact h
      · exact h
      · simp [validR] at h
      · exact h
      · exact h
      · exact h
      · simp [validR] at h

private lemma validL_of_guard (xs : List (TokR × ℕ))
    (hw : checkWordStackWindows winOkL xs = true) (ht : checkWordStackTail tailOkL xs = true) :
    validL xs = true := by
  induction xs with
  | nil => rfl
  | cons f1 rest ih =>
      rcases f1 with ⟨t1, d1⟩
      cases rest with
      | nil => cases t1 <;> simp [validL, checkWordStackTail, tailOkL] at ht ⊢
      | cons f2 rest2 =>
          rcases f2 with ⟨t2, d2⟩
          cases rest2 with
          | nil =>
              cases t1 <;> cases t2 <;>
                simp [validL, checkWordStackWindows, checkWordStackTail, winOkL, tailOkL] at hw ht ⊢
          | cons f3 rest3 =>
              simp only [checkWordStackWindows, Bool.and_eq_true] at hw
              have iht := ih hw.2 ht
              cases t1 <;> cases t2 <;> simp [validL, winOkL] at hw ⊢ <;> exact iht

private lemma validR_of_guard (xs : List (TokL × ℕ))
    (hw : checkWordStackWindows winOkR xs = true) (ht : checkWordStackTail tailOkR xs = true) :
    validR xs = true := by
  induction xs with
  | nil => rfl
  | cons f1 rest ih =>
      rcases f1 with ⟨t1, d1⟩
      cases rest with
      | nil => cases t1 <;> simp [validR, checkWordStackTail, tailOkR] at ht ⊢
      | cons f2 rest2 =>
          rcases f2 with ⟨t2, d2⟩
          cases rest2 with
          | nil =>
              cases t1 <;> cases t2 <;> cases d1 <;>
                simp [validR, checkWordStackWindows, checkWordStackTail, winOkR, tailOkR, tagWordStackCount] at hw ht ⊢
          | cons f3 rest3 =>
              simp only [checkWordStackWindows, Bool.and_eq_true] at hw
              have iht := ih hw.2 ht
              cases t1 <;> cases t2 <;> cases d1 <;>
                simp [validR, winOkR, tagWordStackCount] at hw ⊢ <;> exact iht

private lemma evalOneSidedValid_imp_validLR {s : GuardedStackState StackMode TokR TokL}
    (hv : evalOneSidedValid guardSpec735 s = true) : validL s.L = true ∧ validR s.R = true := by
  have hp := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec735 s).mp hv
  exact ⟨validL_of_guard s.L hp.2.2.1 hp.2.2.2.2.1, validR_of_guard s.R hp.2.2.2.1 hp.2.2.2.2.2.1⟩


private theorem list_pow_len {α : Type*} (w : List α) : ∀ n, (w ^ n).length = w.length * n
  | 0 => rfl
  | n + 1 => by
      change (w ++ w ^ n).length = w.length * (n + 1)
      rw [List.length_append, list_pow_len w n, Nat.mul_succ, Nat.add_comm]

private theorem not_proper_power_of_shift {w : List (Fin 2)}
    (h : ∀ p : ℕ, 1 ≤ p → 2 * p ≤ w.length → w.drop p ++ w.take p = w → False) :
    gsIsProperPower w = true → False := by
  intro hp
  unfold gsIsProperPower at hp
  dsimp only at hp
  split at hp
  · exact Bool.false_ne_true hp
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hp
    rcases hp with ⟨i, _, hmod, hrot⟩
    have hdvd : (i + 1) ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      match k with
      | 0 => omega
      | 1 => omega
      | _ + 2 => omega
    have h2p : 2 * (i + 1) ≤ w.length := by
      rw [hk]
      calc 2 * (i + 1) = (i + 1) * 2 := Nat.mul_comm 2 (i + 1)
        _ ≤ (i + 1) * k := Nat.mul_le_mul_left (i + 1) hk2
    exact h (i + 1) (by omega) h2p hrot

private theorem getElem_idx_eq {w : List (Fin 2)} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (h : i = j) :
    w[i]'hi = w[j]'hj := by
  subst h; rfl

private theorem rot_ge {w : List (Fin 2)} {p : ℕ} (hrot : w.drop p ++ w.take p = w)
    {i : ℕ} (hi : p + i < w.length) :
    w[p + i]'hi = w[i]'(by omega) := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega),
    List.getElem?_drop, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by omega : i < w.length)] at hq
  exact Option.some.inj hq

private theorem rot_wrap {w : List (Fin 2)} {p : ℕ} (hp : p ≤ w.length)
    (hrot : w.drop p ++ w.take p = w)
    {i : ℕ} (hi : i < p) :
    w[i]'(by omega) = w[w.length - p + i]'(by omega) := by
  have hq : (w.drop p ++ w.take p)[w.length - p + i]? = w[w.length - p + i]? :=
    congrArg (fun l : List (Fin 2) => l[w.length - p + i]?) hrot
  have hlen : (w.drop p).length = w.length - p := List.length_drop
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
    show w.length - p + i - (w.length - p) = i by omega,
    List.getElem?_take_of_lt hi,
    List.getElem?_eq_getElem (by omega : i < w.length),
    List.getElem?_eq_getElem (by omega : w.length - p + i < w.length)] at hq
  exact Option.some.inj hq

private theorem len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [list_pow_len]; simp
private theorem len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [list_pow_len]; simp
private theorem len_pow011 (a : ℕ) : (([0, 1, 1] : List (Fin 2)) ^ a).length = 3 * a := by
  rw [list_pow_len]; rfl
private theorem len_pow001 (a : ℕ) : (([0, 0, 1] : List (Fin 2)) ^ a).length = 3 * a := by
  rw [list_pow_len]; rfl

private theorem getElem_pow0 (a i : ℕ) (hi : i < (([0] : List (Fin 2)) ^ a).length) :
    (([0] : List (Fin 2)) ^ a)[i]'hi = (0 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [len_pow0] at hi
  | succ a ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by rw [len_pow0] at hi ⊢; omega)

private theorem getElem_pow1 (a i : ℕ) (hi : i < (([1] : List (Fin 2)) ^ a).length) :
    (([1] : List (Fin 2)) ^ a)[i]'hi = (1 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [len_pow1] at hi
  | succ a ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by rw [len_pow1] at hi ⊢; omega)

private theorem getElem_pow011 (a i : ℕ) (hi : i < (([0, 1, 1] : List (Fin 2)) ^ a).length) :
    (([0, 1, 1] : List (Fin 2)) ^ a)[i]'hi = if i % 3 = 0 then (0 : Fin 2) else 1 := by
  induction a generalizing i with
  | zero => simp [len_pow011] at hi
  | succ a ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | i' + 3 =>
      have hi' : i' < (([0, 1, 1] : List (Fin 2)) ^ a).length := by rw [len_pow011] at hi ⊢; omega
      change (([0, 1, 1] : List (Fin 2)) ^ a)[i']'hi' = _
      rw [ih i' hi', show (i' + 3) % 3 = i' % 3 by omega]

private theorem getElem_pow001 (a i : ℕ) (hi : i < (([0, 0, 1] : List (Fin 2)) ^ a).length) :
    (([0, 0, 1] : List (Fin 2)) ^ a)[i]'hi = if i % 3 = 2 then (1 : Fin 2) else 0 := by
  induction a generalizing i with
  | zero => simp [len_pow001] at hi
  | succ a ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | i' + 3 =>
      have hi' : i' < (([0, 0, 1] : List (Fin 2)) ^ a).length := by rw [len_pow001] at hi ⊢; omega
      change (([0, 0, 1] : List (Fin 2)) ^ a)[i']'hi' = _
      rw [ih i' hi', show (i' + 3) % 3 = i' % 3 by omega]

private theorem not_pp_0_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ ([1] ^ b)).length = a + b := by simp [len_pow0, len_pow1]
  rw [hlen] at h2p
  by_cases hpb : p ≤ b
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0,
      List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow1] at h
    exact absurd h (by decide)
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0,
      List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow1] at h
    exact absurd h (by decide)

private theorem not_pp_1_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ ([0] ^ b)).length = a + b := by simp [len_pow1, len_pow0]
  rw [hlen] at h2p
  by_cases hpb : p ≤ b
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1,
      List.getElem_append_right (by rw [hlen, len_pow1]; omega), getElem_pow0] at h
    exact absurd h (by decide)
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1,
      List.getElem_append_right (by rw [hlen, len_pow1]; omega), getElem_pow0] at h
    exact absurd h (by decide)

private theorem not_pp_1_011 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by simp [w, len_pow1, len_pow011]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a - p) = a by omega)).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow011, len_pow1]; simp
    have hR : w[a - p]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hL, hR] at h; exact absurd h (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a) (by omega)
    have hwL : w[a]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow011]; simp [len_pow1]
    have hwR : w[w.length - p + a]'(by rw [hlen]; omega) =
        if (a + 3 * b - p) % 3 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + a = a + 3 * b - p + a by rw [hlen])).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow011, len_pow1,
        show a + 3 * b - p + a - a = a + 3 * b - p by omega]
    rw [hwL, hwR] at hw
    have hm3 : (a + 3 * b - p) % 3 = 0 := by
      split at hw
      · assumption
      · exact absurd hw (by decide)
    have hpm : (p - a) % 3 = 0 := by omega
    have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgL : w[p + 0]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow011, len_pow1]; simp [hpm]
    have hgR : w[0]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hgL, hgR] at hg; exact absurd hg (by decide)

private theorem not_pp_011_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by simp [w, len_pow011, len_pow1]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (3 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]; rfl
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if p % 3 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]
    rw [hgL, hgR] at hg
    have hp3 : p % 3 = 0 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hg2 := rot_ge hrot (i := 3 * a - p) (by rw [hlen]; omega)
    have hg2L : w[p + (3 * a - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (3 * a - p) = 3 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow011 a)), getElem_pow1]
    have hg2R : w[3 * a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]
      have hm : (3 * a - p) % 3 = 0 := by omega
      simp [hm]
    rw [hg2L, hg2R] at hg2; exact absurd hg2 (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    have hwL : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]; rfl
    have hwR : w[w.length - p + 0]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero _)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow011]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_011_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by simp [w, len_pow011, len_pow0]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (3 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 3 * a - p) (by rw [hlen]; omega)
    have hgL : w[p + (3 * a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (3 * a - p) = 3 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow011 a)), getElem_pow0]
    have hgR : w[3 * a - p]'(by rw [hlen]; omega) = if (3 * a - p) % 3 = 0 then (0 : Fin 2) else 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]
    rw [hgL, hgR] at hg
    have hp3 : p % 3 = 0 := by
      split at hg
      · omega
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hwL : w[p - 1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]
      have hm : (p - 1) % 3 ≠ 0 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow011]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 1) (by omega)
    have hwL : w[1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]; rfl
    have hwR : w[w.length - p + 1]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow011]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_0_011 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by simp [w, len_pow0, len_pow011]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have hg := rot_ge hrot (i := a + 1 - p) (by rw [hlen]; omega)
    have hgL : w[p + (a + 1 - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a + 1 - p) = a + 1 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow011, len_pow0]
      simp
    have hgR : w[a + 1 - p]'(by rw [hlen]; omega) = 0 := by
      by_cases hlt : a + 1 - p < a
      · simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      · refine (getElem_idx_eq _ (by rw [hlen]; omega) (show a + 1 - p = a by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0 a)), getElem_pow011, len_pow0]; simp
    rw [hgL, hgR] at hg; exact absurd hg (by decide)
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if (p - a) % 3 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow011, len_pow0]
    rw [hgL, hgR] at hg
    have hpm : (p - a) % 3 = 0 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hg1 := rot_ge hrot (i := 1) (by rw [hlen]; omega)
    have hg1L : w[p + 1]'(by rw [hlen]; omega) = 1 := by
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow011, len_pow0]
      have hm : (p + 1 - a) % 3 ≠ 0 := by omega
      simp [hm]
    have hg1R : w[1]'(by rw [hlen]; omega) = 0 := by
      by_cases ha1 : 1 < a
      · simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      · refine (getElem_idx_eq _ (by rw [hlen]; omega) (show 1 = a by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0 a)), getElem_pow011, len_pow0]; simp
    rw [hg1L, hg1R] at hg1; exact absurd hg1 (by decide)

private theorem not_pp_1_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by simp [w, len_pow1, len_pow001]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a - p) = a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow001, len_pow1]; simp
    have hR : w[a - p]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hL, hR] at h; exact absurd h (by decide)
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if (p - a) % 3 = 2 then (1 : Fin 2) else 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow001, len_pow1]
    rw [hgL, hgR] at hg
    have hpm : (p - a) % 3 = 2 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a + 1) (by omega)
    have hwL : w[a + 1]'(by rw [hlen]; omega) = 0 := by
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow001, len_pow1]
      simp
    have hwR : w[w.length - p + (a + 1)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + (a + 1) = a + 3 * b - p + (a + 1) by rw [hlen])).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow001, len_pow1]
      have hm : (a + 3 * b - p + (a + 1) - a) % 3 = 2 := by omega
      simp [hm]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_001_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by simp [w, len_pow001, len_pow0]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (3 * a) with hlt | hge
  · rcases Nat.lt_or_ge p (3 * a - 1) with hlt1 | hge1
    · have hg := rot_ge hrot (i := 3 * a - 1 - p) (by rw [hlen]; omega)
      have hgL : w[p + (3 * a - 1 - p)]'(by rw [hlen]; omega) = 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (3 * a - 1 - p) = 3 * a - 1 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]
        have hm : (3 * a - 1) % 3 = 2 := by omega
        simp [hm]
      have hgR : w[3 * a - 1 - p]'(by rw [hlen]; omega) =
          if (3 * a - 1 - p) % 3 = 2 then (1 : Fin 2) else 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]
      rw [hgL, hgR] at hg
      have hp3 : p % 3 = 0 := by
        split at hg
        · omega
        · exact absurd hg (by decide)
      have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
      have hwL : w[p - 1]'(by rw [hlen]; omega) = 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]
        have hm : (p - 1) % 3 = 2 := by omega
        simp [hm]
      have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 0 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow001]; omega), getElem_pow0]
      rw [hwL, hwR] at hw; exact absurd hw (by decide)
    · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
      have hgL : w[p + 0]'(by rw [hlen]; omega) = 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + 0 = 3 * a - 1 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]
        have hm : (3 * a - 1) % 3 = 2 := by omega
        simp [hm]
      have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]; rfl
      rw [hgL, hgR] at hg; exact absurd hg (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 2) (by omega)
    have hwL : w[2]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]; rfl
    have hwR : w[w.length - p + 2]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow001]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_001_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by simp [w, len_pow001, len_pow1]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (3 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 3 * a - p) (by rw [hlen]; omega)
    have hgL : w[p + (3 * a - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (3 * a - p) = 3 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow001 a)), getElem_pow1]
    have hgR : w[3 * a - p]'(by rw [hlen]; omega) =
        if (3 * a - p) % 3 = 2 then (1 : Fin 2) else 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]
    rw [hgL, hgR] at hg
    have hp1 : p % 3 = 1 := by
      split at hg
      · omega
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hwL : w[p - 1]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]
      have hm : (p - 1) % 3 ≠ 2 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow001]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    have hwL : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow001]; omega), getElem_pow001]; rfl
    have hwR : w[w.length - p + 0]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero _)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow001]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_0_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by simp [w, len_pow0, len_pow001]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a + 1
  · have hg := rot_ge hrot (i := a + 2 - p) (by rw [hlen]; omega)
    have hgL : w[p + (a + 2 - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a + 2 - p) = a + 2 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0]
      simp
    have hgR : w[a + 2 - p]'(by rw [hlen]; omega) = 0 := by
      by_cases hlt : a + 2 - p < a
      · simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      · dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0]
        have hm : (a + 2 - p - a) % 3 ≠ 2 := by omega
        simp [hm]
    rw [hgL, hgR] at hg; exact absurd hg (by decide)
  · by_cases hp2 : p = a + 2
    · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
      have hgL : w[p + 0]'(by rw [hlen]; omega) = 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + 0 = a + 2 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0]
        simp
      have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      rw [hgL, hgR] at hg; exact absurd hg (by decide)
    · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a + 2) (by omega)
      have hwL : w[a + 2]'(by rw [hlen]; omega) = 1 := by
        dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0]
        simp
      have hwR : w[w.length - p + (a + 2)]'(by rw [hlen]; omega) =
          if (a + 3 * b - p + 2) % 3 = 2 then (1 : Fin 2) else 0 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega)
          (show w.length - p + (a + 2) = a + 3 * b - p + (a + 2) by rw [hlen])).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0,
          show a + 3 * b - p + (a + 2) - a = a + 3 * b - p + 2 by omega]
      rw [hwL, hwR] at hw
      have hpm : (p - a) % 3 = 0 := by
        split at hw
        · omega
        · exact absurd hw (by decide)
      have hg2 := rot_ge hrot (i := 2) (by rw [hlen]; omega)
      have hg2L : w[p + 2]'(by rw [hlen]; omega) = 1 := by
        dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0]
        have hm : (p + 2 - a) % 3 = 2 := by omega
        simp [hm]
      have hg2R : w[2]'(by rw [hlen]; omega) = 0 := by
        by_cases ha2 : 2 < a
        · simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
        · dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow001, len_pow0]
          have hm : (2 - a) % 3 ≠ 2 := by omega
          simp [hm]
      rw [hg2L, hg2R] at hg2; exact absurd hg2 (by decide)



private theorem len_pow01 (a : ℕ) : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [list_pow_len]; rfl

private theorem getElem_pow01 (a i : ℕ) (hi : i < (([0, 1] : List (Fin 2)) ^ a).length) :
    (([0, 1] : List (Fin 2)) ^ a)[i]'hi = if i % 2 = 0 then (0 : Fin 2) else 1 := by
  induction a generalizing i with
  | zero => simp [len_pow01] at hi
  | succ a ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i' + 2 =>
      have hi' : i' < (([0, 1] : List (Fin 2)) ^ a).length := by rw [len_pow01] at hi ⊢; omega
      change (([0, 1] : List (Fin 2)) ^ a)[i']'hi' = _
      rw [ih i' hi', show (i' + 2) % 2 = i' % 2 by omega]

private theorem not_pp_0_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by simp [w, len_pow0, len_pow01]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have hg := rot_ge hrot (i := a + 1 - p) (by rw [hlen]; omega)
    have hgL : w[p + (a + 1 - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a + 1 - p) = a + 1 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow01, len_pow0]; simp
    have hgR : w[a + 1 - p]'(by rw [hlen]; omega) = 0 := by
      by_cases hlt : a + 1 - p < a
      · simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      · refine (getElem_idx_eq _ (by rw [hlen]; omega) (show a + 1 - p = a by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0 a)), getElem_pow01, len_pow0]; simp
    rw [hgL, hgR] at hg; exact absurd hg (by decide)
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if (p - a) % 2 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow01, len_pow0]
    rw [hgL, hgR] at hg
    have hpm : (p - a) % 2 = 0 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hg1 := rot_ge hrot (i := 1) (by rw [hlen]; omega)
    have hg1L : w[p + 1]'(by rw [hlen]; omega) = 1 := by
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow01, len_pow0]
      have hm : (p + 1 - a) % 2 ≠ 0 := by omega
      simp [hm]
    have hg1R : w[1]'(by rw [hlen]; omega) = 0 := by
      by_cases ha1 : 1 < a
      · simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      · refine (getElem_idx_eq _ (by rw [hlen]; omega) (show 1 = a by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0 a)), getElem_pow01, len_pow0]; simp
    rw [hg1L, hg1R] at hg1; exact absurd hg1 (by decide)

private theorem not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by simp [w, len_pow01, len_pow0]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (2 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 2 * a - p) (by rw [hlen]; omega)
    have hgL : w[p + (2 * a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a - p) = 2 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow0]
    have hgR : w[2 * a - p]'(by rw [hlen]; omega) = if (2 * a - p) % 2 = 0 then (0 : Fin 2) else 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
    rw [hgL, hgR] at hg
    have hp2 : p % 2 = 0 := by
      split at hg
      · omega
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hwL : w[p - 1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      have hm : (p - 1) % 2 ≠ 0 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow01]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 1) (by omega)
    have hwL : w[1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    have hwR : w[w.length - p + 1]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow01]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by simp [w, len_pow1, len_pow01]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a - p) = a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow01, len_pow1]; simp
    have hR : w[a - p]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hL, hR] at h; exact absurd h (by decide)
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if (p - a) % 2 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow01, len_pow1]
    rw [hgL, hgR] at hg
    have hpm : (p - a) % 2 ≠ 0 := by
      split at hg
      · exact absurd hg (by decide)
      · assumption
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a) (by omega)
    have hwL : w[a]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow01, len_pow1]; simp
    have hwR : w[w.length - p + a]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + a = a + 2 * b - p + a by rw [hlen])).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow01, len_pow1,
        show a + 2 * b - p + a - a = a + 2 * b - p by omega]
      have hm : (a + 2 * b - p) % 2 ≠ 0 := by omega
      simp [hm]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_01_011 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + 3 * b := by simp [w, len_pow01, len_pow011]
  rw [hlen] at h2p
  by_cases hpa : p ≤ 2 * a + 1
  · have h1 := rot_ge hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
    have h2 := rot_ge hrot (i := 2 * a + 2 - p) (by rw [hlen]; omega)
    have h1L : w[p + (2 * a + 1 - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a + 1 - p) = 2 * a + 1 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow011, len_pow01]; simp
    have h2L : w[p + (2 * a + 2 - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a + 2 - p) = 2 * a + 2 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow011, len_pow01]; simp
    rw [h1L] at h1; rw [h2L] at h2
    by_cases hj : 2 * a + 2 - p < 2 * a
    · have h1R : w[2 * a + 1 - p]'(by rw [hlen]; omega) = if (2 * a + 1 - p) % 2 = 0 then (0 : Fin 2) else 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      have h2R : w[2 * a + 2 - p]'(by rw [hlen]; omega) = if (2 * a + 2 - p) % 2 = 0 then (0 : Fin 2) else 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      rw [h1R] at h1; rw [h2R] at h2
      have hm1 : (2 * a + 1 - p) % 2 ≠ 0 := by
        split at h1
        · exact absurd h1 (by decide)
        · assumption
      have hm2 : (2 * a + 2 - p) % 2 = 0 := by omega
      simp [hm2] at h2
    · by_cases hj2 : 2 * a + 2 - p = 2 * a
      · have h2R : w[2 * a + 2 - p]'(by rw [hlen]; omega) = 0 := by
          refine (getElem_idx_eq _ (by rw [hlen]; omega) hj2).trans ?_
          dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow011, len_pow01]; simp
        rw [h2R] at h2; exact absurd h2 (by decide)
      · have h1R : w[2 * a + 1 - p]'(by rw [hlen]; omega) = 0 := by
          refine (getElem_idx_eq _ (by rw [hlen]; omega) (show 2 * a + 1 - p = 2 * a by omega)).trans ?_
          dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow011, len_pow01]; simp
        rw [h1R] at h1; exact absurd h1 (by decide)
  · -- p >= 2*a + 2: compare w[0]=0, w[1]=1, w[2]=0 with w[p], w[p+1], w[p+2] inside [0,1,1]^b!
    have h0 := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have h2 := rot_ge hrot (i := 2) (by rw [hlen]; omega)
    have h0R : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    have h2R : w[2]'(by rw [hlen]; omega) = 0 := by
      by_cases ha2 : 2 < 2 * a
      · simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
      · refine (getElem_idx_eq _ (by rw [hlen]; omega) (show 2 = 2 * a by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow011, len_pow01]; simp
    have h0L : w[p + 0]'(by rw [hlen]; omega) = if (p - 2 * a) % 3 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow011, len_pow01]
    rw [h0L, h0R] at h0
    have hpm : (p - 2 * a) % 3 = 0 := by
      split at h0
      · assumption
      · exact absurd h0 (by decide)
    have h2L : w[p + 2]'(by rw [hlen]; omega) = 1 := by
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow011, len_pow01]
      have hm : (p + 2 - 2 * a) % 3 ≠ 0 := by omega
      simp [hm]
    rw [h2L, h2R] at h2; exact absurd h2 (by decide)

private theorem not_pp_011_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + 2 * b := by simp [w, len_pow011, len_pow01]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (3 * a) with hlt | hge
  · have h0 := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have h0R : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]; rfl
    have h0L : w[p + 0]'(by rw [hlen]; omega) = if p % 3 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]
    rw [h0L, h0R] at h0
    have hp3 : p % 3 = 0 := by
      split at h0
      · assumption
      · exact absurd h0 (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 2) (by omega)
    have hwL : w[p - 2]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]
      have hm : (p - 2) % 3 ≠ 0 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 2)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + (p - 2) = 3 * a + 2 * b - 2 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow011]; omega), getElem_pow01, len_pow011]
      have hm : (3 * a + 2 * b - 2 - 3 * a) % 2 = 0 := by omega
      simp [hm]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · -- p >= 3*a: n - p >= p >= 3*a, so rot_wrap at i=1,2 maps w[1]=1, w[2]=1 into [0,1]^b!
    have h1 := rot_wrap (by rw [hlen]; omega) hrot (i := 1) (by omega)
    have h2 := rot_wrap (by rw [hlen]; omega) hrot (i := 2) (by omega)
    have h1L : w[1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]; rfl
    have h2L : w[2]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow011]; omega), getElem_pow011]; rfl
    have h1R : w[w.length - p + 1]'(by rw [hlen]; omega) = if (3 * a + 2 * b - p + 1 - 3 * a) % 2 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + 1 = 3 * a + 2 * b - p + 1 by rw [hlen])).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow011]; omega), getElem_pow01, len_pow011]
    have h2R : w[w.length - p + 2]'(by rw [hlen]; omega) = if (3 * a + 2 * b - p + 2 - 3 * a) % 2 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + 2 = 3 * a + 2 * b - p + 2 by rw [hlen])).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow011]; omega), getElem_pow01, len_pow011]
    rw [h1L, h1R] at h1; rw [h2L, h2R] at h2
    have hm1 : (3 * a + 2 * b - p + 1 - 3 * a) % 2 ≠ 0 := by
      split at h1
      · exact absurd h1 (by decide)
      · assumption
    have hm2 : (3 * a + 2 * b - p + 2 - 3 * a) % 2 = 0 := by omega
    simp [hm2] at h2



private lemma framesL_of_validL : ∀ {xs : List (TokR × ℕ)},
    validL xs = true →
      GuardedMergedFrames specL xs ∧
      NoAdjStride0 specL xs ∧
      NoTripleCommute specL xs ∧
      NoAdjNonPrimRawNonComm specL xs ∧
      No3DistinctNonPrimGe2 specL xs ∧
      GuardedAnchoredFrames specL xs
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(.L0, _)], h => by simp [validL] at h
  | [(.L1, _)], _ => ⟨by simp [GuardedMergedFrames, specL], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | [(.L01, _)], _ => ⟨by simp [GuardedMergedFrames, specL], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | [(.L011, _)], _ => ⟨by simp [GuardedMergedFrames, specL], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have ih := framesL_of_validL (xs := (t₂, d₂) :: rest) (validL_tail (f := (t₁, d₁)) h)
      have hne : t₁ ≠ t₂ := by
        intro heq; subst heq; cases t₁ <;> simp [validL] at h
      refine ⟨⟨by simp [specL], fun _ => hne, ih.1⟩,
        ⟨by simp [specL], ih.2.1⟩,
        ?_, ?_, ?_, ih.2.2.2.2.2⟩
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            exact ⟨fun hc => by cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specL] at hc hne ⊢, ih.2.2.1⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, ih.2.2.2.1⟩
        cases t₁ <;> cases t₂
        · exact hne rfl
        · simp [validL] at h
        · exact not_pp_0_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_0_011 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact hne rfl
        · exact not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_1_011 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_01_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · simp [validL] at h
        · exact hne rfl
        · exact not_pp_01_011 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_011_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_011_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact not_pp_011_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
        · exact hne rfl
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            exact ⟨fun hc => by cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specL] at hc, ih.2.2.2.2.1⟩



private lemma framesR_of_validR : ∀ {xs : List (TokL × ℕ)},
    validR xs = true →
      GuardedMergedFrames specR xs ∧
      NoAdjStride0 specR xs ∧
      NoTripleCommute specR xs ∧
      NoAdjNonPrimRawNonComm specR xs ∧
      No3DistinctNonPrimGe2 specR xs ∧
      GuardedAnchoredFrames specR xs
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(.R0, _)], h => by simp [validR] at h
  | [(.R1, _)], _ => ⟨by simp [GuardedMergedFrames, specR], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | [(.R001, _)], _ => ⟨by simp [GuardedMergedFrames, specR], trivial, trivial, trivial, trivial,
      Or.inl ⟨1, by simp [specL, specR], by decide⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have ih := framesR_of_validR (xs := (t₂, d₂) :: rest) (validR_tail (f := (t₁, d₁)) h)
      have hne : t₁ ≠ t₂ := by
        intro heq; subst heq; cases t₁ <;> simp [validR] at h
      refine ⟨⟨by simp [specR], fun _ => hne, ih.1⟩,
        ⟨by simp [specR], ih.2.1⟩,
        ?_, ?_, ?_, ih.2.2.2.2.2⟩
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            exact ⟨fun hc => by cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specR] at hc hne ⊢, ih.2.2.1⟩
      · refine ⟨fun ⟨_, hpp⟩ => ?_, ih.2.2.2.1⟩
        cases t₁ <;> cases t₂
        · exact hne rfl
        · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
        · exact not_pp_0_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
        · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
        · exact hne rfl
        · exact not_pp_1_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
        · exact not_pp_001_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
        · exact not_pp_001_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
        · exact hne rfl
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            exact ⟨fun hc => by cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [specR] at hc, ih.2.2.2.2.1⟩

theorem valid_frames_of_validLR (s : GuardedStackState StackMode TokR TokL)
    (hL : validL s.L = true) (hR : validR s.R = true) :
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  have hl := framesL_of_validL hL
  have hr := framesR_of_validR hR
  exact ⟨hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2.1, hr.2.2.1,
    hl.2.2.2.1, hr.2.2.2.1, hl.2.2.2.2.1, hr.2.2.2.2.1, hl.2.2.2.2.2, hr.2.2.2.2.2⟩

theorem valid_frames_all (s : GuardedStackState StackMode TokR TokL)
    (hv : evalOneSidedValid guardSpec735 s = true) :
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  have h := evalOneSidedValid_imp_validLR hv
  exact valid_frames_of_validLR s h.1 h.2

private def rawNonTwL : List (TokR × ℕ) → List (Fin 2)
  | [] => []
  | (.L011, _) :: _ => []
  | (.L0, d) :: rest => (([0] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwL rest
  | (.L1, d) :: rest => (([1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwL rest
  | (.L01, d) :: rest => (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwL rest




private lemma takeNonTwL_eq_take : ∀ (L : List (TokR × ℕ)) (cap : ℕ),
    takeNonTwPrefix specL .L011 L cap = (rawNonTwL L).take cap
  | [], cap => by cases cap <;> rfl
  | (.L011, _) :: _, cap => by cases cap <;> simp [takeNonTwPrefix, rawNonTwL, specL]
  | (.L0, d) :: rest, cap => by
      cases cap with
      | zero => rfl
      | succ c =>
          have hne : specL.word .L0 ≠ specL.word .L011 := by decide
          rw [takeNonTwPrefix]; swap; · exact Nat.succ_ne_zero c
          rw [if_pos hne]
          dsimp only [rawNonTwL]
          rw [takeNonTwL_eq_take rest]
          have hw : specL.word .L0 = [0] := rfl
          have hs : specL.stride .L0 = 1 := rfl
          have ho : specL.offset .L0 = 1 := rfl
          rw [hw, hs, ho, one_mul, List.take_append, List.length_take, len_pow0]
          have hmin : c + 1 - min (c + 1) (d + 1) = c + 1 - (d + 1) := by omega
          rw [hmin]
  | (.L1, d) :: rest, cap => by
      cases cap with
      | zero => rfl
      | succ c =>
          have hne : specL.word .L1 ≠ specL.word .L011 := by decide
          rw [takeNonTwPrefix]; swap; · exact Nat.succ_ne_zero c
          rw [if_pos hne]
          dsimp only [rawNonTwL]
          rw [takeNonTwL_eq_take rest]
          have hw : specL.word .L1 = [1] := rfl
          have hs : specL.stride .L1 = 1 := rfl
          have ho : specL.offset .L1 = 1 := rfl
          rw [hw, hs, ho, one_mul, List.take_append, List.length_take, len_pow1]
          have hmin : c + 1 - min (c + 1) (d + 1) = c + 1 - (d + 1) := by omega
          rw [hmin]
  | (.L01, d) :: rest, cap => by
      cases cap with
      | zero => rfl
      | succ c =>
          have hne : specL.word .L01 ≠ specL.word .L011 := by decide
          rw [takeNonTwPrefix]; swap; · exact Nat.succ_ne_zero c
          rw [if_pos hne]
          dsimp only [rawNonTwL]
          rw [takeNonTwL_eq_take rest]
          have hw : specL.word .L01 = [0, 1] := rfl
          have hs : specL.stride .L01 = 1 := rfl
          have ho : specL.offset .L01 = 1 := rfl
          rw [hw, hs, ho, one_mul, List.take_append, List.length_take, len_pow01]
          have hmin : c + 1 - min (c + 1) (2 * (d + 1)) = c + 1 - 2 * (d + 1) := by omega
          rw [hmin]




private lemma noFactor_of_take {w u : List (Fin 2)} {n : ℕ} (h : ¬ (u <:+: w)) :
    ¬ (u <:+: w.take n) := by
  intro ⟨p, q, hpq⟩
  exact h ⟨p, q ++ w.drop n, by rw [← List.append_assoc, hpq, List.take_append_drop]⟩

private lemma head_rawNonTwL_zero_of_no_L1 : ∀ {L : List (TokR × ℕ)},
    (∀ d rest, L ≠ (.L1, d) :: rest) →
    ∀ (h : 0 < (rawNonTwL L).length), (rawNonTwL L)[0]'h = 0
  | [], _, h => by simp [rawNonTwL] at h
  | (.L011, _) :: _, _, h => by simp [rawNonTwL] at h
  | (.L1, d) :: rest, hne, _ => absurd rfl (hne d rest)
  | (.L0, d) :: rest, _, _ => by
      simp only [rawNonTwL]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
  | (.L01, d) :: rest, _, _ => by
      simp only [rawNonTwL]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl

private lemma no011_rawNonTwL : ∀ {L : List (TokR × ℕ)}, validL L = true →
    ∀ (i : ℕ) (hi : i + 2 < (rawNonTwL L).length),
      ¬ ((rawNonTwL L)[i]'(by omega) = 0 ∧
         (rawNonTwL L)[i + 1]'(by omega) = 1 ∧
         (rawNonTwL L)[i + 2]'(by omega) = 1)
  | [], _, _, hi, _ => by simp [rawNonTwL] at hi
  | (.L011, _) :: _, _, _, hi, _ => by simp [rawNonTwL] at hi
  | (.L1, d) :: rest, hv, i, hi, ⟨h0, h1, h2⟩ => by
      have heq : rawNonTwL ((.L1, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwL rest := rfl
      rcases Nat.lt_or_ge i (d + 1) with hlt | hge
      · have hb : (rawNonTwL ((.L1, d) :: rest))[i]'(by omega) = 1 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
        rw [hb] at h0; exact absurd h0 (by decide)
      · have hi' : (i - (d + 1)) + 2 < (rawNonTwL rest).length := by
          simp only [heq, List.length_append, len_pow1] at hi; omega
        have hidx : ∀ k (hk : i + k < (rawNonTwL ((.L1, d) :: rest)).length),
            (rawNonTwL ((.L1, d) :: rest))[i + k]'hk =
              (rawNonTwL rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow1] at hk; omega) := by
          intro k hk
          have hq : (rawNonTwL ((.L1, d) :: rest))[i + k]? = (rawNonTwL rest)[i - (d + 1) + k]? := by
            rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
              show i + k - (d + 1) = i - (d + 1) + k by omega]
          rw [List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow1] at hk; omega)] at hq
          exact Option.some.inj hq
        exact no011_rawNonTwL (validL_tail hv) (i - (d + 1)) hi'
          ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1, (hidx 2 (by omega)).symm.trans h2⟩
  | (.L0, d) :: rest, hv, i, hi, ⟨h0, h1, h2⟩ => by
      have heq : rawNonTwL ((.L0, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwL rest := rfl
      rcases Nat.lt_or_ge (i + 1) (d + 1) with hlt1 | hge1
      · have hb : (rawNonTwL ((.L0, d) :: rest))[i + 1]'(by omega) = 0 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
        rw [hb] at h1; exact absurd h1 (by decide)
      · rcases Nat.lt_or_ge i (d + 1) with hlt0 | hge0
        · have hi_eq : i = d := by omega
          have hneL1 : ∀ d2 rs2, rest ≠ (.L1, d2) :: rs2 := by
            intro d2 rs2 hr; subst hr; simp [validL] at hv
          have hpos : 0 < (rawNonTwL rest).length := by
            simp only [heq, List.length_append, len_pow0] at hi; omega
          have hb : (rawNonTwL ((.L0, d) :: rest))[i + 1]'(by omega) = 0 := by
            have hq : (rawNonTwL ((.L0, d) :: rest))[i + 1]? = (rawNonTwL rest)[0]? := by
              rw [heq, List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0,
                show i + 1 - (d + 1) = 0 by omega]
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hpos] at hq
            exact (Option.some.inj hq).trans (head_rawNonTwL_zero_of_no_L1 hneL1 hpos)
          rw [hb] at h1; exact absurd h1 (by decide)
        · have hi' : (i - (d + 1)) + 2 < (rawNonTwL rest).length := by
            simp only [heq, List.length_append, len_pow0] at hi; omega
          have hidx : ∀ k (hk : i + k < (rawNonTwL ((.L0, d) :: rest)).length),
              (rawNonTwL ((.L0, d) :: rest))[i + k]'hk =
                (rawNonTwL rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow0] at hk; omega) := by
            intro k hk
            have hq : (rawNonTwL ((.L0, d) :: rest))[i + k]? = (rawNonTwL rest)[i - (d + 1) + k]? := by
              rw [heq, List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0,
                show i + k - (d + 1) = i - (d + 1) + k by omega]
            rw [List.getElem?_eq_getElem hk,
              List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow0] at hk; omega)] at hq
            exact Option.some.inj hq
          exact no011_rawNonTwL (validL_tail hv) (i - (d + 1)) hi'
            ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1, (hidx 2 (by omega)).symm.trans h2⟩
  | (.L01, d) :: rest, hv, i, hi, ⟨h0, h1, h2⟩ => by
      have heq : rawNonTwL ((.L01, d) :: rest) = (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwL rest := rfl
      rcases Nat.lt_or_ge (i + 2) (2 * (d + 1)) with hlt2 | hge2
      · have hb0 : (rawNonTwL ((.L01, d) :: rest))[i]'(by omega) = if i % 2 = 0 then (0 : Fin 2) else 1 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
        have hb2 : (rawNonTwL ((.L01, d) :: rest))[i + 2]'(by omega) = if (i + 2) % 2 = 0 then (0 : Fin 2) else 1 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
        rw [hb0] at h0; rw [hb2] at h2
        have him : i % 2 = 0 := by
          split at h0
          · assumption
          · exact absurd h0 (by decide)
        have him2 : (i + 2) % 2 = 0 := by omega
        simp [him2] at h2
      · rcases Nat.lt_or_ge i (2 * (d + 1)) with hlt0 | hge0
        · rcases Nat.lt_or_ge (i + 1) (2 * (d + 1)) with hlt1 | hge1
          · -- i + 2 = 2*(d+1), so i is even and (rawNonTwL rest)[0] = 0!
            have hneL1 : ∀ d2 rs2, rest ≠ (.L1, d2) :: rs2 := by
              intro d2 rs2 hr; subst hr; simp [validL] at hv
            have hpos : 0 < (rawNonTwL rest).length := by
              simp only [heq, List.length_append, len_pow01] at hi; omega
            have hb : (rawNonTwL ((.L01, d) :: rest))[i + 2]'(by omega) = 0 := by
              have hq : (rawNonTwL ((.L01, d) :: rest))[i + 2]? = (rawNonTwL rest)[0]? := by
                rw [heq, List.getElem?_append_right (by rw [len_pow01]; omega), len_pow01,
                  show i + 2 - 2 * (d + 1) = 0 by omega]
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hpos] at hq
              exact (Option.some.inj hq).trans (head_rawNonTwL_zero_of_no_L1 hneL1 hpos)
            rw [hb] at h2; exact absurd h2 (by decide)
          · -- i = 2*(d+1) - 1 (odd), so w[i] = 1!
            have hb : (rawNonTwL ((.L01, d) :: rest))[i]'(by omega) = 1 := by
              simp only [heq]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
              have hm : i % 2 ≠ 0 := by omega
              simp [hm]
            rw [hb] at h0; exact absurd h0 (by decide)
        · have hi' : (i - 2 * (d + 1)) + 2 < (rawNonTwL rest).length := by
            simp only [heq, List.length_append, len_pow01] at hi; omega
          have hidx : ∀ k (hk : i + k < (rawNonTwL ((.L01, d) :: rest)).length),
              (rawNonTwL ((.L01, d) :: rest))[i + k]'hk =
                (rawNonTwL rest)[i - 2 * (d + 1) + k]'(by simp only [heq, List.length_append, len_pow01] at hk; omega) := by
            intro k hk
            have hq : (rawNonTwL ((.L01, d) :: rest))[i + k]? = (rawNonTwL rest)[i - 2 * (d + 1) + k]? := by
              rw [heq, List.getElem?_append_right (by rw [len_pow01]; omega), len_pow01,
                show i + k - 2 * (d + 1) = i - 2 * (d + 1) + k by omega]
            rw [List.getElem?_eq_getElem hk,
              List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow01] at hk; omega)] at hq
            exact Option.some.inj hq
          exact no011_rawNonTwL (validL_tail hv) (i - 2 * (d + 1)) hi'
            ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1, (hidx 2 (by omega)).symm.trans h2⟩

theorem coalesced_word_L_of_validL : ∀ {L : List (TokR × ℕ)},
    validL L = true → GuardedCoalescedWord specL .L011 L
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_word_L_of_validL (validL_tail hv)⟩
      rw [takeNonTwL_eq_take]
      refine noFactor_of_take ?_
      intro ⟨p, q, hpq⟩
      have hinf : rawNonTwL (f :: rest) = p ++ ([0, 1, 1] : List (Fin 2)) ++ ([0, 1, 1] ++ q) := by
        have hw2 : (specL.word .L011) ^ 2 = ([0, 1, 1] ++ [0, 1, 1] : List (Fin 2)) := rfl
        rw [← hpq, hw2]; simp only [List.append_assoc]
      set i := p.length
      have hi : i + 2 < (rawNonTwL (f :: rest)).length := by
        rw [hinf]; simp only [List.length_append, List.length_cons, List.length_nil, i]; omega
      have hget : ∀ k (hk : k < 3), (rawNonTwL (f :: rest))[i + k]'(by omega) = ([0, 1, 1] : List (Fin 2))[k]'hk := by
        intro k hk
        have hq : (rawNonTwL (f :: rest))[i + k]? = some (([0, 1, 1] : List (Fin 2))[k]'hk) := by
          rw [hinf, List.append_assoc, List.getElem?_append_right (show i ≤ i + k by omega),
            show i + k - i = k by omega, List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem hk]
        rw [List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      exact no011_rawNonTwL hv i hi ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)⟩



theorem coalesced_word_L_all (s : GuardedStackState StackMode TokR TokL)
    (hv : evalOneSidedValid guardSpec735 s = true) : GuardedCoalescedWord specL .L011 s.L :=
  coalesced_word_L_of_validL (evalOneSidedValid_imp_validLR hv).1

-- On R (`tR = .R001`), `rawNonTwR` NEVER starts with `[0, 0, 1]`, and NEVER contains `[1, 0, 0, 1]`,
-- hence NEVER contains `[0, 0, 1] ^ 2 = [0, 0, 1, 0, 0, 1]`!


end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
