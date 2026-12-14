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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart0

/-!
# Shard 3 (`SolutionPart3`) — Audits, Hygiene, Coalescing, Injectivity, Unbounded Families & Orbit
for `797:#794 / 608:#605` (`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`).
-/

@[expose] public section

set_option maxHeartbeats 800000

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD

lemma specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [specL] at h)

lemma specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [specR] at h)

lemma audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mDR0, .mDR1, .mER, .mBL, .mCL, .mFL], by decide, by decide, by decide, ?_⟩
  intro m; cases m <;> decide

lemma audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) := by
  refine ⟨[.L01, .L0, .L1], [.R01, .R0, .R1],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t; cases t with
    | L01 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | L0 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specL] at h⟩
    | L1 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specL] at h⟩
  · intro t; cases t with
    | R01 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | R0 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specR] at h⟩
    | R1 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specR] at h⟩

lemma audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m; cases m with
  | mDR0 => exact ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mDR1 => exact ⟨3, [1], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mER => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBL => exact ⟨1, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCL => exact ⟨2, [1], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mFL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨0, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mDR0 => change some (3 : Fin 6) ≠ some 0; decide
  | mDR1 => change some (3 : Fin 6) ≠ some 0; decide
  | mER => change some (4 : Fin 6) ≠ some 0; decide
  | mBL => change some (1 : Fin 6) ≠ some 0; decide
  | mCL => change some (2 : Fin 6) ≠ some 0; decide
  | mFL => change some (5 : Fin 6) ≠ some 0; decide

-- ============================================================================
-- Section 2: Local `List` / `ListBlank` & Canonical Helpers
-- ============================================================================

private lemma p3_pow_zero (w : List (Fin 2)) : w ^ (0 : ℕ) = [] := rfl
private lemma p3_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private lemma p3_pow_add (w : List (Fin 2)) (m n : ℕ) : w ^ (m + n) = w ^ m ++ w ^ n := by
  induction m with
  | zero => simp [p3_pow_zero]
  | succ k ih => rw [Nat.succ_add, p3_pow_succ_left, p3_pow_succ_left, ih, List.append_assoc]

private lemma p3_len_list_pow (w : List (Fin 2)) (a : ℕ) : (w ^ a).length = a * w.length := by
  induction a with
  | zero => simp [p3_pow_zero]
  | succ k ih =>
      rw [p3_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma p3_len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [p3_len_list_pow]; change a * 1 = a; omega

private lemma p3_len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [p3_len_list_pow]; change a * 1 = a; omega

private lemma p3_len_pow01 (a : ℕ) : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [p3_len_list_pow]; change a * 2 = 2 * a; omega

private lemma p3_append_assoc_lb (u v : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (u ++ v) +> t = u +> (v +> t) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ListBlank.append, ih]

private lemma p3_cons_inj_lb {a b : Fin 2} {l₁ l₂ : ListBlank (Fin 2)}
    (h : a >> l₁ = b >> l₂) : a = b ∧ l₁ = l₂ := by
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private lemma p3_default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
private lemma p3_default_tail : (default : ListBlank (Fin 2)).tail = default := rfl

private lemma p3_zero_cons_default :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = (default : ListBlank (Fin 2)) := by
  ext n; cases n <;> rfl

private lemma p3_validCanonL_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validCanonL (f :: rest) = true → validCanonL rest = true
  | (_, _), [], _ => rfl
  | (.L01, _), (.L01, _) :: _, hv => by nomatch hv
  | (.L01, _), (.L0, _) :: _, hv => hv
  | (.L01, _), (.L1, _) :: _, hv => hv
  | (.L1, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _), (.L0, _) :: _, hv => hv
  | (.L1, _), (.L01, _) :: _, hv => hv
  | (.L0, _), (.L1, _) :: _, hv => hv
  | (.L0, _), (.L0, _) :: _, hv => by nomatch hv
  | (.L0, _), (.L01, _) :: _, hv => by nomatch hv

private lemma p3_validCanonR_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validCanonR (f :: rest) = true → validCanonR rest = true
  | (_, _), [], _ => rfl
  | (.R01, _), (.R01, _) :: _, hv => by nomatch hv
  | (.R01, _), (.R0, _) :: _, hv => hv
  | (.R01, _), (.R1, _) :: _, hv => hv
  | (.R1, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R1, _), (.R0, _) :: _, hv => hv
  | (.R1, _), (.R01, _) :: _, hv => hv
  | (.R0, _), (.R1, _) :: _, hv => hv
  | (.R0, _), (.R0, _) :: _, hv => by nomatch hv
  | (.R0, _), (.R01, _) :: _, hv => by nomatch hv

private lemma p3_validCanonL_of_L0_cons {d : ℕ} {Ls : List (TokL × ℕ)}
    (hv : validCanonL ((.L0, d) :: Ls) = true) :
    ∃ d₁ rest, Ls = (.L1, d₁) :: rest ∧ validCanonL ((.L1, d₁) :: rest) = true := by
  cases Ls with
  | nil => nomatch hv
  | cons f rest =>
      rcases f with ⟨t, d₁⟩
      cases t with
      | L1 => exact ⟨d₁, rest, rfl, hv⟩
      | L0 => nomatch hv
      | L01 => nomatch hv

private lemma p3_encL_nil : encGuardedHalf specL [] = default := rfl
private lemma p3_encL_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: Ls) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL Ls = _
  rw [Nat.one_mul]
private lemma p3_encL_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: Ls) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> encGuardedHalf specL Ls := by
  change (([0] : List (Fin 2)) ^ (1 * d + 2)) +> encGuardedHalf specL Ls = _
  rw [Nat.one_mul]
private lemma p3_encL_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: Ls) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL Ls = _
  rw [Nat.one_mul]

private lemma p3_encR_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, d) :: Rs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR Rs = _
  rw [Nat.one_mul]
private lemma p3_encR_R0 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: Rs) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> encGuardedHalf specR Rs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 2)) +> encGuardedHalf specR Rs = _
  rw [Nat.one_mul]
private lemma p3_encR_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: Rs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR Rs = _
  rw [Nat.one_mul]

-- ============================================================================
-- Section 3: Canonical Hygiene (`audit_hygiene_core`) & Bilateral Coalescing
-- ============================================================================

private lemma p3_not_pp_of_shift {w : List (Fin 2)}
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

private lemma p3_rot_shift {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : p + i < w.length) :
    w[p + i]? = w[i]? := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop] at hq
  exact hq

private lemma p3_getElem?_pow0 (a i : ℕ) (hi : i < a) :
    (([0] : List (Fin 2)) ^ a)[i]? = some (0 : Fin 2) := by
  induction a generalizing i with
  | zero => omega
  | succ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

private lemma p3_getElem?_pow1 (a i : ℕ) (hi : i < a) :
    (([1] : List (Fin 2)) ^ a)[i]? = some (1 : Fin 2) := by
  induction a generalizing i with
  | zero => omega
  | succ _ ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

private lemma p3_getElem?_pow01 (a i : ℕ) (hi : i < 2 * a) :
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

private lemma p3_not_pp_0_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply p3_not_pp_of_shift
  intro p hp h2p _ hrot
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, p3_len_pow0, p3_len_pow1]
  by_cases hpa : p ≤ a
  · have h := p3_rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega,
      List.getElem?_append_right (by rw [p3_len_pow0]),
      List.getElem?_append_left (by rw [p3_len_pow0]; omega),
      p3_len_pow0, p3_getElem?_pow0 a (a - p) (by omega),
      p3_getElem?_pow1 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := p3_rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [p3_len_pow0]; omega),
      List.getElem?_append_left (by rw [p3_len_pow0]; omega),
      p3_len_pow0, p3_getElem?_pow0 a 0 (by omega),
      p3_getElem?_pow1 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

private lemma p3_not_pp_1_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply p3_not_pp_of_shift
  intro p hp h2p _ hrot
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, p3_len_pow1, p3_len_pow0]
  by_cases hpa : p ≤ a
  · have h := p3_rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega,
      List.getElem?_append_right (by rw [p3_len_pow1]),
      List.getElem?_append_left (by rw [p3_len_pow1]; omega),
      p3_len_pow1, p3_getElem?_pow1 a (a - p) (by omega),
      p3_getElem?_pow0 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := p3_rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [p3_len_pow1]; omega),
      List.getElem?_append_left (by rw [p3_len_pow1]; omega),
      p3_len_pow1, p3_getElem?_pow1 a 0 (by omega),
      p3_getElem?_pow0 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

private lemma p3_not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply p3_not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b
    rw [List.length_append, p3_len_pow1, p3_len_pow01]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [p3_len_pow1]; exact hj)]; exact p3_getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 2 * b →
      w[j]? = some (if (j - a) % 2 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [p3_len_pow1]; exact hj1), p3_len_pow1]
    exact p3_getElem?_pow01 b (j - a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := p3_rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [show 1 + a = a + 1 by omega,
      hwR (a + 1) (by omega) (by omega), hwR a (by omega) (by omega),
      if_neg (by omega : (a + 1 - a) % 2 ≠ 0), if_pos (by omega : (a - a) % 2 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [hlen] at h2p hdvd
      have hs := p3_rot_shift hrot (i := 1) (by rw [hlen]; omega)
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
      · have hs1 := p3_rot_shift hrot (i := a - 2) (by rw [hlen]; omega)
        have hs2 := p3_rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        rw [hwR (p + (a - 2)) (by omega) (by omega), hwL (a - 2) (by omega)] at hs1
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs2
        have hmod : (p + (a - 2) - a) % 2 = 0 ∨ (p + (a - 1) - a) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := p3_rot_shift hrot (i := a - p) (by rw [hlen]; omega)
        rw [show p + (a - p) = a by omega,
          hwR a (by omega) (by omega), if_pos (by omega : (a - a) % 2 = 0),
          hwL (a - p) (by omega)] at hs
        exact absurd hs (by decide)

private lemma p3_not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply p3_not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, p3_len_pow01, p3_len_pow1]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [p3_len_pow01]; exact hj)]
    exact p3_getElem?_pow01 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [p3_len_pow01]; exact hj1), p3_len_pow01]
    exact p3_getElem?_pow1 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := p3_rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [hlen] at h2p hdvd
      have hs := p3_rot_shift hrot (i := 0) (by rw [hlen]; omega)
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
      · have hs1 := p3_rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
        have hs2 := p3_rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (2 * a - p) = 2 * a by omega,
          hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega)] at hs1
        rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
          hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega)] at hs2
        have hmod : (2 * a - p) % 2 = 0 ∨ (2 * a + 1 - p) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := p3_rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs
        exact absurd hs (by decide)

private lemma p3_not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply p3_not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, p3_len_pow01, p3_len_pow0]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [p3_len_pow01]; exact hj)]
    exact p3_getElem?_pow01 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (0 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [p3_len_pow01]; exact hj1), p3_len_pow01]
    exact p3_getElem?_pow0 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := p3_rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hpa : p ≤ 2 * a
    · have hs1 := p3_rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
      have hs2 := p3_rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
      rw [show p + (2 * a - p) = 2 * a by omega,
        hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega)] at hs1
      rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
        hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega)] at hs2
      have hmod : (2 * a - p) % 2 ≠ 0 ∨ (2 * a + 1 - p) % 2 ≠ 0 := by omega
      rcases hmod with hm | hm
      · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
      · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
    · rw [hlen] at h2p
      have hs := p3_rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
      exact absurd hs (by decide)

private lemma merged_L : ∀ {xs : List (TokL × ℕ)}, validCanonL xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, d₂) :: rest, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_L (p3_validCanonL_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma merged_R : ∀ {xs : List (TokR × ℕ)}, validCanonR xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, d₂) :: rest, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_R (p3_validCanonR_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma noAdjStride0_L : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_L (f :: rest)⟩

private lemma noAdjStride0_R : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_R (f :: rest)⟩

private lemma noTripleCommute_L : ∀ {xs : List (TokL × ℕ)},
    validCanonL xs = true → NoTripleCommute specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleCommute_L (p3_validCanonL_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L0 => cases t₂ with | L0 => nomatch hv | L01 => nomatch hv | L1 => exact absurd h12 (by decide)
      | L1 => cases t₂ with | L0 => exact absurd h12 (by decide) | L1 => nomatch hv | L01 => exact absurd h12 (by decide)
      | L01 => cases t₂ with | L0 => exact absurd h12 (by decide) | L1 => exact absurd h12 (by decide) | L01 => nomatch hv

private lemma noTripleCommute_R : ∀ {xs : List (TokR × ℕ)},
    validCanonR xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleCommute_R (p3_validCanonR_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | R0 => cases t₂ with | R0 => nomatch hv | R01 => nomatch hv | R1 => exact absurd h12 (by decide)
      | R1 => cases t₂ with | R0 => exact absurd h12 (by decide) | R1 => nomatch hv | R01 => exact absurd h12 (by decide)
      | R01 => cases t₂ with | R0 => exact absurd h12 (by decide) | R1 => exact absurd h12 (by decide) | R01 => nomatch hv

private lemma noAdjNonPrim_L : ∀ {xs : List (TokL × ℕ)},
    validCanonL xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_L (p3_validCanonL_tail hv)⟩
      intro ⟨_, hpp⟩
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 => nomatch hv
          | L01 => nomatch hv
          | L1 =>
              change gsIsProperPower ((([0] : List (Fin 2)) ^ (1 * d₁ + 2)) ++ (([1] : List (Fin 2)) ^ (1 * d₂ + 1))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_0_1 (d₁ + 2) (d₂ + 1) (by omega) (by omega) hpp
      | L1 =>
          cases t₂ with
          | L0 =>
              change gsIsProperPower ((([1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([0] : List (Fin 2)) ^ (1 * d₂ + 2))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_1_0 (d₁ + 1) (d₂ + 2) (by omega) (by omega) hpp
          | L1 => nomatch hv
          | L01 =>
              change gsIsProperPower ((([1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([0, 1] : List (Fin 2)) ^ (1 * d₂ + 1))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      | L01 =>
          cases t₂ with
          | L0 =>
              change gsIsProperPower ((([0, 1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([0] : List (Fin 2)) ^ (1 * d₂ + 2))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_01_0 (d₁ + 1) (d₂ + 2) (by omega) (by omega) hpp
          | L1 =>
              change gsIsProperPower ((([0, 1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([1] : List (Fin 2)) ^ (1 * d₂ + 1))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | L01 => nomatch hv

private lemma noAdjNonPrim_R : ∀ {xs : List (TokR × ℕ)},
    validCanonR xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_R (p3_validCanonR_tail hv)⟩
      intro ⟨_, hpp⟩
      cases t₁ with
      | R0 =>
          cases t₂ with
          | R0 => nomatch hv
          | R01 => nomatch hv
          | R1 =>
              change gsIsProperPower ((([0] : List (Fin 2)) ^ (1 * d₁ + 2)) ++ (([1] : List (Fin 2)) ^ (1 * d₂ + 1))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_0_1 (d₁ + 2) (d₂ + 1) (by omega) (by omega) hpp
      | R1 =>
          cases t₂ with
          | R0 =>
              change gsIsProperPower ((([1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([0] : List (Fin 2)) ^ (1 * d₂ + 2))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_1_0 (d₁ + 1) (d₂ + 2) (by omega) (by omega) hpp
          | R1 => nomatch hv
          | R01 =>
              change gsIsProperPower ((([1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([0, 1] : List (Fin 2)) ^ (1 * d₂ + 1))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      | R01 =>
          cases t₂ with
          | R0 =>
              change gsIsProperPower ((([0, 1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([0] : List (Fin 2)) ^ (1 * d₂ + 2))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_01_0 (d₁ + 1) (d₂ + 2) (by omega) (by omega) hpp
          | R1 =>
              change gsIsProperPower ((([0, 1] : List (Fin 2)) ^ (1 * d₁ + 1)) ++ (([1] : List (Fin 2)) ^ (1 * d₂ + 1))) = true at hpp
              rw [Nat.one_mul, Nat.one_mul] at hpp
              exact p3_not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | R01 => nomatch hv

private lemma no3Distinct_L : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma no3Distinct_R : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma anchored_L : ∀ {xs : List (TokL × ℕ)}, validCanonL xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | L0 => nomatch hv
      | L1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | L01 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_L (p3_validCanonL_tail hv)

private lemma anchored_R : ∀ {xs : List (TokR × ℕ)}, validCanonR xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R0 => nomatch hv
      | R1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | R01 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_R (p3_validCanonR_tail hv)

theorem audit_hygiene_core (s : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL s.L = true) (hvR : validCanonR s.R = true) :
    GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
    NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
    NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
    NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
    No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
    GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R :=
  ⟨merged_L hvL, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R s.R,
   noTripleCommute_L hvL, noTripleCommute_R hvR, noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
   no3Distinct_L s.L, no3Distinct_R s.R, anchored_L hvL, anchored_R hvR⟩

-- Bilateral `GuardedCoalescedWord` for `.L01` and `.R01` (both `[0, 1]`, `stride = 1, offset = 1`)

private lemma p3_takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) (xs : List (Tok × ℕ)) : takeNonTwPrefix spec t_w xs 0 = [] := by
  cases xs <;> rfl

private def p3_No101 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (1 : Fin 2) ∧ xs[i + 1]? = some 0 ∧ xs[i + 2]? = some 1)

private lemma p3_no101_nil : p3_No101 [] :=
  fun i ⟨h0, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private lemma p3_no101_take {xs : List (Fin 2)} (h : p3_No101 xs) (n : ℕ) :
    p3_No101 (xs.take n) := by
  intro i ⟨h0, h1, h2⟩
  by_cases hi : i + 2 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt (by omega)] at h1
    rw [List.getElem?_take_of_lt (by omega)] at h2
    exact h i ⟨h0, h1, h2⟩
  · have hnone : (xs.take n)[i + 2]? = none :=
      List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h2; exact absurd h2 (by decide)

private lemma p3_no101_pow0 (k : ℕ) {xs : List (Fin 2)} (h : p3_No101 xs) :
    p3_No101 ((([0] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih =>
      intro i ⟨h0, h1, h2⟩
      cases i with
      | zero => change some (0 : Fin 2) = some 1 at h0; exact absurd h0 (by decide)
      | succ j => exact ih j ⟨h0, h1, h2⟩

private lemma p3_no101_pow1_of_not01 (k : ℕ) {xs : List (Fin 2)} (h : p3_No101 xs)
    (hhead : ¬ (xs[0]? = some (0 : Fin 2) ∧ xs[1]? = some 1)) :
    p3_No101 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ m ih =>
      intro i ⟨h0, h1, h2⟩
      cases i with
      | zero =>
          cases m with
          | zero => exact hhead ⟨h1, h2⟩
          | succ _ => change some (1 : Fin 2) = some 0 at h1; exact absurd h1 (by decide)
      | succ j => exact ih j ⟨h0, h1, h2⟩

private lemma p3_takeNonTw_L0 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 2)).take (f + 1)) ++
        takeNonTwPrefix specL .L01 rest (f + 1 - ((([0] : List (Fin 2)) ^ (d + 2)).take (f + 1)).length) := by
  have he : specL.stride .L0 * d + specL.offset .L0 = d + 2 := by change 1 * d + 2 = d + 2; omega
  have h0 : takeNonTwPrefix specL .L01 ((.L0, d) :: rest) (f + 1) =
      if specL.word .L0 ≠ specL.word .L01 then
        ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)) ++
          takeNonTwPrefix specL .L01 rest (f + 1 - ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L0 ≠ specL.word .L01), he]; rfl

private lemma p3_takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L01 rest (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L01 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L01 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L01 rest (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L01), he]; rfl

private lemma p3_takeNonTw_L01 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L01, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L01 ≠ specL.word .L01 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma p3_takeNonTw_L_not01 (xs : List (TokL × ℕ)) (f : ℕ) :
    ¬ ((takeNonTwPrefix specL .L01 xs f)[0]? = some (0 : Fin 2) ∧
       (takeNonTwPrefix specL .L01 xs f)[1]? = some 1) := by
  intro ⟨h0, h1⟩
  cases f with
  | zero => rw [p3_takeNonTw_zero] at h0; exact absurd h0 (by decide)
  | succ f' =>
      cases xs with
      | nil => change none = some (0 : Fin 2) at h0; nomatch h0
      | cons hd rest =>
          rcases hd with ⟨t, d⟩
          cases t with
          | L01 => rw [p3_takeNonTw_L01] at h0; exact absurd h0 (by decide)
          | L1 =>
              rw [p3_takeNonTw_L1,
                List.getElem?_append_left (by rw [List.length_take, p3_len_pow1]; omega),
                List.getElem?_take_of_lt (by omega),
                p3_getElem?_pow1 (d + 1) 0 (by omega)] at h0
              exact absurd h0 (by decide)
          | L0 =>
              cases f' with
              | zero =>
                  rw [p3_takeNonTw_L0] at h1
                  have hlen1 : (((([0] : List (Fin 2)) ^ (d + 2)).take 1) ++
                      takeNonTwPrefix specL .L01 rest (1 - ((([0] : List (Fin 2)) ^ (d + 2)).take 1).length)).length ≤ 1 := by
                    rw [List.length_append, List.length_take, p3_len_pow0]
                    have hrem : 1 - min 1 (d + 2) = 0 := by omega
                    rw [hrem, p3_takeNonTw_zero]
                    change min 1 (d + 2) + 0 ≤ 1; omega
                  rw [List.getElem?_eq_none hlen1] at h1; exact absurd h1 (by decide)
              | succ _ =>
                  rw [p3_takeNonTw_L0,
                    List.getElem?_append_left (by rw [List.length_take, p3_len_pow0]; omega),
                    List.getElem?_take_of_lt (by omega),
                    p3_getElem?_pow0 (d + 2) 1 (by omega)] at h1
                  exact absurd h1 (by decide)

private lemma p3_takeNonTw_L_no101 : ∀ (xs : List (TokL × ℕ)) (f : ℕ),
    p3_No101 (takeNonTwPrefix specL .L01 xs f)
  | [], f => by cases f <;> exact p3_no101_nil
  | _ :: _, 0 => p3_no101_nil
  | (.L01, _) :: _, f + 1 => by rw [p3_takeNonTw_L01]; exact p3_no101_nil
  | (.L0, d) :: rest, f + 1 => by
      rw [p3_takeNonTw_L0]
      by_cases hf : f + 1 ≤ d + 2
      · have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 2)).take (f + 1)).length = 0 := by
          rw [List.length_take, p3_len_pow0]; omega
        rw [hrem, p3_takeNonTw_zero, List.append_nil]
        have htk0 := p3_no101_take (p3_no101_pow0 (d + 2) (xs := []) p3_no101_nil) (f + 1)
        rw [List.append_nil] at htk0; exact htk0
      · have htk : (([0] : List (Fin 2)) ^ (d + 2)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 2) :=
          List.take_of_length_le (by rw [p3_len_pow0]; omega)
        rw [htk]; exact p3_no101_pow0 (d + 2) (p3_takeNonTw_L_no101 rest _)
  | (.L1, d) :: rest, f + 1 => by
      rw [p3_takeNonTw_L1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, p3_len_pow1]; omega
        rw [hrem, p3_takeNonTw_zero, List.append_nil]
        have htk0 := p3_no101_take (p3_no101_pow1_of_not01 (d + 1) (xs := []) p3_no101_nil
          (fun ⟨h0, _⟩ => by change none = some (0 : Fin 2) at h0; nomatch h0)) (f + 1)
        rw [List.append_nil] at htk0; exact htk0
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [p3_len_pow1]; omega)
        rw [htk]
        exact p3_no101_pow1_of_not01 (d + 1) (p3_takeNonTw_L_no101 rest _) (p3_takeNonTw_L_not01 rest _)

theorem coalesced_word_L_core : ∀ xs : List (TokL × ℕ), GuardedCoalescedWord specL .L01 xs
  | [] => trivial
  | f :: rest => by
      refine ⟨?_, coalesced_word_L_core rest⟩
      rintro ⟨p, _, hpq⟩
      have hno := p3_takeNonTw_L_no101 (f :: rest) (3 * (specL.word .L01).length)
      have hpow : (specL.word .L01 ^ 2) = [(0 : Fin 2), 1, 0, 1] := rfl
      have get_eq : ∀ k, k < 4 →
          (takeNonTwPrefix specL .L01 (f :: rest) (3 * (specL.word .L01).length))[p.length + k]? =
            ([(0 : Fin 2), 1, 0, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 4; omega)] at hq
        exact hq.symm
      exact hno (p.length + 1)
        ⟨get_eq 1 (by omega),
         by rw [show p.length + 1 + 1 = p.length + 2 by omega]; exact get_eq 2 (by omega),
         by rw [show p.length + 1 + 2 = p.length + 3 by omega]; exact get_eq 3 (by omega)⟩

private def p3_tokRToL : TokR → TokL
  | .R01 => .L01
  | .R0 => .L0
  | .R1 => .L1

private lemma p3_tokRToL_inj : Function.Injective p3_tokRToL := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

private def p3_mapRToL (R : List (TokR × ℕ)) : List (TokL × ℕ) :=
  R.map (fun r => (p3_tokRToL r.1, r.2))

private lemma p3_takeNonTw_mapRToL : ∀ (R : List (TokR × ℕ)) (f : ℕ),
    takeNonTwPrefix specR .R01 R f = takeNonTwPrefix specL .L01 (p3_mapRToL R) f
  | [], f => by cases f <;> rfl
  | _ :: _, 0 => rfl
  | (.R01, _) :: _, f + 1 => by
      change (if specR.word .R01 ≠ specR.word .R01 then _ else []) =
             (if specL.word .L01 ≠ specL.word .L01 then _ else [])
      simp
  | (.R0, d) :: rest, f + 1 => by
      change (if specR.word .R0 ≠ specR.word .R01 then
                ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)) ++
                  takeNonTwPrefix specR .R01 rest (f + 1 - ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)).length)
              else []) =
             (if specL.word .L0 ≠ specL.word .L01 then
                ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)) ++
                  takeNonTwPrefix specL .L01 (p3_mapRToL rest) (f + 1 - ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)).length)
              else [])
      rw [if_pos (by decide), if_pos (by decide)]
      change (([0] : List (Fin 2)) ^ (1 * d + 2)).take (f + 1) ++ takeNonTwPrefix specR .R01 rest _ =
             (([0] : List (Fin 2)) ^ (1 * d + 2)).take (f + 1) ++ takeNonTwPrefix specL .L01 (p3_mapRToL rest) _
      rw [p3_takeNonTw_mapRToL rest]; rfl
  | (.R1, d) :: rest, f + 1 => by
      change (if specR.word .R1 ≠ specR.word .R01 then
                ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
                  takeNonTwPrefix specR .R01 rest (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
              else []) =
             (if specL.word .L1 ≠ specL.word .L01 then
                ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
                  takeNonTwPrefix specL .L01 (p3_mapRToL rest) (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
              else [])
      rw [if_pos (by decide), if_pos (by decide)]
      change (([1] : List (Fin 2)) ^ (1 * d + 1)).take (f + 1) ++ takeNonTwPrefix specR .R01 rest _ =
             (([1] : List (Fin 2)) ^ (1 * d + 1)).take (f + 1) ++ takeNonTwPrefix specL .L01 (p3_mapRToL rest) _
      rw [p3_takeNonTw_mapRToL rest]; rfl

theorem coalesced_word_R_core : ∀ xs : List (TokR × ℕ), GuardedCoalescedWord specR .R01 xs
  | [] => trivial
  | f :: rest => by
      refine ⟨?_, coalesced_word_R_core rest⟩
      have hc := (coalesced_word_L_core (p3_mapRToL (f :: rest))).1
      rwa [p3_takeNonTw_mapRToL (f :: rest) (3 * (specR.word .R01).length)]

-- ============================================================================
-- Section 4: Global `evalStackCfg` Injectivity (`evalStackCfg_inj_core`)
-- ============================================================================

private lemma p3_encL_ne_default : ∀ {L : List (TokL × ℕ)},
    validCanonL L = true → L ≠ [] → encGuardedHalf specL L ≠ default
  | [], _, hne => absurd rfl hne
  | [(.L0, _)], hv, _ => by nomatch hv
  | [(.L1, d)], _, _ => by
      intro heq
      have hh := congrArg ListBlank.head heq
      rw [p3_encL_L1, p3_pow_succ_left, p3_append_assoc_lb] at hh
      simp [ListBlank.append, ListBlank.head_cons, p3_default_head] at hh
  | [(.L01, d)], _, _ => by
      intro heq
      have hh := congrArg (fun x => x.tail.head) heq
      rw [p3_encL_L01, p3_pow_succ_left, p3_append_assoc_lb] at hh
      simp [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, p3_default_tail, p3_default_head] at hh
  | (t, d) :: r₂ :: rest, hv, _ => by
      cases t with
      | L1 =>
          intro heq
          have hh := congrArg ListBlank.head heq
          rw [p3_encL_L1, p3_pow_succ_left, p3_append_assoc_lb] at hh
          simp [ListBlank.append, ListBlank.head_cons, p3_default_head] at hh
      | L01 =>
          intro heq
          have hh := congrArg (fun x => x.tail.head) heq
          rw [p3_encL_L01, p3_pow_succ_left, p3_append_assoc_lb] at hh
          simp [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, p3_default_tail, p3_default_head] at hh
      | L0 =>
          obtain ⟨d1, Ls2, hEq, h1⟩ := p3_validCanonL_of_L0_cons hv
          injection hEq with hr1 hr2
          subst hr1; subst hr2
          intro heq
          rw [p3_encL_L0] at heq
          have hpop : ∀ k : ℕ,
              (([0] : List (Fin 2)) ^ k) +> encGuardedHalf specL ((.L1, d1) :: rest) = default →
              encGuardedHalf specL ((.L1, d1) :: rest) = default := by
            intro k hk
            induction k with
            | zero => exact hk
            | succ k ihk =>
                rw [p3_pow_succ_left, p3_append_assoc_lb] at hk
                have ht := congrArg ListBlank.tail hk
                simp only [ListBlank.append, ListBlank.tail_cons, p3_default_tail] at ht
                exact ihk ht
          exact p3_encL_ne_default h1 (List.cons_ne_nil _ _) (hpop (d + 2) heq)

private lemma p3_encL_head_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: Ls)).head = 1 := by
  rw [p3_encL_L1, p3_pow_succ_left, p3_append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private lemma p3_encL_head_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L01, d) :: Ls)).head = 0 ∧
    (encGuardedHalf specL ((.L01, d) :: Ls)).tail.head = 1 := by
  rw [p3_encL_L01, p3_pow_succ_left, p3_append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]

private lemma p3_encL_head_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L0, d) :: Ls)).head = 0 ∧
    (encGuardedHalf specL ((.L0, d) :: Ls)).tail.head = 0 := by
  rw [p3_encL_L0, show d + 2 = 2 + d by omega, p3_pow_add, p3_append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, p3_pow_succ_left, p3_pow_zero]

private lemma p3_encL_not_L1_head {L : List (TokL × ℕ)}
    (hne : ∀ d rest, L ≠ (.L1, d) :: rest) : (encGuardedHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne d Ls)
      | L01 => exact (p3_encL_head_L01 d Ls).1
      | L0 => exact (p3_encL_head_L0 d Ls).1

private lemma p3_encL_not_L01_bits {L : List (TokL × ℕ)}
    (hne : ∀ d rest, L ≠ (.L01, d) :: rest) :
    ¬((encGuardedHalf specL L).head = 0 ∧ (encGuardedHalf specL L).tail.head = 1) := by
  cases L with
  | nil => simp [p3_encL_nil, p3_default_head, p3_default_tail]
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 => exact absurd rfl (hne d Ls)
      | L1 => have hh := p3_encL_head_L1 d Ls; intro ⟨h0, _⟩; rw [hh] at h0; cases h0
      | L0 => have ⟨_, h0⟩ := p3_encL_head_L0 d Ls; intro ⟨_, h1⟩; rw [h0] at h1; cases h1

private lemma p3_pow_zero_eq_of_head_one : ∀ (d₁ d₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    t₁.head = 1 → t₂.head = 1 →
    (([0] : List (Fin 2)) ^ d₁) +> t₁ = (([0] : List (Fin 2)) ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, _, _, h1, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h1] at hh; cases hh
  | d₁ + 1, 0, _, _, _, h2, heq => by
      have hh := congrArg ListBlank.head heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h2] at hh; cases hh
  | d₁ + 1, d₂ + 1, _, _, h1, h2, heq => by
      rw [p3_pow_succ_left, p3_pow_succ_left, p3_append_assoc_lb, p3_append_assoc_lb] at heq
      obtain ⟨hd, hts⟩ := p3_pow_zero_eq_of_head_one d₁ d₂ h1 h2 (p3_cons_inj_lb heq).2
      exact ⟨congrArg Nat.succ hd, hts⟩

private lemma p3_pow_one_eq_of_head_zero : ∀ (d₁ d₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    t₁.head = 0 → t₂.head = 0 →
    (([1] : List (Fin 2)) ^ d₁) +> t₁ = (([1] : List (Fin 2)) ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, _, _, h1, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h1] at hh; cases hh
  | d₁ + 1, 0, _, _, _, h2, heq => by
      have hh := congrArg ListBlank.head heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h2] at hh; cases hh
  | d₁ + 1, d₂ + 1, _, _, h1, h2, heq => by
      rw [p3_pow_succ_left, p3_pow_succ_left, p3_append_assoc_lb, p3_append_assoc_lb] at heq
      obtain ⟨hd, hts⟩ := p3_pow_one_eq_of_head_zero d₁ d₂ h1 h2 (p3_cons_inj_lb heq).2
      exact ⟨congrArg Nat.succ hd, hts⟩

private lemma p3_pow_01_eq_of_not_01 : ∀ (d₁ d₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    ¬(t₁.head = 0 ∧ t₁.tail.head = 1) → ¬(t₂.head = 0 ∧ t₂.tail.head = 1) →
    (([0, 1] : List (Fin 2)) ^ d₁) +> t₁ = (([0, 1] : List (Fin 2)) ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, _, _, hn1, _, heq => by
      have h0 : _ := congrArg ListBlank.head heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at h0
      have h1 : _ := congrArg (fun x => x.tail.head) heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at h1
      exact absurd ⟨by simpa [ListBlank.append, ListBlank.head_cons] using h0,
                    by simpa [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons] using h1⟩ hn1
  | d₁ + 1, 0, _, _, _, hn2, heq => by
      have h0 : _ := congrArg ListBlank.head heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at h0
      have h1 : _ := congrArg (fun x => x.tail.head) heq
      rw [p3_pow_zero, p3_pow_succ_left, p3_append_assoc_lb] at h1
      exact absurd ⟨by simpa [ListBlank.append, ListBlank.head_cons] using h0.symm,
                    by simpa [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons] using h1.symm⟩ hn2
  | d₁ + 1, d₂ + 1, _, _, hn1, hn2, heq => by
      rw [p3_pow_succ_left, p3_pow_succ_left, p3_append_assoc_lb, p3_append_assoc_lb] at heq
      have ht2 := (p3_cons_inj_lb (p3_cons_inj_lb heq).2).2
      obtain ⟨hd, hts⟩ := p3_pow_01_eq_of_not_01 d₁ d₂ hn1 hn2 ht2
      exact ⟨congrArg Nat.succ hd, hts⟩

private lemma p3_encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validCanonL L₁ = true → validCanonL L₂ = true →
    encGuardedHalf specL L₁ = encGuardedHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv₂, heq => absurd heq.symm (p3_encL_ne_default hv₂ (List.cons_ne_nil _ _))
  | _ :: _, [], hv₁, _, heq => absurd heq (p3_encL_ne_default hv₁ (List.cons_ne_nil _ _))
  | (t₁, d₁) :: Ls₁, (t₂, d₂) :: Ls₂, hv₁, hv₂, heq => by
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L1 =>
              have hne1 : ∀ d r, Ls₁ ≠ (.L1, d) :: r := fun d r h => by subst h; simp [validCanonL] at hv₁
              have hne2 : ∀ d r, Ls₂ ≠ (.L1, d) :: r := fun d r h => by subst h; simp [validCanonL] at hv₂
              rw [p3_encL_L1, p3_encL_L1] at heq
              obtain ⟨hd, htail⟩ := p3_pow_one_eq_of_head_zero (d₁ + 1) (d₂ + 1)
                (p3_encL_not_L1_head hne1) (p3_encL_not_L1_head hne2) heq
              have hd' : d₁ = d₂ := by omega
              subst hd'
              rw [p3_encL_inj (p3_validCanonL_tail hv₁) (p3_validCanonL_tail hv₂) htail]
          | L01 =>
              have hh := congrArg ListBlank.head heq
              rw [p3_encL_head_L1 d₁ Ls₁, (p3_encL_head_L01 d₂ Ls₂).1] at hh; cases hh
          | L0 =>
              have hh := congrArg ListBlank.head heq
              rw [p3_encL_head_L1 d₁ Ls₁, (p3_encL_head_L0 d₂ Ls₂).1] at hh; cases hh
      | L01 =>
          cases t₂ with
          | L1 =>
              have hh := congrArg ListBlank.head heq
              rw [(p3_encL_head_L01 d₁ Ls₁).1, p3_encL_head_L1 d₂ Ls₂] at hh; cases hh
          | L0 =>
              have hh := congrArg (fun x => x.tail.head) heq
              rw [(p3_encL_head_L01 d₁ Ls₁).2, (p3_encL_head_L0 d₂ Ls₂).2] at hh; cases hh
          | L01 =>
              have hne1 : ∀ d r, Ls₁ ≠ (.L01, d) :: r := fun d r h => by subst h; simp [validCanonL] at hv₁
              have hne2 : ∀ d r, Ls₂ ≠ (.L01, d) :: r := fun d r h => by subst h; simp [validCanonL] at hv₂
              rw [p3_encL_L01, p3_encL_L01] at heq
              obtain ⟨hd, htail⟩ := p3_pow_01_eq_of_not_01 (d₁ + 1) (d₂ + 1)
                (p3_encL_not_L01_bits hne1) (p3_encL_not_L01_bits hne2) heq
              have hd' : d₁ = d₂ := by omega
              subst hd'
              rw [p3_encL_inj (p3_validCanonL_tail hv₁) (p3_validCanonL_tail hv₂) htail]
      | L0 =>
          cases t₂ with
          | L1 =>
              have hh := congrArg ListBlank.head heq
              rw [(p3_encL_head_L0 d₁ Ls₁).1, p3_encL_head_L1 d₂ Ls₂] at hh; cases hh
          | L01 =>
              have hh := congrArg (fun x => x.tail.head) heq
              rw [(p3_encL_head_L0 d₁ Ls₁).2, (p3_encL_head_L01 d₂ Ls₂).2] at hh; cases hh
          | L0 =>
              obtain ⟨d1', r1, hL1, _⟩ := p3_validCanonL_of_L0_cons hv₁
              obtain ⟨d2', r2, hL2, _⟩ := p3_validCanonL_of_L0_cons hv₂
              subst hL1; subst hL2
              rw [p3_encL_L0, p3_encL_L0] at heq
              obtain ⟨hd, htail⟩ := p3_pow_zero_eq_of_head_one (d₁ + 2) (d₂ + 2)
                (p3_encL_head_L1 d1' r1) (p3_encL_head_L1 d2' r2) heq
              have hd' : d₁ = d₂ := by omega
              subst hd'
              rw [p3_encL_inj (p3_validCanonL_tail hv₁) (p3_validCanonL_tail hv₂) htail]

private lemma p3_validCanonL_mapRToL : ∀ R, validCanonL (p3_mapRToL R) = validCanonR R
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | (t₁, _) :: (t₂, d₂) :: rest => by
      cases t₁ with
      | R01 => cases t₂ with | R01 => rfl | R0 => exact p3_validCanonL_mapRToL ((.R0, d₂) :: rest) | R1 => exact p3_validCanonL_mapRToL ((.R1, d₂) :: rest)
      | R1 => cases t₂ with | R1 => rfl | R0 => exact p3_validCanonL_mapRToL ((.R0, d₂) :: rest) | R01 => exact p3_validCanonL_mapRToL ((.R01, d₂) :: rest)
      | R0 => cases t₂ with | R1 => exact p3_validCanonL_mapRToL ((.R1, d₂) :: rest) | R0 => rfl | R01 => rfl

private lemma p3_encL_mapRToL : ∀ R, encGuardedHalf specL (p3_mapRToL R) = encGuardedHalf specR R
  | [] => rfl
  | (t, d) :: rest => by
      cases t with
      | R01 =>
          show encGuardedHalf specL ((.L01, d) :: p3_mapRToL rest) = encGuardedHalf specR ((.R01, d) :: rest)
          rw [p3_encL_L01, p3_encR_R01, p3_encL_mapRToL rest]
      | R0 =>
          show encGuardedHalf specL ((.L0, d) :: p3_mapRToL rest) = encGuardedHalf specR ((.R0, d) :: rest)
          rw [p3_encL_L0, p3_encR_R0, p3_encL_mapRToL rest]
      | R1 =>
          show encGuardedHalf specL ((.L1, d) :: p3_mapRToL rest) = encGuardedHalf specR ((.R1, d) :: rest)
          rw [p3_encL_L1, p3_encR_R1, p3_encL_mapRToL rest]

private lemma p3_encR_inj {R₁ R₂ : List (TokR × ℕ)}
    (hv₁ : validCanonR R₁ = true) (hv₂ : validCanonR R₂ = true)
    (heq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂) : R₁ = R₂ := by
  have h1 : validCanonL (p3_mapRToL R₁) = true := by rw [p3_validCanonL_mapRToL]; exact hv₁
  have h2 : validCanonL (p3_mapRToL R₂) = true := by rw [p3_validCanonL_mapRToL]; exact hv₂
  have heq' : encGuardedHalf specL (p3_mapRToL R₁) = encGuardedHalf specL (p3_mapRToL R₂) := by
    rw [p3_encL_mapRToL, p3_encL_mapRToL]; exact heq
  have hm := p3_encL_inj h1 h2 heq'
  have hinj : Function.Injective (fun r : TokR × ℕ => (p3_tokRToL r.1, r.2)) := by
    intro a b hab; injection hab with h1 h2; exact Prod.ext (p3_tokRToL_inj h1) h2
  exact (List.map_injective_iff.mpr hinj) hm

theorem audit_frame_hygiene :
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R :=
  fun s hv => audit_hygiene_core s (validCanonL_of_evalOneSidedValid hv) (validCanonR_of_evalOneSidedValid hv)

theorem coalesced_word_L_valid :
    2 ≤ (specL.word .L01).length ∧ 1 ≤ specL.stride .L01 ∧
    (0 : Fin 2) ∈ specL.word .L01 ∧ (∃ x ∈ specL.word .L01, x ≠ 0) ∧
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true →
      GuardedCoalescedWord specL .L01 s.L :=
  ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
    fun s _ => coalesced_word_L_core s.L⟩

theorem coalesced_word_R_valid :
    2 ≤ (specR.word .R01).length ∧ 1 ≤ specR.stride .R01 ∧
    (0 : Fin 2) ∈ specR.word .R01 ∧ (∃ x ∈ specR.word .R01, x ≠ 0) ∧
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true →
      GuardedCoalescedWord specR .R01 s.R :=
  ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
    fun s _ => coalesced_word_R_core s.R⟩

set_option maxHeartbeats 400000 in
theorem evalStackCfg_inj :
    ∀ s₁ s₂ : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  rintro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv₁ hv₂ heq
  have hvL₁ := validCanonL_of_evalOneSidedValid hv₁
  have hvR₁ := validCanonR_of_evalOneSidedValid hv₁
  have hvL₂ := validCanonL_of_evalOneSidedValid hv₂
  have hvR₂ := validCanonR_of_evalOneSidedValid hv₂
  have hq := congrArg Cfg.q heq
  have hm : m₁ = m₂ := by
    cases m₁ <;> cases m₂ <;> first
      | rfl
      | (simp [evalStackCfg] at hq; done)
      | skip
    · have hl := congrArg (fun c : Cfg (Fin 2) (Fin 6) => c.tape.left.head) heq
      rcases mDR0_head_L01 hv₁ with ⟨d, Ls, rfl⟩
      simp only [evalStackCfg, ListBlank.append, ListBlank.head_cons] at hl
      rw [(p3_encL_head_L01 d Ls).1] at hl; exact absurd hl (by decide)
    · have hl := congrArg (fun c : Cfg (Fin 2) (Fin 6) => c.tape.left.head) heq
      rcases mDR0_head_L01 hv₂ with ⟨d, Ls, rfl⟩
      simp only [evalStackCfg, ListBlank.append, ListBlank.head_cons] at hl
      rw [(p3_encL_head_L01 d Ls).1] at hl; exact absurd hl (by decide)
  subst hm
  have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by
    cases m₁ with
    | mBL | mFL =>
        simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq] at heq
        rcases heq with ⟨_, hhd, htl, _⟩
        rw [← ListBlank.cons_head_tail (encGuardedHalf specL L₁),
            ← ListBlank.cons_head_tail (encGuardedHalf specL L₂), hhd, htl]
    | mCL =>
        simp only [evalStackCfg, ListBlank.append, Cfg.mk.injEq, Turing.Tape.mk.injEq, ListBlank.tail_cons] at heq
        exact heq.2.2.1
    | mDR0 | mER =>
        simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq] at heq
        exact heq.2.2.1
    | mDR1 =>
        simp only [evalStackCfg, ListBlank.append, Cfg.mk.injEq, Turing.Tape.mk.injEq] at heq
        exact (p3_cons_inj_lb heq.2.2.1).2
  have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
    cases m₁ with
    | mBL | mCL | mFL =>
        simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq] at heq
        exact heq.2.2.2
    | mDR0 | mDR1 | mER =>
        simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq] at heq
        rcases heq with ⟨_, hhd, _, htl⟩
        rw [← ListBlank.cons_head_tail (encGuardedHalf specR R₁),
            ← ListBlank.cons_head_tail (encGuardedHalf specR R₂), hhd, htl]
  have hL_eq : L₁ = L₂ := p3_encL_inj hvL₁ hvL₂ hL
  have hR_eq : R₁ = R₂ := p3_encR_inj hvR₁ hvR₂ hR
  subst hL_eq; subst hR_eq; rfl

-- Section 5: Blank-Tape Entry (`init []` → `s₀` in `2` raw TM steps)
private lemma raw_AR_0_p3 (l r : ListBlank (Fin 2)) :
    step tm794 (l {{0}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{1}}> r) := by
  simp [step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private lemma raw_BR_0_p3 (l r : ListBlank (Fin 2)) :
    step tm794 (l {{1}}> ((0 : Fin 2) >> r)) = some (l <{{2}} ((1 : Fin 2) >> r)) := by
  simp [step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem init_reaches_tm794 :
    (init []) [tm794]⊢⁺ evalStackCfg s₀ := by
  refine ⟨2, by decide, ?_⟩
  have h1 : step tm794 (init []) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) := by
    have hr := raw_AR_0_p3 (default : ListBlank (Fin 2)) (default : ListBlank (Fin 2))
    rw [p3_zero_cons_default] at hr; exact hr
  have h2 : step tm794 (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) =
      some (evalStackCfg s₀) := by
    have hr := raw_BR_0_p3 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (default : ListBlank (Fin 2))
    rw [p3_zero_cons_default] at hr
    have hcfg : evalStackCfg s₀ = (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
      have h1_eq : (([1] : List (Fin 2)) ^ (1 * 0 + 1)) +> (default : ListBlank (Fin 2)) = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := rfl
      simp only [evalStackCfg, s₀, encGuardedHalf, specL, specR, ListBlank.append, h1_eq]
    rw [hcfg]; exact hr
  unfold multiStep
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, Option.bind_some, h1, h2]

-- Section 6: Kernel-Checked 6-Mode Blank-Tape Macro-Orbit Checkpoints (`s₀ .. s_166`)
private lemma iterStack_add (a b : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (h1 : iterGuardedStack stepStack a s = some s₁)
    (h2 : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack (a + b) s = some s₂ := by
  induction a generalizing s with
  | zero => cases Option.some.inj h1; rw [Nat.zero_add]; exact h2
  | succ k ih =>
      rw [show (k + 1) + b = (k + b) + 1 by omega]
      rw [GuardedStack.iterGuardedStack_succ] at h1 ⊢
      cases hs : stepStack s with
      | none => simp [hs] at h1
      | some s' => simp [hs] at h1; exact ih s' h1

private lemma iterStack_trans_eq (a b c : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hsum : a + b = c)
    (ha : iterGuardedStack stepStack a s = some s₁)
    (hb : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack c s = some s₂ := by
  rw [← hsum]; exact iterStack_add a b s s₁ s₂ ha hb

private def s_1 : GuardedStackState StackMode TokL TokR := ⟨.mDR0, [(.L01, 0)], [(.R1, 0)]⟩
private def s_2 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L0, 0), (.L1, 0)], []⟩
private def s_3 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [(.L0, 0), (.L1, 0)], []⟩
private def s_6 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L01, 0), (.L0, 0), (.L1, 0)], [(.R01, 0)]⟩
private def s_12 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.L1, 1), (.L01, 2), (.L1, 0)], [(.R1, 0)]⟩
private def s_14 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L01, 3), (.L1, 0)], [(.R01, 0)]⟩
private def s_15 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L1, 0)], [(.R01, 4)]⟩
private def s_18 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [], [(.R1, 0), (.R01, 0), (.R1, 0), (.R01, 3)]⟩
private def s_24 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 0)], [(.R01, 1), (.R0, 0), (.R1, 0), (.R01, 2)]⟩
private def s_27 : GuardedStackState StackMode TokL TokR := ⟨.mDR0, [(.L01, 3), (.L1, 0), (.L01, 2)], []⟩
private def s_33 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 1), (.L1, 0), (.L01, 2), (.L1, 0), (.L01, 2)], []⟩
private def s_39 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 2), (.L1, 0), (.L01, 2)], [(.R1, 2), (.R01, 2)]⟩
private def s_45 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [], [(.R1, 0), (.R01, 3), (.R1, 0), (.R01, 2), (.R1, 0), (.R01, 2)]⟩
private def s_46 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 0)], [(.R01, 3), (.R1, 0), (.R01, 2), (.R1, 0), (.R01, 2)]⟩
private def s_47 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 4)], [(.R1, 0), (.R01, 2), (.R1, 0), (.R01, 2)]⟩
private def s_53 : GuardedStackState StackMode TokL TokR := ⟨.mDR0, [(.L01, 0), (.L1, 0), (.L01, 5)], [(.R01, 1), (.R1, 0), (.R01, 2)]⟩
private def s_58 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.L1, 1), (.L01, 2), (.L0, 0), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 5)], [(.R1, 0)]⟩
private def s_64 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 5), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 5)], []⟩
private def s_70 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 1), (.L1, 0), (.L01, 5)], [(.R1, 2), (.R01, 6)]⟩
private def s_76 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [], [(.R1, 0), (.R01, 6), (.R1, 0), (.R01, 1), (.R1, 0), (.R01, 6)]⟩
private def s_82 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 0)], [(.R01, 7), (.R0, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 6)]⟩
private def s_88 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [(.L01, 6), (.L0, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 8)], []⟩
private def s_94 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 8)], [(.R01, 8)]⟩
private def s_100 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 8)], [(.R01, 11)]⟩
private def s_106 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [], [(.R01, 9), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 10)]⟩
private def s_112 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [], [(.R1, 0), (.R01, 10), (.R0, 0), (.R1, 1), (.R01, 10)]⟩
private def s_118 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.L1, 1), (.L01, 10), (.L0, 0), (.L1, 1), (.L01, 11)], [(.R1, 0)]⟩
private def s_124 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 13), (.L1, 1), (.L01, 11)], []⟩
private def s_130 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L0, 0), (.L1, 0), (.L01, 10)], [(.R0, 0), (.R1, 0), (.R01, 14)]⟩
private def s_136 : GuardedStackState StackMode TokL TokR := ⟨.mDR1, [(.L1, 0), (.L01, 14), (.L1, 0), (.L0, 0), (.L1, 0), (.L01, 10)], [(.R1, 0), (.R01, 0)]⟩
private def s_142 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L01, 2), (.L1, 0), (.L01, 14), (.L1, 0), (.L0, 0), (.L1, 0), (.L01, 10)], [(.R01, 0)]⟩
private def s_148 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L0, 0), (.L1, 0), (.L01, 10)], [(.R01, 0), (.R1, 0), (.R01, 14), (.R1, 0), (.R01, 2)]⟩
private def s_154 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.L01, 10)], [(.R1, 2), (.R01, 0), (.R0, 0), (.R1, 0), (.R01, 13), (.R1, 0), (.R01, 2)]⟩
private def s_160 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L01, 12)], [(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0), (.R01, 13), (.R1, 0), (.R01, 2)]⟩
private def s_166 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.L1, 1), (.L01, 0), (.L1, 0), (.L01, 13)], [(.R1, 0), (.R01, 13), (.R1, 0), (.R01, 2)]⟩
private lemma hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private lemma hop_1_2 : iterGuardedStack stepStack 1 s_1 = some s_2 := rfl
private lemma hop_2_3 : iterGuardedStack stepStack 1 s_2 = some s_3 := rfl
private lemma hop_3_6 : iterGuardedStack stepStack 3 s_3 = some s_6 := rfl
private lemma hop_6_12 : iterGuardedStack stepStack 6 s_6 = some s_12 := rfl
private lemma hop_12_14 : iterGuardedStack stepStack 2 s_12 = some s_14 := rfl
private lemma hop_14_15 : iterGuardedStack stepStack 1 s_14 = some s_15 := rfl
private lemma hop_15_18 : iterGuardedStack stepStack 3 s_15 = some s_18 := rfl
private lemma hop_18_24 : iterGuardedStack stepStack 6 s_18 = some s_24 := rfl
private lemma hop_24_27 : iterGuardedStack stepStack 3 s_24 = some s_27 := rfl
private lemma hop_27_33 : iterGuardedStack stepStack 6 s_27 = some s_33 := rfl
private lemma hop_33_39 : iterGuardedStack stepStack 6 s_33 = some s_39 := rfl
private lemma hop_39_45 : iterGuardedStack stepStack 6 s_39 = some s_45 := rfl
private lemma hop_45_46 : iterGuardedStack stepStack 1 s_45 = some s_46 := rfl
private lemma hop_46_47 : iterGuardedStack stepStack 1 s_46 = some s_47 := rfl
private lemma hop_47_53 : iterGuardedStack stepStack 6 s_47 = some s_53 := rfl
private lemma hop_53_58 : iterGuardedStack stepStack 5 s_53 = some s_58 := rfl
private lemma hop_58_64 : iterGuardedStack stepStack 6 s_58 = some s_64 := rfl
private lemma hop_64_70 : iterGuardedStack stepStack 6 s_64 = some s_70 := rfl
private lemma hop_70_76 : iterGuardedStack stepStack 6 s_70 = some s_76 := rfl
private lemma hop_76_82 : iterGuardedStack stepStack 6 s_76 = some s_82 := rfl
private lemma hop_82_88 : iterGuardedStack stepStack 6 s_82 = some s_88 := rfl
private lemma hop_88_94 : iterGuardedStack stepStack 6 s_88 = some s_94 := rfl
private lemma hop_94_100 : iterGuardedStack stepStack 6 s_94 = some s_100 := rfl
private lemma hop_100_106 : iterGuardedStack stepStack 6 s_100 = some s_106 := rfl
private lemma hop_106_112 : iterGuardedStack stepStack 6 s_106 = some s_112 := rfl
private lemma hop_112_118 : iterGuardedStack stepStack 6 s_112 = some s_118 := rfl
private lemma hop_118_124 : iterGuardedStack stepStack 6 s_118 = some s_124 := rfl
private lemma hop_124_130 : iterGuardedStack stepStack 6 s_124 = some s_130 := rfl
private lemma hop_130_136 : iterGuardedStack stepStack 6 s_130 = some s_136 := rfl
private lemma hop_136_142 : iterGuardedStack stepStack 6 s_136 = some s_142 := rfl
private lemma hop_142_148 : iterGuardedStack stepStack 6 s_142 = some s_148 := rfl
private lemma hop_148_154 : iterGuardedStack stepStack 6 s_148 = some s_154 := rfl
private lemma hop_154_160 : iterGuardedStack stepStack 6 s_154 = some s_160 := rfl
private lemma hop_160_166 : iterGuardedStack stepStack 6 s_160 = some s_166 := rfl
private lemma orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private lemma orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 := iterStack_trans_eq 1 1 2 s₀ s_1 s_2 rfl orb_1 hop_1_2
private lemma orb_3 : iterGuardedStack stepStack 3 s₀ = some s_3 := iterStack_trans_eq 2 1 3 s₀ s_2 s_3 rfl orb_2 hop_2_3
private lemma orb_6 : iterGuardedStack stepStack 6 s₀ = some s_6 := iterStack_trans_eq 3 3 6 s₀ s_3 s_6 rfl orb_3 hop_3_6
private lemma orb_12 : iterGuardedStack stepStack 12 s₀ = some s_12 := iterStack_trans_eq 6 6 12 s₀ s_6 s_12 rfl orb_6 hop_6_12
private lemma orb_14 : iterGuardedStack stepStack 14 s₀ = some s_14 := iterStack_trans_eq 12 2 14 s₀ s_12 s_14 rfl orb_12 hop_12_14
private lemma orb_15 : iterGuardedStack stepStack 15 s₀ = some s_15 := iterStack_trans_eq 14 1 15 s₀ s_14 s_15 rfl orb_14 hop_14_15
private lemma orb_18 : iterGuardedStack stepStack 18 s₀ = some s_18 := iterStack_trans_eq 15 3 18 s₀ s_15 s_18 rfl orb_15 hop_15_18
private lemma orb_24 : iterGuardedStack stepStack 24 s₀ = some s_24 := iterStack_trans_eq 18 6 24 s₀ s_18 s_24 rfl orb_18 hop_18_24
private lemma orb_27 : iterGuardedStack stepStack 27 s₀ = some s_27 := iterStack_trans_eq 24 3 27 s₀ s_24 s_27 rfl orb_24 hop_24_27
private lemma orb_33 : iterGuardedStack stepStack 33 s₀ = some s_33 := iterStack_trans_eq 27 6 33 s₀ s_27 s_33 rfl orb_27 hop_27_33
private lemma orb_39 : iterGuardedStack stepStack 39 s₀ = some s_39 := iterStack_trans_eq 33 6 39 s₀ s_33 s_39 rfl orb_33 hop_33_39
private lemma orb_45 : iterGuardedStack stepStack 45 s₀ = some s_45 := iterStack_trans_eq 39 6 45 s₀ s_39 s_45 rfl orb_39 hop_39_45
private lemma orb_46 : iterGuardedStack stepStack 46 s₀ = some s_46 := iterStack_trans_eq 45 1 46 s₀ s_45 s_46 rfl orb_45 hop_45_46
private lemma orb_47 : iterGuardedStack stepStack 47 s₀ = some s_47 := iterStack_trans_eq 46 1 47 s₀ s_46 s_47 rfl orb_46 hop_46_47
private lemma orb_53 : iterGuardedStack stepStack 53 s₀ = some s_53 := iterStack_trans_eq 47 6 53 s₀ s_47 s_53 rfl orb_47 hop_47_53
private lemma orb_58 : iterGuardedStack stepStack 58 s₀ = some s_58 := iterStack_trans_eq 53 5 58 s₀ s_53 s_58 rfl orb_53 hop_53_58
private lemma orb_64 : iterGuardedStack stepStack 64 s₀ = some s_64 := iterStack_trans_eq 58 6 64 s₀ s_58 s_64 rfl orb_58 hop_58_64
private lemma orb_70 : iterGuardedStack stepStack 70 s₀ = some s_70 := iterStack_trans_eq 64 6 70 s₀ s_64 s_70 rfl orb_64 hop_64_70
private lemma orb_76 : iterGuardedStack stepStack 76 s₀ = some s_76 := iterStack_trans_eq 70 6 76 s₀ s_70 s_76 rfl orb_70 hop_70_76
private lemma orb_82 : iterGuardedStack stepStack 82 s₀ = some s_82 := iterStack_trans_eq 76 6 82 s₀ s_76 s_82 rfl orb_76 hop_76_82
private lemma orb_88 : iterGuardedStack stepStack 88 s₀ = some s_88 := iterStack_trans_eq 82 6 88 s₀ s_82 s_88 rfl orb_82 hop_82_88
private lemma orb_94 : iterGuardedStack stepStack 94 s₀ = some s_94 := iterStack_trans_eq 88 6 94 s₀ s_88 s_94 rfl orb_88 hop_88_94
private lemma orb_100 : iterGuardedStack stepStack 100 s₀ = some s_100 := iterStack_trans_eq 94 6 100 s₀ s_94 s_100 rfl orb_94 hop_94_100
private lemma orb_106 : iterGuardedStack stepStack 106 s₀ = some s_106 := iterStack_trans_eq 100 6 106 s₀ s_100 s_106 rfl orb_100 hop_100_106
private lemma orb_112 : iterGuardedStack stepStack 112 s₀ = some s_112 := iterStack_trans_eq 106 6 112 s₀ s_106 s_112 rfl orb_106 hop_106_112
private lemma orb_118 : iterGuardedStack stepStack 118 s₀ = some s_118 := iterStack_trans_eq 112 6 118 s₀ s_112 s_118 rfl orb_112 hop_112_118
private lemma orb_124 : iterGuardedStack stepStack 124 s₀ = some s_124 := iterStack_trans_eq 118 6 124 s₀ s_118 s_124 rfl orb_118 hop_118_124
private lemma orb_130 : iterGuardedStack stepStack 130 s₀ = some s_130 := iterStack_trans_eq 124 6 130 s₀ s_124 s_130 rfl orb_124 hop_124_130
private lemma orb_136 : iterGuardedStack stepStack 136 s₀ = some s_136 := iterStack_trans_eq 130 6 136 s₀ s_130 s_136 rfl orb_130 hop_130_136
private lemma orb_142 : iterGuardedStack stepStack 142 s₀ = some s_142 := iterStack_trans_eq 136 6 142 s₀ s_136 s_142 rfl orb_136 hop_136_142
private lemma orb_148 : iterGuardedStack stepStack 148 s₀ = some s_148 := iterStack_trans_eq 142 6 148 s₀ s_142 s_148 rfl orb_142 hop_142_148
private lemma orb_154 : iterGuardedStack stepStack 154 s₀ = some s_154 := iterStack_trans_eq 148 6 154 s₀ s_148 s_154 rfl orb_148 hop_148_154
private lemma orb_160 : iterGuardedStack stepStack 160 s₀ = some s_160 := iterStack_trans_eq 154 6 160 s₀ s_154 s_160 rfl orb_154 hop_154_160
private lemma orb_166 : iterGuardedStack stepStack 166 s₀ = some s_166 := iterStack_trans_eq 160 6 166 s₀ s_160 s_166 rfl orb_160 hop_160_166

-- Section 7: Exported Orbit & Unbounded Depth / Sweep Witnesses
theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨18, 46, s_18, s_46, by decide, by decide, by decide, orb_18, orb_46,
    by decide, by decide, by decide⟩

theorem orbit_nd_growth_L_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) :=
  ⟨27, 58, s_27, s_58, by decide, by decide, by decide, orb_27, orb_58,
    by decide, by decide, by decide⟩

theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨14, s_14, s_15, by decide, orb_14, rfl,
    3, [(.L1, 0)], rfl, by decide, ⟨(.L01, 3), rfl⟩⟩

theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨46, s_46, s_47, by decide, orb_46, rfl,
    3, [(.R1, 0), (.R01, 2), (.R1, 0), (.R01, 2)], rfl, by decide, ⟨(.R01, 3), rfl⟩⟩

theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m; cases m with
  | mCL => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mDR0 => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mER => exact ⟨2, s_2, by decide, orb_2, rfl⟩
  | mDR1 => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mFL => exact ⟨6, s_6, by decide, orb_6, rfl⟩
  | mBL => exact ⟨166, s_166, by decide, orb_166, rfl⟩

def altR : ℕ → List (TokR × ℕ)
  | 0 => [(.R1, 0)]
  | k + 1 => (.R1, 0) :: (.R01, 0) :: altR k

def sDepth (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mCL, [], altR D⟩

lemma altR_len (D : ℕ) : (altR D).length = 2 * D + 1 := by
  induction D with
  | zero => rfl
  | succ k ih => simp [altR, ih]; omega

lemma altR_validCanonR : ∀ D : ℕ, validCanonR (altR D) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => altR_validCanonR (k + 1)

theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨sDepth, fun D => ⟨?_, ?_⟩⟩
  · apply evalOneSidedValid_of_parts rfl rfl rfl (altR_validCanonR D)
    cases D with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k' =>
          simp only [sDepth, altR, evalOneSidedDfa, List.take_succ_cons, List.take_zero,
            List.map_cons, List.map_nil, List.foldr_nil, dfaL, dfaSeedL]
          rfl
  · simp [sDepth, altR_len]; omega

def sSweep (D : ℕ) : GuardedStackState StackMode TokL TokR := ⟨.mDR0, [(.L01, 0)], [(.R01, D)]⟩

lemma sSweep_valid : ∀ D : ℕ, evalOneSidedValid guardSpec (sSweep D) = true
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | d + 4 => by
      apply evalOneSidedValid_of_parts rfl rfl rfl rfl
      have htag : tagWordStackCount (d + 4) = (⟨4, by decide⟩, decide ((d + 4) % 2 = 0)) := by
        simp only [tagWordStackCount, show min (d + 4) 4 = 4 by omega]
      simp only [sSweep, evalOneSidedDfa, List.take_succ_cons, List.take_nil,
        List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, dfaL, dfaSeedL, htag]
      cases decide ((d + 4) % 2 = 0) <;> rfl

lemma sSweep_step (D : ℕ) :
    stepStack (sSweep D) = some ⟨.mDR0, [(.L01, D + 1)], []⟩ := by
  simp [sSweep, stepStack, push01L]

lemma sSweep_popR (D : ℕ) :
    ∃ u pfx rest,
      (sSweep D).R = u ++ rest ∧ ([] : List (TokR × ℕ)) = pfx ++ rest ∧
      D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u := by
  refine ⟨[(.R01, D)], [], [], rfl, rfl, ?_⟩
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

end BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD
