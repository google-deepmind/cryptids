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
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE.SolutionPart0

/-!
# Frame Hygiene, Bilateral Coalescing, Global Injectivity, Nowhere-Density, & Schema Metadata
(`SolutionPart4` / `coord_hygiene.lean`) for `797:#676 / 608:#511`

Proves all non-step structural obligations for `HasOneSidedWordStackReduction target_tm`
directly over locked `SolutionPart0`:
- `wordL_inj_all`, `wordR_inj_all`, `toksL_wf_all`, `toksR_wf_all`, `valid_modes_all`, `state_eliminated_all`
- `valid_frames_all` (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`,
  `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames` on both `L` and `R`)
- `coalesced_word_L_all` (`GuardedCoalescedWord specL .LW` via `No00111`)
- `coalesced_word_R_all` (`GuardedCoalescedWord specR .RT` via `No001`)
- `evalStackCfg_inj_all` (`evalStackCfg` globally injective on `evalOneSidedValid guardSpec s = true`)
- `active_L_trulyNowhereDense` (`IsTrulyNowhereDenseFamily` on `.leftSide` via `NoFactor [0, 1, 0]`)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

-- ============================================================================
-- Section 1: Schema Metadata (`word*_inj`, `toks*_wf`, `valid_modes`, `q_elim`)
-- ============================================================================

theorem wordL_inj_all : Function.Injective specL.word := by
  intro a b h
  cases a <;> cases b <;> simp [specL] at h <;> rfl

theorem wordR_inj_all : Function.Injective specR.word := by
  intro a b h
  cases a <;> cases b <;> simp [specR] at h <;> rfl

theorem toksL_wf_all :
    ∀ t : TokL, t ∈ ([.LZ, .LO, .LW] : List TokL) ∧
      1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
      1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
      (specL.stride t = 0 → specL.offset t = 1) ∧
      ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
      (2 ≤ (specL.word t).length → ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b) := by
  intro t
  cases t with
  | LZ =>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specL] at h⟩
  | LO =>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specL] at h⟩
  | LW =>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, fun h => by simp [specL] at h,
        fun _ => ⟨(0 : Fin 2), by decide, (1 : Fin 2), by decide, by decide⟩⟩

theorem toksR_wf_all :
    ∀ t : TokR, t ∈ ([.RZ, .RO, .RT] : List TokR) ∧
      1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
      1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
      (specR.stride t = 0 → specR.offset t = 1) ∧
      ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
      (2 ≤ (specR.word t).length → ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b) := by
  intro t
  cases t with
  | RZ =>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specR] at h⟩
  | RO =>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, fun h => by simp [specR] at h⟩
  | RT =>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, fun h => by simp [specR] at h,
        fun _ => ⟨(0 : Fin 2), by decide, (1 : Fin 2), by decide, by decide⟩⟩

theorem valid_modes_all :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | rA => exact ⟨(0 : Fin 6), [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | rB => exact ⟨(1 : Fin 6), [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | lC => exact ⟨(2 : Fin 6), [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | rD => exact ⟨(3 : Fin 6), [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | lE => exact ⟨(4 : Fin 6), [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

theorem state_eliminated_all :
    ∃ q_elim : Fin 6, ∀ s : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨(5 : Fin 6), fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalStackCfg]

-- ============================================================================
-- Section 2: `validL` / `validR` Local Window Extractors & Basic Frame Hygiene
-- ============================================================================

lemma validL_head_ne {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest)) : t₁ ≠ t₂ := by
  intro heq; subst heq
  have hw := h.1
  cases rest with
  | nil => simp [checkWordStackWindows, winOkL] at hw
  | cons f₃ rest₃ => simp [checkWordStackWindows, winOkL] at hw

lemma validL_LZ_LO {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.LZ, d₁) :: (.LO, d₂) :: rest)) :
    1 ≤ d₂ ∧ (d₁ = 0 → 2 ≤ d₂) ∧ (1 ≤ d₁ → d₂ = 1) := by
  have hw := h.1
  cases rest with
  | nil =>
      simp [checkWordStackWindows, winOkL, tagWordStackCount] at hw
      rcases hw with ⟨hne0, hcond⟩
      refine ⟨by omega, fun _ => ?_, fun _ => ?_⟩
      · split at hcond <;> omega
      · split at hcond <;> omega
  | cons f₃ rest₃ =>
      simp [checkWordStackWindows, winOkL, tagWordStackCount] at hw
      rcases hw.1 with ⟨hne0, hcond⟩
      refine ⟨by omega, fun _ => ?_, fun _ => ?_⟩
      · split at hcond <;> omega
      · split at hcond <;> omega

lemma validR_head_ne {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest)) : t₁ ≠ t₂ := by
  intro heq; subst heq
  have hw := h.1
  cases rest with
  | nil => cases t₁ <;> simp [checkWordStackWindows, winOkR] at hw
  | cons f₃ rest₃ => cases t₁ <;> simp [checkWordStackWindows, winOkR] at hw

lemma validR_RZ_RO {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RZ, d₁) :: (.RO, d₂) :: rest)) : d₁ = 0 := by
  have hw := h.1
  cases rest with
  | nil =>
      simp [checkWordStackWindows, winOkR, tagWordStackCount] at hw
      omega
  | cons f₃ rest₃ =>
      simp [checkWordStackWindows, winOkR, tagWordStackCount] at hw
      have h0 := hw.1
      omega

lemma validL_merged : ∀ L : List (TokL × ℕ), validL L → GuardedMergedFrames specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specL] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, h =>
      ⟨fun h0 => by simp [specL] at h0, fun _ => validL_head_ne h,
        validL_merged ((t₂, d₂) :: rest) (validL_tail h)⟩

lemma validR_merged : ∀ R : List (TokR × ℕ), validR R → GuardedMergedFrames specR R
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specR] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, h =>
      ⟨fun h0 => by simp [specR] at h0, fun _ => validR_head_ne h,
        validR_merged ((t₂, d₂) :: rest) (validR_tail h)⟩

lemma noAdjStride0_L : ∀ L : List (TokL × ℕ), NoAdjStride0 specL L
  | [] => trivial
  | [_] => trivial
  | (_, _) :: f₂ :: rest => ⟨fun h => by simp [specL] at h, noAdjStride0_L (f₂ :: rest)⟩

lemma noAdjStride0_R : ∀ R : List (TokR × ℕ), NoAdjStride0 specR R
  | [] => trivial
  | [_] => trivial
  | (_, _) :: f₂ :: rest => ⟨fun h => by simp [specR] at h, noAdjStride0_R (f₂ :: rest)⟩

lemma validL_noTripleCommute : ∀ L : List (TokL × ℕ), validL L → NoTripleCommute specL L
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest, h => by
      refine ⟨fun ⟨hc₁, _⟩ => ?_, validL_noTripleCommute ((t₂, d₂) :: (t₃, d₃) :: rest) (validL_tail h)⟩
      have hne := validL_head_ne h
      cases t₁ <;> cases t₂ <;> first | exact hne rfl | simp [specL] at hc₁

lemma validR_noTripleCommute : ∀ R : List (TokR × ℕ), validR R → NoTripleCommute specR R
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest, h => by
      refine ⟨fun ⟨hc₁, _⟩ => ?_, validR_noTripleCommute ((t₂, d₂) :: (t₃, d₃) :: rest) (validR_tail h)⟩
      have hne := validR_head_ne h
      cases t₁ <;> cases t₂ <;> first | exact hne rfl | simp [specR] at hc₁

lemma no3DistinctNonPrimGe2_L : ∀ L : List (TokL × ℕ), No3DistinctNonPrimGe2 specL L
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨fun ⟨h1, h2, _, hne12, _, _, _⟩ => ?_,
        no3DistinctNonPrimGe2_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> simp [specL] at h1 h2; exact hne12 rfl

lemma no3DistinctNonPrimGe2_R : ∀ R : List (TokR × ℕ), No3DistinctNonPrimGe2 specR R
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨fun ⟨h1, h2, _, hne12, _, _, _⟩ => ?_,
        no3DistinctNonPrimGe2_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> simp [specR] at h1 h2; exact hne12 rfl

lemma validL_anchored : ∀ L : List (TokL × ℕ), validL L → GuardedAnchoredFrames specL L
  | [], _ => trivial
  | [(t, d)], h => by
      have ht := h.2
      cases t with
      | LZ => simp [checkWordStackTail, tailOkL] at ht
      | LO => exact Or.inl ⟨(1 : Fin 2), by simp [specL], by decide⟩
      | LW => exact Or.inl ⟨(1 : Fin 2), by simp [specL], by decide⟩
  | _ :: f₂ :: rest, h => validL_anchored (f₂ :: rest) (validL_tail h)

lemma validR_anchored : ∀ R : List (TokR × ℕ), validR R → GuardedAnchoredFrames specR R
  | [], _ => trivial
  | [(t, d)], h => by
      have ht := h.2
      cases t with
      | RZ => simp [checkWordStackTail, tailOkR] at ht
      | RO => exact Or.inl ⟨(1 : Fin 2), by simp [specR], by decide⟩
      | RT => exact Or.inl ⟨(1 : Fin 2), by simp [specR], by decide⟩
  | _ :: f₂ :: rest, h => validR_anchored (f₂ :: rest) (validR_tail h)

-- ============================================================================
-- Section 3: `NoAdjNonPrimRawNonComm` (`gsIsProperPower = false` for all pairs)
-- ============================================================================

private lemma not_pp_of_shift {w : List (Fin 2)}
    (h : ∀ p, 1 ≤ p → 2 * p ≤ w.length → p ∣ w.length →
      w.drop p ++ w.take p = w → False) :
    gsIsProperPower w = true → False := by
  intro hpp
  have hge2 : ¬ w.length < 2 := by
    intro hlt
    have hfalse : gsIsProperPower w = false := by
      unfold gsIsProperPower; simp [hlt]
    rw [hfalse] at hpp; exact Bool.false_ne_true hpp
  unfold gsIsProperPower at hpp
  simp only [hge2, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hpp
  rcases hpp with ⟨i, hi_mem, hmod, hrot⟩
  have hdvd : (i + 1) ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
  rcases hdvd with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl <;> omega
  have h2p : 2 * (i + 1) ≤ w.length := by
    calc 2 * (i + 1) = (i + 1) * 2 := Nat.mul_comm _ _
      _ ≤ (i + 1) * k := Nat.mul_le_mul_left (i + 1) hk2
      _ = w.length := hk.symm
  exact h (i + 1) (by omega) h2p ⟨k, hk⟩ hrot

private lemma rot_shift {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : p + i < w.length) :
    w[p + i]? = w[i]? := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop] at hq
  exact hq

private lemma len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [list_pow_length]; simp
private lemma len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [list_pow_length]; simp
private lemma len_pow001 (a : ℕ) : (([0, 0, 1] : List (Fin 2)) ^ a).length = 3 * a := by
  rw [list_pow_length]; simp; omega
private lemma len_pow00111 (a : ℕ) : (([0, 0, 1, 1, 1] : List (Fin 2)) ^ a).length = 5 * a := by
  rw [list_pow_length]; simp; omega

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

private lemma getElem?_pow001 (a i : ℕ) (hi : i < 3 * a) :
    (([0, 0, 1] : List (Fin 2)) ^ a)[i]? = some (if i % 3 = 2 then (1 : Fin 2) else 0) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i' + 3 =>
          change (([0, 0, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 3) % 3 = i' % 3 by omega]

private lemma getElem?_pow00111 (a i : ℕ) (hi : i < 5 * a) :
    (([0, 0, 1, 1, 1] : List (Fin 2)) ^ a)[i]? = some (if i % 5 < 2 then (0 : Fin 2) else 1) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | i' + 5 =>
          change (([0, 0, 1, 1, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 5) % 5 = i' % 5 by omega]

private lemma not_pp_0_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, len_pow0, len_pow1]
  by_cases hpa : p ≤ a
  · have h := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega,
      List.getElem?_append_right (by rw [len_pow0]),
      List.getElem?_append_left (by rw [len_pow0]; omega),
      len_pow0, getElem?_pow0 a (a - p) (by omega),
      getElem?_pow1 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [len_pow0]; omega),
      List.getElem?_append_left (by rw [len_pow0]; omega),
      len_pow0, getElem?_pow0 a 0 (by omega),
      getElem?_pow1 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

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

private lemma not_pp_0_00111 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 5 * b := by
    change ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 5 * b
    rw [List.length_append, len_pow0, len_pow00111]
  have hwL : ∀ j, j < a → w[j]? = some (0 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow0]; exact hj)]; exact getElem?_pow0 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 5 * b →
      w[j]? = some (if (j - a) % 5 < 2 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow0]; exact hj1), len_pow0]
    exact getElem?_pow00111 b (j - a) (by omega)
  have hw0 : ∀ j, j < a + 2 → w[j]? = some (0 : Fin 2) := fun j hj => by
    by_cases hja : j < a
    · exact hwL j hja
    · rw [hwR j (by omega) (by omega), if_pos (by omega)]
  by_cases hpa : p ≤ a + 2
  · have hs := rot_shift hrot (i := a + 2 - p) (by rw [hlen]; omega)
    rw [show p + (a + 2 - p) = a + 2 by omega, hwR (a + 2) (by omega) (by omega),
      if_neg (by omega), hw0 (a + 2 - p) (by omega)] at hs
    exact absurd hs (by decide)
  · rw [hlen] at h2p
    have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    have hs1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
    have hs2 := rot_shift hrot (i := 2) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwR p (by omega) (by omega), hw0 0 (by omega)] at hs0
    rw [hwR (p + 1) (by omega) (by omega), hw0 1 (by omega)] at hs1
    rw [hwR (p + 2) (by omega) (by omega), hw0 2 (by omega)] at hs2
    have hmod : ¬ (p - a) % 5 < 2 ∨ ¬ (p + 1 - a) % 5 < 2 ∨ ¬ (p + 2 - a) % 5 < 2 := by omega
    rcases hmod with hm | hm | hm
    · rw [if_neg hm] at hs0; exact absurd hs0 (by decide)
    · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
    · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)

private lemma not_pp_00111_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0, 0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 5 * a + b := by
    change ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 5 * a + b
    rw [List.length_append, len_pow00111, len_pow1]
  have hwL : ∀ j, j < 5 * a → w[j]? = some (if j % 5 < 2 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow00111]; exact hj)]
    exact getElem?_pow00111 a j hj
  have hwR : ∀ j, 5 * a ≤ j → j < 5 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow00111]; exact hj1), len_pow00111]
    exact getElem?_pow1 b (j - 5 * a) (by omega)
  have hw1 : ∀ j, 5 * a - 3 ≤ j → j < 5 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    by_cases hja : j < 5 * a
    · rw [hwL j hja, if_neg (by omega)]
    · exact hwR j (by omega) hj2
  by_cases hpa : p ≤ 5 * a - 3
  · have hs0 := rot_shift hrot (i := 5 * a - 3 - p) (by rw [hlen]; omega)
    have hs1 := rot_shift hrot (i := 5 * a - 2 - p) (by rw [hlen]; omega)
    have hs2 := rot_shift hrot (i := 5 * a - 1 - p) (by rw [hlen]; omega)
    have hs3 := rot_shift hrot (i := 5 * a - p) (by rw [hlen]; omega)
    rw [show p + (5 * a - 3 - p) = 5 * a - 3 by omega, hw1 (5 * a - 3) (by omega) (by omega),
      hwL (5 * a - 3 - p) (by omega)] at hs0
    rw [show p + (5 * a - 2 - p) = 5 * a - 2 by omega, hw1 (5 * a - 2) (by omega) (by omega),
      hwL (5 * a - 2 - p) (by omega)] at hs1
    rw [show p + (5 * a - 1 - p) = 5 * a - 1 by omega, hw1 (5 * a - 1) (by omega) (by omega),
      hwL (5 * a - 1 - p) (by omega)] at hs2
    rw [show p + (5 * a - p) = 5 * a by omega, hw1 (5 * a) (by omega) (by omega),
      hwL (5 * a - p) (by omega)] at hs3
    have hmod : (5 * a - 3 - p) % 5 < 2 ∨ (5 * a - 2 - p) % 5 < 2 ∨
        (5 * a - 1 - p) % 5 < 2 ∨ (5 * a - p) % 5 < 2 := by omega
    rcases hmod with hm | hm | hm | hm
    · rw [if_pos hm] at hs0; exact absurd hs0 (by decide)
    · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
    · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
    · rw [if_pos hm] at hs3; exact absurd hs3 (by decide)
  · rw [hlen] at h2p
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hw1 p (by omega) (by omega), hwL 0 (by omega), if_pos (by omega)] at hs
    exact absurd hs (by decide)

private lemma not_pp_1_00111 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 5 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 5 * b
    rw [List.length_append, len_pow1, len_pow00111]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 5 * b →
      w[j]? = some (if (j - a) % 5 < 2 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow00111 b (j - a) (by omega)
  by_cases hpa : p ≤ a
  · have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega, hwR a (by omega) (by omega), if_pos (by omega),
      hwL (a - p) (by omega)] at hs
    exact absurd hs (by decide)
  · rw [hlen] at h2p hdvd
    by_cases hpa1 : p = a + 1
    · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwR p (by omega) (by omega), if_pos (by omega), hwL 0 (by omega)] at hs
      exact absurd hs (by decide)
    · have hlt2 : p + a + 1 < a + 5 * b := by omega
      have hs0 := rot_shift hrot (i := a) (by rw [hlen]; omega)
      have hs1 := rot_shift hrot (i := a + 1) (by rw [hlen]; omega)
      rw [hwR a (by omega) (by omega), if_pos (by omega), hwR (p + a) (by omega) (by omega)] at hs0
      rw [hwR (a + 1) (by omega) (by omega), if_pos (by omega), hwR (p + (a + 1)) (by omega) (by omega)] at hs1
      have hp0 : (p + a - a) % 5 < 2 := by
        by_contra h; rw [if_neg h] at hs0; exact absurd hs0 (by decide)
      have hp1 : (p + (a + 1) - a) % 5 < 2 := by
        by_contra h; rw [if_neg h] at hs1; exact absurd hs1 (by decide)
      have hp5 : p % 5 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero hp5 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have ha5 : 5 ∣ a := by
        refine ⟨m * k - b, ?_⟩
        have hmk : a + 5 * b = 5 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      rcases ha5 with ⟨q, hq⟩
      have ha_ge5 : 5 ≤ a := by omega
      have h0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      have h1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      have h2 := rot_shift hrot (i := 2) (by rw [hlen]; omega)
      have h3 := rot_shift hrot (i := 3) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at h0
      rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at h1
      rw [hwR (p + 2) (by omega) (by omega), hwL 2 (by omega)] at h2
      rw [hwR (p + 3) (by omega) (by omega), hwL 3 (by omega)] at h3
      have hmod : (p - a) % 5 < 2 ∨ (p + 1 - a) % 5 < 2 ∨
          (p + 2 - a) % 5 < 2 ∨ (p + 3 - a) % 5 < 2 := by omega
      rcases hmod with hm' | hm' | hm' | hm'
      · rw [if_pos hm'] at h0; exact absurd h0 (by decide)
      · rw [if_pos hm'] at h1; exact absurd h1 (by decide)
      · rw [if_pos hm'] at h2; exact absurd h2 (by decide)
      · rw [if_pos hm'] at h3; exact absurd h3 (by decide)

private lemma not_pp_00111_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 5 * a + b := by
    change ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 5 * a + b
    rw [List.length_append, len_pow00111, len_pow0]
  have hwL : ∀ j, j < 5 * a → w[j]? = some (if j % 5 < 2 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow00111]; exact hj)]
    exact getElem?_pow00111 a j hj
  have hwR : ∀ j, 5 * a ≤ j → j < 5 * a + b → w[j]? = some (0 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow00111]; exact hj1), len_pow00111]
    exact getElem?_pow0 b (j - 5 * a) (by omega)
  by_cases hpb : p ≤ b
  · have hs := rot_shift hrot (i := 5 * a - 1) (by rw [hlen]; omega)
    rw [hwR (p + (5 * a - 1)) (by omega) (by omega), hwL (5 * a - 1) (by omega),
      if_neg (by omega)] at hs
    exact absurd hs (by decide)
  · rw [hlen] at h2p hdvd
    by_cases hpe : p = 5 * a - 1
    · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), if_neg (by omega), hwL 0 (by omega), if_pos (by omega)] at hs
      exact absurd hs (by decide)
    · have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      have hs1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL 0 (by omega), if_pos (by omega), hwL p (by omega)] at hs0
      rw [hwL 1 (by omega), if_pos (by omega), hwL (p + 1) (by omega)] at hs1
      have hp0 : p % 5 < 2 := by
        by_contra h; rw [if_neg h] at hs0; exact absurd hs0 (by decide)
      have hp1 : (p + 1) % 5 < 2 := by
        by_contra h; rw [if_neg h] at hs1; exact absurd hs1 (by decide)
      have hp5 : p % 5 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero hp5 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hb5 : 5 ∣ b := by
        refine ⟨m * k - a, ?_⟩
        have hmk : 5 * a + b = 5 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      rcases hb5 with ⟨q, hq⟩
      have hb_ge5 : 5 ≤ b := by omega
      have h0 := rot_shift hrot (i := 5 * a - p) (by rw [hlen]; omega)
      have h1 := rot_shift hrot (i := 5 * a + 1 - p) (by rw [hlen]; omega)
      have h2 := rot_shift hrot (i := 5 * a + 2 - p) (by rw [hlen]; omega)
      rw [show p + (5 * a - p) = 5 * a by omega, hwR (5 * a) (by omega) (by omega),
        hwL (5 * a - p) (by omega)] at h0
      rw [show p + (5 * a + 1 - p) = 5 * a + 1 by omega, hwR (5 * a + 1) (by omega) (by omega),
        hwL (5 * a + 1 - p) (by omega)] at h1
      rw [show p + (5 * a + 2 - p) = 5 * a + 2 by omega, hwR (5 * a + 2) (by omega) (by omega),
        hwL (5 * a + 2 - p) (by omega)] at h2
      have hmod : ¬ (5 * a - p) % 5 < 2 ∨ ¬ (5 * a + 1 - p) % 5 < 2 ∨ ¬ (5 * a + 2 - p) % 5 < 2 := by omega
      rcases hmod with hm' | hm' | hm'
      · rw [if_neg hm'] at h0; exact absurd h0 (by decide)
      · rw [if_neg hm'] at h1; exact absurd h1 (by decide)
      · rw [if_neg hm'] at h2; exact absurd h2 (by decide)

private lemma not_pp_0_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by
    change ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)).length = a + 3 * b
    rw [List.length_append, len_pow0, len_pow001]
  have hwL : ∀ j, j < a → w[j]? = some (0 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow0]; exact hj)]; exact getElem?_pow0 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 3 * b →
      w[j]? = some (if (j - a) % 3 = 2 then (1 : Fin 2) else 0) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow0]; exact hj1), len_pow0]
    exact getElem?_pow001 b (j - a) (by omega)
  have hw0 : ∀ j, j < a + 2 → w[j]? = some (0 : Fin 2) := fun j hj => by
    by_cases hja : j < a
    · exact hwL j hja
    · rw [hwR j (by omega) (by omega), if_neg (by omega)]
  by_cases hpa : p ≤ a + 2
  · have hs := rot_shift hrot (i := a + 2 - p) (by rw [hlen]; omega)
    rw [show p + (a + 2 - p) = a + 2 by omega, hwR (a + 2) (by omega) (by omega),
      if_pos (by omega), hw0 (a + 2 - p) (by omega)] at hs
    exact absurd hs (by decide)
  · rw [hlen] at h2p
    have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    have hs1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
    have hs2 := rot_shift hrot (i := 2) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwR p (by omega) (by omega), hw0 0 (by omega)] at hs0
    rw [hwR (p + 1) (by omega) (by omega), hw0 1 (by omega)] at hs1
    rw [hwR (p + 2) (by omega) (by omega), hw0 2 (by omega)] at hs2
    have hmod : (p - a) % 3 = 2 ∨ (p + 1 - a) % 3 = 2 ∨ (p + 2 - a) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · rw [if_pos hm] at hs0; exact absurd hs0 (by decide)
    · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
    · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)

private lemma not_pp_001_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by
    change ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 3 * a + b
    rw [List.length_append, len_pow001, len_pow1]
  have hwL : ∀ j, j < 3 * a → w[j]? = some (if j % 3 = 2 then (1 : Fin 2) else 0) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow001]; exact hj)]
    exact getElem?_pow001 a j hj
  have hwR : ∀ j, 3 * a ≤ j → j < 3 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow001]; exact hj1), len_pow001]
    exact getElem?_pow1 b (j - 3 * a) (by omega)
  have hw1 : ∀ j, 3 * a - 1 ≤ j → j < 3 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    by_cases hja : j < 3 * a
    · rw [hwL j hja, if_pos (by omega)]
    · exact hwR j (by omega) hj2
  by_cases hpa : p ≤ 3 * a - 1
  · have hs0 := rot_shift hrot (i := 3 * a - 1 - p) (by rw [hlen]; omega)
    have hs1 := rot_shift hrot (i := 3 * a - p) (by rw [hlen]; omega)
    rw [show p + (3 * a - 1 - p) = 3 * a - 1 by omega, hw1 (3 * a - 1) (by omega) (by omega),
      hwL (3 * a - 1 - p) (by omega)] at hs0
    rw [show p + (3 * a - p) = 3 * a by omega, hw1 (3 * a) (by omega) (by omega),
      hwL (3 * a - p) (by omega)] at hs1
    have hmod : (3 * a - 1 - p) % 3 ≠ 2 ∨ (3 * a - p) % 3 ≠ 2 := by omega
    rcases hmod with hm | hm
    · rw [if_neg hm] at hs0; exact absurd hs0 (by decide)
    · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
  · rw [hlen] at h2p
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hw1 p (by omega) (by omega), hwL 0 (by omega), if_neg (by omega)] at hs
    exact absurd hs (by decide)

private lemma not_pp_1_001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1] : List (Fin 2)) ^ b)).length = a + 3 * b
    rw [List.length_append, len_pow1, len_pow001]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 3 * b →
      w[j]? = some (if (j - a) % 3 = 2 then (1 : Fin 2) else 0) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow001 b (j - a) (by omega)
  by_cases hpa : p ≤ a
  · have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega, hwR a (by omega) (by omega), if_neg (by omega),
      hwL (a - p) (by omega)] at hs
    exact absurd hs (by decide)
  · rw [hlen] at h2p hdvd
    by_cases hpa1 : p = a + 1
    · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwR p (by omega) (by omega), if_neg (by omega), hwL 0 (by omega)] at hs
      exact absurd hs (by decide)
    · have hs0 := rot_shift hrot (i := a) (by rw [hlen]; omega)
      have hs1 := rot_shift hrot (i := a + 1) (by rw [hlen]; omega)
      rw [hwR a (by omega) (by omega), if_neg (by omega), hwR (p + a) (by omega) (by omega)] at hs0
      rw [hwR (a + 1) (by omega) (by omega), if_neg (by omega), hwR (p + (a + 1)) (by omega) (by omega)] at hs1
      have hp0 : (p + a - a) % 3 ≠ 2 := by
        intro h; rw [if_pos h] at hs0; exact absurd hs0 (by decide)
      have hp1 : (p + (a + 1) - a) % 3 ≠ 2 := by
        intro h; rw [if_pos h] at hs1; exact absurd hs1 (by decide)
      have hp3 : p % 3 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero hp3 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have ha3 : 3 ∣ a := by
        refine ⟨m * k - b, ?_⟩
        have hmk : a + 3 * b = 3 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      rcases ha3 with ⟨q, hq⟩
      have ha_ge3 : 3 ≤ a := by omega
      have h0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      have h1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at h0
      rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at h1
      have hmod : (p - a) % 3 ≠ 2 ∨ (p + 1 - a) % 3 ≠ 2 := by omega
      rcases hmod with hm' | hm'
      · rw [if_neg hm'] at h0; exact absurd h0 (by decide)
      · rw [if_neg hm'] at h1; exact absurd h1 (by decide)

private lemma not_pp_001_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by
    change ((([0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 3 * a + b
    rw [List.length_append, len_pow001, len_pow0]
  have hwL : ∀ j, j < 3 * a → w[j]? = some (if j % 3 = 2 then (1 : Fin 2) else 0) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow001]; exact hj)]
    exact getElem?_pow001 a j hj
  have hwR : ∀ j, 3 * a ≤ j → j < 3 * a + b → w[j]? = some (0 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow001]; exact hj1), len_pow001]
    exact getElem?_pow0 b (j - 3 * a) (by omega)
  by_cases hpb : p ≤ b
  · have hs := rot_shift hrot (i := 3 * a - 1) (by rw [hlen]; omega)
    rw [hwR (p + (3 * a - 1)) (by omega) (by omega), hwL (3 * a - 1) (by omega),
      if_pos (by omega)] at hs
    exact absurd hs (by decide)
  · rw [hlen] at h2p hdvd
    by_cases hpe : p = 3 * a - 1
    · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), if_pos (by omega), hwL 0 (by omega), if_neg (by omega)] at hs
      exact absurd hs (by decide)
    · have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      have hs1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL 0 (by omega), if_neg (by omega), hwL p (by omega)] at hs0
      rw [hwL 1 (by omega), if_neg (by omega), hwL (p + 1) (by omega)] at hs1
      have hp0 : p % 3 ≠ 2 := by intro h; rw [if_pos h] at hs0; exact absurd hs0 (by decide)
      have hp1 : (p + 1) % 3 ≠ 2 := by intro h; rw [if_pos h] at hs1; exact absurd hs1 (by decide)
      have hp3 : p % 3 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero hp3 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hb3 : 3 ∣ b := by
        refine ⟨m * k - a, ?_⟩
        have hmk : 3 * a + b = 3 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      rcases hb3 with ⟨q, hq⟩
      have hb_ge3 : 3 ≤ b := by omega
      have h0 := rot_shift hrot (i := 3 * a - p) (by rw [hlen]; omega)
      have h1 := rot_shift hrot (i := 3 * a + 1 - p) (by rw [hlen]; omega)
      have h2 := rot_shift hrot (i := 3 * a + 2 - p) (by rw [hlen]; omega)
      rw [show p + (3 * a - p) = 3 * a by omega, hwR (3 * a) (by omega) (by omega),
        hwL (3 * a - p) (by omega)] at h0
      rw [show p + (3 * a + 1 - p) = 3 * a + 1 by omega, hwR (3 * a + 1) (by omega) (by omega),
        hwL (3 * a + 1 - p) (by omega)] at h1
      rw [show p + (3 * a + 2 - p) = 3 * a + 2 by omega, hwR (3 * a + 2) (by omega) (by omega),
        hwL (3 * a + 2 - p) (by omega)] at h2
      have hmod : (3 * a - p) % 3 = 2 ∨ (3 * a + 1 - p) % 3 = 2 ∨ (3 * a + 2 - p) % 3 = 2 := by omega
      rcases hmod with hm' | hm' | hm'
      · rw [if_pos hm'] at h0; exact absurd h0 (by decide)
      · rw [if_pos hm'] at h1; exact absurd h1 (by decide)
      · rw [if_pos hm'] at h2; exact absurd h2 (by decide)

lemma validL_noAdjNonPrimRawNonComm :
    ∀ L : List (TokL × ℕ), NoAdjNonPrimRawNonComm specL L
  | [] => trivial
  | [_] => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      refine ⟨fun ⟨hnc, hpp⟩ => ?_, validL_noAdjNonPrimRawNonComm ((t₂, d₂) :: rest)⟩
      cases t₁ <;> cases t₂
      · exact hnc rfl
      · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
      · exact not_pp_0_00111 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
      · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
      · exact hnc rfl
      · exact not_pp_1_00111 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
      · exact not_pp_00111_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
      · exact not_pp_00111_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specL] using hpp)
      · exact hnc rfl

lemma validR_noAdjNonPrimRawNonComm :
    ∀ R : List (TokR × ℕ), NoAdjNonPrimRawNonComm specR R
  | [] => trivial
  | [_] => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      refine ⟨fun ⟨hnc, hpp⟩ => ?_, validR_noAdjNonPrimRawNonComm ((t₂, d₂) :: rest)⟩
      cases t₁ <;> cases t₂
      · exact hnc rfl
      · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
      · exact not_pp_0_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
      · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
      · exact hnc rfl
      · exact not_pp_1_001 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
      · exact not_pp_001_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
      · exact not_pp_001_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) (by simpa [specR] using hpp)
      · exact hnc rfl

theorem valid_frames_all :
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hs
  rw [evalOneSidedValid_iff] at hs
  rcases hs with ⟨_, hvL, hvR, _⟩
  exact ⟨validL_merged s.L hvL, validR_merged s.R hvR,
    noAdjStride0_L s.L, noAdjStride0_R s.R,
    validL_noTripleCommute s.L hvL, validR_noTripleCommute s.R hvR,
    validL_noAdjNonPrimRawNonComm s.L, validR_noAdjNonPrimRawNonComm s.R,
    no3DistinctNonPrimGe2_L s.L, no3DistinctNonPrimGe2_R s.R,
    validL_anchored s.L hvL, validR_anchored s.R hvR⟩

-- ============================================================================
-- Section 4: Bilateral `GuardedCoalescedWord` (`tL = .LW` via `No00111`, `tR = .RT` via `No001`)
-- ============================================================================

private lemma takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec t_w xs 0 = [] := by
  cases xs <;> rfl

private lemma takeNonTw_LZ (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.LZ, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .LW rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have h0 : takeNonTwPrefix specL .LW ((.LZ, d) :: rest) (f + 1) =
      if specL.word .LZ ≠ specL.word .LW then
        ((specL.word .LZ ^ (specL.stride .LZ * d + specL.offset .LZ)).take (f + 1)) ++
          takeNonTwPrefix specL .LW rest
            (f + 1 - ((specL.word .LZ ^ (specL.stride .LZ * d + specL.offset .LZ)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .LZ ≠ specL.word .LW)]
  have he : specL.stride .LZ * d + specL.offset .LZ = d + 1 := by change 1 * d + 1 = d + 1; omega
  rw [he]; rfl

private lemma takeNonTw_LO (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.LO, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .LW rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have h0 : takeNonTwPrefix specL .LW ((.LO, d) :: rest) (f + 1) =
      if specL.word .LO ≠ specL.word .LW then
        ((specL.word .LO ^ (specL.stride .LO * d + specL.offset .LO)).take (f + 1)) ++
          takeNonTwPrefix specL .LW rest
            (f + 1 - ((specL.word .LO ^ (specL.stride .LO * d + specL.offset .LO)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .LO ≠ specL.word .LW)]
  have he : specL.stride .LO * d + specL.offset .LO = d + 1 := by change 1 * d + 1 = d + 1; omega
  rw [he]; rfl

private lemma takeNonTw_LW (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.LW, d) :: rest) (f + 1) = [] := by
  change (if specL.word .LW ≠ specL.word .LW then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private def No00111 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 0 ∧
    xs[i + 2]? = some 1 ∧ xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1)

private lemma no00111_nil : No00111 [] :=
  fun i ⟨h0, _, _, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private lemma no00111_take {xs : List (Fin 2)} (h : No00111 xs) (n : ℕ) :
    No00111 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3, h4⟩
  by_cases hi : i + 4 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3 h4
    exact h i ⟨h0, h1, h2, h3, h4⟩
  · have hnone : (xs.take n)[i + 4]? = none :=
      List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h4; exact absurd h4 (by decide)

private lemma no00111_pow0_only (k : ℕ) : No00111 (([0] : List (Fin 2)) ^ k) := by
  intro i ⟨_, _, h2, _, _⟩
  by_cases hi : i + 2 < k
  · rw [getElem?_pow0 k (i + 2) hi] at h2; exact absurd h2 (by decide)
  · rw [List.getElem?_eq_none (by rw [len_pow0]; omega)] at h2; exact absurd h2 (by decide)

private lemma no00111_pow1 (k : ℕ) {xs : List (Fin 2)} (h : No00111 xs) :
    No00111 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih =>
      intro i ⟨h0, h1, h2, h3, h4⟩
      cases i with
      | zero => change some (1 : Fin 2) = some 0 at h0; exact absurd h0 (by decide)
      | succ j => exact ih j ⟨h0, h1, h2, h3, h4⟩

private lemma no00111_cons0_of_not0 {xs : List (Fin 2)} (h : No00111 xs)
    (hnot0 : xs[0]? ≠ some (0 : Fin 2)) :
    No00111 ((0 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2, h3, h4⟩
  cases i with
  | zero => exact hnot0 h1
  | succ j => exact h j ⟨h0, h1, h2, h3, h4⟩

private lemma no00111_pow0_of_not0_not111 (k : ℕ) {xs : List (Fin 2)} (h : No00111 xs)
    (hnot0 : xs[0]? ≠ some (0 : Fin 2))
    (hnot111 : ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1 ∧ xs[2]? = some 1)) :
    No00111 ((([0] : List (Fin 2)) ^ k) ++ xs) := by
  intro i ⟨h0, h1, h2, h3, h4⟩
  by_cases hi : i + 2 < k
  · rw [List.getElem?_append_left (by rw [len_pow0]; exact hi), getElem?_pow0 k (i + 2) hi] at h2
    exact absurd h2 (by decide)
  · by_cases hi0 : i < k
    · by_cases hi1 : i + 1 < k
      · have hik : i + 2 = k := by omega
        rw [List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0, show i + 2 - k = 0 by omega] at h2
        rw [List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0, show i + 3 - k = 1 by omega] at h3
        rw [List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0, show i + 4 - k = 2 by omega] at h4
        exact hnot111 ⟨h2, h3, h4⟩
      · have hik : i + 1 = k := by omega
        rw [List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0, show i + 1 - k = 0 by omega] at h1
        exact hnot0 h1
    · rw [List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0] at h0 h1 h2 h3 h4
      rw [show i + 1 - k = (i - k) + 1 by omega] at h1
      rw [show i + 2 - k = (i - k) + 2 by omega] at h2
      rw [show i + 3 - k = (i - k) + 3 by omega] at h3
      rw [show i + 4 - k = (i - k) + 4 by omega] at h4
      exact h (i - k) ⟨h0, h1, h2, h3, h4⟩

private lemma takeNonTw_L_not_start_0_of_LO (e : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    (takeNonTwPrefix specL .LW ((.LO, e) :: rest) f)[0]? ≠ some (0 : Fin 2) := by
  cases f with
  | zero => rw [takeNonTw_zero]; decide
  | succ f' =>
      rw [takeNonTw_LO]
      have hlen : 1 ≤ ((([1] : List (Fin 2)) ^ (e + 1)).take (f' + 1)).length := by
        rw [List.length_take, len_pow1]; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega),
        getElem?_pow1 (e + 1) 0 (by omega)]
      decide

private lemma takeNonTw_L_not_start_1_of_ne_LO :
    ∀ (rest : List (TokL × ℕ)) (f : ℕ),
      (∀ d r, rest ≠ (.LO, d) :: r) →
      (takeNonTwPrefix specL .LW rest f)[0]? ≠ some (1 : Fin 2)
  | [], f, _ => by cases f <;> simp [takeNonTwPrefix]
  | (.LO, d) :: r, _, hne => absurd rfl (hne d r)
  | (.LW, d) :: r, f, _ => by cases f with | zero => simp [takeNonTw_zero] | succ f' => rw [takeNonTw_LW]; decide
  | (.LZ, d) :: r, f, _ => by
      cases f with
      | zero => rw [takeNonTw_zero]; decide
      | succ f' =>
          rw [takeNonTw_LZ]
          have hlen : 1 ≤ ((([0] : List (Fin 2)) ^ (d + 1)).take (f' + 1)).length := by
            rw [List.length_take, len_pow0]; omega
          rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega),
            getElem?_pow0 (d + 1) 0 (by omega)]
          decide

private lemma takeNonTw_L_no00111 :
    ∀ (L : List (TokL × ℕ)) (f : ℕ), validL L → No00111 (takeNonTwPrefix specL .LW L f)
  | [], f, _ => by cases f <;> exact no00111_nil
  | (t, d) :: rest, 0, _ => by rw [takeNonTw_zero]; exact no00111_nil
  | (.LW, d) :: rest, f + 1, _ => by rw [takeNonTw_LW]; exact no00111_nil
  | (.LO, d) :: rest, f + 1, hv => by
      rw [takeNonTw_LO]
      have htake : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) =
          ([1] : List (Fin 2)) ^ (min (d + 1) (f + 1)) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < min (d + 1) (f + 1)
        · rw [List.getElem?_take_of_lt (by omega), getElem?_pow1 (d + 1) i (by omega),
            getElem?_pow1 (min (d + 1) (f + 1)) i hi]
        · rw [List.getElem?_eq_none (by rw [List.length_take, len_pow1]; omega),
            List.getElem?_eq_none (by rw [len_pow1]; omega)]
      rw [htake]
      exact no00111_pow1 _ (takeNonTw_L_no00111 rest _ (validL_tail hv))
  | (.LZ, d) :: rest, f + 1, hv => by
      rw [takeNonTw_LZ]
      have htake : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) =
          ([0] : List (Fin 2)) ^ (min (d + 1) (f + 1)) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < min (d + 1) (f + 1)
        · rw [List.getElem?_take_of_lt (by omega), getElem?_pow0 (d + 1) i (by omega),
            getElem?_pow0 (min (d + 1) (f + 1)) i hi]
        · rw [List.getElem?_eq_none (by rw [List.length_take, len_pow0]; omega),
            List.getElem?_eq_none (by rw [len_pow0]; omega)]
      generalize hf' : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = f'
      rw [htake]
      have hsub := takeNonTw_L_no00111 rest f' (validL_tail hv)
      cases rest with
      | nil =>
          have hnil : takeNonTwPrefix specL .LW [] f' = [] := by cases f' <;> rfl
          rw [hnil, List.append_nil]; exact no00111_pow0_only _
      | cons f₂ rest₂ =>
          rcases f₂ with ⟨t₂, e⟩
          cases t₂ with
          | LZ => exact absurd rfl (validL_head_ne hv)
          | LW =>
              have hnil : takeNonTwPrefix specL .LW ((.LW, e) :: rest₂) f' = [] := by
                cases f' with | zero => exact takeNonTw_zero .. | succ _ => exact takeNonTw_LW ..
              rw [hnil, List.append_nil]; exact no00111_pow0_only _
          | LO =>
              have hnot0 := takeNonTw_L_not_start_0_of_LO e rest₂ f'
              cases d with
              | zero =>
                  have hm : min (0 + 1) (f + 1) = 1 := by omega
                  rw [hm, list_pow_one]
                  exact no00111_cons0_of_not0 hsub hnot0
              | succ d' =>
                  have he1 : e = 1 := (validL_LZ_LO hv).2.2 (by omega)
                  subst he1
                  apply no00111_pow0_of_not0_not111 _ hsub hnot0
                  rintro ⟨_, _, h2⟩
                  cases f' with
                  | zero => rw [takeNonTw_zero] at h2; exact absurd h2 (by decide)
                  | succ f'' =>
                      rw [takeNonTw_LO] at h2
                      by_cases hf2 : f'' + 1 ≤ 2
                      · have hlen2 : ((([1] : List (Fin 2)) ^ (1 + 1)).take (f'' + 1)).length = f'' + 1 := by
                          rw [List.length_take, len_pow1]; omega
                        have hfsub : f'' + 1 - ((([1] : List (Fin 2)) ^ (1 + 1)).take (f'' + 1)).length = 0 := by omega
                        rw [hfsub, takeNonTw_zero, List.append_nil,
                          List.getElem?_eq_none (by rw [hlen2]; omega)] at h2
                        exact absurd h2 (by decide)
                      · have hlen2 : ((([1] : List (Fin 2)) ^ (1 + 1)).take (f'' + 1)).length = 2 := by
                          rw [List.length_take, len_pow1]; omega
                        rw [List.getElem?_append_right (by rw [hlen2]), hlen2, show 2 - 2 = 0 by omega] at h2
                        have hneLO : ∀ d₀ r₀, rest₂ ≠ (.LO, d₀) :: r₀ := by
                          intro d₀ r₀ heq; subst heq
                          exact validL_head_ne (validL_tail hv) rfl
                        exact takeNonTw_L_not_start_1_of_ne_LO rest₂ _ hneLO h2

private lemma not_LW2_infix_of_no00111 {xs : List (Fin 2)} (h : No00111 xs) :
    ¬ ((specL.word .LW ^ 2) <:+: xs) := by
  rintro ⟨a, b, hab⟩
  have h0 : xs[a.length]? = some (0 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have h1 : xs[a.length + 1]? = some (0 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega]; rfl
  have h2 : xs[a.length + 2]? = some (1 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega), show a.length + 2 - a.length = 2 by omega]; rfl
  have h3 : xs[a.length + 3]? = some (1 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega), show a.length + 3 - a.length = 3 by omega]; rfl
  have h4 : xs[a.length + 4]? = some (1 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega), show a.length + 4 - a.length = 4 by omega]; rfl
  exact h a.length ⟨h0, h1, h2, h3, h4⟩

lemma validL_coalesced : ∀ L : List (TokL × ℕ), validL L → GuardedCoalescedWord specL .LW L
  | [], _ => trivial
  | f :: rest, hv =>
      ⟨not_LW2_infix_of_no00111 (takeNonTw_L_no00111 (f :: rest) _ hv),
        validL_coalesced rest (validL_tail hv)⟩

theorem coalesced_word_L_all :
    2 ≤ (specL.word .LW).length ∧ 1 ≤ specL.stride .LW ∧
      (0 : Fin 2) ∈ specL.word .LW ∧ (∃ x ∈ specL.word .LW, x ≠ 0) ∧
      ∀ s : GuardedStackState StackMode TokL TokR,
        evalOneSidedValid guardSpec s = true → GuardedCoalescedWord specL .LW s.L :=
  ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
    fun s hs => validL_coalesced s.L ((evalOneSidedValid_iff s).mp hs).2.1⟩

-- ---- Right side (`specR`, `tR = .RT = [0, 0, 1]`): `No001` on non-`RT` prefix ----

private lemma takeNonTw_RZ (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RT ((.RZ, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .RT rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have h0 : takeNonTwPrefix specR .RT ((.RZ, d) :: rest) (f + 1) =
      if specR.word .RZ ≠ specR.word .RT then
        ((specR.word .RZ ^ (specR.stride .RZ * d + specR.offset .RZ)).take (f + 1)) ++
          takeNonTwPrefix specR .RT rest
            (f + 1 - ((specR.word .RZ ^ (specR.stride .RZ * d + specR.offset .RZ)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .RZ ≠ specR.word .RT)]
  have he : specR.stride .RZ * d + specR.offset .RZ = d + 1 := by change 1 * d + 1 = d + 1; omega
  rw [he]; rfl

private lemma takeNonTw_RO (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RT ((.RO, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .RT rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have h0 : takeNonTwPrefix specR .RT ((.RO, d) :: rest) (f + 1) =
      if specR.word .RO ≠ specR.word .RT then
        ((specR.word .RO ^ (specR.stride .RO * d + specR.offset .RO)).take (f + 1)) ++
          takeNonTwPrefix specR .RT rest
            (f + 1 - ((specR.word .RO ^ (specR.stride .RO * d + specR.offset .RO)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .RO ≠ specR.word .RT)]
  have he : specR.stride .RO * d + specR.offset .RO = d + 1 := by change 1 * d + 1 = d + 1; omega
  rw [he]; rfl

private lemma takeNonTw_RT (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RT ((.RT, d) :: rest) (f + 1) = [] := by
  change (if specR.word .RT ≠ specR.word .RT then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private def No001 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 0 ∧ xs[i + 2]? = some 1)

private lemma no001_nil : No001 [] :=
  fun i ⟨h0, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private lemma no001_pow0_only (k : ℕ) : No001 (([0] : List (Fin 2)) ^ k) := by
  intro i ⟨_, _, h2⟩
  by_cases hi : i + 2 < k
  · rw [getElem?_pow0 k (i + 2) hi] at h2; exact absurd h2 (by decide)
  · rw [List.getElem?_eq_none (by rw [len_pow0]; omega)] at h2; exact absurd h2 (by decide)

private lemma no001_pow1 (k : ℕ) {xs : List (Fin 2)} (h : No001 xs) :
    No001 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih =>
      intro i ⟨h0, h1, h2⟩
      cases i with
      | zero => change some (1 : Fin 2) = some 0 at h0; exact absurd h0 (by decide)
      | succ j => exact ih j ⟨h0, h1, h2⟩

private lemma no001_cons0_of_not0 {xs : List (Fin 2)} (h : No001 xs)
    (hnot0 : xs[0]? ≠ some (0 : Fin 2)) :
    No001 ((0 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2⟩
  cases i with
  | zero => exact hnot0 h1
  | succ j => exact h j ⟨h0, h1, h2⟩

private lemma takeNonTw_R_not_start_0_of_RO (e : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    (takeNonTwPrefix specR .RT ((.RO, e) :: rest) f)[0]? ≠ some (0 : Fin 2) := by
  cases f with
  | zero => rw [takeNonTw_zero]; decide
  | succ f' =>
      rw [takeNonTw_RO]
      have hlen : 1 ≤ ((([1] : List (Fin 2)) ^ (e + 1)).take (f' + 1)).length := by
        rw [List.length_take, len_pow1]; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega),
        getElem?_pow1 (e + 1) 0 (by omega)]
      decide

private lemma takeNonTw_R_no001 :
    ∀ (R : List (TokR × ℕ)) (f : ℕ), validR R → No001 (takeNonTwPrefix specR .RT R f)
  | [], f, _ => by cases f <;> exact no001_nil
  | (t, d) :: rest, 0, _ => by rw [takeNonTw_zero]; exact no001_nil
  | (.RT, d) :: rest, f + 1, _ => by rw [takeNonTw_RT]; exact no001_nil
  | (.RO, d) :: rest, f + 1, hv => by
      rw [takeNonTw_RO]
      have htake : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) =
          ([1] : List (Fin 2)) ^ (min (d + 1) (f + 1)) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < min (d + 1) (f + 1)
        · rw [List.getElem?_take_of_lt (by omega), getElem?_pow1 (d + 1) i (by omega),
            getElem?_pow1 (min (d + 1) (f + 1)) i hi]
        · rw [List.getElem?_eq_none (by rw [List.length_take, len_pow1]; omega),
            List.getElem?_eq_none (by rw [len_pow1]; omega)]
      rw [htake]
      exact no001_pow1 _ (takeNonTw_R_no001 rest _ (validR_tail hv))
  | (.RZ, d) :: rest, f + 1, hv => by
      rw [takeNonTw_RZ]
      have htake : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) =
          ([0] : List (Fin 2)) ^ (min (d + 1) (f + 1)) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < min (d + 1) (f + 1)
        · rw [List.getElem?_take_of_lt (by omega), getElem?_pow0 (d + 1) i (by omega),
            getElem?_pow0 (min (d + 1) (f + 1)) i hi]
        · rw [List.getElem?_eq_none (by rw [List.length_take, len_pow0]; omega),
            List.getElem?_eq_none (by rw [len_pow0]; omega)]
      generalize hf' : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = f'
      rw [htake]
      have hsub := takeNonTw_R_no001 rest f' (validR_tail hv)
      cases rest with
      | nil =>
          have hnil : takeNonTwPrefix specR .RT [] f' = [] := by cases f' <;> rfl
          rw [hnil, List.append_nil]; exact no001_pow0_only _
      | cons f₂ rest₂ =>
          rcases f₂ with ⟨t₂, e⟩
          cases t₂ with
          | RZ => exact absurd rfl (validR_head_ne hv)
          | RT =>
              have hnil : takeNonTwPrefix specR .RT ((.RT, e) :: rest₂) f' = [] := by
                cases f' with | zero => exact takeNonTw_zero .. | succ _ => exact takeNonTw_RT ..
              rw [hnil, List.append_nil]; exact no001_pow0_only _
          | RO =>
              have hd0 : d = 0 := validR_RZ_RO hv
              subst hd0
              have hm : min (0 + 1) (f + 1) = 1 := by omega
              rw [hm, list_pow_one]
              exact no001_cons0_of_not0 hsub (takeNonTw_R_not_start_0_of_RO e rest₂ f')

private lemma not_RT2_infix_of_no001 {xs : List (Fin 2)} (h : No001 xs) :
    ¬ ((specR.word .RT ^ 2) <:+: xs) := by
  rintro ⟨a, b, hab⟩
  have h0 : xs[a.length]? = some (0 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have h1 : xs[a.length + 1]? = some (0 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega), show a.length + 1 - a.length = 1 by omega]; rfl
  have h2 : xs[a.length + 2]? = some (1 : Fin 2) := by
    rw [← hab, List.append_assoc, List.getElem?_append_right (by omega), show a.length + 2 - a.length = 2 by omega]; rfl
  exact h a.length ⟨h0, h1, h2⟩

lemma validR_coalesced : ∀ R : List (TokR × ℕ), validR R → GuardedCoalescedWord specR .RT R
  | [], _ => trivial
  | f :: rest, hv =>
      ⟨not_RT2_infix_of_no001 (takeNonTw_R_no001 (f :: rest) _ hv),
        validR_coalesced rest (validR_tail hv)⟩

theorem coalesced_word_R_all :
    2 ≤ (specR.word .RT).length ∧ 1 ≤ specR.stride .RT ∧
      (0 : Fin 2) ∈ specR.word .RT ∧ (∃ x ∈ specR.word .RT, x ≠ 0) ∧
      ∀ s : GuardedStackState StackMode TokL TokR,
        evalOneSidedValid guardSpec s = true → GuardedCoalescedWord specR .RT s.R :=
  ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
    fun s hs => validR_coalesced s.R ((evalOneSidedValid_iff s).mp hs).2.2.1⟩

-- ============================================================================
-- Section 5: Global Injectivity of `encGuardedHalf specL`, `specR`, & `evalStackCfg`
-- ============================================================================

private lemma lb_nth_append_left {a : List (Fin 2)} {lb : ListBlank (Fin 2)} {i : ℕ}
    (hi : i < a.length) :
    (a +> lb).nth i = a[i] := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]
      | succ j =>
          simp only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons, List.getElem_cons_succ]
          exact ih (by simp at hi; omega)

private lemma lb_nth_append_right (a : List (Fin 2)) (lb : ListBlank (Fin 2)) (j : ℕ) :
    (a +> lb).nth (a.length + j) = lb.nth j := by
  induction a with
  | nil => simp [ListBlank.append]
  | cons x xs ih =>
      simp only [ListBlank.append, List.length_cons, show xs.length + 1 + j = (xs.length + j) + 1 by omega,
        ListBlank.nth_succ, ListBlank.tail_cons]
      exact ih

private lemma pow_append_cancel_lb (w : List (Fin 2)) (k : ℕ) {x y : ListBlank (Fin 2)}
    (h : (w ^ k) +> x = (w ^ k) +> y) : x = y := by
  have hlist : ∀ (a : List (Fin 2)) {u v : ListBlank (Fin 2)}, a +> u = a +> v → u = v := by
    intro a
    induction a with
    | nil => intro u v huv; exact huv
    | cons c cs ih =>
        intro u v huv
        exact ih (cons_inj_lb huv).2
  exact hlist (w ^ k) h

private lemma encL_exists_one :
    ∀ L : List (TokL × ℕ), validL L → L ≠ [] → ∃ i, (encGuardedHalf specL L).nth i = (1 : Fin 2)
  | [], _, hne => absurd rfl hne
  | (.LO, d) :: rest, _, _ => by
      refine ⟨0, ?_⟩
      rw [encL_LO, list_pow_succ_left, append_assoc_lb]
      simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]
  | (.LW, d) :: rest, _, _ => by
      refine ⟨2, ?_⟩
      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
        ListBlank.head_cons, ListBlank.tail_cons]
  | (.LZ, d) :: rest, hv, _ => by
      have hne : rest ≠ [] := by
        intro hnil; subst hnil
        have ht := hv.2; simp [checkWordStackTail, tailOkL] at ht
      rcases encL_exists_one rest (validL_tail hv) hne with ⟨j, hj⟩
      refine ⟨d + 1 + j, ?_⟩
      have hnth := lb_nth_append_right (([0] : List (Fin 2)) ^ (d + 1)) (encGuardedHalf specL rest) j
      rw [len_pow0] at hnth
      rw [encL_LZ, hnth]
      exact hj

private lemma encL_ne_default {L : List (TokL × ℕ)} (hv : validL L) (hne : L ≠ []) :
    encGuardedHalf specL L ≠ default := by
  intro heq
  rcases encL_exists_one L hv hne with ⟨i, hi⟩
  rw [heq] at hi
  have h0 : (default : ListBlank (Fin 2)).nth i = (0 : Fin 2) := rfl
  rw [h0] at hi
  exact absurd hi (by decide)

private lemma encL_head_zero_of_ne_LO {L : List (TokL × ℕ)} (hne : ∀ d rest, L ≠ (.LO, d) :: rest) :
    (encGuardedHalf specL L).head = (0 : Fin 2) := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LO => exact absurd rfl (hne d rest)
      | LZ => rw [encL_LZ, list_pow_succ_left, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]
      | LW => rw [encL_LW, list_pow_succ_left, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]

private lemma encL_LZ_ne_LW {d₁ d₂ : ℕ} {r₁ r₂ : List (TokL × ℕ)}
    (hv₁ : validL ((.LZ, d₁) :: r₁)) :
    encGuardedHalf specL ((.LZ, d₁) :: r₁) ≠ encGuardedHalf specL ((.LW, d₂) :: r₂) := by
  intro heq
  have hne : r₁ ≠ [] := by
    intro hnil; subst hnil; have ht := hv₁.2; simp [checkWordStackTail, tailOkL] at ht
  cases r₁ with
  | nil => exact hne rfl
  | cons f rest =>
      rcases f with ⟨t, e⟩
      cases t with
      | LZ => exact validL_head_ne hv₁ rfl
      | LW =>
          have h2L : (encGuardedHalf specL ((.LZ, d₁) :: (.LW, e) :: rest)).nth 2 = (0 : Fin 2) := by
            rw [encL_LZ, encL_LW, list_pow_succ_left ([0, 0, 1, 1, 1] : List (Fin 2)) e, append_assoc_lb, ← append_assoc_lb]
            rw [lb_nth_append_left (by rw [List.length_append, len_pow0]; simp)]
            by_cases h2 : 2 < d₁ + 1
            · rw [List.getElem_append_left (by rw [len_pow0]; exact h2)]
              have := getElem?_pow0 (d₁ + 1) 2 h2
              rw [List.getElem?_eq_getElem (by rw [len_pow0]; exact h2)] at this
              exact Option.some.inj this
            · rw [List.getElem_append_right (by rw [len_pow0]; omega)]
              have hidx : 2 - (([0] : List (Fin 2)) ^ (d₁ + 1)).length = 0 ∨
                  2 - (([0] : List (Fin 2)) ^ (d₁ + 1)).length = 1 := by rw [len_pow0]; omega
              rcases hidx with hi | hi <;> simp [hi]
          have h2R : (encGuardedHalf specL ((.LW, d₂) :: r₂)).nth 2 = (1 : Fin 2) := by
            rw [encL_LW, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          have h := congrArg (fun lb => lb.nth 2) heq
          rw [h2L, h2R] at h; exact absurd h (by decide)
      | LO =>
          have h2R : (encGuardedHalf specL ((.LW, d₂) :: r₂)).nth 2 = (1 : Fin 2) := by
            rw [encL_LW, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          have h1R : (encGuardedHalf specL ((.LW, d₂) :: r₂)).nth 1 = (0 : Fin 2) := by
            rw [encL_LW, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          have h4R : (encGuardedHalf specL ((.LW, d₂) :: r₂)).nth 4 = (1 : Fin 2) := by
            rw [encL_LW, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          cases d₁ with
          | zero =>
              have h1L : (encGuardedHalf specL ((.LZ, 0) :: (.LO, e) :: rest)).nth 1 = (1 : Fin 2) := by
                rw [encL_LZ_zero, encL_LO, list_pow_succ_left, append_assoc_lb]
                simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                  ListBlank.head_cons, ListBlank.tail_cons]
              have h := congrArg (fun lb => lb.nth 1) heq
              rw [h1L, h1R] at h; exact absurd h (by decide)
          | succ d₁' =>
              have he1 : e = 1 := (validL_LZ_LO hv₁).2.2 (by omega)
              subst he1
              cases d₁' with
              | zero =>
                  have h4L : (encGuardedHalf specL ((.LZ, 1) :: (.LO, 1) :: rest)).nth 4 = (0 : Fin 2) := by
                    rw [encL_LZ_succ, encL_LZ_zero, encL_LO_succ, encL_LO_zero]
                    simp only [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero]
                    exact encL_head_zero_of_ne_LO (fun d₀ r₀ heq' => by
                      subst heq'; exact validL_head_ne (validL_tail hv₁) rfl)
                  have h := congrArg (fun lb => lb.nth 4) heq
                  rw [h4L, h4R] at h; exact absurd h (by decide)
              | succ d₁'' =>
                  have h2L : (encGuardedHalf specL ((.LZ, d₁'' + 2) :: (.LO, 1) :: rest)).nth 2 = (0 : Fin 2) := by
                    rw [encL_LZ_succ, encL_LZ_succ, encL_LZ, list_pow_succ_left, append_assoc_lb]
                    simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]
                  have h := congrArg (fun lb => lb.nth 2) heq
                  rw [h2L, h2R] at h; exact absurd h (by decide)

theorem encL_inj :
    ∀ L₁ L₂ : List (TokL × ℕ), validL L₁ → validL L₂ →
      encGuardedHalf specL L₁ = encGuardedHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], f :: rest, _, hv₂, heq =>
      absurd heq.symm (encL_ne_default hv₂ (by simp))
  | f :: rest, [], hv₁, _, heq =>
      absurd heq (encL_ne_default hv₁ (by simp))
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv₁, hv₂, heq => by
      cases t₁ with
      | LO =>
          cases t₂ with
          | LZ =>
              have hh := congrArg ListBlank.head heq
              rw [encL_LO, list_pow_succ_left, append_assoc_lb, encL_LZ, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | LW =>
              have hh := congrArg ListBlank.head heq
              rw [encL_LO, list_pow_succ_left, append_assoc_lb, encL_LW, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | LO =>
              have hr₁0 : (encGuardedHalf specL r₁).head = (0 : Fin 2) :=
                encL_head_zero_of_ne_LO (fun d₀ r₀ h => by subst h; exact validL_head_ne hv₁ rfl)
              have hr₂0 : (encGuardedHalf specL r₂).head = (0 : Fin 2) :=
                encL_head_zero_of_ne_LO (fun d₀ r₀ h => by subst h; exact validL_head_ne hv₂ rfl)
              have hd_eq : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · rw [encL_LO, encL_LO, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega,
                    list_pow_add ([1] : List (Fin 2)) (d₁ + 1) (d₂ - d₁), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [1] (d₁ + 1) heq
                  have hh := congrArg ListBlank.head hc
                  rw [hr₁0, show d₂ - d₁ = (d₂ - d₁ - 1) + 1 by omega, list_pow_succ_left, append_assoc_lb] at hh
                  simp [ListBlank.append, ListBlank.head_cons] at hh
                · rw [encL_LO, encL_LO, show d₁ + 1 = (d₂ + 1) + (d₁ - d₂) by omega,
                    list_pow_add ([1] : List (Fin 2)) (d₂ + 1) (d₁ - d₂), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [1] (d₂ + 1) heq
                  have hh := congrArg ListBlank.head hc
                  rw [hr₂0, show d₁ - d₂ = (d₁ - d₂ - 1) + 1 by omega, list_pow_succ_left, append_assoc_lb] at hh
                  simp [ListBlank.append, ListBlank.head_cons] at hh
              subst hd_eq
              rw [encL_LO, encL_LO] at heq
              have hr := encL_inj r₁ r₂ (validL_tail hv₁) (validL_tail hv₂)
                (pow_append_cancel_lb [1] (d₁ + 1) heq)
              subst hr; rfl
      | LW =>
          cases t₂ with
          | LO =>
              have hh := congrArg ListBlank.head heq
              rw [encL_LW, list_pow_succ_left, append_assoc_lb, encL_LO, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | LZ => exact absurd heq.symm (encL_LZ_ne_LW hv₂)
          | LW =>
              have hd_eq : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · rw [encL_LW, encL_LW, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega,
                    list_pow_add ([0, 0, 1, 1, 1] : List (Fin 2)) (d₁ + 1) (d₂ - d₁), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0, 0, 1, 1, 1] (d₁ + 1) heq
                  rw [show d₂ - d₁ = (d₂ - d₁ - 1) + 1 by omega, ← encL_LW] at hc
                  cases r₁ with
                  | nil =>
                      have h2 := congrArg (fun lb => lb.nth 2) hc
                      rw [encL_LW, list_pow_succ_left, append_assoc_lb] at h2
                      simp [encL_nil, ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                        ListBlank.head_cons, ListBlank.tail_cons] at h2
                      try exact absurd h2 (by decide)
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | LW => exact validL_head_ne hv₁ rfl
                      | LZ => exact encL_LZ_ne_LW (validL_tail hv₁) hc
                      | LO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encL_LO, list_pow_succ_left, append_assoc_lb, encL_LW, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
                · rw [encL_LW, encL_LW, show d₁ + 1 = (d₂ + 1) + (d₁ - d₂) by omega,
                    list_pow_add ([0, 0, 1, 1, 1] : List (Fin 2)) (d₂ + 1) (d₁ - d₂), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0, 0, 1, 1, 1] (d₂ + 1) heq
                  rw [show d₁ - d₂ = (d₁ - d₂ - 1) + 1 by omega, ← encL_LW] at hc
                  cases r₂ with
                  | nil =>
                      have h2 := congrArg (fun lb => lb.nth 2) hc
                      rw [encL_LW, list_pow_succ_left, append_assoc_lb] at h2
                      simp [encL_nil, ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                        ListBlank.head_cons, ListBlank.tail_cons] at h2
                      try exact absurd h2 (by decide)
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | LW => exact validL_head_ne hv₂ rfl
                      | LZ => exact encL_LZ_ne_LW (validL_tail hv₂) hc.symm
                      | LO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encL_LO, list_pow_succ_left, append_assoc_lb, encL_LW, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
              subst hd_eq
              rw [encL_LW, encL_LW] at heq
              have hr := encL_inj r₁ r₂ (validL_tail hv₁) (validL_tail hv₂)
                (pow_append_cancel_lb [0, 0, 1, 1, 1] (d₁ + 1) heq)
              subst hr; rfl
      | LZ =>
          cases t₂ with
          | LO =>
              have hh := congrArg ListBlank.head heq
              rw [encL_LZ, list_pow_succ_left, append_assoc_lb, encL_LO, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | LW => exact absurd heq (encL_LZ_ne_LW hv₁)
          | LZ =>
              have hd_eq : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · rw [encL_LZ, encL_LZ, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega,
                    list_pow_add ([0] : List (Fin 2)) (d₁ + 1) (d₂ - d₁), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0] (d₁ + 1) heq
                  rw [show d₂ - d₁ = (d₂ - d₁ - 1) + 1 by omega, ← encL_LZ] at hc
                  cases r₁ with
                  | nil =>
                      have ht := hv₁.2; simp [checkWordStackTail, tailOkL] at ht
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | LZ => exact validL_head_ne hv₁ rfl
                      | LO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encL_LO, list_pow_succ_left, append_assoc_lb, encL_LZ, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
                      | LW =>
                          -- `encL ((.LW, e') :: rest) = encL ((.LZ, d₂ - d₁ - 1) :: r₂)`:
                          -- Check `r₂`: cannot be `[]` or `LZ`; if `LW` then `nth 2 = 0 ≠ 1`; if `LO` then `d₂ ≥ 1` forces `e₂ = 1`!
                          cases r₂ with
                          | nil => have ht := hv₂.2; simp [checkWordStackTail, tailOkL] at ht
                          | cons f₂ rest₂ =>
                              rcases f₂ with ⟨t₂', e₂'⟩
                              cases t₂' with
                              | LZ => exact validL_head_ne hv₂ rfl
                              | LW =>
                                  have h2L : (encGuardedHalf specL ((.LW, e') :: rest)).nth 2 = (1 : Fin 2) := by
                                    rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                    simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                      ListBlank.head_cons, ListBlank.tail_cons]
                                  have h2R : (encGuardedHalf specL ((.LZ, d₂ - d₁ - 1) :: (.LW, e₂') :: rest₂)).nth 2 = (0 : Fin 2) := by
                                    rw [encL_LZ, encL_LW, list_pow_succ_left ([0, 0, 1, 1, 1] : List (Fin 2)) e₂', append_assoc_lb, ← append_assoc_lb]
                                    rw [lb_nth_append_left (by rw [List.length_append, len_pow0]; simp)]
                                    by_cases h2 : 2 < d₂ - d₁ - 1 + 1
                                    · rw [List.getElem_append_left (by rw [len_pow0]; exact h2)]
                                      have := getElem?_pow0 (d₂ - d₁ - 1 + 1) 2 h2
                                      rw [List.getElem?_eq_getElem (by rw [len_pow0]; exact h2)] at this
                                      exact Option.some.inj this
                                    · rw [List.getElem_append_right (by rw [len_pow0]; omega)]
                                      have hidx : 2 - (([0] : List (Fin 2)) ^ (d₂ - d₁ - 1 + 1)).length = 0 ∨
                                          2 - (([0] : List (Fin 2)) ^ (d₂ - d₁ - 1 + 1)).length = 1 := by rw [len_pow0]; omega
                                      rcases hidx with hi | hi <;> simp [hi]
                                  have h := congrArg (fun lb => lb.nth 2) hc
                                  rw [h2L, h2R] at h; exact absurd h (by decide)
                              | LO =>
                                  have he2 : e₂' = 1 := (validL_LZ_LO hv₂).2.2 (by omega)
                                  subst he2
                                  have hdiff : d₂ - d₁ - 1 = 0 ∨ d₂ - d₁ - 1 = 1 ∨ 2 ≤ d₂ - d₁ - 1 := by omega
                                  rcases hdiff with h0 | h1 | h2
                                  · rw [h0] at hc
                                    have h1L : (encGuardedHalf specL ((.LW, e') :: rest)).nth 1 = (0 : Fin 2) := by
                                      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                        ListBlank.head_cons, ListBlank.tail_cons]
                                    have h1R : (encGuardedHalf specL ((.LZ, 0) :: (.LO, 1) :: rest₂)).nth 1 = (1 : Fin 2) := by
                                      rw [encL_LZ_zero, encL_LO_succ, encL_LO_zero]
                                      simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]
                                    have h := congrArg (fun lb => lb.nth 1) hc
                                    rw [h1L, h1R] at h; exact absurd h (by decide)
                                  · rw [h1] at hc
                                    have h4L : (encGuardedHalf specL ((.LW, e') :: rest)).nth 4 = (1 : Fin 2) := by
                                      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                        ListBlank.head_cons, ListBlank.tail_cons]
                                    have h4R : (encGuardedHalf specL ((.LZ, 1) :: (.LO, 1) :: rest₂)).nth 4 = (0 : Fin 2) := by
                                      rw [encL_LZ_succ, encL_LZ_zero, encL_LO_succ, encL_LO_zero]
                                      simp only [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero]
                                      exact encL_head_zero_of_ne_LO (fun d₀ r₀ heq' => by
                                        subst heq'; exact validL_head_ne (validL_tail hv₂) rfl)
                                    have h := congrArg (fun lb => lb.nth 4) hc
                                    rw [h4L, h4R] at h; exact absurd h (by decide)
                                  · have h2L : (encGuardedHalf specL ((.LW, e') :: rest)).nth 2 = (1 : Fin 2) := by
                                      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                        ListBlank.head_cons, ListBlank.tail_cons]
                                    have h2R : (encGuardedHalf specL ((.LZ, d₂ - d₁ - 1) :: (.LO, 1) :: rest₂)).nth 2 = (0 : Fin 2) := by
                                      rw [show d₂ - d₁ - 1 = (d₂ - d₁ - 3) + 2 by omega,
                                        encL_LZ_succ, encL_LZ_succ, encL_LZ, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]
                                    have h := congrArg (fun lb => lb.nth 2) hc
                                    rw [h2L, h2R] at h; exact absurd h (by decide)
                · rw [encL_LZ, encL_LZ, show d₁ + 1 = (d₂ + 1) + (d₁ - d₂) by omega,
                    list_pow_add ([0] : List (Fin 2)) (d₂ + 1) (d₁ - d₂), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0] (d₂ + 1) heq
                  rw [show d₁ - d₂ = (d₁ - d₂ - 1) + 1 by omega, ← encL_LZ] at hc
                  cases r₂ with
                  | nil =>
                      have ht := hv₂.2; simp [checkWordStackTail, tailOkL] at ht
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | LZ => exact validL_head_ne hv₂ rfl
                      | LO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encL_LO, list_pow_succ_left, append_assoc_lb, encL_LZ, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
                      | LW =>
                          cases r₁ with
                          | nil => have ht := hv₁.2; simp [checkWordStackTail, tailOkL] at ht
                          | cons f₁ rest₁ =>
                              rcases f₁ with ⟨t₁', e₁'⟩
                              cases t₁' with
                              | LZ => exact validL_head_ne hv₁ rfl
                              | LW =>
                                  have h2R : (encGuardedHalf specL ((.LW, e') :: rest)).nth 2 = (1 : Fin 2) := by
                                    rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                    simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                      ListBlank.head_cons, ListBlank.tail_cons]
                                  have h2L : (encGuardedHalf specL ((.LZ, d₁ - d₂ - 1) :: (.LW, e₁') :: rest₁)).nth 2 = (0 : Fin 2) := by
                                    rw [encL_LZ, encL_LW, list_pow_succ_left ([0, 0, 1, 1, 1] : List (Fin 2)) e₁', append_assoc_lb, ← append_assoc_lb]
                                    rw [lb_nth_append_left (by rw [List.length_append, len_pow0]; simp)]
                                    by_cases h2 : 2 < d₁ - d₂ - 1 + 1
                                    · rw [List.getElem_append_left (by rw [len_pow0]; exact h2)]
                                      have := getElem?_pow0 (d₁ - d₂ - 1 + 1) 2 h2
                                      rw [List.getElem?_eq_getElem (by rw [len_pow0]; exact h2)] at this
                                      exact Option.some.inj this
                                    · rw [List.getElem_append_right (by rw [len_pow0]; omega)]
                                      have hidx : 2 - (([0] : List (Fin 2)) ^ (d₁ - d₂ - 1 + 1)).length = 0 ∨
                                          2 - (([0] : List (Fin 2)) ^ (d₁ - d₂ - 1 + 1)).length = 1 := by rw [len_pow0]; omega
                                      rcases hidx with hi | hi <;> simp [hi]
                                  have h := congrArg (fun lb => lb.nth 2) hc
                                  rw [h2L, h2R] at h; exact absurd h (by decide)
                              | LO =>
                                  have he1 : e₁' = 1 := (validL_LZ_LO hv₁).2.2 (by omega)
                                  subst he1
                                  have hdiff : d₁ - d₂ - 1 = 0 ∨ d₁ - d₂ - 1 = 1 ∨ 2 ≤ d₁ - d₂ - 1 := by omega
                                  rcases hdiff with h0 | h1 | h2
                                  · rw [h0] at hc
                                    have h1R : (encGuardedHalf specL ((.LW, e') :: rest)).nth 1 = (0 : Fin 2) := by
                                      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                        ListBlank.head_cons, ListBlank.tail_cons]
                                    have h1L : (encGuardedHalf specL ((.LZ, 0) :: (.LO, 1) :: rest₁)).nth 1 = (1 : Fin 2) := by
                                      rw [encL_LZ_zero, encL_LO_succ, encL_LO_zero]
                                      simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]
                                    have h := congrArg (fun lb => lb.nth 1) hc
                                    rw [h1L, h1R] at h; exact absurd h (by decide)
                                  · rw [h1] at hc
                                    have h4R : (encGuardedHalf specL ((.LW, e') :: rest)).nth 4 = (1 : Fin 2) := by
                                      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                        ListBlank.head_cons, ListBlank.tail_cons]
                                    have h4L : (encGuardedHalf specL ((.LZ, 1) :: (.LO, 1) :: rest₁)).nth 4 = (0 : Fin 2) := by
                                      rw [encL_LZ_succ, encL_LZ_zero, encL_LO_succ, encL_LO_zero]
                                      simp only [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero]
                                      exact encL_head_zero_of_ne_LO (fun d₀ r₀ heq' => by
                                        subst heq'; exact validL_head_ne (validL_tail hv₁) rfl)
                                    have h := congrArg (fun lb => lb.nth 4) hc
                                    rw [h4L, h4R] at h; exact absurd h (by decide)
                                  · have h2R : (encGuardedHalf specL ((.LW, e') :: rest)).nth 2 = (1 : Fin 2) := by
                                      rw [encL_LW, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                        ListBlank.head_cons, ListBlank.tail_cons]
                                    have h2L : (encGuardedHalf specL ((.LZ, d₁ - d₂ - 1) :: (.LO, 1) :: rest₁)).nth 2 = (0 : Fin 2) := by
                                      rw [show d₁ - d₂ - 1 = (d₁ - d₂ - 3) + 2 by omega,
                                        encL_LZ_succ, encL_LZ_succ, encL_LZ, list_pow_succ_left, append_assoc_lb]
                                      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons]
                                    have h := congrArg (fun lb => lb.nth 2) hc
                                    rw [h2L, h2R] at h; exact absurd h (by decide)
              subst hd_eq
              rw [encL_LZ, encL_LZ] at heq
              have hr := encL_inj r₁ r₂ (validL_tail hv₁) (validL_tail hv₂)
                (pow_append_cancel_lb [0] (d₁ + 1) heq)
              subst hr; rfl

-- ---- Right side (`encR_inj`) ----

private lemma encR_exists_one :
    ∀ R : List (TokR × ℕ), validR R → R ≠ [] → ∃ i, (encGuardedHalf specR R).nth i = (1 : Fin 2)
  | [], _, hne => absurd rfl hne
  | (.RO, d) :: rest, _, _ => by
      refine ⟨0, ?_⟩
      rw [encR_RO, list_pow_succ_left, append_assoc_lb]
      simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]
  | (.RT, d) :: rest, _, _ => by
      refine ⟨2, ?_⟩
      rw [encR_RT, list_pow_succ_left, append_assoc_lb]
      simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
        ListBlank.head_cons, ListBlank.tail_cons]
  | (.RZ, d) :: rest, hv, _ => by
      have hne : rest ≠ [] := by
        intro hnil; subst hnil; have ht := hv.2; simp [checkWordStackTail, tailOkR] at ht
      rcases encR_exists_one rest (validR_tail hv) hne with ⟨j, hj⟩
      refine ⟨d + 1 + j, ?_⟩
      have hnth := lb_nth_append_right (([0] : List (Fin 2)) ^ (d + 1)) (encGuardedHalf specR rest) j
      rw [len_pow0] at hnth
      rw [encR_RZ, hnth]
      exact hj

private lemma encR_ne_default {R : List (TokR × ℕ)} (hv : validR R) (hne : R ≠ []) :
    encGuardedHalf specR R ≠ default := by
  intro heq
  rcases encR_exists_one R hv hne with ⟨i, hi⟩
  rw [heq] at hi
  have h0 : (default : ListBlank (Fin 2)).nth i = (0 : Fin 2) := rfl
  rw [h0] at hi; exact absurd hi (by decide)

private lemma encR_head_zero_of_ne_RO {R : List (TokR × ℕ)} (hne : ∀ d rest, R ≠ (.RO, d) :: rest) :
    (encGuardedHalf specR R).head = (0 : Fin 2) := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hne d rest)
      | RZ => rw [encR_RZ, list_pow_succ_left, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]
      | RT => rw [encR_RT, list_pow_succ_left, append_assoc_lb]; simp [ListBlank.append, ListBlank.head_cons]

private lemma encR_RZ_ne_RT {d₁ d₂ : ℕ} {r₁ r₂ : List (TokR × ℕ)}
    (hv₁ : validR ((.RZ, d₁) :: r₁)) :
    encGuardedHalf specR ((.RZ, d₁) :: r₁) ≠ encGuardedHalf specR ((.RT, d₂) :: r₂) := by
  intro heq
  cases r₁ with
  | nil => have ht := hv₁.2; simp [checkWordStackTail, tailOkR] at ht
  | cons f rest =>
      rcases f with ⟨t, e⟩
      cases t with
      | RZ => exact validR_head_ne hv₁ rfl
      | RO =>
          have hd0 : d₁ = 0 := validR_RZ_RO hv₁
          subst hd0
          have h1L : (encGuardedHalf specR ((.RZ, 0) :: (.RO, e) :: rest)).nth 1 = (1 : Fin 2) := by
            rw [encR_RZ_zero, encR_RO, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          have h1R : (encGuardedHalf specR ((.RT, d₂) :: r₂)).nth 1 = (0 : Fin 2) := by
            rw [encR_RT, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          have h := congrArg (fun lb => lb.nth 1) heq
          rw [h1L, h1R] at h; exact absurd h (by decide)
      | RT =>
          have h2L : (encGuardedHalf specR ((.RZ, d₁) :: (.RT, e) :: rest)).nth 2 = (0 : Fin 2) := by
            rw [encR_RZ, encR_RT, list_pow_succ_left ([0, 0, 1] : List (Fin 2)) e, append_assoc_lb, ← append_assoc_lb]
            rw [lb_nth_append_left (by rw [List.length_append, len_pow0]; simp)]
            by_cases h2 : 2 < d₁ + 1
            · rw [List.getElem_append_left (by rw [len_pow0]; exact h2)]
              have := getElem?_pow0 (d₁ + 1) 2 h2
              rw [List.getElem?_eq_getElem (by rw [len_pow0]; exact h2)] at this
              exact Option.some.inj this
            · rw [List.getElem_append_right (by rw [len_pow0]; omega)]
              have hidx : 2 - (([0] : List (Fin 2)) ^ (d₁ + 1)).length = 0 ∨
                  2 - (([0] : List (Fin 2)) ^ (d₁ + 1)).length = 1 := by rw [len_pow0]; omega
              rcases hidx with hi | hi <;> simp [hi]
          have h2R : (encGuardedHalf specR ((.RT, d₂) :: r₂)).nth 2 = (1 : Fin 2) := by
            rw [encR_RT, list_pow_succ_left, append_assoc_lb]
            simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
              ListBlank.head_cons, ListBlank.tail_cons]
          have h := congrArg (fun lb => lb.nth 2) heq
          rw [h2L, h2R] at h; exact absurd h (by decide)

theorem encR_inj :
    ∀ R₁ R₂ : List (TokR × ℕ), validR R₁ → validR R₂ →
      encGuardedHalf specR R₁ = encGuardedHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], f :: rest, _, hv₂, heq => absurd heq.symm (encR_ne_default hv₂ (by simp))
  | f :: rest, [], hv₁, _, heq => absurd heq (encR_ne_default hv₁ (by simp))
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv₁, hv₂, heq => by
      cases t₁ with
      | RO =>
          cases t₂ with
          | RZ =>
              have hh := congrArg ListBlank.head heq
              rw [encR_RO, list_pow_succ_left, append_assoc_lb, encR_RZ, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | RT =>
              have hh := congrArg ListBlank.head heq
              rw [encR_RO, list_pow_succ_left, append_assoc_lb, encR_RT, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | RO =>
              have hr₁0 : (encGuardedHalf specR r₁).head = (0 : Fin 2) :=
                encR_head_zero_of_ne_RO (fun d₀ r₀ h => by subst h; exact validR_head_ne hv₁ rfl)
              have hr₂0 : (encGuardedHalf specR r₂).head = (0 : Fin 2) :=
                encR_head_zero_of_ne_RO (fun d₀ r₀ h => by subst h; exact validR_head_ne hv₂ rfl)
              have hd_eq : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · rw [encR_RO, encR_RO, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega,
                    list_pow_add ([1] : List (Fin 2)) (d₁ + 1) (d₂ - d₁), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [1] (d₁ + 1) heq
                  have hh := congrArg ListBlank.head hc
                  rw [hr₁0, show d₂ - d₁ = (d₂ - d₁ - 1) + 1 by omega, list_pow_succ_left, append_assoc_lb] at hh
                  simp [ListBlank.append, ListBlank.head_cons] at hh
                · rw [encR_RO, encR_RO, show d₁ + 1 = (d₂ + 1) + (d₁ - d₂) by omega,
                    list_pow_add ([1] : List (Fin 2)) (d₂ + 1) (d₁ - d₂), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [1] (d₂ + 1) heq
                  have hh := congrArg ListBlank.head hc
                  rw [hr₂0, show d₁ - d₂ = (d₁ - d₂ - 1) + 1 by omega, list_pow_succ_left, append_assoc_lb] at hh
                  simp [ListBlank.append, ListBlank.head_cons] at hh
              subst hd_eq
              rw [encR_RO, encR_RO] at heq
              have hr := encR_inj r₁ r₂ (validR_tail hv₁) (validR_tail hv₂)
                (pow_append_cancel_lb [1] (d₁ + 1) heq)
              subst hr; rfl
      | RT =>
          cases t₂ with
          | RO =>
              have hh := congrArg ListBlank.head heq
              rw [encR_RT, list_pow_succ_left, append_assoc_lb, encR_RO, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | RZ => exact absurd heq.symm (encR_RZ_ne_RT hv₂)
          | RT =>
              have hd_eq : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · rw [encR_RT, encR_RT, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega,
                    list_pow_add ([0, 0, 1] : List (Fin 2)) (d₁ + 1) (d₂ - d₁), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0, 0, 1] (d₁ + 1) heq
                  rw [show d₂ - d₁ = (d₂ - d₁ - 1) + 1 by omega, ← encR_RT] at hc
                  cases r₁ with
                  | nil =>
                      have h2 := congrArg (fun lb => lb.nth 2) hc
                      rw [encR_RT, list_pow_succ_left, append_assoc_lb] at h2
                      simp [encR_nil, ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                        ListBlank.head_cons, ListBlank.tail_cons] at h2
                      try exact absurd h2 (by decide)
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | RT => exact validR_head_ne hv₁ rfl
                      | RZ => exact encR_RZ_ne_RT (validR_tail hv₁) hc
                      | RO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encR_RO, list_pow_succ_left, append_assoc_lb, encR_RT, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
                · rw [encR_RT, encR_RT, show d₁ + 1 = (d₂ + 1) + (d₁ - d₂) by omega,
                    list_pow_add ([0, 0, 1] : List (Fin 2)) (d₂ + 1) (d₁ - d₂), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0, 0, 1] (d₂ + 1) heq
                  rw [show d₁ - d₂ = (d₁ - d₂ - 1) + 1 by omega, ← encR_RT] at hc
                  cases r₂ with
                  | nil =>
                      have h2 := congrArg (fun lb => lb.nth 2) hc
                      rw [encR_RT, list_pow_succ_left, append_assoc_lb] at h2
                      simp [encR_nil, ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                        ListBlank.head_cons, ListBlank.tail_cons] at h2
                      try exact absurd h2 (by decide)
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | RT => exact validR_head_ne hv₂ rfl
                      | RZ => exact encR_RZ_ne_RT (validR_tail hv₂) hc.symm
                      | RO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encR_RO, list_pow_succ_left, append_assoc_lb, encR_RT, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
              subst hd_eq
              rw [encR_RT, encR_RT] at heq
              have hr := encR_inj r₁ r₂ (validR_tail hv₁) (validR_tail hv₂)
                (pow_append_cancel_lb [0, 0, 1] (d₁ + 1) heq)
              subst hr; rfl
      | RZ =>
          cases t₂ with
          | RO =>
              have hh := congrArg ListBlank.head heq
              rw [encR_RZ, list_pow_succ_left, append_assoc_lb, encR_RO, list_pow_succ_left, append_assoc_lb] at hh
              simp [ListBlank.append, ListBlank.head_cons] at hh
          | RT => exact absurd heq (encR_RZ_ne_RT hv₁)
          | RZ =>
              have hd_eq : d₁ = d₂ := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · rw [encR_RZ, encR_RZ, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega,
                    list_pow_add ([0] : List (Fin 2)) (d₁ + 1) (d₂ - d₁), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0] (d₁ + 1) heq
                  rw [show d₂ - d₁ = (d₂ - d₁ - 1) + 1 by omega, ← encR_RZ] at hc
                  cases r₁ with
                  | nil => have ht := hv₁.2; simp [checkWordStackTail, tailOkR] at ht
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | RZ => exact validR_head_ne hv₁ rfl
                      | RO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encR_RO, list_pow_succ_left, append_assoc_lb, encR_RZ, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
                      | RT =>
                          cases r₂ with
                          | nil => have ht := hv₂.2; simp [checkWordStackTail, tailOkR] at ht
                          | cons f₂ rest₂ =>
                              rcases f₂ with ⟨t₂', e₂'⟩
                              cases t₂' with
                              | RZ => exact validR_head_ne hv₂ rfl
                              | RO =>
                                  have hd20 : d₂ = 0 := validR_RZ_RO hv₂
                                  omega
                              | RT =>
                                  have h2L : (encGuardedHalf specR ((.RT, e') :: rest)).nth 2 = (1 : Fin 2) := by
                                    rw [encR_RT, list_pow_succ_left, append_assoc_lb]
                                    simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                      ListBlank.head_cons, ListBlank.tail_cons]
                                  have h2R : (encGuardedHalf specR ((.RZ, d₂ - d₁ - 1) :: (.RT, e₂') :: rest₂)).nth 2 = (0 : Fin 2) := by
                                    rw [encR_RZ, encR_RT, list_pow_succ_left ([0, 0, 1] : List (Fin 2)) e₂', append_assoc_lb, ← append_assoc_lb]
                                    rw [lb_nth_append_left (by rw [List.length_append, len_pow0]; simp)]
                                    by_cases h2 : 2 < d₂ - d₁ - 1 + 1
                                    · rw [List.getElem_append_left (by rw [len_pow0]; exact h2)]
                                      have := getElem?_pow0 (d₂ - d₁ - 1 + 1) 2 h2
                                      rw [List.getElem?_eq_getElem (by rw [len_pow0]; exact h2)] at this
                                      exact Option.some.inj this
                                    · rw [List.getElem_append_right (by rw [len_pow0]; omega)]
                                      have hidx : 2 - (([0] : List (Fin 2)) ^ (d₂ - d₁ - 1 + 1)).length = 0 ∨
                                          2 - (([0] : List (Fin 2)) ^ (d₂ - d₁ - 1 + 1)).length = 1 := by rw [len_pow0]; omega
                                      rcases hidx with hi | hi <;> simp [hi]
                                  have h := congrArg (fun lb => lb.nth 2) hc
                                  rw [h2L, h2R] at h; exact absurd h (by decide)
                · rw [encR_RZ, encR_RZ, show d₁ + 1 = (d₂ + 1) + (d₁ - d₂) by omega,
                    list_pow_add ([0] : List (Fin 2)) (d₂ + 1) (d₁ - d₂), append_assoc_lb] at heq
                  have hc := pow_append_cancel_lb [0] (d₂ + 1) heq
                  rw [show d₁ - d₂ = (d₁ - d₂ - 1) + 1 by omega, ← encR_RZ] at hc
                  cases r₂ with
                  | nil => have ht := hv₂.2; simp [checkWordStackTail, tailOkR] at ht
                  | cons f rest =>
                      rcases f with ⟨t', e'⟩
                      cases t' with
                      | RZ => exact validR_head_ne hv₂ rfl
                      | RO =>
                          have hh := congrArg ListBlank.head hc
                          rw [encR_RO, list_pow_succ_left, append_assoc_lb, encR_RZ, list_pow_succ_left, append_assoc_lb] at hh
                          simp [ListBlank.append, ListBlank.head_cons] at hh
                      | RT =>
                          cases r₁ with
                          | nil => have ht := hv₁.2; simp [checkWordStackTail, tailOkR] at ht
                          | cons f₁ rest₁ =>
                              rcases f₁ with ⟨t₁', e₁'⟩
                              cases t₁' with
                              | RZ => exact validR_head_ne hv₁ rfl
                              | RO =>
                                  have hd10 : d₁ = 0 := validR_RZ_RO hv₁
                                  omega
                              | RT =>
                                  have h2R : (encGuardedHalf specR ((.RT, e') :: rest)).nth 2 = (1 : Fin 2) := by
                                    rw [encR_RT, list_pow_succ_left, append_assoc_lb]
                                    simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero,
                                      ListBlank.head_cons, ListBlank.tail_cons]
                                  have h2L : (encGuardedHalf specR ((.RZ, d₁ - d₂ - 1) :: (.RT, e₁') :: rest₁)).nth 2 = (0 : Fin 2) := by
                                    rw [encR_RZ, encR_RT, list_pow_succ_left ([0, 0, 1] : List (Fin 2)) e₁', append_assoc_lb, ← append_assoc_lb]
                                    rw [lb_nth_append_left (by rw [List.length_append, len_pow0]; simp)]
                                    by_cases h2 : 2 < d₁ - d₂ - 1 + 1
                                    · rw [List.getElem_append_left (by rw [len_pow0]; exact h2)]
                                      have := getElem?_pow0 (d₁ - d₂ - 1 + 1) 2 h2
                                      rw [List.getElem?_eq_getElem (by rw [len_pow0]; exact h2)] at this
                                      exact Option.some.inj this
                                    · rw [List.getElem_append_right (by rw [len_pow0]; omega)]
                                      have hidx : 2 - (([0] : List (Fin 2)) ^ (d₁ - d₂ - 1 + 1)).length = 0 ∨
                                          2 - (([0] : List (Fin 2)) ^ (d₁ - d₂ - 1 + 1)).length = 1 := by rw [len_pow0]; omega
                                      rcases hidx with hi | hi <;> simp [hi]
                                  have h := congrArg (fun lb => lb.nth 2) hc
                                  rw [h2L, h2R] at h; exact absurd h (by decide)
              subst hd_eq
              rw [encR_RZ, encR_RZ] at heq
              have hr := encR_inj r₁ r₂ (validR_tail hv₁) (validR_tail hv₂)
                (pow_append_cancel_lb [0] (d₁ + 1) heq)
              subst hr; rfl

private lemma lb_ext_from_head_tail {x y : ListBlank (Fin 2)}
    (hh : x.head = y.head) (ht : x.tail = y.tail) : x = y := by
  apply ListBlank.ext; intro i
  cases i with
  | zero => simpa [ListBlank.nth_zero] using hh
  | succ k => simpa [ListBlank.nth_succ] using congrArg (fun z => z.nth k) ht

theorem evalStackCfg_inj_all :
    ∀ s₁ s₂ : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s₁ = true →
      evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ hs₁ hs₂ heq
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  have hv₁ := (evalOneSidedValid_iff ⟨m₁, L₁, R₁⟩).mp hs₁
  have hv₂ := (evalOneSidedValid_iff ⟨m₂, L₂, R₂⟩).mp hs₂
  have hq : (evalStackCfg ⟨m₁, L₁, R₁⟩).q = (evalStackCfg ⟨m₂, L₂, R₂⟩).q :=
    congrArg Cfg.q heq
  have hm : m₁ = m₂ := by
    cases m₁ <;> cases m₂ <;> simp [evalStackCfg] at hq <;> rfl
  subst hm
  have hL_eq : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by
    cases m₁ with
    | rA | rB | rD =>
        have ht := congrArg (fun c => c.tape.left) heq
        simpa [evalStackCfg] using ht
    | lC | lE =>
        exact lb_ext_from_head_tail
          (by simpa [evalStackCfg] using congrArg (fun c => c.tape.head) heq)
          (by simpa [evalStackCfg] using congrArg (fun c => c.tape.left) heq)
  have hR_eq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
    cases m₁ with
    | rA | rB | rD =>
        exact lb_ext_from_head_tail
          (by simpa [evalStackCfg] using congrArg (fun c => c.tape.head) heq)
          (by simpa [evalStackCfg] using congrArg (fun c => c.tape.right) heq)
    | lC | lE =>
        have ht := congrArg (fun c => c.tape.right) heq
        simpa [evalStackCfg] using ht
  have hL := encL_inj L₁ L₂ hv₁.2.1 hv₂.2.1 hL_eq
  have hR := encR_inj R₁ R₂ hv₁.2.2.1 hv₂.2.2.1 hR_eq
  subst hL; subst hR; rfl

-- ============================================================================
-- Section 6: One-Sided `IsTrulyNowhereDenseFamily` (`NoFactor [0, 1, 0]` on `L`)
-- ============================================================================

def No010LB (lb : ListBlank (Fin 2)) : Prop :=
  ∀ n : ℕ, ¬ (lb.nth n = (0 : Fin 2) ∧ lb.nth (n + 1) = 1 ∧ lb.nth (n + 2) = 0)

private lemma no010LB_default : No010LB (default : ListBlank (Fin 2)) := by
  intro n ⟨_, h1, _⟩
  have h0 : (default : ListBlank (Fin 2)).nth (n + 1) = (0 : Fin 2) := rfl
  rw [h0] at h1; exact absurd h1 (by decide)

private lemma no010LB_cons1 {lb : ListBlank (Fin 2)} (h : No010LB lb) :
    No010LB ((1 : Fin 2) >> lb) := by
  intro n ⟨h0, h1, h2⟩
  cases n with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons] at h0
  | succ k =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0 h1 h2
      exact h k ⟨h0, h1, h2⟩

private lemma no010LB_pow1 (k : ℕ) {lb : ListBlank (Fin 2)} (h : No010LB lb) :
    No010LB ((([1] : List (Fin 2)) ^ k) +> lb) := by
  induction k with
  | zero => exact h
  | succ _ ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      exact no010LB_cons1 ih

private lemma no010LB_LW_one {lb : ListBlank (Fin 2)} (h : No010LB lb) :
    No010LB (([0, 0, 1, 1, 1] : List (Fin 2)) +> lb) := by
  intro n ⟨h0, h1, h2⟩
  match n with
  | 0 => simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h1
  | 1 => simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h2
  | 2 => simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h0
  | 3 => simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h0
  | 4 => simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h0
  | k + 5 =>
      have hnth : ∀ j, (([0, 0, 1, 1, 1] : List (Fin 2)) +> lb).nth (5 + j) = lb.nth j :=
        fun j => lb_nth_append_right [0, 0, 1, 1, 1] lb j
      rw [show k + 5 = 5 + k by omega, hnth] at h0
      rw [show k + 5 + 1 = 5 + (k + 1) by omega, hnth] at h1
      rw [show k + 5 + 2 = 5 + (k + 2) by omega, hnth] at h2
      exact h k ⟨h0, h1, h2⟩

private lemma no010LB_powLW (k : ℕ) {lb : ListBlank (Fin 2)} (h : No010LB lb) :
    No010LB ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> lb) := by
  induction k with
  | zero => exact h
  | succ _ ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      exact no010LB_LW_one ih

private lemma no010LB_pow0_of_not10 (k : ℕ) {lb : ListBlank (Fin 2)} (h : No010LB lb)
    (hhead : ¬ (lb.nth 0 = (1 : Fin 2) ∧ lb.nth 1 = 0)) :
    No010LB ((([0] : List (Fin 2)) ^ k) +> lb) := by
  induction k with
  | zero => exact h
  | succ m ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      intro n ⟨h0, h1, h2⟩
      simp only [ListBlank.append] at h0 h1 h2
      cases n with
      | zero =>
          rw [ListBlank.nth_succ, ListBlank.tail_cons] at h1 h2
          cases m with
          | zero => exact hhead ⟨h1, h2⟩
          | succ m' =>
              rw [list_pow_succ_left, append_assoc_lb] at h1
              simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons] at h1
      | succ j =>
          rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0 h1 h2
          exact ih j ⟨h0, h1, h2⟩

theorem encL_no010 : ∀ L : List (TokL × ℕ), validL L → No010LB (encGuardedHalf specL L)
  | [], _ => no010LB_default
  | (.LO, d) :: rest, hv => by
      rw [encL_LO]; exact no010LB_pow1 (d + 1) (encL_no010 rest (validL_tail hv))
  | (.LW, d) :: rest, hv => by
      rw [encL_LW]; exact no010LB_powLW (d + 1) (encL_no010 rest (validL_tail hv))
  | (.LZ, d) :: rest, hv => by
      rw [encL_LZ]
      apply no010LB_pow0_of_not10 (d + 1) (encL_no010 rest (validL_tail hv))
      rintro ⟨h0, h1⟩
      cases rest with
      | nil => have ht := hv.2; simp [checkWordStackTail, tailOkL] at ht
      | cons f rest₂ =>
          rcases f with ⟨t, e⟩
          cases t with
          | LZ => exact validL_head_ne hv rfl
          | LW =>
              rw [encL_LW, list_pow_succ_left, append_assoc_lb] at h0
              simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons] at h0
          | LO =>
              have he1 : 1 ≤ e := (validL_LZ_LO hv).1
              rw [show e = (e - 1) + 1 by omega, encL_LO_succ, encL_LO, list_pow_succ_left, append_assoc_lb] at h1
              simp [ListBlank.append, ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h1

theorem active_L_trulyNowhereDense :
    IsTrulyNowhereDenseFamily
      (fun s : GuardedStackState StackMode TokL TokR => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  intro _ _ n
  refine ⟨[(0 : Fin 2), 1, 0], by decide, fun s' hs' ⟨_, hext⟩ => ?_⟩
  have hno := encL_no010 s'.L ((evalOneSidedValid_iff s').mp hs').2.1
  have h0 : (encGuardedHalf specL s'.L).nth n = (0 : Fin 2) := by
    simpa using hext 0 (by decide)
  have h1 : (encGuardedHalf specL s'.L).nth (n + 1) = (1 : Fin 2) := by
    simpa using hext 1 (by decide)
  have h2 : (encGuardedHalf specL s'.L).nth (n + 2) = (0 : Fin 2) := by
    simpa using hext 2 (by decide)
  exact hno n ⟨h0, h1, h2⟩

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
