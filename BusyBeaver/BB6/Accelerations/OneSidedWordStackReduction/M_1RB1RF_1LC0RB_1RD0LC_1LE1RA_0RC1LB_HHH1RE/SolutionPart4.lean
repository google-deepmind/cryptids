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
# Disjoint Right-A Sweep Shard (`SolutionPart7`) for `797:#676 / 608:#511`

Proves `step_sound_rA` (all `.rA` branches including `stepRE (pushLO 2 L) Rt` on `tm676`)
against locked `SolutionPart0` (`~/memory/team/shards/m676/has_one_sided_word_stack_reduction_part0.lean`),
offloading `.rA` from `SolutionPart1`.
All helper lemmas are `private` so `SolutionPart7` exports ONLY `step_sound_rA` (zero collisions).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

-- ============================================================================
-- Section 1: Private `validL` / `validR` Preservation Helpers
-- ============================================================================

private lemma validL_cons_of {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (hrest : validL rest)
    (hwin : match rest with
      | [] => True
      | [f₂] => winOkL (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2) none = true
      | f₂ :: f₃ :: _ =>
          winOkL (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2)
            (some (f₃.1, tagWordStackCount f₃.2)) = true)
    (htail : rest = [] → tailOkL (f.1, tagWordStackCount f.2) = true) :
    validL (f :: rest) := by
  constructor
  · cases rest with
    | nil => rfl
    | cons f₂ rest₂ =>
        cases rest₂ with
        | nil => simpa [checkWordStackWindows] using hwin
        | cons f₃ rest₃ =>
            simp only [checkWordStackWindows, Bool.and_eq_true]
            exact ⟨hwin, hrest.1⟩
  · cases rest with
    | nil => exact htail rfl
    | cons f₂ rest₂ => simpa [checkWordStackTail] using hrest.2

private lemma validR_cons_of {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (hrest : validR rest)
    (hwin : match rest with
      | [] => True
      | [f₂] => winOkR (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2) none = true
      | f₂ :: f₃ :: _ =>
          winOkR (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2)
            (some (f₃.1, tagWordStackCount f₃.2)) = true)
    (htail : rest = [] → tailOkR (f.1, tagWordStackCount f.2) = true) :
    validR (f :: rest) := by
  constructor
  · cases rest with
    | nil => rfl
    | cons f₂ rest₂ =>
        cases rest₂ with
        | nil => simpa [checkWordStackWindows] using hwin
        | cons f₃ rest₃ =>
            simp only [checkWordStackWindows, Bool.and_eq_true]
            exact ⟨hwin, hrest.1⟩
  · cases rest with
    | nil => exact htail rfl
    | cons f₂ rest₂ => simpa [checkWordStackTail] using hrest.2

private lemma validL_head_win {f₁ f₂ : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validL (f₁ :: f₂ :: rest)) :
    match rest with
    | [] => winOkL (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2) none = true
    | f₃ :: _ =>
        winOkL (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2)
          (some (f₃.1, tagWordStackCount f₃.2)) = true := by
  cases rest with
  | nil => simpa [validL, checkWordStackWindows] using h.1
  | cons f₃ rest₃ =>
      have hw := h.1
      simp only [checkWordStackWindows, Bool.and_eq_true] at hw
      exact hw.1

private lemma validR_head_win {f₁ f₂ : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validR (f₁ :: f₂ :: rest)) :
    match rest with
    | [] => winOkR (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2) none = true
    | f₃ :: _ =>
        winOkR (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2)
          (some (f₃.1, tagWordStackCount f₃.2)) = true := by
  cases rest with
  | nil => simpa [validR, checkWordStackWindows] using h.1
  | cons f₃ rest₃ =>
      have hw := h.1
      simp only [checkWordStackWindows, Bool.and_eq_true] at hw
      exact hw.1

private lemma validR_head_ne {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest)) : t₁ ≠ t₂ := by
  have hw := validR_head_win h
  cases rest <;> (intro heq; subst heq; cases t₁ <;> simp [winOkR] at hw)

private lemma validR_RZ_RO_eq_zero {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RZ, d₁) :: (.RO, d₂) :: rest)) : d₁ = 0 := by
  have hw := validR_head_win h
  cases rest <;> (simp [winOkR, tagWordStackCount] at hw; omega)

private lemma validR_tail_not_RZ {d : ℕ} (h : validR [(.RZ, d)]) : False := by
  have ht := h.2; simp [checkWordStackTail, tailOkR] at ht

private lemma validL_change_head_LO {d d' : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.LO, d) :: rest)) : validL ((.LO, d') :: rest) := by
  apply validL_cons_of (validL_tail h)
  · cases rest with
    | nil => trivial
    | cons f₂ rest₂ =>
        have hw := validL_head_win h
        cases rest₂ with
        | nil => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [winOkL] at hw ⊢
        | cons f₃ _ =>
            rcases f₂ with ⟨t₂, d₂⟩; rcases f₃ with ⟨t₃, d₃⟩
            cases t₂ <;> simp [winOkL] at hw ⊢
            exact hw
  · intro _; rfl

private lemma validL_no_LZ_LO1_of_LO_head {d : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, d) :: Lt)) :
    ∀ d₁ rest, Lt = (.LZ, d₁) :: (.LO, 1) :: rest → d₁ = 1 := by
  intro d₁ rest heq; subst heq
  have hw := validL_head_win h
  simp [winOkL, tagWordStackCount] at hw
  omega

private lemma validL_pushLW_one {L : List (TokL × ℕ)} (h : validL L)
    (hno : ∀ d₁ rest, L = (.LZ, d₁) :: (.LO, 1) :: rest → d₁ = 1) :
    validL (pushLW 1 L) := by
  cases L with
  | nil => apply validL_cons_of ⟨rfl, rfl⟩ trivial (fun _ => rfl)
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW =>
          simp only [pushLW]
          apply validL_cons_of (validL_tail h)
          · cases rest with
            | nil => trivial
            | cons f₂ rest₂ =>
                have hw := validL_head_win h
                cases rest₂ with
                | nil => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [winOkL] at hw ⊢
                | cons f₃ _ =>
                    rcases f₂ with ⟨t₂, d₂⟩; rcases f₃ with ⟨t₃, d₃⟩
                    cases t₂ <;> simp [winOkL] at hw ⊢; exact hw
          · intro _; rfl
      | LO =>
          simp only [pushLW]
          apply validL_cons_of h (by cases rest <;> simp [winOkL]) (fun hc => by cases hc)
      | LZ =>
          simp only [pushLW]
          apply validL_cons_of h
          · cases rest with
            | nil => simp [winOkL]
            | cons f₃ rest₃ =>
                rcases f₃ with ⟨t₃, d₃⟩
                cases t₃ with
                | LZ | LW => simp [winOkL]
                | LO =>
                    simp only [winOkL, beq_iff_eq, tagWordStackCount]
                    by_cases hc : min d₃ 4 = 1
                    · have hd3 : d₃ = 1 := by omega
                      subst hd3; have hd1 := hno d rest₃ rfl; subst hd1; decide
                    · simp [hc]
          · intro hc; cases hc

private lemma validL_cons_LZ0_LO_ge3 (d1 : ℕ) (hd1 : 3 ≤ d1) {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, d1) :: Lt)) :
    validL ((.LZ, 0) :: (.LO, d1) :: Lt) := by
  apply validL_cons_of h
  · have hne0 : (min d1 4 == 0) = false := by simp; omega
    have hne1 : (min d1 4 != 1) = true := by simp; omega
    cases Lt <;> simp [winOkL, tagWordStackCount, hne0, hne1]
  · intro hc; cases hc

private lemma validL_cons_LO_LZ0_LO_ge3 (a d1 : ℕ) (hd1 : 3 ≤ d1) {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, d1) :: Lt)) :
    validL ((.LO, a) :: (.LZ, 0) :: (.LO, d1) :: Lt) := by
  apply validL_cons_of (validL_cons_LZ0_LO_ge3 d1 hd1 h)
  · have hne1 : (min d1 4 == 1) = false := by simp; omega
    simp [winOkL, tagWordStackCount, hne1]
  · intro hc; cases hc

private lemma validL_pushLZ_ge2_LO_ge2 (k e : ℕ) (Lt : List (TokL × ℕ))
    (h : validL ((.LO, e + 2) :: Lt))
    (hno : ∀ d₁ rest, Lt = (.LZ, d₁) :: (.LO, 1) :: rest → d₁ = 1) :
    validL (pushLZ (k + 2) ((.LO, e + 2) :: Lt)) := by
  cases e with
  | zero =>
      have hmid := validL_pushLW_one (validL_tail h) hno
      cases k with
      | zero => exact hmid
      | succ z =>
          cases Lt with
          | nil =>
              simp only [pushLZ, pushLW] at hmid ⊢
              exact validL_cons_of hmid (by simp [winOkL]) (fun hc => by cases hc)
          | cons f r =>
              rcases f with ⟨t, d⟩
              cases t <;>
                (simp only [pushLZ, pushLW] at hmid ⊢;
                 exact validL_cons_of hmid (by cases r <;> simp [winOkL]) (fun hc => by cases hc))
  | succ r =>
      have hmid : validL ((.LW, 0) :: (.LO, r) :: Lt) :=
        validL_cons_of (validL_change_head_LO h) (by cases Lt <;> simp [winOkL]) (fun hc => by cases hc)
      cases k with
      | zero => exact hmid
      | succ z => exact validL_cons_of hmid (by simp [winOkL]) (fun hc => by cases hc)

private lemma validR_change_head_RO {d d' : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RO, d) :: rest)) : validR ((.RO, d') :: rest) := by
  apply validR_cons_of (validR_tail h)
  · cases rest with
    | nil => trivial
    | cons f₂ rest₂ =>
        have hw := validR_head_win h
        cases rest₂ <;> (rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [winOkR] at hw ⊢)
  · intro _; rfl

private lemma validR_change_head_RT {d d' : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RT, d) :: rest)) : validR ((.RT, d') :: rest) := by
  apply validR_cons_of (validR_tail h)
  · cases rest with
    | nil => trivial
    | cons f₂ rest₂ =>
        have hw := validR_head_win h
        cases rest₂ <;> (rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [winOkR] at hw ⊢)
  · intro _; rfl

private lemma validR_decRO (d : ℕ) {rest : List (TokR × ℕ)}
    (h : validR ((.RO, d) :: rest)) : validR (decRO d rest) := by
  cases d with
  | zero => exact validR_tail h
  | succ _ => exact validR_change_head_RO h

private lemma validR_decRT (d : ℕ) {rest : List (TokR × ℕ)}
    (h : validR ((.RT, d) :: rest)) : validR (decRT d rest) := by
  cases d with
  | zero => exact validR_tail h
  | succ _ => exact validR_change_head_RT h

private lemma validR_pushRO (n : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushRO n R) := by
  cases n with
  | zero => exact h
  | succ n =>
      cases R with
      | nil => exact validR_cons_of ⟨rfl, rfl⟩ trivial (fun _ => rfl)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO => exact validR_change_head_RO h
          | RZ | RT =>
              simp only [pushRO]
              exact validR_cons_of h (by cases rest <;> simp [winOkR]) (fun hc => by cases hc)

private lemma validR_pushRT_one {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushRT 1 R) := by
  cases R with
  | nil => exact validR_cons_of ⟨rfl, rfl⟩ trivial (fun _ => rfl)
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RT => exact validR_change_head_RT h
      | RZ | RO =>
          simp only [pushRT]
          exact validR_cons_of h (by cases rest <;> simp [winOkR]) (fun hc => by cases hc)

private lemma validR_pushRZ_one {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushRZ 1 R) := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO =>
          simp only [pushRZ]
          exact validR_cons_of h (by cases rest <;> simp [winOkR, tagWordStackCount])
            (fun hc => by cases hc)
      | RT =>
          simp only [pushRZ]
          exact validR_cons_of h (by cases rest <;> simp [winOkR]) (fun hc => by cases hc)
      | RZ =>
          cases rest with
          | nil => exact absurd h validR_tail_not_RZ
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, e⟩
              cases t₂ with
              | RZ => exact absurd rfl (validR_head_ne h)
              | RT =>
                  simp only [pushRZ]
                  exact validR_cons_of (validR_tail h) (by cases rest₂ <;> simp [winOkR])
                    (fun hc => by cases hc)
              | RO =>
                  have hd0 : d = 0 := validR_RZ_RO_eq_zero h
                  subst hd0
                  simp only [pushRZ]
                  cases e with
                  | zero => exact validR_pushRT_one (validR_tail (validR_tail h))
                  | succ r =>
                      exact validR_cons_of (validR_change_head_RO (validR_tail h))
                        (by cases rest₂ <;> simp [winOkR]) (fun hc => by cases hc)

private lemma validR_dec_RZ_pos {d d' : ℕ} {rest : List (TokR × ℕ)} (hd : 1 ≤ d)
    (h : validR ((.RZ, d) :: rest)) : validR ((.RZ, d') :: rest) := by
  apply validR_cons_of (validR_tail h)
  · cases rest with
    | nil => exact absurd h validR_tail_not_RZ
    | cons f₂ rest₂ =>
        rcases f₂ with ⟨t₂, d₂⟩
        cases t₂ with
        | RZ => exact absurd rfl (validR_head_ne h)
        | RO => have hc := validR_RZ_RO_eq_zero h; omega
        | RT => cases rest₂ <;> simp [winOkR]
  · intro hc; subst hc; exact absurd h validR_tail_not_RZ

-- ============================================================================
-- Section 2: Compact `HalfUpdate` & Raw-TM Helpers
-- ============================================================================

private lemma specL_stride (t : TokL) : specL.stride t = 1 := rfl
private lemma specL_word_len_LZ : (specL.word .LZ).length = 1 := rfl
private lemma specL_word_len_LO : (specL.word .LO).length = 1 := rfl
private lemma specL_word_len_LW : (specL.word .LW).length = 5 := rfl
private lemma specR_stride (t : TokR) : specR.stride t = 1 := rfl
private lemma specR_word_len_RZ : (specR.word .RZ).length = 1 := rfl
private lemma specR_word_len_RO : (specR.word .RO).length = 1 := rfl
private lemma specR_word_len_RT : (specR.word .RT).length = 3 := rfl

private lemma halfUpdate_cons_LO_add (v : List (TokL × ℕ)) (d k : ℕ) (Lt : List (TokL × ℕ)) :
    HalfUpdate specL ((.LO, d) :: Lt) (v ++ (.LO, d + k) :: Lt)
      0 (guardedStackBitLen specL v + k) false := by
  have h := halfUpdate_peel specL [] v .LO d (d + k) Lt (by decide)
  have hpeel : decide (d + k < d ∧ 2 ≤ d) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add, specL_stride, specL_word_len_LO, Nat.mul_one, hpeel] at h
  rw [show d - (d + k) = 0 by omega, show d + k - d = k by omega] at h
  exact h

private lemma halfUpdate_prefix_pushRO (u : List (TokR × ℕ)) (n : ℕ) (rest : List (TokR × ℕ)) :
    HalfUpdate specR (u ++ rest) (pushRO n rest) (guardedStackBitLen specR u) n false := by
  cases n with
  | zero => simpa [pushRO] using halfUpdate_prefix specR u [] rest
  | succ n =>
      cases rest with
      | nil => simpa [pushRO] using halfUpdate_prefix specR u [(.RO, n)] []
      | cons f rest₂ =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO =>
              have h := halfUpdate_peel specR u [] .RO d (d + n + 1) rest₂ (by decide)
              have hpeel : decide (d + n + 1 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add, specR_stride, specR_word_len_RO, Nat.mul_one, hpeel] at h
              rw [show d - (d + n + 1) = 0 by omega, show d + n + 1 - d = n + 1 by omega] at h
              simpa [pushRO] using h
          | RZ =>
              simpa [pushRO] using halfUpdate_prefix specR u [(.RO, n)] ((.RZ, d) :: rest₂)
          | RT =>
              simpa [pushRO] using halfUpdate_prefix specR u [(.RO, n)] ((.RT, d) :: rest₂)

private lemma halfUpdate_prefix_pushRO_decRT (u : List (TokR × ℕ)) (n e : ℕ)
    (rest : List (TokR × ℕ)) :
    ∃ rd wr peel,
      HalfUpdate specR (u ++ (.RT, e) :: rest) (pushRO n (decRT e rest)) rd wr peel ∧
      rd ≤ guardedStackBitLen specR u + 3 ∧ wr ≤ n := by
  cases e with
  | zero =>
      have h := halfUpdate_prefix_pushRO (u ++ [(.RT, 0)]) n rest
      simp only [List.append_assoc, List.singleton_append, gStackBitLen_append, gStackBitLen_cons,
        frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero] at h
      exact ⟨guardedStackBitLen specR u + 3, n, false, by simpa [decRT] using h, by omega, le_refl _⟩
  | succ e' =>
      cases n with
      | zero =>
          have h := halfUpdate_peel specR u [] .RT (e' + 1) e' rest (by decide)
          simp only [gStackBitLen_nil, Nat.zero_add, specR_stride, specR_word_len_RT,
            Nat.mul_one] at h
          rw [show (e' + 1 - e') * 3 = 3 by omega, show (e' - (e' + 1)) * 3 = 0 by omega] at h
          exact ⟨guardedStackBitLen specR u + 3, 0, decide (e' < e' + 1 ∧ 2 ≤ e' + 1),
            by simpa [decRT, pushRO] using h, by omega, by omega⟩
      | succ n' =>
          have h := halfUpdate_peel specR u [(.RO, n')] .RT (e' + 1) e' rest (by decide)
          simp only [gStackBitLen_cons, frameBitLenR_RO, gStackBitLen_nil, Nat.add_zero,
            specR_stride, specR_word_len_RT, Nat.mul_one] at h
          rw [show (e' + 1 - e') * 3 = 3 by omega, show (e' - (e' + 1)) * 3 = 0 by omega] at h
          exact ⟨guardedStackBitLen specR u + 3, n' + 1, decide (e' < e' + 1 ∧ 2 ≤ e' + 1),
            by simpa [decRT, pushRO] using h, by omega, by omega⟩

private lemma halfUpdate_prefix_pushRZ_one_decRO (u : List (TokR × ℕ)) (e : ℕ)
    (rest : List (TokR × ℕ)) (hval : validR ((.RO, e) :: rest)) :
    ∃ rd wr peel,
      HalfUpdate specR (u ++ (.RO, e) :: rest) (pushRZ 1 (decRO e rest)) rd wr peel ∧
      rd ≤ guardedStackBitLen specR u + 3 ∧ wr ≤ 3 ∧
      (peel = true → decRO e rest ≠ []) := by
  cases e with
  | succ e' =>
      have h := halfUpdate_peel specR u [(.RZ, 0)] .RO (e' + 1) e' rest (by decide)
      simp only [gStackBitLen_cons, frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero,
        specR_stride, specR_word_len_RO, Nat.mul_one] at h
      rw [show e' + 1 - e' = 1 by omega, show e' - (e' + 1) = 0 by omega] at h
      exact ⟨guardedStackBitLen specR u + 1, 1, decide (e' < e' + 1 ∧ 2 ≤ e' + 1),
        by simpa [decRO, pushRZ] using h, by omega, by omega, fun _ => by simp [decRO]⟩
  | zero =>
      simp only [decRO]
      cases rest with
      | nil =>
          have h := halfUpdate_prefix specR (u ++ [(.RO, 0)]) [] []
          simp only [List.append_assoc, List.singleton_append, gStackBitLen_append, gStackBitLen_cons,
            frameBitLenR_RO, gStackBitLen_nil, Nat.add_zero] at h
          exact ⟨guardedStackBitLen specR u + 1, 0, false, by simpa [pushRZ] using h,
            by omega, by omega, fun hc => by cases hc⟩
      | cons f rest₂ =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO => exact absurd rfl (validR_head_ne hval)
          | RT =>
              have h := halfUpdate_prefix specR (u ++ [(.RO, 0)]) [(.RZ, 0)] ((.RT, d) :: rest₂)
              simp only [List.append_assoc, List.singleton_append, gStackBitLen_append,
                gStackBitLen_cons, frameBitLenR_RO, frameBitLenR_RZ, gStackBitLen_nil,
                Nat.add_zero] at h
              exact ⟨guardedStackBitLen specR u + 1, 1, false, by simpa [pushRZ] using h,
                by omega, by omega, fun hc => by cases hc⟩
          | RZ =>
              cases rest₂ with
              | nil => exact absurd (validR_tail hval) validR_tail_not_RZ
              | cons f₂ rest₃ =>
                  rcases f₂ with ⟨t₂, e₂⟩
                  cases t₂ with
                  | RZ => exact absurd rfl (validR_head_ne (validR_tail hval))
                  | RT =>
                      have h := halfUpdate_peel specR (u ++ [(.RO, 0)]) [] .RZ d (d + 1)
                        ((.RT, e₂) :: rest₃) (by decide)
                      have hpeel : decide (d + 1 < d ∧ 2 ≤ d) = false := by
                        simp only [decide_eq_false_iff_not]; omega
                      simp only [List.append_assoc, List.singleton_append, List.nil_append,
                        gStackBitLen_append, gStackBitLen_cons, frameBitLenR_RO, gStackBitLen_nil,
                        Nat.add_zero, Nat.zero_add, specR_stride, specR_word_len_RZ,
                        Nat.mul_one, hpeel] at h
                      rw [show d - (d + 1) = 0 by omega, show d + 1 - d = 1 by omega] at h
                      exact ⟨guardedStackBitLen specR u + 1, 1, false,
                        by simpa [pushRZ] using h, by omega, by omega, fun hc => by cases hc⟩
                  | RO =>
                      have hd0 : d = 0 := validR_RZ_RO_eq_zero (validR_tail hval)
                      subst hd0
                      cases e₂ with
                      | zero =>
                          cases rest₃ with
                          | nil =>
                              have h := halfUpdate_prefix specR
                                (u ++ [(.RO, 0), (.RZ, 0), (.RO, 0)]) [(.RT, 0)] []
                              simp only [List.append_assoc, List.cons_append, List.nil_append,
                                gStackBitLen_append, gStackBitLen_cons, frameBitLenR_RO,
                                frameBitLenR_RZ, frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero] at h
                              exact ⟨guardedStackBitLen specR u + 3, 3, false,
                                by simpa [pushRZ, pushRT] using h, by omega, by omega, fun hc => by cases hc⟩
                          | cons f₃ rest₄ =>
                              rcases f₃ with ⟨t₃, d₃⟩
                              cases t₃ with
                              | RT =>
                                  have h := halfUpdate_peel specR
                                    (u ++ [(.RO, 0), (.RZ, 0), (.RO, 0)]) [] .RT d₃ (d₃ + 1) rest₄
                                    (by decide)
                                  have hpeel : decide (d₃ + 1 < d₃ ∧ 2 ≤ d₃) = false := by
                                    simp only [decide_eq_false_iff_not]; omega
                                  simp only [List.append_assoc, List.cons_append, List.nil_append,
                                    gStackBitLen_append, gStackBitLen_cons, frameBitLenR_RO,
                                    frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero, Nat.zero_add,
                                    specR_stride, specR_word_len_RT, Nat.mul_one, hpeel] at h
                                  rw [show (d₃ - (d₃ + 1)) * 3 = 0 by omega,
                                    show (d₃ + 1 - d₃) * 3 = 3 by omega] at h
                                  exact ⟨guardedStackBitLen specR u + 3, 3, false,
                                    by simpa [pushRZ, pushRT] using h, by omega, by omega, fun hc => by cases hc⟩
                              | RZ =>
                                  have h := halfUpdate_prefix specR
                                    (u ++ [(.RO, 0), (.RZ, 0), (.RO, 0)]) [(.RT, 0)]
                                    ((.RZ, d₃) :: rest₄)
                                  simp only [List.append_assoc, List.cons_append, List.nil_append,
                                    gStackBitLen_append, gStackBitLen_cons, frameBitLenR_RO,
                                    frameBitLenR_RZ, frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero] at h
                                  exact ⟨guardedStackBitLen specR u + 3, 3, false,
                                    by simpa [pushRZ, pushRT] using h, by omega, by omega, fun hc => by cases hc⟩
                              | RO =>
                                  have h := halfUpdate_prefix specR
                                    (u ++ [(.RO, 0), (.RZ, 0), (.RO, 0)]) [(.RT, 0)]
                                    ((.RO, d₃) :: rest₄)
                                  simp only [List.append_assoc, List.cons_append, List.nil_append,
                                    gStackBitLen_append, gStackBitLen_cons, frameBitLenR_RO,
                                    frameBitLenR_RZ, frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero] at h
                                  exact ⟨guardedStackBitLen specR u + 3, 3, false,
                                    by simpa [pushRZ, pushRT] using h, by omega, by omega, fun hc => by cases hc⟩
                      | succ r =>
                          have h := halfUpdate_peel specR (u ++ [(.RO, 0), (.RZ, 0)]) [(.RT, 0)]
                            .RO (r + 1) r rest₃ (by decide)
                          simp only [List.append_assoc, List.cons_append, List.nil_append,
                            gStackBitLen_append, gStackBitLen_cons, frameBitLenR_RO, frameBitLenR_RZ,
                            frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero, specR_stride, specR_word_len_RO, Nat.mul_one] at h
                          rw [show r + 1 - r = 1 by omega, show r - (r + 1) = 0 by omega] at h
                          exact ⟨guardedStackBitLen specR u + 3, 3, decide (r < r + 1 ∧ 2 ≤ r + 1),
                            by simpa [pushRZ] using h, by omega, by omega, fun _ => by simp⟩

private lemma halfUpdate_LO_succ_to_pushLZ_ge2_LO_add1 (d dL : ℕ) (Lt : List (TokL × ℕ)) :
    ∃ rdL wrL peelL,
      HalfUpdate specL ((.LO, dL + 1) :: Lt) (pushLZ (d + 2) ((.LO, dL + 2) :: Lt)) rdL wrL peelL ∧
      rdL ≤ 2 ∧ wrL ≤ d + 5 := by
  cases dL with
  | zero =>
      cases Lt with
      | nil =>
          cases d with
          | zero =>
              exact ⟨2, 5, false,
                by simpa [pushLZ, pushLW] using halfUpdate_prefix specL [(.LO, 1)] [(.LW, 0)] [],
                by omega, by omega⟩
          | succ z =>
              exact ⟨2, z + 6, false,
                by simpa [pushLZ, pushLW] using
                  halfUpdate_prefix specL [(.LO, 1)] [(.LZ, z), (.LW, 0)] [],
                by omega, by omega⟩
      | cons f rest =>
          rcases f with ⟨t, dt⟩
          cases t with
          | LW =>
              cases d with
              | zero =>
                  have h := halfUpdate_peel specL [(.LO, 1)] [] .LW dt (dt + 1) rest (by decide)
                  have hpeel : decide (dt + 1 < dt ∧ 2 ≤ dt) = false := by
                    simp only [decide_eq_false_iff_not]; omega
                  simp only [List.singleton_append, List.nil_append, gStackBitLen_cons,
                    frameBitLenL_LO, gStackBitLen_nil, Nat.add_zero, Nat.zero_add, specL_stride, specL_word_len_LW, Nat.mul_one, hpeel] at h
                  rw [show (dt - (dt + 1)) * 5 = 0 by omega,
                    show (dt + 1 - dt) * 5 = 5 by omega] at h
                  exact ⟨2, 5, false, by simpa [pushLZ, pushLW] using h, by omega, by omega⟩
              | succ z =>
                  have h := halfUpdate_peel specL [(.LO, 1)] [(.LZ, z)] .LW dt (dt + 1) rest (by decide)
                  have hpeel : decide (dt + 1 < dt ∧ 2 ≤ dt) = false := by
                    simp only [decide_eq_false_iff_not]; omega
                  simp only [List.singleton_append, gStackBitLen_cons, frameBitLenL_LO,
                    frameBitLenL_LZ, gStackBitLen_nil, Nat.add_zero, specL_stride, specL_word_len_LW, Nat.mul_one, hpeel] at h
                  rw [show (dt - (dt + 1)) * 5 = 0 by omega,
                    show (dt + 1 - dt) * 5 = 5 by omega] at h
                  exact ⟨2, z + 6, false, by simpa [pushLZ, pushLW] using h, by omega, by omega⟩
          | LZ =>
              cases d with
              | zero =>
                  exact ⟨2, 5, false,
                    by simpa [pushLZ, pushLW] using
                      halfUpdate_prefix specL [(.LO, 1)] [(.LW, 0)] ((.LZ, dt) :: rest),
                    by omega, by omega⟩
              | succ z =>
                  exact ⟨2, z + 6, false,
                    by simpa [pushLZ, pushLW] using
                      halfUpdate_prefix specL [(.LO, 1)] [(.LZ, z), (.LW, 0)] ((.LZ, dt) :: rest),
                    by omega, by omega⟩
          | LO =>
              cases d with
              | zero =>
                  exact ⟨2, 5, false,
                    by simpa [pushLZ, pushLW] using
                      halfUpdate_prefix specL [(.LO, 1)] [(.LW, 0)] ((.LO, dt) :: rest),
                    by omega, by omega⟩
              | succ z =>
                  exact ⟨2, z + 6, false,
                    by simpa [pushLZ, pushLW] using
                      halfUpdate_prefix specL [(.LO, 1)] [(.LZ, z), (.LW, 0)] ((.LO, dt) :: rest),
                    by omega, by omega⟩
  | succ r =>
      cases d with
      | zero =>
          have h := halfUpdate_peel specL [] [(.LW, 0)] .LO (r + 2) r Lt (by decide)
          simp only [List.nil_append, List.singleton_append, gStackBitLen_nil, Nat.zero_add,
            gStackBitLen_cons, frameBitLenL_LW, Nat.add_zero, specL_stride, specL_word_len_LO, Nat.mul_one] at h
          rw [show r + 2 - r = 2 by omega, show r - (r + 2) = 0 by omega] at h
          exact ⟨2, 5, true, by simpa [pushLZ] using h, by omega, by omega⟩
      | succ z =>
          have h := halfUpdate_peel specL [] [(.LZ, z), (.LW, 0)] .LO (r + 2) r Lt (by decide)
          simp only [List.nil_append, List.cons_append, gStackBitLen_nil, Nat.zero_add,
            gStackBitLen_cons, frameBitLenL_LZ, frameBitLenL_LW, Nat.add_zero, specL_stride, specL_word_len_LO, Nat.mul_one] at h
          rw [show r + 2 - r = 2 by omega, show r - (r + 2) = 0 by omega] at h
          exact ⟨2, z + 6, true, by simpa [pushLZ] using h, by omega, by omega⟩

/-- Shared 4-step prefix + 5th `Dir.left` step for `rE` on `0 >> 0 >> 0 >> Rrest`. -/
private lemma rE_000_steps (L0 R0 : ListBlank (Fin 2)) :
    ((L0 {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R0)))) [tm676]⊢^{4}
      (((0 : Fin 2) >> L0) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> R0)))) ∧
    ((L0 {{4}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R0)))) [tm676]⊢^{5}
      (L0 <{{2}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R0))))) := by
  have h1 := tm676_step_E0_right L0 ((0 : Fin 2) >> ((0 : Fin 2) >> R0))
  have h2 := tm676_step_C0_right ((0 : Fin 2) >> L0) ((0 : Fin 2) >> R0)
  have h3 := tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> L0)) R0
  have h4 := tm676_step_E1_left ((0 : Fin 2) >> L0) ((1 : Fin 2) >> R0)
  have h14 := tm676_step_add (tm676_step_add (tm676_step_add h1 h2) h3) h4
  have h5 := tm676_step_B0_left L0 ((1 : Fin 2) >> ((1 : Fin 2) >> R0))
  exact ⟨h14, tm676_step_add h14 h5⟩

-- ============================================================================
-- Section 3: `stepRE` Soundness from `.rA` on `(.RO, 1) :: Rt`
-- ============================================================================

private lemma dfaOkProp_lC_of_head_LO_pos (d : ℕ) (hd : 1 ≤ d) (Lt : List (TokL × ℕ))
    (R : List (TokR × ℕ)) : dfaOkProp .lC ((.LO, d) :: Lt) R := by
  simp only [dfaOkProp]
  refine ⟨fun _ => ⟨fun _ _ _ hc => (by cases hc), fun _ hc => (by simp at hc; omega)⟩,
    fun _ _ _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩

private lemma dfaOkProp_lC_of_LZ0_LO_ge3 (d : ℕ) (hd : 3 ≤ d) (Lt : List (TokL × ℕ))
    (R : List (TokR × ℕ)) : dfaOkProp .lC ((.LZ, 0) :: (.LO, d) :: Lt) R := by
  simp only [dfaOkProp]
  refine ⟨fun _ => ⟨fun _ _ _ hc => (by simp at hc; omega), fun _ hc => (by cases hc)⟩,
    fun _ _ _ _ hc => (by simp at hc; omega), fun _ _ hc => (by simp at hc; omega)⟩

private lemma dfaOkProp_rD_of_LO0_LZ0 (Lt : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    dfaOkProp .rD ((.LO, 0) :: (.LZ, 0) :: Lt) R := by
  simp only [dfaOkProp]
  exact ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩

private lemma stepRE_sound_from_rA
    (dL : ℕ) (Lt : List (TokL × ℕ)) (Rt : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvalidL : validL ((.LO, dL + 1) :: Lt))
    (hvalidR : validR ((.RO, 1) :: Rt))
    (hstep : stepRE (pushLO 2 ((.LO, dL + 1) :: Lt)) Rt = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0
        ((.LO, dL + 1) :: Lt) s'.L ((.RO, 1) :: Rt) s'.R n ∧
      (true = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, (.RO, 1) :: Rt⟩) n Dir.left) ∧
      ((evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, (.RO, 1) :: Rt⟩) [tm676]⊢^{n} evalStackCfg s') := by
  set L := (.LO, dL + 1) :: Lt
  set L1 := (.LO, dL + 3) :: Lt
  have hL1_eq : pushLO 2 L = L1 := rfl
  rw [hL1_eq] at hstep
  have hvalidL1 : validL L1 := validL_change_head_LO hvalidL
  have hvalidRt : validR Rt := validR_tail hvalidR
  -- First 2 raw steps: `A(1)->1RF`, `F(1)->1RE`
  have hpre2 : (evalStackCfg ⟨.rA, L, (.RO, 1) :: Rt⟩) [tm676]⊢^{2}
      ((encGuardedHalf specL L1) {{4}}> (encGuardedHalf specR Rt)) := by
    have hencR : encGuardedHalf specR ((.RO, 1) :: Rt) =
        (1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR Rt) := by
      rw [encR_RO_succ, encR_RO_zero]
    have hencL1 : encGuardedHalf specL L1 =
        (1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L) := by
      have := encL_pushLO 2 L
      simpa [hL1_eq, list_pow_succ_left, list_pow_zero, ListBlank.append] using this
    change (encGuardedHalf specL L {{0}}> encGuardedHalf specR ((.RO, 1) :: Rt)) [tm676]⊢^{2} _
    rw [hencR, hencL1]
    exact tm676_step_add
      (tm676_step_A1 (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR Rt))
      (tm676_step_F1 ((1 : Fin 2) >> encGuardedHalf specL L) (encGuardedHalf specR Rt))
  cases Rt with
  | nil =>
      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 4, ?_, fun _ h => by simp [modeIsRight] at h, ?_⟩
      · rw [evalOneSidedValid_iff]
        exact ⟨by simp [headOkL, tagWordStackCount],
          validL_cons_LO_LZ0_LO_ge3 0 (dL + 3) (by omega) hvalidL1, ⟨rfl, rfl⟩,
          dfaOkProp_rD_of_LO0_LZ0 L1 []⟩
      · have hUL := halfUpdate_cons_LO_add [(.LO, 0), (.LZ, 0)] (dL + 1) 2 Lt
        simp only [List.cons_append, List.nil_append, gStackBitLen_cons, frameBitLenL_LO,
          frameBitLenL_LZ, gStackBitLen_nil, Nat.add_zero] at hUL
        have hUR := halfUpdate_prefix specR [(.RO, 1)] [] []
        simp only [List.append_nil, gStackBitLen_cons, frameBitLenR_RO, gStackBitLen_nil,
          Nat.add_zero] at hUR
        exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
          (fun _ => ⟨Or.inr (by simp [L, L1]; omega), rfl⟩) (by simp) (by simp)
      · have h3 : ((encGuardedHalf specL L1) {{4}}> (encGuardedHalf specR [])) [tm676]⊢^{1}
            (((0 : Fin 2) >> encGuardedHalf specL L1) {{2}}> default) := by
          rw [encR_nil, ← zero_cons_default_lb]; exact tm676_step_E0_right _ _
        have h4 : (((0 : Fin 2) >> encGuardedHalf specL L1) {{2}}> default) [tm676]⊢^{1}
            (((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L1)) {{3}}> default) := by
          rw [← zero_cons_default_lb]; exact tm676_step_C0_right _ _
        simpa [evalStackCfg, encL_LO_zero, encL_LZ_zero, encR_nil] using
          tm676_step_add (tm676_step_add hpre2 h3) h4
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => simp [stepRE] at hstep
      | RZ =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [stepRE] at hstep
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, e⟩
                  cases t₂ with
                  | RZ => simp [stepRE] at hstep
                  | RO =>
                      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                      have hL'eq : pushLZ 1 L1 = (.LZ, 0) :: L1 := rfl
                      have h3 : ((encGuardedHalf specL L1) {{4}}>
                          (encGuardedHalf specR ((.RZ, 0) :: (.RO, e) :: rest₂))) [tm676]⊢^{1}
                          (((0 : Fin 2) >> encGuardedHalf specL L1) {{2}}>
                            ((1 : Fin 2) >> encGuardedHalf specR (decRO e rest₂))) := by
                        rw [encR_RZ_zero, ← encR_decRO]; exact tm676_step_E0_right _ _
                      refine ⟨?_, 4, ?_, ?_, ?_⟩
                      · rw [evalOneSidedValid_iff]
                        refine ⟨rfl, ?_, validR_pushRZ_one (validR_decRO e (validR_tail hvalidRt)), ?_⟩
                        · rw [hL'eq]; exact validL_cons_LZ0_LO_ge3 (dL + 3) (by omega) hvalidL1
                        · rw [hL'eq]; exact dfaOkProp_lC_of_LZ0_LO_ge3 (dL + 3) (by omega) Lt _
                      · have hUL := halfUpdate_cons_LO_add [(.LZ, 0)] (dL + 1) 2 Lt
                        simp only [List.singleton_append, gStackBitLen_cons, frameBitLenL_LZ,
                          gStackBitLen_nil, Nat.add_zero] at hUL
                        have ⟨rdR, wrR, peelR, hUR, hrdR, hwrR, hpeel_ne⟩ :=
                          halfUpdate_prefix_pushRZ_one_decRO [(.RO, 1), (.RZ, 0)] e rest₂
                            (validR_tail hvalidRt)
                        simp only [List.cons_append, List.nil_append, gStackBitLen_cons,
                          frameBitLenR_RO, frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero] at hUR hrdR
                        exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                          (by simp [modeIsRight]) (by simp) (fun hp => Or.inr ⟨rfl, rfl, by
                            have hdec := bitLen_decRO e rest₂
                            have hRlen := (bitLen_pushRZ 1 (decRO e rest₂)).2 (hpeel_ne hp)
                            rw [hL'eq, hRlen]
                            simp only [L, L1, gStackBitLen_cons, frameBitLenL_LZ, frameBitLenL_LO,
                              frameBitLenR_RO, frameBitLenR_RZ] at hdec ⊢
                            omega⟩)
                      · intro _ _
                        apply gsFinalStepDir_of_prefix (tm676_step_add hpre2 h3)
                        simp [gsStepMoveDir, tm676, ListBlank.head_cons]
                      · have h4 := tm676_step_C1_right ((0 : Fin 2) >> encGuardedHalf specL L1)
                          (encGuardedHalf specR (decRO e rest₂))
                        have hLenc : encGuardedHalf specL (pushLZ 1 L1) =
                            (0 : Fin 2) >> encGuardedHalf specL L1 := by rw [encL_pushLZ]; rfl
                        have hRenc : encGuardedHalf specR (pushRZ 1 (decRO e rest₂)) =
                            (0 : Fin 2) >> encGuardedHalf specR (decRO e rest₂) := by
                          rw [encR_pushRZ]; rfl
                        simpa [evalStackCfg, hLenc, hRenc] using
                          tm676_step_add (tm676_step_add hpre2 h3) h4
                  | RT =>
                      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                      have hR0 : encGuardedHalf specR ((.RZ, 0) :: (.RT, e) :: rest₂) =
                          (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >>
                            encGuardedHalf specR (decRT e rest₂)))) := by
                        rw [encR_RZ_zero, ← encR_decRT]; rfl
                      have ⟨h36, h37⟩ := rE_000_steps (encGuardedHalf specL L1)
                        ((1 : Fin 2) >> encGuardedHalf specR (decRT e rest₂))
                      refine ⟨?_, 7, ?_, ?_, ?_⟩
                      · rw [evalOneSidedValid_iff]
                        exact ⟨rfl, hvalidL1,
                          validR_pushRO 4 (validR_decRT e (validR_tail hvalidRt)),
                          dfaOkProp_lC_of_head_LO_pos (dL + 3) (by omega) Lt _⟩
                      · have hUL := halfUpdate_cons_LO_add [] (dL + 1) 2 Lt
                        simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add] at hUL
                        have ⟨rdR, wrR, peelR, hUR, hrdR, hwrR⟩ :=
                          halfUpdate_prefix_pushRO_decRT [(.RO, 1), (.RZ, 0)] 4 e rest₂
                        simp only [List.cons_append, List.nil_append, gStackBitLen_cons,
                          frameBitLenR_RO, frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero] at hUR hrdR
                        exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                          (by simp [modeIsRight]) (by simp) (fun _ => Or.inr ⟨rfl, rfl, by
                            have hdec := bitLen_decRT e rest₂
                            rw [bitLen_pushRO]
                            simp only [L, L1, gStackBitLen_cons, frameBitLenL_LO, frameBitLenR_RO,
                              frameBitLenR_RZ, frameBitLenR_RT] at hdec ⊢; omega⟩)
                      · intro _ _
                        rw [← hR0] at h36
                        apply gsFinalStepDir_of_prefix (tm676_step_add hpre2 h36)
                        simp [gsStepMoveDir, tm676, ListBlank.head_cons]
                      · rw [← hR0] at h37
                        have hRenc : encGuardedHalf specR (pushRO 4 (decRT e rest₂)) =
                            (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >>
                              encGuardedHalf specR (decRT e rest₂)))) := by rw [encR_pushRO]; rfl
                        simpa [evalStackCfg, hRenc] using tm676_step_add hpre2 h37
          | succ d1 =>
              cases d1 with
              | zero =>
                  simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                  refine ⟨?_, 4, ?_, fun _ h => by simp [modeIsRight] at h, ?_⟩
                  · rw [evalOneSidedValid_iff]
                    exact ⟨by simp [headOkL, tagWordStackCount],
                      validL_cons_LO_LZ0_LO_ge3 0 (dL + 3) (by omega) hvalidL1,
                      validR_tail hvalidRt, dfaOkProp_rD_of_LO0_LZ0 L1 rest⟩
                  · have hUL := halfUpdate_cons_LO_add [(.LO, 0), (.LZ, 0)] (dL + 1) 2 Lt
                    simp only [List.cons_append, List.nil_append, gStackBitLen_cons, frameBitLenL_LO,
                      frameBitLenL_LZ, gStackBitLen_nil, Nat.add_zero] at hUL
                    have hUR := halfUpdate_prefix specR [(.RO, 1), (.RZ, 1)] [] rest
                    simp only [List.cons_append, List.nil_append, gStackBitLen_cons, frameBitLenR_RO,
                      frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero] at hUR
                    exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                      (fun _ => ⟨Or.inr (by simp [L, L1]; omega), rfl⟩) (by simp) (by simp)
                  · have hR0 : encGuardedHalf specR ((.RZ, 1) :: rest) =
                        (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR rest) := by
                      rw [encR_RZ_succ, encR_RZ_zero]
                    have h3 : ((encGuardedHalf specL L1) {{4}}>
                        (encGuardedHalf specR ((.RZ, 1) :: rest))) [tm676]⊢^{1}
                        (((0 : Fin 2) >> encGuardedHalf specL L1) {{2}}>
                          ((0 : Fin 2) >> encGuardedHalf specR rest)) := by
                      rw [hR0]; exact tm676_step_E0_right _ _
                    have h4 := tm676_step_C0_right ((0 : Fin 2) >> encGuardedHalf specL L1)
                      (encGuardedHalf specR rest)
                    simpa [evalStackCfg, encL_LO_zero, encL_LZ_zero] using
                      tm676_step_add (tm676_step_add hpre2 h3) h4
              | succ d2 =>
                  cases d2 with
                  | zero =>
                      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                      have hR0 : encGuardedHalf specR ((.RZ, 2) :: rest) =
                          (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
                            encGuardedHalf specR rest)) := by
                        rw [encR_RZ_succ, encR_RZ_succ, encR_RZ_zero]
                      have ⟨h36, h37⟩ := rE_000_steps (encGuardedHalf specL L1)
                        (encGuardedHalf specR rest)
                      refine ⟨?_, 7, ?_, ?_, ?_⟩
                      · rw [evalOneSidedValid_iff]
                        exact ⟨rfl, hvalidL1, validR_pushRO 3 (validR_tail hvalidRt),
                          dfaOkProp_lC_of_head_LO_pos (dL + 3) (by omega) Lt _⟩
                      · have hUL := halfUpdate_cons_LO_add [] (dL + 1) 2 Lt
                        simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add] at hUL
                        have hUR := halfUpdate_prefix_pushRO [(.RO, 1), (.RZ, 2)] 3 rest
                        simp only [List.cons_append, List.nil_append, gStackBitLen_cons,
                          frameBitLenR_RO, frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero] at hUR
                        exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                          (by simp [modeIsRight]) (by simp) (by simp)
                      · intro _ _
                        rw [← hR0] at h36
                        apply gsFinalStepDir_of_prefix (tm676_step_add hpre2 h36)
                        simp [gsStepMoveDir, tm676, ListBlank.head_cons]
                      · rw [← hR0] at h37
                        have hRenc : encGuardedHalf specR (pushRO 3 rest) =
                            (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >>
                              encGuardedHalf specR rest)) := by rw [encR_pushRO]; rfl
                        simpa [evalStackCfg, hRenc] using tm676_step_add hpre2 h37
                  | succ d3 =>
                      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                      have hR0 : encGuardedHalf specR ((.RZ, d3 + 3) :: rest) =
                          (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
                            encGuardedHalf specR ((.RZ, d3) :: rest))) := by
                        rw [encR_RZ_succ, encR_RZ_succ, encR_RZ_succ]
                      have ⟨h36, h37⟩ := rE_000_steps (encGuardedHalf specL L1)
                        (encGuardedHalf specR ((.RZ, d3) :: rest))
                      refine ⟨?_, 7, ?_, ?_, ?_⟩
                      · rw [evalOneSidedValid_iff]
                        have hR' : validR ((.RO, 2) :: (.RZ, d3) :: rest) :=
                          validR_cons_of (validR_dec_RZ_pos (by omega) hvalidRt)
                            (by cases rest <;> simp [winOkR]) (fun hc => by cases hc)
                        exact ⟨rfl, hvalidL1, hR',
                          dfaOkProp_lC_of_head_LO_pos (dL + 3) (by omega) Lt _⟩
                      · have hUL := halfUpdate_cons_LO_add [] (dL + 1) 2 Lt
                        simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add] at hUL
                        have hUR := halfUpdate_peel specR [(.RO, 1)] [(.RO, 2)] .RZ (d3 + 3) d3
                          rest (by decide)
                        simp only [List.singleton_append, gStackBitLen_cons, frameBitLenR_RO,
                          gStackBitLen_nil, Nat.add_zero, specR_stride, specR_word_len_RZ,
                          Nat.mul_one] at hUR
                        rw [show d3 + 3 - d3 = 3 by omega, show d3 - (d3 + 3) = 0 by omega] at hUR
                        exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                          (by simp [modeIsRight]) (by simp)
                          (fun _ => Or.inr ⟨rfl, rfl, by simp [L, L1]; omega⟩)
                      · intro _ _
                        rw [← hR0] at h36
                        apply gsFinalStepDir_of_prefix (tm676_step_add hpre2 h36)
                        simp [gsStepMoveDir, tm676, ListBlank.head_cons]
                      · rw [← hR0] at h37
                        have hRenc : encGuardedHalf specR ((.RO, 2) :: (.RZ, d3) :: rest) =
                            (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >>
                              encGuardedHalf specR ((.RZ, d3) :: rest))) := by rw [encR_RO]; rfl
                        simpa [evalStackCfg, hRenc] using tm676_step_add hpre2 h37
      | RT =>
          cases d with
          | zero =>
              simp only [stepRE, Option.some.injEq] at hstep; subst hstep
              refine ⟨?_, 5, ?_, fun _ h => by simp [modeIsRight] at h, ?_⟩
              · rw [evalOneSidedValid_iff]
                exact ⟨by simp [headOkL, tagWordStackCount],
                  validL_cons_LO_LZ0_LO_ge3 1 (dL + 3) (by omega) hvalidL1,
                  validR_tail hvalidRt, trivial⟩
              · have hUL := halfUpdate_cons_LO_add [(.LO, 1), (.LZ, 0)] (dL + 1) 2 Lt
                simp only [List.cons_append, List.nil_append, gStackBitLen_cons, frameBitLenL_LO,
                  frameBitLenL_LZ, gStackBitLen_nil, Nat.add_zero] at hUL
                have hUR := halfUpdate_prefix specR [(.RO, 1), (.RT, 0)] [] rest
                simp only [List.cons_append, List.nil_append, gStackBitLen_cons, frameBitLenR_RO,
                  frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero] at hUR
                exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                  (fun _ => ⟨Or.inr (by simp [L, L1]; omega), rfl⟩) (by simp) (by simp)
              · have hR0 : encGuardedHalf specR ((.RT, 0) :: rest) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest)) := by
                  rw [encR_RT, list_pow_one]; rfl
                have h3 : ((encGuardedHalf specL L1) {{4}}>
                    (encGuardedHalf specR ((.RT, 0) :: rest))) [tm676]⊢^{1}
                    (((0 : Fin 2) >> encGuardedHalf specL L1) {{2}}>
                      ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR rest))) := by
                  rw [hR0]; exact tm676_step_E0_right _ _
                have h4 := tm676_step_C0_right ((0 : Fin 2) >> encGuardedHalf specL L1)
                  ((1 : Fin 2) >> encGuardedHalf specR rest)
                have h5 := tm676_step_D1 ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L1))
                  (encGuardedHalf specR rest)
                have hLenc : encGuardedHalf specL ((.LO, 1) :: (.LZ, 0) :: L1) =
                    (1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L1)) := by
                  rw [encL_LO_succ, encL_LO_zero, encL_LZ_zero]
                simpa [evalStackCfg, hLenc] using
                  tm676_step_add (tm676_step_add (tm676_step_add hpre2 h3) h4) h5
          | succ d' =>
              simp only [stepRE, Option.some.injEq] at hstep; subst hstep
              have hR0 : encGuardedHalf specR ((.RT, d' + 1) :: rest) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >>
                    ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >>
                      encGuardedHalf specR (decRT d' rest)))))) := by
                rw [encR_RT_succ, ← encR_decRT]; rfl
              have h3 : ((encGuardedHalf specL L1) {{4}}>
                  (encGuardedHalf specR ((.RT, d' + 1) :: rest))) [tm676]⊢^{1}
                  (((0 : Fin 2) >> encGuardedHalf specL L1) {{2}}>
                    ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >>
                      encGuardedHalf specR (decRT d' rest))))))) := by
                rw [hR0]; exact tm676_step_E0_right _ _
              have h4 := tm676_step_C0_right ((0 : Fin 2) >> encGuardedHalf specL L1)
                ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >>
                  encGuardedHalf specR (decRT d' rest)))))
              have h5 := tm676_step_D1 ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L1))
                ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d' rest))))
              have h6 := tm676_step_A0
                ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L1)))
                ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d' rest)))
              have hpre6 := tm676_step_add (tm676_step_add (tm676_step_add (tm676_step_add hpre2 h3) h4) h5) h6
              refine ⟨?_, 7, ?_, ?_, ?_⟩
              · rw [evalOneSidedValid_iff]
                exact ⟨rfl, validL_cons_LO_LZ0_LO_ge3 2 (dL + 3) (by omega) hvalidL1,
                  validR_pushRO 2 (validR_decRT d' (validR_change_head_RT hvalidRt)),
                  dfaOkProp_lC_of_head_LO_pos 2 (by omega) ((.LZ, 0) :: L1) _⟩
              · have hUL := halfUpdate_cons_LO_add [(.LO, 2), (.LZ, 0)] (dL + 1) 2 Lt
                simp only [List.cons_append, List.nil_append, gStackBitLen_cons, frameBitLenL_LO,
                  frameBitLenL_LZ, gStackBitLen_nil, Nat.add_zero] at hUL
                have hUR_ex : ∃ rdR wrR peelR,
                    HalfUpdate specR ((.RO, 1) :: (.RT, d' + 1) :: rest)
                      (pushRO 2 (decRT d' rest)) rdR wrR peelR ∧
                    rdR ≤ 8 ∧ wrR ≤ 2 := by
                  cases d' with
                  | zero =>
                      have h := halfUpdate_prefix_pushRO [(.RO, 1), (.RT, 1)] 2 rest
                      simp only [List.cons_append, List.nil_append, gStackBitLen_cons,
                        frameBitLenR_RO, frameBitLenR_RT, gStackBitLen_nil, Nat.add_zero] at h
                      exact ⟨8, 2, false, by simpa [decRT] using h, by omega, by omega⟩
                  | succ d'' =>
                      have h := halfUpdate_peel specR [(.RO, 1)] [(.RO, 1)] .RT (d'' + 2) d''
                        rest (by decide)
                      simp only [List.singleton_append, gStackBitLen_cons, frameBitLenR_RO,
                        gStackBitLen_nil, Nat.add_zero, specR_stride, specR_word_len_RT,
                        Nat.mul_one] at h
                      rw [show (d'' + 2 - d'') * 3 = 6 by omega,
                        show (d'' - (d'' + 2)) * 3 = 0 by omega] at h
                      exact ⟨8, 2, true, by simpa [decRT, pushRO] using h, by omega, by omega⟩
                rcases hUR_ex with ⟨rdR, wrR, peelR, hUR, hrdR, hwrR⟩
                exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                  (by simp [modeIsRight]) (by simp) (fun _ => Or.inr ⟨rfl, rfl, by
                    have hdec := bitLen_decRT d' rest
                    rw [bitLen_pushRO]
                    simp only [L, L1, gStackBitLen_cons, frameBitLenL_LO, frameBitLenL_LZ,
                      frameBitLenR_RO, frameBitLenR_RT] at hdec ⊢; omega⟩)
              · intro _ _
                apply gsFinalStepDir_of_prefix hpre6
                simp [gsStepMoveDir, tm676, ListBlank.head_cons]
              · have h7 := tm676_step_B0
                  ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL L1))))
                  ((1 : Fin 2) >> encGuardedHalf specR (decRT d' rest))
                have hLenc : encGuardedHalf specL ((.LO, 2) :: (.LZ, 0) :: L1) =
                    (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >>
                      encGuardedHalf specL L1))) := by
                  rw [encL_LO_succ, encL_LO_succ, encL_LO_zero, encL_LZ_zero]
                have hRenc : encGuardedHalf specR (pushRO 2 (decRT d' rest)) =
                    (1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d' rest)) := by
                  rw [encR_pushRO]; rfl
                simpa [evalStackCfg, hLenc, hRenc] using tm676_step_add hpre6 h7

-- ============================================================================
-- Section 4: Main Exported Theorem `step_sound_rA`
-- ============================================================================

/-- Complete soundness of `stepStack` in mode `.rA` on `tm676` (`evalOneSidedValid` preservation,
    `UnifiedJBLU`, `GSFinalStepDir` on orientation flips, and exact raw `tm676` simulation). -/
theorem step_sound_rA (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvalid : evalOneSidedValid guardSpec ⟨.rA, L, R⟩ = true)
    (hstep : stepStack ⟨.rA, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .rA) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .rA) L)
        (gsEffCushionLen specR (modePfxR .rA) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight .rA = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rA, L, R⟩) n Dir.left) ∧
      (modeIsRight .rA = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rA, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.rA, L, R⟩) [tm676]⊢^{n} evalStackCfg s') := by
  rw [evalOneSidedValid_iff] at hvalid
  rcases hvalid with ⟨hheadL, hvalidL, hvalidR, _⟩
  have hL_shape : ∃ dL Lt, L = (.LO, dL + 1) :: Lt := by
    cases L with
    | nil => simp [headOkL] at hheadL
    | cons f Lt =>
        rcases f with ⟨t, d⟩
        cases t with
        | LZ | LW => simp [headOkL] at hheadL
        | LO =>
            simp only [List.take, List.map, headOkL, tagWordStackCount, decide_eq_true_eq] at hheadL
            exact ⟨d - 1, Lt, by congr 1; congr 1; omega⟩
  rcases hL_shape with ⟨dL, Lt, rfl⟩
  have hpush1_eq : pushLO 1 ((.LO, dL + 1) :: Lt) = (.LO, dL + 2) :: Lt := rfl
  have hpush1_valid : validL (pushLO 1 ((.LO, dL + 1) :: Lt)) := validL_change_head_LO hvalidL
  have hpush1_dfaLC : ∀ R', dfaOkProp .lC (pushLO 1 ((.LO, dL + 1) :: Lt)) R' := fun R' => by
    rw [hpush1_eq]; exact dfaOkProp_lC_of_head_LO_pos (dL + 2) (by omega) Lt R'
  cases R with
  | nil =>
      -- `R = []` -> `some ⟨.lC, pushLO 1 L, [(.RO, 0)]⟩` (`2` steps, `Dir.left`)
      simp only [stepStack, Option.some.injEq] at hstep; subst hstep
      have h1 : (evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, []⟩) [tm676]⊢^{1}
          (((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt)) {{1}}> default) := by
        change (encGuardedHalf specL _ {{0}}> default) [tm676]⊢^{1} _
        rw [← zero_cons_default_lb]; exact tm676_step_A0 _ _
      refine ⟨?_, 2, ?_, ?_, fun h => by simp [modeIsRight] at h, ?_⟩
      · rw [evalOneSidedValid_iff]
        exact ⟨rfl, hpush1_valid, validR_cons_of ⟨rfl, rfl⟩ trivial (fun _ => rfl),
          hpush1_dfaLC _⟩
      · have hUL := halfUpdate_pushLO 1 ((.LO, dL + 1) :: Lt)
        have hUR := halfUpdate_prefix specR [] [(.RO, 0)] []
        simp only [List.append_nil, gStackBitLen_cons, frameBitLenR_RO, gStackBitLen_nil,
          Nat.add_zero] at hUR
        exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
          (by simp [modeIsRight]) (by simp) (by simp)
      · intro _ _
        apply gsFinalStepDir_of_prefix h1
        rw [← zero_cons_default_lb]; simp [gsStepMoveDir, tm676, ListBlank.head_cons]
      · have h2 : (((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt)) {{1}}> default)
            [tm676]⊢^{1}
            (((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt)) <{{2}}
              ((1 : Fin 2) >> default)) := by
          have hb := tm676_step_B0 ((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt)) default
          rw [zero_cons_default_lb] at hb
          exact hb
        have hLenc : encGuardedHalf specL (pushLO 1 ((.LO, dL + 1) :: Lt)) =
            (1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt) := by rw [encL_pushLO]; rfl
        simpa [evalStackCfg, hLenc, encR_RO_zero, encR_nil] using tm676_step_add h1 h2
  | cons fR Rt =>
      rcases fR with ⟨tR, dR⟩
      cases tR with
      | RZ =>
          cases dR with
          | zero =>
              -- `R = (.RZ, 0) :: Rt` -> `some ⟨.rB, pushLO 1 L, Rt⟩` (`1` step)
              simp only [stepStack, Option.some.injEq] at hstep; subst hstep
              refine ⟨?_, 1, ?_, fun _ h => by simp [modeIsRight] at h, fun h => by simp [modeIsRight] at h, ?_⟩
              · rw [evalOneSidedValid_iff]
                refine ⟨?_, hpush1_valid, validR_tail hvalidR, ?_⟩
                · rw [hpush1_eq]; simp only [List.take, List.map, headOkL, tagWordStackCount,
                    decide_eq_true_eq]; omega
                · rw [hpush1_eq]; intro _ _ hc; cases hc
              · have hUL := halfUpdate_pushLO 1 ((.LO, dL + 1) :: Lt)
                have hUR := halfUpdate_prefix specR [(.RZ, 0)] [] Rt
                simp only [List.singleton_append, List.nil_append, gStackBitLen_cons,
                  frameBitLenR_RZ, gStackBitLen_nil, Nat.add_zero] at hUR
                exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                  (fun _ => ⟨Or.inr (by rw [bitLen_pushLO]; omega), rfl⟩) (by simp) (by simp)
              · have h1 := tm676_step_A0 (encGuardedHalf specL ((.LO, dL + 1) :: Lt))
                  (encGuardedHalf specR Rt)
                have hLenc : encGuardedHalf specL (pushLO 1 ((.LO, dL + 1) :: Lt)) =
                    (1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt) := by
                  rw [encL_pushLO]; rfl
                simpa [evalStackCfg, encR_RZ_zero, hLenc] using h1
          | succ d =>
              -- `R = (.RZ, d + 1) :: Rt` -> `some ⟨.lC, pushLO 1 L, drop1Flip0R ((.RZ, d + 1) :: Rt)⟩` (`2` steps)
              simp only [stepStack, Option.some.injEq] at hstep; subst hstep
              have h1 : (evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, (.RZ, d + 1) :: Rt⟩) [tm676]⊢^{1}
                  (((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt)) {{1}}>
                    ((0 : Fin 2) >> encGuardedHalf specR (decRZ d Rt))) := by
                change (encGuardedHalf specL _ {{0}}> encGuardedHalf specR _) [tm676]⊢^{1} _
                rw [encR_RZ_succ, ← encR_decRZ]; exact tm676_step_A0 _ _
              refine ⟨?_, 2, ?_, ?_, fun h => by simp [modeIsRight] at h, ?_⟩
              · rw [evalOneSidedValid_iff]
                have hR' : validR (drop1Flip0R ((.RZ, d + 1) :: Rt)) := by
                  cases d with
                  | zero => exact validR_pushRO 1 (validR_tail hvalidR)
                  | succ d' =>
                      exact validR_cons_of (validR_dec_RZ_pos (by omega) hvalidR)
                        (by cases Rt <;> simp [winOkR]) (fun hc => by cases hc)
                exact ⟨rfl, hpush1_valid, hR', hpush1_dfaLC _⟩
              · have hUL := halfUpdate_pushLO 1 ((.LO, dL + 1) :: Lt)
                have hUR_ex : ∃ rdR wrR peelR,
                    HalfUpdate specR ((.RZ, d + 1) :: Rt)
                      (drop1Flip0R ((.RZ, d + 1) :: Rt)) rdR wrR peelR ∧
                    rdR ≤ 2 ∧ wrR ≤ 1 := by
                  cases d with
                  | zero =>
                      exact ⟨2, 1, false,
                        by simpa [drop1Flip0R] using halfUpdate_prefix_pushRO [(.RZ, 1)] 1 Rt,
                        by omega, by omega⟩
                  | succ d' =>
                      have h := halfUpdate_peel specR [] [(.RO, 0)] .RZ (d' + 2) d' Rt (by decide)
                      simp only [List.nil_append, List.singleton_append, gStackBitLen_nil,
                        Nat.zero_add, gStackBitLen_cons, frameBitLenR_RO, Nat.add_zero,
                        specR_stride, specR_word_len_RZ, Nat.mul_one] at h
                      rw [show d' + 2 - d' = 2 by omega, show d' - (d' + 2) = 0 by omega] at h
                      exact ⟨2, 1, true, by simpa [drop1Flip0R] using h, by omega, by omega⟩
                rcases hUR_ex with ⟨rdR, wrR, peelR, hUR, hrdR, hwrR⟩
                exact jblu_mk (by omega) hUL hUR (by omega) (by omega) (by simp)
                  (by simp [modeIsRight]) (by simp) (fun _ => Or.inr ⟨rfl, rfl, by
                    rw [bitLen_pushLO]
                    cases d <;> simp [drop1Flip0R, bitLen_pushRO] <;> omega⟩)
              · intro _ _
                apply gsFinalStepDir_of_prefix h1
                simp [gsStepMoveDir, tm676, ListBlank.head_cons]
              · have h2 := tm676_step_B0
                  ((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt))
                  (encGuardedHalf specR (decRZ d Rt))
                have hLenc : encGuardedHalf specL (pushLO 1 ((.LO, dL + 1) :: Lt)) =
                    (1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt) := by
                  rw [encL_pushLO]; rfl
                simpa [evalStackCfg, hLenc, encR_drop1Flip0R_RZ] using tm676_step_add h1 h2
      | RT =>
          -- `R = (.RT, dR) :: Rt` -> `some ⟨.lC, pushLO 1 L, drop1Flip0R ((.RT, dR) :: Rt)⟩` (`2` steps)
          simp only [stepStack, Option.some.injEq] at hstep; subst hstep
          have h1 : (evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, (.RT, dR) :: Rt⟩) [tm676]⊢^{1}
              (((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt)) {{1}}>
                ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dR Rt)))) := by
            change (encGuardedHalf specL _ {{0}}> encGuardedHalf specR _) [tm676]⊢^{1} _
            rw [← encR_decRT]; exact tm676_step_A0 _ _
          refine ⟨?_, 2, ?_, ?_, fun h => by simp [modeIsRight] at h, ?_⟩
          · rw [evalOneSidedValid_iff]
            exact ⟨rfl, hpush1_valid, validR_pushRO 2 (validR_decRT dR hvalidR), hpush1_dfaLC _⟩
          · have hUL := halfUpdate_pushLO 1 ((.LO, dL + 1) :: Lt)
            have ⟨rdR, wrR, peelR, hUR, hrdR, hwrR⟩ := halfUpdate_prefix_pushRO_decRT [] 2 dR Rt
            simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add] at hUR hrdR
            exact jblu_mk (by omega) hUL (by simpa [drop1Flip0R] using hUR) (by omega) (by omega)
              (by simp) (by simp [modeIsRight]) (by simp) (fun _ => Or.inr ⟨rfl, rfl, by
                have hdec := bitLen_decRT dR Rt
                rw [bitLen_pushLO, drop1Flip0R, bitLen_pushRO]
                simp only [gStackBitLen_cons, frameBitLenR_RT] at hdec ⊢; omega⟩)
          · intro _ _
            apply gsFinalStepDir_of_prefix h1
            simp [gsStepMoveDir, tm676, ListBlank.head_cons]
          · have h2 := tm676_step_B0
              ((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt))
              ((1 : Fin 2) >> encGuardedHalf specR (decRT dR Rt))
            have hLenc : encGuardedHalf specL (pushLO 1 ((.LO, dL + 1) :: Lt)) =
                (1 : Fin 2) >> encGuardedHalf specL ((.LO, dL + 1) :: Lt) := by
              rw [encL_pushLO]; rfl
            simpa [evalStackCfg, hLenc, encR_drop1Flip0R_RT, ListBlank.append] using
              tm676_step_add h1 h2
      | RO =>
          cases dR with
          | zero => simp [stepStack] at hstep
          | succ dR1 =>
              cases dR1 with
              | zero =>
                  -- `R = (.RO, 1) :: Rt` -> `stepRE (pushLO 2 L) Rt`
                  simp only [stepStack] at hstep
                  have ⟨hv', n, hJ, hdir, hsim⟩ :=
                    stepRE_sound_from_rA dL Lt Rt s' hvalidL hvalidR hstep
                  exact ⟨hv', n, hJ, hdir, fun h => by simp [modeIsRight] at h, hsim⟩
              | succ d =>
                  -- `R = (.RO, d + 2) :: Rt` -> `some ⟨.rB, pushLZ (d + 2) (pushLO 1 L), Rt⟩` (`d + 5` steps)
                  simp only [stepStack, Option.some.injEq] at hstep; subst hstep
                  refine ⟨?_, d + 5, ?_, fun _ h => by simp [modeIsRight] at h, fun h => by simp [modeIsRight] at h, ?_⟩
                  · rw [evalOneSidedValid_iff, hpush1_eq]
                    have hhead_rB : headOkL .rB (((pushLZ (d + 2) ((.LO, dL + 2) :: Lt)).take 2).map
                        fun f => (f.1, tagWordStackCount f.2)) = true := by
                      cases dL with
                      | zero =>
                          cases d <;> cases Lt with
                          | nil => rfl
                          | cons f r => rcases f with ⟨t, dt⟩; cases t <;> rfl
                      | succ r => cases d <;> rfl
                    have hdfa_rB : dfaOkProp .rB (pushLZ (d + 2) ((.LO, dL + 2) :: Lt)) Rt := by
                      simp only [dfaOkProp]
                      intro _ rest hc
                      cases dL with
                      | zero =>
                          cases d <;> cases Lt with
                          | nil => cases hc
                          | cons f r => rcases f with ⟨t, dt⟩; cases t <;> cases hc
                      | succ r => cases d <;> cases hc
                    exact ⟨hhead_rB,
                      validL_pushLZ_ge2_LO_ge2 d dL Lt (validL_change_head_LO hvalidL)
                        (validL_no_LZ_LO1_of_LO_head hvalidL),
                      validR_tail hvalidR, hdfa_rB⟩
                  · rw [hpush1_eq]
                    have ⟨rdL, wrL, peelL, hUL, hrdL, hwrL⟩ :=
                      halfUpdate_LO_succ_to_pushLZ_ge2_LO_add1 d dL Lt
                    have hUR := halfUpdate_prefix specR [(.RO, d + 2)] [] Rt
                    simp only [List.singleton_append, List.nil_append, gStackBitLen_cons,
                      frameBitLenR_RO, gStackBitLen_nil, Nat.add_zero] at hUR
                    have hgrow : guardedStackBitLen specL ((.LO, dL + 1) :: Lt) <
                        guardedStackBitLen specL (pushLZ (d + 2) ((.LO, dL + 2) :: Lt)) := by
                      rw [(bitLen_pushLZ (d + 2) ((.LO, dL + 2) :: Lt)).2 (by simp)]
                      simp; omega
                    exact jblu_mk (by omega) hUL hUR (by omega) (by omega)
                      (by intro ⟨⟨_, hn⟩, _⟩; exact hn hgrow)
                      (fun _ => ⟨Or.inr (Nat.le_of_lt hgrow), rfl⟩)
                      (fun _ => Or.inl hgrow) (by simp)
                  · set L0 := encGuardedHalf specL ((.LO, dL + 1) :: Lt)
                    set R0 := encGuardedHalf specR Rt
                    have hRenc : encGuardedHalf specR ((.RO, d + 2) :: Rt) =
                        (1 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> R0)) := by
                      rw [encR_RO, show d + 2 + 1 = 2 + (d + 1) by omega,
                        list_pow_add ([1] : List (Fin 2)) 2 (d + 1), append_assoc_lb]; rfl
                    have h1 := tm676_step_A1 L0
                      ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> R0))
                    have h2 := tm676_step_F1 ((1 : Fin 2) >> L0)
                      ((([1] : List (Fin 2)) ^ (d + 1)) +> R0)
                    have h3 : (((1 : Fin 2) >> ((1 : Fin 2) >> L0)) {{4}}>
                        ((([1] : List (Fin 2)) ^ (d + 1)) +> R0)) [tm676]⊢^{1}
                        (((1 : Fin 2) >> ((1 : Fin 2) >> L0)) <{{1}}
                          ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> R0))) := by
                      simpa [list_pow_succ_left, append_assoc_lb, ListBlank.append] using
                        tm676_step_E1_right ((1 : Fin 2) >> ((1 : Fin 2) >> L0))
                          ((([1] : List (Fin 2)) ^ d) +> R0)
                    have h4 : (((1 : Fin 2) >> ((1 : Fin 2) >> L0)) <{{1}}
                        ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> R0))) [tm676]⊢^{1}
                        (((0 : Fin 2) >> ((1 : Fin 2) >> L0)) {{1}}>
                          ((([1] : List (Fin 2)) ^ (d + 1)) +> R0)) := by
                      simpa [list_pow_succ_left, append_assoc_lb, ListBlank.append] using
                        tm676_step_B1_left ((1 : Fin 2) >> L0)
                          ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> R0))
                    have hpre4 : (L0 {{0}}> encGuardedHalf specR ((.RO, d + 2) :: Rt)) [tm676]⊢^{4}
                        (((0 : Fin 2) >> ((1 : Fin 2) >> L0)) {{1}}>
                          ((([1] : List (Fin 2)) ^ (d + 1)) +> R0)) := by
                      rw [hRenc]
                      exact tm676_step_add (tm676_step_add (tm676_step_add h1 h2) h3) h4
                    have hsw := sweep_rB_ones (d + 1) ((0 : Fin 2) >> ((1 : Fin 2) >> L0)) R0
                    have htot := tm676_step_add hpre4 hsw
                    have hLenc : encGuardedHalf specL (pushLZ (d + 2) (pushLO 1 ((.LO, dL + 1) :: Lt))) =
                        (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> ((1 : Fin 2) >> L0)) := by
                      rw [encL_pushLZ, encL_pushLO, show d + 2 = (d + 1) + 1 by omega,
                        list_pow_add ([0] : List (Fin 2)) (d + 1) 1, append_assoc_lb]; rfl
                    rw [show 4 + (d + 1) = d + 5 by omega] at htot
                    simpa [evalStackCfg, hLenc] using htot

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
