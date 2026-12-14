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
# Right-Facing Step Soundness Shard A (`SolutionPart1`) for `797:#676 / 608:#511`

Proves full `evalOneSidedValid` invariance, `UnifiedJBLU`, `GSFinalStepDir`, and raw `tm676`
multi-step simulation for the right-facing control mode `.rB` of
`m_1rb1rf_1lc0rb_1rd0lc_1le1ra_0rc1lb_hhh1re` on top of locked `SolutionPart0`.

Public exports (zero collisions with `SolutionPart0` and `SolutionPart2`–`SolutionPart8`):
- `step_sound_rB`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

-- ============================================================================
-- Section 1: Private `validL`, `validR`, and `headOkL` Structural Helpers
-- ============================================================================

private lemma tag_val_eq0 (d : ℕ) : (tagWordStackCount d).1.val = 0 ↔ d = 0 := by
  simp only [tagWordStackCount]; omega

private lemma tag_val_eq1 (d : ℕ) : (tagWordStackCount d).1.val = 1 ↔ d = 1 := by
  simp only [tagWordStackCount]; omega

private lemma tag_val_eq2 (d : ℕ) : (tagWordStackCount d).1.val = 2 ↔ d = 2 := by
  simp only [tagWordStackCount]; omega

private lemma tag_val_ge1 (d : ℕ) : 1 ≤ (tagWordStackCount d).1.val ↔ 1 ≤ d := by
  simp only [tagWordStackCount]; omega

private lemma tag_val_ge2 (d : ℕ) : 2 ≤ (tagWordStackCount d).1.val ↔ 2 ≤ d := by
  simp only [tagWordStackCount]; omega

private lemma tag_val_lt2 (d : ℕ) : (tagWordStackCount d).1.val < 2 ↔ d < 2 := by
  simp only [tagWordStackCount]; omega

private lemma validL_singleton_ne_LZ {t : TokL} {d : ℕ} (h : validL [(t, d)]) : t ≠ .LZ := by
  intro ht; subst ht
  have htail := h.2
  simp [checkWordStackTail, tailOkL] at htail

private lemma validR_singleton_ne_RZ {t : TokR} {d : ℕ} (h : validR [(t, d)]) : t ≠ .RZ := by
  intro ht; subst ht
  have htail := h.2
  simp [checkWordStackTail, tailOkR] at htail

private lemma winOkL_top {f₁ f₂ : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validL (f₁ :: f₂ :: rest)) :
    winOkL (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2)
      (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = true := by
  have hw := h.1
  cases rest with
  | nil => simpa [checkWordStackWindows] using hw
  | cons f₃ rest₃ =>
      simp only [checkWordStackWindows, Bool.and_eq_true] at hw
      simpa using hw.1

private lemma winOkR_top {f₁ f₂ : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validR (f₁ :: f₂ :: rest)) :
    winOkR (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2)
      (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = true := by
  have hw := h.1
  cases rest with
  | nil => simpa [checkWordStackWindows] using hw
  | cons f₃ rest₃ =>
      simp only [checkWordStackWindows, Bool.and_eq_true] at hw
      simpa using hw.1

private lemma validL_head_ne {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest)) : t₁ ≠ t₂ := by
  have hw := winOkL_top h
  intro heq; subst heq
  simp [winOkL] at hw

private lemma validL_LZ_LO {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.LZ, d₁) :: (.LO, d₂) :: rest)) :
    (d₁ = 0 ∧ 2 ≤ d₂) ∨ (1 ≤ d₁ ∧ d₂ = 1) := by
  have hw := winOkL_top h
  have h12 :
      (if (tagWordStackCount d₂).1.val == 0 then false
       else if (tagWordStackCount d₁).1.val == 0 then (tagWordStackCount d₂).1.val != 1
       else decide ((tagWordStackCount d₂).1.val < 2)) = true := by
    simpa [winOkL] using hw
  by_cases hd2_0 : d₂ = 0
  · subst hd2_0; simp [tagWordStackCount] at h12
  · have h2ne0 : ((tagWordStackCount d₂).1.val == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro hc; exact hd2_0 ((tag_val_eq0 d₂).mp hc)
    rw [if_neg (by simp [h2ne0])] at h12
    by_cases hd1_0 : d₁ = 0
    · subst hd1_0
      rw [if_pos (by decide)] at h12
      have hne1 : (tagWordStackCount d₂).1.val ≠ 1 := by
        simpa [bne_iff_ne] using h12
      have hd2_ne1 : d₂ ≠ 1 := fun hc => hne1 ((tag_val_eq1 d₂).mpr hc)
      exact Or.inl ⟨rfl, by omega⟩
    · have h1ne0 : ((tagWordStackCount d₁).1.val == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro hc; exact hd1_0 ((tag_val_eq0 d₁).mp hc)
      rw [if_neg (by simp [h1ne0])] at h12
      have hlt2 : d₂ < 2 := (tag_val_lt2 d₂).mp (of_decide_eq_true h12)
      exact Or.inr ⟨by omega, by omega⟩

private lemma validL_cons_LZ_LO1 {t₁ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (.LZ, d₂) :: (.LO, 1) :: rest)) : d₂ = 1 := by
  have hw := winOkL_top h
  have hne : t₁ ≠ .LZ := validL_head_ne h
  have hbeq : (t₁ == .LZ) = false := by simp [hne]
  simp only [winOkL, List.head?_cons, Option.map_some, hbeq, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at hw
  have h23 := hw.2
  simp only [tagWordStackCount, Nat.min_eq_left (by omega : 1 ≤ 4), beq_self_eq_true,
    ↓reduceIte, beq_iff_eq] at h23
  omega

private lemma winOkL_pair {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {opt : Option (TokL × ℕ)}
    (htne : t₁ ≠ t₂)
    (hLZLO : t₁ = .LZ → t₂ = .LO → (d₁ = 0 ∧ 2 ≤ d₂) ∨ (1 ≤ d₁ ∧ d₂ = 1))
    (hok23 : t₂ = .LZ → opt = some (.LO, 1) → d₂ = 1) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
      (opt.map fun f => (f.1, tagWordStackCount f.2)) = true := by
  have hbeq : (t₁ == t₂) = false := by simp [htne]
  dsimp only [winOkL]
  rw [if_neg (by simp [hbeq])]
  simp only [Bool.and_eq_true]
  constructor
  · cases t₁ with
    | LO | LW => rfl
    | LZ =>
        cases t₂ with
        | LZ | LW => rfl
        | LO =>
            rcases hLZLO rfl rfl with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
            · subst hd1; simp [tagWordStackCount]; omega
            · subst hd2; simp [tagWordStackCount]; omega
  · cases t₂ with
    | LO | LW => rfl
    | LZ =>
        cases opt with
        | none => rfl
        | some f₃ =>
            rcases f₃ with ⟨t₃, d₃⟩
            cases t₃ with
            | LZ | LW => rfl
            | LO =>
                by_cases hd3 : d₃ = 1
                · subst hd3
                  have hd2 : d₂ = 1 := hok23 rfl rfl
                  subst hd2; decide
                · have hne1 : ((tagWordStackCount d₃).1.val == 1) = false := by
                    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; exact hd3 ((tag_val_eq1 d₃).mp h)
                  simp [hne1]

private lemma validL_cons_of {t₁ : TokL} {d₁ : ℕ} {rest : List (TokL × ℕ)}
    (hrest : validL rest)
    (hsingle : rest = [] → t₁ ≠ .LZ)
    (hne : ∀ t₂ d₂ r, rest = (t₂, d₂) :: r → t₁ ≠ t₂)
    (hLZLO : ∀ d₂ r, t₁ = .LZ → rest = (.LO, d₂) :: r →
      (d₁ = 0 ∧ 2 ≤ d₂) ∨ (1 ≤ d₁ ∧ d₂ = 1))
    (hok23 : ∀ d₂ r, rest = (.LZ, d₂) :: (.LO, 1) :: r → d₂ = 1) :
    validL ((t₁, d₁) :: rest) := by
  cases rest with
  | nil =>
      refine ⟨rfl, ?_⟩
      have ht := hsingle rfl
      cases t₁ <;> simp [checkWordStackTail, tailOkL] at ht ⊢
  | cons f₂ rest₂ =>
      rcases f₂ with ⟨t₂, d₂⟩
      have htne : t₁ ≠ t₂ := hne t₂ d₂ rest₂ rfl
      have htail : checkWordStackTail tailOkL ((t₁, d₁) :: (t₂, d₂) :: rest₂) = true := hrest.2
      cases rest₂ with
      | nil =>
          refine ⟨?_, htail⟩
          simpa [checkWordStackWindows] using
            winOkL_pair (opt := none) htne
              (fun h1 h2 => by subst h2; exact hLZLO d₂ [] h1 rfl)
              (fun _ hc => by cases hc)
      | cons f₃ rest₃ =>
          rcases f₃ with ⟨t₃, d₃⟩
          refine ⟨?_, htail⟩
          simp only [checkWordStackWindows, Bool.and_eq_true]
          refine ⟨?_, hrest.1⟩
          simpa using
            winOkL_pair (opt := some (t₃, d₃)) htne
              (fun h1 h2 => by subst h2; exact hLZLO d₂ ((t₃, d₃) :: rest₃) h1 rfl)
              (fun h2 h3 => by subst h2; cases h3; exact hok23 d₂ rest₃ rfl)

private lemma validR_head_ne {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest)) : t₁ ≠ t₂ := by
  have hw := winOkR_top h
  intro heq; subst heq
  cases t₁ <;> simp [winOkR] at hw

private lemma validR_RZ_RO {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RZ, d₁) :: (.RO, d₂) :: rest)) : d₁ = 0 := by
  have hw := winOkR_top h
  simp only [winOkR, beq_iff_eq] at hw
  exact (tag_val_eq0 d₁).mp hw

private lemma validR_cons_of {t₁ : TokR} {d₁ : ℕ} {rest : List (TokR × ℕ)}
    (hrest : validR rest)
    (hsingle : rest = [] → t₁ ≠ .RZ)
    (hne : ∀ t₂ d₂ r, rest = (t₂, d₂) :: r → t₁ ≠ t₂)
    (hRZRO : ∀ d₂ r, t₁ = .RZ → rest = (.RO, d₂) :: r → d₁ = 0) :
    validR ((t₁, d₁) :: rest) := by
  cases rest with
  | nil =>
      refine ⟨rfl, ?_⟩
      have ht := hsingle rfl
      cases t₁ <;> simp [checkWordStackTail, tailOkR] at ht ⊢
  | cons f₂ rest₂ =>
      rcases f₂ with ⟨t₂, d₂⟩
      have htne : t₁ ≠ t₂ := hne t₂ d₂ rest₂ rfl
      have hwin : ∀ opt, winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt = true := by
        intro opt
        cases t₁ with
        | RO => cases t₂ with | RO => exact absurd rfl htne | RZ | RT => rfl
        | RT => cases t₂ with | RT => exact absurd rfl htne | RZ | RO => rfl
        | RZ =>
            cases t₂ with
            | RZ => exact absurd rfl htne
            | RT => rfl
            | RO =>
                have hd1 : d₁ = 0 := hRZRO d₂ rest₂ rfl rfl
                subst hd1; rfl
      have htail : checkWordStackTail tailOkR ((t₁, d₁) :: (t₂, d₂) :: rest₂) = true := hrest.2
      cases rest₂ with
      | nil => exact ⟨hwin none, htail⟩
      | cons f₃ rest₃ =>
          refine ⟨?_, htail⟩
          simp only [checkWordStackWindows, Bool.and_eq_true]
          exact ⟨hwin (some (f₃.1, tagWordStackCount f₃.2)), hrest.1⟩

private lemma validR_recount_RT {d d' : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RT, d) :: rest)) : validR ((.RT, d') :: rest) :=
  validR_cons_of (validR_tail h) (fun _ => by decide)
    (fun _ _ _ hr => by subst hr; exact validR_head_ne h) (fun _ _ hc _ => (by cases hc))

private lemma validR_decRT {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RT, d) :: rest)) : validR (decRT d rest) := by
  cases d with
  | zero => exact validR_tail h
  | succ d => exact validR_recount_RT h

private lemma validR_decRZ_of_ge1 {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RZ, d + 1) :: rest)) : validR ((.RZ, d) :: rest) := by
  refine validR_cons_of (validR_tail h) ?_ ?_ ?_
  · intro hnil; subst hnil; exact absurd rfl (validR_singleton_ne_RZ h)
  · intro t₂ d₂ r hr; subst hr; exact validR_head_ne h
  · intro d₂ r _ hr; subst hr; have := validR_RZ_RO h; omega

private lemma validR_pushRO (n : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushRO n R) := by
  cases n with
  | zero => exact h
  | succ n =>
      cases R with
      | nil => exact validR_cons_of ⟨rfl, rfl⟩ (fun _ => by decide) (fun _ _ _ hc => (by cases hc)) (fun _ _ hc _ => (by cases hc))
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO =>
              exact validR_cons_of (validR_tail h) (fun _ => by decide)
                (fun _ _ _ hr => by subst hr; exact validR_head_ne h) (fun _ _ hc _ => (by cases hc))
          | RZ => exact validR_cons_of h (fun hc => (by cases hc)) (fun _ _ _ hr => (by cases hr; decide)) (fun _ _ hc _ => (by cases hc))
          | RT => exact validR_cons_of h (fun hc => (by cases hc)) (fun _ _ _ hr => (by cases hr; decide)) (fun _ _ hc _ => (by cases hc))

private lemma validL_recount_LO {d d' : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.LO, d) :: rest)) : validL ((.LO, d') :: rest) :=
  validL_cons_of (validL_tail h) (fun _ => by decide)
    (fun _ _ _ hr => by subst hr; exact validL_head_ne h)
    (fun _ _ hc _ => (by cases hc))
    (fun _ _ hr => by subst hr; exact validL_cons_LZ_LO1 h)

private lemma validL_recount_LW {d d' : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.LW, d) :: rest)) : validL ((.LW, d') :: rest) :=
  validL_cons_of (validL_tail h) (fun _ => by decide)
    (fun _ _ _ hr => by subst hr; exact validL_head_ne h)
    (fun _ _ hc _ => (by cases hc))
    (fun _ _ hr => by subst hr; exact validL_cons_LZ_LO1 h)

private lemma validL_decLW {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.LW, d) :: rest)) : validL (decLW d rest) := by
  cases d with
  | zero => exact validL_tail h
  | succ d => exact validL_recount_LW h

private lemma validL_pushLO_of_no_bad {n : ℕ} {L : List (TokL × ℕ)}
    (h : validL L) (hnobad : ∀ d r, L = (.LZ, d) :: (.LO, 1) :: r → d = 1) :
    validL (pushLO n L) := by
  cases n with
  | zero => exact h
  | succ n =>
      cases L with
      | nil =>
          exact validL_cons_of ⟨rfl, rfl⟩ (fun _ => by decide)
            (fun _ _ _ hc => (by cases hc)) (fun _ _ hc _ => (by cases hc)) (fun _ _ hc => (by cases hc))
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LO => exact validL_recount_LO h
          | LZ =>
              exact validL_cons_of h (fun hc => (by cases hc))
                (fun _ _ _ hr => (by cases hr; decide))
                (fun _ _ hc _ => (by cases hc))
                (fun d₂ r hr => by cases hr; exact hnobad d r rfl)
          | LW =>
              exact validL_cons_of h (fun hc => (by cases hc))
                (fun _ _ _ hr => (by cases hr; decide))
                (fun _ _ hc _ => (by cases hc))
                (fun _ _ hr => (by cases hr))

private lemma validL_pushLW_of_no_bad {n : ℕ} {L : List (TokL × ℕ)}
    (h : validL L) (hnobad : ∀ d r, L = (.LZ, d) :: (.LO, 1) :: r → d = 1) :
    validL (pushLW n L) := by
  cases n with
  | zero => exact h
  | succ n =>
      cases L with
      | nil =>
          exact validL_cons_of ⟨rfl, rfl⟩ (fun _ => by decide)
            (fun _ _ _ hc => (by cases hc)) (fun _ _ hc _ => (by cases hc)) (fun _ _ hc => (by cases hc))
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW => exact validL_recount_LW h
          | LZ =>
              exact validL_cons_of h (fun hc => (by cases hc))
                (fun _ _ _ hr => (by cases hr; decide))
                (fun _ _ hc _ => (by cases hc))
                (fun d₂ r hr => by cases hr; exact hnobad d r rfl)
          | LO =>
              exact validL_cons_of h (fun hc => (by cases hc))
                (fun _ _ _ hr => (by cases hr; decide))
                (fun _ _ hc _ => (by cases hc))
                (fun _ _ hr => (by cases hr))

private lemma pushLO_starts_LO_ge (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ e rest, pushLO (n + 1) L = (.LO, e) :: rest ∧ n ≤ e := by
  cases L with
  | nil => exact ⟨n, [], rfl, le_rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LO => exact ⟨d + n + 1, rest, rfl, by omega⟩
      | LZ => exact ⟨n, (.LZ, d) :: rest, rfl, le_rfl⟩
      | LW => exact ⟨n, (.LW, d) :: rest, rfl, le_rfl⟩

private lemma pushLW_starts_LW (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ e rest, pushLW (n + 1) L = (.LW, e) :: rest := by
  cases L with
  | nil => exact ⟨n, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW => exact ⟨d + n + 1, rest, rfl⟩
      | LZ => exact ⟨n, (.LZ, d) :: rest, rfl⟩
      | LO => exact ⟨n, (.LO, d) :: rest, rfl⟩

private lemma pushRO_starts_RO (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ e rest, pushRO (n + 1) R = (.RO, e) :: rest := by
  cases R with
  | nil => exact ⟨n, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact ⟨d + n + 1, rest, rfl⟩
      | RZ => exact ⟨n, (.RZ, d) :: rest, rfl⟩
      | RT => exact ⟨n, (.RT, d) :: rest, rfl⟩

private lemma headOkL_rB_elim {L : List (TokL × ℕ)}
    (h : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) :
    L ≠ [] ∧
    (∀ d Lt, L = (.LO, d) :: Lt → 2 ≤ d) ∧
    (∀ d Lt, L = (.LZ, d) :: (.LO, 1) :: Lt → d = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnil; subst hnil; simp [headOkL] at h
  · intro d Lt hL; subst hL
    simp only [List.take, List.map, headOkL, decide_eq_true_eq] at h
    exact (tag_val_ge2 d).mp h
  · intro d Lt hL; subst hL
    simp only [List.take, List.map, headOkL, tagWordStackCount,
      Nat.min_eq_left (by omega : 1 ≤ 4), beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
    omega

private lemma headOkL_rB_of_LO {d : ℕ} (hd : 2 ≤ d) (Lt : List (TokL × ℕ)) :
    headOkL .rB ((((.LO, d) :: Lt).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  simp only [List.take, List.map, headOkL, decide_eq_true_eq]
  exact (tag_val_ge2 d).mpr hd

private lemma headOkL_rB_of_LW (d : ℕ) (Lt : List (TokL × ℕ)) :
    headOkL .rB ((((.LW, d) :: Lt).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases Lt <;> rfl

private lemma headOkL_rB_of_LZ_no_LO1 (d : ℕ) (Lt : List (TokL × ℕ))
    (hno : ∀ r, Lt ≠ (.LO, 1) :: r) :
    headOkL .rB ((((.LZ, d) :: Lt).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases Lt with
  | nil => rfl
  | cons f₂ rest =>
      rcases f₂ with ⟨t₂, d₂⟩
      cases t₂ with
      | LZ | LW => rfl
      | LO =>
          have hd2 : d₂ ≠ 1 := fun hc => hno rest (by rw [hc])
          have hne1 : ((tagWordStackCount d₂).1.val == 1) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro hc; exact hd2 ((tag_val_eq1 d₂).mp hc)
          simp [headOkL, hne1]

private lemma dfaOkProp_lC_of_LO_ge1 {d : ℕ} (hd : 1 ≤ d) (Lt : List (TokL × ℕ))
    (R : List (TokR × ℕ)) :
    dfaOkProp .lC ((.LO, d) :: Lt) R := by
  dsimp only [dfaOkProp]
  refine ⟨fun _ => ⟨fun _ _ _ hc => (by cases hc), fun _ hc => (by cases hc; omega)⟩,
    fun _ _ _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩

private lemma dfaOkProp_lC_of_r0RO_rB {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hB : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hRO : ∃ d rest, R = (.RO, d) :: rest) :
    dfaOkProp .lC L R := by
  dsimp only [dfaOkProp]
  rcases headOkL_rB_elim hB with ⟨_, hLO, hLZ⟩
  refine ⟨fun _ => ⟨fun d rest hd hc => hd (hLZ d rest hc),
      fun rest hc => by have := hLO 0 ((.LZ, 0) :: (.LO, 2) :: rest) hc; omega⟩,
    fun hn => absurd hRO hn,
    fun ⟨_, _, h2⟩ => by rcases hRO with ⟨_, _, h1⟩; rw [h1] at h2; cases h2⟩

-- ============================================================================
-- Section 2: `validL` Preservation for `pushLZ`, `pushL111Drop0`, `pushL013kDrop0`
-- ============================================================================

private lemma validL_pushLZ_rB (d : ℕ) {L : List (TokL × ℕ)}
    (hvL : validL L)
    (hB : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hno21 : ∀ rest, L ≠ (.LZ, 2) :: (.LO, 1) :: rest) :
    let L1 := pushLZ (d + 1) L
    validL L1 ∧
    headOkL .rB ((L1.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
    (∃ e rest, L1 = (.LZ, e) :: rest ∨ L1 = (.LW, e) :: rest) ∧
    (∀ k rest, L1 ≠ (.LZ, k) :: (.LO, 1) :: rest) := by
  rcases headOkL_rB_elim hB with ⟨hne, hLO_ge2, hLZ_eq2⟩
  cases L with
  | nil => exact absurd rfl hne
  | cons f Lt =>
      rcases f with ⟨t, dL⟩
      cases t with
      | LW =>
          dsimp only [pushLZ]
          refine ⟨validL_cons_of hvL (fun hc => (by cases hc))
              (fun _ _ _ hr => (by cases hr; decide))
              (fun _ _ _ hr => (by cases hr)) (fun _ _ hr => (by cases hr)),
            headOkL_rB_of_LZ_no_LO1 d ((.LW, dL) :: Lt) (fun _ hc => (by cases hc)),
            ⟨d, (.LW, dL) :: Lt, Or.inl rfl⟩,
            fun _ _ hc => (by cases hc)⟩
      | LO =>
          have hdL : 2 ≤ dL := hLO_ge2 dL Lt rfl
          cases d with
          | zero =>
              have h1 : pushLZ 1 ((.LO, dL) :: Lt) = (.LZ, 0) :: (.LO, dL) :: Lt := by
                cases dL with | zero => rfl | succ d1 => cases d1 <;> rfl
              dsimp only; rw [h1]
              refine ⟨validL_cons_of hvL (fun hc => (by cases hc))
                  (fun _ _ _ hr => (by cases hr; decide))
                  (fun d₂ _ _ hr => by cases hr; exact Or.inl ⟨rfl, hdL⟩)
                  (fun _ _ hr => (by cases hr)),
                headOkL_rB_of_LZ_no_LO1 0 ((.LO, dL) :: Lt) (fun _ hc => (by cases hc; omega)),
                ⟨0, (.LO, dL) :: Lt, Or.inl rfl⟩,
                fun _ _ hc => (by cases hc; omega)⟩
          | succ n' =>
              obtain ⟨e, rfl⟩ : ∃ e, dL = e + 2 := ⟨dL - 2, by omega⟩
              set mid := match e with | 0 => pushLW 1 Lt | r + 1 => (.LW, 0) :: (.LO, r) :: Lt
              have hmid_val : validL mid ∧ ∃ e' rest', mid = (.LW, e') :: rest' := by
                cases e with
                | zero =>
                    refine ⟨validL_pushLW_of_no_bad (validL_tail hvL) (fun d₂ r hr => by
                      subst hr; exact validL_cons_LZ_LO1 hvL), pushLW_starts_LW 0 Lt⟩
                | succ r =>
                    refine ⟨validL_cons_of (validL_recount_LO hvL) (fun hc => (by cases hc))
                        (fun _ _ _ hr => (by cases hr; decide))
                        (fun _ _ hc _ => (by cases hc)) (fun _ _ hr => (by cases hr)),
                      ⟨0, (.LO, r) :: Lt, rfl⟩⟩
              rcases hmid_val with ⟨hmv, e', rest', hmeq⟩
              rw [hmeq] at hmv
              cases n' with
              | zero =>
                  have hp : pushLZ 2 ((.LO, e + 2) :: Lt) = mid := rfl
                  dsimp only; rw [hp, hmeq]
                  exact ⟨hmv, headOkL_rB_of_LW e' rest', ⟨e', rest', Or.inr rfl⟩,
                    fun _ _ hc => (by cases hc)⟩
              | succ z =>
                  have hp : pushLZ (z + 3) ((.LO, e + 2) :: Lt) = (.LZ, z) :: mid := rfl
                  dsimp only; rw [hp, hmeq]
                  refine ⟨validL_cons_of hmv (fun hc => (by cases hc))
                      (fun _ _ _ hr => (by cases hr; decide))
                      (fun _ _ _ hr => (by cases hr)) (fun _ _ hr => (by cases hr)),
                    headOkL_rB_of_LZ_no_LO1 z ((.LW, e') :: rest') (fun _ hc => (by cases hc)),
                    ⟨z, (.LW, e') :: rest', Or.inl rfl⟩,
                    fun _ _ hc => (by cases hc)⟩
      | LZ =>
          cases Lt with
          | nil => exact absurd rfl (validL_singleton_ne_LZ hvL)
          | cons f₂ Lt2 =>
              rcases f₂ with ⟨t₂, e₂⟩
              cases t₂ with
              | LZ => exact absurd rfl (validL_head_ne hvL)
              | LW =>
                  dsimp only [pushLZ]
                  refine ⟨validL_cons_of (validL_tail hvL) (fun hc => (by cases hc))
                      (fun _ _ _ hr => (by cases hr; decide))
                      (fun _ _ _ hr => (by cases hr)) (fun _ _ hr => (by cases hr)),
                    headOkL_rB_of_LZ_no_LO1 (dL + d + 1) ((.LW, e₂) :: Lt2) (fun _ hc => (by cases hc)),
                    ⟨dL + d + 1, (.LW, e₂) :: Lt2, Or.inl rfl⟩,
                    fun _ _ hc => (by cases hc)⟩
              | LO =>
                  rcases validL_LZ_LO hvL with ⟨hdL0, he2⟩ | ⟨_, he1⟩
                  · subst hdL0
                    obtain ⟨e, rfl⟩ : ∃ e, e₂ = e + 2 := ⟨e₂ - 2, by omega⟩
                    set mid := match e with | 0 => pushLW 1 Lt2 | r + 1 => (.LW, 0) :: (.LO, r) :: Lt2
                    have hmid_val : validL mid ∧ ∃ e' rest', mid = (.LW, e') :: rest' := by
                      cases e with
                      | zero =>
                          refine ⟨validL_pushLW_of_no_bad (validL_tail (validL_tail hvL))
                              (fun d₂ r hr => by subst hr; exact validL_cons_LZ_LO1 (validL_tail hvL)),
                            pushLW_starts_LW 0 Lt2⟩
                      | succ r =>
                          refine ⟨validL_cons_of (validL_recount_LO (validL_tail hvL))
                              (fun hc => (by cases hc))
                              (fun _ _ _ hr => (by cases hr; decide))
                              (fun _ _ hc _ => (by cases hc)) (fun _ _ hr => (by cases hr)),
                            ⟨0, (.LO, r) :: Lt2, rfl⟩⟩
                    rcases hmid_val with ⟨hmv, e', rest', hmeq⟩
                    rw [hmeq] at hmv
                    cases d with
                    | zero =>
                        have hp : pushLZ 1 ((.LZ, 0) :: (.LO, e + 2) :: Lt2) = mid := rfl
                        dsimp only; rw [hp, hmeq]
                        exact ⟨hmv, headOkL_rB_of_LW e' rest', ⟨e', rest', Or.inr rfl⟩,
                          fun _ _ hc => (by cases hc)⟩
                    | succ z =>
                        have hp : pushLZ (z + 2) ((.LZ, 0) :: (.LO, e + 2) :: Lt2) = (.LZ, z) :: mid := by
                          simp [pushLZ, mid]; rfl
                        dsimp only; rw [hp, hmeq]
                        refine ⟨validL_cons_of hmv (fun hc => (by cases hc))
                            (fun _ _ _ hr => (by cases hr; decide))
                            (fun _ _ _ hr => (by cases hr)) (fun _ _ hr => (by cases hr)),
                          headOkL_rB_of_LZ_no_LO1 z ((.LW, e') :: rest') (fun _ hc => (by cases hc)),
                          ⟨z, (.LW, e') :: rest', Or.inl rfl⟩,
                          fun _ _ hc => (by cases hc)⟩
                  · subst he1
                    have hdL2 : dL = 2 := hLZ_eq2 dL Lt2 rfl
                    subst hdL2
                    exact absurd rfl (hno21 Lt2)

private lemma validL_pushL111Drop0_rB {L : List (TokL × ℕ)}
    (hvL : validL L)
    (hB : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    validL (pushL111Drop0 L) ∧
    ∃ e rest, pushL111Drop0 L = (.LO, e) :: rest ∧ 2 ≤ e := by
  rcases headOkL_rB_elim hB with ⟨_, _, hLZ_eq2⟩
  rcases hZW with ⟨dL, Lt, rfl | rfl⟩
  · cases dL with
    | zero =>
        simp only [pushL111Drop0]
        refine ⟨validL_pushLO_of_no_bad (validL_tail hvL) (fun d₂ r hr => by
            subst hr; exact absurd rfl (validL_head_ne hvL)),
          pushLO_starts_LO_ge 2 Lt⟩
    | succ dL' =>
        simp only [pushL111Drop0]
        have hv_dec : validL ((.LZ, dL') :: Lt) := by
          refine validL_cons_of (validL_tail hvL) ?_ ?_ ?_ ?_
          · intro hnil; subst hnil; exact absurd rfl (validL_singleton_ne_LZ hvL)
          · intro t₂ d₂ r hr; subst hr; exact validL_head_ne hvL
          · intro d₂ r _ hr; subst hr
            rcases validL_LZ_LO hvL with ⟨hc, _⟩ | ⟨_, hd2⟩
            · omega
            · subst hd2
              have heq2 : dL' + 1 = 2 := hLZ_eq2 (dL' + 1) r rfl
              exact Or.inr ⟨by omega, rfl⟩
          · intro d₂ r hr; subst hr; exact absurd rfl (validL_head_ne hvL)
        refine ⟨validL_cons_of hv_dec (fun hc => (by cases hc))
            (fun _ _ _ hr => (by cases hr; decide))
            (fun _ _ hc _ => (by cases hc))
            (fun d₂ r hr => by
              cases hr
              have heq2 : dL' + 1 = 2 := hLZ_eq2 (dL' + 1) r rfl
              omega),
          ⟨2, (.LZ, dL') :: Lt, rfl, le_rfl⟩⟩
  · simp only [pushL111Drop0]
    have hv3 : validL (pushLO 3 (decLW dL Lt)) := by
      refine validL_pushLO_of_no_bad (validL_decLW hvL) ?_
      cases dL with
      | zero => intro d₂ r hr; subst hr; exact validL_cons_LZ_LO1 hvL
      | succ dL' => intro _ _ hr; cases hr
    rcases pushLO_starts_LO_ge 2 (decLW dL Lt) with ⟨e, rest, heq, he2⟩
    have hvLZ : validL ((.LZ, 0) :: pushLO 3 (decLW dL Lt)) := by
      rw [heq] at hv3 ⊢
      exact validL_cons_of hv3 (fun hc => (by cases hc))
        (fun _ _ _ hr => (by cases hr; decide))
        (fun d₂ _ _ hr => by cases hr; exact Or.inl ⟨rfl, he2⟩)
        (fun _ _ hr => (by cases hr))
    refine ⟨validL_cons_of hvLZ (fun hc => (by cases hc))
        (fun _ _ _ hr => (by cases hr; decide))
        (fun _ _ hc _ => (by cases hc))
        (fun _ _ hr => by rw [heq] at hr; cases hr; omega),
      ⟨2, (.LZ, 0) :: pushLO 3 (decLW dL Lt), rfl, le_rfl⟩⟩

private lemma validL_pushL013kDrop0_rB (d : ℕ) {L : List (TokL × ℕ)}
    (hvL : validL L)
    (hB : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    let L' := pushL013kDrop0 (d + 1) L
    validL L' ∧
    headOkL .rB ((L'.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
    (∀ rest, L' ≠ (.LZ, 2) :: (.LO, 1) :: rest) := by
  rcases headOkL_rB_elim hB with ⟨_, _, hLZ_eq2⟩
  rcases hZW with ⟨dL, Lt, rfl | rfl⟩
  · cases dL with
    | zero =>
        simp only [pushL013kDrop0]
        have hvLO : validL (pushLO (3 * (d + 1)) Lt) :=
          validL_pushLO_of_no_bad (validL_tail hvL)
            (fun _ _ hr => by subst hr; exact absurd rfl (validL_head_ne hvL))
        have h3 : 3 * (d + 1) = (3 * d + 2) + 1 := by omega
        rw [h3] at hvLO ⊢
        rcases pushLO_starts_LO_ge (3 * d + 2) Lt with ⟨e, rest, heq, he2⟩
        rw [heq] at hvLO ⊢
        refine ⟨validL_cons_of hvLO (fun hc => (by cases hc))
            (fun _ _ _ hr => (by cases hr; decide))
            (fun d₂ _ _ hr => by cases hr; exact Or.inl ⟨rfl, by omega⟩)
            (fun _ _ hr => (by cases hr)),
          headOkL_rB_of_LZ_no_LO1 0 ((.LO, e) :: rest) (fun _ hc => (by cases hc; omega)),
          fun _ hc => (by cases hc)⟩
    | succ dL' =>
        simp only [pushL013kDrop0]
        have hv_dec : validL ((.LZ, dL') :: Lt) := by
          refine validL_cons_of (validL_tail hvL) ?_ ?_ ?_ ?_
          · intro hnil; subst hnil; exact absurd rfl (validL_singleton_ne_LZ hvL)
          · intro t₂ d₂ r hr; subst hr; exact validL_head_ne hvL
          · intro d₂ r _ hr; subst hr
            rcases validL_LZ_LO hvL with ⟨hc, _⟩ | ⟨_, hd2⟩
            · omega
            · subst hd2
              have heq2 : dL' + 1 = 2 := hLZ_eq2 (dL' + 1) r rfl
              exact Or.inr ⟨by omega, rfl⟩
          · intro d₂ r hr; subst hr; exact absurd rfl (validL_head_ne hvL)
        have hvLO : validL ((.LO, 3 * (d + 1) - 1) :: (.LZ, dL') :: Lt) :=
          validL_cons_of hv_dec (fun hc => (by cases hc))
            (fun _ _ _ hr => (by cases hr; decide))
            (fun _ _ hc _ => (by cases hc))
            (fun _ r hr => by
              cases hr
              have heq2 : dL' + 1 = 2 := hLZ_eq2 (dL' + 1) r rfl
              omega)
        refine ⟨validL_cons_of hvLO (fun hc => (by cases hc))
            (fun _ _ _ hr => (by cases hr; decide))
            (fun d₂ _ _ hr => by cases hr; exact Or.inl ⟨rfl, by omega⟩)
            (fun _ _ hr => (by cases hr)),
          headOkL_rB_of_LZ_no_LO1 0 ((.LO, 3 * (d + 1) - 1) :: (.LZ, dL') :: Lt)
            (fun _ hc => (by cases hc)),
          fun _ hc => (by cases hc)⟩
  · simp only [pushL013kDrop0]
    have hv3 : validL (pushLO 3 (decLW dL Lt)) := by
      refine validL_pushLO_of_no_bad (validL_decLW hvL) ?_
      cases dL with
      | zero => intro d₂ r hr; subst hr; exact validL_cons_LZ_LO1 hvL
      | succ dL' => intro _ _ hr; cases hr
    rcases pushLO_starts_LO_ge 2 (decLW dL Lt) with ⟨e, rest, heq, he2⟩
    have hvLZ : validL ((.LZ, 0) :: pushLO 3 (decLW dL Lt)) := by
      rw [heq] at hv3 ⊢
      exact validL_cons_of hv3 (fun hc => (by cases hc))
        (fun _ _ _ hr => (by cases hr; decide))
        (fun d₂ _ _ hr => by cases hr; exact Or.inl ⟨rfl, he2⟩)
        (fun _ _ hr => (by cases hr))
    have hvLO : validL ((.LO, 3 * (d + 1) - 1) :: (.LZ, 0) :: pushLO 3 (decLW dL Lt)) :=
      validL_cons_of hvLZ (fun hc => (by cases hc))
        (fun _ _ _ hr => (by cases hr; decide))
        (fun _ _ hc _ => (by cases hc))
        (fun _ _ hr => by rw [heq] at hr; cases hr; omega)
    refine ⟨validL_cons_of hvLO (fun hc => (by cases hc))
        (fun _ _ _ hr => (by cases hr; decide))
        (fun d₂ _ _ hr => by cases hr; exact Or.inl ⟨rfl, by omega⟩)
        (fun _ _ hr => (by cases hr)),
      headOkL_rB_of_LZ_no_LO1 0 ((.LO, 3 * (d + 1) - 1) :: (.LZ, 0) :: pushLO 3 (decLW dL Lt))
        (fun _ hc => (by cases hc)),
      fun _ hc => (by cases hc)⟩

-- ============================================================================
-- Section 3: `HalfUpdate` & `bitLen` Helpers
-- ============================================================================

private lemma bitLen_pushL111Drop0 {L : List (TokL × ℕ)}
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    guardedStackBitLen specL (pushL111Drop0 L) = guardedStackBitLen specL L + 2 := by
  rcases hZW with ⟨d, rest, rfl | rfl⟩
  · cases d <;> simp [pushL111Drop0, bitLen_pushLO] <;> omega
  · have h := bitLen_decLW d rest
    simp only [gStackBitLen_cons, frameBitLenL_LW] at h
    simp [pushL111Drop0, bitLen_pushLO]; omega

private lemma bitLen_pushL013kDrop0 {k : ℕ} (hk : 1 ≤ k) {L : List (TokL × ℕ)}
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    guardedStackBitLen specL (pushL013kDrop0 k L) = guardedStackBitLen specL L + 3 * k := by
  rcases hZW with ⟨d, rest, rfl | rfl⟩
  · cases d <;> simp [pushL013kDrop0, bitLen_pushLO] <;> omega
  · have h := bitLen_decLW d rest
    simp only [gStackBitLen_cons, frameBitLenL_LW] at h
    simp [pushL013kDrop0, bitLen_pushLO]; omega

private def wLenL : TokL → ℕ | .LZ => 1 | .LO => 1 | .LW => 5
private def wLenR : TokR → ℕ | .RZ => 1 | .RO => 1 | .RT => 3

private lemma hu_peelL (u v : List (TokL × ℕ)) (t : TokL) (d d' : ℕ) (rest : List (TokL × ℕ))
    (rd wr : ℕ)
    (hrd : guardedStackBitLen specL u + (d - d') * wLenL t = rd)
    (hwr : guardedStackBitLen specL v + (d' - d) * wLenL t = wr) :
    HalfUpdate specL (u ++ (t, d) :: rest) (v ++ (t, d') :: rest) rd wr
      (decide (d' < d ∧ 2 ≤ d)) := by
  have h := halfUpdate_peel specL u v t d d' rest (by cases t <;> decide)
  have hs : specL.stride t = 1 := by cases t <;> rfl
  have hw : (specL.word t).length = wLenL t := by cases t <;> rfl
  rw [hs, hw, Nat.mul_one, Nat.mul_one, hrd, hwr] at h
  exact h

private lemma hu_peelL_nopeel (u v : List (TokL × ℕ)) (t : TokL) (d d' : ℕ) (rest : List (TokL × ℕ))
    (rd wr : ℕ) (hle : d ≤ d')
    (hrd : guardedStackBitLen specL u = rd)
    (hwr : guardedStackBitLen specL v + (d' - d) * wLenL t = wr) :
    HalfUpdate specL (u ++ (t, d) :: rest) (v ++ (t, d') :: rest) rd wr false := by
  have h := hu_peelL u v t d d' rest rd wr
    (by rw [show d - d' = 0 by omega, Nat.zero_mul, Nat.add_zero]; exact hrd) hwr
  have hp : decide (d' < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
  rw [hp] at h; exact h

private lemma hu_peelR (u v : List (TokR × ℕ)) (t : TokR) (d d' : ℕ) (rest : List (TokR × ℕ))
    (rd wr : ℕ)
    (hrd : guardedStackBitLen specR u + (d - d') * wLenR t = rd)
    (hwr : guardedStackBitLen specR v + (d' - d) * wLenR t = wr) :
    HalfUpdate specR (u ++ (t, d) :: rest) (v ++ (t, d') :: rest) rd wr
      (decide (d' < d ∧ 2 ≤ d)) := by
  have h := halfUpdate_peel specR u v t d d' rest (by cases t <;> decide)
  have hs : specR.stride t = 1 := by cases t <;> rfl
  have hw : (specR.word t).length = wLenR t := by cases t <;> rfl
  rw [hs, hw, Nat.mul_one, Nat.mul_one, hrd, hwr] at h
  exact h

private lemma hu_peelR_nopeel (u v : List (TokR × ℕ)) (t : TokR) (d d' : ℕ) (rest : List (TokR × ℕ))
    (rd wr : ℕ) (hle : d ≤ d')
    (hrd : guardedStackBitLen specR u = rd)
    (hwr : guardedStackBitLen specR v + (d' - d) * wLenR t = wr) :
    HalfUpdate specR (u ++ (t, d) :: rest) (v ++ (t, d') :: rest) rd wr false := by
  have h := hu_peelR u v t d d' rest rd wr
    (by rw [show d - d' = 0 by omega, Nat.zero_mul, Nat.add_zero]; exact hrd) hwr
  have hp : decide (d' < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
  rw [hp] at h; exact h

private lemma halfUpdate_prefix_RO_pushRO (pfx : List (TokR × ℕ)) (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR (pfx ++ R) (pushRO (n + 1) R) (guardedStackBitLen specR pfx) (n + 1) false := by
  cases R with
  | nil => simpa [pushRO] using halfUpdate_prefix specR pfx [(.RO, n)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact hu_peelR_nopeel pfx [] .RO d (d + n + 1) rest _ _ (by omega) rfl (by simp [wLenR]; omega)
      | RZ => simpa [pushRO] using halfUpdate_prefix specR pfx [(.RO, n)] ((.RZ, d) :: rest)
      | RT => simpa [pushRO] using halfUpdate_prefix specR pfx [(.RO, n)] ((.RT, d) :: rest)

private lemma halfUpdate_prefix_LO_pushLO (pfx₁ pfx₂ : List (TokL × ℕ)) (n : ℕ)
    (L : List (TokL × ℕ)) :
    HalfUpdate specL (pfx₁ ++ L) (pfx₂ ++ pushLO (n + 1) L)
      (guardedStackBitLen specL pfx₁) (guardedStackBitLen specL pfx₂ + (n + 1)) false := by
  cases L with
  | nil =>
      have h := halfUpdate_prefix specL pfx₁ (pfx₂ ++ [(.LO, n)]) []
      simpa [pushLO, gStackBitLen_append] using h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LO => exact hu_peelL_nopeel pfx₁ pfx₂ .LO d (d + n + 1) rest _ _ (by omega) rfl (by simp [wLenL]; omega)
      | LZ =>
          have h := halfUpdate_prefix specL pfx₁ (pfx₂ ++ [(.LO, n)]) ((.LZ, d) :: rest)
          simpa [pushLO, gStackBitLen_append, List.append_assoc] using h
      | LW =>
          have h := halfUpdate_prefix specL pfx₁ (pfx₂ ++ [(.LO, n)]) ((.LW, d) :: rest)
          simpa [pushLO, gStackBitLen_append, List.append_assoc] using h

private lemma halfUpdate_prefix_LW_pushLW (pfx₁ pfx₂ : List (TokL × ℕ)) (L : List (TokL × ℕ)) :
    HalfUpdate specL (pfx₁ ++ L) (pfx₂ ++ pushLW 1 L)
      (guardedStackBitLen specL pfx₁) (guardedStackBitLen specL pfx₂ + 5) false := by
  cases L with
  | nil =>
      have h := halfUpdate_prefix specL pfx₁ (pfx₂ ++ [(.LW, 0)]) []
      simpa [pushLW, gStackBitLen_append] using h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW => exact hu_peelL_nopeel pfx₁ pfx₂ .LW d (d + 1) rest _ _ (by omega) rfl (by simp [wLenL])
      | LZ =>
          have h := halfUpdate_prefix specL pfx₁ (pfx₂ ++ [(.LW, 0)]) ((.LZ, d) :: rest)
          simpa [pushLW, gStackBitLen_append, List.append_assoc] using h
      | LO =>
          have h := halfUpdate_prefix specL pfx₁ (pfx₂ ++ [(.LW, 0)]) ((.LO, d) :: rest)
          simpa [pushLW, gStackBitLen_append, List.append_assoc] using h

private lemma halfUpdate_pushLZ_rB (d : ℕ) {L : List (TokL × ℕ)} (hL : L ≠ []) (hvL : validL L) :
    ∃ rdL wrL peelL,
      HalfUpdate specL L (pushLZ (d + 1) L) rdL wrL peelL ∧ rdL ≤ 4 ∧ wrL ≤ d + 6 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons f Lt =>
      rcases f with ⟨t, dL⟩
      cases t with
      | LW =>
          exact ⟨0, d + 1, false,
            by simpa [pushLZ] using halfUpdate_prefix specL [] [(.LZ, d)] ((.LW, dL) :: Lt),
            by omega, by omega⟩
      | LO =>
          cases d with
          | zero =>
              exact ⟨0, 1, false,
                by simpa [pushLZ] using halfUpdate_prefix specL [] [(.LZ, 0)] ((.LO, dL) :: Lt),
                by omega, by omega⟩
          | succ n' =>
              cases dL with
              | zero =>
                  exact ⟨0, n' + 2, false,
                    by simpa [pushLZ] using halfUpdate_prefix specL [] [(.LZ, n' + 1)] ((.LO, 0) :: Lt),
                    by omega, by omega⟩
              | succ d1 =>
                  cases d1 with
                  | zero =>
                      exact ⟨0, n' + 2, false,
                        by simpa [pushLZ] using halfUpdate_prefix specL [] [(.LZ, n' + 1)] ((.LO, 1) :: Lt),
                        by omega, by omega⟩
                  | succ e =>
                      cases e with
                      | zero =>
                          cases n' with
                          | zero =>
                              exact ⟨3, 5, false,
                                by simpa [pushLZ] using halfUpdate_prefix_LW_pushLW [(.LO, 2)] [] Lt,
                                by omega, by omega⟩
                          | succ z =>
                              refine ⟨3, z + 6, false, ?_, by omega, by omega⟩
                              simpa [pushLZ, show z + 1 + 5 = z + 6 by omega] using
                                halfUpdate_prefix_LW_pushLW [(.LO, 2)] [(.LZ, z)] Lt
                      | succ r =>
                          cases n' with
                          | zero =>
                              exact ⟨3, 5, _,
                                hu_peelL [] [(.LW, 0)] .LO (r + 3) r Lt 3 5 (by simp [wLenL]) (by simp [wLenL]),
                                by omega, by omega⟩
                          | succ z =>
                              exact ⟨3, z + 6, _,
                                hu_peelL [] [(.LZ, z), (.LW, 0)] .LO (r + 3) r Lt 3 (z + 6)
                                  (by simp [wLenL]) (by simp [wLenL]),
                                by omega, by omega⟩
      | LZ =>
          have hplain : HalfUpdate specL ((.LZ, dL) :: Lt) ((.LZ, dL + d + 1) :: Lt) 0 (d + 1) false :=
            hu_peelL_nopeel [] [] .LZ dL (dL + d + 1) Lt 0 (d + 1) (by omega) rfl (by simp [wLenL]; omega)
          cases Lt with
          | nil => exact ⟨0, d + 1, false, hplain, by omega, by omega⟩
          | cons f₂ Lt2 =>
              rcases f₂ with ⟨t₂, e₂⟩
              cases t₂ with
              | LZ | LW => exact ⟨0, d + 1, false, hplain, by omega, by omega⟩
              | LO =>
                  cases e₂ with
                  | zero => exact ⟨0, d + 1, false, hplain, by omega, by omega⟩
                  | succ e1 =>
                      cases e1 with
                      | zero => exact ⟨0, d + 1, false, hplain, by omega, by omega⟩
                      | succ e =>
                          have hdL0 : dL = 0 := by
                            rcases validL_LZ_LO hvL with ⟨h0, _⟩ | ⟨_, h1⟩
                            · exact h0
                            · omega
                          subst hdL0
                          cases d with
                          | zero =>
                              cases e with
                              | zero =>
                                  exact ⟨4, 5, false,
                                    by simpa [pushLZ] using halfUpdate_prefix_LW_pushLW [(.LZ, 0), (.LO, 2)] [] Lt2,
                                    by omega, by omega⟩
                              | succ r =>
                                  exact ⟨4, 5, _,
                                    by simpa [pushLZ] using
                                      hu_peelL [(.LZ, 0)] [(.LW, 0)] .LO (r + 3) r Lt2 4 5
                                        (by simp [wLenL]) (by simp [wLenL]),
                                    by omega, by omega⟩
                          | succ z =>
                              cases e with
                              | zero =>
                                  refine ⟨4, z + 6, false, ?_, by omega, by omega⟩
                                  simpa [pushLZ, show z + 1 + 5 = z + 6 by omega] using
                                    halfUpdate_prefix_LW_pushLW [(.LZ, 0), (.LO, 2)] [(.LZ, z)] Lt2
                              | succ r =>
                                  exact ⟨4, z + 6, _,
                                    by simpa [pushLZ] using
                                      hu_peelL [(.LZ, 0)] [(.LZ, z), (.LW, 0)] .LO (r + 3) r Lt2 4 (z + 6)
                                        (by simp [wLenL]) (by simp [wLenL]),
                                    by omega, by omega⟩

private lemma halfUpdate_pushL111Drop0 {L : List (TokL × ℕ)}
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    ∃ rdL wrL peelL,
      HalfUpdate specL L (pushL111Drop0 L) rdL wrL peelL ∧ rdL ≤ 5 ∧ wrL ≤ 7 := by
  rcases hZW with ⟨d, Lt, rfl | rfl⟩
  · cases d with
    | zero =>
        exact ⟨1, 3, false,
          by simpa [pushL111Drop0] using halfUpdate_prefix_LO_pushLO [(.LZ, 0)] [] 2 Lt,
          by omega, by omega⟩
    | succ d' =>
        exact ⟨1, 3, _,
          by simpa [pushL111Drop0] using
            hu_peelL [] [(.LO, 2)] .LZ (d' + 1) d' Lt 1 3 (by simp [wLenL]) (by simp [wLenL]),
          by omega, by omega⟩
  · cases d with
    | zero =>
        exact ⟨5, 7, false,
          by simpa [pushL111Drop0, decLW] using
            halfUpdate_prefix_LO_pushLO [(.LW, 0)] [(.LO, 2), (.LZ, 0)] 2 Lt,
          by omega, by omega⟩
    | succ d' =>
        exact ⟨5, 7, _,
          by simpa [pushL111Drop0, decLW, pushLO] using
            hu_peelL [] [(.LO, 2), (.LZ, 0), (.LO, 2)] .LW (d' + 1) d' Lt 5 7
              (by simp [wLenL]) (by simp [wLenL]),
          by omega, by omega⟩

private lemma halfUpdate_pushL111Drop0_pushLZ_rB (d : ℕ) {L : List (TokL × ℕ)}
    (hvL : validL L)
    (hB : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hno21 : ∀ rest, L ≠ (.LZ, 2) :: (.LO, 1) :: rest) :
    ∃ rdL wrL peelL,
      HalfUpdate specL L (pushL111Drop0 (pushLZ (d + 1) L)) rdL wrL peelL ∧
      rdL ≤ 4 ∧ wrL ≤ d + 7 := by
  rcases headOkL_rB_elim hB with ⟨hne, hLO_ge2, hLZ_eq2⟩
  cases L with
  | nil => exact absurd rfl hne
  | cons f Lt =>
      rcases f with ⟨t, dL⟩
      cases t with
      | LW =>
          cases d with
          | zero =>
              exact ⟨0, 3, false,
                by simpa [pushLZ, pushL111Drop0, pushLO] using
                  halfUpdate_prefix specL [] [(.LO, 2)] ((.LW, dL) :: Lt),
                by omega, by omega⟩
          | succ z =>
              exact ⟨0, z + 4, false,
                by simpa [pushLZ, pushL111Drop0, show 3 + (z + 1) = z + 4 by omega] using
                  halfUpdate_prefix specL [] [(.LO, 2), (.LZ, z)] ((.LW, dL) :: Lt),
                by omega, by omega⟩
      | LO =>
          have hdL : 2 ≤ dL := hLO_ge2 dL Lt rfl
          obtain ⟨e, rfl⟩ : ∃ e, dL = e + 2 := ⟨dL - 2, by omega⟩
          cases d with
          | zero =>
              exact ⟨0, 3, false,
                by simpa [pushLZ, pushL111Drop0] using halfUpdate_pushLO 3 ((.LO, e + 2) :: Lt),
                by omega, by omega⟩
          | succ n' =>
              cases n' with
              | zero =>
                  cases e with
                  | zero =>
                      cases Lt with
                      | nil =>
                          exact ⟨3, 7, false,
                            by simpa [pushLZ, pushLW, pushL111Drop0, decLW, pushLO] using
                              halfUpdate_prefix specL [(.LO, 2)] [(.LO, 2), (.LZ, 0), (.LO, 2)] [],
                            by omega, by omega⟩
                      | cons f₂ Lt2 =>
                          rcases f₂ with ⟨t₂, e₂⟩
                          cases t₂ with
                          | LW =>
                              exact ⟨3, 7, false,
                                by simpa [pushLZ, pushLW, pushL111Drop0, decLW, pushLO] using
                                  halfUpdate_prefix specL [(.LO, 2)] [(.LO, 2), (.LZ, 0), (.LO, 2)]
                                    ((.LW, e₂) :: Lt2),
                                by omega, by omega⟩
                          | LZ =>
                              exact ⟨3, 7, false,
                                by simpa [pushLZ, pushLW, pushL111Drop0, decLW, pushLO] using
                                  halfUpdate_prefix specL [(.LO, 2)] [(.LO, 2), (.LZ, 0), (.LO, 2)]
                                    ((.LZ, e₂) :: Lt2),
                                by omega, by omega⟩
                          | LO => exact absurd rfl (validL_head_ne hvL)
                  | succ r =>
                      exact ⟨0, 4, false,
                        by simpa [pushLZ, pushL111Drop0, decLW, pushLO, show r + 3 = r + 2 + 1 by omega] using
                          halfUpdate_prefix specL [] [(.LO, 2), (.LZ, 0)] ((.LO, r + 3) :: Lt),
                        by omega, by omega⟩
              | succ z =>
                  cases z with
                  | zero =>
                      cases e with
                      | zero =>
                          refine ⟨3, 8, false, ?_, by omega, by omega⟩
                          rcases pushLW_starts_LW 0 Lt with ⟨e', rest', hlw⟩
                          have h1 : pushL111Drop0 (pushLZ 3 ((.LO, 2) :: Lt)) = [(.LO, 2)] ++ pushLW 1 Lt := by
                            change pushL111Drop0 ((.LZ, 0) :: pushLW 1 Lt) = _
                            rw [pushL111Drop0, hlw]; rfl
                          rw [h1]; simpa using halfUpdate_prefix_LW_pushLW [(.LO, 2)] [(.LO, 2)] Lt
                      | succ r =>
                          exact ⟨3, 8, _,
                            by simpa [pushLZ, pushL111Drop0, pushLO] using
                              hu_peelL [] [(.LO, 2), (.LW, 0)] .LO (r + 3) r Lt 3 8
                                (by simp [wLenL]) (by simp [wLenL]),
                            by omega, by omega⟩
                  | succ z' =>
                      cases e with
                      | zero =>
                          refine ⟨3, z' + 9, false, ?_, by omega, by omega⟩
                          simpa [pushLZ, pushL111Drop0, show 3 + (z' + 1) + 5 = z' + 9 by omega] using
                            halfUpdate_prefix_LW_pushLW [(.LO, 2)] [(.LO, 2), (.LZ, z')] Lt
                      | succ r =>
                          exact ⟨3, z' + 9, _,
                            by simpa [pushLZ, pushL111Drop0] using
                              hu_peelL [] [(.LO, 2), (.LZ, z'), (.LW, 0)] .LO (r + 3) r Lt 3 (z' + 9)
                                (by simp [wLenL]) (by simp [wLenL]; omega),
                            by omega, by omega⟩
      | LZ =>
          cases Lt with
          | nil => exact absurd rfl (validL_singleton_ne_LZ hvL)
          | cons f₂ Lt2 =>
              rcases f₂ with ⟨t₂, e₂⟩
              cases t₂ with
              | LZ => exact absurd rfl (validL_head_ne hvL)
              | LW =>
                  exact ⟨0, d + 3, false,
                    by simpa [pushLZ, pushL111Drop0] using
                      hu_peelL_nopeel [] [(.LO, 2)] .LZ dL (dL + d) ((.LW, e₂) :: Lt2) 0 (d + 3)
                        (by omega) rfl (by simp [wLenL]; omega),
                    by omega, by omega⟩
              | LO =>
                  rcases validL_LZ_LO hvL with ⟨hdL0, he2⟩ | ⟨_, he1⟩
                  · subst hdL0
                    obtain ⟨e, rfl⟩ : ∃ e, e₂ = e + 2 := ⟨e₂ - 2, by omega⟩
                    cases d with
                    | zero =>
                        cases e with
                        | zero =>
                            cases Lt2 with
                            | nil =>
                                exact ⟨4, 7, false,
                                  by simpa [pushLZ, pushLW, pushL111Drop0, decLW, pushLO] using
                                    halfUpdate_prefix specL [(.LZ, 0), (.LO, 2)]
                                      [(.LO, 2), (.LZ, 0), (.LO, 2)] [],
                                  by omega, by omega⟩
                            | cons f₃ Lt3 =>
                                rcases f₃ with ⟨t₃, e₃⟩
                                cases t₃ with
                                | LW =>
                                    exact ⟨4, 7, false,
                                      by simpa [pushLZ, pushLW, pushL111Drop0, decLW, pushLO] using
                                        halfUpdate_prefix specL [(.LZ, 0), (.LO, 2)]
                                          [(.LO, 2), (.LZ, 0), (.LO, 2)] ((.LW, e₃) :: Lt3),
                                      by omega, by omega⟩
                                | LZ =>
                                    exact ⟨4, 7, false,
                                      by simpa [pushLZ, pushLW, pushL111Drop0, decLW, pushLO] using
                                        halfUpdate_prefix specL [(.LZ, 0), (.LO, 2)]
                                          [(.LO, 2), (.LZ, 0), (.LO, 2)] ((.LZ, e₃) :: Lt3),
                                      by omega, by omega⟩
                                | LO => exact absurd rfl (validL_head_ne (validL_tail hvL))
                        | succ r =>
                            exact ⟨1, 4, false,
                              by simpa [pushLZ, pushL111Drop0, decLW, pushLO, show r + 3 = r + 2 + 1 by omega] using
                                halfUpdate_prefix specL [(.LZ, 0)] [(.LO, 2), (.LZ, 0)] ((.LO, r + 3) :: Lt2),
                              by omega, by omega⟩
                    | succ z =>
                        cases z with
                        | zero =>
                            cases e with
                            | zero =>
                                refine ⟨4, 8, false, ?_, by omega, by omega⟩
                                rcases pushLW_starts_LW 0 Lt2 with ⟨e', rest', hlw⟩
                                have h1 : pushL111Drop0 (pushLZ 2 ((.LZ, 0) :: (.LO, 2) :: Lt2)) =
                                    [(.LO, 2)] ++ pushLW 1 Lt2 := by
                                  change pushL111Drop0 ((.LZ, 0) :: pushLW 1 Lt2) = _
                                  rw [pushL111Drop0, hlw]; rfl
                                rw [h1]; simpa using halfUpdate_prefix_LW_pushLW [(.LZ, 0), (.LO, 2)] [(.LO, 2)] Lt2
                            | succ r =>
                                exact ⟨4, 8, _,
                                  by simpa [pushLZ, pushL111Drop0, pushLO] using
                                    hu_peelL [(.LZ, 0)] [(.LO, 2), (.LW, 0)] .LO (r + 3) r Lt2 4 8
                                      (by simp [wLenL]) (by simp [wLenL]),
                                  by omega, by omega⟩
                        | succ z' =>
                            cases e with
                            | zero =>
                                refine ⟨4, z' + 9, false, ?_, by omega, by omega⟩
                                simpa [pushLZ, pushL111Drop0, show 3 + (z' + 1) + 5 = z' + 9 by omega] using
                                  halfUpdate_prefix_LW_pushLW [(.LZ, 0), (.LO, 2)] [(.LO, 2), (.LZ, z')] Lt2
                            | succ r =>
                                exact ⟨4, z' + 9, _,
                                  by simpa [pushLZ, pushL111Drop0] using
                                    hu_peelL [(.LZ, 0)] [(.LO, 2), (.LZ, z'), (.LW, 0)] .LO (r + 3) r Lt2 4 (z' + 9)
                                      (by simp [wLenL]) (by simp [wLenL]; omega),
                                  by omega, by omega⟩
                  · subst he1
                    have hdL2 : dL = 2 := hLZ_eq2 dL Lt2 rfl
                    subst hdL2
                    exact absurd rfl (hno21 Lt2)

private lemma halfUpdate_pushL013kDrop0 (d : ℕ) {L : List (TokL × ℕ)}
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    ∃ rdL wrL peelL,
      HalfUpdate specL L (pushL013kDrop0 (d + 1) L) rdL wrL peelL ∧
      rdL ≤ 5 ∧ wrL ≤ 3 * (d + 1) + 5 := by
  rcases hZW with ⟨dL, Lt, rfl | rfl⟩
  · cases dL with
    | zero =>
        refine ⟨1, 3 * (d + 1) + 1, false, ?_, by omega, by omega⟩
        simpa [pushL013kDrop0, show 3 * (d + 1) = 3 * d + 2 + 1 by omega, Nat.add_comm] using
          halfUpdate_prefix_LO_pushLO [(.LZ, 0)] [(.LZ, 0)] (3 * d + 2) Lt
    | succ dL' =>
        exact ⟨1, 3 * (d + 1) + 1, _,
          by simpa [pushL013kDrop0] using
            hu_peelL [] [(.LZ, 0), (.LO, 3 * (d + 1) - 1)] .LZ (dL' + 1) dL' Lt 1 (3 * (d + 1) + 1)
              (by simp [wLenL]) (by simp [wLenL]; omega),
          by omega, by omega⟩
  · cases dL with
    | zero =>
        refine ⟨5, 3 * (d + 1) + 5, false, ?_, by omega, by omega⟩
        simpa [pushL013kDrop0, decLW,
          show 1 + (3 * (d + 1) - 1 + 1 + 1) + 3 = 3 * (d + 1) + 5 by omega] using
          halfUpdate_prefix_LO_pushLO [(.LW, 0)] [(.LZ, 0), (.LO, 3 * (d + 1) - 1), (.LZ, 0)] 2 Lt
    | succ dL' =>
        exact ⟨5, 3 * (d + 1) + 5, _,
          by simpa [pushL013kDrop0, decLW, pushLO] using
            hu_peelL [] [(.LZ, 0), (.LO, 3 * (d + 1) - 1), (.LZ, 0), (.LO, 2)] .LW (dL' + 1) dL' Lt
              5 (3 * (d + 1) + 5) (by simp [wLenL]) (by simp [wLenL]; omega),
          by omega, by omega⟩

-- ============================================================================
-- Section 4: Raw `tm676` Helpers & Public `step_sound_rB`
-- ============================================================================

private lemma gsDir_B0 (L R : ListBlank (Fin 2)) :
    gsStepMoveDir tm676 (L {{1}}> ((0 : Fin 2) >> R)) = some Dir.left := by
  simp [gsStepMoveDir, tm676, ListBlank.head_cons]

private lemma tm_rB_00_step (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> R))) [tm676]⊢^{4}
      ((([1, 1, 1] : List (Fin 2)) +> L) {{1}}> R) := by
  have h1 := tm676_step_B0 ((0 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have h2 := tm676_step_C0_left L ((1 : Fin 2) >> ((0 : Fin 2) >> R))
  have h3 := tm676_step_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have h4 := tm676_step_A0 ((1 : Fin 2) >> ((1 : Fin 2) >> L)) R
  exact tm676_step_add (tm676_step_add (tm676_step_add h1 h2) h3) h4

private lemma encL_ZW_split {L : List (TokL × ℕ)}
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    ∃ tail, encGuardedHalf specL L = (0 : Fin 2) >> tail ∧
      encGuardedHalf specL (pushL111Drop0 L) = ([1, 1, 1] : List (Fin 2)) +> tail ∧
      ∀ k, 1 ≤ k →
        encGuardedHalf specL (pushL013kDrop0 k L) =
          (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * k)) +> tail) := by
  rcases hZW with ⟨e, rest, rfl | rfl⟩
  · refine ⟨encGuardedHalf specL (decLZ e rest), (encL_decLZ e rest).symm,
      encL_pushL111Drop0_LZ e rest, fun k hk => encL_pushL013kDrop0_LZ hk e rest⟩
  · refine ⟨([0, 1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL (decLW e rest),
      by rw [← encL_decLW]; rfl,
      by rw [encL_pushL111Drop0_LW]; rfl,
      fun k hk => encL_pushL013kDrop0_LW hk e rest⟩

private lemma step_sound_rB_RT_ZW (L : List (TokL × ℕ)) (d : ℕ) (Rt : List (TokR × ℕ))
    (hvL : validL L)
    (hheadL : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hvR : validR ((.RT, d) :: Rt))
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest) :
    evalOneSidedValid guardSpec ⟨.rB, pushL013kDrop0 (d + 1) L, Rt⟩ = true ∧ ∃ n,
      UnifiedJBLU specL specR true true 0 0 0 0 L (pushL013kDrop0 (d + 1) L) ((.RT, d) :: Rt) Rt n ∧
      (true = true → true = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rB, L, (.RT, d) :: Rt⟩) n Dir.left) ∧
      (true = false → true = true →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rB, L, (.RT, d) :: Rt⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.rB, L, (.RT, d) :: Rt⟩) [tm676]⊢^{n}
        evalStackCfg ⟨.rB, pushL013kDrop0 (d + 1) L, Rt⟩) := by
  have hval := validL_pushL013kDrop0_rB d hvL hheadL hZW
  rcases halfUpdate_pushL013kDrop0 d hZW with ⟨rdL, wrL, peelL, hLhu, hrdL, hwrL⟩
  have hblL := bitLen_pushL013kDrop0 (by omega : 1 ≤ d + 1) hZW
  have hRhu : HalfUpdate specR ((.RT, d) :: Rt) Rt (3 * (d + 1)) 0 false := by
    simpa using halfUpdate_prefix specR [(.RT, d)] [] Rt
  rcases encL_ZW_split hZW with ⟨tail, hL0, _, hL013⟩
  have hstep : (evalStackCfg ⟨.rB, L, (.RT, d) :: Rt⟩) [tm676]⊢^{5 * (d + 1)}
      evalStackCfg ⟨.rB, pushL013kDrop0 (d + 1) L, Rt⟩ := by
    dsimp only [evalStackCfg]
    rw [hL0, encR_RT, hL013 (d + 1) (by omega)]
    exact sweep_rB_001 (d + 1) tail (encGuardedHalf specR Rt)
  refine ⟨(evalOneSidedValid_iff _).mpr ⟨hval.2.1, hval.1, validR_tail hvR, fun _ => hval.2.2⟩,
    5 * (d + 1), jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
      (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩)
      (fun _ => Or.inl (by omega)) (fun hc => (by cases hc)),
    fun _ hc => (by cases hc), fun hc _ => (by cases hc), hstep⟩

private lemma step_sound_rB_RZ_ge1_ZW (L : List (TokL × ℕ)) (d1 : ℕ) (Rt : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L)
    (hheadL : headOkL .rB ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hvR : validR ((.RZ, d1 + 1) :: Rt))
    (hZW : ∃ e rest, L = (.LZ, e) :: rest ∨ L = (.LW, e) :: rest)
    (hs : stepStack ⟨.rB, L, (.RZ, d1 + 1) :: Rt⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0
        L s'.L ((.RZ, d1 + 1) :: Rt) s'.R n ∧
      (true = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rB, L, (.RZ, d1 + 1) :: Rt⟩) n Dir.left) ∧
      (true = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rB, L, (.RZ, d1 + 1) :: Rt⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.rB, L, (.RZ, d1 + 1) :: Rt⟩) [tm676]⊢^{n} evalStackCfg s') := by
  rcases validL_pushL111Drop0_rB hvL hheadL hZW with ⟨hvL', eL', restL', hL'eq, heL'2⟩
  rcases halfUpdate_pushL111Drop0 hZW with ⟨rdL, wrL, peelL, hLhu, hrdL, hwrL⟩
  have hblL' := bitLen_pushL111Drop0 hZW
  rcases encL_ZW_split hZW with ⟨tail, hL0, hL111, _⟩
  cases d1 with
  | zero =>
      have hseq : stepStack ⟨.rB, L, (.RZ, 1) :: Rt⟩ = some ⟨.rB, pushL111Drop0 L, Rt⟩ := by
        rcases hZW with ⟨_, _, rfl | rfl⟩ <;> rfl
      rw [hseq, Option.some.injEq] at hs; subst hs; dsimp only
      have hRhu : HalfUpdate specR ((.RZ, 1) :: Rt) Rt 2 0 false := by
        simpa using halfUpdate_prefix specR [(.RZ, 1)] [] Rt
      have hstep : (evalStackCfg ⟨.rB, L, (.RZ, 1) :: Rt⟩) [tm676]⊢^{4}
          evalStackCfg ⟨.rB, pushL111Drop0 L, Rt⟩ := by
        dsimp only [evalStackCfg]
        rw [hL0, hL111, encR_RZ_succ, encR_RZ_zero]
        exact tm_rB_00_step tail (encGuardedHalf specR Rt)
      refine ⟨(evalOneSidedValid_iff _).mpr ⟨by rw [hL'eq]; exact headOkL_rB_of_LO heL'2 restL',
          hvL', validR_tail hvR, fun _ _ hc => by rw [hL'eq] at hc; cases hc⟩,
        4, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
          (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩)
          (fun _ => Or.inl (by omega)) (fun hc => (by cases hc)),
        fun _ hc => (by cases hc), fun hc _ => (by cases hc), hstep⟩
  | succ d2 =>
      cases d2 with
      | zero =>
          have hseq : stepStack ⟨.rB, L, (.RZ, 2) :: Rt⟩ = some ⟨.lC, pushL111Drop0 L, pushRO 1 Rt⟩ := by
            rcases hZW with ⟨_, _, rfl | rfl⟩ <;> rfl
          rw [hseq, Option.some.injEq] at hs; subst hs; dsimp only
          have hpre : (evalStackCfg ⟨.rB, L, (.RZ, 2) :: Rt⟩) [tm676]⊢^{4}
              (encGuardedHalf specL (pushL111Drop0 L) {{1}}> ((0 : Fin 2) >> encGuardedHalf specR Rt)) := by
            dsimp only [evalStackCfg]
            rw [hL0, hL111, encR_RZ_succ, encR_RZ_succ, encR_RZ_zero]
            exact tm_rB_00_step tail ((0 : Fin 2) >> encGuardedHalf specR Rt)
          have hstep : (evalStackCfg ⟨.rB, L, (.RZ, 2) :: Rt⟩) [tm676]⊢^{5}
              evalStackCfg ⟨.lC, pushL111Drop0 L, pushRO 1 Rt⟩ := by
            have h2 := tm676_step_B0 (encGuardedHalf specL (pushL111Drop0 L)) (encGuardedHalf specR Rt)
            simpa [evalStackCfg, encR_pushRO, list_pow_one, ListBlank.append] using tm676_step_add hpre h2
          have hRhu : HalfUpdate specR ((.RZ, 2) :: Rt) (pushRO 1 Rt) 3 1 false := by
            simpa using halfUpdate_prefix_RO_pushRO [(.RZ, 2)] 0 Rt
          refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL', validR_pushRO 1 (validR_tail hvR),
              by rw [hL'eq]; exact dfaOkProp_lC_of_LO_ge1 (by omega) restL' _⟩,
            5, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
              (by simp) (fun hc => (by cases hc)) (fun _ => Or.inl (by omega))
              (fun hc => (by cases hc)),
            fun _ _ => gsFinalStepDir_of_prefix hpre (gsDir_B0 _ _),
            fun hc _ => (by cases hc), hstep⟩
      | succ d3 =>
          have hseq : stepStack ⟨.rB, L, (.RZ, d3 + 3) :: Rt⟩ =
              some ⟨.lC, pushL111Drop0 L, (.RO, 0) :: (.RZ, d3) :: Rt⟩ := by
            rcases hZW with ⟨_, _, rfl | rfl⟩ <;> rfl
          rw [hseq, Option.some.injEq] at hs; subst hs; dsimp only
          have hvR' : validR ((.RO, 0) :: (.RZ, d3) :: Rt) :=
            validR_cons_of (validR_decRZ_of_ge1 (validR_decRZ_of_ge1 (validR_decRZ_of_ge1 hvR)))
              (fun hc => (by cases hc)) (fun _ _ _ hr => (by cases hr; decide))
              (fun _ _ hc _ => (by cases hc))
          have hpre : (evalStackCfg ⟨.rB, L, (.RZ, d3 + 3) :: Rt⟩) [tm676]⊢^{4}
              (encGuardedHalf specL (pushL111Drop0 L) {{1}}>
                ((0 : Fin 2) >> encGuardedHalf specR ((.RZ, d3) :: Rt))) := by
            dsimp only [evalStackCfg]
            rw [hL0, hL111, encR_RZ_succ, encR_RZ_succ, encR_RZ_succ]
            exact tm_rB_00_step tail ((0 : Fin 2) >> encGuardedHalf specR ((.RZ, d3) :: Rt))
          have hstep : (evalStackCfg ⟨.rB, L, (.RZ, d3 + 3) :: Rt⟩) [tm676]⊢^{5}
              evalStackCfg ⟨.lC, pushL111Drop0 L, (.RO, 0) :: (.RZ, d3) :: Rt⟩ := by
            have h2 := tm676_step_B0 (encGuardedHalf specL (pushL111Drop0 L))
              (encGuardedHalf specR ((.RZ, d3) :: Rt))
            simpa [evalStackCfg, encR_RO_zero] using tm676_step_add hpre h2
          have hRhu := hu_peelR [] [(.RO, 0)] .RZ (d3 + 3) d3 Rt 3 1 (by simp [wLenR]) (by simp [wLenR])
          refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL', hvR',
              by rw [hL'eq]; exact dfaOkProp_lC_of_LO_ge1 (by omega) restL' _⟩,
            5, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
              (by intro ⟨⟨_, hnot⟩, _⟩; exact hnot (by omega))
              (fun hc => (by cases hc)) (fun _ => Or.inl (by omega))
              (fun _ => Or.inr ⟨rfl, rfl, by simp; omega⟩),
            fun _ _ => gsFinalStepDir_of_prefix hpre (gsDir_B0 _ _),
            fun hc _ => (by cases hc), hstep⟩

/-- Step soundness for mode `.rB` of `797:#676 / 608:#511`. -/
theorem step_sound_rB (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec ⟨.rB, L, R⟩ = true)
    (hs : stepStack ⟨.rB, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .rB) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .rB) L)
        (gsEffCushionLen specR (modePfxR .rB) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight .rB = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rB, L, R⟩) n Dir.left) ∧
      (modeIsRight .rB = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rB, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.rB, L, R⟩) [tm676]⊢^{n} evalStackCfg s') := by
  rcases (evalOneSidedValid_iff _).mp hv with ⟨hheadL, hvL, hvR, hdfa⟩
  dsimp only at hheadL hvL hvR hdfa
  rcases headOkL_rB_elim hheadL with ⟨hLne, hLO_ge2, _⟩
  cases R with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
      have hRhu : HalfUpdate specR [] [(.RO, 0)] 0 1 false := by
        simpa using halfUpdate_prefix specR [] [(.RO, 0)] []
      have hstep : (evalStackCfg ⟨.rB, L, []⟩) [tm676]⊢^{1} evalStackCfg ⟨.lC, L, [(.RO, 0)]⟩ := by
        simpa [evalStackCfg, encR_nil, zero_cons_default_lb, encR_RO_zero] using
          tm676_step_B0 (encGuardedHalf specL L) default
      refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL, validR_pushRO 1 (R := []) ⟨rfl, rfl⟩,
          dfaOkProp_lC_of_r0RO_rB hheadL ⟨0, [], rfl⟩⟩,
        1, jblu_mk (by omega) (halfUpdate_refl specL L) hRhu (by omega) (by omega)
          (by simp) (fun hc => (by cases hc)) (fun hc => (by cases hc)) (fun hc => (by cases hc)),
        fun _ _ => gsFinalStepDir_of_prefix (k := 0) (by rfl)
          (by simpa [evalStackCfg, encR_nil, zero_cons_default_lb] using
            gsDir_B0 (encGuardedHalf specL L) default),
        fun hc _ => (by cases hc), hstep⟩
  | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | RT =>
          cases L with
          | nil => exact absurd rfl hLne
          | cons fL Lt =>
              rcases fL with ⟨tL, dL⟩
              cases tL with
              | LZ =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                  exact step_sound_rB_RT_ZW ((.LZ, dL) :: Lt) d Rt hvL hheadL hvR ⟨dL, Lt, Or.inl rfl⟩
              | LW =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                  exact step_sound_rB_RT_ZW ((.LW, dL) :: Lt) d Rt hvL hheadL hvR ⟨dL, Lt, Or.inr rfl⟩
              | LO =>
                  have hdL : 2 ≤ dL := hLO_ge2 dL Lt rfl
                  simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                  have hvR' : validR (flipTop0R ((.RT, d) :: Rt)) := by
                    have hv1 : validR (pushRO 1 (decRT d Rt)) := validR_pushRO 1 (validR_decRT hvR)
                    rcases pushRO_starts_RO 0 (decRT d Rt) with ⟨e, rest, hro⟩
                    have hv2 : validR ((.RZ, 0) :: pushRO 1 (decRT d Rt)) := by
                      rw [hro] at hv1 ⊢
                      exact validR_cons_of hv1 (fun hc => (by cases hc))
                        (fun _ _ _ hr => (by cases hr; decide)) (fun _ _ _ _ => rfl)
                    exact validR_cons_of hv2 (fun hc => (by cases hc))
                      (fun _ _ _ hr => (by cases hr; decide)) (fun _ _ hc _ => (by cases hc))
                  have hstep : (evalStackCfg ⟨.rB, (.LO, dL) :: Lt, (.RT, d) :: Rt⟩) [tm676]⊢^{1}
                      evalStackCfg ⟨.lC, (.LO, dL) :: Lt, flipTop0R ((.RT, d) :: Rt)⟩ := by
                    have hR0 : encGuardedHalf specR ((.RT, d) :: Rt) =
                        (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d Rt))) := by
                      rw [← encR_decRT]; rfl
                    dsimp only [evalStackCfg]; rw [hR0, encR_flipTop0R_RT]
                    exact tm676_step_B0 _ _
                  have hdir : GSFinalStepDir tm676 (evalStackCfg ⟨.rB, (.LO, dL) :: Lt, (.RT, d) :: Rt⟩) 1 Dir.left := by
                    refine gsFinalStepDir_of_prefix (k := 0) (by rfl) ?_
                    have hR0 : encGuardedHalf specR ((.RT, d) :: Rt) =
                        (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d Rt))) := by
                      rw [← encR_decRT]; rfl
                    dsimp only [evalStackCfg]; rw [hR0]
                    exact gsDir_B0 _ _
                  refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL, hvR',
                      dfaOkProp_lC_of_LO_ge1 (by omega) Lt _⟩,
                    1, ?_, fun _ _ => hdir, fun hc _ => (by cases hc), hstep⟩
                  cases d with
                  | zero =>
                      have hRhu : HalfUpdate specR ((.RT, 0) :: Rt) (flipTop0R ((.RT, 0) :: Rt)) 3 3 false := by
                        cases Rt with
                        | nil =>
                            simpa [flipTop0R, decRT, pushRO] using
                              halfUpdate_prefix specR [(.RT, 0)] [(.RO, 0), (.RZ, 0), (.RO, 0)] []
                        | cons f₂ Rt2 =>
                            rcases f₂ with ⟨t₂, e₂⟩
                            cases t₂ with
                            | RO =>
                                simpa [flipTop0R, decRT, pushRO] using
                                  hu_peelR_nopeel [(.RT, 0)] [(.RO, 0), (.RZ, 0)] .RO e₂ (e₂ + 1) Rt2 3 3
                                    (by omega) (by simp) (by simp [wLenR])
                            | RZ =>
                                simpa [flipTop0R, decRT, pushRO] using
                                  halfUpdate_prefix specR [(.RT, 0)] [(.RO, 0), (.RZ, 0), (.RO, 0)]
                                    ((.RZ, e₂) :: Rt2)
                            | RT =>
                                simpa [flipTop0R, decRT, pushRO] using
                                  halfUpdate_prefix specR [(.RT, 0)] [(.RO, 0), (.RZ, 0), (.RO, 0)]
                                    ((.RT, e₂) :: Rt2)
                      exact jblu_mk (by omega) (halfUpdate_refl specL _) hRhu (by omega) (by omega)
                        (by simp) (fun hc => (by cases hc)) (fun hc => (by cases hc)) (fun hc => (by cases hc))
                  | succ d' =>
                      have hRhu := hu_peelR [] [(.RO, 0), (.RZ, 0), (.RO, 0)] .RT (d' + 1) d' Rt 3 3
                        (by simp [wLenR]) (by simp [wLenR])
                      exact jblu_mk (by omega) (halfUpdate_refl specL _)
                        (by simpa [flipTop0R, decRT, pushRO] using hRhu)
                        (by omega) (by omega) (by simp) (fun hc => (by cases hc)) (fun hc => (by cases hc))
                        (fun _ => Or.inr ⟨rfl, rfl, by simp [flipTop0R, decRT, pushRO]; omega⟩)
      | RO =>
          have hno21 : ∀ rest, L ≠ (.LZ, 2) :: (.LO, 1) :: rest := hdfa ⟨d, Rt, rfl⟩
          have hL1 := validL_pushLZ_rB d hvL hheadL hno21
          set L1 := pushLZ (d + 1) L
          have hsweep : (evalStackCfg ⟨.rB, L, (.RO, d) :: Rt⟩) [tm676]⊢^{d + 1}
              (encGuardedHalf specL L1 {{1}}> encGuardedHalf specR Rt) := by
            dsimp only [evalStackCfg]
            rw [encR_RO, encL_pushLZ]
            exact sweep_rB_ones (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR Rt)
          have hblL1 : guardedStackBitLen specL (pushLZ (d + 1) L) = guardedStackBitLen specL L + (d + 1) :=
            (bitLen_pushLZ (d + 1) L).2 hLne
          cases Rt with
          | nil =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
              rcases halfUpdate_pushLZ_rB d hLne hvL with ⟨rdL, wrL, peelL, hLhu, hrdL, hwrL⟩
              have hRhu : HalfUpdate specR [(.RO, d)] [(.RO, 0)] (d + 1) 1 false := by
                simpa using halfUpdate_prefix specR [(.RO, d)] [(.RO, 0)] []
              have hstep : (evalStackCfg ⟨.rB, L, [(.RO, d)]⟩) [tm676]⊢^{d + 2}
                  evalStackCfg ⟨.lC, L1, [(.RO, 0)]⟩ := by
                have h2 := tm676_step_B0 (encGuardedHalf specL L1) default
                simpa [evalStackCfg, encR_nil, zero_cons_default_lb, encR_RO_zero,
                  show d + 1 + 1 = d + 2 by omega] using tm676_step_add hsweep h2
              refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hL1.1, validR_pushRO 1 (R := []) ⟨rfl, rfl⟩,
                  dfaOkProp_lC_of_r0RO_rB hL1.2.1 ⟨0, [], rfl⟩⟩,
                d + 2, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
                  (by simp) (fun hc => (by cases hc)) (fun _ => Or.inl (by omega))
                  (fun hc => (by cases hc)),
                fun _ _ => gsFinalStepDir_of_prefix hsweep
                  (by simpa [encR_nil, zero_cons_default_lb] using gsDir_B0 (encGuardedHalf specL L1) default),
                fun hc _ => (by cases hc), hstep⟩
          | cons f₂ Rt2 =>
              rcases f₂ with ⟨t₂, e⟩
              cases t₂ with
              | RO => exact absurd rfl (validR_head_ne hvR)
              | RT =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                  rcases halfUpdate_pushLZ_rB d hLne hvL with ⟨rdL, wrL, peelL, hLhu, hrdL, hwrL⟩
                  have hRhu : HalfUpdate specR ((.RO, d) :: (.RT, e) :: Rt2) ((.RT, e) :: Rt2) (d + 1) 0 false := by
                    simpa using halfUpdate_prefix specR [(.RO, d)] [] ((.RT, e) :: Rt2)
                  refine ⟨(evalOneSidedValid_iff _).mpr ⟨hL1.2.1, hL1.1, validR_tail hvR,
                      fun ⟨_, _, hc⟩ _ => (by cases hc)⟩,
                    d + 1, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
                      (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                      (fun _ => Or.inl (by omega)) (fun hc => (by cases hc)),
                    fun _ hc => (by cases hc), fun hc _ => (by cases hc), hsweep⟩
              | RZ =>
                  cases e with
                  | zero =>
                      simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                      rcases halfUpdate_pushLZ_rB d hLne hvL with ⟨rdL, wrL, peelL, hLhu, hrdL, hwrL⟩
                      have hRhu : HalfUpdate specR ((.RO, d) :: (.RZ, 0) :: Rt2) (pushRO 1 Rt2) (d + 2) 1 false := by
                        simpa [show d + 1 + 1 = d + 2 by omega] using
                          halfUpdate_prefix_RO_pushRO [(.RO, d), (.RZ, 0)] 0 Rt2
                      have hstep : (evalStackCfg ⟨.rB, L, (.RO, d) :: (.RZ, 0) :: Rt2⟩) [tm676]⊢^{d + 2}
                          evalStackCfg ⟨.lC, L1, flipTop0R ((.RZ, 0) :: Rt2)⟩ := by
                        have h2 := tm676_step_B0 (encGuardedHalf specL L1) (encGuardedHalf specR Rt2)
                        simpa [evalStackCfg, encR_RZ_zero, encR_flipTop0R_RZ, decRZ,
                          show d + 1 + 1 = d + 2 by omega] using tm676_step_add hsweep h2
                      refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hL1.1,
                          validR_pushRO 1 (validR_tail (validR_tail hvR)),
                          dfaOkProp_lC_of_r0RO_rB hL1.2.1 (pushRO_starts_RO 0 Rt2)⟩,
                        d + 2, jblu_mk (by omega) hLhu (by simpa [flipTop0R] using hRhu)
                          (by omega) (by omega) (by simp) (fun hc => (by cases hc))
                          (fun _ => Or.inl (by omega)) (fun hc => (by cases hc)),
                        fun _ _ => gsFinalStepDir_of_prefix hsweep
                          (by simpa [encR_RZ_zero] using gsDir_B0 (encGuardedHalf specL L1) (encGuardedHalf specR Rt2)),
                        fun hc _ => (by cases hc), hstep⟩
                  | succ e1 =>
                      have hval111 := validL_pushL111Drop0_rB hL1.1 hL1.2.1 hL1.2.2.1
                      rcases hval111 with ⟨hvL', eL', restL', hL'eq, heL'2⟩
                      rcases halfUpdate_pushL111Drop0_pushLZ_rB d hvL hheadL hno21 with
                        ⟨rdL, wrL, peelL, hLhu, hrdL, hwrL⟩
                      have hblL' : guardedStackBitLen specL (pushL111Drop0 (pushLZ (d + 1) L)) =
                          guardedStackBitLen specL L + (d + 3) := by
                        rw [bitLen_pushL111Drop0 hL1.2.2.1, hblL1]; omega
                      rcases encL_ZW_split hL1.2.2.1 with ⟨tail1, hL1_0, hL1_111, _⟩
                      cases e1 with
                      | zero =>
                          simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                          have hRhu : HalfUpdate specR ((.RO, d) :: (.RZ, 1) :: Rt2) Rt2 (d + 3) 0 false := by
                            simpa [show d + 1 + 2 = d + 3 by omega] using
                              halfUpdate_prefix specR [(.RO, d), (.RZ, 1)] [] Rt2
                          have hstep : (evalStackCfg ⟨.rB, L, (.RO, d) :: (.RZ, 1) :: Rt2⟩) [tm676]⊢^{d + 5}
                              evalStackCfg ⟨.rB, pushL111Drop0 L1, Rt2⟩ := by
                            have h2 := tm_rB_00_step tail1 (encGuardedHalf specR Rt2)
                            rw [← hL1_0, ← hL1_111] at h2
                            have hcomb := tm676_step_add hsweep (by simpa [encR_RZ_succ, encR_RZ_zero] using h2)
                            simpa [evalStackCfg, show d + 1 + 4 = d + 5 by omega] using hcomb
                          refine ⟨(evalOneSidedValid_iff _).mpr ⟨by rw [hL'eq]; exact headOkL_rB_of_LO heL'2 restL',
                              hvL', validR_tail (validR_tail hvR),
                              fun _ _ hc => by rw [hL'eq] at hc; cases hc⟩,
                            d + 5, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
                              (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                              (fun _ => Or.inl (by omega)) (fun hc => (by cases hc)),
                            fun _ hc => (by cases hc), fun hc _ => (by cases hc), hstep⟩
                      | succ e2 =>
                          cases e2 with
                          | zero =>
                              simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                              have hpre : (evalStackCfg ⟨.rB, L, (.RO, d) :: (.RZ, 2) :: Rt2⟩) [tm676]⊢^{d + 5}
                                  (encGuardedHalf specL (pushL111Drop0 L1) {{1}}>
                                    ((0 : Fin 2) >> encGuardedHalf specR Rt2)) := by
                                have h2 := tm_rB_00_step tail1 ((0 : Fin 2) >> encGuardedHalf specR Rt2)
                                rw [← hL1_0, ← hL1_111] at h2
                                have hR0 : encGuardedHalf specR ((.RZ, 2) :: Rt2) =
                                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR Rt2)) := by
                                  rw [encR_RZ_succ, encR_RZ_succ, encR_RZ_zero]
                                rw [hR0] at hsweep
                                simpa [show d + 1 + 4 = d + 5 by omega] using tm676_step_add hsweep h2
                              have hstep : (evalStackCfg ⟨.rB, L, (.RO, d) :: (.RZ, 2) :: Rt2⟩) [tm676]⊢^{d + 6}
                                  evalStackCfg ⟨.lC, pushL111Drop0 L1, pushRO 1 Rt2⟩ := by
                                have h3 := tm676_step_B0 (encGuardedHalf specL (pushL111Drop0 L1))
                                  (encGuardedHalf specR Rt2)
                                simpa [evalStackCfg, encR_pushRO, list_pow_one, ListBlank.append,
                                  show d + 5 + 1 = d + 6 by omega] using tm676_step_add hpre h3
                              have hRhu : HalfUpdate specR ((.RO, d) :: (.RZ, 2) :: Rt2) (pushRO 1 Rt2) (d + 4) 1 false := by
                                simpa [show d + 1 + 3 = d + 4 by omega] using
                                  halfUpdate_prefix_RO_pushRO [(.RO, d), (.RZ, 2)] 0 Rt2
                              refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL',
                                  validR_pushRO 1 (validR_tail (validR_tail hvR)),
                                  by rw [hL'eq]; exact dfaOkProp_lC_of_LO_ge1 (by omega) restL' _⟩,
                                d + 6, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
                                  (by simp) (fun hc => (by cases hc)) (fun _ => Or.inl (by omega))
                                  (fun hc => (by cases hc)),
                                fun _ _ => gsFinalStepDir_of_prefix hpre (gsDir_B0 _ _),
                                fun hc _ => (by cases hc), hstep⟩
                          | succ e3 =>
                              simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
                              have hvR' : validR ((.RO, 0) :: (.RZ, e3) :: Rt2) :=
                                validR_cons_of
                                  (validR_decRZ_of_ge1 (validR_decRZ_of_ge1 (validR_decRZ_of_ge1 (validR_tail hvR))))
                                  (fun hc => (by cases hc)) (fun _ _ _ hr => (by cases hr; decide))
                                  (fun _ _ hc _ => (by cases hc))
                              have hpre : (evalStackCfg ⟨.rB, L, (.RO, d) :: (.RZ, e3 + 3) :: Rt2⟩) [tm676]⊢^{d + 5}
                                  (encGuardedHalf specL (pushL111Drop0 L1) {{1}}>
                                    ((0 : Fin 2) >> encGuardedHalf specR ((.RZ, e3) :: Rt2))) := by
                                have h2 := tm_rB_00_step tail1 ((0 : Fin 2) >> encGuardedHalf specR ((.RZ, e3) :: Rt2))
                                rw [← hL1_0, ← hL1_111] at h2
                                have hR0 : encGuardedHalf specR ((.RZ, e3 + 3) :: Rt2) =
                                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >>
                                      encGuardedHalf specR ((.RZ, e3) :: Rt2))) := by
                                  rw [encR_RZ_succ, encR_RZ_succ, encR_RZ_succ]
                                rw [hR0] at hsweep
                                simpa [show d + 1 + 4 = d + 5 by omega] using tm676_step_add hsweep h2
                              have hstep : (evalStackCfg ⟨.rB, L, (.RO, d) :: (.RZ, e3 + 3) :: Rt2⟩) [tm676]⊢^{d + 6}
                                  evalStackCfg ⟨.lC, pushL111Drop0 L1, (.RO, 0) :: (.RZ, e3) :: Rt2⟩ := by
                                have h3 := tm676_step_B0 (encGuardedHalf specL (pushL111Drop0 L1))
                                  (encGuardedHalf specR ((.RZ, e3) :: Rt2))
                                simpa [evalStackCfg, encR_RO_zero, show d + 5 + 1 = d + 6 by omega] using
                                  tm676_step_add hpre h3
                              have hRhu := hu_peelR [(.RO, d)] [(.RO, 0)] .RZ (e3 + 3) e3 Rt2 (d + 4) 1
                                (by simp [wLenR]) (by simp [wLenR])
                              refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL', hvR',
                                  by rw [hL'eq]; exact dfaOkProp_lC_of_LO_ge1 (by omega) restL' _⟩,
                                d + 6, jblu_mk (by omega) hLhu hRhu (by omega) (by omega)
                                  (by intro ⟨⟨_, hnot⟩, _⟩; exact hnot (by omega))
                                  (fun hc => (by cases hc)) (fun _ => Or.inl (by omega))
                                  (fun _ => Or.inr ⟨rfl, rfl, by simp; omega⟩),
                                fun _ _ => gsFinalStepDir_of_prefix hpre (gsDir_B0 _ _),
                                fun hc _ => (by cases hc), hstep⟩
      | RZ =>
          cases d with
          | zero =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs; dsimp only
              have hRhu : HalfUpdate specR ((.RZ, 0) :: Rt) (pushRO 1 Rt) 1 1 false := by
                simpa using halfUpdate_prefix_RO_pushRO [(.RZ, 0)] 0 Rt
              have hstep : (evalStackCfg ⟨.rB, L, (.RZ, 0) :: Rt⟩) [tm676]⊢^{1}
                  evalStackCfg ⟨.lC, L, flipTop0R ((.RZ, 0) :: Rt)⟩ := by
                simpa [evalStackCfg, encR_RZ_zero, encR_flipTop0R_RZ, decRZ] using
                  tm676_step_B0 (encGuardedHalf specL L) (encGuardedHalf specR Rt)
              refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL, validR_pushRO 1 (validR_tail hvR),
                  dfaOkProp_lC_of_r0RO_rB hheadL (pushRO_starts_RO 0 Rt)⟩,
                1, jblu_mk (by omega) (halfUpdate_refl specL L) (by simpa [flipTop0R] using hRhu)
                  (by omega) (by omega) (by simp) (fun hc => (by cases hc))
                  (fun hc => (by cases hc)) (fun hc => (by cases hc)),
                fun _ _ => gsFinalStepDir_of_prefix (k := 0) (by rfl)
                  (by simpa [evalStackCfg, encR_RZ_zero] using
                    gsDir_B0 (encGuardedHalf specL L) (encGuardedHalf specR Rt)),
                fun hc _ => (by cases hc), hstep⟩
          | succ d1 =>
              cases L with
              | nil => exact absurd rfl hLne
              | cons fL Lt =>
                  rcases fL with ⟨tL, dL⟩
                  cases tL with
                  | LZ => exact step_sound_rB_RZ_ge1_ZW ((.LZ, dL) :: Lt) d1 Rt s' hvL hheadL hvR ⟨dL, Lt, Or.inl rfl⟩ hs
                  | LW => exact step_sound_rB_RZ_ge1_ZW ((.LW, dL) :: Lt) d1 Rt s' hvL hheadL hvR ⟨dL, Lt, Or.inr rfl⟩ hs
                  | LO =>
                      have hdL : 2 ≤ dL := hLO_ge2 dL Lt rfl
                      have hseq : stepStack ⟨.rB, (.LO, dL) :: Lt, (.RZ, d1 + 1) :: Rt⟩ =
                          some ⟨.lC, (.LO, dL) :: Lt, (.RO, 0) :: (.RZ, d1) :: Rt⟩ := by
                        cases d1 with
                        | zero => rfl
                        | succ d2 => cases d2 <;> rfl
                      rw [hseq, Option.some.injEq] at hs; subst hs; dsimp only
                      have hvR' : validR ((.RO, 0) :: (.RZ, d1) :: Rt) :=
                        validR_cons_of (validR_decRZ_of_ge1 hvR) (fun hc => (by cases hc))
                          (fun _ _ _ hr => (by cases hr; decide)) (fun _ _ hc _ => (by cases hc))
                      have hRhu := hu_peelR [] [(.RO, 0)] .RZ (d1 + 1) d1 Rt 1 1 (by simp [wLenR]) (by simp [wLenR])
                      have hstep : (evalStackCfg ⟨.rB, (.LO, dL) :: Lt, (.RZ, d1 + 1) :: Rt⟩) [tm676]⊢^{1}
                          evalStackCfg ⟨.lC, (.LO, dL) :: Lt, (.RO, 0) :: (.RZ, d1) :: Rt⟩ := by
                        simpa [evalStackCfg, encR_RZ_succ, encR_RO_zero] using
                          tm676_step_B0 (encGuardedHalf specL ((.LO, dL) :: Lt))
                            (encGuardedHalf specR ((.RZ, d1) :: Rt))
                      refine ⟨(evalOneSidedValid_iff _).mpr ⟨rfl, hvL, hvR',
                          dfaOkProp_lC_of_LO_ge1 (by omega) Lt _⟩,
                        1, jblu_mk (by omega) (halfUpdate_refl specL _) hRhu (by omega) (by omega)
                          (by simp) (fun hc => (by cases hc)) (fun hc => (by cases hc))
                          (fun _ => Or.inr ⟨rfl, rfl, by simp; omega⟩),
                        fun _ _ => gsFinalStepDir_of_prefix (k := 0) (by rfl)
                          (by
                            simpa [evalStackCfg, encR_RZ_succ] using
                              gsDir_B0 (encGuardedHalf specL ((.LO, dL) :: Lt))
                                (encGuardedHalf specR ((.RZ, d1) :: Rt))),
                        fun hc _ => (by cases hc), hstep⟩

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
