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
# Holdout `797:#676 / 608:#511` (`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`) — `SolutionPart5`

Proves `step_sound_rD` (including `stepRE` on `(.RO, 2) :: Rt`) against the locked `SolutionPart0`
specification: `evalOneSidedValid` preservation, `UnifiedJBLU`, `GSFinalStepDir`, and `ReachesIn`
on `tm676`. Pure kernel only (zero `sorry`, zero `set_option`, zero warnings).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

-- ============================================================================
-- Section 1: Private `HalfUpdate` Cast & `validL` / `validR` Helpers
-- ============================================================================

private lemma hu_cast {Γ Tok : Type*} {spec : GuardedStackSpec Γ Tok}
    {xs xs' : List (Tok × ℕ)} {rd₁ rd₂ wr₁ wr₂ : ℕ} {p₁ p₂ : Bool}
    (h : HalfUpdate spec xs xs' rd₁ wr₁ p₁)
    (hrd : rd₁ = rd₂) (hwr : wr₁ = wr₂) (hp : p₁ = p₂) :
    HalfUpdate spec xs xs' rd₂ wr₂ p₂ := by
  subst hrd; subst hwr; subst hp; exact h

private lemma hu_eq {Γ Tok : Type*} {spec : GuardedStackSpec Γ Tok}
    {xs₁ xs₂ xs₁' xs₂' : List (Tok × ℕ)} {rd₁ rd₂ wr₁ wr₂ : ℕ} {p₁ p₂ : Bool}
    (h : HalfUpdate spec xs₁ xs₁' rd₁ wr₁ p₁)
    (hxs : xs₁ = xs₂) (hxs' : xs₁' = xs₂')
    (hrd : rd₁ = rd₂) (hwr : wr₁ = wr₂) (hp : p₁ = p₂) :
    HalfUpdate spec xs₂ xs₂' rd₂ wr₂ p₂ := by
  subst hxs; subst hxs'; subst hrd; subst hwr; subst hp; exact h

private lemma hu_ex {Γ Tok : Type*} {spec : GuardedStackSpec Γ Tok}
    {xs₁ xs₂ xs₁' xs₂' : List (Tok × ℕ)} {rd₁ wr₁ : ℕ} (rd₂ wr₂ : ℕ) {p₁ p₂ : Bool}
    (h : HalfUpdate spec xs₁ xs₁' rd₁ wr₁ p₁)
    (hxs : xs₁ = xs₂) (hxs' : xs₁' = xs₂')
    (hrd : rd₁ = rd₂) (hwr : wr₁ = wr₂) (hp : p₁ = p₂) :
    HalfUpdate spec xs₂ xs₂' rd₂ wr₂ p₂ := by
  subst hxs; subst hxs'; subst hrd; subst hwr; subst hp; exact h

private lemma checkWin_cons_cons {Tok : Type*}
    (winOk : (Tok × WordStackCountTag) → (Tok × WordStackCountTag) →
      Option (Tok × WordStackCountTag) → Bool)
    (t₁ : Tok) (d₁ : ℕ) (t₂ : Tok) (d₂ : ℕ) (rest : List (Tok × ℕ)) :
    checkWordStackWindows winOk ((t₁, d₁) :: (t₂, d₂) :: rest) =
      (winOk (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) &&
        checkWordStackWindows winOk ((t₂, d₂) :: rest)) := by
  cases rest with
  | nil => simp [checkWordStackWindows]
  | cons f₃ rest₃ => rcases f₃ with ⟨t₃, d₃⟩; rfl

private lemma checkTail_cons_cons {Tok : Type*}
    (tailOk : (Tok × WordStackCountTag) → Bool)
    (f₁ f₂ : Tok × ℕ) (rest : List (Tok × ℕ)) :
    checkWordStackTail tailOk (f₁ :: f₂ :: rest) = checkWordStackTail tailOk (f₂ :: rest) := rfl

private lemma winOkL_LO_any (d₁ d₂ : ℕ) (f₂ : TokL × WordStackCountTag)
    (opt₃ : Option (TokL × WordStackCountTag)) :
    winOkL (.LO, tagWordStackCount d₁) f₂ opt₃ = winOkL (.LO, tagWordStackCount d₂) f₂ opt₃ := by
  rcases f₂ with ⟨t₂, c₂⟩; cases t₂ <;> rfl

private lemma winOkL_LW_any (d₁ d₂ : ℕ) (f₂ : TokL × WordStackCountTag)
    (opt₃ : Option (TokL × WordStackCountTag)) :
    winOkL (.LW, tagWordStackCount d₁) f₂ opt₃ = winOkL (.LW, tagWordStackCount d₂) f₂ opt₃ := by
  rcases f₂ with ⟨t₂, c₂⟩; cases t₂ <;> rfl

private lemma validL_LO_any {d₁ d₂ : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, d₁) :: Lt)) : validL ((.LO, d₂) :: Lt) := by
  rcases h with ⟨hw, ht⟩
  cases Lt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f₂ rest =>
      rcases f₂ with ⟨t₂, d'⟩
      constructor
      · rw [checkWin_cons_cons, Bool.and_eq_true] at hw ⊢
        rw [winOkL_LO_any d₂ d₁]; exact hw
      · simpa [checkTail_cons_cons] using ht

private lemma validL_LW_any {d₁ d₂ : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LW, d₁) :: Lt)) : validL ((.LW, d₂) :: Lt) := by
  rcases h with ⟨hw, ht⟩
  cases Lt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f₂ rest =>
      rcases f₂ with ⟨t₂, d'⟩
      constructor
      · rw [checkWin_cons_cons, Bool.and_eq_true] at hw ⊢
        rw [winOkL_LW_any d₂ d₁]; exact hw
      · simpa [checkTail_cons_cons] using ht

private lemma validL_cons_LZ0_LO {d : ℕ} {Lt : List (TokL × ℕ)}
    (hd : 2 ≤ d) (h : validL ((.LO, d) :: Lt)) :
    validL ((.LZ, 0) :: (.LO, d) :: Lt) := by
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]
    refine ⟨?_, h.1⟩
    simp only [winOkL, tagWordStackCount]
    have h0 : (min d 4 == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
    have h1 : (min d 4 != 1) = true := by simp only [bne_iff_ne, ne_eq]; omega
    simp [h0, h1]
  · exact h.2

private lemma validL_cons_LO_LZ0_LO {k d : ℕ} {Lt : List (TokL × ℕ)}
    (hd : 2 ≤ d) (h : validL ((.LO, d) :: Lt)) :
    validL ((.LO, k) :: (.LZ, 0) :: (.LO, d) :: Lt) := by
  have hsub := validL_cons_LZ0_LO hd h
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]
    refine ⟨?_, hsub.1⟩
    simp only [winOkL, tagWordStackCount, List.head?_cons, Option.map_some]
    have h1 : (min d 4 == 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
    simp [h1]
  · exact hsub.2

private lemma validL_pushLW1_of_LO {d : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, d) :: Lt)) : validL (pushLW 1 Lt) := by
  cases Lt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f₂ rest =>
      rcases f₂ with ⟨t₂, d₂⟩
      cases t₂ with
      | LO =>
          exfalso
          have hw := h.1; rw [checkWin_cons_cons] at hw; simp [winOkL] at hw
      | LW =>
          simpa [pushLW] using validL_LW_any (d₂ := d₂ + 1) (validL_tail h)
      | LZ =>
          have hsub := validL_tail h
          have hw := h.1
          rw [checkWin_cons_cons, Bool.and_eq_true] at hw
          have hok : winOkL (.LW, tagWordStackCount 0) (.LZ, tagWordStackCount d₂)
              (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = true := by
            have hw1 := hw.1
            cases rest with
            | nil => rfl
            | cons f₃ rest₃ =>
                rcases f₃ with ⟨t₃, d₃⟩
                cases t₃ with
                | LZ => rfl
                | LW => rfl
                | LO => simpa [winOkL] using hw1
          constructor
          · simp only [pushLW]; rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨hok, hsub.1⟩
          · exact hsub.2

private lemma validL_cons_LZ_LW {z d : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LW, d) :: Lt)) : validL ((.LZ, z) :: (.LW, d) :: Lt) := by
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨by simp [winOkL], h.1⟩
  · exact h.2

private lemma validL_cons_LW0_LO {d : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, d) :: Lt)) : validL ((.LW, 0) :: (.LO, d) :: Lt) := by
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨by simp [winOkL], h.1⟩
  · exact h.2

private lemma validL_pushLZ_ge2_LO {k e : ℕ} {Lt : List (TokL × ℕ)}
    (h : validL ((.LO, e + 2) :: Lt)) :
    validL (pushLZ (k + 2) ((.LO, e + 2) :: Lt)) := by
  cases e with
  | zero =>
      have hlw : validL (pushLW 1 Lt) := validL_pushLW1_of_LO h
      cases k with
      | zero => simpa [pushLZ] using hlw
      | succ z =>
          cases Lt with
          | nil => exact validL_cons_LZ_LW hlw
          | cons f₂ rest =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ <;> exact validL_cons_LZ_LW (by simpa [pushLW] using hlw)
  | succ r =>
      have hmid : validL ((.LW, 0) :: (.LO, r) :: Lt) :=
        validL_cons_LW0_LO (validL_LO_any (d₂ := r) h)
      cases k with
      | zero => simpa [pushLZ] using hmid
      | succ z => simpa [pushLZ] using validL_cons_LZ_LW hmid

private lemma validL_pushLZ_ge2_LO_headOkL_rB {k e : ℕ} {Lt : List (TokL × ℕ)} :
    headOkL .rB (((pushLZ (k + 2) ((.LO, e + 2) :: Lt)).take 2).map
      fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases e with
  | zero =>
      cases k with
      | zero =>
          cases Lt with
          | nil => rfl
          | cons f₂ rest => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> rfl
      | succ z =>
          cases Lt with
          | nil => rfl
          | cons f₂ rest => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> rfl
  | succ r => cases k <;> rfl

private lemma pushLZ_ge2_LO_ne_LZ_LO {k e : ℕ} {Lt : List (TokL × ℕ)} (z : ℕ) (rest : List (TokL × ℕ)) :
    pushLZ (k + 2) ((.LO, e + 2) :: Lt) ≠ (.LZ, z) :: (.LO, 1) :: rest := by
  cases e with
  | zero =>
      cases k with
      | zero =>
          cases Lt with
          | nil => simp [pushLZ, pushLW]
          | cons f₂ rest₂ => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [pushLZ, pushLW]
      | succ k' =>
          cases Lt with
          | nil => simp [pushLZ, pushLW]
          | cons f₂ rest₂ => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [pushLZ, pushLW]
  | succ r => cases k <;> simp [pushLZ]

private lemma pushLZ_ge2_LO_ne_LO_LZ0_LO2 {k e : ℕ} {Lt : List (TokL × ℕ)} (rest : List (TokL × ℕ)) :
    pushLZ (k + 2) ((.LO, e + 2) :: Lt) ≠ (.LO, 0) :: (.LZ, 0) :: (.LO, 2) :: rest := by
  cases e with
  | zero =>
      cases k with
      | zero =>
          cases Lt with
          | nil => simp [pushLZ, pushLW]
          | cons f₂ rest₂ => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [pushLZ, pushLW]
      | succ k' => simp [pushLZ]
  | succ r => cases k <;> simp [pushLZ]

private lemma pushLZ_ge2_LO_ne_LZ0_LO2 {k e : ℕ} {Lt : List (TokL × ℕ)} (rest : List (TokL × ℕ)) :
    pushLZ (k + 2) ((.LO, e + 2) :: Lt) ≠ (.LZ, 0) :: (.LO, 2) :: rest := by
  cases e with
  | zero =>
      cases k with
      | zero =>
          cases Lt with
          | nil => simp [pushLZ, pushLW]
          | cons f₂ rest₂ => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [pushLZ, pushLW]
      | succ k' =>
          cases Lt with
          | nil => simp [pushLZ, pushLW]
          | cons f₂ rest₂ => rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [pushLZ, pushLW]
  | succ r => cases k <;> simp [pushLZ]

private lemma winOkR_RO_any (d₁ d₂ : ℕ) (f₂ : TokR × WordStackCountTag)
    (opt₃ : Option (TokR × WordStackCountTag)) :
    winOkR (.RO, tagWordStackCount d₁) f₂ opt₃ = winOkR (.RO, tagWordStackCount d₂) f₂ opt₃ := by
  rcases f₂ with ⟨t₂, c₂⟩; cases t₂ <;> rfl

private lemma winOkR_RT_any (d₁ d₂ : ℕ) (f₂ : TokR × WordStackCountTag)
    (opt₃ : Option (TokR × WordStackCountTag)) :
    winOkR (.RT, tagWordStackCount d₁) f₂ opt₃ = winOkR (.RT, tagWordStackCount d₂) f₂ opt₃ := by
  rcases f₂ with ⟨t₂, c₂⟩; cases t₂ <;> rfl

private lemma validR_RO_any {d₁ d₂ : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RO, d₁) :: Rt)) : validR ((.RO, d₂) :: Rt) := by
  rcases h with ⟨hw, ht⟩
  cases Rt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f₂ rest =>
      rcases f₂ with ⟨t₂, d'⟩
      constructor
      · rw [checkWin_cons_cons, Bool.and_eq_true] at hw ⊢
        rw [winOkR_RO_any d₂ d₁]; exact hw
      · simpa [checkTail_cons_cons] using ht

private lemma validR_RT_any {d₁ d₂ : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RT, d₁) :: Rt)) : validR ((.RT, d₂) :: Rt) := by
  rcases h with ⟨hw, ht⟩
  cases Rt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f₂ rest =>
      rcases f₂ with ⟨t₂, d'⟩
      constructor
      · rw [checkWin_cons_cons, Bool.and_eq_true] at hw ⊢
        rw [winOkR_RT_any d₂ d₁]; exact hw
      · simpa [checkTail_cons_cons] using ht

private lemma validR_decRO {d : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RO, d) :: Rt)) : validR (decRO d Rt) := by
  cases d with
  | zero => exact validR_tail h
  | succ d' => exact validR_RO_any h

private lemma validR_decRT {d : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RT, d) :: Rt)) : validR (decRT d Rt) := by
  cases d with
  | zero => exact validR_tail h
  | succ d' => exact validR_RT_any h

private lemma validR_pushRO {n : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR Rt) : validR (pushRO (n + 1) Rt) := by
  cases Rt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => simpa [pushRO] using validR_RO_any (d₂ := d + n + 1) h
      | RZ | RT =>
          constructor
          · simp only [pushRO]; rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨rfl, h.1⟩
          · exact h.2

private lemma validR_pushRT {n : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR Rt) : validR (pushRT (n + 1) Rt) := by
  cases Rt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RT => simpa [pushRT] using validR_RT_any (d₂ := d + n + 1) h
      | RZ | RO =>
          constructor
          · simp only [pushRT]; rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨rfl, h.1⟩
          · exact h.2

private lemma validR_RZ_ge1_next_RT {d : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RZ, d + 1) :: Rt)) : ∃ e rest, Rt = (.RT, e) :: rest := by
  cases Rt with
  | nil => exfalso; have ht := h.2; simp [checkWordStackTail, tailOkR] at ht
  | cons f rest =>
      rcases f with ⟨t, e⟩
      cases t with
      | RT => exact ⟨e, rest, rfl⟩
      | RZ => exfalso; have hw := h.1; rw [checkWin_cons_cons] at hw; simp [winOkR] at hw
      | RO => exfalso; have hw := h.1; rw [checkWin_cons_cons] at hw; simp [winOkR, tagWordStackCount] at hw

private lemma validR_RZ0_next {Rt : List (TokR × ℕ)}
    (h : validR ((.RZ, 0) :: Rt)) :
    (∃ e rest, Rt = (.RO, e) :: rest) ∨ (∃ e rest, Rt = (.RT, e) :: rest) := by
  cases Rt with
  | nil => exfalso; have ht := h.2; simp [checkWordStackTail, tailOkR] at ht
  | cons f rest =>
      rcases f with ⟨t, e⟩
      cases t with
      | RO => exact Or.inl ⟨e, rest, rfl⟩
      | RT => exact Or.inr ⟨e, rest, rfl⟩
      | RZ => exfalso; have hw := h.1; rw [checkWin_cons_cons] at hw; simp [winOkR] at hw

private lemma validR_cons_RZ_RT {d e : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RT, e) :: rest)) : validR ((.RZ, d) :: (.RT, e) :: rest) := by
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨rfl, h.1⟩
  · exact h.2

private lemma validR_cons_RO_RZ {k d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RZ, d) :: rest)) : validR ((.RO, k) :: (.RZ, d) :: rest) := by
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨rfl, h.1⟩
  · exact h.2

private lemma validR_cons_RZ0_RO {e : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.RO, e) :: rest)) : validR ((.RZ, 0) :: (.RO, e) :: rest) := by
  constructor
  · rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨by simp [winOkR, tagWordStackCount], h.1⟩
  · exact h.2

private lemma validR_pushRZ1 {Rt : List (TokR × ℕ)} (h : validR Rt) :
    validR (pushRZ 1 Rt) := by
  cases Rt with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => simpa [pushRZ] using validR_cons_RZ0_RO h
      | RT => simpa [pushRZ] using validR_cons_RZ_RT h
      | RZ =>
          cases rest with
          | nil => exfalso; have ht := h.2; simp [checkWordStackTail, tailOkR] at ht
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, e⟩
              cases t₂ with
              | RZ => exfalso; have hw := h.1; rw [checkWin_cons_cons] at hw; simp [winOkR] at hw
              | RT => simpa [pushRZ] using validR_cons_RZ_RT (d := d + 1) (validR_tail h)
              | RO =>
                  have hsub := validR_tail h
                  cases e with
                  | zero =>
                      have hpt : validR (pushRT 1 rest₂) := validR_pushRT (validR_tail hsub)
                      cases d with
                      | zero => simpa [pushRZ] using hpt
                      | succ z =>
                          simp only [pushRZ]
                          cases rest₂ with
                          | nil => exact validR_cons_RZ_RT (by simpa [pushRT] using hpt)
                          | cons f₃ rest₃ =>
                              rcases f₃ with ⟨t₃, e₃⟩
                              cases t₃ <;> exact validR_cons_RZ_RT (by simpa [pushRT] using hpt)
                  | succ r =>
                      have hro : validR ((.RO, r) :: rest₂) := validR_RO_any hsub
                      have hrt : validR ((.RT, 0) :: (.RO, r) :: rest₂) := by
                        constructor
                        · rw [checkWin_cons_cons, Bool.and_eq_true]; exact ⟨rfl, hro.1⟩
                        · exact hro.2
                      cases d with
                      | zero => simpa [pushRZ] using hrt
                      | succ z => simpa [pushRZ] using validR_cons_RZ_RT hrt

private lemma validR_pushR111Drop0 {R : List (TokR × ℕ)} (h : validR R)
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) : validR (pushR111Drop0 R) := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hnotRO d rest)
      | RZ =>
          cases d with
          | zero => simpa [pushR111Drop0] using validR_pushRO (n := 2) (validR_tail h)
          | succ d' =>
              rcases validR_RZ_ge1_next_RT h with ⟨e, rest2, rfl⟩
              simpa [pushR111Drop0] using validR_cons_RO_RZ (validR_cons_RZ_RT (validR_tail h))
      | RT =>
          have hpro : validR (pushRO 1 (decRT d rest)) := validR_pushRO (n := 0) (validR_decRT h)
          have hrz : validR ((.RZ, 0) :: pushRO 1 (decRT d rest)) := by
            cases hdec : decRT d rest with
            | nil => exact validR_cons_RZ0_RO (by simpa [hdec, pushRO] using hpro)
            | cons f₂ rest₂ =>
                rcases f₂ with ⟨t₂, d₂⟩
                cases t₂ <;> exact validR_cons_RZ0_RO (by simpa [hdec, pushRO] using hpro)
          simpa [pushR111Drop0] using validR_cons_RO_RZ hrz

private lemma validR_flipTop0R {R : List (TokR × ℕ)} (h : validR R)
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) : validR (flipTop0R R) := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hnotRO d rest)
      | RZ =>
          cases d with
          | zero => simpa [flipTop0R] using validR_pushRO (n := 0) (validR_tail h)
          | succ d' =>
              rcases validR_RZ_ge1_next_RT h with ⟨e, rest2, rfl⟩
              simpa [flipTop0R] using validR_cons_RO_RZ (validR_cons_RZ_RT (validR_tail h))
      | RT =>
          have hpro : validR (pushRO 1 (decRT d rest)) := validR_pushRO (n := 0) (validR_decRT h)
          have hrz : validR ((.RZ, 0) :: pushRO 1 (decRT d rest)) := by
            cases hdec : decRT d rest with
            | nil => exact validR_cons_RZ0_RO (by simpa [hdec, pushRO] using hpro)
            | cons f₂ rest₂ =>
                rcases f₂ with ⟨t₂, d₂⟩
                cases t₂ <;> exact validR_cons_RZ0_RO (by simpa [hdec, pushRO] using hpro)
          simpa [flipTop0R] using validR_cons_RO_RZ hrz

private lemma validR_drop1Flip0R_RZ {d : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RZ, d + 1) :: Rt)) : validR (drop1Flip0R ((.RZ, d + 1) :: Rt)) := by
  cases d with
  | zero => simpa [drop1Flip0R] using validR_pushRO (n := 0) (validR_tail h)
  | succ d' =>
      rcases validR_RZ_ge1_next_RT h with ⟨e, rest2, rfl⟩
      simpa [drop1Flip0R] using validR_cons_RO_RZ (validR_cons_RZ_RT (validR_tail h))

private lemma validR_drop1Flip0R_RT {d : ℕ} {Rt : List (TokR × ℕ)}
    (h : validR ((.RT, d) :: Rt)) : validR (drop1Flip0R ((.RT, d) :: Rt)) := by
  simpa [drop1Flip0R] using validR_pushRO (n := 1) (validR_decRT h)

-- ============================================================================
-- Section 2: Private `HalfUpdate` Helpers
-- ============================================================================

private lemma halfUpdate_cons_pushLO {k : ℕ} (v : List (TokL × ℕ)) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (v ++ pushLO (k + 1) L) 0 (guardedStackBitLen specL v + (k + 1)) false := by
  cases L with
  | nil =>
      exact hu_eq (halfUpdate_prefix specL [] (v ++ [(.LO, k)]) []) rfl (by simp [pushLO]) rfl
        (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LO =>
          exact hu_eq (halfUpdate_peel specL [] v .LO d (d + k + 1) rest (by decide)) rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega)
            (by simp [specL]; omega)
            (by simp only [decide_eq_false_iff_not]; omega)
      | LZ =>
          exact hu_eq (halfUpdate_prefix specL [] (v ++ [(.LO, k)]) ((.LZ, d) :: rest)) rfl
            (by simp [pushLO, List.append_assoc]) rfl
            (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
      | LW =>
          exact hu_eq (halfUpdate_prefix specL [] (v ++ [(.LO, k)]) ((.LW, d) :: rest)) rfl
            (by simp [pushLO, List.append_assoc]) rfl
            (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl

private lemma halfUpdate_pushLZ_ge2_LO_from_LO (dL n dPlus : ℕ) (Lt : List (TokL × ℕ))
    (hge : dL + dPlus ≥ 2) :
    ∃ rdL wrL pL,
      HalfUpdate specL ((.LO, dL) :: Lt) (pushLZ (n + 2) ((.LO, dL + dPlus) :: Lt)) rdL wrL pL ∧
      rdL ≤ 3 ∧ wrL ≤ n + dPlus + 5 := by
  obtain ⟨e, he⟩ : ∃ e, dL + dPlus = e + 2 := ⟨dL + dPlus - 2, by omega⟩
  rw [he]
  cases e with
  | zero =>
      cases n with
      | zero =>
          cases Lt with
          | nil =>
              refine ⟨dL + 1, 5, false, ?_, by omega, by omega⟩
              exact hu_eq (halfUpdate_prefix specL [(.LO, dL)] [(.LW, 0)] []) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
          | cons f₂ rest =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | LW =>
                  refine ⟨dL + 1, 5, false, ?_, by omega, by omega⟩
                  exact hu_eq (halfUpdate_peel specL [(.LO, dL)] [] .LW d₂ (d₂ + 1) rest (by decide)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL])
                    (by simp only [decide_eq_false_iff_not]; omega)
              | LZ | LO =>
                  refine ⟨dL + 1, 5, false, ?_, by omega, by omega⟩
                  exact hu_eq (halfUpdate_prefix specL [(.LO, dL)] [(.LW, 0)] ((_, d₂) :: rest)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
      | succ z =>
          cases Lt with
          | nil =>
              refine ⟨dL + 1, z + 6, false, ?_, by omega, by omega⟩
              exact hu_eq (halfUpdate_prefix specL [(.LO, dL)] [(.LZ, z), (.LW, 0)] []) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
          | cons f₂ rest =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | LW =>
                  refine ⟨dL + 1, z + 6, false, ?_, by omega, by omega⟩
                  exact hu_eq (halfUpdate_peel specL [(.LO, dL)] [(.LZ, z)] .LW d₂ (d₂ + 1) rest (by decide)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp only [decide_eq_false_iff_not]; omega)
              | LZ | LO =>
                  refine ⟨dL + 1, z + 6, false, ?_, by omega, by omega⟩
                  exact hu_eq (halfUpdate_prefix specL [(.LO, dL)] [(.LZ, z), (.LW, 0)] ((_, d₂) :: rest)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
  | succ r =>
      cases n with
      | zero =>
          refine ⟨dL - r, 5 + (r - dL), decide (r < dL ∧ 2 ≤ dL), ?_, by omega, by omega⟩
          exact hu_eq (halfUpdate_peel specL [] [(.LW, 0)] .LO dL r Lt (by decide)) rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL])
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
      | succ z =>
          refine ⟨dL - r, z + 6 + (r - dL), decide (r < dL ∧ 2 ≤ dL), ?_, by omega, by omega⟩
          exact hu_eq (halfUpdate_peel specL [] [(.LZ, z), (.LW, 0)] .LO dL r Lt (by decide)) rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL])
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl

private lemma halfUpdate_pushLZ3_sub2 (dL : ℕ) (Lt : List (TokL × ℕ)) :
    ∃ rdL wrL pL,
      HalfUpdate specL ((.LO, dL + 3) :: Lt) (pushLZ 3 ((.LO, dL + 1) :: Lt)) rdL wrL pL ∧
      rdL ≤ 5 ∧ wrL ≤ 6 := by
  cases dL with
  | zero =>
      refine ⟨2, 3, decide (1 < 3 ∧ 2 ≤ 3), ?_, by omega, by omega⟩
      exact hu_eq (halfUpdate_peel specL [] [(.LZ, 2)] .LO 3 1 Lt (by decide)) rfl rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL])
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
  | succ dL' =>
      cases dL' with
      | zero =>
          cases Lt with
          | nil =>
              refine ⟨5, 6, false, ?_, by omega, by omega⟩
              exact hu_eq (halfUpdate_prefix specL [(.LO, 4)] [(.LZ, 0), (.LW, 0)] []) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
          | cons f₂ rest =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | LW =>
                  refine ⟨5, 6, false, ?_, by omega, by omega⟩
                  exact hu_eq (halfUpdate_peel specL [(.LO, 4)] [(.LZ, 0)] .LW d₂ (d₂ + 1) rest (by decide)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp only [decide_eq_false_iff_not]; omega)
              | LZ | LO =>
                  refine ⟨5, 6, false, ?_, by omega, by omega⟩
                  exact hu_eq (halfUpdate_prefix specL [(.LO, 4)] [(.LZ, 0), (.LW, 0)] ((_, d₂) :: rest)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
      | succ r =>
          refine ⟨5, 6, decide (r < r + 5 ∧ 2 ≤ r + 5), ?_, by omega, by omega⟩
          exact hu_eq (halfUpdate_peel specL [] [(.LZ, 0), (.LW, 0)] .LO (r + 5) r Lt (by decide)) rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL])
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl

private lemma halfUpdate_R_RO2_RZ0_RO (e : ℕ) (rest2 : List (TokR × ℕ))
    (hvalidR : validR ((.RO, 2) :: (.RZ, 0) :: (.RO, e) :: rest2)) :
    ∃ rdR wrR pR,
      HalfUpdate specR ((.RO, 2) :: (.RZ, 0) :: (.RO, e) :: rest2)
        (pushRZ 1 (decRO e rest2)) rdR wrR pR ∧
      rdR ≤ 7 ∧ wrR ≤ 3 ∧
      (pR = true → guardedStackBitLen specR ((.RO, 2) :: (.RZ, 0) :: (.RO, e) :: rest2) ≤
        guardedStackBitLen specR (pushRZ 1 (decRO e rest2)) + 4) := by
  cases e with
  | zero =>
      cases rest2 with
      | nil =>
          refine ⟨5, 0, false, ?_, by omega, by omega, by simp⟩
          exact hu_eq (halfUpdate_prefix specR [(.RO, 2), (.RZ, 0), (.RO, 0)] [] []) rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
      | cons f₃ rest3 =>
          rcases f₃ with ⟨t₃, d₃⟩
          cases t₃ with
          | RO | RT =>
              refine ⟨5, 1, false, ?_, by omega, by omega, by simp⟩
              exact hu_eq (halfUpdate_prefix specR [(.RO, 2), (.RZ, 0), (.RO, 0)] [(.RZ, 0)] ((_, d₃) :: rest3)) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
          | RZ =>
              cases rest3 with
              | nil =>
                  refine ⟨5, 1, false, ?_, by omega, by omega, by simp⟩
                  exact hu_eq (halfUpdate_peel specR [(.RO, 2), (.RZ, 0), (.RO, 0)] [] .RZ d₃ (d₃ + 1) [] (by decide)) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR])
                    (by simp only [decide_eq_false_iff_not]; omega)
              | cons f₄ rest4 =>
                  rcases f₄ with ⟨t₄, d₄⟩
                  cases t₄ with
                  | RZ | RT =>
                      refine ⟨5, 1, false, ?_, by omega, by omega, by simp⟩
                      exact hu_eq (halfUpdate_peel specR [(.RO, 2), (.RZ, 0), (.RO, 0)] [] .RZ d₃ (d₃ + 1) ((_, d₄) :: rest4) (by decide)) rfl rfl
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR])
                        (by simp only [decide_eq_false_iff_not]; omega)
                  | RO =>
                      have hbl : guardedStackBitLen specR ((.RO, 2) :: (.RZ, 0) :: (.RO, 0) :: (.RZ, d₃) :: (.RO, d₄) :: rest4) ≤
                          guardedStackBitLen specR (pushRZ 1 ((.RZ, d₃) :: (.RO, d₄) :: rest4)) + 4 := by
                        rw [(bitLen_pushRZ 1 ((.RZ, d₃) :: (.RO, d₄) :: rest4)).2 (by simp)]
                        simp; omega
                      cases d₃ with
                      | zero =>
                          cases d₄ with
                          | zero =>
                              cases rest4 with
                              | nil =>
                                  refine ⟨7, 3, false, ?_, by omega, by omega, fun _ => hbl⟩
                                  exact hu_eq (halfUpdate_prefix specR [(.RO, 2), (.RZ, 0), (.RO, 0), (.RZ, 0), (.RO, 0)] [(.RT, 0)] []) rfl rfl
                                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
                              | cons f₅ rest5 =>
                                  rcases f₅ with ⟨t₅, d₅⟩
                                  cases t₅ with
                                  | RT =>
                                      refine ⟨7, 3, false, ?_, by omega, by omega, fun _ => hbl⟩
                                      exact hu_eq (halfUpdate_peel specR [(.RO, 2), (.RZ, 0), (.RO, 0), (.RZ, 0), (.RO, 0)] [] .RT d₅ (d₅ + 1) rest5 (by decide)) rfl rfl
                                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR])
                                        (by simp only [decide_eq_false_iff_not]; omega)
                                  | RZ | RO =>
                                      refine ⟨7, 3, false, ?_, by omega, by omega, fun _ => hbl⟩
                                      exact hu_eq (halfUpdate_prefix specR [(.RO, 2), (.RZ, 0), (.RO, 0), (.RZ, 0), (.RO, 0)] [(.RT, 0)] ((_, d₅) :: rest5)) rfl rfl
                                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
                          | succ r =>
                              refine ⟨7, 3, decide (r < r + 1 ∧ 2 ≤ r + 1), ?_, by omega, by omega, fun _ => hbl⟩
                              exact hu_eq (halfUpdate_peel specR [(.RO, 2), (.RZ, 0), (.RO, 0), (.RZ, 0)] [(.RT, 0)] .RO (r + 1) r rest4 (by decide)) rfl rfl
                                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
                      | succ z =>
                          exfalso
                          have hv3 := validR_tail (validR_tail (validR_tail hvalidR))
                          have hw := hv3.1
                          rw [checkWin_cons_cons] at hw
                          simp [winOkR, tagWordStackCount] at hw
  | succ e' =>
      refine ⟨5, 1, decide (e' < e' + 1 ∧ 2 ≤ e' + 1), ?_, by omega, by omega, fun _ => by simp [decRO, pushRZ]; omega⟩
      exact hu_eq (halfUpdate_peel specR [(.RO, 2), (.RZ, 0)] [(.RZ, 0)] .RO (e' + 1) e' rest2 (by decide)) rfl rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl

private lemma halfUpdate_u_pushRO (u v : List (TokR × ℕ)) (k : ℕ) (rest : List (TokR × ℕ)) :
    HalfUpdate specR (u ++ rest) (v ++ pushRO (k + 1) rest)
      (guardedStackBitLen specR u) (guardedStackBitLen specR v + (k + 1)) false := by
  cases rest with
  | nil =>
      exact hu_eq (halfUpdate_prefix specR u (v ++ [(.RO, k)]) []) rfl (by simp [pushRO]) rfl
        (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
  | cons f rest2 =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO =>
          exact hu_eq (halfUpdate_peel specR u v .RO d (d + k + 1) rest2 (by decide)) rfl rfl
            (by simp [specR]; omega)
            (by simp [specR]; omega)
            (by simp only [decide_eq_false_iff_not]; omega)
      | RZ | RT =>
          exact hu_eq (halfUpdate_prefix specR u (v ++ [(.RO, k)]) ((_, d) :: rest2)) rfl
            (by simp [pushRO, List.append_assoc]) rfl
            (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl

private lemma halfUpdate_u_RT_pushRO_decRT (u v : List (TokR × ℕ)) (k d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ pR,
      HalfUpdate specR (u ++ (.RT, d) :: rest) (v ++ pushRO (k + 1) (decRT d rest))
        (guardedStackBitLen specR u + 3) (guardedStackBitLen specR v + (k + 1)) pR := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      exact hu_eq (halfUpdate_u_pushRO (u ++ [(.RT, 0)]) v k rest)
        (by simp [List.append_assoc]) rfl
        (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_⟩
      exact hu_eq (halfUpdate_peel specR u (v ++ [(.RO, k)]) .RT (d' + 1) d' rest (by decide)) rfl
        (by simp [decRT, pushRO, List.append_assoc])
        (by simp [specR])
        (by simp [gStackBitLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl

private lemma halfUpdate_pushR111Drop0 (R : List (TokR × ℕ))
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) :
    ∃ rdR wrR pR,
      HalfUpdate specR R (pushR111Drop0 R) rdR wrR pR ∧
      rdR ≤ 3 ∧ wrR ≤ 5 ∧
      guardedStackBitLen specR R + 2 ≤ guardedStackBitLen specR (pushR111Drop0 R) := by
  cases R with
  | nil =>
      refine ⟨0, 3, false, ?_, by omega, by omega, by simp [pushR111Drop0]⟩
      exact hu_eq (halfUpdate_prefix specR [] [(.RO, 2)] []) rfl rfl rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hnotRO d rest)
      | RZ =>
          cases d with
          | zero =>
              refine ⟨1, 3, false, ?_, by omega, by omega, by simp [pushR111Drop0, bitLen_pushRO]; omega⟩
              exact hu_eq (halfUpdate_u_pushRO [(.RZ, 0)] [] 2 rest) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl
          | succ d' =>
              refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega, by simp [pushR111Drop0]; omega⟩
              exact hu_eq (halfUpdate_peel specR [] [(.RO, 2)] .RZ (d' + 1) d' rest (by decide)) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
      | RT =>
          obtain ⟨pR, hp⟩ := halfUpdate_u_RT_pushRO_decRT [] [(.RO, 2), (.RZ, 0)] 0 d rest
          have hbl : guardedStackBitLen specR ((.RT, d) :: rest) + 2 ≤
              guardedStackBitLen specR (pushR111Drop0 ((.RT, d) :: rest)) := by
            have hdec := bitLen_decRT d rest
            simp [pushR111Drop0, bitLen_pushRO] at hdec ⊢; omega
          refine ⟨3, 5, pR, ?_, by omega, by omega, hbl⟩
          exact hu_eq hp rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl

private lemma halfUpdate_flipTop0R (R : List (TokR × ℕ))
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) :
    ∃ rdR wrR pR,
      HalfUpdate specR R (flipTop0R R) rdR wrR pR ∧
      rdR ≤ 3 ∧ wrR ≤ 3 ∧
      guardedStackBitLen specR R ≤ guardedStackBitLen specR (flipTop0R R) := by
  cases R with
  | nil =>
      refine ⟨0, 1, false, ?_, by omega, by omega, by simp [flipTop0R]⟩
      exact hu_eq (halfUpdate_prefix specR [] [(.RO, 0)] []) rfl rfl rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hnotRO d rest)
      | RZ =>
          cases d with
          | zero =>
              refine ⟨1, 1, false, ?_, by omega, by omega, by simp [flipTop0R, bitLen_pushRO]; omega⟩
              exact hu_eq (halfUpdate_u_pushRO [(.RZ, 0)] [] 0 rest) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl
          | succ d' =>
              refine ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega, by simp [flipTop0R]; omega⟩
              exact hu_eq (halfUpdate_peel specR [] [(.RO, 0)] .RZ (d' + 1) d' rest (by decide)) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR])
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
      | RT =>
          obtain ⟨pR, hp⟩ := halfUpdate_u_RT_pushRO_decRT [] [(.RO, 0), (.RZ, 0)] 0 d rest
          have hbl : guardedStackBitLen specR ((.RT, d) :: rest) ≤
              guardedStackBitLen specR (flipTop0R ((.RT, d) :: rest)) := by
            have hdec := bitLen_decRT d rest
            simp [flipTop0R, bitLen_pushRO] at hdec ⊢; omega
          refine ⟨3, 3, pR, ?_, by omega, by omega, hbl⟩
          exact hu_eq hp rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl

private lemma halfUpdate_drop1Flip0R_RZ (d : ℕ) (Rt : List (TokR × ℕ)) :
    ∃ rdR wrR pR,
      HalfUpdate specR ((.RZ, d + 1) :: Rt) (drop1Flip0R ((.RZ, d + 1) :: Rt)) rdR wrR pR ∧
      rdR ≤ 2 ∧ wrR ≤ 1 ∧
      guardedStackBitLen specR ((.RZ, d + 1) :: Rt) =
        guardedStackBitLen specR (drop1Flip0R ((.RZ, d + 1) :: Rt)) + 1 := by
  cases d with
  | zero =>
      refine ⟨2, 1, false, ?_, by omega, by omega, by simp [drop1Flip0R, bitLen_pushRO]; omega⟩
      exact hu_eq (halfUpdate_u_pushRO [(.RZ, 1)] [] 0 Rt) rfl rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl
  | succ d' =>
      refine ⟨2, 1, decide (d' < d' + 2 ∧ 2 ≤ d' + 2), ?_, by omega, by omega, by simp [drop1Flip0R]; omega⟩
      exact hu_eq (halfUpdate_peel specR [] [(.RO, 0)] .RZ (d' + 2) d' Rt (by decide)) rfl rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR])
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl

private lemma halfUpdate_drop1Flip0R_RT (d : ℕ) (Rt : List (TokR × ℕ)) :
    ∃ rdR wrR pR,
      HalfUpdate specR ((.RT, d) :: Rt) (drop1Flip0R ((.RT, d) :: Rt)) rdR wrR pR ∧
      rdR ≤ 3 ∧ wrR ≤ 2 ∧
      guardedStackBitLen specR ((.RT, d) :: Rt) =
        guardedStackBitLen specR (drop1Flip0R ((.RT, d) :: Rt)) + 1 := by
  obtain ⟨pR, hp⟩ := halfUpdate_u_RT_pushRO_decRT [] [] 1 d Rt
  have hbl : guardedStackBitLen specR ((.RT, d) :: Rt) =
      guardedStackBitLen specR (drop1Flip0R ((.RT, d) :: Rt)) + 1 := by
    have hdec := bitLen_decRT d Rt
    simp [drop1Flip0R, bitLen_pushRO] at hdec ⊢; omega
  refine ⟨3, 2, pR, ?_, by omega, by omega, hbl⟩
  exact hu_eq hp rfl rfl
    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl

-- ============================================================================
-- Section 3: Helper `step_sound_rD_RO2` (`stepRE` from `rD` on `(.RO, 2) :: Rt`)
-- ============================================================================

private lemma headOkL_rD_decomp {L : List (TokL × ℕ)}
    (hh : headOkL .rD ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) :
    ∃ dL Lt, L = (.LO, dL) :: Lt ∧ (dL = 0 ∨ 3 ≤ dL) := by
  cases L with
  | nil => simp [headOkL] at hh
  | cons f Lt =>
      rcases f with ⟨t, dL⟩
      cases t with
      | LZ | LW => simp [headOkL] at hh
      | LO =>
          refine ⟨dL, Lt, rfl, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, headOkL, tagWordStackCount,
            Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
          omega

private lemma encR_notRO_zero (R : List (TokR × ℕ))
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) :
    ∃ Rtail, encGuardedHalf specR R = (0 : Fin 2) >> Rtail ∧
      encGuardedHalf specR (pushR111Drop0 R) = (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail)) ∧
      encGuardedHalf specR (flipTop0R R) = (1 : Fin 2) >> Rtail ∧
      (R = [] → Rtail = default) ∧
      (∀ d rest, R = (.RZ, d) :: rest → Rtail = encGuardedHalf specR (decRZ d rest)) ∧
      (∀ d rest, R = (.RT, d) :: rest → Rtail = (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d rest))) := by
  cases R with
  | nil =>
      refine ⟨default, by simp [encR_nil, zero_cons_default_lb], by simp [encR_pushR111Drop0_nil],
        by simp [encR_flipTop0R_nil], fun _ => rfl, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ h; cases h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hnotRO d rest)
      | RZ =>
          refine ⟨encGuardedHalf specR (decRZ d rest), (encR_decRZ d rest).symm,
            by rw [encR_pushR111Drop0_RZ]; rfl, encR_flipTop0R_RZ d rest,
            ?_, ?_, ?_⟩
          · intro h; cases h
          · intro d' rest' h; cases h; rfl
          · intro _ _ h; cases h
      | RT =>
          refine ⟨(0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d rest)),
            (encR_decRT d rest).symm, by rw [encR_pushR111Drop0_RT]; rfl,
            by rw [encR_flipTop0R_RT]; rfl,
            ?_, ?_, ?_⟩
          · intro h; cases h
          · intro _ _ h; cases h
          · intro d' rest' h; cases h; rfl

private def stepStack_rD_notRO_rhs (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [(.LO, 0)] => some ⟨.lC, [], pushR111Drop0 R⟩
  | (.LO, 0) :: (.LZ, 0) :: Lt2 => some ⟨.lC, Lt2, pushR111Drop0 R⟩
  | (.LO, 0) :: _ :: _ => some ⟨.lE, L, flipTop0R R⟩
  | (.LO, dL' + 3) :: Lt' =>
      let Lnew := pushLZ 3 ((.LO, dL' + 1) :: Lt')
      match R with
      | [] => some ⟨.rB, Lnew, []⟩
      | (.RZ, 0) :: Rt => some ⟨.rB, Lnew, Rt⟩
      | R => some ⟨.lC, Lnew, drop1Flip0R R⟩
  | _ => none

private lemma stepStack_rD_notRO (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) :
    stepStack ⟨.rD, L, R⟩ = stepStack_rD_notRO_rhs L R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hnotRO d rest)
      | RZ | RT => rfl

private lemma step_rD_RO2_prefix (L : List (TokL × ℕ)) (Rt : List (TokR × ℕ)) :
    (evalStackCfg ⟨.rD, L, (.RO, 2) :: Rt⟩) [tm676]⊢^{3}
      ((encGuardedHalf specL (pushLO 3 L)) {{4}}> (encGuardedHalf specR Rt)) := by
  have hL : encGuardedHalf specL (pushLO 3 L) =
      (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) := by
    rw [encL_pushLO]; rfl
  have hR : encGuardedHalf specR ((.RO, 2) :: Rt) =
      (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR Rt)) := by
    rw [encR_RO]; rfl
  rw [evalStackCfg, hR, hL]
  exact tm676_step_add (tm676_step_add
    (tm676_step_D1 (encGuardedHalf specL L) ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR Rt)))
    (tm676_step_A1 ((1 : Fin 2) >> encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR Rt)))
    (tm676_step_F1 ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL L)) (encGuardedHalf specR Rt))

private lemma step_sound_rD_RO2 (dL : ℕ) (Lt : List (TokL × ℕ)) (Rt : List (TokR × ℕ))
    (hL : validL ((.LO, dL) :: Lt)) (hR : validR ((.RO, 2) :: Rt))
    (s' : GuardedStackState StackMode TokL TokR)
    (hstep : stepRE (pushLO 3 ((.LO, dL) :: Lt)) Rt = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0
        ((.LO, dL) :: Lt) s'.L ((.RO, 2) :: Rt) s'.R n ∧
      (true ≠ modeIsRight s'.mode →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, (.RO, 2) :: Rt⟩) n
          (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧
      (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, (.RO, 2) :: Rt⟩) [tm676]⊢^{n} (evalStackCfg s') := by
  have hL1_eq : pushLO 3 ((.LO, dL) :: Lt) = (.LO, dL + 3) :: Lt := rfl
  have hL1_valid : validL ((.LO, dL + 3) :: Lt) := validL_LO_any hL
  have hpre := step_rD_RO2_prefix ((.LO, dL) :: Lt) Rt
  have hRt_valid : validR Rt := validR_tail hR
  cases Rt with
  | nil =>
      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
      have hvalid : evalOneSidedValid guardSpec ⟨.rD, (.LO, 0) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), []⟩ = true := by
        rw [evalOneSidedValid_iff, hL1_eq]
        refine ⟨rfl, validL_cons_LO_LZ0_LO (by omega) hL1_valid, ⟨rfl, rfl⟩, ?_⟩
        dsimp only [dfaOkProp]
        exact ⟨fun _ _ h => (by cases h), fun h => (by rcases h with ⟨_, _, h⟩; cases h)⟩
      refine ⟨hvalid, 5, ?_, fun h => absurd rfl h, ?_⟩
      · have hhuL := hu_ex 0 5 (halfUpdate_cons_pushLO (k := 2) [(.LO, 0), (.LZ, 0)] ((.LO, dL) :: Lt)) rfl rfl rfl
          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
        have hhuR := hu_ex 3 0 (halfUpdate_prefix specR [(.RO, 2)] [] []) rfl rfl
          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
        refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) ?_ (by simp) (by simp)
        intro _; refine ⟨Or.inr ?_, rfl⟩; simp [bitLen_pushLO]; omega
      · have hE : (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)) {{4}}> encGuardedHalf specR []) [tm676]⊢^{2}
            evalStackCfg ⟨.rD, (.LO, 0) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), []⟩ := by
          rw [encR_nil, evalStackCfg, encR_nil]
          have he1 : (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)) {{4}}> (default : ListBlank (Fin 2))) [tm676]⊢^{1}
              (((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) {{2}}> default) := by
            simpa [zero_cons_default_lb] using tm676_step_E0_right (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) default
          have he2 : (((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) {{2}}> (default : ListBlank (Fin 2))) [tm676]⊢^{1}
              (((1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)))) {{3}}> default) := by
            simpa [zero_cons_default_lb] using tm676_step_C0_right ((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) default
          have hLout : encGuardedHalf specL ((.LO, 0) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt)) =
              (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) := by
            rw [encL_LO_zero, encL_LZ_zero]
          rw [hLout]; exact tm676_step_add he1 he2
        exact tm676_step_add hpre hE
  | cons f Rt2 =>
      rcases f with ⟨tR, dR⟩
      cases tR with
      | RO => simp [stepRE] at hstep
      | RZ =>
          cases dR with
          | zero =>
              rcases validR_RZ0_next hRt_valid with ⟨e, rest2, rfl⟩ | ⟨e, rest2, rfl⟩
              · simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                have hLout_eq : pushLZ 1 (pushLO 3 ((.LO, dL) :: Lt)) = (.LZ, 0) :: (.LO, dL + 3) :: Lt := rfl
                have hvalid : evalOneSidedValid guardSpec ⟨.lC, pushLZ 1 (pushLO 3 ((.LO, dL) :: Lt)), pushRZ 1 (decRO e rest2)⟩ = true := by
                  rw [evalOneSidedValid_iff, hLout_eq]
                  refine ⟨rfl, validL_cons_LZ0_LO (by omega) hL1_valid, validR_pushRZ1 (validR_decRO (validR_tail hRt_valid)), ?_⟩
                  dsimp only [dfaOkProp]
                  refine ⟨fun _ => ⟨fun _ _ _ h => ?_, fun _ h => ?_⟩, fun _ _ _ _ h => ?_, fun _ _ h => ?_⟩
                  · cases h
                  · cases h
                  · cases h
                  · cases h
                have hE1 : (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)) {{4}}>
                    encGuardedHalf specR ((.RZ, 0) :: (.RO, e) :: rest2)) [tm676]⊢^{1}
                    (((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) {{2}}>
                      ((1 : Fin 2) >> encGuardedHalf specR (decRO e rest2))) := by
                  rw [encR_RZ_zero, ← encR_decRO e rest2]
                  exact tm676_step_E0_right (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)))
                    ((1 : Fin 2) >> encGuardedHalf specR (decRO e rest2))
                have hE2 : (((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) {{2}}>
                    ((1 : Fin 2) >> encGuardedHalf specR (decRO e rest2))) [tm676]⊢^{1}
                    evalStackCfg ⟨.lC, pushLZ 1 (pushLO 3 ((.LO, dL) :: Lt)), pushRZ 1 (decRO e rest2)⟩ := by
                  rw [evalStackCfg, encL_pushLZ, encR_pushRZ]
                  simpa [list_pow_one] using tm676_step_C1_right
                    ((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)))
                    (encGuardedHalf specR (decRO e rest2))
                refine ⟨hvalid, 5, ?_, ?_, tm676_step_add (tm676_step_add hpre hE1) hE2⟩
                · have hhuL := hu_ex 0 4 (halfUpdate_cons_pushLO (k := 2) [(.LZ, 0)] ((.LO, dL) :: Lt)) rfl rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_R_RO2_RZ0_RO e rest2 hR
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
                  intro hpR
                  have hbl := hblR hpR
                  have hblL : guardedStackBitLen specL ((.LO, dL) :: Lt) + 4 =
                      guardedStackBitLen specL (pushLZ 1 (pushLO 3 ((.LO, dL) :: Lt))) := by
                    rw [hLout_eq]; simp; omega
                  refine Or.inr ⟨rfl, rfl, ?_⟩
                  dsimp only; omega
                · intro _
                  dsimp only [modeIsRight]
                  exact gsFinalStepDir_of_prefix (tm676_step_add hpre hE1)
                    (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
              · simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                have hvalid : evalOneSidedValid guardSpec ⟨.lC, pushLO 3 ((.LO, dL) :: Lt), pushRO 4 (decRT e rest2)⟩ = true := by
                  rw [evalOneSidedValid_iff, hL1_eq]
                  refine ⟨rfl, hL1_valid, validR_pushRO (n := 3) (validR_decRT (validR_tail hRt_valid)), ?_⟩
                  dsimp only [dfaOkProp]
                  exact ⟨fun _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩,
                    fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                have hRenc : encGuardedHalf specR ((.RZ, 0) :: (.RT, e) :: rest2) =
                    (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT e rest2)))) := by
                  rw [encR_RZ_zero, ← encR_decRT e rest2]; rfl
                set L1b := encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))
                set R2b := encGuardedHalf specR (decRT e rest2)
                have hEpre : (L1b {{4}}> encGuardedHalf specR ((.RZ, 0) :: (.RT, e) :: rest2)) [tm676]⊢^{4}
                    (((0 : Fin 2) >> L1b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R2b)))) := by
                  rw [hRenc]
                  exact tm676_step_add (tm676_step_add (tm676_step_add
                    (tm676_step_E0_right L1b ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R2b))))
                    (tm676_step_C0_right ((0 : Fin 2) >> L1b) ((0 : Fin 2) >> ((1 : Fin 2) >> R2b))))
                    (tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)) ((1 : Fin 2) >> R2b)))
                    (tm676_step_E1_left ((0 : Fin 2) >> L1b) ((1 : Fin 2) >> ((1 : Fin 2) >> R2b)))
                have hRout : encGuardedHalf specR (pushRO 4 (decRT e rest2)) =
                    (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))) := by
                  rw [encR_pushRO]; rfl
                have hEfin : (((0 : Fin 2) >> L1b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R2b)))) [tm676]⊢^{1}
                    evalStackCfg ⟨.lC, pushLO 3 ((.LO, dL) :: Lt), pushRO 4 (decRT e rest2)⟩ := by
                  rw [evalStackCfg, hRout]; exact tm676_step_B0_left L1b ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R2b)))
                refine ⟨hvalid, 8, ?_, ?_, tm676_step_add (tm676_step_add hpre hEpre) hEfin⟩
                · have hhuL := halfUpdate_pushLO 3 ((.LO, dL) :: Lt)
                  obtain ⟨pR, hpR⟩ := halfUpdate_u_RT_pushRO_decRT [(.RO, 2), (.RZ, 0)] [] 3 e rest2
                  have hhuR := hu_ex 7 4 hpR rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
                  intro _; refine Or.inr ⟨rfl, rfl, ?_⟩
                  rw [bitLen_pushLO, bitLen_pushRO]; have hdec := bitLen_decRT e rest2; simp at hdec ⊢; omega
                · intro _
                  dsimp only [modeIsRight]
                  exact gsFinalStepDir_of_prefix (tm676_step_add hpre hEpre)
                    (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
          | succ dR1 =>
              cases dR1 with
              | zero =>
                  simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                  have hvalid : evalOneSidedValid guardSpec ⟨.rD, (.LO, 0) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), Rt2⟩ = true := by
                    rw [evalOneSidedValid_iff, hL1_eq]
                    refine ⟨rfl, validL_cons_LO_LZ0_LO (by omega) hL1_valid, validR_tail hRt_valid, ?_⟩
                    dsimp only [dfaOkProp]
                    exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                  have hRenc : encGuardedHalf specR ((.RZ, 1) :: Rt2) =
                      (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR Rt2) := by
                    rw [encR_RZ]; rfl
                  have hE : (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt)) {{4}}> encGuardedHalf specR ((.RZ, 1) :: Rt2)) [tm676]⊢^{2}
                      evalStackCfg ⟨.rD, (.LO, 0) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), Rt2⟩ := by
                    rw [hRenc, evalStackCfg]
                    have hLout : encGuardedHalf specL ((.LO, 0) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt)) =
                        (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) := by
                      rw [encL_LO_zero, encL_LZ_zero]
                    rw [hLout]
                    exact tm676_step_add
                      (tm676_step_E0_right (encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) ((0 : Fin 2) >> encGuardedHalf specR Rt2))
                      (tm676_step_C0_right ((0 : Fin 2) >> encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))) (encGuardedHalf specR Rt2))
                  refine ⟨hvalid, 5, ?_, fun h => absurd rfl h, tm676_step_add hpre hE⟩
                  have hhuL := hu_ex 0 5 (halfUpdate_cons_pushLO (k := 2) [(.LO, 0), (.LZ, 0)] ((.LO, dL) :: Lt)) rfl rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
                  have hhuR := hu_ex 5 0 (halfUpdate_prefix specR [(.RO, 2), (.RZ, 1)] [] Rt2) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) ?_ (by simp) (by simp)
                  intro _; refine ⟨Or.inr ?_, rfl⟩; simp [bitLen_pushLO]; omega
              | succ dR2 =>
                  cases dR2 with
                  | zero =>
                      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                      have hvalid : evalOneSidedValid guardSpec ⟨.lC, pushLO 3 ((.LO, dL) :: Lt), pushRO 3 Rt2⟩ = true := by
                        rw [evalOneSidedValid_iff, hL1_eq]
                        refine ⟨rfl, hL1_valid, validR_pushRO (n := 2) (validR_tail hRt_valid), ?_⟩
                        dsimp only [dfaOkProp]
                        exact ⟨fun _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩,
                          fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                      have hRenc : encGuardedHalf specR ((.RZ, 2) :: Rt2) =
                          (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR Rt2)) := by
                        rw [encR_RZ]; rfl
                      set L1b := encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))
                      set R2b := encGuardedHalf specR Rt2
                      have hEpre : (L1b {{4}}> encGuardedHalf specR ((.RZ, 2) :: Rt2)) [tm676]⊢^{4}
                          (((0 : Fin 2) >> L1b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))) := by
                        rw [hRenc]
                        exact tm676_step_add (tm676_step_add (tm676_step_add
                          (tm676_step_E0_right L1b ((0 : Fin 2) >> ((0 : Fin 2) >> R2b)))
                          (tm676_step_C0_right ((0 : Fin 2) >> L1b) ((0 : Fin 2) >> R2b)))
                          (tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)) R2b))
                          (tm676_step_E1_left ((0 : Fin 2) >> L1b) ((1 : Fin 2) >> R2b))
                      have hRout : encGuardedHalf specR (pushRO 3 Rt2) =
                          (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R2b)) := by
                        rw [encR_pushRO]; rfl
                      have hEfin : (((0 : Fin 2) >> L1b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))) [tm676]⊢^{1}
                          evalStackCfg ⟨.lC, pushLO 3 ((.LO, dL) :: Lt), pushRO 3 Rt2⟩ := by
                        rw [evalStackCfg, hRout]; exact tm676_step_B0_left L1b ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))
                      refine ⟨hvalid, 8, ?_, ?_, tm676_step_add (tm676_step_add hpre hEpre) hEfin⟩
                      · have hhuL := halfUpdate_pushLO 3 ((.LO, dL) :: Lt)
                        have hhuR := hu_ex 6 3 (halfUpdate_u_pushRO [(.RO, 2), (.RZ, 2)] [] 2 Rt2) rfl rfl
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) (by simp)
                      · intro _
                        dsimp only [modeIsRight]
                        exact gsFinalStepDir_of_prefix (tm676_step_add hpre hEpre)
                          (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
                  | succ d =>
                      simp only [stepRE, Option.some.injEq] at hstep; subst hstep
                      have hvalid : evalOneSidedValid guardSpec ⟨.lC, pushLO 3 ((.LO, dL) :: Lt), (.RO, 2) :: (.RZ, d) :: Rt2⟩ = true := by
                        rw [evalOneSidedValid_iff, hL1_eq]
                        rcases validR_RZ_ge1_next_RT hRt_valid with ⟨e, rest3, rfl⟩
                        refine ⟨rfl, hL1_valid, validR_cons_RO_RZ (validR_cons_RZ_RT (validR_tail hRt_valid)), ?_⟩
                        dsimp only [dfaOkProp]
                        exact ⟨fun _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩,
                          fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                      have hRenc : encGuardedHalf specR ((.RZ, d + 3) :: Rt2) =
                          (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR ((.RZ, d) :: Rt2))) := by
                        rw [encR_RZ, encR_RZ, show d + 3 + 1 = 3 + (d + 1) by omega, list_pow_add, append_assoc_lb]; rfl
                      set L1b := encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))
                      set R2b := encGuardedHalf specR ((.RZ, d) :: Rt2)
                      have hEpre : (L1b {{4}}> encGuardedHalf specR ((.RZ, d + 3) :: Rt2)) [tm676]⊢^{4}
                          (((0 : Fin 2) >> L1b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))) := by
                        rw [hRenc]
                        exact tm676_step_add (tm676_step_add (tm676_step_add
                          (tm676_step_E0_right L1b ((0 : Fin 2) >> ((0 : Fin 2) >> R2b)))
                          (tm676_step_C0_right ((0 : Fin 2) >> L1b) ((0 : Fin 2) >> R2b)))
                          (tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)) R2b))
                          (tm676_step_E1_left ((0 : Fin 2) >> L1b) ((1 : Fin 2) >> R2b))
                      have hRout : encGuardedHalf specR ((.RO, 2) :: (.RZ, d) :: Rt2) =
                          (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R2b)) := by
                        rw [encR_RO]; rfl
                      have hEfin : (((0 : Fin 2) >> L1b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))) [tm676]⊢^{1}
                          evalStackCfg ⟨.lC, pushLO 3 ((.LO, dL) :: Lt), (.RO, 2) :: (.RZ, d) :: Rt2⟩ := by
                        rw [evalStackCfg, hRout]; exact tm676_step_B0_left L1b ((1 : Fin 2) >> ((1 : Fin 2) >> R2b))
                      refine ⟨hvalid, 8, ?_, ?_, tm676_step_add (tm676_step_add hpre hEpre) hEfin⟩
                      · have hhuL := halfUpdate_pushLO 3 ((.LO, dL) :: Lt)
                        have hhuR := hu_ex 6 3 (halfUpdate_peel specR [(.RO, 2)] [(.RO, 2)] .RZ (d + 3) d Rt2 (by decide)) rfl rfl
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
                        refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
                        intro _; refine Or.inr ⟨rfl, rfl, ?_⟩; rw [bitLen_pushLO]; simp; omega
                      · intro _
                        dsimp only [modeIsRight]
                        exact gsFinalStepDir_of_prefix (tm676_step_add hpre hEpre)
                          (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
      | RT =>
          cases dR with
          | zero =>
              simp only [stepRE, Option.some.injEq] at hstep; subst hstep
              have hvalid : evalOneSidedValid guardSpec ⟨.rA, (.LO, 1) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), Rt2⟩ = true := by
                rw [evalOneSidedValid_iff, hL1_eq]
                exact ⟨rfl, validL_cons_LO_LZ0_LO (by omega) hL1_valid, validR_tail hRt_valid, trivial⟩
              have hRenc : encGuardedHalf specR ((.RT, 0) :: Rt2) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR Rt2)) := by
                rw [encR_RT]; rfl
              set L1b := encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))
              set R2b := encGuardedHalf specR Rt2
              have hE : (L1b {{4}}> encGuardedHalf specR ((.RT, 0) :: Rt2)) [tm676]⊢^{3}
                  evalStackCfg ⟨.rA, (.LO, 1) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), Rt2⟩ := by
                rw [hRenc, evalStackCfg]
                have hLout : encGuardedHalf specL ((.LO, 1) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt)) =
                    (1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)) := by
                  rw [encL_LO, encL_LZ_zero]; rfl
                rw [hLout]
                exact tm676_step_add (tm676_step_add
                  (tm676_step_E0_right L1b ((0 : Fin 2) >> ((1 : Fin 2) >> R2b)))
                  (tm676_step_C0_right ((0 : Fin 2) >> L1b) ((1 : Fin 2) >> R2b)))
                  (tm676_step_D1 ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)) R2b)
              refine ⟨hvalid, 6, ?_, fun h => absurd rfl h, tm676_step_add hpre hE⟩
              have hhuL := hu_ex 0 6 (halfUpdate_cons_pushLO (k := 2) [(.LO, 1), (.LZ, 0)] ((.LO, dL) :: Lt)) rfl rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
              have hhuR := hu_ex 6 0 (halfUpdate_prefix specR [(.RO, 2), (.RT, 0)] [] Rt2) rfl rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
              refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) ?_ (by simp) (by simp)
              intro _; refine ⟨Or.inr ?_, rfl⟩; simp [bitLen_pushLO]; omega
          | succ d =>
              simp only [stepRE, Option.some.injEq] at hstep; subst hstep
              have hvalid : evalOneSidedValid guardSpec ⟨.lC, (.LO, 2) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), pushRO 2 (decRT d Rt2)⟩ = true := by
                rw [evalOneSidedValid_iff, hL1_eq]
                have hdecv : validR (decRT d Rt2) := validR_decRT (validR_RT_any (d₂ := d) hRt_valid)
                refine ⟨rfl, validL_cons_LO_LZ0_LO (by omega) hL1_valid, validR_pushRO (n := 1) hdecv, ?_⟩
                dsimp only [dfaOkProp]
                exact ⟨fun _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩,
                  fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
              have hRenc : encGuardedHalf specR ((.RT, d + 1) :: Rt2) =
                  (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT d Rt2)))))) := by
                rw [encR_RT_succ, ← encR_decRT d Rt2]; rfl
              set L1b := encGuardedHalf specL (pushLO 3 ((.LO, dL) :: Lt))
              set R2b := encGuardedHalf specR (decRT d Rt2)
              have hEpre : (L1b {{4}}> encGuardedHalf specR ((.RT, d + 1) :: Rt2)) [tm676]⊢^{4}
                  (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)))) {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> R2b))) := by
                rw [hRenc]
                exact tm676_step_add (tm676_step_add (tm676_step_add
                  (tm676_step_E0_right L1b ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R2b))))))
                  (tm676_step_C0_right ((0 : Fin 2) >> L1b) ((1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R2b))))))
                  (tm676_step_D1 ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)) ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R2b)))))
                  (tm676_step_A0 ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> L1b))) ((0 : Fin 2) >> ((1 : Fin 2) >> R2b)))
              have hLout : encGuardedHalf specL ((.LO, 2) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt)) =
                  (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> L1b))) := by
                rw [encL_LO, encL_LZ_zero]; rfl
              have hRout : encGuardedHalf specR (pushRO 2 (decRT d Rt2)) =
                  (1 : Fin 2) >> ((1 : Fin 2) >> R2b) := by
                rw [encR_pushRO]; rfl
              have hEfin : (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)))) {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> R2b))) [tm676]⊢^{1}
                  evalStackCfg ⟨.lC, (.LO, 2) :: (.LZ, 0) :: pushLO 3 ((.LO, dL) :: Lt), pushRO 2 (decRT d Rt2)⟩ := by
                rw [evalStackCfg, hLout, hRout]
                exact tm676_step_B0 ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> L1b)))) ((1 : Fin 2) >> R2b)
              refine ⟨hvalid, 8, ?_, ?_, tm676_step_add (tm676_step_add hpre hEpre) hEfin⟩
              · have hhuL := hu_ex 0 7 (halfUpdate_cons_pushLO (k := 2) [(.LO, 2), (.LZ, 0)] ((.LO, dL) :: Lt)) rfl rfl rfl
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
                have hhuR : ∃ pR, HalfUpdate specR ((.RO, 2) :: (.RT, d + 1) :: Rt2) (pushRO 2 (decRT d Rt2)) 9 2 pR := by
                  cases d with
                  | zero =>
                      refine ⟨false, ?_⟩
                      exact hu_ex 9 2 (halfUpdate_u_pushRO [(.RO, 2), (.RT, 1)] [] 1 Rt2) rfl rfl
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]) rfl
                  | succ d' =>
                      refine ⟨decide (d' < d' + 2 ∧ 2 ≤ d' + 2), ?_⟩
                      exact hu_ex 9 2 (halfUpdate_peel specR [(.RO, 2)] [(.RO, 1)] .RT (d' + 2) d' Rt2 (by decide)) rfl rfl
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
                obtain ⟨pR, hpR⟩ := hhuR
                refine jblu_mk (by omega) hhuL hpR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
                intro _; refine Or.inr ⟨rfl, rfl, ?_⟩
                rw [bitLen_pushRO]; have hdec := bitLen_decRT d Rt2; simp [bitLen_pushLO] at hdec ⊢; omega
              · intro _
                dsimp only [modeIsRight]
                exact gsFinalStepDir_of_prefix (tm676_step_add hpre hEpre)
                  (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])

-- ============================================================================
-- Section 4: Factored Helper `step_sound_rD_notRO` (`R` not starting with `.RO`)
-- ============================================================================

private lemma step_sound_rD_notRO (dL : ℕ) (Lt : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hdL : dL = 0 ∨ 3 ≤ dL)
    (hL : validL ((.LO, dL) :: Lt)) (hR : validR R)
    (hdfa : dfaOkProp .rD ((.LO, dL) :: Lt) R)
    (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest)
    (s' : GuardedStackState StackMode TokL TokR)
    (hstep : stepStack ⟨.rD, (.LO, dL) :: Lt, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0
        ((.LO, dL) :: Lt) s'.L R s'.R n ∧
      (true ≠ modeIsRight s'.mode →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, R⟩) n
          (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧
      (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, R⟩) [tm676]⊢^{n} (evalStackCfg s') := by
  have hR_not_RO : ¬ (∃ d rest, R = (.RO, d) :: rest) := by
    rintro ⟨d, rest, h⟩; exact hnotRO d rest h
  obtain ⟨Rtail, hRenc, hR111, hRflip, hRnil, hRrz, hRrt⟩ := encR_notRO_zero R hnotRO
  rw [stepStack_rD_notRO _ _ hnotRO] at hstep
  rcases hdL with rfl | hdL3
  · cases Lt with
    | nil =>
        simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
        have hvalid : evalOneSidedValid guardSpec ⟨.lC, [], pushR111Drop0 R⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨rfl, ⟨rfl, rfl⟩, validR_pushR111Drop0 hR hnotRO, ?_⟩
          dsimp only [dfaOkProp]
          exact ⟨fun _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩,
            fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
        have hpre2 : (evalStackCfg ⟨.rD, [(.LO, 0)], R⟩) [tm676]⊢^{2}
            ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail))) := by
          rw [evalStackCfg, encL_LO_zero, encL_nil, hRenc]
          exact tm676_step_add (tm676_step_D0 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) Rtail)
            (tm676_step_E1_left (default : ListBlank (Fin 2)) ((1 : Fin 2) >> Rtail))
        have h3 : ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail))) [tm676]⊢^{1}
            ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail)))) := by
          simpa [zero_cons_default_lb] using tm676_step_B0_left (default : ListBlank (Fin 2)) ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail))
        refine ⟨hvalid, 3, ?_, ?_, ?_⟩
        · have hhuL := hu_ex 1 0 (halfUpdate_prefix specL [(.LO, 0)] [] []) rfl rfl
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl rfl
          obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_pushR111Drop0 R hnotRO
          refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
          intro _; exact Or.inl (by dsimp only; omega)
        · intro _
          dsimp only [modeIsRight]
          exact gsFinalStepDir_of_prefix hpre2 (by simp [gsStepMoveDir, tm676, ListBlank.head_default])
        · change (evalStackCfg ⟨.rD, [(.LO, 0)], R⟩) [tm676]⊢^{3}
            (encGuardedHalf specL [] <{{2}} encGuardedHalf specR (pushR111Drop0 R))
          rw [encL_nil, hR111]; exact tm676_step_add hpre2 h3
    | cons f₂ Lt2 =>
        rcases f₂ with ⟨t₂, d₂⟩
        cases t₂ with
        | LO => exfalso; have hw := hL.1; rw [checkWin_cons_cons] at hw; simp [winOkL] at hw
        | LZ =>
            cases d₂ with
            | zero =>
                simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
                have hvalid : evalOneSidedValid guardSpec ⟨.lC, Lt2, pushR111Drop0 R⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  refine ⟨rfl, validL_tail (validL_tail hL), validR_pushR111Drop0 hR hnotRO, ?_⟩
                  have hw2 := (validL_tail hL).1
                  have hnotLZ : ∀ d rest, Lt2 ≠ (.LZ, d) :: rest := by
                    intro d rest hLt2; subst hLt2; rw [checkWin_cons_cons] at hw2; simp [winOkL] at hw2
                  have hnotLO0 : ∀ rest, Lt2 ≠ (.LO, 0) :: rest := by
                    intro rest hLt2; subst hLt2; rw [checkWin_cons_cons] at hw2; simp [winOkL, tagWordStackCount] at hw2
                  dsimp only [dfaOkProp]
                  exact ⟨fun _ => ⟨fun d rest _ h => hnotLZ d ((.LO, 1) :: rest) h, fun rest h => hnotLO0 ((.LZ, 0) :: (.LO, 2) :: rest) h⟩,
                    fun _ d rest _ h => hnotLZ d ((.LO, 1) :: rest) h, fun _ rest h => hnotLZ 0 ((.LO, 2) :: rest) h⟩
                set L2b := encGuardedHalf specL Lt2
                have hpre2 : (evalStackCfg ⟨.rD, (.LO, 0) :: (.LZ, 0) :: Lt2, R⟩) [tm676]⊢^{2}
                    (((0 : Fin 2) >> L2b) <{{1}} ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail))) := by
                  rw [evalStackCfg, encL_LO_zero, encL_LZ_zero, hRenc]
                  exact tm676_step_add (tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> L2b)) Rtail)
                    (tm676_step_E1_left ((0 : Fin 2) >> L2b) ((1 : Fin 2) >> Rtail))
                refine ⟨hvalid, 3, ?_, ?_, ?_⟩
                · have hhuL := hu_ex 2 0 (halfUpdate_prefix specL [(.LO, 0), (.LZ, 0)] [] Lt2) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl rfl
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_pushR111Drop0 R hnotRO
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
                  intro _; exact Or.inl (by dsimp only; omega)
                · intro _
                  dsimp only [modeIsRight]
                  exact gsFinalStepDir_of_prefix hpre2 (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
                · change (evalStackCfg ⟨.rD, (.LO, 0) :: (.LZ, 0) :: Lt2, R⟩) [tm676]⊢^{3}
                    (encGuardedHalf specL Lt2 <{{2}} encGuardedHalf specR (pushR111Drop0 R))
                  rw [hR111]
                  exact tm676_step_add hpre2 (tm676_step_B0_left L2b ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail)))
            | succ d₂' =>
                simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
                have hvalid : evalOneSidedValid guardSpec ⟨.lE, (.LO, 0) :: (.LZ, d₂' + 1) :: Lt2, flipTop0R R⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  exact ⟨by simp [headOkL, tagWordStackCount], hL, validR_flipTop0R hR hnotRO, hdfa.1 hR_not_RO⟩
                refine ⟨hvalid, 1, ?_, ?_, ?_⟩
                · have hhuL := halfUpdate_refl specL ((.LO, 0) :: (.LZ, d₂' + 1) :: Lt2)
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_flipTop0R R hnotRO
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
                  intro _; exact Or.inr ⟨rfl, rfl, by dsimp only; omega⟩
                · intro _
                  dsimp only [modeIsRight]
                  rw [evalStackCfg, hRenc]
                  exact gsFinalStepDir_of_prefix (k := 0) rfl (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
                · rw [evalStackCfg, evalStackCfg, hRenc, hRflip]
                  exact tm676_step_D0 (encGuardedHalf specL ((.LO, 0) :: (.LZ, d₂' + 1) :: Lt2)) Rtail
        | LW =>
            simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
            have hvalid : evalOneSidedValid guardSpec ⟨.lE, (.LO, 0) :: (.LW, d₂) :: Lt2, flipTop0R R⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨rfl, hL, validR_flipTop0R hR hnotRO, ?_⟩
              dsimp only [dfaOkProp]; exact fun _ h => (by cases h)
            refine ⟨hvalid, 1, ?_, ?_, ?_⟩
            · have hhuL := halfUpdate_refl specL ((.LO, 0) :: (.LW, d₂) :: Lt2)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_flipTop0R R hnotRO
              refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) (by simp [modeIsRight]) (by simp) ?_
              intro _; exact Or.inr ⟨rfl, rfl, by dsimp only; omega⟩
            · intro _
              dsimp only [modeIsRight]
              rw [evalStackCfg, hRenc]
              exact gsFinalStepDir_of_prefix (k := 0) rfl (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
            · rw [evalStackCfg, evalStackCfg, hRenc, hRflip]
              exact tm676_step_D0 (encGuardedHalf specL ((.LO, 0) :: (.LW, d₂) :: Lt2)) Rtail
  · obtain ⟨dL', rfl⟩ : ∃ dL', dL = dL' + 3 := ⟨dL - 3, by omega⟩
    have hLnew_valid : validL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) := by
      cases dL' with
      | zero =>
          have hlo1 : validL ((.LO, 1) :: Lt) := validL_LO_any hL
          constructor
          · simp only [pushLZ]; rw [checkWin_cons_cons, Bool.and_eq_true]
            exact ⟨by simp [winOkL, tagWordStackCount], hlo1.1⟩
          · exact hlo1.2
      | succ r => exact validL_pushLZ_ge2_LO (k := 1) (e := r) (validL_LO_any hL)
    have hLnew_bl : guardedStackBitLen specL ((.LO, dL' + 3) :: Lt) <
        guardedStackBitLen specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) := by
      rw [(bitLen_pushLZ 3 ((.LO, dL' + 1) :: Lt)).2 (by simp)]; simp; omega
    have hpre5 : (evalStackCfg ⟨.rD, (.LO, dL' + 3) :: Lt, R⟩) [tm676]⊢^{5}
        (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) {{1}}> Rtail) := by
      have hLin : encGuardedHalf specL ((.LO, dL' + 3) :: Lt) =
          (1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.LO, dL' + 1) :: Lt)) := by
        rw [encL_LO, encL_LO, show dL' + 3 + 1 = 2 + (dL' + 1 + 1) by omega, list_pow_add, append_assoc_lb]; rfl
      have hLout : encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) =
          (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL ((.LO, dL' + 1) :: Lt))) := by
        rw [encL_pushLZ]; rfl
      set Lsub := encGuardedHalf specL ((.LO, dL' + 1) :: Lt)
      rw [evalStackCfg, hRenc, hLin, hLout]
      exact tm676_step_add (tm676_step_add (tm676_step_add (tm676_step_add
        (tm676_step_D0 ((1 : Fin 2) >> ((1 : Fin 2) >> Lsub)) Rtail)
        (tm676_step_E1_left ((1 : Fin 2) >> Lsub) ((1 : Fin 2) >> Rtail)))
        (tm676_step_B1_left Lsub ((1 : Fin 2) >> ((1 : Fin 2) >> Rtail))))
        (tm676_step_B1 ((0 : Fin 2) >> Lsub) ((1 : Fin 2) >> Rtail)))
        (tm676_step_B1 ((0 : Fin 2) >> ((0 : Fin 2) >> Lsub)) Rtail)
    cases R with
    | nil =>
        simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
        have hvalid : evalOneSidedValid guardSpec ⟨.rB, pushLZ 3 ((.LO, dL' + 1) :: Lt), []⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨?_, hLnew_valid, ⟨rfl, rfl⟩, ?_⟩
          · cases dL' with
            | zero => rfl
            | succ r => exact validL_pushLZ_ge2_LO_headOkL_rB (k := 1) (e := r)
          · dsimp only [dfaOkProp]; intro h; rcases h with ⟨_, _, h⟩; cases h
        refine ⟨hvalid, 5, ?_, fun h => absurd rfl h, ?_⟩
        · obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := halfUpdate_pushLZ3_sub2 dL' Lt
          refine jblu_mk (by omega) hhuL (halfUpdate_refl specR []) (by omega) (by omega) (by simp) ?_ ?_ (by simp)
          · intro _; exact ⟨Or.inr (by dsimp only; omega), rfl⟩
          · intro _; exact Or.inl hLnew_bl
        · change (evalStackCfg ⟨.rD, (.LO, dL' + 3) :: Lt, []⟩) [tm676]⊢^{5}
            (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) {{1}}> encGuardedHalf specR [])
          rw [encR_nil]; simpa [hRnil rfl] using hpre5
    | cons fR Rt =>
        rcases fR with ⟨tR, dR⟩
        cases tR with
        | RO => exact absurd rfl (hnotRO dR Rt)
        | RZ =>
            cases dR with
            | zero =>
                simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
                have hvalid : evalOneSidedValid guardSpec ⟨.rB, pushLZ 3 ((.LO, dL' + 1) :: Lt), Rt⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  refine ⟨?_, hLnew_valid, validR_tail hR, ?_⟩
                  · cases dL' with
                    | zero => rfl
                    | succ r => exact validL_pushLZ_ge2_LO_headOkL_rB (k := 1) (e := r)
                  · dsimp only [dfaOkProp]
                    intro hRO rest
                    cases dL' with
                    | zero =>
                        rcases hRO with ⟨e, restR, rfl⟩
                        exact absurd rfl (hdfa.2 ⟨e, restR, rfl⟩ Lt)
                    | succ r => exact pushLZ_ge2_LO_ne_LZ_LO (k := 1) (e := r) 2 rest
                refine ⟨hvalid, 5, ?_, fun h => absurd rfl h, ?_⟩
                · obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := halfUpdate_pushLZ3_sub2 dL' Lt
                  have hhuR := hu_ex 1 0 (halfUpdate_prefix specR [(.RZ, 0)] [] Rt) rfl rfl
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) ?_ ?_ (by simp)
                  · intro _; exact ⟨Or.inr (by dsimp only; omega), rfl⟩
                  · intro _; exact Or.inl hLnew_bl
                · change (evalStackCfg ⟨.rD, (.LO, dL' + 3) :: Lt, (.RZ, 0) :: Rt⟩) [tm676]⊢^{5}
                    (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) {{1}}> encGuardedHalf specR Rt)
                  simpa [hRrz 0 Rt rfl, decRZ] using hpre5
            | succ dR' =>
                simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
                have hvalid : evalOneSidedValid guardSpec ⟨.lC, pushLZ 3 ((.LO, dL' + 1) :: Lt), drop1Flip0R ((.RZ, dR' + 1) :: Rt)⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  refine ⟨rfl, hLnew_valid, validR_drop1Flip0R_RZ hR, ?_⟩
                  have hdropRO : ∃ e restR, drop1Flip0R ((.RZ, dR' + 1) :: Rt) = (.RO, e) :: restR := by
                    cases dR' with
                    | zero =>
                        cases Rt with
                        | nil => exact ⟨0, [], rfl⟩
                        | cons f2 rest2 => rcases f2 with ⟨t2, e2⟩; cases t2 <;> exact ⟨_, _, rfl⟩
                    | succ d'' => exact ⟨0, (.RZ, d'') :: Rt, rfl⟩
                  dsimp only [dfaOkProp]
                  cases dL' with
                  | zero =>
                      refine ⟨fun _ => ⟨fun d rest hd h => (by cases h; exact hd rfl), fun _ h => (by cases h)⟩,
                        fun hnot => absurd hdropRO hnot,
                        fun hRZ0 => (by rcases hRZ0 with ⟨_, _, h⟩; rcases hdropRO with ⟨_, _, h2⟩; rw [h2] at h; cases h)⟩
                  | succ r =>
                      exact ⟨fun _ => ⟨fun d rest _ => pushLZ_ge2_LO_ne_LZ_LO (k := 1) (e := r) d rest,
                          fun rest => pushLZ_ge2_LO_ne_LO_LZ0_LO2 (k := 1) (e := r) rest⟩,
                        fun _ d rest _ => pushLZ_ge2_LO_ne_LZ_LO (k := 1) (e := r) d rest,
                        fun _ rest => pushLZ_ge2_LO_ne_LZ0_LO2 (k := 1) (e := r) rest⟩
                have hRtail_eq : Rtail = (0 : Fin 2) >> encGuardedHalf specR (decRZ dR' Rt) := by
                  rw [hRrz (dR' + 1) Rt rfl, decRZ, ← encR_decRZ dR' Rt]
                rw [hRtail_eq] at hpre5
                refine ⟨hvalid, 6, ?_, ?_, ?_⟩
                · obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := halfUpdate_pushLZ3_sub2 dL' Lt
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_drop1Flip0R_RZ dR' Rt
                  refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) ?_ (by simp [modeIsRight]) ?_ ?_
                  · intro ⟨⟨_, hnot⟩, _⟩; exact hnot hLnew_bl
                  · intro _; exact Or.inl hLnew_bl
                  · intro _; exact Or.inr ⟨rfl, rfl, by dsimp only; omega⟩
                · intro _
                  dsimp only [modeIsRight]
                  exact gsFinalStepDir_of_prefix hpre5 (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
                · change (evalStackCfg ⟨.rD, (.LO, dL' + 3) :: Lt, (.RZ, dR' + 1) :: Rt⟩) [tm676]⊢^{6}
                    (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) <{{2}} encGuardedHalf specR (drop1Flip0R ((.RZ, dR' + 1) :: Rt)))
                  rw [encR_drop1Flip0R_RZ]
                  exact tm676_step_add hpre5 (tm676_step_B0 (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt))) (encGuardedHalf specR (decRZ dR' Rt)))
        | RT =>
            simp only [stepStack_rD_notRO_rhs, Option.some.injEq] at hstep; subst hstep
            have hvalid : evalOneSidedValid guardSpec ⟨.lC, pushLZ 3 ((.LO, dL' + 1) :: Lt), drop1Flip0R ((.RT, dR) :: Rt)⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨rfl, hLnew_valid, validR_drop1Flip0R_RT hR, ?_⟩
              have hdropRO : ∃ e restR, drop1Flip0R ((.RT, dR) :: Rt) = (.RO, e) :: restR := by
                cases hdec : decRT dR Rt with
                | nil => exact ⟨1, [], by simp [drop1Flip0R, hdec, pushRO]⟩
                | cons f2 rest2 =>
                    rcases f2 with ⟨t2, e2⟩
                    cases t2 with
                    | RO => exact ⟨e2 + 2, rest2, by simp [drop1Flip0R, hdec, pushRO]⟩
                    | RZ => exact ⟨1, (.RZ, e2) :: rest2, by simp [drop1Flip0R, hdec, pushRO]⟩
                    | RT => exact ⟨1, (.RT, e2) :: rest2, by simp [drop1Flip0R, hdec, pushRO]⟩
              dsimp only [dfaOkProp]
              cases dL' with
              | zero =>
                  refine ⟨fun _ => ⟨fun d rest hd h => (by cases h; exact hd rfl), fun _ h => (by cases h)⟩,
                    fun hnot => absurd hdropRO hnot,
                    fun hRZ0 => (by rcases hRZ0 with ⟨_, _, h⟩; rcases hdropRO with ⟨_, _, h2⟩; rw [h2] at h; cases h)⟩
              | succ r =>
                  exact ⟨fun _ => ⟨fun d rest _ => pushLZ_ge2_LO_ne_LZ_LO (k := 1) (e := r) d rest,
                      fun rest => pushLZ_ge2_LO_ne_LO_LZ0_LO2 (k := 1) (e := r) rest⟩,
                    fun _ d rest _ => pushLZ_ge2_LO_ne_LZ_LO (k := 1) (e := r) d rest,
                    fun _ rest => pushLZ_ge2_LO_ne_LZ0_LO2 (k := 1) (e := r) rest⟩
            have hRtail_eq : Rtail = (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dR Rt)) := hRrt dR Rt rfl
            rw [hRtail_eq] at hpre5
            refine ⟨hvalid, 6, ?_, ?_, ?_⟩
            · obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := halfUpdate_pushLZ3_sub2 dL' Lt
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hblR⟩ := halfUpdate_drop1Flip0R_RT dR Rt
              refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) ?_ (by simp [modeIsRight]) ?_ ?_
              · intro ⟨⟨_, hnot⟩, _⟩; exact hnot hLnew_bl
              · intro _; exact Or.inl hLnew_bl
              · intro _; exact Or.inr ⟨rfl, rfl, by dsimp only; omega⟩
            · intro _
              dsimp only [modeIsRight]
              exact gsFinalStepDir_of_prefix hpre5 (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])
            · change (evalStackCfg ⟨.rD, (.LO, dL' + 3) :: Lt, (.RT, dR) :: Rt⟩) [tm676]⊢^{6}
                (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt)) <{{2}} encGuardedHalf specR (drop1Flip0R ((.RT, dR) :: Rt)))
              rw [encR_drop1Flip0R_RT]
              exact tm676_step_add hpre5 (tm676_step_B0 (encGuardedHalf specL (pushLZ 3 ((.LO, dL' + 1) :: Lt))) ((1 : Fin 2) >> encGuardedHalf specR (decRT dR Rt)))

-- ============================================================================
-- Section 5: Main Exported Theorem `step_sound_rD`
-- ============================================================================

theorem step_sound_rD (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hs : evalOneSidedValid guardSpec ⟨.rD, L, R⟩ = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hstep : stepStack ⟨.rD, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight .rD) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .rD) L)
        (gsEffCushionLen specR (modePfxR .rD) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight .rD ≠ modeIsRight s'.mode →
        GSFinalStepDir tm676 (evalStackCfg ⟨.rD, L, R⟩) n
          (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧
      (evalStackCfg ⟨.rD, L, R⟩) [tm676]⊢^{n} (evalStackCfg s') := by
  have hparts := (evalOneSidedValid_iff ⟨.rD, L, R⟩).mp hs
  rcases hparts with ⟨hhL, hL, hR, hdfa⟩
  obtain ⟨dL, Lt, rfl, hdL⟩ := headOkL_rD_decomp hhL
  simp only [modeIsRight, modePfxL, modePfxR, gsEffCushionLen, specL, specR, gsDropTrailingZeros]
  cases R with
  | nil =>
      exact step_sound_rD_notRO dL Lt [] hdL hL hR hdfa (fun _ _ h => nomatch h) s' hstep
  | cons fR Rt =>
      rcases fR with ⟨tR, dR⟩
      cases tR with
      | RZ | RT =>
          exact step_sound_rD_notRO dL Lt ((_, dR) :: Rt) hdL hL hR hdfa (fun _ _ h => by cases h) s' hstep
      | RO =>
          cases dR with
          | zero =>
              simp only [stepStack, Option.some.injEq] at hstep; subst hstep
              have hvalid : evalOneSidedValid guardSpec ⟨.rA, pushLO 1 ((.LO, dL) :: Lt), Rt⟩ = true := by
                rw [evalOneSidedValid_iff]
                exact ⟨by simp [pushLO, headOkL, tagWordStackCount], validL_LO_any hL, validR_tail hR, trivial⟩
              refine ⟨hvalid, 1, ?_, fun h => absurd rfl h, ?_⟩
              · have hhuL := halfUpdate_pushLO 1 ((.LO, dL) :: Lt)
                have hhuR := hu_ex 1 0 (halfUpdate_prefix specR [(.RO, 0)] [] Rt) rfl rfl
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
                refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) ?_ (by simp) (by simp)
                intro _; refine ⟨Or.inr ?_, rfl⟩; rw [bitLen_pushLO]; omega
              · rw [evalStackCfg, evalStackCfg, encR_RO_zero, encL_pushLO]
                simpa [list_pow_one] using tm676_step_D1 (encGuardedHalf specL ((.LO, dL) :: Lt)) (encGuardedHalf specR Rt)
          | succ dR1 =>
              cases dR1 with
              | zero => simp [stepStack] at hstep
              | succ dR2 =>
                  cases dR2 with
                  | zero =>
                      simp only [stepStack] at hstep
                      exact step_sound_rD_RO2 dL Lt Rt hL hR s' hstep
                  | succ d =>
                      simp only [stepStack, Option.some.injEq] at hstep; subst hstep
                      have hL2_eq : pushLO 2 ((.LO, dL) :: Lt) = (.LO, dL + 2) :: Lt := rfl
                      have hvalid : evalOneSidedValid guardSpec ⟨.rB, pushLZ (d + 2) (pushLO 2 ((.LO, dL) :: Lt)), Rt⟩ = true := by
                        rw [evalOneSidedValid_iff, hL2_eq]
                        refine ⟨validL_pushLZ_ge2_LO_headOkL_rB, validL_pushLZ_ge2_LO (validL_LO_any hL),
                          validR_tail hR, ?_⟩
                        dsimp only [dfaOkProp]
                        exact fun _ rest => pushLZ_ge2_LO_ne_LZ_LO 2 rest
                      refine ⟨hvalid, d + 6, ?_, fun h => absurd rfl h, ?_⟩
                      · obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := halfUpdate_pushLZ_ge2_LO_from_LO dL d 2 Lt (by omega)
                        have hhuR := hu_ex (d + 4) 0 (halfUpdate_prefix specR [(.RO, d + 3)] [] Rt) rfl rfl
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl rfl
                        have hblL : guardedStackBitLen specL ((.LO, dL) :: Lt) <
                            guardedStackBitLen specL (pushLZ (d + 2) ((.LO, dL + 2) :: Lt)) := by
                          rw [(bitLen_pushLZ (d + 2) ((.LO, dL + 2) :: Lt)).2 (by simp)]; simp; omega
                        refine jblu_mk (by omega) hhuL hhuR (by omega) (by omega) (by simp) ?_ ?_ (by simp)
                        · intro _; exact ⟨Or.inr (by dsimp only; rw [hL2_eq]; omega), rfl⟩
                        · intro _; exact Or.inl hblL
                      · rw [evalStackCfg, evalStackCfg, encL_pushLZ, encL_pushLO]
                        set Lb := encGuardedHalf specL ((.LO, dL) :: Lt)
                        set Rb := encGuardedHalf specR Rt
                        have hRenc : encGuardedHalf specR ((.RO, d + 3) :: Rt) =
                            (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb))) := by
                          rw [encR_RO, show d + 3 + 1 = 3 + (d + 1) by omega, list_pow_add, append_assoc_lb]; rfl
                        rw [hRenc]
                        have h1 := tm676_step_D1 Lb ((1 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb)))
                        have h2 := tm676_step_A1 ((1 : Fin 2) >> Lb) ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb))
                        have h3 := tm676_step_F1 ((1 : Fin 2) >> ((1 : Fin 2) >> Lb)) ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb)
                        have h4 : (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) {{4}}> ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb)) [tm676]⊢^{1}
                            (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) <{{1}} ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb)) := by
                          simpa [list_pow_succ_left, append_assoc_lb] using
                            tm676_step_E1_right ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) ((([1] : List (Fin 2)) ^ d) +> Rb)
                        have h5 := tm676_step_B1_left ((1 : Fin 2) >> ((1 : Fin 2) >> Lb)) ((([1] : List (Fin 2)) ^ (d + 1)) +> Rb)
                        have h6 := sweep_rB_ones (d + 1) ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) Rb
                        have hcomb := tm676_step_add (tm676_step_add (tm676_step_add (tm676_step_add (tm676_step_add h1 h2) h3) h4) h5) h6
                        have hLout : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) =
                            (([0] : List (Fin 2)) ^ (d + 2)) +> ((([1] : List (Fin 2)) ^ 2) +> Lb) := by
                          rw [show ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> Lb))) =
                              (([0] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ 2) +> Lb) by rfl,
                            ← append_assoc_lb, ← list_pow_add]
                        rw [hLout, show 1 + 1 + 1 + 1 + 1 + (d + 1) = d + 6 by omega] at hcomb
                        exact hcomb

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
