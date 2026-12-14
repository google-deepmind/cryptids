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
# Holdout `797:#676 / 608:#511` — `SolutionPart2` (`part2_sweep_b.lean`)
Disjoint Sweep Shard B importing ONLY `SolutionPart0`:
- `step_sound_lC`: complete `evalOneSidedValid` invariance, `UnifiedJBLU`, `GSFinalStepDir`,
  and `tm676` simulation across all `.lC` branches (`[]`, `LW`, `LO`, `LZ(0)`, `LZ(1)`, `LZ(≥2)`).
  (`step_sound_lE` and `halt_sound_tm676` are exported by `part6_lE_halt_m383pkg.lean` with zero overlap.)
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

-- ============================================================================
-- Section 1: Compact `validL` / `validR` Preservation Helpers
-- ============================================================================
private lemma validL_cons_iff {f : TokL × ℕ} {rest : List (TokL × ℕ)} :
    validL (f :: rest) ↔
      (match rest with
       | [] => tailOkL (f.1, tagWordStackCount f.2) = true
       | [f₂] =>
           winOkL (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2) none = true ∧
           tailOkL (f₂.1, tagWordStackCount f₂.2) = true
       | f₂ :: f₃ :: rest₂ =>
           winOkL (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2)
             (some (f₃.1, tagWordStackCount f₃.2)) = true ∧
           validL (f₂ :: f₃ :: rest₂)) := by
  cases rest with
  | nil => simp [validL, checkWordStackWindows, checkWordStackTail]
  | cons f₂ rest₁ =>
      cases rest₁ with
      | nil => simp [validL, checkWordStackWindows, checkWordStackTail]
      | cons f₃ rest₂ =>
          simp [validL, checkWordStackWindows, checkWordStackTail, Bool.and_eq_true, and_assoc]
private lemma validR_cons_iff {f : TokR × ℕ} {rest : List (TokR × ℕ)} :
    validR (f :: rest) ↔
      (match rest with
       | [] => tailOkR (f.1, tagWordStackCount f.2) = true
       | [f₂] =>
           winOkR (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2) none = true ∧
           tailOkR (f₂.1, tagWordStackCount f₂.2) = true
       | f₂ :: f₃ :: rest₂ =>
           winOkR (f.1, tagWordStackCount f.2) (f₂.1, tagWordStackCount f₂.2)
             (some (f₃.1, tagWordStackCount f₃.2)) = true ∧
           validR (f₂ :: f₃ :: rest₂)) := by
  cases rest with
  | nil => simp [validR, checkWordStackWindows, checkWordStackTail]
  | cons f₂ rest₁ =>
      cases rest₁ with
      | nil => simp [validR, checkWordStackWindows, checkWordStackTail]
      | cons f₃ rest₂ =>
          simp [validR, checkWordStackWindows, checkWordStackTail, Bool.and_eq_true, and_assoc]
private lemma winOkL_nonLZ_eq {t₁ t₁' : TokL} (ht₁ : t₁ ≠ .LZ) (ht₁' : t₁' ≠ .LZ)
    (d₁ d₁' : ℕ) {t₂ : TokL} {d₂ : ℕ} (hneq : t₁' ≠ t₂) (opt₃ : Option (TokL × WordStackCountTag))
    (h : winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt₃ = true) :
    winOkL (t₁', tagWordStackCount d₁') (t₂, tagWordStackCount d₂) opt₃ = true := by
  cases t₁ <;> cases t₁' <;> cases t₂ <;> simp_all [winOkL]
private lemma validL_pushLO_of_ne_LZ (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L)
    (hne : ∀ d rest, L ≠ (.LZ, d) :: rest) :
    validL (pushLO n L) := by
  cases n with
  | zero => exact hv
  | succ n =>
      cases L with
      | nil => simp [pushLO, validL, checkWordStackWindows, checkWordStackTail, tailOkL]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LZ => exact absurd rfl (hne d rest)
          | LW =>
              simp only [pushLO]
              rw [validL_cons_iff]
              cases rest with
              | nil => rw [validL_cons_iff] at hv; exact ⟨by simp [winOkL], hv⟩
              | cons _ _ => exact ⟨by simp [winOkL], hv⟩
          | LO =>
              simp only [pushLO]
              rw [validL_cons_iff] at hv ⊢
              cases rest with
              | nil => simp [tailOkL]
              | cons f₂ rest₁ =>
                  rcases f₂ with ⟨t₂, d₂⟩
                  cases rest₁ with
                  | nil =>
                      have hne2 : TokL.LO ≠ t₂ := by cases t₂ <;> simp [winOkL] at hv ⊢
                      exact ⟨winOkL_nonLZ_eq (t₁ := .LO) (t₁' := .LO) (by decide) (by decide) d (d + n + 1) hne2 none hv.1, hv.2⟩
                  | cons f₃ rest₂ =>
                      have hne2 : TokL.LO ≠ t₂ := by cases t₂ <;> simp [winOkL] at hv ⊢
                      exact ⟨winOkL_nonLZ_eq (t₁ := .LO) (t₁' := .LO) (by decide) (by decide) d (d + n + 1) hne2 _ hv.1, hv.2⟩
private lemma validL_decLW (d : ℕ) {rest : List (TokL × ℕ)} (hv : validL ((.LW, d) :: rest)) :
    validL (decLW d rest) := by
  cases d with
  | zero => exact validL_tail hv
  | succ d =>
      simp only [decLW]
      rw [validL_cons_iff] at hv ⊢
      cases rest with
      | nil => simp [tailOkL]
      | cons f₂ rest₁ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases rest₁ with
          | nil =>
              have hne2 : TokL.LW ≠ t₂ := by cases t₂ <;> simp [winOkL] at hv ⊢
              exact ⟨winOkL_nonLZ_eq (t₁ := .LW) (t₁' := .LW) (by decide) (by decide) (d + 1) d hne2 none hv.1, hv.2⟩
          | cons f₃ rest₂ =>
              have hne2 : TokL.LW ≠ t₂ := by cases t₂ <;> simp [winOkL] at hv ⊢
              exact ⟨winOkL_nonLZ_eq (t₁ := .LW) (t₁' := .LW) (by decide) (by decide) (d + 1) d hne2 _ hv.1, hv.2⟩
private lemma validL_pushLO_decLW (n d : ℕ) {rest : List (TokL × ℕ)} (hv : validL ((.LW, d) :: rest)) :
    validL (pushLO n (decLW d rest)) := by
  cases d with
  | succ d =>
      exact validL_pushLO_of_ne_LZ n (validL_decLW (d + 1) hv) (by intro d' r h; simp [decLW] at h)
  | zero =>
      simp only [decLW]
      cases rest with
      | nil => exact validL_pushLO_of_ne_LZ n (validL_tail hv) (by intro d' r h; cases h)
      | cons f rest₂ =>
          rcases f with ⟨t, e⟩
          cases t with
          | LW => rw [validL_cons_iff] at hv; cases rest₂ <;> simp [winOkL] at hv
          | LO => exact validL_pushLO_of_ne_LZ n (validL_tail hv) (by intro d' r h; cases h)
          | LZ =>
              cases n with
              | zero => exact validL_tail hv
              | succ n =>
                  simp only [pushLO]
                  rw [validL_cons_iff] at hv ⊢
                  cases rest₂ with
                  | nil => simp [tailOkL] at hv
                  | cons f₃ rest₃ =>
                      exact ⟨winOkL_nonLZ_eq (t₁ := .LW) (t₁' := .LO) (t₂ := .LZ) (by decide) (by decide) 0 n (by decide) _ hv.1, hv.2⟩
private lemma validR_change_nonRZ {t : TokR} (ht : t ≠ .RZ) (d d' : ℕ) {rest : List (TokR × ℕ)}
    (hv : validR ((t, d) :: rest)) : validR ((t, d') :: rest) := by
  rw [validR_cons_iff] at hv ⊢
  cases rest with
  | nil => cases t <;> simp_all [tailOkR]
  | cons f₂ rest₁ =>
      rcases f₂ with ⟨t₂, d₂⟩
      cases rest₁ with
      | nil => cases t <;> cases t₂ <;> simp_all [winOkR]
      | cons f₃ rest₂ => exact ⟨by cases t <;> cases t₂ <;> simp_all [winOkR], hv.2⟩
private lemma validR_cons_nonRZ {t : TokR} (ht : t ≠ .RZ) (d : ℕ) {R : List (TokR × ℕ)}
    (hv : validR R) (hne : ∀ e rest, R ≠ (t, e) :: rest) : validR ((t, d) :: R) := by
  cases R with
  | nil => rw [validR_cons_iff]; cases t <;> simp_all [tailOkR]
  | cons f rest =>
      rcases f with ⟨t₂, d₂⟩
      have hne2 : t ≠ t₂ := fun h => by subst h; exact hne d₂ rest rfl
      rw [validR_cons_iff]
      cases rest with
      | nil => rw [validR_cons_iff] at hv; exact ⟨by cases t <;> cases t₂ <;> simp_all [winOkR], hv⟩
      | cons _ _ => exact ⟨by cases t <;> cases t₂ <;> simp_all [winOkR], hv⟩
private lemma validR_pushRO (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R) : validR (pushRO n R) := by
  cases n with
  | zero => exact hv
  | succ n =>
      cases R with
      | nil => exact validR_cons_nonRZ (t := .RO) (by decide) n hv (by intro _ _ h; cases h)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RO => exact validR_change_nonRZ (t := .RO) (by decide) d (d + n + 1) hv
          | RZ | RT => exact validR_cons_nonRZ (t := .RO) (by decide) n hv (by intro _ _ h; cases h)
private lemma validR_pushRT (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R) : validR (pushRT n R) := by
  cases n with
  | zero => exact hv
  | succ n =>
      cases R with
      | nil => exact validR_cons_nonRZ (t := .RT) (by decide) n hv (by intro _ _ h; cases h)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RT => exact validR_change_nonRZ (t := .RT) (by decide) d (d + n + 1) hv
          | RZ | RO => exact validR_cons_nonRZ (t := .RT) (by decide) n hv (by intro _ _ h; cases h)
private lemma validR_decRZ (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.RZ, d) :: rest)) :
    validR (decRZ d rest) := by
  cases d with
  | zero => exact validR_tail hv
  | succ d =>
      simp only [decRZ]; rw [validR_cons_iff] at hv ⊢
      cases rest with
      | nil => simp [tailOkR] at hv
      | cons f₂ rest₁ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases rest₁ with
          | nil => cases t₂ <;> simp [winOkR, tagWordStackCount] at hv ⊢; exact hv
          | cons _ _ => cases t₂ <;> simp [winOkR, tagWordStackCount] at hv ⊢; exact hv
private lemma validR_decRT (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.RT, d) :: rest)) :
    validR (decRT d rest) := by
  cases d with
  | zero => exact validR_tail hv
  | succ d => exact validR_change_nonRZ (t := .RT) (by decide) (d + 1) d hv
private lemma validR_cons_RZ_RT (z d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.RT, d) :: rest)) :
    validR ((.RZ, z) :: (.RT, d) :: rest) := by
  rw [validR_cons_iff]
  cases rest with
  | nil => rw [validR_cons_iff] at hv; exact ⟨by simp [winOkR], hv⟩
  | cons _ _ => exact ⟨by simp [winOkR], hv⟩
private lemma validR_cons_RZ0_RO (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.RO, d) :: rest)) :
    validR ((.RZ, 0) :: (.RO, d) :: rest) := by
  rw [validR_cons_iff]
  cases rest with
  | nil => rw [validR_cons_iff] at hv; exact ⟨by simp [winOkR, tagWordStackCount], hv⟩
  | cons _ _ => exact ⟨by simp [winOkR, tagWordStackCount], hv⟩
private lemma validR_repRTRO1 (k : ℕ) {acc : List (TokR × ℕ)} (hv : validR acc)
    (hne : ∀ e rest, acc ≠ (.RO, e) :: rest) :
    validR (repRTRO1 k acc) ∧ (∀ e rest, repRTRO1 k acc ≠ (.RO, e) :: rest) := by
  induction k with
  | zero => exact ⟨hv, hne⟩
  | succ k ih =>
      have hv1 := validR_cons_nonRZ (t := .RO) (by decide) 1 ih.1 ih.2
      exact ⟨validR_cons_nonRZ (t := .RT) (by decide) 0 hv1 (by intro _ _ h; cases h),
        by intro _ _ h; cases h⟩
private lemma validR_pushR00111Rep_succ (k : ℕ) {R : List (TokR × ℕ)} (hv : validR R) :
    validR (pushR00111Rep (k + 1) R) ∧ ∃ d rest, pushR00111Rep (k + 1) R = (.RT, d) :: rest := by
  have hvRT : validR ((.RT, 0) :: pushRO 2 R) :=
    validR_cons_nonRZ (t := .RT) (by decide) 0 (validR_pushRO 2 hv)
      (by cases R with | nil => intro _ _ h; cases h | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> (intro _ _ h; cases h))
  have hrep := validR_repRTRO1 k hvRT (by intro _ _ h; cases h)
  refine ⟨hrep.1, ?_⟩
  cases k with
  | zero => exact ⟨0, pushRO 2 R, rfl⟩
  | succ k => exact ⟨0, (.RO, 1) :: repRTRO1 k ((.RT, 0) :: pushRO 2 R), rfl⟩
private def midRO (e : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match e with | 0 => pushRT 1 rest | r + 1 => (.RT, 0) :: (.RO, r) :: rest
private lemma pushRZ_RO_add2 (n d : ℕ) (rest : List (TokR × ℕ)) :
    pushRZ (n + 2) ((.RO, d) :: rest) = match n with | 0 => midRO d rest | z + 1 => (.RZ, z) :: midRO d rest := by
  cases d <;> cases n <;> rfl
private lemma pushRZ_RZ_RO (n d e : ℕ) (rest : List (TokR × ℕ)) :
    pushRZ (n + 1) ((.RZ, d) :: (.RO, e) :: rest) =
      match d + n with | 0 => midRO e rest | z + 1 => (.RZ, z) :: midRO e rest := by
  simp only [pushRZ]; cases e <;> rfl
private lemma validR_midRO (e : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.RO, e) :: rest)) :
    validR (midRO e rest) ∧ ∃ a rs, midRO e rest = (.RT, a) :: rs := by
  cases e with
  | zero =>
      refine ⟨validR_pushRT 1 (validR_tail hv), ?_⟩
      cases rest with
      | nil => exact ⟨0, [], rfl⟩
      | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, _, rfl⟩
  | succ r =>
      have hvr := validR_change_nonRZ (t := .RO) (by decide) (r + 1) r hv
      exact ⟨validR_cons_nonRZ (t := .RT) (by decide) 0 hvr (by intro _ _ h; cases h),
        0, (.RO, r) :: rest, rfl⟩
private lemma validR_pushRZ (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R) : validR (pushRZ n R) := by
  cases n with
  | zero => exact hv
  | succ n =>
      cases R with
      | nil => simp [pushRZ, validR, checkWordStackWindows, checkWordStackTail]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RT => exact validR_cons_RZ_RT n d hv
          | RO =>
              cases n with
              | zero => exact validR_cons_RZ0_RO d hv
              | succ n' =>
                  rw [pushRZ_RO_add2]
                  obtain ⟨hvm, a, rs, hmeq⟩ := validR_midRO d hv
                  cases n' with
                  | zero => exact hvm
                  | succ z => rw [hmeq] at hvm ⊢; exact validR_cons_RZ_RT z a hvm
          | RZ =>
              cases rest with
              | nil => rw [validR_cons_iff] at hv; simp [tailOkR] at hv
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, e⟩
                  cases t₂ with
                  | RZ => rw [validR_cons_iff] at hv; cases rest₂ <;> simp [winOkR] at hv
                  | RT => exact validR_cons_RZ_RT (d + n + 1) e (validR_tail hv)
                  | RO =>
                      rw [pushRZ_RZ_RO]
                      obtain ⟨hvm, a, rs, hmeq⟩ := validR_midRO e (validR_tail hv)
                      cases d + n with
                      | zero => exact hvm
                      | succ z => rw [hmeq] at hvm ⊢; exact validR_cons_RZ_RT z a hvm
private lemma validR_pushR111Drop0 {R : List (TokR × ℕ)} (hv : validR R) : validR (pushR111Drop0 R) := by
  cases R with
  | nil => exact validR_cons_nonRZ (t := .RO) (by decide) 2 hv (by intro _ _ h; cases h)
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact hv
      | RZ =>
          cases d with
          | zero => exact validR_pushRO 3 (validR_tail hv)
          | succ d => exact validR_cons_nonRZ (t := .RO) (by decide) 2 (validR_decRZ (d + 1) hv) (by intro _ _ h; cases h)
      | RT =>
          have hv1 := validR_pushRO 1 (validR_decRT d hv)
          have hhead : ∃ e rs, pushRO 1 (decRT d rest) = (.RO, e) :: rs := by
            cases decRT d rest with
            | nil => exact ⟨0, [], rfl⟩
            | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, _, rfl⟩
          rcases hhead with ⟨e, rs, heq⟩
          simp only [pushR111Drop0]; rw [heq] at hv1 ⊢
          exact validR_cons_nonRZ (t := .RO) (by decide) 2 (validR_cons_RZ0_RO e hv1) (by intro _ _ h; cases h)
private lemma midRO_head_RT (e : ℕ) (rest : List (TokR × ℕ)) :
    ∃ a rs, midRO e rest = (.RT, a) :: rs := by
  cases e with
  | succ r => exact ⟨0, (.RO, r) :: rest, rfl⟩
  | zero =>
      cases rest with
      | nil => exact ⟨0, [], rfl⟩
      | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, _, rfl⟩
private lemma pushRZ_head_not_RO (n : ℕ) (hn : 1 ≤ n) (R : List (TokR × ℕ)) :
    ∀ e rest, pushRZ n R ≠ (.RO, e) :: rest := by
  cases n with
  | zero => omega
  | succ n =>
      cases R with
      | nil => intro _ _ h; simp [pushRZ] at h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RT => intro _ _ h; simp [pushRZ] at h
          | RO =>
              cases n with
              | zero => intro _ _ h; simp [pushRZ] at h
              | succ n' =>
                  rw [pushRZ_RO_add2]; obtain ⟨a, rs, hmeq⟩ := midRO_head_RT d rest
                  cases n' <;> (intro _ _ h; rw [hmeq] at h; cases h)
          | RZ =>
              cases rest with
              | nil => intro _ _ h; simp [pushRZ] at h
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, e₂⟩
                  cases t₂ with
                  | RZ | RT => intro _ _ h; simp [pushRZ] at h
                  | RO =>
                      rw [pushRZ_RZ_RO]; obtain ⟨a, rs, hmeq⟩ := midRO_head_RT e₂ rest₂
                      cases d + n <;> (intro _ _ h; rw [hmeq] at h; cases h)
private lemma pushR111Drop0_head_RO {R : List (TokR × ℕ)} (hne : ∀ e rest, R ≠ (.RO, e) :: rest) :
    ∃ e rest, pushR111Drop0 R = (.RO, e) :: rest := by
  cases R with
  | nil => exact ⟨2, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hne d rest)
      | RT => exact ⟨2, (.RZ, 0) :: pushRO 1 (decRT d rest), rfl⟩
      | RZ =>
          cases d with
          | succ d => exact ⟨2, (.RZ, d) :: rest, rfl⟩
          | zero =>
              cases rest with
              | nil => exact ⟨2, [], rfl⟩
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, _, rfl⟩
private lemma bitLen_pushR111Drop0 {R : List (TokR × ℕ)} (hne : ∀ e rest, R ≠ (.RO, e) :: rest) :
    (R = [] → guardedStackBitLen specR (pushR111Drop0 R) = 3) ∧
    (R ≠ [] → guardedStackBitLen specR (pushR111Drop0 R) = guardedStackBitLen specR R + 2) := by
  cases R with
  | nil => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | cons f rest =>
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hne d rest)
      | RZ => cases d <;> simp [pushR111Drop0, bitLen_pushRO] <;> omega
      | RT =>
          have hd := bitLen_decRT d rest
          simp only [pushR111Drop0, gStackBitLen_cons, bitLen_pushRO, frameBitLenR_RO, frameBitLenR_RZ, frameBitLenR_RT] at hd ⊢
          omega

-- ============================================================================
-- Section 2: Compact `HalfUpdate` Combinators
-- ============================================================================
private lemma halfUpdate_prepend_src {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (u₀ : List (Tok × ℕ)) {xs ys : List (Tok × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : HalfUpdate spec xs ys rd wr peel) :
    HalfUpdate spec (u₀ ++ xs) ys (guardedStackBitLen spec u₀ + rd) wr peel := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hs, hrd, hwr, hp⟩
  · exact Or.inl ⟨u₀ ++ u, v, rest, by rw [h1, List.append_assoc], h2,
      by rw [gStackBitLen_append, hrd], hwr, hp⟩
  · exact Or.inr ⟨u₀ ++ u, v, t, d, d', rest, by rw [h1, List.append_assoc], h2, hs,
      by rw [gStackBitLen_append, hrd, Nat.add_assoc], hwr, hp⟩
private lemma halfUpdate_prepend_dst {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (v₀ : List (Tok × ℕ)) {xs ys : List (Tok × ℕ)} {rd wr : ℕ} {peel : Bool}
    (h : HalfUpdate spec xs ys rd wr peel) :
    HalfUpdate spec xs (v₀ ++ ys) rd (guardedStackBitLen spec v₀ + wr) peel := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hs, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, v₀ ++ v, rest, h1, by rw [h2, List.append_assoc],
      hrd, by rw [gStackBitLen_append, hwr], hp⟩
  · exact Or.inr ⟨u, v₀ ++ v, t, d, d', rest, h1, by rw [h2, List.append_assoc], hs,
      hrd, by rw [gStackBitLen_append, hwr, Nat.add_assoc], hp⟩
private lemma halfUpdate_pushRT1 (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushRT 1 R) 0 3 false := by
  cases R with
  | nil => simpa [pushRT] using halfUpdate_prefix specR [] [(.RT, 0)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RT =>
          have h := halfUpdate_peel specR [] [] .RT d (d + 1) rest (by decide)
          have hp : decide (d + 1 < d ∧ 2 ≤ d) = false := by simp
          rw [hp] at h
          simpa [pushRT, specR, show d - (d + 1) = 0 by omega, show d + 1 - d = 1 by omega] using h
      | RZ => simpa [pushRT] using halfUpdate_prefix specR [] [(.RT, 0)] ((.RZ, d) :: rest)
      | RO => simpa [pushRT] using halfUpdate_prefix specR [] [(.RT, 0)] ((.RO, d) :: rest)
private lemma halfUpdate_midRO (e : ℕ) (rest : List (TokR × ℕ)) :
    ∃ peel, HalfUpdate specR ((.RO, e) :: rest) (midRO e rest) 1 3 peel := by
  cases e with
  | zero =>
      exact ⟨false, by simpa [midRO] using halfUpdate_prepend_src specR [(.RO, 0)] (halfUpdate_pushRT1 rest)⟩
  | succ r =>
      have h := halfUpdate_peel specR [] [(.RT, 0)] .RO (r + 1) r rest (by decide)
      simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenR_RT, Nat.zero_add] at h
      simp only [specR, List.length_cons, List.length_nil, Nat.mul_one,
        show r + 1 - r = 1 by omega, show r - (r + 1) = 0 by omega] at h
      exact ⟨_, h⟩
private lemma halfUpdate_pushRZ_succ (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R) :
    ∃ rd wr peel, HalfUpdate specR R (pushRZ (n + 1) R) rd wr peel ∧
      rd ≤ 2 ∧ wr ≤ n + 3 ∧
      (peel = true → guardedStackBitLen specR R < guardedStackBitLen specR (pushRZ (n + 1) R)) := by
  cases R with
  | nil => exact ⟨0, 0, false, halfUpdate_refl specR [], by omega, by omega, by simp⟩
  | cons f rest =>
      have hbl : guardedStackBitLen specR (f :: rest) < guardedStackBitLen specR (pushRZ (n + 1) (f :: rest)) := by
        rw [(bitLen_pushRZ (n + 1) _).2 (by simp)]; omega
      rcases f with ⟨t, d⟩
      cases t with
      | RT =>
          exact ⟨0, n + 1, false, by simpa [pushRZ] using halfUpdate_prefix specR [] [(.RZ, n)] ((.RT, d) :: rest),
            by omega, by omega, by simp⟩
      | RO =>
          cases n with
          | zero =>
              exact ⟨0, 1, false, by simpa [pushRZ] using halfUpdate_prefix specR [] [(.RZ, 0)] ((.RO, d) :: rest),
                by omega, by omega, by simp⟩
          | succ n' =>
              rw [pushRZ_RO_add2]
              obtain ⟨peel, hm⟩ := halfUpdate_midRO d rest
              cases n' with
              | zero => exact ⟨1, 3, peel, hm, by omega, by omega, fun _ => hbl⟩
              | succ z =>
                  have hm' := halfUpdate_prepend_dst specR [(.RZ, z)] hm
                  simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RZ,
                    show z + 1 + 0 + 3 = z + 4 by omega] at hm'
                  exact ⟨1, z + 4, peel, hm', by omega, by omega, fun _ => hbl⟩
      | RZ =>
          cases rest with
          | nil => rw [validR_cons_iff] at hv; simp [tailOkR] at hv
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, e⟩
              cases t₂ with
              | RZ => rw [validR_cons_iff] at hv; cases rest₂ <;> simp [winOkR] at hv
              | RT =>
                  have h := halfUpdate_peel specR [] [] .RZ d (d + n + 1) ((.RT, e) :: rest₂) (by decide)
                  have hp : decide (d + n + 1 < d ∧ 2 ≤ d) = false := by simp; omega
                  rw [hp] at h
                  exact ⟨0, n + 1, false,
                    (by simpa [pushRZ, specR, show d - (d + n + 1) = 0 by omega, show d + n + 1 - d = n + 1 by omega] using h),
                    by omega, by omega, by simp⟩
              | RO =>
                  have hd0 : d = 0 := by
                    rw [validR_cons_iff] at hv
                    have hw : (tagWordStackCount d).1.val = 0 := by
                      cases rest₂ <;> simpa [winOkR, beq_iff_eq] using hv.1
                    simp only [tagWordStackCount] at hw; omega
                  subst hd0
                  rw [pushRZ_RZ_RO, Nat.zero_add] at hbl ⊢
                  obtain ⟨peel, hm0⟩ := halfUpdate_midRO e rest₂
                  have hm := halfUpdate_prepend_src specR [(.RZ, 0)] hm0
                  simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RZ] at hm
                  cases n with
                  | zero => exact ⟨2, 3, peel, hm, by omega, by omega, fun _ => hbl⟩
                  | succ z =>
                      have hm' := halfUpdate_prepend_dst specR [(.RZ, z)] hm
                      simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RZ,
                        show z + 1 + 0 + 3 = z + 4 by omega] at hm'
                      exact ⟨2, z + 4, peel, hm', by omega, by omega, fun _ => hbl⟩
private lemma halfUpdate_pushR111Drop0 {R : List (TokR × ℕ)} (hne : ∀ e rest, R ≠ (.RO, e) :: rest) :
    ∃ rd wr peel, HalfUpdate specR R (pushR111Drop0 R) rd wr peel ∧
      rd ≤ 3 ∧ wr ≤ 5 ∧
      (peel = true → guardedStackBitLen specR R < guardedStackBitLen specR (pushR111Drop0 R)) := by
  cases R with
  | nil =>
      exact ⟨0, 3, false, by simpa [pushR111Drop0] using halfUpdate_prefix specR [] [(.RO, 2)] [],
        by omega, by omega, by simp⟩
  | cons f rest =>
      have hbl : guardedStackBitLen specR (f :: rest) < guardedStackBitLen specR (pushR111Drop0 (f :: rest)) := by
        rw [(bitLen_pushR111Drop0 hne).2 (by simp)]; omega
      rcases f with ⟨t, d⟩
      cases t with
      | RO => exact absurd rfl (hne d rest)
      | RZ =>
          cases d with
          | zero =>
              have h := halfUpdate_prepend_src specR [(.RZ, 0)] (halfUpdate_pushRO 3 rest)
              exact ⟨1, 3, false, by simpa [pushR111Drop0] using h, by omega, by omega, by simp⟩
          | succ d =>
              have h := halfUpdate_peel specR [] [(.RO, 2)] .RZ (d + 1) d rest (by decide)
              simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenR_RO, Nat.zero_add] at h
              simp only [specR, List.length_cons, List.length_nil, Nat.mul_one,
                show d + 1 - d = 1 by omega, show d - (d + 1) = 0 by omega] at h
              exact ⟨1, 3, _, h, by omega, by omega, fun _ => hbl⟩
      | RT =>
          cases d with
          | zero =>
              have h := halfUpdate_prepend_src specR [(.RT, 0)]
                (halfUpdate_prepend_dst specR [(.RO, 2), (.RZ, 0)] (halfUpdate_pushRO 1 rest))
              exact ⟨3, 5, false, (by simpa [pushR111Drop0, decRT] using h), by omega, by omega, by simp⟩
          | succ d =>
              have h := halfUpdate_peel specR [] [(.RO, 2), (.RZ, 0), (.RO, 0)] .RT (d + 1) d rest (by decide)
              simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenR_RO, frameBitLenR_RZ, Nat.zero_add] at h
              simp only [specR, List.length_cons, List.length_nil, Nat.mul_one,
                show d + 1 - d = 1 by omega, show d - (d + 1) = 0 by omega] at h
              exact ⟨3, 5, _, (by simp only [pushR111Drop0, decRT, pushRO]; exact h), by omega, by omega, fun _ => hbl⟩
private lemma halfUpdate_pushR111Drop0_midRO (e : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdate specR ((.RO, e) :: rest) (pushR111Drop0 (midRO e rest)) rd wr false ∧ rd ≤ 1 ∧ wr ≤ 5 := by
  cases e with
  | zero =>
      cases rest with
      | nil =>
          exact ⟨1, 5, (by simpa [midRO, pushRT, pushR111Drop0, decRT, pushRO] using
            halfUpdate_prefix specR [(.RO, 0)] [(.RO, 2), (.RZ, 0), (.RO, 0)] []), by omega, by omega⟩
      | cons g rs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | RT =>
              have h := halfUpdate_prefix specR [(.RO, 0)] [(.RO, 2), (.RZ, 0), (.RO, 0)] ((.RT, dg) :: rs)
              exact ⟨1, 5, (by simpa [midRO, pushRT, pushR111Drop0, decRT, pushRO] using h), by omega, by omega⟩
          | RZ =>
              have h := halfUpdate_prefix specR [(.RO, 0)] [(.RO, 2), (.RZ, 0), (.RO, 0)] ((.RZ, dg) :: rs)
              exact ⟨1, 5, (by simpa [midRO, pushRT, pushR111Drop0, decRT, pushRO] using h), by omega, by omega⟩
          | RO =>
              have h := halfUpdate_prepend_src specR [(.RO, 0)]
                (halfUpdate_prepend_dst specR [(.RO, 2), (.RZ, 0)] (halfUpdate_pushRO 1 ((.RO, dg) :: rs)))
              exact ⟨1, 5, (by simpa [midRO, pushRT, pushR111Drop0, decRT, pushRO] using h), by omega, by omega⟩
  | succ r =>
      have h := halfUpdate_prefix specR [] [(.RO, 2), (.RZ, 0)] ((.RO, r + 1) :: rest)
      exact ⟨0, 4, (by simpa [midRO, pushR111Drop0, decRT, pushRO] using h), by omega, by omega⟩
private lemma halfUpdate_pushR111Drop0_pushRZ_succ (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R) :
    ∃ rd wr peel, HalfUpdate specR R (pushR111Drop0 (pushRZ (n + 1) R)) rd wr peel ∧
      rd ≤ 2 ∧ wr ≤ n + 5 ∧
      (peel = true → guardedStackBitLen specR R < guardedStackBitLen specR (pushR111Drop0 (pushRZ (n + 1) R))) := by
  have hbl : guardedStackBitLen specR R < guardedStackBitLen specR (pushR111Drop0 (pushRZ (n + 1) R)) := by
    have hne := pushRZ_head_not_RO (n + 1) (by omega) R
    cases R with
    | nil => simp [pushRZ, pushR111Drop0]
    | cons f rest =>
        have h1 := (bitLen_pushRZ (n + 1) (f :: rest)).2 (by simp)
        have hne2 : pushRZ (n + 1) (f :: rest) ≠ [] := by intro h; rw [h] at h1; simp at h1
        have h2 := (bitLen_pushR111Drop0 hne).2 hne2
        omega
  cases R with
  | nil =>
      exact ⟨0, 3, false, by simpa [pushRZ, pushR111Drop0] using halfUpdate_prefix specR [] [(.RO, 2)] [],
        by omega, by omega, by simp⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RT =>
          cases n with
          | zero =>
              have h := halfUpdate_prefix specR [] [(.RO, 2)] ((.RT, d) :: rest)
              exact ⟨0, 3, false, (by simpa [pushRZ, pushR111Drop0, pushRO] using h), by omega, by omega, by simp⟩
          | succ n' =>
              have h := halfUpdate_prefix specR [] [(.RO, 2), (.RZ, n')] ((.RT, d) :: rest)
              exact ⟨0, n' + 4, false,
                (by simpa [pushRZ, pushR111Drop0, show 3 + (n' + 1) = n' + 4 by omega] using h),
                by omega, by omega, by simp⟩
      | RO =>
          cases n with
          | zero =>
              have h := halfUpdate_pushRO 3 ((.RO, d) :: rest)
              exact ⟨0, 3, false, (by simpa [pushRZ, pushR111Drop0] using h), by omega, by omega, by simp⟩
          | succ n' =>
              rw [pushRZ_RO_add2] at hbl ⊢
              cases n' with
              | zero =>
                  obtain ⟨rd, wr, h, hrd, hwr⟩ := halfUpdate_pushR111Drop0_midRO d rest
                  exact ⟨rd, wr, false, h, by omega, by omega, by simp⟩
              | succ z =>
                  obtain ⟨peel, hm⟩ := halfUpdate_midRO d rest
                  obtain ⟨_, a, rs, hmeq⟩ := validR_midRO d hv
                  cases z with
                  | zero =>
                      have hm' := halfUpdate_prepend_dst specR [(.RO, 2)] hm
                      have hpush : pushR111Drop0 ((.RZ, 0) :: midRO d rest) = (.RO, 2) :: midRO d rest := by
                        simp only [pushR111Drop0]; rw [hmeq]; rfl
                      simp only [List.singleton_append, gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RO] at hm'
                      rw [← hpush] at hm'
                      exact ⟨1, 6, peel, hm', by omega, by omega, fun _ => hbl⟩
                  | succ z' =>
                      have hm' := halfUpdate_prepend_dst specR [(.RO, 2), (.RZ, z')] hm
                      simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RO, frameBitLenR_RZ,
                        show 3 + (z' + 1 + 0) + 3 = z' + 7 by omega] at hm'
                      exact ⟨1, z' + 7, peel, hm', by omega, by omega, fun _ => hbl⟩
      | RZ =>
          cases rest with
          | nil => rw [validR_cons_iff] at hv; simp [tailOkR] at hv
          | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, e⟩
              cases t₂ with
              | RZ => rw [validR_cons_iff] at hv; cases rest₂ <;> simp [winOkR] at hv
              | RT =>
                  have h := halfUpdate_peel specR [] [(.RO, 2)] .RZ d (d + n) ((.RT, e) :: rest₂) (by decide)
                  have hp : decide (d + n < d ∧ 2 ≤ d) = false := by simp
                  rw [hp] at h
                  simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenR_RO, Nat.zero_add] at h
                  simp only [specR, List.length_cons, List.length_nil, Nat.mul_one,
                    show d - (d + n) = 0 by omega, show d + n - d = n by omega] at h
                  rw [show 0 * (0 + 1) = 0 by omega, show 2 + 1 + 0 + n * (0 + 1) = n + 3 by omega] at h
                  simp only [List.singleton_append] at h
                  exact ⟨0, n + 3, false, (by simp only [pushRZ, pushR111Drop0]; exact h), by omega, by omega, by simp⟩
              | RO =>
                  have hd0 : d = 0 := by
                    rw [validR_cons_iff] at hv
                    have hw : (tagWordStackCount d).1.val = 0 := by
                      cases rest₂ <;> simpa [winOkR, beq_iff_eq] using hv.1
                    simp only [tagWordStackCount] at hw; omega
                  subst hd0
                  rw [pushRZ_RZ_RO, Nat.zero_add] at hbl ⊢
                  cases n with
                  | zero =>
                      obtain ⟨rd, wr, h0, hrd, hwr⟩ := halfUpdate_pushR111Drop0_midRO e rest₂
                      have h := halfUpdate_prepend_src specR [(.RZ, 0)] h0
                      simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RZ] at h
                      exact ⟨1 + rd, wr, false, h, by omega, by omega, by simp⟩
                  | succ z =>
                      obtain ⟨peel, hm0⟩ := halfUpdate_midRO e rest₂
                      obtain ⟨_, a, rs, hmeq⟩ := validR_midRO e (validR_tail hv)
                      have hm := halfUpdate_prepend_src specR [(.RZ, 0)] hm0
                      simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RZ] at hm
                      cases z with
                      | zero =>
                          have hm' := halfUpdate_prepend_dst specR [(.RO, 2)] hm
                          have hpush : pushR111Drop0 ((.RZ, 0) :: midRO e rest₂) = (.RO, 2) :: midRO e rest₂ := by
                            simp only [pushR111Drop0]; rw [hmeq]; rfl
                          simp only [List.singleton_append, gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RO] at hm'
                          rw [← hpush] at hm'
                          exact ⟨2, 6, peel, hm', by omega, by omega, fun _ => hbl⟩
                      | succ z' =>
                          have hm' := halfUpdate_prepend_dst specR [(.RO, 2), (.RZ, z')] hm
                          simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RO, frameBitLenR_RZ,
                            show 3 + (z' + 1 + 0) + 3 = z' + 7 by omega] at hm'
                          exact ⟨2, z' + 7, peel, hm', by omega, by omega, fun _ => hbl⟩

-- ============================================================================
-- Section 3: `step_sound_lC` (All `.lC` Branches: `[]`, `LW`, `LO`, `LZ`)
-- ============================================================================
private lemma lC_LZ0_to_rD_props {Lt : List (TokL × ℕ)} (hv : validL ((.LZ, 0) :: Lt)) :
    validL (pushLO 1 Lt) ∧
    headOkL .rD (((pushLO 1 Lt).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
    (∀ rest, pushLO 1 Lt ≠ (.LO, 0) :: (.LZ, 1) :: (.LO, 1) :: rest) ∧
    (∀ rest, pushLO 1 Lt = (.LO, 3) :: rest → Lt = (.LO, 2) :: rest) := by
  cases Lt with
  | nil => rw [validL_cons_iff] at hv; simp [tailOkL] at hv
  | cons g rs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | LZ => rw [validL_cons_iff] at hv; cases rs <;> simp [winOkL] at hv
      | LW =>
          exact ⟨validL_pushLO_of_ne_LZ 1 (validL_tail hv) (by intro _ _ h; cases h),
            by simp [pushLO, headOkL, tagWordStackCount],
            by intro _ h; simp [pushLO] at h,
            by intro _ h; simp [pushLO] at h⟩
      | LO =>
          have hdg : 2 ≤ dg := by
            rw [validL_cons_iff] at hv
            have hw : winOkL (.LZ, tagWordStackCount 0) (.LO, tagWordStackCount dg)
                (match rs with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
              cases rs with | nil => exact hv.1 | cons _ _ => exact hv.1
            simp only [winOkL, tagWordStackCount] at hw
            by_cases h0 : min dg 4 = 0
            · simp [h0] at hw
            · simp [h0] at hw; omega
          refine ⟨validL_pushLO_of_ne_LZ 1 (validL_tail hv) (by intro _ _ h; cases h), ?_,
            by intro _ h; simp [pushLO] at h, ?_⟩
          · simp only [pushLO, List.take_succ_cons, List.map_cons, headOkL, tagWordStackCount]
            have : 3 ≤ min (dg + 0 + 1) 4 := by omega
            simp [this]
          · intro rest h
            simp only [pushLO, List.cons.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨_, hd⟩, hr⟩ := h; subst hr
            have : dg = 2 := by omega
            subst this; rfl

theorem step_sound_lC (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec ⟨.lC, L, R⟩ = true)
    (hs : stepStack ⟨.lC, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .lC) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .lC) L)
        (gsEffCushionLen specR (modePfxR .lC) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight .lC = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.lC, L, R⟩) n Dir.left) ∧
      (modeIsRight .lC = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm676 (evalStackCfg ⟨.lC, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.lC, L, R⟩) [tm676]⊢^{n} evalStackCfg s') := by
  rw [evalOneSidedValid_iff] at hv
  rcases hv with ⟨_, hvL, hvR, hdfaRO, hdfaNotRO, hdfaRZ0RO⟩
  have h4steps_00 : ∀ l r : ListBlank (Fin 2),
      (((0 : Fin 2) >> ((0 : Fin 2) >> l)) <{{2}} ((0 : Fin 2) >> r)) [tm676]⊢^{4}
        (l <{{2}} ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> r)))) := by
    intro l r
    exact tm676_step_add (tm676_step_add (tm676_step_add
      (tm676_step_C0_left ((0 : Fin 2) >> l) ((0 : Fin 2) >> r))
      (tm676_step_D0 ((1 : Fin 2) >> ((0 : Fin 2) >> l)) r))
      (tm676_step_E1_left ((0 : Fin 2) >> l) ((1 : Fin 2) >> r)))
      (tm676_step_B0_left l ((1 : Fin 2) >> ((1 : Fin 2) >> r)))
  have hdfa_lC_after_LZ1 : ∀ {Lt : List (TokL × ℕ)} {R' : List (TokR × ℕ)},
      validL ((.LZ, 1) :: Lt) → (∃ e rs, R' = (.RO, e) :: rs) → dfaOkProp .lC Lt R' := by
    intro Lt R' hvZ1 ⟨e, rs, hR'eq⟩
    refine ⟨fun _ => ⟨?_, ?_⟩, fun hn => absurd ⟨e, rs, hR'eq⟩ hn, fun ⟨_, _, h'⟩ => by rw [hR'eq] at h'; cases h'⟩
    · intro d' rest _ heq; rw [heq, validL_cons_iff] at hvZ1; cases rest <;> simp [winOkL] at hvZ1
    · intro rest heq; rw [heq, validL_cons_iff] at hvZ1; simp [winOkL, tagWordStackCount] at hvZ1
  cases L with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hval' : evalOneSidedValid guardSpec ⟨.rD, [(.LO, 0)], R⟩ = true := by
        rw [evalOneSidedValid_iff]
        exact ⟨by simp [headOkL, tagWordStackCount],
          by simp [validL, checkWordStackWindows, checkWordStackTail, tailOkL], hvR,
          ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
      refine ⟨hval', 1, ?_, (fun h _ => by cases h), ?_, ?_⟩
      · have hhuL := halfUpdate_prefix specL [] [(.LO, 0)] []
        simp only [gStackBitLen_nil, gStackBitLen_cons, frameBitLenL_LO] at hhuL
        exact jblu_mk (by omega) hhuL (halfUpdate_refl specR R) (by omega) (by omega)
          (by simp) (by simp [modeIsRight]) (by simp) (by simp)
      · intro _ _
        refine gsFinalStepDir_of_prefix (k := 0) rfl ?_
        simp [evalStackCfg, encL_nil, gsStepMoveDir, tm676, ListBlank.head_default]
      · have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := zero_cons_default_lb.symm
        have hstep := tm676_step_C0_left default (encGuardedHalf specR R)
        rw [← h0] at hstep
        simpa [evalStackCfg, encL_nil, encL_LO_zero] using hstep
  | cons f₁ Lt =>
      rcases f₁ with ⟨t₁, d₁⟩
      cases t₁ with
      | LW =>
          have hdfa_Lt_notRO : ∀ {R' : List (TokR × ℕ)},
              (∃ a b rs, R' = (.RZ, a) :: (.RT, b) :: rs) → dfaOkProp .lC Lt R' := by
            intro R' ⟨a, b, rs, hR'eq⟩
            refine ⟨(fun ⟨_, _, h⟩ => by rw [hR'eq] at h; cases h), ?_,
              (fun ⟨_, _, h⟩ => by rw [hR'eq] at h; cases h)⟩
            intro _ d' rest hd' heq
            rw [heq, validL_cons_iff] at hvL
            have h12 := hvL.1
            simp [winOkL, tagWordStackCount] at h12
            omega
          cases R with
          | nil =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              obtain ⟨hvRep, b, rs, hRepEq⟩ := validR_pushR00111Rep_succ d₁ (by simp [validR, checkWordStackWindows, checkWordStackTail] : validR [])
              have hvR' : validR ((.RZ, 0) :: pushR00111Rep (d₁ + 1) []) := by
                rw [hRepEq] at hvRep ⊢; exact validR_cons_RZ_RT 0 b hvRep
              have hval' : evalOneSidedValid guardSpec ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d₁ + 1) []⟩ = true := by
                rw [evalOneSidedValid_iff]
                exact ⟨by simp [headOkL], validL_tail hvL, hvR', hdfa_Lt_notRO ⟨0, b, rs, by rw [hRepEq]⟩⟩
              refine ⟨hval', 7 * (d₁ + 1), ?_, (fun h _ => by cases h), (fun _ h => by cases h), ?_⟩
              · have hhuL := halfUpdate_prefix specL [(.LW, d₁)] [] Lt
                have hhuR := halfUpdate_prefix specR [] ((.RZ, 0) :: pushR00111Rep (d₁ + 1) []) []
                simp only [List.nil_append, List.append_nil, gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LW,
                  frameBitLenR_RZ, bitLen_pushR00111Rep] at hhuL hhuR
                exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                  (by simp) (by simp [modeIsRight]) (by simp) (by simp)
              · have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := zero_cons_default_lb.symm
                simpa [evalStackCfg, encL_LW, encR_nil, encR_RZ_zero, encR_pushR00111Rep, ← h0] using
                  sweep_lC_00111 (d₁ + 1) (encGuardedHalf specL Lt) default
          | cons g Rt =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | RO =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have hvLO3 := validL_pushLO_decLW 3 d₁ hvL
                  have hheadLO3 : ∃ e rs, pushLO 3 (decLW d₁ Lt) = (.LO, e) :: rs ∧ 2 ≤ e := by
                    cases decLW d₁ Lt with
                    | nil => exact ⟨2, [], rfl, by omega⟩
                    | cons h rs =>
                        rcases h with ⟨th, dh⟩
                        cases th with
                        | LO => exact ⟨dh + 3, rs, rfl, by omega⟩
                        | LZ => exact ⟨2, (.LZ, dh) :: rs, rfl, by omega⟩
                        | LW => exact ⟨2, (.LW, dh) :: rs, rfl, by omega⟩
                  rcases hheadLO3 with ⟨e, rs, hLOeq, he2⟩
                  have hvZ : validL ((.LZ, 0) :: pushLO 3 (decLW d₁ Lt)) := by
                    rw [hLOeq] at hvLO3 ⊢
                    rw [validL_cons_iff]
                    have hwin : ∀ opt, winOkL (.LZ, tagWordStackCount 0) (.LO, tagWordStackCount e) opt = true := by
                      intro opt; simp only [winOkL, tagWordStackCount]
                      have hne0 : (min e 4 == 0) = false := by simp; omega
                      have hne1 : (min e 4 != 1) = true := by simp; omega
                      simp [hne0, hne1]
                    cases rs with
                    | nil => rw [validL_cons_iff] at hvLO3; exact ⟨hwin none, hvLO3⟩
                    | cons _ _ => exact ⟨hwin _, hvLO3⟩
                  have hvL' : validL (flipTop0L ((.LW, d₁) :: Lt)) := by
                    simp only [flipTop0L]; rw [hLOeq, validL_cons_iff]
                    exact ⟨by simp [winOkL, tagWordStackCount]; omega, by rw [← hLOeq]; exact hvZ⟩
                  have hval' : evalOneSidedValid guardSpec ⟨.rD, flipTop0L ((.LW, d₁) :: Lt), (.RO, dg) :: Rt⟩ = true := by
                    rw [evalOneSidedValid_iff]
                    exact ⟨by simp [flipTop0L, headOkL, tagWordStackCount], hvL', hvR,
                      ⟨(fun h => absurd ⟨dg, Rt, rfl⟩ h), (fun ⟨_, _, h⟩ => by cases h)⟩⟩
                  refine ⟨hval', 1, ?_, (fun h _ => by cases h), ?_, ?_⟩
                  · cases d₁ with
                    | zero =>
                        have hhuL := halfUpdate_prepend_src specL [(.LW, 0)]
                          (halfUpdate_prepend_dst specL [(.LO, 0), (.LZ, 0)] (halfUpdate_pushLO 3 Lt))
                        simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LW, frameBitLenL_LO, frameBitLenL_LZ] at hhuL
                        exact jblu_mk (by omega) hhuL (halfUpdate_refl specR _) (by omega) (by omega)
                          (by simp) (by simp [modeIsRight]) (by simp) (by simp)
                    | succ d₁' =>
                        have hhuL := halfUpdate_peel specL [] [(.LO, 0), (.LZ, 0), (.LO, 2)] .LW (d₁' + 1) d₁' Lt (by decide)
                        simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenL_LO, frameBitLenL_LZ,
                          Nat.zero_add] at hhuL
                        simp only [specL, List.length_cons, List.length_nil, Nat.mul_one,
                          show d₁' + 1 - d₁' = 1 by omega, show d₁' - (d₁' + 1) = 0 by omega] at hhuL
                        have hhuL' : HalfUpdate specL ((.LW, d₁' + 1) :: Lt) (flipTop0L ((.LW, d₁' + 1) :: Lt))
                            5 5 (decide (d₁' < d₁' + 1 ∧ 2 ≤ d₁' + 1)) := by
                          simp only [flipTop0L, decLW, pushLO]; exact hhuL
                        exact jblu_mk (by omega) hhuL' (halfUpdate_refl specR _) (by omega) (by omega)
                          (by simp) (by simp [modeIsRight])
                          (fun _ => Or.inr ⟨rfl, rfl, by
                            simp only [flipTop0L, decLW, pushLO, gStackBitLen_cons, frameBitLenL_LO,
                              frameBitLenL_LZ, frameBitLenL_LW]; omega⟩) (by simp)
                  · intro _ _
                    refine gsFinalStepDir_of_prefix (k := 0) rfl ?_
                    have hL : encGuardedHalf specL ((.LW, d₁) :: Lt) =
                        (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL (decLW d₁ Lt))))) := by
                      rw [← encL_decLW d₁ Lt]; rfl
                    simp [evalStackCfg, hL, gsStepMoveDir, tm676, ListBlank.head_cons]
                  · have hL : encGuardedHalf specL ((.LW, d₁) :: Lt) =
                        (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL (decLW d₁ Lt))))) := by
                      rw [← encL_decLW d₁ Lt]; rfl
                    have hL' : encGuardedHalf specL (flipTop0L ((.LW, d₁) :: Lt)) =
                        (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL (decLW d₁ Lt))))) := by
                      rw [encL_flipTop0L_LW]; rfl
                    simpa [evalStackCfg, hL, hL'] using
                      tm676_step_C0_left ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL (decLW d₁ Lt)))))
                        (encGuardedHalf specR ((.RO, dg) :: Rt))
              | RZ =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  obtain ⟨hvRep, b, rs, hRepEq⟩ := validR_pushR00111Rep_succ d₁ (validR_decRZ dg hvR)
                  have hvR' : validR ((.RZ, 0) :: pushR00111Rep (d₁ + 1) (decRZ dg Rt)) := by
                    rw [hRepEq] at hvRep ⊢; exact validR_cons_RZ_RT 0 b hvRep
                  have hval' : evalOneSidedValid guardSpec ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d₁ + 1) (decRZ dg Rt)⟩ = true := by
                    rw [evalOneSidedValid_iff]
                    exact ⟨by simp [headOkL], validL_tail hvL, hvR', hdfa_Lt_notRO ⟨0, b, rs, by rw [hRepEq]⟩⟩
                  have hblR' : guardedStackBitLen specR ((.RZ, dg) :: Rt) <
                      guardedStackBitLen specR ((.RZ, 0) :: pushR00111Rep (d₁ + 1) (decRZ dg Rt)) := by
                    have hd := bitLen_decRZ dg Rt
                    simp only [gStackBitLen_cons, frameBitLenR_RZ, bitLen_pushR00111Rep] at hd ⊢; omega
                  refine ⟨hval', 7 * (d₁ + 1), ?_, (fun h _ => by cases h), (fun _ h => by cases h), ?_⟩
                  · have hhuL := halfUpdate_prefix specL [(.LW, d₁)] [] Lt
                    simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LW] at hhuL
                    cases dg with
                    | zero =>
                        have hhuR := halfUpdate_prepend_src specR [(.RZ, 0)]
                          (halfUpdate_prepend_dst specR [(.RZ, 0)] (halfUpdate_pushR00111Rep (d₁ + 1) Rt))
                        simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RZ, decRZ] at hhuR ⊢
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by simp) (by intro _; exact ⟨Or.inr (Nat.le_of_lt hblR'), rfl⟩) (by simp) (by simp)
                    | succ dg' =>
                        have hrepSplit : ∀ m (acc : List (TokR × ℕ)), repRTRO1 m acc = repRTRO1 m [] ++ acc := by
                          intro m; induction m with | zero => intro _; rfl | succ m ih => intro acc; rw [repRTRO1, repRTRO1, ih acc]; rfl
                        have hR'eq : (.RZ, 0) :: pushR00111Rep (d₁ + 1) (decRZ (dg' + 1) Rt) =
                            ((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1)]) ++ (.RZ, dg') :: Rt := by
                          simp only [pushR00111Rep, decRZ, pushRO]
                          rw [hrepSplit d₁ [(.RT, 0), (.RO, 1)], hrepSplit d₁ ((.RT, 0) :: (.RO, 1) :: (.RZ, dg') :: Rt),
                            List.cons_append, List.append_assoc]; rfl
                        have hhuR := halfUpdate_peel specR [] ((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1)]) .RZ (dg' + 1) dg' Rt (by decide)
                        rw [← hR'eq] at hhuR
                        have hvbl : guardedStackBitLen specR ((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1)]) = 5 * (d₁ + 1) + 1 := by
                          simp [bitLen_repRTRO1]; omega
                        rw [hvbl] at hhuR
                        simp only [List.nil_append, gStackBitLen_nil, Nat.zero_add, specR, List.length_cons,
                          List.length_nil, Nat.mul_one, show dg' + 1 - dg' = 1 by omega, show dg' - (dg' + 1) = 0 by omega] at hhuR
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by simp) (by intro _; exact ⟨Or.inr (Nat.le_of_lt hblR'), rfl⟩) (by simp) (fun _ => Or.inl hblR')
                  · simpa [evalStackCfg, encL_LW, ← encR_decRZ dg Rt, encR_RZ_zero, encR_pushR00111Rep] using
                      sweep_lC_00111 (d₁ + 1) (encGuardedHalf specL Lt) (encGuardedHalf specR (decRZ dg Rt))
              | RT =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have hvRO1 := validR_pushRO 1 (validR_decRT dg hvR)
                  have hRO1head : ∃ e rs, pushRO 1 (decRT dg Rt) = (.RO, e) :: rs := by
                    cases decRT dg Rt with
                    | nil => exact ⟨0, [], rfl⟩
                    | cons h rs => rcases h with ⟨th, _⟩; cases th <;> exact ⟨_, _, rfl⟩
                  rcases hRO1head with ⟨e, rs, hRO1eq⟩
                  have hvInner : validR ((.RZ, 0) :: pushRO 1 (decRT dg Rt)) := by
                    rw [hRO1eq] at hvRO1 ⊢; exact validR_cons_RZ0_RO e hvRO1
                  obtain ⟨hvRep, b, rs', hRepEq⟩ := validR_pushR00111Rep_succ d₁ hvInner
                  have hvR' : validR ((.RZ, 0) :: pushR00111Rep (d₁ + 1) ((.RZ, 0) :: pushRO 1 (decRT dg Rt))) := by
                    rw [hRepEq] at hvRep ⊢; exact validR_cons_RZ_RT 0 b hvRep
                  have hval' : evalOneSidedValid guardSpec
                      ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d₁ + 1) ((.RZ, 0) :: pushRO 1 (decRT dg Rt))⟩ = true := by
                    rw [evalOneSidedValid_iff]
                    exact ⟨by simp [headOkL], validL_tail hvL, hvR', hdfa_Lt_notRO ⟨0, b, rs', by rw [hRepEq]⟩⟩
                  have hblR' : guardedStackBitLen specR ((.RT, dg) :: Rt) <
                      guardedStackBitLen specR ((.RZ, 0) :: pushR00111Rep (d₁ + 1) ((.RZ, 0) :: pushRO 1 (decRT dg Rt))) := by
                    have hd := bitLen_decRT dg Rt
                    simp only [gStackBitLen_cons, frameBitLenR_RZ, frameBitLenR_RT, bitLen_pushR00111Rep, bitLen_pushRO] at hd ⊢; omega
                  refine ⟨hval', 7 * (d₁ + 1), ?_, (fun h _ => by cases h), (fun _ h => by cases h), ?_⟩
                  · have hhuL := halfUpdate_prefix specL [(.LW, d₁)] [] Lt
                    simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LW] at hhuL
                    have hrepSplit : ∀ m (acc : List (TokR × ℕ)), repRTRO1 m acc = repRTRO1 m [] ++ acc := by
                      intro m; induction m with | zero => intro _; rfl | succ m ih => intro acc; rw [repRTRO1, repRTRO1, ih acc]; rfl
                    have hPfxEq : ∀ xs, (.RZ, 0) :: pushR00111Rep (d₁ + 1) ((.RZ, 0) :: xs) =
                        ((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1), (.RZ, 0)]) ++ xs := by
                      intro xs; simp only [pushR00111Rep, pushRO]
                      rw [hrepSplit d₁ [(.RT, 0), (.RO, 1), (.RZ, 0)],
                        hrepSplit d₁ ((.RT, 0) :: (.RO, 1) :: (.RZ, 0) :: xs),
                        List.cons_append, List.append_assoc]; rfl
                    have hPfxBl : guardedStackBitLen specR ((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1), (.RZ, 0)]) = 5 * (d₁ + 1) + 2 := by
                      simp [bitLen_repRTRO1]; omega
                    cases dg with
                    | zero =>
                        have hhu1 := halfUpdate_prepend_dst specR
                          ((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1), (.RZ, 0)]) (halfUpdate_pushRO 1 Rt)
                        rw [← hPfxEq, hPfxBl] at hhu1
                        have hhuR := halfUpdate_prepend_src specR [(.RT, 0)] hhu1
                        simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenR_RT, decRT] at hhuR ⊢
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by simp) (by intro _; exact ⟨Or.inr (Nat.le_of_lt hblR'), rfl⟩) (by simp) (by simp)
                    | succ dg' =>
                        have hhuR := halfUpdate_peel specR []
                          (((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1), (.RZ, 0)]) ++ [(.RO, 0)])
                          .RT (dg' + 1) dg' Rt (by decide)
                        have hReq : (((.RZ, 0) :: repRTRO1 d₁ [(.RT, 0), (.RO, 1), (.RZ, 0)]) ++ [(.RO, 0)]) ++ (.RT, dg') :: Rt =
                            (.RZ, 0) :: pushR00111Rep (d₁ + 1) ((.RZ, 0) :: pushRO 1 (decRT (dg' + 1) Rt)) := by
                          rw [hPfxEq, List.append_assoc]; rfl
                        rw [hReq, gStackBitLen_append, hPfxBl] at hhuR
                        simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenR_RO, Nat.zero_add] at hhuR
                        simp only [specR, List.length_cons, List.length_nil, Nat.mul_one,
                          show dg' + 1 - dg' = 1 by omega, show dg' - (dg' + 1) = 0 by omega] at hhuR
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by simp) (by intro _; exact ⟨Or.inr (Nat.le_of_lt hblR'), rfl⟩) (by simp) (fun _ => Or.inl hblR')
                  · have hR : encGuardedHalf specR ((.RT, dg) :: Rt) =
                        (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dg Rt))) := by
                      rw [← encR_decRT dg Rt]; rfl
                    have hR' : encGuardedHalf specR ((.RZ, 0) :: pushR00111Rep (d₁ + 1) ((.RZ, 0) :: pushRO 1 (decRT dg Rt))) =
                        (0 : Fin 2) >> ((([0, 0, 1, 1, 1] : List (Fin 2)) ^ (d₁ + 1)) +>
                          ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dg Rt)))) := by
                      rw [encR_RZ_zero, encR_pushR00111Rep, encR_RZ_zero, encR_pushRO]; rfl
                    simpa [evalStackCfg, encL_LW, hR, hR'] using
                      sweep_lC_00111 (d₁ + 1) (encGuardedHalf specL Lt)
                        ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dg Rt)))
      | LO =>
          have hvR1 : validR (pushRZ (d₁ + 1) R) := validR_pushRZ (d₁ + 1) hvR
          have hR1_notRO : ∀ e rs, pushRZ (d₁ + 1) R ≠ (.RO, e) :: rs := pushRZ_head_not_RO (d₁ + 1) (by omega) R
          have hsw1 := sweep_lC_ones (d₁ + 1) (encGuardedHalf specL Lt) (encGuardedHalf specR R)
          rw [← encL_LO d₁ Lt, ← encR_pushRZ (d₁ + 1) R] at hsw1
          cases Lt with
          | nil =>
              simp only [stepStack, flipTop0L, Option.some.injEq] at hs; subst hs
              have hval' : evalOneSidedValid guardSpec ⟨.rD, [(.LO, 0)], pushRZ (d₁ + 1) R⟩ = true := by
                rw [evalOneSidedValid_iff]
                exact ⟨by simp [headOkL, tagWordStackCount],
                  by simp [validL, checkWordStackWindows, checkWordStackTail, tailOkL], hvR1,
                  ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
              refine ⟨hval', d₁ + 2, ?_, (fun h _ => by cases h), ?_, ?_⟩
              · obtain ⟨rdR, wrR, peelR, hhuR, hrdR, hwrR, hpR⟩ := halfUpdate_pushRZ_succ d₁ hvR
                have hhuL := halfUpdate_prefix specL [(.LO, d₁)] [(.LO, 0)] []
                simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LO] at hhuL
                exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                  (by simp) (by simp [modeIsRight]) (by simp) (fun hp => Or.inl (hpR hp))
              · intro _ _
                refine gsFinalStepDir_of_prefix (k := d₁ + 1) hsw1 ?_
                simp [encL_nil, gsStepMoveDir, tm676, ListBlank.head_default]
              · have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := zero_cons_default_lb.symm
                have hc := tm676_step_C0_left default (encGuardedHalf specR (pushRZ (d₁ + 1) R))
                rw [← h0] at hc
                simpa [evalStackCfg, encL_nil, encL_LO_zero] using tm676_step_add hsw1 hc
          | cons g Lt2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | LO => rw [validL_cons_iff] at hvL; cases Lt2 <;> simp [winOkL] at hvL
              | LW =>
                  simp only [stepStack, Option.some.injEq] at hs; subst hs
                  have hval' : evalOneSidedValid guardSpec ⟨.lC, (.LW, dg) :: Lt2, pushRZ (d₁ + 1) R⟩ = true := by
                    rw [evalOneSidedValid_iff]
                    exact ⟨by simp [headOkL], validL_tail hvL, hvR1,
                      ⟨(fun _ => ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩),
                       (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
                  refine ⟨hval', d₁ + 1, ?_, (fun h _ => by cases h), (fun _ h => by cases h), hsw1⟩
                  obtain ⟨rdR, wrR, peelR, hhuR, hrdR, hwrR, hpR⟩ := halfUpdate_pushRZ_succ d₁ hvR
                  have hhuL := halfUpdate_prefix specL [(.LO, d₁)] [] ((.LW, dg) :: Lt2)
                  simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LO] at hhuL
                  have hRmono : pushRZ (d₁ + 1) R = [] ∨
                      guardedStackBitLen specR R ≤ guardedStackBitLen specR (pushRZ (d₁ + 1) R) := by
                    cases R with
                    | nil => left; rfl
                    | cons f rs => right; rw [(bitLen_pushRZ (d₁ + 1) _).2 (by simp)]; omega
                  exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                    (by simp) (by intro _; exact ⟨hRmono, rfl⟩) (by simp) (fun hp => Or.inl (hpR hp))
              | LZ =>
                  cases dg with
                  | zero =>
                      simp only [stepStack, flipTop0L, Option.some.injEq] at hs; subst hs
                      obtain ⟨hvL', hhead', hno3, hLO3⟩ := lC_LZ0_to_rD_props (validL_tail hvL)
                      have hdfa' : dfaOkProp .rD (pushLO 1 Lt2) (pushRZ (d₁ + 1) R) := by
                        refine ⟨fun _ => hno3, ?_⟩
                        intro ⟨e, rs, hRZ0⟩ rest h3
                        have hLt2eq := hLO3 rest h3
                        have hd1R : d₁ = 0 ∧ R = (.RO, e) :: rs := by
                          cases R with
                          | nil => simp [pushRZ] at hRZ0
                          | cons f r0 =>
                              rcases f with ⟨tf, df⟩
                              cases tf with
                              | RT => simp [pushRZ] at hRZ0
                              | RO =>
                                  cases d₁ with
                                  | zero => cases hRZ0; exact ⟨rfl, rfl⟩
                                  | succ d₁' =>
                                      rw [pushRZ_RO_add2] at hRZ0
                                      obtain ⟨_, a, rs', hmeq⟩ := validR_midRO df hvR
                                      cases d₁' with
                                      | zero => rw [hmeq] at hRZ0; cases hRZ0
                                      | succ z => rw [hmeq] at hRZ0; cases hRZ0
                              | RZ =>
                                  cases r0 with
                                  | nil => rw [validR_cons_iff] at hvR; simp [tailOkR] at hvR
                                  | cons f2 r2 =>
                                      rcases f2 with ⟨t2, e2⟩
                                      cases t2 with
                                      | RZ | RT => simp [pushRZ] at hRZ0
                                      | RO =>
                                          rw [pushRZ_RZ_RO] at hRZ0
                                          obtain ⟨_, a, rs', hmeq⟩ := validR_midRO e2 (validR_tail hvR)
                                          cases hsum : df + d₁ with
                                          | zero => rw [hsum, hmeq] at hRZ0; cases hRZ0
                                          | succ z => rw [hsum, hmeq] at hRZ0; cases hRZ0
                        obtain ⟨hd10, hReq⟩ := hd1R
                        subst hd10; subst hLt2eq
                        exact absurd rfl ((hdfaRO ⟨e, rs, hReq⟩).2 rest)
                      have hval' : evalOneSidedValid guardSpec ⟨.rD, pushLO 1 Lt2, pushRZ (d₁ + 1) R⟩ = true := by
                        rw [evalOneSidedValid_iff]; exact ⟨hhead', hvL', hvR1, hdfa'⟩
                      refine ⟨hval', d₁ + 2, ?_, (fun h _ => by cases h), ?_, ?_⟩
                      · obtain ⟨rdR, wrR, peelR, hhuR, hrdR, hwrR, hpR⟩ := halfUpdate_pushRZ_succ d₁ hvR
                        have hhuL := halfUpdate_prepend_src specL [(.LO, d₁), (.LZ, 0)] (halfUpdate_pushLO 1 Lt2)
                        simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LO, frameBitLenL_LZ] at hhuL
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by simp) (by simp [modeIsRight]) (by simp) (fun hp => Or.inl (hpR hp))
                      · intro _ _
                        refine gsFinalStepDir_of_prefix (k := d₁ + 1) hsw1 ?_
                        simp [encL_LZ_zero, gsStepMoveDir, tm676, ListBlank.head_cons]
                      · have hc : (encGuardedHalf specL ((.LZ, 0) :: Lt2) <{{2}} encGuardedHalf specR (pushRZ (d₁ + 1) R)) [tm676]⊢^{1}
                            (encGuardedHalf specL (pushLO 1 Lt2) {{3}}> encGuardedHalf specR (pushRZ (d₁ + 1) R)) := by
                          rw [encL_LZ_zero, encL_pushLO]; exact tm676_step_C0_left (encGuardedHalf specL Lt2) _
                        simpa [evalStackCfg, show d₁ + 1 + 1 = d₁ + 2 by omega] using tm676_step_add hsw1 hc
                  | succ dg' =>
                      cases dg' with
                      | zero =>
                          simp only [stepStack, Option.some.injEq] at hs; subst hs
                          have hval' : evalOneSidedValid guardSpec ⟨.lC, Lt2, pushR111Drop0 (pushRZ (d₁ + 1) R)⟩ = true := by
                            rw [evalOneSidedValid_iff]
                            exact ⟨by simp [headOkL], validL_tail (validL_tail hvL), validR_pushR111Drop0 hvR1,
                              hdfa_lC_after_LZ1 (validL_tail hvL) (pushR111Drop0_head_RO hR1_notRO)⟩
                          refine ⟨hval', d₁ + 5, ?_, (fun h _ => by cases h), (fun _ h => by cases h), ?_⟩
                          · obtain ⟨rdR, wrR, peelR, hhuR, hrdR, hwrR, hpR⟩ := halfUpdate_pushR111Drop0_pushRZ_succ d₁ hvR
                            have hhuL := halfUpdate_prefix specL [(.LO, d₁), (.LZ, 1)] [] Lt2
                            simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LO, frameBitLenL_LZ] at hhuL
                            have hRmono : pushR111Drop0 (pushRZ (d₁ + 1) R) = [] ∨
                                guardedStackBitLen specR R ≤ guardedStackBitLen specR (pushR111Drop0 (pushRZ (d₁ + 1) R)) := by
                              right
                              cases R with
                              | nil => simp [pushRZ, pushR111Drop0]
                              | cons f rs =>
                                  have h1 := (bitLen_pushRZ (d₁ + 1) (f :: rs)).2 (by simp)
                                  have hne2 : pushRZ (d₁ + 1) (f :: rs) ≠ [] := by intro h; rw [h] at h1; simp at h1
                                  have h2 := (bitLen_pushR111Drop0 hR1_notRO).2 hne2
                                  omega
                            exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                              (by simp) (by intro _; exact ⟨hRmono, rfl⟩) (by simp) (fun hp => Or.inl (hpR hp))
                          · have h4 : (encGuardedHalf specL ((.LZ, 1) :: Lt2) <{{2}} encGuardedHalf specR (pushRZ (d₁ + 1) R)) [tm676]⊢^{4}
                                (encGuardedHalf specL Lt2 <{{2}} encGuardedHalf specR (pushR111Drop0 (pushRZ (d₁ + 1) R))) := by
                              have hL2 : encGuardedHalf specL ((.LZ, 1) :: Lt2) =
                                  (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL Lt2) := by
                                rw [encL_LZ_succ, encL_LZ_zero]
                              rw [hL2]
                              cases hR1 : pushRZ (d₁ + 1) R with
                              | nil =>
                                  have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := zero_cons_default_lb.symm
                                  simpa [encR_nil, encR_pushR111Drop0_nil, ← h0] using
                                    h4steps_00 (encGuardedHalf specL Lt2) default
                              | cons f rs =>
                                  rcases f with ⟨tf, df⟩
                                  cases tf with
                                  | RO => exact absurd hR1 (hR1_notRO df rs)
                                  | RZ =>
                                      simpa [← encR_decRZ df rs, encR_pushR111Drop0_RZ] using
                                        h4steps_00 (encGuardedHalf specL Lt2) (encGuardedHalf specR (decRZ df rs))
                                  | RT =>
                                      have hRT : encGuardedHalf specR ((.RT, df) :: rs) =
                                          (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT df rs))) := by
                                        rw [← encR_decRT df rs]; rfl
                                      simpa [hRT, encR_pushR111Drop0_RT] using
                                        h4steps_00 (encGuardedHalf specL Lt2)
                                          ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT df rs)))
                            simpa [evalStackCfg, show d₁ + 1 + 4 = d₁ + 5 by omega] using tm676_step_add hsw1 h4
                      | succ dg'' =>
                          have hLt2_LW : ∃ e rs, Lt2 = (.LW, e) :: rs := by
                            cases Lt2 with
                            | nil => have := validL_tail hvL; rw [validL_cons_iff] at this; simp [tailOkL] at this
                            | cons h rs =>
                                rcases h with ⟨th, dh⟩
                                cases th with
                                | LW => exact ⟨dh, rs, rfl⟩
                                | LZ => have hv2 := validL_tail hvL; rw [validL_cons_iff] at hv2; cases rs <;> simp [winOkL] at hv2
                                | LO =>
                                    have hv2 := validL_tail hvL; rw [validL_cons_iff] at hv2
                                    have hw : winOkL (.LZ, tagWordStackCount (dg'' + 2)) (.LO, tagWordStackCount dh)
                                        (match rs with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
                                      cases rs with | nil => exact hv2.1 | cons _ _ => exact hv2.1
                                    have hdh1 : dh = 1 := by
                                      simp only [winOkL, tagWordStackCount] at hw
                                      have hne0 : (min (dg'' + 2) 4 == 0) = false := by simp
                                      by_cases h0 : min dh 4 = 0
                                      · simp [h0] at hw
                                      · simp [h0, hne0] at hw; omega
                                    subst hdh1
                                    rw [validL_cons_iff] at hvL
                                    have h12 := hvL.1
                                    simp [winOkL, tagWordStackCount] at h12; omega
                          rcases hLt2_LW with ⟨e, rs, hLt2eq⟩
                          cases R with
                          | nil =>
                              simp only [stepStack, List.isEmpty_nil, ite_true, Option.some.injEq] at hs; subst hs
                              have hval' : evalOneSidedValid guardSpec ⟨.lC, (.LZ, dg'' + 2) :: Lt2, []⟩ = true := by
                                rw [evalOneSidedValid_iff]
                                exact ⟨by simp [headOkL], validL_tail hvL, hvR,
                                  ⟨(fun ⟨_, _, h⟩ => by cases h),
                                   (fun _ d' rest _ heq => by rw [hLt2eq] at heq; cases heq),
                                   (fun ⟨_, _, h⟩ => by cases h)⟩⟩
                              refine ⟨hval', d₁ + 1, ?_, (fun h _ => by cases h), (fun _ h => by cases h),
                                (by simpa [evalStackCfg, pushRZ] using hsw1)⟩
                              have hhuL := halfUpdate_prefix specL [(.LO, d₁)] [] ((.LZ, dg'' + 2) :: Lt2)
                              simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LO] at hhuL
                              exact jblu_mk (by omega) hhuL (halfUpdate_refl specR []) (by omega) (by omega)
                                (by simp) (by simp [modeIsRight]) (by simp) (by simp)
                          | cons fR rR =>
                              simp only [stepStack, List.isEmpty_cons, Bool.false_eq_true, ite_false, flipTop0L,
                                Option.some.injEq] at hs; subst hs
                              have hvLt2 : validL ((.LW, e) :: rs) := by rw [← hLt2eq]; exact validL_tail (validL_tail hvL)
                              have hvZ' : validL ((.LZ, dg'' + 1) :: (.LW, e) :: rs) := by
                                rw [validL_cons_iff]
                                cases rs with
                                | nil => rw [validL_cons_iff] at hvLt2; exact ⟨by simp [winOkL], hvLt2⟩
                                | cons _ _ => exact ⟨by simp [winOkL], hvLt2⟩
                              have hvL' : validL ((.LO, 0) :: (.LZ, dg'' + 1) :: Lt2) := by
                                rw [hLt2eq, validL_cons_iff]; exact ⟨by simp [winOkL], hvZ'⟩
                              have hval' : evalOneSidedValid guardSpec ⟨.rD, (.LO, 0) :: (.LZ, dg'' + 1) :: Lt2, pushRZ (d₁ + 1) (fR :: rR)⟩ = true := by
                                rw [evalOneSidedValid_iff]
                                exact ⟨by simp [headOkL, tagWordStackCount], hvL', hvR1,
                                  ⟨(fun _ _ h => by rw [hLt2eq] at h; cases h), (fun _ _ h => by cases h)⟩⟩
                              refine ⟨hval', d₁ + 2, ?_, (fun h _ => by cases h), ?_, ?_⟩
                              · obtain ⟨rdR, wrR, peelR, hhuR, hrdR, hwrR, hpR⟩ := halfUpdate_pushRZ_succ d₁ hvR
                                have hhuL := halfUpdate_peel specL [(.LO, d₁)] [(.LO, 0)] .LZ (dg'' + 2) (dg'' + 1) Lt2 (by decide)
                                have hpeel : decide (dg'' + 1 < dg'' + 2 ∧ 2 ≤ dg'' + 2) = true := by simp
                                rw [hpeel] at hhuL
                                simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LO] at hhuL
                                simp only [specL, List.length_cons, List.length_nil, Nat.mul_one,
                                  show dg'' + 2 - (dg'' + 1) = 1 by omega, show dg'' + 1 - (dg'' + 2) = 0 by omega] at hhuL
                                have hno2 : ¬ ((true = true ∧ ¬ guardedStackBitLen specL ((.LO, d₁) :: (.LZ, dg'' + 2) :: Lt2) <
                                      guardedStackBitLen specL ((.LO, 0) :: (.LZ, dg'' + 1) :: Lt2)) ∧
                                    (peelR = true ∧ ¬ guardedStackBitLen specR (fR :: rR) < guardedStackBitLen specR (pushRZ (d₁ + 1) (fR :: rR)))) := by
                                  intro ⟨_, hp, hng⟩; exact hng (hpR hp)
                                have hpL : true = true →
                                    guardedStackBitLen specL ((.LO, d₁) :: (.LZ, dg'' + 2) :: Lt2) <
                                      guardedStackBitLen specL ((.LO, 0) :: (.LZ, dg'' + 1) :: Lt2) ∨
                                    (false = false ∧ true = true ∧
                                      guardedStackBitLen specL ((.LO, d₁) :: (.LZ, dg'' + 2) :: Lt2) + guardedStackBitLen specR (fR :: rR) ≤
                                        guardedStackBitLen specL ((.LO, 0) :: (.LZ, dg'' + 1) :: Lt2) + guardedStackBitLen specR (pushRZ (d₁ + 1) (fR :: rR))) := by
                                  intro _; right; refine ⟨rfl, rfl, ?_⟩
                                  have hbl := (bitLen_pushRZ (d₁ + 1) (fR :: rR)).2 (by simp)
                                  simp only [gStackBitLen_cons, frameBitLenL_LO, frameBitLenL_LZ] at *; omega
                                exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                                  hno2 (by simp [modeIsRight]) hpL (fun hp => Or.inl (hpR hp))
                              · intro _ _
                                refine gsFinalStepDir_of_prefix (k := d₁ + 1) hsw1 ?_
                                simp [encL_LZ_succ, gsStepMoveDir, tm676, ListBlank.head_cons]
                              · have hc : (encGuardedHalf specL ((.LZ, dg'' + 2) :: Lt2) <{{2}} encGuardedHalf specR (pushRZ (d₁ + 1) (fR :: rR))) [tm676]⊢^{1}
                                    (encGuardedHalf specL ((.LO, 0) :: (.LZ, dg'' + 1) :: Lt2) {{3}}> encGuardedHalf specR (pushRZ (d₁ + 1) (fR :: rR))) := by
                                  rw [encL_LZ_succ, encL_LO_zero]
                                  exact tm676_step_C0_left (encGuardedHalf specL ((.LZ, dg'' + 1) :: Lt2)) _
                                simpa [evalStackCfg, show d₁ + 1 + 1 = d₁ + 2 by omega] using tm676_step_add hsw1 hc
      | LZ =>
          cases d₁ with
          | zero =>
              simp only [stepStack, flipTop0L, Option.some.injEq] at hs; subst hs
              obtain ⟨hvL', hhead', hno3, hLO3⟩ := lC_LZ0_to_rD_props hvL
              have hdfa' : dfaOkProp .rD (pushLO 1 Lt) R :=
                ⟨fun _ => hno3, fun hRZ0 rest h3 => absurd (hLO3 rest h3) (fun heq =>
                  hdfaRZ0RO hRZ0 rest (by rw [heq]))⟩
              have hval' : evalOneSidedValid guardSpec ⟨.rD, pushLO 1 Lt, R⟩ = true := by
                rw [evalOneSidedValid_iff]; exact ⟨hhead', hvL', hvR, hdfa'⟩
              refine ⟨hval', 1, ?_, (fun h _ => by cases h), ?_, ?_⟩
              · have hhuL := halfUpdate_prepend_src specL [(.LZ, 0)] (halfUpdate_pushLO 1 Lt)
                simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LZ] at hhuL
                exact jblu_mk (by omega) hhuL (halfUpdate_refl specR R) (by omega) (by omega)
                  (by simp) (by simp [modeIsRight]) (by simp) (by simp)
              · intro _ _
                refine gsFinalStepDir_of_prefix (k := 0) rfl ?_
                simp [evalStackCfg, encL_LZ_zero, gsStepMoveDir, tm676, ListBlank.head_cons]
              · have hL' : encGuardedHalf specL (pushLO 1 Lt) = (1 : Fin 2) >> encGuardedHalf specL Lt := by
                  rw [encL_pushLO]; rfl
                simpa [evalStackCfg, encL_LZ_zero, hL'] using
                  tm676_step_C0_left (encGuardedHalf specL Lt) (encGuardedHalf specR R)
          | succ d₁' =>
              cases d₁' with
              | zero =>
                  cases R with
                  | cons g Rt =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | RO =>
                          simp only [stepStack, flipTop0L, Option.some.injEq] at hs; subst hs
                          have hLt_LW : ∃ e rs, Lt = (.LW, e) :: rs := by
                            cases Lt with
                            | nil => rw [validL_cons_iff] at hvL; simp [tailOkL] at hvL
                            | cons h rs =>
                                rcases h with ⟨th, dh⟩
                                cases th with
                                | LW => exact ⟨dh, rs, rfl⟩
                                | LZ => rw [validL_cons_iff] at hvL; cases rs <;> simp [winOkL] at hvL
                                | LO =>
                                    rw [validL_cons_iff] at hvL
                                    have hw : winOkL (.LZ, tagWordStackCount 1) (.LO, tagWordStackCount dh)
                                        (match rs with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
                                      cases rs with | nil => exact hvL.1 | cons _ _ => exact hvL.1
                                    have hdh1 : dh = 1 := by
                                      simp only [winOkL, tagWordStackCount] at hw
                                      by_cases h0 : min dh 4 = 0
                                      · simp [h0] at hw
                                      · simp [h0] at hw; omega
                                    subst hdh1
                                    exact absurd rfl ((hdfaRO ⟨dg, Rt, rfl⟩).1 1 rs (by decide))
                          rcases hLt_LW with ⟨e, rs, hLteq⟩
                          have hvLt : validL ((.LW, e) :: rs) := by rw [← hLteq]; exact validL_tail hvL
                          have hvZ0 : validL ((.LZ, 0) :: (.LW, e) :: rs) := by
                            rw [validL_cons_iff]
                            cases rs with
                            | nil => rw [validL_cons_iff] at hvLt; exact ⟨by simp [winOkL], hvLt⟩
                            | cons _ _ => exact ⟨by simp [winOkL], hvLt⟩
                          have hvL' : validL ((.LO, 0) :: (.LZ, 0) :: Lt) := by
                            rw [hLteq, validL_cons_iff]; exact ⟨by simp [winOkL], hvZ0⟩
                          have hval' : evalOneSidedValid guardSpec ⟨.rD, (.LO, 0) :: (.LZ, 0) :: Lt, (.RO, dg) :: Rt⟩ = true := by
                            rw [evalOneSidedValid_iff]
                            exact ⟨by simp [headOkL, tagWordStackCount], hvL', hvR,
                              ⟨fun h => absurd ⟨dg, Rt, rfl⟩ h, fun ⟨_, _, h⟩ => by cases h⟩⟩
                          refine ⟨hval', 1, ?_, (fun h _ => by cases h), ?_, ?_⟩
                          · have hhuL := halfUpdate_prefix specL [(.LZ, 1)] [(.LO, 0), (.LZ, 0)] Lt
                            simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LZ, frameBitLenL_LO] at hhuL
                            exact jblu_mk (by omega) hhuL (halfUpdate_refl specR _) (by omega) (by omega)
                              (by simp) (by simp [modeIsRight]) (by simp) (by simp)
                          · intro _ _
                            refine gsFinalStepDir_of_prefix (k := 0) rfl ?_
                            simp [evalStackCfg, encL_LZ_succ, gsStepMoveDir, tm676, ListBlank.head_cons]
                          · simpa [evalStackCfg, encL_LZ_succ, encL_LO_zero] using
                              tm676_step_C0_left (encGuardedHalf specL ((.LZ, 0) :: Lt)) (encGuardedHalf specR ((.RO, dg) :: Rt))
                      | RZ | RT =>
                          have hnotRO : ∀ tg' : TokR, tg' ≠ .RO →
                              validR ((tg', dg) :: Rt) →
                              stepStack ⟨.lC, (.LZ, 1) :: Lt, (tg', dg) :: Rt⟩ = some s' →
                              evalOneSidedValid guardSpec s' = true ∧ ∃ n,
                                UnifiedJBLU specL specR (modeIsRight .lC) (modeIsRight s'.mode)
                                  (gsEffCushionLen specL (modePfxL .lC) ((.LZ, 1) :: Lt))
                                  (gsEffCushionLen specR (modePfxR .lC) ((tg', dg) :: Rt))
                                  (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
                                  (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
                                  ((.LZ, 1) :: Lt) s'.L ((tg', dg) :: Rt) s'.R n ∧
                                (modeIsRight .lC = true → modeIsRight s'.mode = false →
                                  GSFinalStepDir tm676 (evalStackCfg ⟨.lC, (.LZ, 1) :: Lt, (tg', dg) :: Rt⟩) n Dir.left) ∧
                                (modeIsRight .lC = false → modeIsRight s'.mode = true →
                                  GSFinalStepDir tm676 (evalStackCfg ⟨.lC, (.LZ, 1) :: Lt, (tg', dg) :: Rt⟩) n Dir.right) ∧
                                ((evalStackCfg ⟨.lC, (.LZ, 1) :: Lt, (tg', dg) :: Rt⟩) [tm676]⊢^{n} evalStackCfg s') := by
                            intro tg' htg hvR' hs'
                            have hsEq : s' = ⟨.lC, Lt, pushR111Drop0 ((tg', dg) :: Rt)⟩ := by
                              cases tg' with
                              | RO => exact absurd rfl htg
                              | RZ | RT => simp only [stepStack, Option.some.injEq] at hs'; exact hs'.symm
                            subst hsEq
                            have hneRO : ∀ e rs, (tg', dg) :: Rt ≠ (.RO, e) :: rs := by intro _ _ h; cases h; exact htg rfl
                            have hval' : evalOneSidedValid guardSpec ⟨.lC, Lt, pushR111Drop0 ((tg', dg) :: Rt)⟩ = true := by
                              rw [evalOneSidedValid_iff]
                              exact ⟨by simp [headOkL], validL_tail hvL, validR_pushR111Drop0 hvR',
                                hdfa_lC_after_LZ1 hvL (pushR111Drop0_head_RO hneRO)⟩
                            refine ⟨hval', 4, ?_, (fun h _ => by cases h), (fun _ h => by cases h), ?_⟩
                            · obtain ⟨rdR, wrR, peelR, hhuR, hrdR, hwrR, hpR⟩ := halfUpdate_pushR111Drop0 hneRO
                              have hhuL := halfUpdate_prefix specL [(.LZ, 1)] [] Lt
                              simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LZ] at hhuL
                              have hRmono : pushR111Drop0 ((tg', dg) :: Rt) = [] ∨
                                  guardedStackBitLen specR ((tg', dg) :: Rt) ≤ guardedStackBitLen specR (pushR111Drop0 ((tg', dg) :: Rt)) := by
                                right; rw [(bitLen_pushR111Drop0 hneRO).2 (by simp)]; omega
                              exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                                (by simp) (by intro _; exact ⟨hRmono, rfl⟩) (by simp) (fun hp => Or.inl (hpR hp))
                            · have hL2 : encGuardedHalf specL ((.LZ, 1) :: Lt) =
                                  (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL Lt) := by
                                rw [encL_LZ_succ, encL_LZ_zero]
                              cases tg' with
                              | RO => exact absurd rfl htg
                              | RZ =>
                                  simpa [evalStackCfg, hL2, ← encR_decRZ dg Rt, encR_pushR111Drop0_RZ] using
                                    h4steps_00 (encGuardedHalf specL Lt) (encGuardedHalf specR (decRZ dg Rt))
                              | RT =>
                                  have hRT : encGuardedHalf specR ((.RT, dg) :: Rt) =
                                      (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dg Rt))) := by
                                    rw [← encR_decRT dg Rt]; rfl
                                  simpa [evalStackCfg, hL2, hRT, encR_pushR111Drop0_RT] using
                                    h4steps_00 (encGuardedHalf specL Lt)
                                      ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR (decRT dg Rt)))
                          exact hnotRO _ (by decide) hvR hs
                  | nil =>
                      simp only [stepStack, pushR111Drop0, Option.some.injEq] at hs; subst hs
                      have hval' : evalOneSidedValid guardSpec ⟨.lC, Lt, [(.RO, 2)]⟩ = true := by
                        rw [evalOneSidedValid_iff]
                        exact ⟨by simp [headOkL], validL_tail hvL,
                          by simp [validR, checkWordStackWindows, checkWordStackTail, tailOkR],
                          hdfa_lC_after_LZ1 hvL ⟨2, [], rfl⟩⟩
                      refine ⟨hval', 4, ?_, (fun h _ => by cases h), (fun _ h => by cases h), ?_⟩
                      · have hhuL := halfUpdate_prefix specL [(.LZ, 1)] [] Lt
                        have hhuR := halfUpdate_prefix specR [] [(.RO, 2)] []
                        simp only [gStackBitLen_cons, gStackBitLen_nil, frameBitLenL_LZ, frameBitLenR_RO] at hhuL hhuR
                        exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by simp) (by simp [modeIsRight]) (by simp) (by simp)
                      · have hL2 : encGuardedHalf specL ((.LZ, 1) :: Lt) =
                            (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specL Lt) := by
                          rw [encL_LZ_succ, encL_LZ_zero]
                        have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := zero_cons_default_lb.symm
                        have h3 : ([1] : List (Fin 2)) ^ 3 +> (default : ListBlank (Fin 2)) =
                            (1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := rfl
                        simpa [evalStackCfg, hL2, encR_nil, encR_RO, h3, ← h0] using
                          h4steps_00 (encGuardedHalf specL Lt) default
              | succ d₁'' =>
                  simp only [stepStack, flipTop0L, Option.some.injEq] at hs; subst hs
                  have hLt_cases : (∃ e rs, Lt = (.LW, e) :: rs) ∨
                      (d₁'' = 0 ∧ (∃ e rs, R = (.RO, e) :: rs) ∧ ∃ rs, Lt = (.LO, 1) :: rs) := by
                    cases Lt with
                    | nil => rw [validL_cons_iff] at hvL; simp [tailOkL] at hvL
                    | cons h rs =>
                        rcases h with ⟨th, dh⟩
                        cases th with
                        | LW => exact Or.inl ⟨dh, rs, rfl⟩
                        | LZ => rw [validL_cons_iff] at hvL; cases rs <;> simp [winOkL] at hvL
                        | LO =>
                            rw [validL_cons_iff] at hvL
                            have hw : winOkL (.LZ, tagWordStackCount (d₁'' + 2)) (.LO, tagWordStackCount dh)
                                (match rs with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
                              cases rs with | nil => exact hvL.1 | cons _ _ => exact hvL.1
                            have hdh1 : dh = 1 := by
                              simp only [winOkL, tagWordStackCount] at hw
                              have hne0 : (min (d₁'' + 2) 4 == 0) = false := by simp
                              by_cases h0 : min dh 4 = 0
                              · simp [h0] at hw
                              · simp [h0, hne0] at hw; omega
                            subst hdh1
                            by_cases hRO : ∃ e r0, R = (.RO, e) :: r0
                            · by_cases hd0 : d₁'' = 0
                              · exact Or.inr ⟨hd0, hRO, rs, rfl⟩
                              · exact absurd rfl ((hdfaRO hRO).1 (d₁'' + 2) rs (by omega))
                            · exact absurd rfl (hdfaNotRO hRO (d₁'' + 2) rs (by omega))
                  have hvL' : validL ((.LO, 0) :: (.LZ, d₁'' + 1) :: Lt) ∧
                      dfaOkProp .rD ((.LO, 0) :: (.LZ, d₁'' + 1) :: Lt) R := by
                    rcases hLt_cases with ⟨e, rs, hLteq⟩ | ⟨hd0, ⟨e, r0, hReq⟩, rs, hLteq⟩
                    · have hvLt : validL ((.LW, e) :: rs) := by rw [← hLteq]; exact validL_tail hvL
                      have hvZ' : validL ((.LZ, d₁'' + 1) :: (.LW, e) :: rs) := by
                        rw [validL_cons_iff]
                        cases rs with
                        | nil => rw [validL_cons_iff] at hvLt; exact ⟨by simp [winOkL], hvLt⟩
                        | cons _ _ => exact ⟨by simp [winOkL], hvLt⟩
                      exact ⟨(by rw [hLteq, validL_cons_iff]; exact ⟨by simp [winOkL], hvZ'⟩),
                        ⟨(fun _ _ h => by rw [hLteq] at h; cases h), (fun _ _ h => by cases h)⟩⟩
                    · subst hd0; subst hLteq; subst hReq
                      have hvLt : validL ((.LO, 1) :: rs) := validL_tail hvL
                      have hvZ' : validL ((.LZ, 1) :: (.LO, 1) :: rs) := by
                        rw [validL_cons_iff]
                        cases rs with
                        | nil => rw [validL_cons_iff] at hvLt; exact ⟨by simp [winOkL, tagWordStackCount], hvLt⟩
                        | cons f₃ rs' =>
                            rcases f₃ with ⟨t₃, d₃⟩
                            rw [validL_cons_iff] at hvL
                            refine ⟨?_, hvLt⟩
                            have hw := hvL.1
                            cases t₃ <;> simp [winOkL, tagWordStackCount] at hw ⊢
                      exact ⟨(by rw [validL_cons_iff]; exact ⟨by simp [winOkL, tagWordStackCount], hvZ'⟩),
                        ⟨(fun hn => absurd ⟨e, r0, rfl⟩ hn), (fun ⟨_, _, h⟩ => by cases h)⟩⟩
                  have hval' : evalOneSidedValid guardSpec ⟨.rD, (.LO, 0) :: (.LZ, d₁'' + 1) :: Lt, R⟩ = true := by
                    rw [evalOneSidedValid_iff]
                    exact ⟨by simp [headOkL, tagWordStackCount], hvL'.1, hvR, hvL'.2⟩
                  refine ⟨hval', 1, ?_, (fun h _ => by cases h), ?_, ?_⟩
                  · have hhuL := halfUpdate_peel specL [] [(.LO, 0)] .LZ (d₁'' + 2) (d₁'' + 1) Lt (by decide)
                    have hpeel : decide (d₁'' + 1 < d₁'' + 2 ∧ 2 ≤ d₁'' + 2) = true := by simp
                    rw [hpeel] at hhuL
                    simp only [List.nil_append, gStackBitLen_nil, gStackBitLen_cons, frameBitLenL_LO, Nat.zero_add] at hhuL
                    simp only [specL, List.length_cons, List.length_nil, Nat.mul_one,
                      show d₁'' + 2 - (d₁'' + 1) = 1 by omega, show d₁'' + 1 - (d₁'' + 2) = 0 by omega] at hhuL
                    exact jblu_mk (by omega) hhuL (halfUpdate_refl specR R) (by omega) (by omega)
                      (by simp) (by simp [modeIsRight])
                      (fun _ => Or.inr ⟨rfl, rfl, by simp; omega⟩) (by simp)
                  · intro _ _
                    refine gsFinalStepDir_of_prefix (k := 0) rfl ?_
                    simp [evalStackCfg, encL_LZ_succ, gsStepMoveDir, tm676, ListBlank.head_cons]
                  · simpa [evalStackCfg, encL_LZ_succ, encL_LO_zero] using
                      tm676_step_C0_left (encGuardedHalf specL ((.LZ, d₁'' + 1) :: Lt)) (encGuardedHalf specR R)

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
