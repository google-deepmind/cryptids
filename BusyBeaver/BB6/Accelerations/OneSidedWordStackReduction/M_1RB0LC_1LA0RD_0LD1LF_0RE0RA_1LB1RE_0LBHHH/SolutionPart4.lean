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
# Audits, Global Injectivity (`TokL4 + TokR3`), `#735` Orbit Witnesses, & Right `GuardedCoalescedWord`
(`SolutionPart4`) for unified `TokL4 + TokR3` `SolutionPart0` (base `797:#735 / 608:#557`, mirror-transported to `797:#587 / 608:#443` in `SolutionPart6`).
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

lemma evalOneSidedValid_imp_validLR {s : GuardedStackState StackMode TokR TokL}
    (hv : evalOneSidedValid guardSpec735 s = true) : validL s.L = true ∧ validR s.R = true := by
  have hp := (OneSidedWordStack.evalOneSidedValid_iff_parts guardSpec735 s).mp hv
  exact ⟨validL_of_guard s.L hp.2.2.1 hp.2.2.2.2.1, validR_of_guard s.R hp.2.2.2.1 hp.2.2.2.2.2.1⟩


-- ============================================================================
-- Section 1: Finite Mode, Token & State-Elimination Audits
-- ============================================================================

theorem audit_specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> simp [specL] at h ⊢

theorem audit_specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> simp [specR] at h ⊢

theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mAR, .mBL, .mCL, .mDL, .mER], by decide, by decide, by decide,
    fun m => by cases m <;> decide⟩

theorem audit_toks :
    ∃ (toksL : List TokR) (toksR : List TokL),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokR, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokL, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) := by
  refine ⟨[.L0, .L1, .L01, .L011], [.R0, .R1, .R001],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t; cases t with
    | L0 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | L1 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | L01 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | L011 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t; cases t with
    | R0 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | R1 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | R001 => exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

theorem audit_valid_modes :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg735 := by
  intro m; cases m with
  | mAR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mDL => exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mER => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s : GuardedStackState StackMode TokR TokL, (evalStackCfg735 s).q ≠ some q_elim := by
  refine ⟨5, fun s => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> simp [evalStackCfg735]

-- ============================================================================
-- Section 2: Global `evalStackCfg735` Injectivity (`TokL4 + TokR3`)
-- ============================================================================

private lemma lb_head_default : (default : zB).head = 0 := by
  rw [← zero_cons_default_lb]; simp

private lemma lb_tail_default : (default : zB).tail = (default : zB) :=
  (congrArg Turing.ListBlank.tail zero_cons_default_lb.symm).trans (by simp)

private lemma iter_add {S : Type*} (f : S → Option S) : ∀ (a b : ℕ) (s : S),
    iterGuardedStack f (a + b) s = (iterGuardedStack f a s).bind (iterGuardedStack f b)
  | 0, b, s => by simp [iterGuardedStack]
  | a + 1, b, s => by
      rw [Nat.succ_add]
      simp only [iterGuardedStack]
      cases f s with
      | none => rfl
      | some s1 => exact iter_add f a b s1

private lemma lb_cons_inj {a b : Fin 2} {x y : zB} (h : (a >> x) = (b >> y)) : a = b ∧ x = y :=
  cons_inj_lb h

private lemma encL_L0_zero (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L0, 0) :: rest) = (0 : Fin 2) >> encGuardedHalf specL rest := by
  rw [encL_L0, list_pow_one_lb]; rfl

private lemma encL_L0_succ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L0, d + 1) :: rest) = (0 : Fin 2) >> encGuardedHalf specL ((.L0, d) :: rest) := by
  rw [encL_L0, encL_L0, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encL_L1_zero (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L1, 0) :: rest) = (1 : Fin 2) >> encGuardedHalf specL rest := by
  rw [encL_L1, list_pow_one_lb]; rfl

private lemma encL_L1_succ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L1, d + 1) :: rest) = (1 : Fin 2) >> encGuardedHalf specL ((.L1, d) :: rest) := by
  rw [encL_L1, encL_L1, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encL_L01_zero (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L01, 0) :: rest) = (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest := by
  rw [encL_L01, list_pow_one_lb]; rfl

private lemma encL_L01_unfold (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L01, d + 1) :: rest) =
      (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.L01, d) :: rest)) := by
  rw [encL_L01, encL_L01, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encL_L011_zero (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L011, 0) :: rest) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest := by
  rw [encL_L011, list_pow_one_lb]; rfl

private lemma encL_L011_unfold (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L011, d + 1) :: rest) =
      (0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specL ((.L011, d) :: rest))) := by
  rw [encL_L011, encL_L011, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encR_R0_zero (rest : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R0, 0) :: rest) = (0 : Fin 2) >> encGuardedHalf specR rest := by
  rw [encR_R0, list_pow_one_lb]; rfl

private lemma encR_R0_succ (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R0, d + 1) :: rest) = (0 : Fin 2) >> encGuardedHalf specR ((.R0, d) :: rest) := by
  rw [encR_R0, encR_R0, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encR_R1_zero (rest : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R1, 0) :: rest) = (1 : Fin 2) >> encGuardedHalf specR rest := by
  rw [encR_R1, list_pow_one_lb]; rfl

private lemma encR_R1_succ (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R1, d + 1) :: rest) = (1 : Fin 2) >> encGuardedHalf specR ((.R1, d) :: rest) := by
  rw [encR_R1, encR_R1, list_pow_succ_left, append_assoc_lb]; rfl

private lemma encR_R001_zero (rest : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R001, 0) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest := by
  rw [encR_R001, list_pow_one_lb]; rfl

private lemma encR_R001_unfold (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R001, d + 1) :: rest) =
      (0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR ((.R001, d) :: rest))) := by
  rw [encR_R001, encR_R001, list_pow_succ_left, append_assoc_lb]; rfl

-- ---- Left-side injectivity (`TokL4`) ----

private lemma encL_ne_default_of_valid : ∀ {L : List (TokR × ℕ)},
    validL L = true → L ≠ [] → encGuardedHalf specL L ≠ (default : zB)
  | [], _, hne => absurd rfl hne
  | [(.L0, _)], hv, _ => by simp [validL] at hv
  | (.L1, 0) :: rest, _, _ => by
      rw [encL_L1_zero]; intro h; have := congrArg Turing.ListBlank.head h; simp [lb_head_default] at this
  | (.L1, d + 1) :: rest, _, _ => by
      rw [encL_L1_succ]; intro h; have := congrArg Turing.ListBlank.head h; simp [lb_head_default] at this
  | (.L01, 0) :: rest, _, _ => by
      rw [encL_L01_zero]; intro h; have := congrArg (fun t => t.tail.head) h; simp [lb_tail_default, lb_head_default] at this
  | (.L01, d + 1) :: rest, _, _ => by
      rw [encL_L01_unfold]; intro h; have := congrArg (fun t => t.tail.head) h; simp [lb_tail_default, lb_head_default] at this
  | (.L011, 0) :: rest, _, _ => by
      rw [encL_L011_zero]; intro h; have := congrArg (fun t => t.tail.head) h; simp [lb_tail_default, lb_head_default] at this
  | (.L011, d + 1) :: rest, _, _ => by
      rw [encL_L011_unfold]; intro h; have := congrArg (fun t => t.tail.head) h; simp [lb_tail_default, lb_head_default] at this
  | (.L0, 0) :: r2 :: rs, hv, _ => by
      rw [encL_L0_zero]; intro h
      have htl := congrArg Turing.ListBlank.tail h; simp [lb_tail_default] at htl
      exact encL_ne_default_of_valid (validL_tail hv) (by simp) htl
  | (.L0, d + 1) :: r2 :: rs, hv, _ => by
      rw [encL_L0_succ]; intro h
      have htl := congrArg Turing.ListBlank.tail h; simp [lb_tail_default] at htl
      have hv' : validL ((.L0, d) :: r2 :: rs) = true := by
        rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [validL] at hv ⊢ <;> exact hv
      exact encL_ne_default_of_valid hv' (by simp) htl

private lemma encL_head_zero_of_ne_L1 : ∀ {L : List (TokR × ℕ)},
    (∀ d rest, L ≠ (.L1, d) :: rest) → (encGuardedHalf specL L).head = 0
  | [], _ => by rw [encL_nil]; exact lb_head_default
  | (.L1, d) :: rest, hne => absurd rfl (hne d rest)
  | (.L0, 0) :: rest, _ => by rw [encL_L0_zero]; simp
  | (.L0, d + 1) :: rest, _ => by rw [encL_L0_succ]; simp
  | (.L01, 0) :: rest, _ => by rw [encL_L01_zero]; simp
  | (.L01, d + 1) :: rest, _ => by rw [encL_L01_unfold]; simp
  | (.L011, 0) :: rest, _ => by rw [encL_L011_zero]; simp
  | (.L011, d + 1) :: rest, _ => by rw [encL_L011_unfold]; simp

private lemma encL_L0_snd_zero {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validL ((.L0, d) :: rest) = true) :
    (encGuardedHalf specL ((.L0, d) :: rest)).tail.head = 0 := by
  cases d with
  | succ d' => rw [encL_L0_succ]; simp only [Turing.ListBlank.tail_cons]; exact encL_head_zero_of_ne_L1 (by simp)
  | zero =>
      rw [encL_L0_zero]; simp only [Turing.ListBlank.tail_cons]
      cases rest with
      | nil => simp [validL] at hv
      | cons r2 rs =>
          rcases r2 with ⟨t2, d2⟩
          cases t2 with
          | L0 => simp [validL] at hv
          | L1 => simp [validL] at hv
          | L01 => exact encL_head_zero_of_ne_L1 (by simp)
          | L011 => exact encL_head_zero_of_ne_L1 (by simp)

private lemma encL_L01_thd_zero {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validL ((.L01, d) :: rest) = true) :
    (encGuardedHalf specL ((.L01, d) :: rest)).tail.tail.head = 0 := by
  cases d with
  | succ d' =>
      rw [encL_L01_unfold]; simp only [Turing.ListBlank.tail_cons]
      exact encL_head_zero_of_ne_L1 (by simp)
  | zero =>
      rw [encL_L01_zero]; simp only [Turing.ListBlank.tail_cons]
      refine encL_head_zero_of_ne_L1 ?_
      intro d2 rs hr; subst hr; simp [validL] at hv

private lemma encL_L1_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokR × ℕ)),
    validL ((.L1, d1) :: r1) = true → validL ((.L1, d2) :: r2) = true →
    encGuardedHalf specL ((.L1, d1) :: r1) = encGuardedHalf specL ((.L1, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specL r1 = encGuardedHalf specL r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encL_L1_zero, encL_L1_zero] at h; exact ⟨rfl, (lb_cons_inj h).2⟩
  | 0, d2 + 1, r1, r2, hv1, _, h => by
      rw [encL_L1_zero, encL_L1_succ] at h
      have hhd := congrArg Turing.ListBlank.head (lb_cons_inj h).2
      have h0 : (encGuardedHalf specL r1).head = 0 :=
        encL_head_zero_of_ne_L1 (fun d rs hr => by subst hr; simp [validL] at hv1)
      have h1 : (encGuardedHalf specL ((.L1, d2) :: r2)).head = 1 := by
        cases d2 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
      rw [h0, h1] at hhd; exact absurd hhd (by decide)
  | d1 + 1, 0, r1, r2, _, hv2, h => by
      rw [encL_L1_succ, encL_L1_zero] at h
      have hhd := congrArg Turing.ListBlank.head (lb_cons_inj h).2
      have h1 : (encGuardedHalf specL ((.L1, d1) :: r1)).head = 1 := by
        cases d1 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
      have h0 : (encGuardedHalf specL r2).head = 0 :=
        encL_head_zero_of_ne_L1 (fun d rs hr => by subst hr; simp [validL] at hv2)
      rw [h1, h0] at hhd; exact absurd hhd (by decide)
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L1_succ, encL_L1_succ] at h
      have hv1' : validL ((.L1, d1) :: r1) = true := by
        cases r1 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv1 ⊢ <;> exact hv1
      have hv2' : validL ((.L1, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      have ⟨hd, hr⟩ := encL_L1_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj h).2
      exact ⟨congrArg (· + 1) hd, hr⟩

private lemma encL_L0_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokR × ℕ)),
    validL ((.L0, d1) :: r1) = true → validL ((.L0, d2) :: r2) = true →
    encGuardedHalf specL ((.L0, d1) :: r1) = encGuardedHalf specL ((.L0, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specL r1 = encGuardedHalf specL r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encL_L0_zero, encL_L0_zero] at h; exact ⟨rfl, (lb_cons_inj h).2⟩
  | 0, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L0_zero, encL_L0_succ] at h
      have h2 := congrArg (fun t => t.tail.head) (lb_cons_inj h).2
      have hv2' : validL ((.L0, d2) :: r2) = true := by
        cases r2 with | nil => simp [validL] at hv2 | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      have hR : (encGuardedHalf specL ((.L0, d2) :: r2)).tail.head = 0 := encL_L0_snd_zero hv2'
      have hL : (encGuardedHalf specL r1).tail.head = 1 := by
        cases r1 with
        | nil => simp [validL] at hv1
        | cons p ps =>
            rcases p with ⟨t, d⟩
            cases t with
            | L0 => simp [validL] at hv1
            | L1 => simp [validL] at hv1
            | L01 => cases d with | zero => rw [encL_L01_zero]; simp | succ _ => rw [encL_L01_unfold]; simp
            | L011 => cases d with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
      rw [hL, hR] at h2; exact absurd h2 (by decide)
  | d1 + 1, 0, r1, r2, hv1, hv2, h => by
      have ⟨hd, hr⟩ := encL_L0_eq 0 (d1 + 1) r2 r1 hv2 hv1 h.symm
      exact ⟨hd.symm, hr.symm⟩
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L0_succ, encL_L0_succ] at h
      have hv1' : validL ((.L0, d1) :: r1) = true := by
        cases r1 with | nil => simp [validL] at hv1 | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv1 ⊢ <;> exact hv1
      have hv2' : validL ((.L0, d2) :: r2) = true := by
        cases r2 with | nil => simp [validL] at hv2 | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      have ⟨hd, hr⟩ := encL_L0_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj h).2
      exact ⟨congrArg (· + 1) hd, hr⟩

private lemma encL_L01_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokR × ℕ)),
    validL ((.L01, d1) :: r1) = true → validL ((.L01, d2) :: r2) = true →
    encGuardedHalf specL ((.L01, d1) :: r1) = encGuardedHalf specL ((.L01, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specL r1 = encGuardedHalf specL r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encL_L01_zero, encL_L01_zero] at h
      exact ⟨rfl, (lb_cons_inj (lb_cons_inj h).2).2⟩
  | 0, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L01_zero, encL_L01_unfold] at h
      have htl := (lb_cons_inj (lb_cons_inj h).2).2
      have hv2' : validL ((.L01, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      cases r1 with
      | nil =>
          rw [encL_nil] at htl
          exact absurd htl.symm (encL_ne_default_of_valid hv2' (by simp))
      | cons p ps =>
          rcases p with ⟨t, d⟩
          cases t with
          | L01 => simp [validL] at hv1
          | L1 => simp [validL] at hv1
          | L0 =>
              have h2 := congrArg (fun x => x.tail.head) htl
              have hL : (encGuardedHalf specL ((.L0, d) :: ps)).tail.head = 0 := encL_L0_snd_zero (validL_tail hv1)
              have hR : (encGuardedHalf specL ((.L01, d2) :: r2)).tail.head = 1 := by
                cases d2 with | zero => rw [encL_L01_zero]; simp | succ _ => rw [encL_L01_unfold]; simp
              rw [hL, hR] at h2; exact absurd h2 (by decide)
          | L011 =>
              have h3 := congrArg (fun x => x.tail.tail.head) htl
              have hL : (encGuardedHalf specL ((.L011, d) :: ps)).tail.tail.head = 1 := by
                cases d with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
              have hR : (encGuardedHalf specL ((.L01, d2) :: r2)).tail.tail.head = 0 := encL_L01_thd_zero hv2'
              rw [hL, hR] at h3; exact absurd h3 (by decide)
  | d1 + 1, 0, r1, r2, hv1, hv2, h => by
      have ⟨hd, hr⟩ := encL_L01_eq 0 (d1 + 1) r2 r1 hv2 hv1 h.symm
      exact ⟨hd.symm, hr.symm⟩
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L01_unfold, encL_L01_unfold] at h
      have hv1' : validL ((.L01, d1) :: r1) = true := by
        cases r1 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv1 ⊢ <;> exact hv1
      have hv2' : validL ((.L01, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      have ⟨hd, hr⟩ := encL_L01_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj (lb_cons_inj h).2).2
      exact ⟨congrArg (· + 1) hd, hr⟩

private lemma encL_L011_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokR × ℕ)),
    validL ((.L011, d1) :: r1) = true → validL ((.L011, d2) :: r2) = true →
    encGuardedHalf specL ((.L011, d1) :: r1) = encGuardedHalf specL ((.L011, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specL r1 = encGuardedHalf specL r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encL_L011_zero, encL_L011_zero] at h
      exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj h).2).2).2⟩
  | 0, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L011_zero, encL_L011_unfold] at h
      have htl := (lb_cons_inj (lb_cons_inj (lb_cons_inj h).2).2).2
      have hv2' : validL ((.L011, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      cases r1 with
      | nil =>
          rw [encL_nil] at htl
          exact absurd htl.symm (encL_ne_default_of_valid hv2' (by simp))
      | cons p ps =>
          rcases p with ⟨t, d⟩
          cases t with
          | L011 => simp [validL] at hv1
          | L1 =>
              have h1 := congrArg Turing.ListBlank.head htl
              have hL : (encGuardedHalf specL ((.L1, d) :: ps)).head = 1 := by
                cases d with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
              have hR : (encGuardedHalf specL ((.L011, d2) :: r2)).head = 0 := by
                cases d2 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
              rw [hL, hR] at h1; exact absurd h1 (by decide)
          | L0 =>
              have h2 := congrArg (fun x => x.tail.head) htl
              have hL : (encGuardedHalf specL ((.L0, d) :: ps)).tail.head = 0 := encL_L0_snd_zero (validL_tail hv1)
              have hR : (encGuardedHalf specL ((.L011, d2) :: r2)).tail.head = 1 := by
                cases d2 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
              rw [hL, hR] at h2; exact absurd h2 (by decide)
          | L01 =>
              have h3 := congrArg (fun x => x.tail.tail.head) htl
              have hL : (encGuardedHalf specL ((.L01, d) :: ps)).tail.tail.head = 0 := encL_L01_thd_zero (validL_tail hv1)
              have hR : (encGuardedHalf specL ((.L011, d2) :: r2)).tail.tail.head = 1 := by
                cases d2 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
              rw [hL, hR] at h3; exact absurd h3 (by decide)
  | d1 + 1, 0, r1, r2, hv1, hv2, h => by
      have ⟨hd, hr⟩ := encL_L011_eq 0 (d1 + 1) r2 r1 hv2 hv1 h.symm
      exact ⟨hd.symm, hr.symm⟩
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encL_L011_unfold, encL_L011_unfold] at h
      have hv1' : validL ((.L011, d1) :: r1) = true := by
        cases r1 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv1 ⊢ <;> exact hv1
      have hv2' : validL ((.L011, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validL] at hv2 ⊢ <;> exact hv2
      have ⟨hd, hr⟩ := encL_L011_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj (lb_cons_inj (lb_cons_inj h).2).2).2
      exact ⟨congrArg (· + 1) hd, hr⟩

theorem encL_inj : ∀ {L1 L2 : List (TokR × ℕ)},
    validL L1 = true → validL L2 = true →
    encGuardedHalf specL L1 = encGuardedHalf specL L2 → L1 = L2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, h => by
      rw [encL_nil] at h; exact absurd h.symm (encL_ne_default_of_valid hv2 (by simp))
  | _ :: _, [], hv1, _, h => by
      rw [encL_nil] at h; exact absurd h (encL_ne_default_of_valid hv1 (by simp))
  | (t1, d1) :: r1, (t2, d2) :: r2, hv1, hv2, h => by
      cases t1 <;> cases t2
      · have ⟨hd, hr⟩ := encL_L0_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
      · have h1 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specL ((.L0, d1) :: r1)).head = 0 := encL_head_zero_of_ne_L1 (by simp)
        have hR : (encGuardedHalf specL ((.L1, d2) :: r2)).head = 1 := by
          cases d2 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
        rw [hL, hR] at h1; exact absurd h1 (by decide)
      · have h2 := congrArg (fun x => x.tail.head) h
        have hL : (encGuardedHalf specL ((.L0, d1) :: r1)).tail.head = 0 := encL_L0_snd_zero hv1
        have hR : (encGuardedHalf specL ((.L01, d2) :: r2)).tail.head = 1 := by
          cases d2 with | zero => rw [encL_L01_zero]; simp | succ _ => rw [encL_L01_unfold]; simp
        rw [hL, hR] at h2; exact absurd h2 (by decide)
      · have h2 := congrArg (fun x => x.tail.head) h
        have hL : (encGuardedHalf specL ((.L0, d1) :: r1)).tail.head = 0 := encL_L0_snd_zero hv1
        have hR : (encGuardedHalf specL ((.L011, d2) :: r2)).tail.head = 1 := by
          cases d2 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
        rw [hL, hR] at h2; exact absurd h2 (by decide)
      · have h1 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specL ((.L1, d1) :: r1)).head = 1 := by
          cases d1 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
        have hR : (encGuardedHalf specL ((.L0, d2) :: r2)).head = 0 := encL_head_zero_of_ne_L1 (by simp)
        rw [hL, hR] at h1; exact absurd h1 (by decide)
      · have ⟨hd, hr⟩ := encL_L1_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
      · have h1 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specL ((.L1, d1) :: r1)).head = 1 := by
          cases d1 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
        have hR : (encGuardedHalf specL ((.L01, d2) :: r2)).head = 0 := encL_head_zero_of_ne_L1 (by simp)
        rw [hL, hR] at h1; exact absurd h1 (by decide)
      · have h1 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specL ((.L1, d1) :: r1)).head = 1 := by
          cases d1 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
        have hR : (encGuardedHalf specL ((.L011, d2) :: r2)).head = 0 := encL_head_zero_of_ne_L1 (by simp)
        rw [hL, hR] at h1; exact absurd h1 (by decide)
      · have h2 := congrArg (fun x => x.tail.head) h
        have hL : (encGuardedHalf specL ((.L01, d1) :: r1)).tail.head = 1 := by
          cases d1 with | zero => rw [encL_L01_zero]; simp | succ _ => rw [encL_L01_unfold]; simp
        have hR : (encGuardedHalf specL ((.L0, d2) :: r2)).tail.head = 0 := encL_L0_snd_zero hv2
        rw [hL, hR] at h2; exact absurd h2 (by decide)
      · have h1 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specL ((.L01, d1) :: r1)).head = 0 := encL_head_zero_of_ne_L1 (by simp)
        have hR : (encGuardedHalf specL ((.L1, d2) :: r2)).head = 1 := by
          cases d2 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
        rw [hL, hR] at h1; exact absurd h1 (by decide)
      · have ⟨hd, hr⟩ := encL_L01_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
      · have h3 := congrArg (fun x => x.tail.tail.head) h
        have hL : (encGuardedHalf specL ((.L01, d1) :: r1)).tail.tail.head = 0 := encL_L01_thd_zero hv1
        have hR : (encGuardedHalf specL ((.L011, d2) :: r2)).tail.tail.head = 1 := by
          cases d2 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
        rw [hL, hR] at h3; exact absurd h3 (by decide)
      · have h2 := congrArg (fun x => x.tail.head) h
        have hL : (encGuardedHalf specL ((.L011, d1) :: r1)).tail.head = 1 := by
          cases d1 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
        have hR : (encGuardedHalf specL ((.L0, d2) :: r2)).tail.head = 0 := encL_L0_snd_zero hv2
        rw [hL, hR] at h2; exact absurd h2 (by decide)
      · have h1 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specL ((.L011, d1) :: r1)).head = 0 := encL_head_zero_of_ne_L1 (by simp)
        have hR : (encGuardedHalf specL ((.L1, d2) :: r2)).head = 1 := by
          cases d2 with | zero => rw [encL_L1_zero]; simp | succ _ => rw [encL_L1_succ]; simp
        rw [hL, hR] at h1; exact absurd h1 (by decide)
      · have h3 := congrArg (fun x => x.tail.tail.head) h
        have hL : (encGuardedHalf specL ((.L011, d1) :: r1)).tail.tail.head = 1 := by
          cases d1 with | zero => rw [encL_L011_zero]; simp | succ _ => rw [encL_L011_unfold]; simp
        have hR : (encGuardedHalf specL ((.L01, d2) :: r2)).tail.tail.head = 0 := encL_L01_thd_zero hv2
        rw [hL, hR] at h3; exact absurd h3 (by decide)
      · have ⟨hd, hr⟩ := encL_L011_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]



-- ---- Right-side injectivity (`TokR3`: `{R0, R1, R001}`) ----

private lemma encR_ne_default_of_valid : ∀ {R : List (TokL × ℕ)},
    validR R = true → R ≠ [] → encGuardedHalf specR R ≠ (default : zB)
  | [], _, hne => absurd rfl hne
  | [(.R0, _)], hv, _ => by simp [validR] at hv
  | (.R1, 0) :: rest, _, _ => by
      rw [encR_R1_zero]; intro h; have := congrArg Turing.ListBlank.head h; simp [lb_head_default] at this
  | (.R1, d + 1) :: rest, _, _ => by
      rw [encR_R1_succ]; intro h; have := congrArg Turing.ListBlank.head h; simp [lb_head_default] at this
  | (.R001, 0) :: rest, _, _ => by
      rw [encR_R001_zero]; intro h; have := congrArg (fun t => t.tail.tail.head) h; simp [lb_tail_default, lb_head_default] at this
  | (.R001, d + 1) :: rest, _, _ => by
      rw [encR_R001_unfold]; intro h; have := congrArg (fun t => t.tail.tail.head) h; simp [lb_tail_default, lb_head_default] at this
  | (.R0, 0) :: r2 :: rs, hv, _ => by
      rw [encR_R0_zero]; intro h
      have htl := congrArg Turing.ListBlank.tail h; simp [lb_tail_default] at htl
      exact encR_ne_default_of_valid (validR_tail hv) (by simp) htl
  | (.R0, d + 1) :: r2 :: rs, hv, _ => by
      rw [encR_R0_succ]; intro h
      have htl := congrArg Turing.ListBlank.tail h; simp [lb_tail_default] at htl
      have hv' : validR ((.R0, d) :: r2 :: rs) = true := by
        rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [validR] at hv ⊢
        · exact hv
      exact encR_ne_default_of_valid hv' (by simp) htl

private lemma encR_head_zero_of_ne_R1 : ∀ {R : List (TokL × ℕ)},
    (∀ d rest, R ≠ (.R1, d) :: rest) → (encGuardedHalf specR R).head = 0
  | [], _ => by rw [encR_nil]; exact lb_head_default
  | (.R1, d) :: rest, hne => absurd rfl (hne d rest)
  | (.R0, 0) :: rest, _ => by rw [encR_R0_zero]; simp
  | (.R0, d + 1) :: rest, _ => by rw [encR_R0_succ]; simp
  | (.R001, 0) :: rest, _ => by rw [encR_R001_zero]; simp
  | (.R001, d + 1) :: rest, _ => by rw [encR_R001_unfold]; simp

private lemma encR_R0_not_001 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validR ((.R0, d) :: rest) = true) :
    (encGuardedHalf specR ((.R0, d) :: rest)).tail.head = 1 ∨
    (encGuardedHalf specR ((.R0, d) :: rest)).tail.tail.head = 0 := by
  cases d with
  | zero =>
      rw [encR_R0_zero]; simp only [Turing.ListBlank.tail_cons]
      cases rest with
      | nil => simp [validR] at hv
      | cons r2 rs =>
          rcases r2 with ⟨t2, d2⟩
          cases t2 with
          | R0 => simp [validR] at hv
          | R1 => left; cases d2 with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
          | R001 => right; cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
  | succ d' =>
      right; rw [encR_R0_succ]; simp only [Turing.ListBlank.tail_cons]
      cases d' with
      | zero =>
          rw [encR_R0_zero]; simp only [Turing.ListBlank.tail_cons]
          cases rest with
          | nil => simp [validR] at hv
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 with
              | R0 => simp [validR] at hv
              | R1 => simp [validR] at hv
              | R001 => cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
      | succ _ => rw [encR_R0_succ]; simp only [Turing.ListBlank.tail_cons]; exact encR_head_zero_of_ne_R1 (by simp)

private lemma encR_R1_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokL × ℕ)),
    validR ((.R1, d1) :: r1) = true → validR ((.R1, d2) :: r2) = true →
    encGuardedHalf specR ((.R1, d1) :: r1) = encGuardedHalf specR ((.R1, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specR r1 = encGuardedHalf specR r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encR_R1_zero, encR_R1_zero] at h; exact ⟨rfl, (lb_cons_inj h).2⟩
  | 0, d2 + 1, r1, r2, hv1, _, h => by
      rw [encR_R1_zero, encR_R1_succ] at h
      have hhd := congrArg Turing.ListBlank.head (lb_cons_inj h).2
      have h0 : (encGuardedHalf specR r1).head = 0 :=
        encR_head_zero_of_ne_R1 (fun d rs hr => by subst hr; simp [validR] at hv1)
      have h1 : (encGuardedHalf specR ((.R1, d2) :: r2)).head = 1 := by
        cases d2 with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
      rw [h0, h1] at hhd; exact absurd hhd (by decide)
  | d1 + 1, 0, r1, r2, hv1, hv2, h => by
      have ⟨hd, hr⟩ := encR_R1_eq 0 (d1 + 1) r2 r1 hv2 hv1 h.symm
      exact ⟨hd.symm, hr.symm⟩
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encR_R1_succ, encR_R1_succ] at h
      have hv1' : validR ((.R1, d1) :: r1) = true := by
        cases r1 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv1 ⊢ <;> exact hv1
      have hv2' : validR ((.R1, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv2 ⊢ <;> exact hv2
      have ⟨hd, hr⟩ := encR_R1_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj h).2
      exact ⟨congrArg (· + 1) hd, hr⟩

private lemma encR_R0_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokL × ℕ)),
    validR ((.R0, d1) :: r1) = true → validR ((.R0, d2) :: r2) = true →
    encGuardedHalf specR ((.R0, d1) :: r1) = encGuardedHalf specR ((.R0, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specR r1 = encGuardedHalf specR r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encR_R0_zero, encR_R0_zero] at h; exact ⟨rfl, (lb_cons_inj h).2⟩
  | 0, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encR_R0_zero, encR_R0_succ] at h
      have htl := (lb_cons_inj h).2
      have hv2' : validR ((.R0, d2) :: r2) = true := by
        cases r2 with
        | nil => simp [validR] at hv2
        | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv2 ⊢; exact hv2
      cases r1 with
      | nil => simp [validR] at hv1
      | cons p ps =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 => simp [validR] at hv1
          | R1 =>
              have h1 := congrArg Turing.ListBlank.head htl
              have hL : (encGuardedHalf specR ((.R1, d) :: ps)).head = 1 := by
                cases d with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
              have hR : (encGuardedHalf specR ((.R0, d2) :: r2)).head = 0 := encR_head_zero_of_ne_R1 (by simp)
              rw [hL, hR] at h1; exact absurd h1 (by decide)
          | R001 =>
              rcases encR_R0_not_001 hv2' with hR1 | hR2
              · have h1 := congrArg (fun x => x.tail.head) htl
                have hL : (encGuardedHalf specR ((.R001, d) :: ps)).tail.head = 0 := by
                  cases d with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
                rw [hL, hR1] at h1; exact absurd h1 (by decide)
              · have h2 := congrArg (fun x => x.tail.tail.head) htl
                have hL : (encGuardedHalf specR ((.R001, d) :: ps)).tail.tail.head = 1 := by
                  cases d with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
                rw [hL, hR2] at h2; exact absurd h2 (by decide)
  | d1 + 1, 0, r1, r2, hv1, hv2, h => by
      have ⟨hd, hr⟩ := encR_R0_eq 0 (d1 + 1) r2 r1 hv2 hv1 h.symm
      exact ⟨hd.symm, hr.symm⟩
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encR_R0_succ, encR_R0_succ] at h
      have hv1' : validR ((.R0, d1) :: r1) = true := by
        cases r1 with | nil => simp [validR] at hv1 | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv1 ⊢; exact hv1
      have hv2' : validR ((.R0, d2) :: r2) = true := by
        cases r2 with | nil => simp [validR] at hv2 | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv2 ⊢; exact hv2
      have ⟨hd, hr⟩ := encR_R0_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj h).2
      exact ⟨congrArg (· + 1) hd, hr⟩

private lemma encR_R001_eq : ∀ (d1 d2 : ℕ) (r1 r2 : List (TokL × ℕ)),
    validR ((.R001, d1) :: r1) = true → validR ((.R001, d2) :: r2) = true →
    encGuardedHalf specR ((.R001, d1) :: r1) = encGuardedHalf specR ((.R001, d2) :: r2) →
    d1 = d2 ∧ encGuardedHalf specR r1 = encGuardedHalf specR r2
  | 0, 0, r1, r2, _, _, h => by
      rw [encR_R001_zero, encR_R001_zero] at h
      exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj h).2).2).2⟩
  | 0, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encR_R001_zero, encR_R001_unfold] at h
      have htl := (lb_cons_inj (lb_cons_inj (lb_cons_inj h).2).2).2
      have hv2' : validR ((.R001, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv2 ⊢ <;> exact hv2
      cases r1 with
      | nil =>
          rw [encR_nil] at htl
          exact absurd htl.symm (encR_ne_default_of_valid hv2' (by simp))
      | cons p ps =>
          rcases p with ⟨t, d⟩
          cases t with
          | R001 => simp [validR] at hv1
          | R1 =>
              have h0 := congrArg Turing.ListBlank.head htl
              have hL : (encGuardedHalf specR ((.R1, d) :: ps)).head = 1 := by
                cases d with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
              have hR : (encGuardedHalf specR ((.R001, d2) :: r2)).head = 0 := by
                cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
              rw [hL, hR] at h0; exact absurd h0 (by decide)
          | R0 =>
              rcases encR_R0_not_001 (validR_tail hv1) with hL1 | hL2
              · have h1 := congrArg (fun x => x.tail.head) htl
                have hR : (encGuardedHalf specR ((.R001, d2) :: r2)).tail.head = 0 := by
                  cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
                rw [hL1, hR] at h1; exact absurd h1 (by decide)
              · have h2 := congrArg (fun x => x.tail.tail.head) htl
                have hR : (encGuardedHalf specR ((.R001, d2) :: r2)).tail.tail.head = 1 := by
                  cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
                rw [hL2, hR] at h2; exact absurd h2 (by decide)
  | d1 + 1, 0, r1, r2, hv1, hv2, h => by
      have ⟨hd, hr⟩ := encR_R001_eq 0 (d1 + 1) r2 r1 hv2 hv1 h.symm
      exact ⟨hd.symm, hr.symm⟩
  | d1 + 1, d2 + 1, r1, r2, hv1, hv2, h => by
      rw [encR_R001_unfold, encR_R001_unfold] at h
      have hv1' : validR ((.R001, d1) :: r1) = true := by
        cases r1 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv1 ⊢ <;> exact hv1
      have hv2' : validR ((.R001, d2) :: r2) = true := by
        cases r2 with | nil => rfl | cons p ps => rcases p with ⟨t, _⟩; cases t <;> simp [validR] at hv2 ⊢ <;> exact hv2
      have ⟨hd, hr⟩ := encR_R001_eq d1 d2 r1 r2 hv1' hv2' (lb_cons_inj (lb_cons_inj (lb_cons_inj h).2).2).2
      exact ⟨congrArg (· + 1) hd, hr⟩

theorem encR_inj : ∀ {R1 R2 : List (TokL × ℕ)},
    validR R1 = true → validR R2 = true →
    encGuardedHalf specR R1 = encGuardedHalf specR R2 → R1 = R2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, h => by
      rw [encR_nil] at h; exact absurd h.symm (encR_ne_default_of_valid hv2 (by simp))
  | _ :: _, [], hv1, _, h => by
      rw [encR_nil] at h; exact absurd h (encR_ne_default_of_valid hv1 (by simp))
  | (t1, d1) :: r1, (t2, d2) :: r2, hv1, hv2, h => by
      cases t1 <;> cases t2
      · have ⟨hd, hr⟩ := encR_R0_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
      · have h0 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specR ((.R0, d1) :: r1)).head = 0 := encR_head_zero_of_ne_R1 (by simp)
        have hR : (encGuardedHalf specR ((.R1, d2) :: r2)).head = 1 := by
          cases d2 with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
        rw [hL, hR] at h0; exact absurd h0 (by decide)
      · rcases encR_R0_not_001 hv1 with hL1 | hL2
        · have h1 := congrArg (fun x => x.tail.head) h
          have hR : (encGuardedHalf specR ((.R001, d2) :: r2)).tail.head = 0 := by
            cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
          rw [hL1, hR] at h1; exact absurd h1 (by decide)
        · have h2 := congrArg (fun x => x.tail.tail.head) h
          have hR : (encGuardedHalf specR ((.R001, d2) :: r2)).tail.tail.head = 1 := by
            cases d2 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
          rw [hL2, hR] at h2; exact absurd h2 (by decide)
      · have h0 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specR ((.R1, d1) :: r1)).head = 1 := by
          cases d1 with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
        have hR : (encGuardedHalf specR ((.R0, d2) :: r2)).head = 0 := encR_head_zero_of_ne_R1 (by simp)
        rw [hL, hR] at h0; exact absurd h0 (by decide)
      · have ⟨hd, hr⟩ := encR_R1_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
      · have h0 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specR ((.R1, d1) :: r1)).head = 1 := by
          cases d1 with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
        have hR : (encGuardedHalf specR ((.R001, d2) :: r2)).head = 0 := encR_head_zero_of_ne_R1 (by simp)
        rw [hL, hR] at h0; exact absurd h0 (by decide)
      · rcases encR_R0_not_001 hv2 with hR1 | hR2
        · have h1 := congrArg (fun x => x.tail.head) h
          have hL : (encGuardedHalf specR ((.R001, d1) :: r1)).tail.head = 0 := by
            cases d1 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
          rw [hL, hR1] at h1; exact absurd h1 (by decide)
        · have h2 := congrArg (fun x => x.tail.tail.head) h
          have hL : (encGuardedHalf specR ((.R001, d1) :: r1)).tail.tail.head = 1 := by
            cases d1 with | zero => rw [encR_R001_zero]; simp | succ _ => rw [encR_R001_unfold]; simp
          rw [hL, hR2] at h2; exact absurd h2 (by decide)
      · have h0 := congrArg Turing.ListBlank.head h
        have hL : (encGuardedHalf specR ((.R001, d1) :: r1)).head = 0 := encR_head_zero_of_ne_R1 (by simp)
        have hR : (encGuardedHalf specR ((.R1, d2) :: r2)).head = 1 := by
          cases d2 with | zero => rw [encR_R1_zero]; simp | succ _ => rw [encR_R1_succ]; simp
        rw [hL, hR] at h0; exact absurd h0 (by decide)
      · have ⟨hd, hr⟩ := encR_R001_eq d1 d2 r1 r2 hv1 hv2 h
        rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]

theorem evalStackCfg_inj_of_validLR {s1 s2 : GuardedStackState StackMode TokR TokL}
    (hL1 : validL s1.L = true) (hR1 : validR s1.R = true)
    (hL2 : validL s2.L = true) (hR2 : validR s2.R = true)
    (heq : evalStackCfg735 s1 = evalStackCfg735 s2) : s1 = s2 := by
  rcases s1 with ⟨m1, L1, R1⟩
  rcases s2 with ⟨m2, L2, R2⟩
  dsimp only at hL1 hR1 hL2 hR2
  have hq : modeToState m1 = modeToState m2 := by
    have := congrArg Cfg.q heq
    cases m1 <;> cases m2 <;> simp [evalStackCfg735, modeToState] at this ⊢
  have hm : m1 = m2 := by
    cases m1 <;> cases m2 <;> simp [modeToState] at hq ⊢
  subst hm
  have ht : (evalStackCfg735 ⟨m1, L1, R1⟩).tape = (evalStackCfg735 ⟨m1, L2, R2⟩).tape :=
    congrArg Cfg.tape heq
  cases m1 with
  | mAR | mER =>
      have hL : encGuardedHalf specL L1 = encGuardedHalf specL L2 := by
        have := congrArg Tape.left ht; simpa [evalStackCfg735] using this
      have hhd : (encGuardedHalf specR R1).head = (encGuardedHalf specR R2).head := by
        have := congrArg Tape.head ht; simpa [evalStackCfg735] using this
      have htl : (encGuardedHalf specR R1).tail = (encGuardedHalf specR R2).tail := by
        have := congrArg Tape.right ht; simpa [evalStackCfg735] using this
      have hR : encGuardedHalf specR R1 = encGuardedHalf specR R2 := by
        rw [← Turing.ListBlank.cons_head_tail (encGuardedHalf specR R1),
            ← Turing.ListBlank.cons_head_tail (encGuardedHalf specR R2), hhd, htl]
      rw [encL_inj hL1 hL2 hL, encR_inj hR1 hR2 hR]
  | mBL | mCL | mDL =>
      have hR : encGuardedHalf specR R1 = encGuardedHalf specR R2 := by
        have := congrArg Tape.right ht; simpa [evalStackCfg735] using this
      have hhd : (encGuardedHalf specL L1).head = (encGuardedHalf specL L2).head := by
        have := congrArg Tape.head ht; simpa [evalStackCfg735] using this
      have htl : (encGuardedHalf specL L1).tail = (encGuardedHalf specL L2).tail := by
        have := congrArg Tape.left ht; simpa [evalStackCfg735] using this
      have hL : encGuardedHalf specL L1 = encGuardedHalf specL L2 := by
        rw [← Turing.ListBlank.cons_head_tail (encGuardedHalf specL L1),
            ← Turing.ListBlank.cons_head_tail (encGuardedHalf specL L2), hhd, htl]
      rw [encL_inj hL1 hL2 hL, encR_inj hR1 hR2 hR]

theorem evalStackCfg_inj (s1 s2 : GuardedStackState StackMode TokR TokL)
    (hv1 : evalOneSidedValid guardSpec735 s1 = true) (hv2 : evalOneSidedValid guardSpec735 s2 = true)
    (heq : evalStackCfg735 s1 = evalStackCfg735 s2) : s1 = s2 := by
  have h1 := evalOneSidedValid_imp_validLR hv1
  have h2 := evalOneSidedValid_imp_validLR hv2
  exact evalStackCfg_inj_of_validLR h1.1 h1.2 h2.1 h2.2 heq

-- ============================================================================
-- Section 3: Blank-Tape Entry & Concrete Orbit Witnesses (`#735`: `s₀ .. s_180`)
-- ============================================================================

def s₀ : GuardedStackState StackMode TokR TokL := ⟨.mAR, [(.L1, 0)], []⟩
def s_1 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L1, 0)], [(.R0, 0), (.R1, 0)]⟩
def s_2 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [], [(.R001, 0)]⟩
def s_3 : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L01, 0)], [(.R001, 0)]⟩
def s_5 : GuardedStackState StackMode TokR TokL := ⟨.mDL, [(.L0, 0), (.L011, 0), (.L01, 0)], []⟩
def s_15 : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L01, 0)], [(.R001, 0), (.R1, 0), (.R001, 1)]⟩
def s_31 : GuardedStackState StackMode TokR TokL := ⟨.mDL, [], [(.R1, 0), (.R001, 1), (.R0, 0), (.R1, 0), (.R001, 1)]⟩
def s_55 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L011, 0), (.L01, 0)], [(.R0, 0), (.R1, 0), (.R001, 1), (.R1, 0), (.R0, 0), (.R1, 0), (.R001, 1)]⟩
def s_60 : GuardedStackState StackMode TokR TokL := ⟨.mER, [], [(.R001, 3), (.R1, 0), (.R0, 0), (.R1, 0), (.R001, 1)]⟩
def s_61 : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L011, 3)], [(.R1, 0), (.R0, 0), (.R1, 0), (.R001, 1)]⟩
def s_85 : GuardedStackState StackMode TokR TokL := ⟨.mAR, [(.L1, 0)], [(.R1, 1), (.R001, 4), (.R1, 0), (.R001, 0)]⟩
def s_88 : GuardedStackState StackMode TokR TokL := ⟨.mER, [(.L01, 0)], [(.R001, 5), (.R1, 0), (.R001, 0)]⟩
def s_112 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L01, 0), (.L011, 2), (.L01, 0)], [(.R0, 0), (.R1, 1)]⟩
def s_136 : GuardedStackState StackMode TokR TokL := ⟨.mCL, [(.L1, 2), (.L011, 0), (.L01, 0)], [(.R0, 0), (.R1, 0), (.R001, 5), (.R0, 0), (.R1, 0)]⟩
def s_158 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L011, 3), (.L1, 0), (.L011, 4), (.L01, 0), (.L011, 0), (.L01, 0)], [(.R001, 0)]⟩
def s_159 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L1, 0), (.L011, 4), (.L01, 0), (.L011, 0), (.L01, 0)], [(.R001, 4)]⟩
def s_180 : GuardedStackState StackMode TokR TokL := ⟨.mBL, [(.L0, 0), (.L011, 3), (.L01, 0), (.L011, 0), (.L01, 0)], [(.R001, 8)]⟩

theorem orb_1 : iterGuardedStack stepStack735 1 s₀ = some s_1 := rfl
theorem orb_2 : iterGuardedStack stepStack735 2 s₀ = some s_2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iter_add, orb_1, Option.bind_some]; rfl
theorem orb_3 : iterGuardedStack stepStack735 3 s₀ = some s_3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iter_add, orb_2, Option.bind_some]; rfl
theorem orb_5 : iterGuardedStack stepStack735 5 s₀ = some s_5 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, iter_add, orb_3, Option.bind_some]; rfl
theorem orb_15 : iterGuardedStack stepStack735 15 s₀ = some s_15 := by
  rw [show (15 : ℕ) = 5 + 10 by rfl, iter_add, orb_5, Option.bind_some]; rfl
theorem orb_31 : iterGuardedStack stepStack735 31 s₀ = some s_31 := by
  rw [show (31 : ℕ) = 15 + 16 by rfl, iter_add, orb_15, Option.bind_some]; rfl
theorem orb_55 : iterGuardedStack stepStack735 55 s₀ = some s_55 := by
  rw [show (55 : ℕ) = 31 + 24 by rfl, iter_add, orb_31, Option.bind_some]; rfl
theorem orb_60 : iterGuardedStack stepStack735 60 s₀ = some s_60 := by
  rw [show (60 : ℕ) = 55 + 5 by rfl, iter_add, orb_55, Option.bind_some]; rfl
theorem orb_61 : iterGuardedStack stepStack735 61 s₀ = some s_61 := by
  rw [show (61 : ℕ) = 60 + 1 by rfl, iter_add, orb_60, Option.bind_some]; rfl
theorem orb_85 : iterGuardedStack stepStack735 85 s₀ = some s_85 := by
  rw [show (85 : ℕ) = 61 + 24 by rfl, iter_add, orb_61, Option.bind_some]; rfl
theorem orb_88 : iterGuardedStack stepStack735 88 s₀ = some s_88 := by
  rw [show (88 : ℕ) = 85 + 3 by rfl, iter_add, orb_85, Option.bind_some]; rfl
theorem orb_112 : iterGuardedStack stepStack735 112 s₀ = some s_112 := by
  rw [show (112 : ℕ) = 88 + 24 by rfl, iter_add, orb_88, Option.bind_some]; rfl
theorem orb_136 : iterGuardedStack stepStack735 136 s₀ = some s_136 := by
  rw [show (136 : ℕ) = 112 + 24 by rfl, iter_add, orb_112, Option.bind_some]; rfl
theorem orb_158 : iterGuardedStack stepStack735 158 s₀ = some s_158 := by
  rw [show (158 : ℕ) = 136 + 22 by rfl, iter_add, orb_136, Option.bind_some]; rfl
theorem orb_159 : iterGuardedStack stepStack735 159 s₀ = some s_159 := by
  rw [show (159 : ℕ) = 158 + 1 by rfl, iter_add, orb_158, Option.bind_some]; rfl
theorem orb_180 : iterGuardedStack stepStack735 180 s₀ = some s_180 := by
  rw [show (180 : ℕ) = 159 + 21 by rfl, iter_add, orb_159, Option.bind_some]; rfl

theorem init_valid_735 : evalOneSidedValid guardSpec735 s₀ = true := by decide
theorem init_compact_735 : s₀.L.length + s₀.R.length ≤ 6 := by decide

theorem init_reaches_one_sided_word_stack_system :
    (init []) [tm735]⊢⁺ evalStackCfg735 s₀ := by
  refine ⟨1, by decide, ?_⟩
  have h1 : step tm735 (init []) = some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
    change step tm735 ((default : zB) <{{0}} (default : zB)) = _
    have hstep : step tm735 (((0 : Fin 2) >> (default : zB)) <{{0}} (default : zB)) =
        some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
      simp [step, tm735, Tape.write, Tape.move]
    rwa [zero_cons_default_lb] at hstep
  have htot : multiStep tm735 (init []) 1 = some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) := by
    rw [multiStep_succ, h1, Option.bind_some]; exact multiStep_zero tm735 _
  simpa [s₀, evalStackCfg735, encGuardedHalf, specL, specR, list_pow_one_lb, ListBlank.append] using htot

theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokR TokL),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack735 n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAR => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mCL => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mBL => exact ⟨2, s_2, by decide, orb_2, rfl⟩
  | mER => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mDL => exact ⟨5, s_5, by decide, orb_5, rfl⟩

theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokR TokL),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack735 n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack735 n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨15, 88, s_15, s_88, by decide, by decide, by decide, orb_15, orb_88,
    by decide, by decide, by decide⟩

theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokR TokL),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack735 n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack735 n_nd2 s₀ = some s_nd2 ∧
      (match guardSpec735.dfa.side with
       | .leftSide =>
           2 ≤ s_nd1.L.length ∧
           12 ≤ guardedStackBitLen specL s_nd1.L ∧
           guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L
       | .rightSide =>
           2 ≤ s_nd1.R.length ∧
           12 ≤ guardedStackBitLen specR s_nd1.R ∧
           guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨31, 180, s_31, s_180, by decide, by decide, by decide, orb_31, orb_180,
    by decide, by decide, by decide⟩

theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokR TokL),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack735 k_orbL s₀ = some s_orbL ∧
      stepStack735 s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L011, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨158, s_158, s_159, by decide, orb_158, rfl,
    3, [(.L1, 0), (.L011, 4), (.L01, 0), (.L011, 0), (.L01, 0)], rfl, by decide, ⟨(.L011, 3), rfl⟩⟩

theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokR TokL),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack735 k_orbR s₀ = some s_orbR ∧
      stepStack735 s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨60, s_60, s_61, by decide, orb_60, rfl,
    3, [(.R1, 0), (.R0, 0), (.R1, 0), (.R001, 1)], rfl, by decide, ⟨(.R001, 3), rfl⟩⟩

-- ============================================================================
-- Section 4: Right `GuardedCoalescedWord` (`tR = .R001`, `TokR3`)
-- ============================================================================

private theorem list_pow_len {α : Type*} (w : List α) : ∀ n, (w ^ n).length = w.length * n
  | 0 => rfl
  | n + 1 => by
      change (w ++ w ^ n).length = w.length * (n + 1)
      rw [List.length_append, list_pow_len w n, Nat.mul_succ, Nat.add_comm]

private theorem len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by rw [list_pow_len]; simp
private theorem len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by rw [list_pow_len]; simp

private theorem getElem_pow0 (a i : ℕ) (hi : i < (([0] : List (Fin 2)) ^ a).length) :
    (([0] : List (Fin 2)) ^ a)[i]'hi = (0 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [len_pow0] at hi
  | succ a ih => cases i with | zero => rfl | succ i' => exact ih i' (by rw [len_pow0] at hi ⊢; omega)

private theorem getElem_pow1 (a i : ℕ) (hi : i < (([1] : List (Fin 2)) ^ a).length) :
    (([1] : List (Fin 2)) ^ a)[i]'hi = (1 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [len_pow1] at hi
  | succ a ih => cases i with | zero => rfl | succ i' => exact ih i' (by rw [len_pow1] at hi ⊢; omega)

private def rawNonTwR : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | (.R001, _) :: _ => []
  | (.R0, d) :: rest => (([0] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwR rest
  | (.R1, d) :: rest => (([1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwR rest

private lemma takeNonTwR_eq_take : ∀ (R : List (TokL × ℕ)) (cap : ℕ),
    takeNonTwPrefix specR .R001 R cap = (rawNonTwR R).take cap
  | [], cap => by cases cap <;> rfl
  | (.R001, _) :: _, cap => by cases cap <;> simp [takeNonTwPrefix, rawNonTwR, specR]
  | (.R0, d) :: rest, cap => by
      cases cap with
      | zero => rfl
      | succ c =>
          have hne : specR.word .R0 ≠ specR.word .R001 := by decide
          rw [takeNonTwPrefix]; swap; · exact Nat.succ_ne_zero c
          rw [if_pos hne]
          dsimp only [rawNonTwR]
          rw [takeNonTwR_eq_take rest]
          have hw : specR.word .R0 = [0] := rfl
          have hs : specR.stride .R0 = 1 := rfl
          have ho : specR.offset .R0 = 1 := rfl
          rw [hw, hs, ho, one_mul, List.take_append, List.length_take, len_pow0]
          have hmin : c + 1 - min (c + 1) (d + 1) = c + 1 - (d + 1) := by omega
          rw [hmin]
  | (.R1, d) :: rest, cap => by
      cases cap with
      | zero => rfl
      | succ c =>
          have hne : specR.word .R1 ≠ specR.word .R001 := by decide
          rw [takeNonTwPrefix]; swap; · exact Nat.succ_ne_zero c
          rw [if_pos hne]
          dsimp only [rawNonTwR]
          rw [takeNonTwR_eq_take rest]
          have hw : specR.word .R1 = [1] := rfl
          have hs : specR.stride .R1 = 1 := rfl
          have ho : specR.offset .R1 = 1 := rfl
          rw [hw, hs, ho, one_mul, List.take_append, List.length_take, len_pow1]
          have hmin : c + 1 - min (c + 1) (d + 1) = c + 1 - (d + 1) := by omega
          rw [hmin]

private lemma noFactor_of_take {w u : List (Fin 2)} {n : ℕ} (h : ¬ (u <:+: w)) :
    ¬ (u <:+: w.take n) := by
  intro ⟨p, q, hpq⟩
  exact h ⟨p, q ++ w.drop n, by rw [← List.append_assoc, hpq, List.take_append_drop]⟩

private lemma no001_rawNonTwR : ∀ {R : List (TokL × ℕ)}, validR R = true →
    ∀ (i : ℕ) (hi : i + 2 < (rawNonTwR R).length),
      ¬ ((rawNonTwR R)[i]'(by omega) = 0 ∧
         (rawNonTwR R)[i + 1]'(by omega) = 0 ∧
         (rawNonTwR R)[i + 2]'hi = 1)
  | [], _, _, hi, _ => by simp [rawNonTwR] at hi
  | (.R001, _) :: _, _, _, hi, _ => by simp [rawNonTwR] at hi
  | (.R1, d) :: rest, hv, i, hi, ⟨h0, h1, h2⟩ => by
      have heq : rawNonTwR ((.R1, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwR rest := rfl
      rcases Nat.lt_or_ge i (d + 1) with hlt | hge
      · have hb : (rawNonTwR ((.R1, d) :: rest))[i]'(by omega) = 1 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
        rw [hb] at h0; exact absurd h0 (by decide)
      · have hi' : (i - (d + 1)) + 2 < (rawNonTwR rest).length := by
          simp only [heq, List.length_append, len_pow1] at hi; omega
        have hidx : ∀ k (hk : i + k < (rawNonTwR ((.R1, d) :: rest)).length),
            (rawNonTwR ((.R1, d) :: rest))[i + k]'hk =
              (rawNonTwR rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow1] at hk; omega) := by
          intro k hk
          have hq : (rawNonTwR ((.R1, d) :: rest))[i + k]? = (rawNonTwR rest)[i - (d + 1) + k]? := by
            rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
              show i + k - (d + 1) = i - (d + 1) + k by omega]
          rw [List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow1] at hk; omega)] at hq
          exact Option.some.inj hq
        exact no001_rawNonTwR (validR_tail hv) (i - (d + 1)) hi'
          ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1, (hidx 2 hi).symm.trans h2⟩
  | (.R0, d) :: rest, hv, i, hi, ⟨h0, h1, h2⟩ => by
      have heq : rawNonTwR ((.R0, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) ++ rawNonTwR rest := rfl
      rcases Nat.lt_or_ge (i + 2) (d + 1) with hlt2 | hge2
      · have hb : (rawNonTwR ((.R0, d) :: rest))[i + 2]'hi = 0 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
        rw [hb] at h2; exact absurd h2 (by decide)
      · rcases Nat.lt_or_ge i (d + 1) with hlt0 | hge0
        · rcases Nat.lt_or_ge (i + 1) (d + 1) with hlt1 | hge1
          · cases d with
            | zero => omega
            | succ d' =>
                cases rest with
                | nil => simp [validR] at hv
                | cons r2 rs2 =>
                    rcases r2 with ⟨t2, _⟩
                    cases t2 with
                    | R0 => simp [validR] at hv
                    | R1 => simp [validR] at hv
                    | R001 => simp only [rawNonTwR, List.append_nil, len_pow0] at hi; omega
          · cases rest with
            | nil => simp [validR] at hv
            | cons r2 rs2 =>
                rcases r2 with ⟨t2, d2⟩
                cases t2 with
                | R0 => simp [validR] at hv
                | R001 => simp only [rawNonTwR, List.append_nil, len_pow0] at hi; omega
                | R1 =>
                    have hb : (rawNonTwR ((.R0, d) :: (.R1, d2) :: rs2))[i + 1]'(by omega) = 1 := by
                      have hq : (rawNonTwR ((.R0, d) :: (.R1, d2) :: rs2))[i + 1]? = some 1 := by
                        rw [heq, List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0,
                          show i + 1 - (d + 1) = 0 by omega]
                        simp only [rawNonTwR]
                        rw [List.getElem?_append_left (by rw [len_pow1]; omega),
                          List.getElem?_eq_getElem (by rw [len_pow1]; omega), getElem_pow1]
                      rw [List.getElem?_eq_getElem (by omega)] at hq
                      exact Option.some.inj hq
                    rw [hb] at h1; exact absurd h1 (by decide)
        · have hi' : (i - (d + 1)) + 2 < (rawNonTwR rest).length := by
            simp only [heq, List.length_append, len_pow0] at hi; omega
          have hidx : ∀ k (hk : i + k < (rawNonTwR ((.R0, d) :: rest)).length),
              (rawNonTwR ((.R0, d) :: rest))[i + k]'hk =
                (rawNonTwR rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow0] at hk; omega) := by
            intro k hk
            have hq : (rawNonTwR ((.R0, d) :: rest))[i + k]? = (rawNonTwR rest)[i - (d + 1) + k]? := by
              rw [heq, List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0,
                show i + k - (d + 1) = i - (d + 1) + k by omega]
            rw [List.getElem?_eq_getElem hk,
              List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow0] at hk; omega)] at hq
            exact Option.some.inj hq
          exact no001_rawNonTwR (validR_tail hv) (i - (d + 1)) hi'
            ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1, (hidx 2 hi).symm.trans h2⟩

theorem coalesced_word_R_of_validR : ∀ {R : List (TokL × ℕ)},
    validR R = true → GuardedCoalescedWord specR .R001 R
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_word_R_of_validR (validR_tail hv)⟩
      rw [takeNonTwR_eq_take]
      refine noFactor_of_take ?_
      intro ⟨p, q, hpq⟩
      have hinf : rawNonTwR (f :: rest) = p ++ ([0, 0, 1] : List (Fin 2)) ++ ([0, 0, 1] ++ q) := by
        have hw2 : (specR.word .R001) ^ 2 = ([0, 0, 1] ++ [0, 0, 1] : List (Fin 2)) := rfl
        rw [← hpq, hw2]; simp only [List.append_assoc]
      set i := p.length
      have hi : i + 2 < (rawNonTwR (f :: rest)).length := by
        rw [hinf]; simp only [List.length_append, List.length_cons, List.length_nil, i]; omega
      have hget : ∀ k (hk : k < 3), (rawNonTwR (f :: rest))[i + k]'(by omega) = ([0, 0, 1] : List (Fin 2))[k]'hk := by
        intro k hk
        have hq : (rawNonTwR (f :: rest))[i + k]? = some (([0, 0, 1] : List (Fin 2))[k]'hk) := by
          rw [hinf, List.append_assoc, List.getElem?_append_right (show i ≤ i + k by omega),
            show i + k - i = k by omega, List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem hk]
        rw [List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      exact no001_rawNonTwR hv i hi ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)⟩

theorem coalesced_word_R_all (s : GuardedStackState StackMode TokR TokL)
    (hv : evalOneSidedValid guardSpec735 s = true) : GuardedCoalescedWord specR .R001 s.R :=
  coalesced_word_R_of_validR (evalOneSidedValid_imp_validLR hv).2

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
