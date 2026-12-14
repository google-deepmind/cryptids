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
# `lE` Step Soundness & Bounded Halting Branch Soundness (`SolutionPart6`) for `797:#676 / 608:#511`

Pure-kernel proofs (zero `sorry`, zero `set_option`, zero warnings) against locked `SolutionPart0`:
1. `step_sound_lE`: complete `evalOneSidedValid` invariance, `UnifiedJBLU`, `GSFinalStepDir`,
   and `tm676` `3`-step simulation across all `.lE` branches.
2. `halt_sound_tm676`: exact bounded halting branch fidelity (`step_none_halts` on `tm676`):
   - `.rA` on `(.RO, 0) :: Rt` halts in `1 ≤ 64` raw step (`A1 → 1RF`, `F0 = none`),
   - `.rD` on `(.RO, 1) :: Rt` halts in `2 ≤ 64` raw steps (`D1 → 1RA`, `A1 → 1RF`, `F0 = none`),
   - all other modes and branches are provably unreachable when `evalOneSidedValid guardSpec s = true`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE

/-! ### Private Local Validity & Step Helpers -/

private lemma checkWin_cons3_p6 {Tok : Type*}
    {w : (Tok × WordStackCountTag) → (Tok × WordStackCountTag) →
      Option (Tok × WordStackCountTag) → Bool}
    {f₁ f₂ : Tok × ℕ} {rest : List (Tok × ℕ)} :
    checkWordStackWindows w (f₁ :: f₂ :: rest) = true ↔
      w (f₁.1, tagWordStackCount f₁.2) (f₂.1, tagWordStackCount f₂.2)
        (rest.head?.map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      checkWordStackWindows w (f₂ :: rest) = true := by
  cases rest with
  | nil => simp [checkWordStackWindows]
  | cons f₃ rest' => simp [checkWordStackWindows, Bool.and_eq_true]

private lemma validR_pushRO_p6 (n : ℕ) {R : List (TokR × ℕ)} (hR : validR R) :
    validR (pushRO n R) := by
  cases n with
  | zero => exact hR
  | succ n =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO =>
        refine ⟨?_, ?_⟩
        · cases rest with
          | nil => rfl
          | cons f₂ rest₂ =>
            have h1 := (checkWin_cons3_p6.mp hR.1)
            rw [pushRO, checkWin_cons3_p6]
            refine ⟨?_, h1.2⟩
            rcases f₂ with ⟨t₂, d₂⟩
            cases t₂ <;> simp [winOkR] at h1 ⊢
        · cases rest with
          | nil => rfl
          | cons _ _ => simpa [pushRO, checkWordStackTail] using hR.2
      | RZ =>
        refine ⟨?_, ?_⟩
        · change checkWordStackWindows winOkR ((.RO, n) :: (.RZ, d) :: rest) = true
          rw [checkWin_cons3_p6]
          exact ⟨by simp [winOkR], hR.1⟩
        · simpa [pushRO, checkWordStackTail] using hR.2
      | RT =>
        refine ⟨?_, ?_⟩
        · change checkWordStackWindows winOkR ((.RO, n) :: (.RT, d) :: rest) = true
          rw [checkWin_cons3_p6]
          exact ⟨by simp [winOkR], hR.1⟩
        · simpa [pushRO, checkWordStackTail] using hR.2

private lemma validL_cons_LO_of_prev_p6 {prev : TokL × ℕ} {d : ℕ} {L : List (TokL × ℕ)}
    (hprev : validL (prev :: L)) (hne : ∀ c rest, L ≠ (.LO, c) :: rest) :
    validL ((.LO, d) :: L) := by
  have hL : validL L := validL_tail hprev
  refine ⟨?_, ?_⟩
  · cases L with
    | nil => rfl
    | cons f₂ rest =>
      rw [checkWin_cons3_p6]
      refine ⟨?_, hL.1⟩
      have hp := (checkWin_cons3_p6.mp hprev.1).1
      rcases f₂ with ⟨t₂, d₂⟩
      cases t₂ with
      | LO => exact absurd rfl (hne d₂ rest)
      | LW => rfl
      | LZ =>
        cases rest with
        | nil => rfl
        | cons f₃ rest₃ =>
          rcases f₃ with ⟨t₃, d₃⟩
          cases t₃ with
          | LZ | LW => rfl
          | LO =>
            rcases prev with ⟨tp, dp⟩
            cases tp <;> simp [winOkL, List.head?_cons, Option.map_some] at hp ⊢
            · exact hp
            · exact hp
  · cases L with
    | nil => rfl
    | cons _ _ => exact hL.2

private lemma validL_pushLO_of_prev_p6 {prev : TokL × ℕ} {n : ℕ} (hn : 1 ≤ n)
    {L : List (TokL × ℕ)} (hprev : validL (prev :: L)) :
    validL (pushLO n L) := by
  cases n with
  | zero => omega
  | succ k =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LO =>
        have hL : validL ((.LO, d) :: rest) := validL_tail hprev
        refine ⟨?_, ?_⟩
        · cases rest with
          | nil => rfl
          | cons f₂ rest₂ =>
            have h1 := checkWin_cons3_p6.mp hL.1
            rw [pushLO, checkWin_cons3_p6]
            refine ⟨?_, h1.2⟩
            rcases f₂ with ⟨t₂, d₂⟩
            cases t₂ with
            | LO => simp [winOkL] at h1
            | LW => rfl
            | LZ =>
              cases rest₂ with
              | nil => rfl
              | cons f₃ rest₃ =>
                rcases f₃ with ⟨t₃, d₃⟩
                cases t₃ with
                | LZ | LW => rfl
                | LO =>
                  simp [winOkL, List.head?_cons, Option.map_some] at h1 ⊢
                  exact h1.1
        · cases rest with
          | nil => rfl
          | cons _ _ => simpa [pushLO, checkWordStackTail] using hL.2
      | LZ =>
        simpa [pushLO] using validL_cons_LO_of_prev_p6 (d := k) hprev (by intro _ _; simp)
      | LW =>
        simpa [pushLO] using validL_cons_LO_of_prev_p6 (d := k) hprev (by intro _ _; simp)

private lemma pushRO_ge1_starts_RO_p6 {n : ℕ} (hn : 1 ≤ n) (R : List (TokR × ℕ)) :
    ∃ d rest, pushRO n R = (.RO, d) :: rest := by
  cases n with
  | zero => omega
  | succ k =>
    cases R with
    | nil => exact ⟨k, [], rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushRO]

private lemma dfaOkProp_rD_of_pushRO_p6 {n : ℕ} (hn : 1 ≤ n)
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    dfaOkProp .rD L (pushRO n R) := by
  obtain ⟨d, rest, hRO⟩ := pushRO_ge1_starts_RO_p6 hn R
  rw [hRO]
  refine ⟨fun hnot => absurd ⟨d, rest, rfl⟩ hnot, fun ⟨_, _, hrz⟩ => nomatch hrz⟩

private lemma tm676_lE_three_steps_p6 (l r : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} r) [tm676]⊢^{3}
      (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  have h1 := tm676_step_E1_left ((0 : Fin 2) >> (0 : Fin 2) >> l) r
  have h2 := tm676_step_B0_left ((0 : Fin 2) >> l) ((1 : Fin 2) >> r)
  have h3 := tm676_step_C0_left l ((1 : Fin 2) >> (1 : Fin 2) >> r)
  exact tm676_step_add (tm676_step_add h1 h2) h3

private lemma gsDir_lE_three_steps_p6 (l r : ListBlank (Fin 2)) :
    GSFinalStepDir tm676 (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} r) 3 Dir.right := by
  have h1 := tm676_step_E1_left ((0 : Fin 2) >> (0 : Fin 2) >> l) r
  have h2 := tm676_step_B0_left ((0 : Fin 2) >> l) ((1 : Fin 2) >> r)
  exact gsFinalStepDir_of_prefix (tm676_step_add h1 h2)
    (by simp [gsStepMoveDir, tm676, ListBlank.head_cons])

private lemma encR_pushRO_two_p6 (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRO 2 R) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R := by
  rw [encR_pushRO]; rfl

private lemma encL_LO0_LZ1_p6 (Lt2 : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LO, 0) :: (.LZ, 1) :: Lt2) =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL Lt2 := by
  rw [encL_LO_zero, encL_LZ_succ, encL_LZ_zero]

private lemma encL_LO0_LZge2_p6 (d₂ : ℕ) (Lt2 : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LO, 0) :: (.LZ, d₂ + 2) :: Lt2) =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.LZ, d₂) :: Lt2) := by
  rw [encL_LO_zero, encL_LZ_succ, encL_LZ_succ]

private lemma encL_LO0_LW_p6 (d₂ : ℕ) (Lt2 : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LO, 0) :: (.LW, d₂) :: Lt2) =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decLW d₂ Lt2)) := by
  rw [encL_LO_zero, ← encL_decLW]; rfl

private lemma encL_pushLO_one_p6 (Lt2 : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLO 1 Lt2) = (1 : Fin 2) >> encGuardedHalf specL Lt2 := by
  rw [encL_pushLO]; rfl

private lemma encL_pushLO_four_p6 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLO 4 L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
  rw [encL_pushLO]; rfl

/-! ### Exported Theorem 1: `step_sound_lE` -/

theorem step_sound_lE (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec ⟨.lE, L, R⟩ = true)
    (hs : stepStack ⟨.lE, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .lE) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .lE) L)
        (gsEffCushionLen specR (modePfxR .lE) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight .lE = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm676 (evalStackCfg ⟨.lE, L, R⟩) n Dir.left) ∧
      (modeIsRight .lE = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm676 (evalStackCfg ⟨.lE, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.lE, L, R⟩) [tm676]⊢^{n} evalStackCfg s') := by
  obtain ⟨_, hL, hR, hdfa⟩ := (evalOneSidedValid_iff ⟨.lE, L, R⟩).mp hv
  cases L with
  | nil => simp [stepStack] at hs
  | cons f₁ Lt =>
    rcases f₁ with ⟨t₁, d₁⟩
    cases t₁ with
    | LZ | LW => simp [stepStack] at hs
    | LO =>
      cases d₁ with
      | succ _ => simp [stepStack] at hs
      | zero =>
        cases Lt with
        | nil => simp [stepStack] at hs
        | cons f₂ Lt2 =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | LO => simp [stepStack] at hs
          | LZ =>
            cases d₂ with
            | zero => simp [stepStack] at hs
            | succ d₂' =>
              cases d₂' with
              | zero =>
                -- Case 1: L = (.LO, 0) :: (.LZ, 1) :: Lt2
                simp only [stepStack, Option.some.injEq] at hs
                subst hs
                have hvalidL' : validL (pushLO 1 Lt2) := validL_pushLO_of_prev_p6 (by omega) (validL_tail hL)
                have hvalidR' : validR (pushRO 2 R) := validR_pushRO_p6 2 hR
                have hheadL' : headOkL .rD ((pushLO 1 Lt2 |>.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
                  cases Lt2 with
                  | nil => rfl
                  | cons f₃ Lt3 =>
                    rcases f₃ with ⟨t₃, d₃⟩
                    cases t₃ with
                    | LZ | LW => rfl
                    | LO =>
                      have hwin := (checkWin_cons3_p6.mp (validL_tail hL).1).1
                      cases d₃ with
                      | zero => simp [winOkL, tagWordStackCount] at hwin
                      | succ d₃' =>
                        cases d₃' with
                        | zero => exact absurd rfl (hdfa Lt3)
                        | succ d₃'' =>
                          have h3 : 3 ≤ (tagWordStackCount (d₃'' + 2 + 1)).1.val := by
                            simp only [tagWordStackCount]; omega
                          simp [pushLO, headOkL, h3]
                have hval' : evalOneSidedValid guardSpec ⟨.rD, pushLO 1 Lt2, pushRO 2 R⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  exact ⟨hheadL', hvalidL', hvalidR', dfaOkProp_rD_of_pushRO_p6 (by omega) _ R⟩
                refine ⟨hval', 3, ?_, by simp [modeIsRight], fun _ _ => ?_, ?_⟩
                · have hHuL : HalfUpdate specL ((.LO, 0) :: (.LZ, 1) :: Lt2) (pushLO 1 Lt2) 3 1 false := by
                    cases Lt2 with
                    | nil =>
                      simpa [pushLO] using halfUpdate_prefix specL [(.LO, 0), (.LZ, 1)] [(.LO, 0)] []
                    | cons f₃ Lt3 =>
                      rcases f₃ with ⟨t₃, d₃⟩
                      cases t₃ with
                      | LO =>
                        have h := halfUpdate_peel specL [(.LO, 0), (.LZ, 1)] [] .LO d₃ (d₃ + 1) Lt3 (by decide)
                        have hpeel : decide (d₃ + 1 < d₃ ∧ 2 ≤ d₃) = false := by
                          simp only [decide_eq_false_iff_not]; omega
                        rw [hpeel] at h
                        simpa [pushLO, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          show d₃ - (d₃ + 1) = 0 by omega, show d₃ + 1 - d₃ = 1 by omega] using h
                      | LZ =>
                        simpa [pushLO] using halfUpdate_prefix specL [(.LO, 0), (.LZ, 1)] [(.LO, 0)] ((.LZ, d₃) :: Lt3)
                      | LW =>
                        simpa [pushLO] using halfUpdate_prefix specL [(.LO, 0), (.LZ, 1)] [(.LO, 0)] ((.LW, d₃) :: Lt3)
                  exact jblu_mk (by omega) hHuL (halfUpdate_pushRO 2 R) (by omega) (by omega)
                    (by simp) (by simp [modeIsRight]) (by simp) (by simp)
                · change GSFinalStepDir tm676 (encGuardedHalf specL ((.LO, 0) :: (.LZ, 1) :: Lt2) <{{4}} encGuardedHalf specR R) 3 Dir.right
                  rw [encL_LO0_LZ1_p6]
                  exact gsDir_lE_three_steps_p6 _ _
                · change (encGuardedHalf specL ((.LO, 0) :: (.LZ, 1) :: Lt2) <{{4}} encGuardedHalf specR R) [tm676]⊢^{3}
                    (encGuardedHalf specL (pushLO 1 Lt2) {{3}}> encGuardedHalf specR (pushRO 2 R))
                  rw [encL_LO0_LZ1_p6, encL_pushLO_one_p6, encR_pushRO_two_p6]
                  exact tm676_lE_three_steps_p6 _ _
              | succ d₂'' =>
                -- Case 2: L = (.LO, 0) :: (.LZ, d₂'' + 2) :: Lt2
                simp only [stepStack, Option.some.injEq] at hs
                subst hs
                have hLt2_no_LO : ∀ c rest, Lt2 ≠ (.LO, c) :: rest := by
                  intro c rest heq
                  subst heq
                  have hwin1 := (checkWin_cons3_p6.mp hL.1).1
                  have hwin2 := (checkWin_cons3_p6.mp (validL_tail hL).1).1
                  have hc2_ge2 : 2 ≤ (tagWordStackCount (d₂'' + 2)).1.val := by
                    simp only [tagWordStackCount]; omega
                  have hc2_ne0 : ((tagWordStackCount (d₂'' + 2)).1.val == 0) = false := by
                    simp only [beq_eq_false_iff_ne]; omega
                  have hc2_ne1 : ((tagWordStackCount (d₂'' + 2)).1.val == 1) = false := by
                    simp only [beq_eq_false_iff_ne]; omega
                  cases c with
                  | zero => simp [winOkL, tagWordStackCount] at hwin2
                  | succ c' =>
                    cases c' with
                    | zero =>
                      simp [winOkL, List.head?_cons, Option.map_some, tagWordStackCount] at hwin1
                      omega
                    | succ c'' =>
                      have hc3_ge2 : ¬ ((tagWordStackCount (c'' + 2)).1.val < 2) := by
                        simp only [tagWordStackCount]; omega
                      have hc3_ne0 : ((tagWordStackCount (c'' + 2)).1.val == 0) = false := by
                        simp only [beq_eq_false_iff_ne, tagWordStackCount]; omega
                      simp [winOkL, hc2_ne0, hc3_ne0, hc3_ge2] at hwin2
                have hvalidL' : validL ((.LO, 0) :: (.LZ, d₂'') :: Lt2) := by
                  have hLt2 : validL Lt2 := validL_tail (validL_tail hL)
                  cases Lt2 with
                  | nil => simp [validL, checkWordStackTail, tailOkL] at hL
                  | cons f₃ Lt3 =>
                    rcases f₃ with ⟨t₃, d₃⟩
                    cases t₃ with
                    | LO => exact absurd rfl (hLt2_no_LO d₃ Lt3)
                    | LZ =>
                      have hwin2 := (checkWin_cons3_p6.mp (validL_tail hL).1).1
                      simp [winOkL] at hwin2
                    | LW =>
                      refine ⟨?_, hL.2⟩
                      rw [checkWin_cons3_p6]
                      refine ⟨rfl, ?_⟩
                      rw [checkWin_cons3_p6]
                      refine ⟨?_, hLt2.1⟩
                      cases Lt3 <;> rfl
                have hval' : evalOneSidedValid guardSpec ⟨.rD, (.LO, 0) :: (.LZ, d₂'') :: Lt2, pushRO 2 R⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  exact ⟨rfl, hvalidL', validR_pushRO_p6 2 hR, dfaOkProp_rD_of_pushRO_p6 (by omega) _ R⟩
                refine ⟨hval', 3, ?_, by simp [modeIsRight], fun _ _ => ?_, ?_⟩
                · have hHuL := halfUpdate_peel specL [(.LO, 0)] [(.LO, 0)] .LZ (d₂'' + 2) d₂'' Lt2 (by decide)
                  have hpeel : decide (d₂'' < d₂'' + 2 ∧ 2 ≤ d₂'' + 2) = true := by
                    simp only [decide_eq_true_eq]; omega
                  rw [hpeel] at hHuL
                  have hHuL' : HalfUpdate specL ((.LO, 0) :: (.LZ, d₂'' + 2) :: Lt2) ((.LO, 0) :: (.LZ, d₂'') :: Lt2) 3 1 true := by
                    simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                      show d₂'' + 2 - d₂'' = 2 by omega, show d₂'' - (d₂'' + 2) = 0 by omega] using hHuL
                  have hcons : guardedStackBitLen specL ((.LO, 0) :: (.LZ, d₂'' + 2) :: Lt2) + guardedStackBitLen specR R ≤
                      guardedStackBitLen specL ((.LO, 0) :: (.LZ, d₂'') :: Lt2) + guardedStackBitLen specR (pushRO 2 R) := by
                    rw [bitLen_pushRO]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  exact jblu_mk (by omega) hHuL' (halfUpdate_pushRO 2 R) (by omega) (by omega)
                    (by simp) (by simp [modeIsRight]) (fun _ => Or.inr ⟨rfl, rfl, hcons⟩) (by simp)
                · change GSFinalStepDir tm676 (encGuardedHalf specL ((.LO, 0) :: (.LZ, d₂'' + 2) :: Lt2) <{{4}} encGuardedHalf specR R) 3 Dir.right
                  rw [encL_LO0_LZge2_p6]
                  exact gsDir_lE_three_steps_p6 _ _
                · change (encGuardedHalf specL ((.LO, 0) :: (.LZ, d₂'' + 2) :: Lt2) <{{4}} encGuardedHalf specR R) [tm676]⊢^{3}
                    (encGuardedHalf specL ((.LO, 0) :: (.LZ, d₂'') :: Lt2) {{3}}> encGuardedHalf specR (pushRO 2 R))
                  rw [encL_LO0_LZge2_p6, encL_LO_zero, encR_pushRO_two_p6]
                  exact tm676_lE_three_steps_p6 _ _
          | LW =>
            -- Case 3: L = (.LO, 0) :: (.LW, d₂) :: Lt2
            simp only [stepStack, Option.some.injEq] at hs
            subst hs
            have hvalidL' : validL (pushLO 4 (decLW d₂ Lt2)) := by
              cases d₂ with
              | zero =>
                simpa [decLW] using validL_pushLO_of_prev_p6 (by omega) (validL_tail hL)
              | succ d₂' =>
                have hdec : validL ((.LW, d₂') :: Lt2) := by
                  have htail := validL_tail hL
                  refine ⟨?_, ?_⟩
                  · cases Lt2 with
                    | nil => rfl
                    | cons f₃ Lt3 =>
                      have h1 := checkWin_cons3_p6.mp htail.1
                      rw [checkWin_cons3_p6]
                      refine ⟨?_, h1.2⟩
                      rcases f₃ with ⟨t₃, d₃⟩
                      cases t₃ with
                      | LW => simp [winOkL] at h1
                      | LO => rfl
                      | LZ =>
                        cases Lt3 with
                        | nil => rfl
                        | cons f₄ Lt4 =>
                          rcases f₄ with ⟨t₄, d₄⟩
                          cases t₄ with
                          | LZ | LW => rfl
                          | LO =>
                            simp [winOkL, List.head?_cons, Option.map_some] at h1 ⊢
                            exact h1.1
                  · cases Lt2 with
                    | nil => rfl
                    | cons _ _ => exact htail.2
                have hL' : validL ((.LO, 0) :: (.LW, d₂') :: Lt2) := by
                  refine ⟨?_, hdec.2⟩
                  rw [checkWin_cons3_p6]
                  exact ⟨rfl, hdec.1⟩
                simpa [decLW, pushLO] using validL_cons_LO_of_prev_p6 (d := 3) hL' (by intro _ _; simp)
            have hheadL' : headOkL .rD ((pushLO 4 (decLW d₂ Lt2) |>.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
              cases d₂ with
              | zero =>
                cases Lt2 with
                | nil => rfl
                | cons f₃ Lt3 =>
                  rcases f₃ with ⟨t₃, d₃⟩
                  cases t₃ with
                  | LZ | LW => rfl
                  | LO =>
                    have h3 : 3 ≤ (tagWordStackCount (d₃ + 4)).1.val := by
                      simp only [tagWordStackCount]; omega
                    simp [decLW, pushLO, headOkL, h3]
              | succ d₂' => rfl
            have hval' : evalOneSidedValid guardSpec ⟨.rD, pushLO 4 (decLW d₂ Lt2), pushRO 2 R⟩ = true := by
              rw [evalOneSidedValid_iff]
              exact ⟨hheadL', hvalidL', validR_pushRO_p6 2 hR, dfaOkProp_rD_of_pushRO_p6 (by omega) _ R⟩
            refine ⟨hval', 3, ?_, by simp [modeIsRight], fun _ _ => ?_, ?_⟩
            · cases d₂ with
              | zero =>
                have hHuL : HalfUpdate specL ((.LO, 0) :: (.LW, 0) :: Lt2) (pushLO 4 Lt2) 6 4 false := by
                  cases Lt2 with
                  | nil =>
                    simpa [pushLO] using halfUpdate_prefix specL [(.LO, 0), (.LW, 0)] [(.LO, 3)] []
                  | cons f₃ Lt3 =>
                    rcases f₃ with ⟨t₃, d₃⟩
                    cases t₃ with
                    | LO =>
                      have h := halfUpdate_peel specL [(.LO, 0), (.LW, 0)] [] .LO d₃ (d₃ + 4) Lt3 (by decide)
                      have hpeel : decide (d₃ + 4 < d₃ ∧ 2 ≤ d₃) = false := by
                        simp only [decide_eq_false_iff_not]; omega
                      rw [hpeel] at h
                      simpa [pushLO, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                        show d₃ - (d₃ + 4) = 0 by omega, show d₃ + 4 - d₃ = 4 by omega] using h
                    | LZ =>
                      simpa [pushLO] using halfUpdate_prefix specL [(.LO, 0), (.LW, 0)] [(.LO, 3)] ((.LZ, d₃) :: Lt3)
                    | LW =>
                      simpa [pushLO] using halfUpdate_prefix specL [(.LO, 0), (.LW, 0)] [(.LO, 3)] ((.LW, d₃) :: Lt3)
                exact jblu_mk (by omega) hHuL (halfUpdate_pushRO 2 R) (by omega) (by omega)
                  (by simp) (by simp [modeIsRight]) (by simp) (by simp)
              | succ d₂' =>
                have hHuL := halfUpdate_peel specL [(.LO, 0)] [(.LO, 3)] .LW (d₂' + 1) d₂' Lt2 (by decide)
                have hHuL' : HalfUpdate specL ((.LO, 0) :: (.LW, d₂' + 1) :: Lt2)
                    ((.LO, 3) :: (.LW, d₂') :: Lt2) 6 4 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) := by
                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                    show d₂' + 1 - d₂' = 1 by omega, show d₂' - (d₂' + 1) = 0 by omega] using hHuL
                have hcons : guardedStackBitLen specL ((.LO, 0) :: (.LW, d₂' + 1) :: Lt2) + guardedStackBitLen specR R ≤
                    guardedStackBitLen specL ((.LO, 3) :: (.LW, d₂') :: Lt2) + guardedStackBitLen specR (pushRO 2 R) := by
                  rw [bitLen_pushRO]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                exact jblu_mk (by omega) hHuL' (halfUpdate_pushRO 2 R) (by omega) (by omega)
                  (by simp) (by simp [modeIsRight]) (fun _ => Or.inr ⟨rfl, rfl, hcons⟩) (by simp)
            · change GSFinalStepDir tm676 (encGuardedHalf specL ((.LO, 0) :: (.LW, d₂) :: Lt2) <{{4}} encGuardedHalf specR R) 3 Dir.right
              rw [encL_LO0_LW_p6]
              exact gsDir_lE_three_steps_p6 _ _
            · change (encGuardedHalf specL ((.LO, 0) :: (.LW, d₂) :: Lt2) <{{4}} encGuardedHalf specR R) [tm676]⊢^{3}
                (encGuardedHalf specL (pushLO 4 (decLW d₂ Lt2)) {{3}}> encGuardedHalf specR (pushRO 2 R))
              rw [encL_LO0_LW_p6, encL_pushLO_four_p6, encR_pushRO_two_p6]
              exact tm676_lE_three_steps_p6 _ _

/-! ### Exported Theorem 2: `halt_sound_tm676` -/

private lemma stepRE_ne_none_p6 (L1 : List (TokL × ℕ)) {a : ℕ} {Rt : List (TokR × ℕ)}
    (hR : validR ((.RO, a) :: Rt)) : stepRE L1 Rt ≠ none := by
  intro hnone
  cases Rt with
  | nil => simp [stepRE] at hnone
  | cons f₂ Rt2 =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | RO =>
      have hwin := (checkWin_cons3_p6.mp hR.1).1
      simp [winOkR] at hwin
    | RT => cases d₂ <;> simp [stepRE] at hnone
    | RZ =>
      cases d₂ with
      | zero =>
        cases Rt2 with
        | nil =>
          have htail := (validR_tail hR).2
          simp [checkWordStackTail, tailOkR] at htail
        | cons f₃ Rt3 =>
          rcases f₃ with ⟨t₃, d₃⟩
          cases t₃ with
          | RO | RT => simp [stepRE] at hnone
          | RZ =>
            have hwin := (checkWin_cons3_p6.mp (validR_tail hR).1).1
            simp [winOkR] at hwin
      | succ d₂' =>
        cases d₂' with
        | zero => simp [stepRE] at hnone
        | succ d₂'' => cases d₂'' <;> simp [stepRE] at hnone

private lemma zero_cons_default_p6 :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i
  cases i with
  | zero => rfl
  | succ n =>
    simp only [ListBlank.nth_succ, ListBlank.tail_cons]
    rfl

private lemma encR_starts_zero_after_RO_p6 {a : ℕ} {Rt : List (TokR × ℕ)}
    (hR : validR ((.RO, a) :: Rt)) :
    ∃ r_tail : ListBlank (Fin 2), encGuardedHalf specR Rt = (0 : Fin 2) >> r_tail := by
  cases Rt with
  | nil => exact ⟨default, by rw [encR_nil, zero_cons_default_p6]⟩
  | cons f₂ Rt2 =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | RO =>
      have hwin := (checkWin_cons3_p6.mp hR.1).1
      simp [winOkR] at hwin
    | RZ =>
      refine ⟨encGuardedHalf specR (decRZ d₂ Rt2), ?_⟩
      exact (encR_decRZ d₂ Rt2).symm
    | RT =>
      refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decRT d₂ Rt2), ?_⟩
      rw [← encR_decRT]; rfl

theorem halt_sound_tm676 (s : GuardedStackState StackMode TokL TokR)
    (hs : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [tm676]⊢^{n_h} cfg_h) ∧ (step tm676 cfg_h).isNone := by
  obtain ⟨hheadL, _, hR, _⟩ := (evalOneSidedValid_iff s).mp hs
  rcases s with ⟨m, L, R⟩
  cases m with
  | rB =>
    exfalso
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | RT =>
        cases L with
        | nil => simp [stepStack] at hnone
        | cons fL _ => rcases fL with ⟨tL, _⟩; cases tL <;> simp [stepStack] at hnone
      | RO =>
        cases Rt with
        | nil => simp [stepStack] at hnone
        | cons f₂ Rt2 =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | RT | RO => simp [stepStack] at hnone
          | RZ =>
            cases d₂ with
            | zero => simp [stepStack] at hnone
            | succ d₂' =>
              cases d₂' with
              | zero => simp [stepStack] at hnone
              | succ d₂'' => cases d₂'' <;> simp [stepStack] at hnone
      | RZ =>
        cases d with
        | zero => simp [stepStack] at hnone
        | succ d' =>
          cases d' with
          | zero =>
            cases L with
            | nil => simp [stepStack] at hnone
            | cons fL _ => rcases fL with ⟨tL, _⟩; cases tL <;> simp [stepStack] at hnone
          | succ d'' =>
            cases d'' with
            | zero =>
              cases L with
              | nil => simp [stepStack] at hnone
              | cons fL _ => rcases fL with ⟨tL, _⟩; cases tL <;> simp [stepStack] at hnone
            | succ d''' =>
              cases L with
              | nil => simp [stepStack] at hnone
              | cons fL _ => rcases fL with ⟨tL, _⟩; cases tL <;> simp [stepStack] at hnone
  | lC =>
    exfalso
    cases L with
    | nil => simp [stepStack] at hnone
    | cons f Lt =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW =>
        cases R with
        | nil => simp [stepStack] at hnone
        | cons fR _ => rcases fR with ⟨tR, _⟩; cases tR <;> simp [stepStack] at hnone
      | LO =>
        cases Lt with
        | nil => simp [stepStack] at hnone
        | cons f₂ Lt2 =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | LW | LO => simp [stepStack] at hnone
          | LZ =>
            cases d₂ with
            | zero => simp [stepStack] at hnone
            | succ d₂' => cases d₂' <;> simp [stepStack] at hnone
      | LZ =>
        cases d with
        | zero => simp [stepStack] at hnone
        | succ d' =>
          cases d' with
          | zero =>
            cases R with
            | nil => simp [stepStack] at hnone
            | cons fR _ => rcases fR with ⟨tR, _⟩; cases tR <;> simp [stepStack] at hnone
          | succ _ => simp [stepStack] at hnone
  | lE =>
    exfalso
    cases L with
    | nil => simp [headOkL] at hheadL
    | cons f₁ Lt =>
      rcases f₁ with ⟨t₁, d₁⟩
      cases t₁ with
      | LZ | LW => simp [headOkL] at hheadL
      | LO =>
        cases Lt with
        | nil => simp [headOkL] at hheadL
        | cons f₂ Lt2 =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | LO => simp [headOkL] at hheadL
          | LW =>
            cases d₁ with
            | zero => simp [stepStack] at hnone
            | succ _ => simp [headOkL, tagWordStackCount] at hheadL
          | LZ =>
            cases d₁ with
            | succ _ => simp [headOkL, tagWordStackCount] at hheadL
            | zero =>
              cases d₂ with
              | zero => simp [headOkL, tagWordStackCount] at hheadL
              | succ d₂' => cases d₂' <;> simp [stepStack] at hnone
  | rA =>
    cases R with
    | nil => exfalso; simp [stepStack] at hnone
    | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | RZ => exfalso; cases d <;> simp [stepStack] at hnone
      | RT => exfalso; simp [stepStack] at hnone
      | RO =>
        cases d with
        | zero =>
          -- Halts in 1 step: A(1) -> 1RF, then F(0) = none
          obtain ⟨r_tail, hr⟩ := encR_starts_zero_after_RO_p6 hR
          refine ⟨1, ((1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> r_tail),
            by decide, ?_, tm676_halt_F0 _ _⟩
          change (encGuardedHalf specL L {{0}}> encGuardedHalf specR ((.RO, 0) :: Rt)) [tm676]⊢^{1} _
          rw [encR_RO_zero, hr]
          exact tm676_step_A1 _ _
        | succ d' =>
          exfalso
          cases d' with
          | zero =>
            simp only [stepStack] at hnone
            exact stepRE_ne_none_p6 (pushLO 2 L) hR hnone
          | succ _ => simp [stepStack] at hnone
  | rD =>
    cases R with
    | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | RO =>
        cases d with
        | zero => exfalso; simp [stepStack] at hnone
        | succ d' =>
          cases d' with
          | zero =>
            -- Halts in 2 steps: D(1) -> 1RA, A(1) -> 1RF, then F(0) = none
            obtain ⟨r_tail, hr⟩ := encR_starts_zero_after_RO_p6 hR
            refine ⟨2, ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{5}}> ((0 : Fin 2) >> r_tail),
              by decide, ?_, tm676_halt_F0 _ _⟩
            change (encGuardedHalf specL L {{3}}> encGuardedHalf specR ((.RO, 1) :: Rt)) [tm676]⊢^{2} _
            rw [encR_RO_succ, encR_RO_zero, hr]
            exact tm676_step_add (tm676_step_D1 _ _) (tm676_step_A1 _ _)
          | succ d'' =>
            exfalso
            cases d'' with
            | zero =>
              simp only [stepStack] at hnone
              exact stepRE_ne_none_p6 (pushLO 3 L) hR hnone
            | succ _ => simp [stepStack] at hnone
      | RZ | RT =>
        exfalso
        cases L with
        | nil => simp [headOkL] at hheadL
        | cons fL Lt =>
          rcases fL with ⟨tL, dL⟩
          cases tL with
          | LZ | LW => simp [headOkL] at hheadL
          | LO =>
            cases dL with
            | zero =>
              cases Lt with
              | nil => simp [stepStack] at hnone
              | cons f₂ Lt2 =>
                rcases f₂ with ⟨t₂, d₂⟩
                cases t₂ with
                | LZ => cases d₂ <;> simp [stepStack] at hnone
                | LO | LW => simp [stepStack] at hnone
            | succ dL' =>
              cases dL' with
              | zero => simp [headOkL, tagWordStackCount] at hheadL
              | succ dL'' =>
                cases dL'' with
                | zero => simp [headOkL, tagWordStackCount] at hheadL
                | succ _ =>
                  cases d <;> simp [stepStack] at hnone
    | nil =>
      exfalso
      cases L with
      | nil => simp [headOkL] at hheadL
      | cons fL Lt =>
        rcases fL with ⟨tL, dL⟩
        cases tL with
        | LZ | LW => simp [headOkL] at hheadL
        | LO =>
          cases dL with
          | zero =>
            cases Lt with
            | nil => simp [stepStack] at hnone
            | cons f₂ Lt2 =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | LZ => cases d₂ <;> simp [stepStack] at hnone
              | LO | LW => simp [stepStack] at hnone
          | succ dL' =>
            cases dL' with
            | zero => simp [headOkL, tagWordStackCount] at hheadL
            | succ dL'' =>
              cases dL'' with
              | zero => simp [headOkL, tagWordStackCount] at hheadL
              | succ _ => simp [stepStack] at hnone

end BusyBeaver.M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE
