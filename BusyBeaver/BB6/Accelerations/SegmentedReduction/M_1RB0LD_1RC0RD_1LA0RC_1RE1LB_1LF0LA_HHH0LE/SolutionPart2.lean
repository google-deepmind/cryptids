/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.SolutionPart0

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))
local macro "execute16" : tactic =>
  `(tactic| (execute; execute))

theorem step_sound_mCR_r00 (L : List ℕ) (R24 : List RTok)
    (hV : ValidSeg (.mCR, L, .r00 :: R24)) :
    let s : SegState := (.mCR, L, .r00 :: R24)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R24 with _ | ⟨tok25, R25⟩
  · rcases L with _ | ⟨_ | _ | _ | _ | n26, L26⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, _, ⟨hr1, _⟩⟩
      cases hM
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mBR, 2 :: L26, .r00 :: []), ?_, Or.inl ⟨(.mBR, 2 :: L26, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : ((modeOk .mBR (deltaL .s2 ((qL L26))) (deltaR .r00 (.qr0)) && lStepOk .s2 ((qL L26))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L26 = ql at *
          cases ql; all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mBR, 4 :: L26, .r00 :: []), ?_, Or.inl ⟨(.mBR, 4 :: L26, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : ((modeOk .mBR (deltaL .s4 ((qL L26))) (deltaR .r00 (.qr0)) && lStepOk .s4 ((qL L26))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L26 = ql at *
          cases ql; all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · refine ⟨evalCfg (.mBR, (n26 + 5) :: L26, .r00 :: []), ?_, Or.inl ⟨(.mBR, (n26 + 5) :: L26, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : ((modeOk .mBR (deltaL .s4 ((qL L26))) (deltaR .r00 (.qr0)) && lStepOk .s4 ((qL L26))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L26 = ql at *
          cases ql; all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
  · cases tok25
    · rcases L with _ | ⟨_ | _ | _ | _ | n27, L27⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L27 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 2 :: L27, .r10 :: R25), ?_, Or.inl ⟨(.mBR, 2 :: L27, .r10 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L27))) (deltaR .r10 ((qR R25))) && lStepOk .s2 ((qL L27))) && rStepOk .r10 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L27 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L27 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 4 :: L27, .r10 :: R25), ?_, Or.inl ⟨(.mBR, 4 :: L27, .r10 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L27))) (deltaR .r10 ((qR R25))) && lStepOk .s4 ((qL L27))) && rStepOk .r10 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L27 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n27 + 5) :: L27, .r10 :: R25), ?_, Or.inl ⟨(.mBR, (n27 + 5) :: L27, .r10 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L27))) (deltaR .r10 ((qR R25))) && lStepOk .s4 ((qL L27))) && rStepOk .r10 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L27 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n28, L28⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L28 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 2 :: L28, (consRTok .r11 R25)), ?_, Or.inl ⟨(.mBR, 2 :: L28, (consRTok .r11 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L28))) (deltaRNorm .r11 (qR R25)) && lStepOk .s2 ((qL L28))) && rStepOkNorm .r11 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L28 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L28 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 4 :: L28, (consRTok .r11 R25)), ?_, Or.inl ⟨(.mBR, 4 :: L28, (consRTok .r11 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L28))) (deltaRNorm .r11 (qR R25)) && lStepOk .s4 ((qL L28))) && rStepOkNorm .r11 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L28 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n28 + 5) :: L28, (consRTok .r11 R25)), ?_, Or.inl ⟨(.mBR, (n28 + 5) :: L28, (consRTok .r11 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L28))) (deltaRNorm .r11 (qR R25)) && lStepOk .s4 ((qL L28))) && rStepOkNorm .r11 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L28 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n29, L29⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L29 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 2 :: L29, (consRTok .r12 R25)), ?_, Or.inl ⟨(.mBR, 2 :: L29, (consRTok .r12 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L29))) (deltaRNorm .r12 (qR R25)) && lStepOk .s2 ((qL L29))) && rStepOkNorm .r12 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L29 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L29 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 4 :: L29, (consRTok .r12 R25)), ?_, Or.inl ⟨(.mBR, 4 :: L29, (consRTok .r12 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L29))) (deltaRNorm .r12 (qR R25)) && lStepOk .s4 ((qL L29))) && rStepOkNorm .r12 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L29 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n29 + 5) :: L29, (consRTok .r12 R25)), ?_, Or.inl ⟨(.mBR, (n29 + 5) :: L29, (consRTok .r12 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L29))) (deltaRNorm .r12 (qR R25)) && lStepOk .s4 ((qL L29))) && rStepOkNorm .r12 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L29 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n30, L30⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 1 :: L30, .r20 :: R25), ?_, Or.inl ⟨(.mBR, 1 :: L30, .r20 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s1 ((qL L30))) (deltaR .r20 ((qR R25))) && lStepOk .s1 ((qL L30))) && rStepOk .r20 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L30 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, 2 :: L30, .r20 :: R25), ?_, Or.inl ⟨(.mBR, 2 :: L30, .r20 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L30))) (deltaR .r20 ((qR R25))) && lStepOk .s2 ((qL L30))) && rStepOk .r20 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L30 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, 3 :: L30, .r20 :: R25), ?_, Or.inl ⟨(.mBR, 3 :: L30, .r20 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s3 ((qL L30))) (deltaR .r20 ((qR R25))) && lStepOk .s3 ((qL L30))) && rStepOk .r20 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L30 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, 4 :: L30, .r20 :: R25), ?_, Or.inl ⟨(.mBR, 4 :: L30, .r20 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L30))) (deltaR .r20 ((qR R25))) && lStepOk .s4 ((qL L30))) && rStepOk .r20 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L30 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n30 + 5) :: L30, .r20 :: R25), ?_, Or.inl ⟨(.mBR, (n30 + 5) :: L30, .r20 :: R25), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L30))) (deltaR .r20 ((qR R25))) && lStepOk .s4 ((qL L30))) && rStepOk .r20 ((qR R25))) = true := by
            generalize qR R25 = qr at *
            generalize qL L30 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n31, L31⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L31 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 2 :: L31, (consRTok .r21 R25)), ?_, Or.inl ⟨(.mBR, 2 :: L31, (consRTok .r21 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L31))) (deltaRNorm .r21 (qR R25)) && lStepOk .s2 ((qL L31))) && rStepOkNorm .r21 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L31 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L31 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 4 :: L31, (consRTok .r21 R25)), ?_, Or.inl ⟨(.mBR, 4 :: L31, (consRTok .r21 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L31))) (deltaRNorm .r21 (qR R25)) && lStepOk .s4 ((qL L31))) && rStepOkNorm .r21 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L31 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n31 + 5) :: L31, (consRTok .r21 R25)), ?_, Or.inl ⟨(.mBR, (n31 + 5) :: L31, (consRTok .r21 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L31))) (deltaRNorm .r21 (qR R25)) && lStepOk .s4 ((qL L31))) && rStepOkNorm .r21 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L31 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n32, L32⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L32 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 2 :: L32, (consRTok .r22 R25)), ?_, Or.inl ⟨(.mBR, 2 :: L32, (consRTok .r22 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L32))) (deltaRNorm .r22 (qR R25)) && lStepOk .s2 ((qL L32))) && rStepOkNorm .r22 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L32 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R25 = qr at *
        generalize qL L32 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 4 :: L32, (consRTok .r22 R25)), ?_, Or.inl ⟨(.mBR, 4 :: L32, (consRTok .r22 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L32))) (deltaRNorm .r22 (qR R25)) && lStepOk .s4 ((qL L32))) && rStepOkNorm .r22 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L32 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n32 + 5) :: L32, (consRTok .r22 R25)), ?_, Or.inl ⟨(.mBR, (n32 + 5) :: L32, (consRTok .r22 R25)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L32))) (deltaRNorm .r22 (qR R25)) && lStepOk .s4 ((qL L32))) && rStepOkNorm .r22 (qR R25)) = true := by
            generalize qR R25 = qr at *
            generalize qL L32 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R25 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R25 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R25 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)


theorem step_sound_mCR (L : List ℕ) (R : List RTok)
    (hV : ValidSeg (.mCR, L, R)) :
    let s : SegState := (.mCR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok24, R24⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
    rcases hV with ⟨hM, hL, _⟩
    generalize qL L = ql at *
    cases ql; all_goals (try cases hM)
    all_goals (cases hM)
  · cases tok24
    · exact step_sound_mCR_r00 L R24 hV
    · rcases L with _ | ⟨_ | _ | _ | _ | n33, L33⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R24 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R24 = qr at *
        generalize qL L33 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 2 :: L33, .r00 :: R24), ?_, Or.inl ⟨(.mBR, 2 :: L33, .r00 :: R24), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L33))) (deltaR .r00 ((qR R24))) && lStepOk .s2 ((qL L33))) && rStepOk .r00 ((qR R24))) = true := by
            generalize qR R24 = qr at *
            generalize qL L33 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R24 = qr at *
        generalize qL L33 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 4 :: L33, .r00 :: R24), ?_, Or.inl ⟨(.mBR, 4 :: L33, .r00 :: R24), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L33))) (deltaR .r00 ((qR R24))) && lStepOk .s4 ((qL L33))) && rStepOk .r00 ((qR R24))) = true := by
            generalize qR R24 = qr at *
            generalize qL L33 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n33 + 5) :: L33, .r00 :: R24), ?_, Or.inl ⟨(.mBR, (n33 + 5) :: L33, .r00 :: R24), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L33))) (deltaR .r00 ((qR R24))) && lStepOk .s4 ((qL L33))) && rStepOk .r00 ((qR R24))) = true := by
            generalize qR R24 = qr at *
            generalize qL L33 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n34, L34⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R24 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mBR, 1 :: L34, (consRTok .r01 R24)), ?_, Or.inl ⟨(.mBR, 1 :: L34, (consRTok .r01 R24)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s1 ((qL L34))) (deltaRNorm .r01 (qR R24)) && lStepOk .s1 ((qL L34))) && rStepOkNorm .r01 (qR R24)) = true := by
            generalize qR R24 = qr at *
            generalize qL L34 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, 2 :: L34, (consRTok .r01 R24)), ?_, Or.inl ⟨(.mBR, 2 :: L34, (consRTok .r01 R24)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s2 ((qL L34))) (deltaRNorm .r01 (qR R24)) && lStepOk .s2 ((qL L34))) && rStepOkNorm .r01 (qR R24)) = true := by
            generalize qR R24 = qr at *
            generalize qL L34 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, 3 :: L34, (consRTok .r01 R24)), ?_, Or.inl ⟨(.mBR, 3 :: L34, (consRTok .r01 R24)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s3 ((qL L34))) (deltaRNorm .r01 (qR R24)) && lStepOk .s3 ((qL L34))) && rStepOkNorm .r01 (qR R24)) = true := by
            generalize qR R24 = qr at *
            generalize qL L34 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, 4 :: L34, (consRTok .r01 R24)), ?_, Or.inl ⟨(.mBR, 4 :: L34, (consRTok .r01 R24)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L34))) (deltaRNorm .r01 (qR R24)) && lStepOk .s4 ((qL L34))) && rStepOkNorm .r01 (qR R24)) = true := by
            generalize qR R24 = qr at *
            generalize qL L34 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mBR, (n34 + 5) :: L34, (consRTok .r01 R24)), ?_, Or.inl ⟨(.mBR, (n34 + 5) :: L34, (consRTok .r01 R24)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBR (deltaL .s4 ((qL L34))) (deltaRNorm .r01 (qR R24)) && lStepOk .s4 ((qL L34))) && rStepOkNorm .r01 (qR R24)) = true := by
            generalize qR R24 = qr at *
            generalize qL L34 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases R24 with _ | ⟨tok35, R35⟩
      · refine ⟨evalCfg (.mBR, 0 :: L, .r00 :: []), ?_, Or.inl ⟨(.mBR, 0 :: L, .r00 :: []), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, _⟩⟩
          have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaR .r00 (.qr0)) && lStepOk .s0 ((qL L))) && rStepOk .r00 (.qr0)) = true := by
            generalize qL L = ql at *
            cases ql; all_goals (try cases hM)
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
      · cases tok35
        · refine ⟨evalCfg (.mBR, 0 :: L, .r10 :: R35), ?_, Or.inl ⟨(.mBR, 0 :: L, .r10 :: R35), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaR .r10 ((qR R35))) && lStepOk .s0 ((qL L))) && rStepOk .r10 ((qR R35))) = true := by
              generalize qR R35 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mBR, 0 :: L, (consRTok .r11 R35)), ?_, Or.inl ⟨(.mBR, 0 :: L, (consRTok .r11 R35)), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaRNorm .r11 (qR R35)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r11 (qR R35)) = true := by
              generalize qR R35 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mBR, 0 :: L, (consRTok .r12 R35)), ?_, Or.inl ⟨(.mBR, 0 :: L, (consRTok .r12 R35)), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaRNorm .r12 (qR R35)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r12 (qR R35)) = true := by
              generalize qR R35 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mBR, 0 :: L, .r20 :: R35), ?_, Or.inl ⟨(.mBR, 0 :: L, .r20 :: R35), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaR .r20 ((qR R35))) && lStepOk .s0 ((qL L))) && rStepOk .r20 ((qR R35))) = true := by
              generalize qR R35 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mBR, 0 :: L, (consRTok .r21 R35)), ?_, Or.inl ⟨(.mBR, 0 :: L, (consRTok .r21 R35)), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaRNorm .r21 (qR R35)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r21 (qR R35)) = true := by
              generalize qR R35 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mBR, 0 :: L, (consRTok .r22 R35)), ?_, Or.inl ⟨(.mBR, 0 :: L, (consRTok .r22 R35)), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaRNorm .r22 (qR R35)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r22 (qR R35)) = true := by
              generalize qR R35 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R35 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R35 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R35 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
    · refine ⟨evalCfg (.mBR, 0 :: L, .r00 :: R24), ?_, Or.inl ⟨(.mBR, 0 :: L, .r00 :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaR .r00 ((qR R24))) && lStepOk .s0 ((qL L))) && rStepOk .r00 ((qR R24))) = true := by
          generalize qR R24 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mBR, 0 :: L, (consRTok .r01 R24)), ?_, Or.inl ⟨(.mBR, 0 :: L, (consRTok .r01 R24)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .s0 ((qL L))) (deltaRNorm .r01 (qR R24)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r01 (qR R24)) = true := by
          generalize qR R24 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
      generalize qR R24 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
      generalize qR R24 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
      generalize qR R24 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)


end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
