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

theorem step_sound_mBL (L : List ℕ) (R : List RTok)
    (hV : ValidSeg (.mBL, L, R)) :
    let s : SegState := (.mBL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | _ | _ | n36, L36⟩
  · refine ⟨evalCfg (.mCR, 0 :: [], R), ?_, Or.inl ⟨(.mCR, 0 :: [], R), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, _, hR⟩
      have hok : (modeOk .mCR (deltaL .s0 (.ql0)) ((qR R)) && lStepOk .s0 (.ql0)) = true := by
        generalize qR R = qr at *
        cases qr
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
      exact ⟨hm_out, ⟨hbl0, trivial⟩, hR⟩
  · rcases R with _ | ⟨tok37, R37⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L36 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · cases tok37
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 0 :: L36, (consRTok .r02 R37)), ?_, Or.inl ⟨(.mCR, 0 :: L36, (consRTok .r02 R37)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s0 ((qL L36))) (deltaRNorm .r02 (qR R37)) && lStepOk .s0 ((qL L36))) && rStepOkNorm .r02 (qR R37)) = true := by
            generalize qR R37 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R37 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
  · rcases R with _ | ⟨tok38, R38⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L36 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · cases tok38
      · refine ⟨evalCfg (.mCR, 1 :: L36, .r00 :: R38), ?_, Or.inl ⟨(.mCR, 1 :: L36, .r00 :: R38), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L36))) (deltaR .r00 ((qR R38))) && lStepOk .s1 ((qL L36))) && rStepOk .r00 ((qR R38))) = true := by
            generalize qR R38 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L36, (consRTok .r02 R38)), ?_, Or.inl ⟨(.mCR, 1 :: L36, (consRTok .r02 R38)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L36))) (deltaRNorm .r02 (qR R38)) && lStepOk .s1 ((qL L36))) && rStepOkNorm .r02 (qR R38)) = true := by
            generalize qR R38 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R38 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
  · rcases R with _ | ⟨tok39, R39⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L36 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · cases tok39
      · refine ⟨evalCfg (.mCR, 2 :: L36, .r00 :: R39), ?_, Or.inl ⟨(.mCR, 2 :: L36, .r00 :: R39), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s2 ((qL L36))) (deltaR .r00 ((qR R39))) && lStepOk .s2 ((qL L36))) && rStepOk .r00 ((qR R39))) = true := by
            generalize qR R39 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 2 :: L36, (consRTok .r02 R39)), ?_, Or.inl ⟨(.mCR, 2 :: L36, (consRTok .r02 R39)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s2 ((qL L36))) (deltaRNorm .r02 (qR R39)) && lStepOk .s2 ((qL L36))) && rStepOkNorm .r02 (qR R39)) = true := by
            generalize qR R39 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R39 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
  · rcases R with _ | ⟨tok40, R40⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L36 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · cases tok40
      · refine ⟨evalCfg (.mCR, 3 :: L36, .r00 :: R40), ?_, Or.inl ⟨(.mCR, 3 :: L36, .r00 :: R40), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L36))) (deltaR .r00 ((qR R40))) && lStepOk .s3 ((qL L36))) && rStepOk .r00 ((qR R40))) = true := by
            generalize qR R40 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 3 :: L36, (consRTok .r02 R40)), ?_, Or.inl ⟨(.mCR, 3 :: L36, (consRTok .r02 R40)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L36))) (deltaRNorm .r02 (qR R40)) && lStepOk .s3 ((qL L36))) && rStepOkNorm .r02 (qR R40)) = true := by
            generalize qR R40 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R40 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
  · rcases R with _ | ⟨tok41, R41⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L36 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · cases tok41
      · refine ⟨evalCfg (.mCR, (n36 + 4) :: L36, .r00 :: R41), ?_, Or.inl ⟨(.mCR, (n36 + 4) :: L36, .r00 :: R41), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L36))) (deltaR .r00 ((qR R41))) && lStepOk .s4 ((qL L36))) && rStepOk .r00 ((qR R41))) = true := by
            generalize qR R41 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, (n36 + 4) :: L36, (consRTok .r02 R41)), ?_, Or.inl ⟨(.mCR, (n36 + 4) :: L36, (consRTok .r02 R41)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L36))) (deltaRNorm .r02 (qR R41)) && lStepOk .s4 ((qL L36))) && rStepOkNorm .r02 (qR R41)) = true := by
            generalize qR R41 = qr at *
            generalize qL L36 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R41 = qr at *
        generalize qL L36 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)


end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
