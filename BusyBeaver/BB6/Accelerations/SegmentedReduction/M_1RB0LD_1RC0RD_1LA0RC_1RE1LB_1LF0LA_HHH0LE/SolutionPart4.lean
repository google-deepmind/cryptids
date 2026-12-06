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

theorem step_sound_mFL (L : List ℕ) (R : List RTok)
    (hV : ValidSeg (.mFL, L, R)) :
    let s : SegState := (.mFL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | _ | _ | n42, L42⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
    rcases hV with ⟨hM, _, hR⟩
    generalize qR R = qr at *
    cases qr
    all_goals (cases hM)
  · exact drain_mFL_zeros L42 R hV
  · rcases R with _ | ⟨tok44, R44⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L42 = ql at *
      cases ql; all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases hM)
    · cases tok44
      · refine ⟨evalCfg (.mBL, L42, .r00 :: .r10 :: R44), ?_, Or.inl ⟨(.mBL, L42, .r00 :: .r10 :: R44), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBL ((qL L42)) (deltaR .r00 (deltaR .r10 ((qR R44)))) && rStepOk .r10 ((qR R44))) && rStepOk .r00 (deltaR .r10 ((qR R44)))) = true := by
            generalize qR R44 = qr at *
            generalize qL L42 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, hL, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · refine ⟨evalCfg (.mBL, L42, .r00 :: (consRTok .r11 R44)), ?_, Or.inl ⟨(.mBL, L42, .r00 :: (consRTok .r11 R44)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBL ((qL L42)) (deltaR .r00 (deltaRNorm .r11 (qR R44))) && rStepOkNorm .r11 (qR R44)) && rStepOk .r00 (deltaRNorm .r11 (qR R44))) = true := by
            generalize qR R44 = qr at *
            generalize qL L42 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, hL, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · refine ⟨evalCfg (.mBL, L42, .r00 :: (consRTok .r12 R44)), ?_, Or.inl ⟨(.mBL, L42, .r00 :: (consRTok .r12 R44)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mBL ((qL L42)) (deltaR .r00 (deltaRNorm .r12 (qR R44))) && rStepOkNorm .r12 (qR R44)) && rStepOk .r00 (deltaRNorm .r12 (qR R44))) = true := by
            generalize qR R44 = qr at *
            generalize qL L42 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, hL, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R44 = qr at *
        generalize qL L42 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R44 = qr at *
        generalize qL L42 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R44 = qr at *
        generalize qL L42 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R44 = qr at *
        generalize qL L42 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R44 = qr at *
        generalize qL L42 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R44 = qr at *
        generalize qL L42 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
  · rcases L42 with _ | ⟨_ | _ | _ | _ | n45, L45⟩
    · refine ⟨evalCfg (.mFL, 0 :: [], (consRTok .r01 R)), ?_, Or.inl ⟨(.mFL, 0 :: [], (consRTok .r01 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, hR⟩
        have hok : ((modeOk .mFL (deltaL .s0 (.ql0)) (deltaRNorm .r01 (qR R)) && lStepOk .s0 (.ql0)) && rStepOkNorm .r01 (qR R)) = true := by
          generalize qR R = qr at *
          cases qr
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
      generalize qR R = qr at *
      generalize qL L45 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases qr)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mFL, 2 :: L45, (consRTok .r01 R)), ?_, Or.inl ⟨(.mFL, 2 :: L45, (consRTok .r01 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mFL (deltaL .s2 ((qL L45))) (deltaRNorm .r01 (qR R)) && lStepOk .s2 ((qL L45))) && rStepOkNorm .r01 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L45 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mFL, 3 :: L45, (consRTok .r01 R)), ?_, Or.inl ⟨(.mFL, 3 :: L45, (consRTok .r01 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mFL (deltaL .s3 ((qL L45))) (deltaRNorm .r01 (qR R)) && lStepOk .s3 ((qL L45))) && rStepOkNorm .r01 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L45 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mFL, 4 :: L45, (consRTok .r01 R)), ?_, Or.inl ⟨(.mFL, 4 :: L45, (consRTok .r01 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mFL (deltaL .s4 ((qL L45))) (deltaRNorm .r01 (qR R)) && lStepOk .s4 ((qL L45))) && rStepOkNorm .r01 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L45 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mFL, (n45 + 5) :: L45, (consRTok .r01 R)), ?_, Or.inl ⟨(.mFL, (n45 + 5) :: L45, (consRTok .r01 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mFL (deltaL .s4 ((qL L45))) (deltaRNorm .r01 (qR R)) && lStepOk .s4 ((qL L45))) && rStepOkNorm .r01 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L45 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
  · rcases L42 with _ | ⟨_ | _ | _ | _ | n46, L46⟩
    · refine ⟨evalCfg (.mBL, [], (consRTok .r02 R)), ?_, Or.inl ⟨(.mBL, [], (consRTok .r02 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, hR⟩
        have hok : (modeOk .mBL (.ql0) (deltaRNorm .r02 (qR R)) && rStepOkNorm .r02 (qR R)) = true := by
          generalize qR R = qr at *
          cases qr
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
      generalize qR R = qr at *
      generalize qL L46 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
      all_goals (cases qr)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, 2 :: L46, (consRTok .r02 R)), ?_, Or.inl ⟨(.mCR, 2 :: L46, (consRTok .r02 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mCR (deltaL .s2 ((qL L46))) (deltaRNorm .r02 (qR R)) && lStepOk .s2 ((qL L46))) && rStepOkNorm .r02 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L46 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, 3 :: L46, (consRTok .r02 R)), ?_, Or.inl ⟨(.mCR, 3 :: L46, (consRTok .r02 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mCR (deltaL .s3 ((qL L46))) (deltaRNorm .r02 (qR R)) && lStepOk .s3 ((qL L46))) && rStepOkNorm .r02 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L46 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, 4 :: L46, (consRTok .r02 R)), ?_, Or.inl ⟨(.mCR, 4 :: L46, (consRTok .r02 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mCR (deltaL .s4 ((qL L46))) (deltaRNorm .r02 (qR R)) && lStepOk .s4 ((qL L46))) && rStepOkNorm .r02 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L46 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (n46 + 5) :: L46, (consRTok .r02 R)), ?_, Or.inl ⟨(.mCR, (n46 + 5) :: L46, (consRTok .r02 R)), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, hR⟩
        have hok : ((modeOk .mCR (deltaL .s4 ((qL L46))) (deltaRNorm .r02 (qR R)) && lStepOk .s4 ((qL L46))) && rStepOkNorm .r02 (qR R)) = true := by
          generalize qR R = qr at *
          generalize qL L46 = ql at *
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM)
          all_goals (cases qr)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
  · refine ⟨evalCfg (.mBL, n42 :: L42, (consRTok .r02 R)), ?_, Or.inl ⟨(.mBL, n42 :: L42, (consRTok .r02 R)), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, hR⟩
      have hok : ((modeOk .mBL (deltaL (lSym n42) ((qL L42))) (deltaRNorm .r02 (qR R)) && lStepOk (lSym n42) ((qL L42))) && rStepOkNorm .r02 (qR R)) = true := by
        generalize qR R = qr at *
        generalize qL L42 = ql at *
        generalize lSym n42 = ls at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr)
        all_goals (cases ls)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
      exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩


end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
