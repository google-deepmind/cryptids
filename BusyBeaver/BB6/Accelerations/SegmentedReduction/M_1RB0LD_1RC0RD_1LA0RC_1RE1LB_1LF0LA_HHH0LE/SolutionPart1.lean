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

theorem step_sound_mBR_r00 (L : List ℕ) (R10 : List RTok)
    (hV : ValidSeg (.mBR, L, .r00 :: R10)) :
    let s : SegState := (.mBR, L, .r00 :: R10)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R10 with _ | ⟨tok11, R11⟩
  · refine ⟨evalCfg (.mFL, 0 :: L, .r00 :: []), ?_, Or.inl ⟨(.mFL, 0 :: L, .r00 :: []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, _⟩⟩
      have hok : ((modeOk .mFL (deltaL .s0 ((qL L))) (deltaR .r00 (.qr0)) && lStepOk .s0 ((qL L))) && rStepOk .r00 (.qr0)) = true := by
        generalize qL L = ql at *
        cases ql; all_goals (try cases hM)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
      exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
  · cases tok11
    · rcases L with _ | ⟨_ | _ | _ | _ | n12, L12⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 1 :: L12, (consRTok .r01 R11)), ?_, Or.inl ⟨(.mFL, 1 :: L12, (consRTok .r01 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mFL (deltaL .s1 ((qL L12))) (deltaRNorm .r01 (qR R11)) && lStepOk .s1 ((qL L12))) && rStepOkNorm .r01 (qR R11)) = true := by
            generalize qR R11 = qr at *
            generalize qL L12 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L12 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 3 :: L12, (consRTok .r01 R11)), ?_, Or.inl ⟨(.mFL, 3 :: L12, (consRTok .r01 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mFL (deltaL .s3 ((qL L12))) (deltaRNorm .r01 (qR R11)) && lStepOk .s3 ((qL L12))) && rStepOkNorm .r01 (qR R11)) = true := by
            generalize qR R11 = qr at *
            generalize qL L12 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L12 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, (n12 + 5) :: L12, (consRTok .r01 R11)), ?_, Or.inl ⟨(.mFL, (n12 + 5) :: L12, (consRTok .r01 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mFL (deltaL .s4 ((qL L12))) (deltaRNorm .r01 (qR R11)) && lStepOk .s4 ((qL L12))) && rStepOkNorm .r01 (qR R11)) = true := by
            generalize qR R11 = qr at *
            generalize qL L12 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n13, L13⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 1 :: L13, (consRTok .r02 R11)), ?_, Or.inl ⟨(.mFL, 1 :: L13, (consRTok .r02 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mFL (deltaL .s1 ((qL L13))) (deltaRNorm .r02 (qR R11)) && lStepOk .s1 ((qL L13))) && rStepOkNorm .r02 (qR R11)) = true := by
            generalize qR R11 = qr at *
            generalize qL L13 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L13 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 3 :: L13, (consRTok .r02 R11)), ?_, Or.inl ⟨(.mFL, 3 :: L13, (consRTok .r02 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mFL (deltaL .s3 ((qL L13))) (deltaRNorm .r02 (qR R11)) && lStepOk .s3 ((qL L13))) && rStepOkNorm .r02 (qR R11)) = true := by
            generalize qR R11 = qr at *
            generalize qL L13 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L13 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, (n13 + 5) :: L13, (consRTok .r02 R11)), ?_, Or.inl ⟨(.mFL, (n13 + 5) :: L13, (consRTok .r02 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : ((modeOk .mFL (deltaL .s4 ((qL L13))) (deltaRNorm .r02 (qR R11)) && lStepOk .s4 ((qL L13))) && rStepOkNorm .r02 (qR R11)) = true := by
            generalize qR R11 = qr at *
            generalize qL L13 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R11 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)
    · rcases L with _ | ⟨_ | _ | _ | _ | n14, L14⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 1 :: L14, .r00 :: .r00 :: R11), ?_, Or.inl ⟨(.mFL, 1 :: L14, .r00 :: .r00 :: R11), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s1 ((qL L14))) (deltaR .r00 (deltaR .r00 ((qR R11)))) && lStepOk .s1 ((qL L14))) && rStepOk .r00 ((qR R11))) && rStepOk .r00 (deltaR .r00 ((qR R11)))) = true := by
            generalize qR R11 = qr at *
            generalize qL L14 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L14 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 3 :: L14, .r00 :: .r00 :: R11), ?_, Or.inl ⟨(.mFL, 3 :: L14, .r00 :: .r00 :: R11), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s3 ((qL L14))) (deltaR .r00 (deltaR .r00 ((qR R11)))) && lStepOk .s3 ((qL L14))) && rStepOk .r00 ((qR R11))) && rStepOk .r00 (deltaR .r00 ((qR R11)))) = true := by
            generalize qR R11 = qr at *
            generalize qL L14 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L14 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, (n14 + 5) :: L14, .r00 :: .r00 :: R11), ?_, Or.inl ⟨(.mFL, (n14 + 5) :: L14, .r00 :: .r00 :: R11), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s4 ((qL L14))) (deltaR .r00 (deltaR .r00 ((qR R11)))) && lStepOk .s4 ((qL L14))) && rStepOk .r00 ((qR R11))) && rStepOk .r00 (deltaR .r00 ((qR R11)))) = true := by
            generalize qR R11 = qr at *
            generalize qL L14 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n15, L15⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 1 :: L15, .r00 :: (consRTok .r01 R11)), ?_, Or.inl ⟨(.mFL, 1 :: L15, .r00 :: (consRTok .r01 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s1 ((qL L15))) (deltaR .r00 (deltaRNorm .r01 (qR R11))) && lStepOk .s1 ((qL L15))) && rStepOkNorm .r01 (qR R11)) && rStepOk .r00 (deltaRNorm .r01 (qR R11))) = true := by
            generalize qR R11 = qr at *
            generalize qL L15 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L15 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 3 :: L15, .r00 :: (consRTok .r01 R11)), ?_, Or.inl ⟨(.mFL, 3 :: L15, .r00 :: (consRTok .r01 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s3 ((qL L15))) (deltaR .r00 (deltaRNorm .r01 (qR R11))) && lStepOk .s3 ((qL L15))) && rStepOkNorm .r01 (qR R11)) && rStepOk .r00 (deltaRNorm .r01 (qR R11))) = true := by
            generalize qR R11 = qr at *
            generalize qL L15 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L15 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, (n15 + 5) :: L15, .r00 :: (consRTok .r01 R11)), ?_, Or.inl ⟨(.mFL, (n15 + 5) :: L15, .r00 :: (consRTok .r01 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s4 ((qL L15))) (deltaR .r00 (deltaRNorm .r01 (qR R11))) && lStepOk .s4 ((qL L15))) && rStepOkNorm .r01 (qR R11)) && rStepOk .r00 (deltaRNorm .r01 (qR R11))) = true := by
            generalize qR R11 = qr at *
            generalize qL L15 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n16, L16⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 1 :: L16, .r00 :: (consRTok .r02 R11)), ?_, Or.inl ⟨(.mFL, 1 :: L16, .r00 :: (consRTok .r02 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s1 ((qL L16))) (deltaR .r00 (deltaRNorm .r02 (qR R11))) && lStepOk .s1 ((qL L16))) && rStepOkNorm .r02 (qR R11)) && rStepOk .r00 (deltaRNorm .r02 (qR R11))) = true := by
            generalize qR R11 = qr at *
            generalize qL L16 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L16 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, 3 :: L16, .r00 :: (consRTok .r02 R11)), ?_, Or.inl ⟨(.mFL, 3 :: L16, .r00 :: (consRTok .r02 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s3 ((qL L16))) (deltaR .r00 (deltaRNorm .r02 (qR R11))) && lStepOk .s3 ((qL L16))) && rStepOkNorm .r02 (qR R11)) && rStepOk .r00 (deltaRNorm .r02 (qR R11))) = true := by
            generalize qR R11 = qr at *
            generalize qL L16 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        generalize qR R11 = qr at *
        generalize qL L16 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mFL, (n16 + 5) :: L16, .r00 :: (consRTok .r02 R11)), ?_, Or.inl ⟨(.mFL, (n16 + 5) :: L16, .r00 :: (consRTok .r02 R11)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          have hok : (((modeOk .mFL (deltaL .s4 ((qL L16))) (deltaR .r00 (deltaRNorm .r02 (qR R11))) && lStepOk .s4 ((qL L16))) && rStepOkNorm .r02 (qR R11)) && rStepOk .r00 (deltaRNorm .r02 (qR R11))) = true := by
            generalize qR R11 = qr at *
            generalize qL L16 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hm_out, hbl0⟩, hbr0⟩, hbr1⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R11 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R11 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R11 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
      all_goals (cases hM)


theorem step_sound_mBR (L : List ℕ) (R : List RTok)
    (hV : ValidSeg (.mBR, L, R)) :
    let s : SegState := (.mBR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok10, R10⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
    rcases hV with ⟨hM, hL, _⟩
    generalize qL L = ql at *
    cases ql; all_goals (try cases hM)
    all_goals (cases hM)
  · cases tok10
    · exact step_sound_mBR_r00 L R10 hV
    · rcases R10 with _ | ⟨tok17, R17⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, _⟩⟩
        generalize qL L = ql at *
        cases ql; all_goals (try cases hM)
        all_goals (cases hM)
      · cases tok17
        · refine ⟨evalCfg (.mFL, 0 :: L, .r10 :: R17), ?_, Or.inl ⟨(.mFL, 0 :: L, .r10 :: R17), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mFL (deltaL .s0 ((qL L))) (deltaR .r10 ((qR R17))) && lStepOk .s0 ((qL L))) && rStepOk .r10 ((qR R17))) = true := by
              generalize qR R17 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mFL, 0 :: L, (consRTok .r11 R17)), ?_, Or.inl ⟨(.mFL, 0 :: L, (consRTok .r11 R17)), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mFL (deltaL .s0 ((qL L))) (deltaRNorm .r11 (qR R17)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r11 (qR R17)) = true := by
              generalize qR R17 = qr at *
              generalize qL L = ql at *
              cases ql; all_goals (try cases hM)
              all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
              all_goals (first | rfl | cases hM)
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
            simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
            exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
        · refine ⟨evalCfg (.mFL, 0 :: L, (consRTok .r12 R17)), ?_, Or.inl ⟨(.mFL, 0 :: L, (consRTok .r12 R17)), ?_, rfl⟩⟩
          · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
            rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
            have hok : ((modeOk .mFL (deltaL .s0 ((qL L))) (deltaRNorm .r12 (qR R17)) && lStepOk .s0 ((qL L))) && rStepOkNorm .r12 (qR R17)) = true := by
              generalize qR R17 = qr at *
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
          generalize qR R17 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R17 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R17 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R17 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R17 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, hL, ⟨hr1, ⟨hr2, hR⟩⟩⟩
          generalize qR R17 = qr at *
          generalize qL L = ql at *
          cases ql; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1))
          all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
      rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      generalize qL L = ql at *
      cases ql; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · rcases L with _ | ⟨_ | _ | _ | _ | n18, L18⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L18, .r00 :: R10), ?_, Or.inl ⟨(.mCR, 1 :: L18, .r00 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L18))) (deltaR .r00 ((qR R10))) && lStepOk .s1 ((qL L18))) && rStepOk .r00 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L18 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L18 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 3 :: L18, .r00 :: R10), ?_, Or.inl ⟨(.mCR, 3 :: L18, .r00 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L18))) (deltaR .r00 ((qR R10))) && lStepOk .s3 ((qL L18))) && rStepOk .r00 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L18 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L18 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, (n18 + 5) :: L18, .r00 :: R10), ?_, Or.inl ⟨(.mCR, (n18 + 5) :: L18, .r00 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L18))) (deltaR .r00 ((qR R10))) && lStepOk .s4 ((qL L18))) && rStepOk .r00 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L18 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n19, L19⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L19, (consRTok .r01 R10)), ?_, Or.inl ⟨(.mCR, 1 :: L19, (consRTok .r01 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L19))) (deltaRNorm .r01 (qR R10)) && lStepOk .s1 ((qL L19))) && rStepOkNorm .r01 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L19 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L19 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 3 :: L19, (consRTok .r01 R10)), ?_, Or.inl ⟨(.mCR, 3 :: L19, (consRTok .r01 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L19))) (deltaRNorm .r01 (qR R10)) && lStepOk .s3 ((qL L19))) && rStepOkNorm .r01 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L19 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L19 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, (n19 + 5) :: L19, (consRTok .r01 R10)), ?_, Or.inl ⟨(.mCR, (n19 + 5) :: L19, (consRTok .r01 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L19))) (deltaRNorm .r01 (qR R10)) && lStepOk .s4 ((qL L19))) && rStepOkNorm .r01 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L19 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n20, L20⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L20, (consRTok .r02 R10)), ?_, Or.inl ⟨(.mCR, 1 :: L20, (consRTok .r02 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L20))) (deltaRNorm .r02 (qR R10)) && lStepOk .s1 ((qL L20))) && rStepOkNorm .r02 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L20 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L20 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 3 :: L20, (consRTok .r02 R10)), ?_, Or.inl ⟨(.mCR, 3 :: L20, (consRTok .r02 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L20))) (deltaRNorm .r02 (qR R10)) && lStepOk .s3 ((qL L20))) && rStepOkNorm .r02 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L20 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L20 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, (n20 + 5) :: L20, (consRTok .r02 R10)), ?_, Or.inl ⟨(.mCR, (n20 + 5) :: L20, (consRTok .r02 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L20))) (deltaRNorm .r02 (qR R10)) && lStepOk .s4 ((qL L20))) && rStepOkNorm .r02 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L20 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n21, L21⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L21, .r10 :: R10), ?_, Or.inl ⟨(.mCR, 1 :: L21, .r10 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L21))) (deltaR .r10 ((qR R10))) && lStepOk .s1 ((qL L21))) && rStepOk .r10 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L21 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mCR, 2 :: L21, .r10 :: R10), ?_, Or.inl ⟨(.mCR, 2 :: L21, .r10 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s2 ((qL L21))) (deltaR .r10 ((qR R10))) && lStepOk .s2 ((qL L21))) && rStepOk .r10 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L21 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mCR, 3 :: L21, .r10 :: R10), ?_, Or.inl ⟨(.mCR, 3 :: L21, .r10 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L21))) (deltaR .r10 ((qR R10))) && lStepOk .s3 ((qL L21))) && rStepOk .r10 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L21 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mCR, 4 :: L21, .r10 :: R10), ?_, Or.inl ⟨(.mCR, 4 :: L21, .r10 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L21))) (deltaR .r10 ((qR R10))) && lStepOk .s4 ((qL L21))) && rStepOk .r10 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L21 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · refine ⟨evalCfg (.mCR, (n21 + 5) :: L21, .r10 :: R10), ?_, Or.inl ⟨(.mCR, (n21 + 5) :: L21, .r10 :: R10), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L21))) (deltaR .r10 ((qR R10))) && lStepOk .s4 ((qL L21))) && rStepOk .r10 ((qR R10))) = true := by
            generalize qR R10 = qr at *
            generalize qL L21 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n22, L22⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L22, (consRTok .r11 R10)), ?_, Or.inl ⟨(.mCR, 1 :: L22, (consRTok .r11 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L22))) (deltaRNorm .r11 (qR R10)) && lStepOk .s1 ((qL L22))) && rStepOkNorm .r11 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L22 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L22 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 3 :: L22, (consRTok .r11 R10)), ?_, Or.inl ⟨(.mCR, 3 :: L22, (consRTok .r11 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L22))) (deltaRNorm .r11 (qR R10)) && lStepOk .s3 ((qL L22))) && rStepOkNorm .r11 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L22 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L22 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, (n22 + 5) :: L22, (consRTok .r11 R10)), ?_, Or.inl ⟨(.mCR, (n22 + 5) :: L22, (consRTok .r11 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L22))) (deltaRNorm .r11 (qR R10)) && lStepOk .s4 ((qL L22))) && rStepOkNorm .r11 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L22 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | n23, L23⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 1 :: L23, (consRTok .r12 R10)), ?_, Or.inl ⟨(.mCR, 1 :: L23, (consRTok .r12 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s1 ((qL L23))) (deltaRNorm .r12 (qR R10)) && lStepOk .s1 ((qL L23))) && rStepOkNorm .r12 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L23 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L23 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, 3 :: L23, (consRTok .r12 R10)), ?_, Or.inl ⟨(.mCR, 3 :: L23, (consRTok .r12 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s3 ((qL L23))) (deltaRNorm .r12 (qR R10)) && lStepOk .s3 ((qL L23))) && rStepOkNorm .r12 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L23 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        generalize qR R10 = qr at *
        generalize qL L23 = ql at *
        cases ql; all_goals (try cases hl1); all_goals (try cases hM)
        all_goals (cases qr; all_goals (try cases hr1))
        all_goals (cases hM)
      · refine ⟨evalCfg (.mCR, (n23 + 5) :: L23, (consRTok .r12 R10)), ?_, Or.inl ⟨(.mCR, (n23 + 5) :: L23, (consRTok .r12 R10)), ?_, rfl⟩⟩
        · simp only [evalCfg, evalSegCfg, applyView, encRight_consRTok, encLeft, encRight, oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV
          rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
          have hok : ((modeOk .mCR (deltaL .s4 ((qL L23))) (deltaRNorm .r12 (qR R10)) && lStepOk .s4 ((qL L23))) && rStepOkNorm .r12 (qR R10)) = true := by
            generalize qR R10 = qr at *
            generalize qL L23 = ql at *
            cases ql; all_goals (try cases hl1); all_goals (try cases hM)
            all_goals (cases qr; all_goals (try cases hr1))
            all_goals (first | rfl | cases hM)
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
          simp only [ValidSeg, ValidL, ValidR, qL, qR, lSym, qR_consRTok, validR_consRTok]
          exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩


end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
