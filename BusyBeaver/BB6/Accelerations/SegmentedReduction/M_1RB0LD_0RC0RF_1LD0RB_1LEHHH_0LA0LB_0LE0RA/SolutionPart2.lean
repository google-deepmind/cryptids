/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA.SolutionPart1

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA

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
local macro "execute32" : tactic =>
  `(tactic| (execute; execute; execute; execute))

theorem step_sub_mDL_5 (n23 : ℕ) (L81 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l00 :: L81), ((.z2, n23) :: R24))) :
    let s : SegState := (.mDL, (.l00 :: L81), ((.z2, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L81 with _ | ⟨tok81, L82⟩
  · refine ⟨evalCfg (.mCR, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mCR (.ql0) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hRf with ⟨hqi, hqo, hbr⟩
        rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
        try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok81
    · refine ⟨evalCfg (.mCR, .l00 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l00 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l01 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l01 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l02 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l02 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l10 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l10 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l10 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L82 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L82 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l20 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l20 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l20 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L82 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L82 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l30 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l30 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l30 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l31 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l31 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l31 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L82 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, .l50 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l50 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l50 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_6 (n23 : ℕ) (L81 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l01 :: L81), ((.z2, n23) :: R24))) :
    let s : SegState := (.mDL, (.l01 :: L81), ((.z2, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L81 with _ | ⟨tok95, L96⟩
  · refine ⟨evalCfg (.mEL, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mEL (.ql0) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hRf with ⟨hqi, hqo, hbr⟩
        rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
        try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok95
    · refine ⟨evalCfg (.mEL, .l10 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l10 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l10 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l11 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l11 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l11 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l12 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l12 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l12 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l12 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L96 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l30 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l30 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l30 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l40 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l40 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l40 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l31 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l31 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l31 ((qL L96))) (deltaR .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z1 .a0 (deltaR .z1 ac (qr))) = .qr20 ∧ (rStepOk .z1 ac (qr) && rStepOk .z1 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l50 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l50 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l50 ((qL L96))) (deltaR .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z1 .a0 (deltaR .z1 ac (qr))) = .qr20 ∧ (rStepOk .z1 ac (qr) && rStepOk .z1 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_7 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z2, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z2, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L81⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R24 = qr at *
    generalize aClass n23 = ac at *
    have hRf : (deltaR .z2 ac (qr) = .qr10) := by
      cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (first | exact rfl | cases hM)
    rw [hRf] at hM
    cases hM
  · cases tok2
    · exact step_sub_mDL_5 n23 L81 R24 hV
    · exact step_sub_mDL_6 n23 L81 R24 hV
    · refine ⟨evalCfg (.mEL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l00 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · exact drain_mDL_l10 L81 (((.z2, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L81 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L81 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L81 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L81 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L81 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_8 (n23 : ℕ) (L122 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l00 :: L122), ((.z3, n23) :: R24))) :
    let s : SegState := (.mDL, (.l00 :: L122), ((.z3, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L122 with _ | ⟨tok122, L123⟩
  · refine ⟨evalCfg (.mCR, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mCR (.ql0) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hRf with hcur | hRf
        · rcases hcur with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
        · rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok122
    · refine ⟨evalCfg (.mCR, .l00 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l00 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l01 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l01 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l02 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l02 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l10 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l10 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l10 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L123 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L123 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l20 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l20 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l20 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L123 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L123 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l30 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l30 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l30 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l31 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l31 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l31 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L123 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, .l50 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l50 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l50 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_9 (n23 : ℕ) (L122 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l01 :: L122), ((.z3, n23) :: R24))) :
    let s : SegState := (.mDL, (.l01 :: L122), ((.z3, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L122 with _ | ⟨tok136, L137⟩
  · refine ⟨evalCfg (.mEL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mEL (.ql0) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hRf with hcur | hRf
        · rcases hcur with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
        · rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok136
    · refine ⟨evalCfg (.mEL, .l10 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l10 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l10 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l11 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l11 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l11 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l12 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l12 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l12 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l12 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L137 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l30 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l30 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l30 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l40 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l40 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l40 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l31 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l31 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l31 ((qL L137))) (deltaR .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l50 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l50 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l50 ((qL L137))) (deltaR .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_10 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z3, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z3, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L122⟩
  · refine ⟨evalCfg (.mAL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases hM
        · rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok2
    · exact step_sub_mDL_8 n23 L122 R24 hV
    · exact step_sub_mDL_9 n23 L122 R24 hV
    · refine ⟨evalCfg (.mEL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l00 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · exact drain_mDL_l10 L122 (((.z3, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L122 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L122 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L122 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L122 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L122 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sound_mDL (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mDL, L, R)) :
    let s : SegState := (.mDL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n23⟩, R24⟩
  · exact step_sub_mDL_0 L hV
  · cases s1
    · exact step_sub_mDL_3 n23 L R24 hV
    · exact step_sub_mDL_4 n23 L R24 hV
    · exact step_sub_mDL_7 n23 L R24 hV
    · exact step_sub_mDL_10 n23 L R24 hV


end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
