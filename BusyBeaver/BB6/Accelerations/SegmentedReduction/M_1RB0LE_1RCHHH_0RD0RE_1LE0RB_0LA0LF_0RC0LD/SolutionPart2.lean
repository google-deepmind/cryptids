/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.SolutionPart0
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.SolutionPart1

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD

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

theorem step_sub_mBR_5 (n23 : ℕ) (L24 : List LRec) (R81 : List RTok)
    (hV : ValidSeg (.mBR, ((.z2, n23) :: L24), (.r00 :: R81))) :
    let s : SegState := (.mBR, ((.z2, n23) :: L24), (.r00 :: R81))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R81 with _ | ⟨tok81, R82⟩
  · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hLf with ⟨hqi, hqo, hbl⟩
        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
        try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok81
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r01 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r01 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r01 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r01 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r02 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r02 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r02 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r02 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R82 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R82 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r20 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r20 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r20 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r20 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R82 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R82 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r31 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r31 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R82 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r50 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r50 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_6 (n23 : ℕ) (L24 : List LRec) (R81 : List RTok)
    (hV : ValidSeg (.mBR, ((.z2, n23) :: L24), (.r01 :: R81))) :
    let s : SegState := (.mBR, ((.z2, n23) :: L24), (.r01 :: R81))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R81 with _ | ⟨tok95, R96⟩
  · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hLf with ⟨hqi, hqo, hbl⟩
        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
        try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok95
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r12 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r12 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r12 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r12 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R96 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r40 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r40 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r40 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r40 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r31 :: R96), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r31 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z1 .a0 (deltaL .z1 ac (ql))) = .ql20 ∧ (lStepOk .z1 ac (ql) && lStepOk .z1 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r50 :: R96), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r50 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z1 .a0 (deltaL .z1 ac (ql))) = .ql20 ∧ (lStepOk .z1 ac (ql) && lStepOk .z1 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_7 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z2, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z2, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R81⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L24 = ql at *
    generalize aClass n23 = ac at *
    have hLf : (deltaL .z2 ac (ql) = .ql10) := by
      cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (first | exact rfl | cases hM)
    rw [hLf] at hM
    cases hM
  · cases tok2
    · exact step_sub_mBR_5 n23 L24 R81 hV
    · exact step_sub_mBR_6 n23 L24 R81 hV
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mBR_r10 (((.z2, n23) :: L24)) R81 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R81 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R81 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R81 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R81 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R81 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_8 (n23 : ℕ) (L24 : List LRec) (R122 : List RTok)
    (hV : ValidSeg (.mBR, ((.z3, n23) :: L24), (.r00 :: R122))) :
    let s : SegState := (.mBR, ((.z3, n23) :: L24), (.r00 :: R122))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R122 with _ | ⟨tok122, R123⟩
  · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hLf with hcur | hLf
        · rcases hcur with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
        · rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok122
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r01 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r01 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r01 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r01 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r02 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r02 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r02 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r02 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R123 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R123 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r20 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r20 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r20 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r20 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R123 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R123 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r31 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r31 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R123 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r50 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r50 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_9 (n23 : ℕ) (L24 : List LRec) (R122 : List RTok)
    (hV : ValidSeg (.mBR, ((.z3, n23) :: L24), (.r01 :: R122))) :
    let s : SegState := (.mBR, ((.z3, n23) :: L24), (.r01 :: R122))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R122 with _ | ⟨tok136, R137⟩
  · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hLf with hcur | hLf
        · rcases hcur with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
        · rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok136
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r12 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r12 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r12 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r12 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R137 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r40 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r40 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r40 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r40 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r31 :: R137), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r31 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r50 :: R137), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r50 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_10 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z3, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z3, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R122⟩
  · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases hM
        · rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok2
    · exact step_sub_mBR_8 n23 L24 R122 hV
    · exact step_sub_mBR_9 n23 L24 R122 hV
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mBR_r10 (((.z3, n23) :: L24)) R122 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R122 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R122 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R122 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R122 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R122 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sound_mBR (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, L, R)) :
    let s : SegState := (.mBR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n23⟩, L24⟩
  · exact step_sub_mBR_0 R hV
  · cases s1
    · exact step_sub_mBR_3 n23 L24 R hV
    · exact step_sub_mBR_4 n23 L24 R hV
    · exact step_sub_mBR_7 n23 L24 R hV
    · exact step_sub_mBR_10 n23 L24 R hV


end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
