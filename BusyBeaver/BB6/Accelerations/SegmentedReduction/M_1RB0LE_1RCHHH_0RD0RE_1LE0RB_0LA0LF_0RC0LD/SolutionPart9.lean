/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.SolutionPart0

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

theorem step_sub_mALt_5 (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (0 + 1)) :: []), R)) :
    let s : SegState := (.mALt, ((.z0, (0 + 1)) :: []), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R435⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, [], .r20 :: R435), ?_, Or.inl ⟨(.mCR, [], .r20 :: R435), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mCR (.ql0) (deltaR .r20 ((qR R435))) && rStepOk .r20 ((qR R435))) = true := by
          generalize qR R435 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, [], .r21 :: R435), ?_, Or.inl ⟨(.mCR, [], .r21 :: R435), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mCR (.ql0) (deltaR .r21 ((qR R435))) && rStepOk .r21 ((qR R435))) = true := by
          generalize qR R435 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R435 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, [], .r40 :: R435), ?_, Or.inl ⟨(.mCR, [], .r40 :: R435), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mCR (.ql0) (deltaR .r40 ((qR R435))) && rStepOk .r40 ((qR R435))) = true := by
          generalize qR R435 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_6 (n448 : ℕ) (L449 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (0 + 1)) :: ((.z0, n448) :: L449)), R)) :
    let s : SegState := (.mALt, ((.z0, (0 + 1)) :: ((.z0, n448) :: L449)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R450⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, (.z0, n448) :: L449, .r20 :: R450), ?_, Or.inl ⟨(.mCR, (.z0, n448) :: L449, .r20 :: R450), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aClass n448) ((qL L449))) (deltaR .r20 ((qR R450))) && lStepOk .z0 (aClass n448) ((qL L449))) && rStepOk .r20 ((qR R450))) = true := by
          generalize qR R450 = qr at *
          generalize qL L449 = ql at *
          generalize aClass n448 = ac at *
          have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, n448) :: L449, .r21 :: R450), ?_, Or.inl ⟨(.mCR, (.z0, n448) :: L449, .r21 :: R450), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aClass n448) ((qL L449))) (deltaR .r21 ((qR R450))) && lStepOk .z0 (aClass n448) ((qL L449))) && rStepOk .r21 ((qR R450))) = true := by
          generalize qR R450 = qr at *
          generalize qL L449 = ql at *
          generalize aClass n448 = ac at *
          have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, n448) :: L449, .r22 :: R450), ?_, Or.inl ⟨(.mCR, (.z0, n448) :: L449, .r22 :: R450), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aClass n448) ((qL L449))) (deltaR .r22 ((qR R450))) && lStepOk .z0 (aClass n448) ((qL L449))) && rStepOk .r22 ((qR R450))) = true := by
          generalize qR R450 = qr at *
          generalize qL L449 = ql at *
          generalize aClass n448 = ac at *
          have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R450 = qr at *
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_7 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (0 + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (0 + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n448⟩, L449⟩
  · exact step_sub_mALt_5 R hV
  · cases s372
    · exact step_sub_mALt_6 n448 L449 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_8 (n470 : ℕ) (L471 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471)), R)) :
    let s : SegState := (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R474⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mALt, (.z0, n470) :: L471, .r00 :: .r30 :: R474), ?_, Or.inl ⟨(.mALt, (.z0, n470) :: L471, .r00 :: .r30 :: R474), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r30 ((qR R474)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r30 ((qR R474)) && rStepOk .r00 (deltaR .r30 ((qR R474))))) = true := by
          generalize qR R474 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mALt, (.z0, n470) :: L471, .r00 :: .r31 :: R474), ?_, Or.inl ⟨(.mALt, (.z0, n470) :: L471, .r00 :: .r31 :: R474), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r31 ((qR R474)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r31 ((qR R474)) && rStepOk .r00 (deltaR .r31 ((qR R474))))) = true := by
          generalize qR R474 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R474 = qr at *
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      have hLf : (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mALt, (.z0, n470) :: L471, .r00 :: .r50 :: R474), ?_, Or.inl ⟨(.mALt, (.z0, n470) :: L471, .r00 :: .r50 :: R474), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r50 ((qR R474)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r50 ((qR R474)) && rStepOk .r00 (deltaR .r50 ((qR R474))))) = true := by
          generalize qR R474 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_9 (n470 : ℕ) (L471 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471)), R)) :
    let s : SegState := (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R489⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, (.z0, n470) :: L471, .r00 :: .r30 :: R489), ?_, Or.inl ⟨(.mAL, (.z0, n470) :: L471, .r00 :: .r30 :: R489), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r30 ((qR R489)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r30 ((qR R489)) && rStepOk .r00 (deltaR .r30 ((qR R489))))) = true := by
          generalize qR R489 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n470) :: L471, .r00 :: .r31 :: R489), ?_, Or.inl ⟨(.mAL, (.z0, n470) :: L471, .r00 :: .r31 :: R489), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r31 ((qR R489)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r31 ((qR R489)) && rStepOk .r00 (deltaR .r31 ((qR R489))))) = true := by
          generalize qR R489 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R489 = qr at *
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      have hLf : (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, n470) :: L471, .r00 :: .r50 :: R489), ?_, Or.inl ⟨(.mAL, (.z0, n470) :: L471, .r00 :: .r50 :: R489), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r50 ((qR R489)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r50 ((qR R489)) && rStepOk .r00 (deltaR .r50 ((qR R489))))) = true := by
          generalize qR R489 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))


end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
