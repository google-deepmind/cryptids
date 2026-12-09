/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.SolutionPart0

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.SolutionPart5
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.SolutionPart9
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

theorem step_sub_mALt_10 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((0 + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, ((0 + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n470⟩, L471⟩
  · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, _⟩, _⟩
    try cases hl1; all_goals (try cases hM)
    all_goals (cases hM)
  · cases s372
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · exact step_sub_mALt_8 n470 L471 R hV
    · exact step_sub_mALt_9 n470 L471 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_11 (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: []), R)) :
    let s : SegState := (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: []), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R505⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R505 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · refine ⟨evalCfg (.mBR, [], .r31 :: R505), ?_, Or.inl ⟨(.mBR, [], .r31 :: R505), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mBR (.ql0) (deltaR .r31 ((qR R505))) && rStepOk .r31 ((qR R505))) = true := by
          generalize qR R505 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R505 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mBR, [], .r50 :: R505), ?_, Or.inl ⟨(.mBR, [], .r50 :: R505), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mBR (.ql0) (deltaR .r50 ((qR R505))) && rStepOk .r50 ((qR R505))) = true := by
          generalize qR R505 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_12 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n518⟩, L519⟩
  · exact step_sub_mALt_11 R hV
  · cases s372
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_13 (n504 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R526⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mBR, (.z1, n504) :: L372, .r30 :: R526), ?_, Or.inl ⟨(.mBR, (.z1, n504) :: L372, .r30 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .z1 (aClass n504) ((qL L372))) (deltaR .r30 ((qR R526))) && lStepOk .z1 (aClass n504) ((qL L372))) && rStepOk .r30 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql4 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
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
    · refine ⟨evalCfg (.mBR, (.z1, n504) :: L372, .r31 :: R526), ?_, Or.inl ⟨(.mBR, (.z1, n504) :: L372, .r31 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .z1 (aClass n504) ((qL L372))) (deltaR .r31 ((qR R526))) && lStepOk .z1 (aClass n504) ((qL L372))) && rStepOk .r31 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql4 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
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
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n504) :: L372, .r12 :: R526), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n504) :: L372, .r12 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n504) ((qL L372)))) (deltaR .r12 ((qR R526))) && (lStepOk .z0 (aClass n504) ((qL L372)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n504) ((qL L372))))) && rStepOk .r12 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) | cases hM)
          rcases hLf with hcur | hLf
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mBR, (.z1, n504) :: L372, .r50 :: R526), ?_, Or.inl ⟨(.mBR, (.z1, n504) :: L372, .r50 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .z1 (aClass n504) ((qL L372))) (deltaR .r50 ((qR R526))) && lStepOk .z1 (aClass n504) ((qL L372))) && rStepOk .r50 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql4 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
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
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_14 (n469 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (((n469 + 1) + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (((n469 + 1) + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n469 with _ | n504
  · exact step_sub_mALt_12 L372 R hV
  · exact step_sub_mALt_13 n504 L372 R hV

theorem step_sub_mALt_15 (n434 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((n434 + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, ((n434 + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n434 with _ | n469
  · exact step_sub_mALt_10 L372 R hV
  · exact step_sub_mALt_14 n469 L372 R hV

theorem step_sub_mALt_16 (n373 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (n373 + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (n373 + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n373 with _ | n434
  · exact step_sub_mALt_7 L372 R hV
  · exact step_sub_mALt_15 n434 L372 R hV

theorem step_sub_mALt_17 (n371 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, n371) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, n371) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n371 with _ | n373
  · exact step_sub_mALt_4 L372 R hV
  · exact step_sub_mALt_16 n373 L372 R hV

theorem step_sound_mALt (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, L, R)) :
    let s : SegState := (.mALt, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n371⟩, L372⟩
  · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · exact step_sub_mALt_17 n371 L372 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L372 = ql at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L372 = ql at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L372 = ql at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)


end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
