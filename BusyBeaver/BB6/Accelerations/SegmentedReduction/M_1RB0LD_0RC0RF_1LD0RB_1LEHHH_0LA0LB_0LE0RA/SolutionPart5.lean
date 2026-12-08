/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA.SolutionPart0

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

theorem step_sound_mCR (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mCR, L, R)) :
    let s : SegState := (.mCR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n363⟩, R364⟩
  · refine ⟨evalCfg (.mDL, L, (.z0, 0) :: []), ?_, Or.inl ⟨(.mDL, L, (.z0, 0) :: []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, hL, _⟩
      have hok : (modeOk .mDL ((qL L)) (deltaR .z0 .a0 (.qr0)) && rStepOk .z0 .a0 (.qr0)) = true := by
        generalize qL L = ql at *
        cases ql
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, hL, ⟨hbr0, trivial⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mDL, L, (.z0, (n363 + 1)) :: R364), ?_, Or.inl ⟨(.mDL, L, (.z0, (n363 + 1)) :: R364), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mDL ((qL L)) (deltaR .z0 (aSucc (aClass n363)) ((qR R364))) && rStepOk .z0 (aSucc (aClass n363)) ((qR R364))) = true := by
          generalize qL L = ql at *
          generalize qR R364 = qr at *
          generalize aClass n363 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr11 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr11 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr2 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr5 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr5 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr5 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, hL, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDL, L, (.z0, 0) :: (.z0, n363) :: R364), ?_, Or.inl ⟨(.mDL, L, (.z0, 0) :: (.z0, n363) :: R364), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mDL ((qL L)) (deltaR .z0 .a0 (deltaR .z0 (aClass n363) ((qR R364)))) && (rStepOk .z0 (aClass n363) ((qR R364)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n363) ((qR R364))))) = true := by
          generalize qL L = ql at *
          generalize qR R364 = qr at *
          generalize aClass n363 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, hL, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R364 = qr at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R364 = qr at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_0 (L : List LTok)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: []))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: []))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L374⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: [])) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l20 :: L374, []), ?_, Or.inl ⟨(.mCR, .l20 :: L374, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mCR (deltaL .l20 ((qL L374))) (.qr0) && lStepOk .l20 ((qL L374))) = true := by
          generalize qL L374 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L374 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L374 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L374 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_1 (n387 : ℕ) (L : List LTok) (R388 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: ((.z0, n387) :: R388)))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: ((.z0, n387) :: R388)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L389⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCRt, .l20 :: L389, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCRt, .l20 :: L389, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l20 ((qL L389))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l20 ((qL L389))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L389 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr23 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L389 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rw [hRf] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L389 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rw [hRf] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L389 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rw [hRf] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_2 (n387 : ℕ) (L : List LTok) (R388 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: ((.z1, n387) :: R388)))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: ((.z1, n387) :: R388)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L404⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l20 :: L404, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l20 :: L404, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L404))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l20 ((qL L404))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L404 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l21 :: L404, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l21 :: L404, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l21 ((qL L404))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l21 ((qL L404))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L404 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L404 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l40 :: L404, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l40 :: L404, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l40 ((qL L404))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l40 ((qL L404))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L404 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_3 (n387 : ℕ) (L : List LTok) (R388 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: ((.z2, n387) :: R388)))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: ((.z2, n387) :: R388)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L419⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l20 :: L419, (.z1, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l20 :: L419, (.z1, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L419))) (deltaR .z1 (aClass n387) ((qR R388))) && lStepOk .l20 ((qL L419))) && rStepOk .z1 (aClass n387) ((qR R388))) = true := by
          generalize qL L419 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l21 :: L419, (.z1, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l21 :: L419, (.z1, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l21 ((qL L419))) (deltaR .z1 (aClass n387) ((qR R388))) && lStepOk .l21 ((qL L419))) && rStepOk .z1 (aClass n387) ((qR R388))) = true := by
          generalize qL L419 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L419 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l40 :: L419, (.z1, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l40 :: L419, (.z1, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l40 ((qL L419))) (deltaR .z1 (aClass n387) ((qR R388))) && lStepOk .l40 ((qL L419))) && rStepOk .z1 (aClass n387) ((qR R388))) = true := by
          generalize qL L419 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_4 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n387⟩, R388⟩
  · exact step_sub_mCRt_0 L hV
  · cases s372
    · exact step_sub_mCRt_1 n387 L R388 hV
    · exact step_sub_mCRt_2 n387 L R388 hV
    · exact step_sub_mCRt_3 n387 L R388 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_5 (L : List LTok)
    (hV : ValidSeg (.mCRt, L, ((.z0, (0 + 1)) :: []))) :
    let s : SegState := (.mCRt, L, ((.z0, (0 + 1)) :: []))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L435⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mEL, .l20 :: L435, []), ?_, Or.inl ⟨(.mEL, .l20 :: L435, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mEL (deltaL .l20 ((qL L435))) (.qr0) && lStepOk .l20 ((qL L435))) = true := by
          generalize qL L435 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · refine ⟨evalCfg (.mEL, .l21 :: L435, []), ?_, Or.inl ⟨(.mEL, .l21 :: L435, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mEL (deltaL .l21 ((qL L435))) (.qr0) && lStepOk .l21 ((qL L435))) = true := by
          generalize qL L435 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L435 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L435, []), ?_, Or.inl ⟨(.mEL, .l40 :: L435, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mEL (deltaL .l40 ((qL L435))) (.qr0) && lStepOk .l40 ((qL L435))) = true := by
          generalize qL L435 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_6 (n448 : ℕ) (L : List LTok) (R449 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (0 + 1)) :: ((.z0, n448) :: R449)))) :
    let s : SegState := (.mCRt, L, ((.z0, (0 + 1)) :: ((.z0, n448) :: R449)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L450⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mEL, .l20 :: L450, (.z0, n448) :: R449), ?_, Or.inl ⟨(.mEL, .l20 :: L450, (.z0, n448) :: R449), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mEL (deltaL .l20 ((qL L450))) (deltaR .z0 (aClass n448) ((qR R449))) && lStepOk .l20 ((qL L450))) && rStepOk .z0 (aClass n448) ((qR R449))) = true := by
          generalize qL L450 = ql at *
          generalize qR R449 = qr at *
          generalize aClass n448 = ac at *
          have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l21 :: L450, (.z0, n448) :: R449), ?_, Or.inl ⟨(.mEL, .l21 :: L450, (.z0, n448) :: R449), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mEL (deltaL .l21 ((qL L450))) (deltaR .z0 (aClass n448) ((qR R449))) && lStepOk .l21 ((qL L450))) && rStepOk .z0 (aClass n448) ((qR R449))) = true := by
          generalize qL L450 = ql at *
          generalize qR R449 = qr at *
          generalize aClass n448 = ac at *
          have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l22 :: L450, (.z0, n448) :: R449), ?_, Or.inl ⟨(.mEL, .l22 :: L450, (.z0, n448) :: R449), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mEL (deltaL .l22 ((qL L450))) (deltaR .z0 (aClass n448) ((qR R449))) && lStepOk .l22 ((qL L450))) && rStepOk .z0 (aClass n448) ((qR R449))) = true := by
          generalize qL L450 = ql at *
          generalize qR R449 = qr at *
          generalize aClass n448 = ac at *
          have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L450 = ql at *
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_7 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (0 + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (0 + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n448⟩, R449⟩
  · exact step_sub_mCRt_5 L hV
  · cases s372
    · exact step_sub_mCRt_6 n448 L R449 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_8 (n470 : ℕ) (L : List LTok) (R471 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471)))) :
    let s : SegState := (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L474⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCRt, .l00 :: .l30 :: L474, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCRt, .l00 :: .l30 :: L474, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l30 ((qL L474)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l30 ((qL L474)) && lStepOk .l00 (deltaL .l30 ((qL L474))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L474 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCRt, .l00 :: .l31 :: L474, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCRt, .l00 :: .l31 :: L474, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l31 ((qL L474)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l31 ((qL L474)) && lStepOk .l00 (deltaL .l31 ((qL L474))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L474 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L474 = ql at *
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      have hRf : (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCRt, .l00 :: .l50 :: L474, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCRt, .l00 :: .l50 :: L474, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l50 ((qL L474)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l50 ((qL L474)) && lStepOk .l00 (deltaL .l50 ((qL L474))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L474 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_9 (n470 : ℕ) (L : List LTok) (R471 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471)))) :
    let s : SegState := (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L489⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l00 :: .l30 :: L489, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCR, .l00 :: .l30 :: L489, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l30 ((qL L489)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l30 ((qL L489)) && lStepOk .l00 (deltaL .l30 ((qL L489))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L489 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l31 :: L489, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCR, .l00 :: .l31 :: L489, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l31 ((qL L489)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l31 ((qL L489)) && lStepOk .l00 (deltaL .l31 ((qL L489))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L489 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L489 = ql at *
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      have hRf : (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l00 :: .l50 :: L489, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCR, .l00 :: .l50 :: L489, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l50 ((qL L489)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l50 ((qL L489)) && lStepOk .l00 (deltaL .l50 ((qL L489))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L489 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_10 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n470⟩, R471⟩
  · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, _⟩⟩
    try cases hr1; all_goals (try cases hM)
    all_goals (cases hM)
  · cases s372
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · exact step_sub_mCRt_8 n470 L R471 hV
    · exact step_sub_mCRt_9 n470 L R471 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_11 (L : List LTok)
    (hV : ValidSeg (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: []))) :
    let s : SegState := (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: []))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L505⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L505 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · refine ⟨evalCfg (.mDL, .l31 :: L505, []), ?_, Or.inl ⟨(.mDL, .l31 :: L505, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mDL (deltaL .l31 ((qL L505))) (.qr0) && lStepOk .l31 ((qL L505))) = true := by
          generalize qL L505 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L505 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDL, .l50 :: L505, []), ?_, Or.inl ⟨(.mDL, .l50 :: L505, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mDL (deltaL .l50 ((qL L505))) (.qr0) && lStepOk .l50 ((qL L505))) = true := by
          generalize qL L505 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_12 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n518⟩, R519⟩
  · exact step_sub_mCRt_11 L hV
  · cases s372
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_13 (n504 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L526⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mDL, .l30 :: L526, (.z1, n504) :: R372), ?_, Or.inl ⟨(.mDL, .l30 :: L526, (.z1, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDL (deltaL .l30 ((qL L526))) (deltaR .z1 (aClass n504) ((qR R372))) && lStepOk .l30 ((qL L526))) && rStepOk .z1 (aClass n504) ((qR R372))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr4 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDL, .l31 :: L526, (.z1, n504) :: R372), ?_, Or.inl ⟨(.mDL, .l31 :: L526, (.z1, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDL (deltaL .l31 ((qL L526))) (deltaR .z1 (aClass n504) ((qR R372))) && lStepOk .l31 ((qL L526))) && rStepOk .z1 (aClass n504) ((qR R372))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr4 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l12 :: L526, (.z0, 0) :: (.z0, n504) :: R372), ?_, Or.inl ⟨(.mAL, .l12 :: L526, (.z0, 0) :: (.z0, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l12 ((qL L526))) (deltaR .z0 .a0 (deltaR .z0 (aClass n504) ((qR R372)))) && lStepOk .l12 ((qL L526))) && (rStepOk .z0 (aClass n504) ((qR R372)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n504) ((qR R372))))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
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
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDL, .l50 :: L526, (.z1, n504) :: R372), ?_, Or.inl ⟨(.mDL, .l50 :: L526, (.z1, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDL (deltaL .l50 ((qL L526))) (deltaR .z1 (aClass n504) ((qR R372))) && lStepOk .l50 ((qL L526))) && rStepOk .z1 (aClass n504) ((qR R372))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr4 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_14 (n469 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (((n469 + 1) + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (((n469 + 1) + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n469 with _ | n504
  · exact step_sub_mCRt_12 L R372 hV
  · exact step_sub_mCRt_13 n504 L R372 hV

theorem step_sub_mCRt_15 (n434 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((n434 + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, ((n434 + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n434 with _ | n469
  · exact step_sub_mCRt_10 L R372 hV
  · exact step_sub_mCRt_14 n469 L R372 hV

theorem step_sub_mCRt_16 (n373 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (n373 + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (n373 + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n373 with _ | n434
  · exact step_sub_mCRt_7 L R372 hV
  · exact step_sub_mCRt_15 n434 L R372 hV

theorem step_sub_mCRt_17 (n371 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, n371) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, n371) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n371 with _ | n373
  · exact step_sub_mCRt_4 L R372 hV
  · exact step_sub_mCRt_16 n373 L R372 hV

theorem step_sound_mCRt (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mCRt, L, R)) :
    let s : SegState := (.mCRt, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n371⟩, R372⟩
  · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · exact step_sub_mCRt_17 n371 L R372 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R372 = qr at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R372 = qr at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R372 = qr at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)


end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
