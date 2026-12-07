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

theorem step_sub_mDL_0 (L : List LTok)
    (hV : ValidSeg (.mDL, L, [])) :
    let s : SegState := (.mDL, L, [])
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L10⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · exact drain_mDL_l10 L10 ([]) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR ([]) = qr_top at hM
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR ([]) = qr_top at hM
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR ([]) = qr_top at hM
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l11 :: L10, (.z0, 0) :: []), ?_, Or.inl ⟨(.mAL, .l11 :: L10, (.z0, 0) :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L10))) (deltaR .z0 .a0 (.qr0)) && lStepOk .l11 ((qL L10))) && rStepOk .z0 .a0 (.qr0)) = true := by
          generalize qL L10 = ql at *
          cases ql; all_goals (try cases hl1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L10, (.z0, 0) :: []), ?_, Or.inl ⟨(.mAL, .l30 :: L10, (.z0, 0) :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L10))) (deltaR .z0 .a0 (.qr0)) && lStepOk .l30 ((qL L10))) && rStepOk .z0 .a0 (.qr0)) = true := by
          generalize qL L10 = ql at *
          cases ql; all_goals (try cases hl1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩

theorem step_sub_mDL_1 (n23 : ℕ) (L25 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l00 :: L25), ((.z0, n23) :: R24))) :
    let s : SegState := (.mDL, (.l00 :: L25), ((.z0, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L25 with _ | ⟨tok25, L26⟩
  · refine ⟨evalCfg (.mCR, [], (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, [], (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mCR (.ql0) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hRf with hcur | hRf
        · rw [hcur] at hM
          try cases hl1; all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            try cases hl1; all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              try cases hl1; all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                try cases hl1; all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  try cases hl1; all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases tok25
    · refine ⟨evalCfg (.mCR, .l00 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l00 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l00 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l01 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l01 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l02 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l02 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l10 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l10 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l10 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l10 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l20 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l20 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l20 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l21 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l21 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l21 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l21 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l30 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l30 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l30 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l30 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l31 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l31 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l31 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l31 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l40 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l40 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l40 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l40 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l50 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l50 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l50 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l50 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mDL_2 (n23 : ℕ) (L25 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l01 :: L25), ((.z0, n23) :: R24))) :
    let s : SegState := (.mDL, (.l01 :: L25), ((.z0, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L25 with _ | ⟨tok39, L40⟩
  · refine ⟨evalCfg (.mEL, [], (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, [], (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mEL (.ql0) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hRf with hcur | hRf
        · rw [hcur] at hM
          try cases hl1; all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            try cases hl1; all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              try cases hl1; all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                try cases hl1; all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  try cases hl1; all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases tok39
    · refine ⟨evalCfg (.mEL, .l10 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l10 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l10 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l10 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l11 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l11 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l11 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l11 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l12 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l12 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l12 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l12 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l20 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l20 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l20 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l20 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l30 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l30 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l30 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l30 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l40 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l40 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l40 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l31 :: L40, (.z1, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l31 :: L40, (.z1, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l31 ((qL L40))) (deltaR .z1 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l31 ((qL L40))) && rStepOk .z1 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr19 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l50 :: L40, (.z1, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l50 :: L40, (.z1, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l50 ((qL L40))) (deltaR .z1 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l50 ((qL L40))) && rStepOk .z1 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr19 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mDL_3 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z0, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z0, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L25⟩
  · refine ⟨evalCfg (.mAL, [], (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, [], (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hRf with hcur | hRf
        · rcases hcur with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          first | rfl | cases hM
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases hM
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases hM
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases hM
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases tok2
    · exact step_sub_mDL_1 n23 L25 R24 hV
    · exact step_sub_mDL_2 n23 L25 R24 hV
    · refine ⟨evalCfg (.mEL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l00 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l00 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mDL_l10 L25 (((.z0, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L25 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L25 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l00 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr18 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr17 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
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
    · refine ⟨evalCfg (.mAL, .l01 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l01 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l01 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l01 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr18 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr17 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr11) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L25 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l10 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l11 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l20 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l20 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l20 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l20 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr18 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr17 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr11) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l30 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l30 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mDL_4 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z1, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z1, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L66⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R24 = qr at *
    generalize aClass n23 = ac at *
    have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
      cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
    rcases hRf with hcur | hRf
    · rw [hcur] at hM
      cases hM
    · rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases hM
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases hM
        · rw [hRf] at hM
          cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · exact drain_mDL_l10 L66 (((.z1, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z1, n23) :: R24)) = qr_top at hM
      generalize qL L66 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z1, n23) :: R24)) = qr_top at hM
      generalize qL L66 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z1, n23) :: R24)) = qr_top at hM
      generalize qL L66 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L66))) (deltaR .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L66))) && (rStepOk .z0 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24))))) = true := by
          generalize qL L66 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr4 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L66))) (deltaR .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L66))) && (rStepOk .z0 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24))))) = true := by
          generalize qL L66 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr4 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L66))) (deltaR .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L66))) && (rStepOk .z0 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24))))) = true := by
          generalize qL L66 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr4 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩


end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
