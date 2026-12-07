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

theorem step_sub_mAL_0 (R : List RRec)
    (hV : ValidSeg (.mAL, [], R)) :
    let s : SegState := (.mAL, [], R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n262⟩, R263⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: [], (.z0, n262) :: R263), ?_, Or.inl ⟨(.mCRt, .l00 :: [], (.z0, n262) :: R263), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (.ql0)) (deltaR .z0 (aClass n262) ((qR R263))) && lStepOk .l00 (.ql0)) && rStepOk .z0 (aClass n262) ((qR R263))) = true := by
          generalize qR R263 = qr at *
          generalize aClass n262 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23 ∧ (deltaR .z0 ac (qr)) = .qr23 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: [], (.z0, n262) :: R263), ?_, Or.inl ⟨(.mCR, .l00 :: [], (.z0, n262) :: R263), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (.ql0)) (deltaR .z0 (aClass n262) ((qR R263))) && lStepOk .l00 (.ql0)) && rStepOk .z0 (aClass n262) ((qR R263))) = true := by
          generalize qR R263 = qr at *
          generalize aClass n262 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            first | rfl | cases hM
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              first | rfl | cases hM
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R263 = qr at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R263 = qr at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_1 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l00 :: L270), R)) :
    let s : SegState := (.mAL, (.l00 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n271⟩, R272⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l01 :: L270, (.z0, n271) :: R272), ?_, Or.inl ⟨(.mCRt, .l01 :: L270, (.z0, n271) :: R272), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l01 ((qL L270))) (deltaR .z0 (aClass n271) ((qR R272))) && lStepOk .l01 ((qL L270))) && rStepOk .z0 (aClass n271) ((qR R272))) = true := by
          generalize qL L270 = ql at *
          generalize qR R272 = qr at *
          generalize aClass n271 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23 ∧ (deltaR .z0 ac (qr)) = .qr23 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr18 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr17 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
                  · rcases hRf with hcur | hRf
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
    · refine ⟨evalCfg (.mCR, .l01 :: L270, (.z0, n271) :: R272), ?_, Or.inl ⟨(.mCR, .l01 :: L270, (.z0, n271) :: R272), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L270))) (deltaR .z0 (aClass n271) ((qR R272))) && lStepOk .l01 ((qL L270))) && rStepOk .z0 (aClass n271) ((qR R272))) = true := by
          generalize qL L270 = ql at *
          generalize qR R272 = qr at *
          generalize aClass n271 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R272 = qr at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R272 = qr at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_2 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l01 :: L270), R)) :
    let s : SegState := (.mAL, (.l01 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n280⟩, R281⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l02 :: L270, (.z0, n280) :: R281), ?_, Or.inl ⟨(.mCRt, .l02 :: L270, (.z0, n280) :: R281), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l02 ((qL L270))) (deltaR .z0 (aClass n280) ((qR R281))) && lStepOk .l02 ((qL L270))) && rStepOk .z0 (aClass n280) ((qR R281))) = true := by
          generalize qL L270 = ql at *
          generalize qR R281 = qr at *
          generalize aClass n280 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr18 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr17 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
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
    · refine ⟨evalCfg (.mCR, .l02 :: L270, (.z0, n280) :: R281), ?_, Or.inl ⟨(.mCR, .l02 :: L270, (.z0, n280) :: R281), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L270))) (deltaR .z0 (aClass n280) ((qR R281))) && lStepOk .l02 ((qL L270))) && rStepOk .z0 (aClass n280) ((qR R281))) = true := by
          generalize qL L270 = ql at *
          generalize qR R281 = qr at *
          generalize aClass n280 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R281 = qr at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R281 = qr at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_3 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l02 :: L270), R)) :
    let s : SegState := (.mAL, (.l02 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n289⟩, R290⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L270 = ql at *
      generalize qR R290 = qr at *
      generalize aClass n289 = ac at *
      have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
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
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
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
    · refine ⟨evalCfg (.mEL, .l01 :: L270, (.z0, ((n289 + 1) + 1)) :: R290), ?_, Or.inl ⟨(.mEL, .l01 :: L270, (.z0, ((n289 + 1) + 1)) :: R290), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l01 ((qL L270))) (deltaR .z0 (aSucc (aSucc (aClass n289))) ((qR R290))) && lStepOk .l01 ((qL L270))) && rStepOk .z0 (aSucc (aSucc (aClass n289))) ((qR R290))) = true := by
          generalize qL L270 = ql at *
          generalize qR R290 = qr at *
          generalize aClass n289 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 (aSucc (aSucc ac)) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc (aSucc ac)) (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 (aSucc (aSucc ac)) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc (aSucc ac)) (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 (aSucc (aSucc ac)) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc (aSucc ac)) (qr) = true))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R290 = qr at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R290 = qr at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_4 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l10 :: L270), R)) :
    let s : SegState := (.mAL, (.l10 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n298⟩, R299⟩
  · refine ⟨evalCfg (.mCR, .l00 :: .l00 :: L270, []), ?_, Or.inl ⟨(.mCR, .l00 :: .l00 :: L270, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mCR (deltaL .l00 (deltaL .l00 ((qL L270)))) (.qr0) && (lStepOk .l00 ((qL L270)) && lStepOk .l00 (deltaL .l00 ((qL L270))))) = true := by
        generalize qL L270 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, Or.inl ⟨(.mCRt, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l00 ((qL L270)))) (deltaR .z0 (aClass n298) ((qR R299))) && (lStepOk .l00 ((qL L270)) && lStepOk .l00 (deltaL .l00 ((qL L270))))) && rStepOk .z0 (aClass n298) ((qR R299))) = true := by
          generalize qL L270 = ql at *
          generalize qR R299 = qr at *
          generalize aClass n298 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, Or.inl ⟨(.mCR, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l00 ((qL L270)))) (deltaR .z0 (aClass n298) ((qR R299))) && (lStepOk .l00 ((qL L270)) && lStepOk .l00 (deltaL .l00 ((qL L270))))) && rStepOk .z0 (aClass n298) ((qR R299))) = true := by
          generalize qL L270 = ql at *
          generalize qR R299 = qr at *
          generalize aClass n298 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R299 = qr at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R299 = qr at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_5 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l11 :: L270), R)) :
    let s : SegState := (.mAL, (.l11 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n307⟩, R308⟩
  · refine ⟨evalCfg (.mCR, .l00 :: .l01 :: L270, []), ?_, Or.inl ⟨(.mCR, .l00 :: .l01 :: L270, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mCR (deltaL .l00 (deltaL .l01 ((qL L270)))) (.qr0) && (lStepOk .l01 ((qL L270)) && lStepOk .l00 (deltaL .l01 ((qL L270))))) = true := by
        generalize qL L270 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, Or.inl ⟨(.mCRt, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l01 ((qL L270)))) (deltaR .z0 (aClass n307) ((qR R308))) && (lStepOk .l01 ((qL L270)) && lStepOk .l00 (deltaL .l01 ((qL L270))))) && rStepOk .z0 (aClass n307) ((qR R308))) = true := by
          generalize qL L270 = ql at *
          generalize qR R308 = qr at *
          generalize aClass n307 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 ac (qr)) = .qr3 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, Or.inl ⟨(.mCR, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l01 ((qL L270)))) (deltaR .z0 (aClass n307) ((qR R308))) && (lStepOk .l01 ((qL L270)) && lStepOk .l00 (deltaL .l01 ((qL L270))))) && rStepOk .z0 (aClass n307) ((qR R308))) = true := by
          generalize qL L270 = ql at *
          generalize qR R308 = qr at *
          generalize aClass n307 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R308 = qr at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R308 = qr at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_6 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l12 :: L270), R)) :
    let s : SegState := (.mAL, (.l12 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n316⟩, R317⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, Or.inl ⟨(.mCRt, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l02 ((qL L270)))) (deltaR .z0 (aClass n316) ((qR R317))) && (lStepOk .l02 ((qL L270)) && lStepOk .l00 (deltaL .l02 ((qL L270))))) && rStepOk .z0 (aClass n316) ((qR R317))) = true := by
          generalize qL L270 = ql at *
          generalize qR R317 = qr at *
          generalize aClass n316 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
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
                        · rcases hRf with hcur | hRf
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
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, Or.inl ⟨(.mCR, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l02 ((qL L270)))) (deltaR .z0 (aClass n316) ((qR R317))) && (lStepOk .l02 ((qL L270)) && lStepOk .l00 (deltaL .l02 ((qL L270))))) && rStepOk .z0 (aClass n316) ((qR R317))) = true := by
          generalize qL L270 = ql at *
          generalize qR R317 = qr at *
          generalize aClass n316 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R317 = qr at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R317 = qr at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_7 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l20 :: L270), R)) :
    let s : SegState := (.mAL, (.l20 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n325⟩, R326⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, Or.inl ⟨(.mCRt, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l10 ((qL L270)))) (deltaR .z0 (aClass n325) ((qR R326))) && (lStepOk .l10 ((qL L270)) && lStepOk .l00 (deltaL .l10 ((qL L270))))) && rStepOk .z0 (aClass n325) ((qR R326))) = true := by
          generalize qL L270 = ql at *
          generalize qR R326 = qr at *
          generalize aClass n325 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr18 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr17 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, Or.inl ⟨(.mCR, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l10 ((qL L270)))) (deltaR .z0 (aClass n325) ((qR R326))) && (lStepOk .l10 ((qL L270)) && lStepOk .l00 (deltaL .l10 ((qL L270))))) && rStepOk .z0 (aClass n325) ((qR R326))) = true := by
          generalize qL L270 = ql at *
          generalize qR R326 = qr at *
          generalize aClass n325 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R326 = qr at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R326 = qr at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_8 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l30 :: L270), R)) :
    let s : SegState := (.mAL, (.l30 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n336⟩, R337⟩
  · refine ⟨evalCfg (.mCR, .l00 :: .l20 :: L270, []), ?_, Or.inl ⟨(.mCR, .l00 :: .l20 :: L270, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mCR (deltaL .l00 (deltaL .l20 ((qL L270)))) (.qr0) && (lStepOk .l20 ((qL L270)) && lStepOk .l00 (deltaL .l20 ((qL L270))))) = true := by
        generalize qL L270 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, Or.inl ⟨(.mCRt, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l20 ((qL L270)))) (deltaR .z0 (aClass n336) ((qR R337))) && (lStepOk .l20 ((qL L270)) && lStepOk .l00 (deltaL .l20 ((qL L270))))) && rStepOk .z0 (aClass n336) ((qR R337))) = true := by
          generalize qL L270 = ql at *
          generalize qR R337 = qr at *
          generalize aClass n336 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 ac (qr)) = .qr3 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, Or.inl ⟨(.mCR, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l20 ((qL L270)))) (deltaR .z0 (aClass n336) ((qR R337))) && (lStepOk .l20 ((qL L270)) && lStepOk .l00 (deltaL .l20 ((qL L270))))) && rStepOk .z0 (aClass n336) ((qR R337))) = true := by
          generalize qL L270 = ql at *
          generalize qR R337 = qr at *
          generalize aClass n336 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R337 = qr at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R337 = qr at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_9 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l31 :: L270), R)) :
    let s : SegState := (.mAL, (.l31 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n345⟩, R346⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L270 = ql at *
      generalize qR R346 = qr at *
      generalize aClass n345 = ac at *
      have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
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
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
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
    · refine ⟨evalCfg (.mCR, .l00 :: .l21 :: L270, (.z0, n345) :: R346), ?_, Or.inl ⟨(.mCR, .l00 :: .l21 :: L270, (.z0, n345) :: R346), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l21 ((qL L270)))) (deltaR .z0 (aClass n345) ((qR R346))) && (lStepOk .l21 ((qL L270)) && lStepOk .l00 (deltaL .l21 ((qL L270))))) && rStepOk .z0 (aClass n345) ((qR R346))) = true := by
          generalize qL L270 = ql at *
          generalize qR R346 = qr at *
          generalize aClass n345 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R346 = qr at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R346 = qr at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_10 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l50 :: L270), R)) :
    let s : SegState := (.mAL, (.l50 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n355⟩, R356⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L270 = ql at *
      generalize qR R356 = qr at *
      generalize aClass n355 = ac at *
      have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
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
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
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
    · refine ⟨evalCfg (.mCR, .l00 :: .l40 :: L270, (.z0, n355) :: R356), ?_, Or.inl ⟨(.mCR, .l00 :: .l40 :: L270, (.z0, n355) :: R356), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l40 ((qL L270)))) (deltaR .z0 (aClass n355) ((qR R356))) && (lStepOk .l40 ((qL L270)) && lStepOk .l00 (deltaL .l40 ((qL L270))))) && rStepOk .z0 (aClass n355) ((qR R356))) = true := by
          generalize qL L270 = ql at *
          generalize qR R356 = qr at *
          generalize aClass n355 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R356 = qr at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R356 = qr at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mAL (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, L, R)) :
    let s : SegState := (.mAL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L270⟩
  · exact step_sub_mAL_0 R hV
  · cases tok2
    · exact step_sub_mAL_1 L270 R hV
    · exact step_sub_mAL_2 L270 R hV
    · exact step_sub_mAL_3 L270 R hV
    · exact step_sub_mAL_4 L270 R hV
    · exact step_sub_mAL_5 L270 R hV
    · exact step_sub_mAL_6 L270 R hV
    · exact step_sub_mAL_7 L270 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L270 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L270 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mAL_8 L270 R hV
    · exact step_sub_mAL_9 L270 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L270 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mAL_10 L270 R hV


end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
