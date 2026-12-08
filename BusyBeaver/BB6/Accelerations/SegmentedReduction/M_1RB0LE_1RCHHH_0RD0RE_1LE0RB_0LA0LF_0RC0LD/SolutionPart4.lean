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

theorem step_sub_mDR_0 (L : List LRec)
    (hV : ValidSeg (.mDR, L, [])) :
    let s : SegState := (.mDR, L, [])
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n262⟩, L263⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n262) :: L263, .r00 :: []), ?_, Or.inl ⟨(.mALt, (.z0, n262) :: L263, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n262) ((qL L263))) (deltaR .r00 (.qr0)) && lStepOk .z0 (aClass n262) ((qL L263))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L263 = ql at *
          generalize aClass n262 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23 ∧ (deltaL .z0 ac (ql)) = .ql23 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases hM
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases hM
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases hM
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases hM
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases hM
                    · rcases hLf with hcur | hLf
                      · rcases hcur with ⟨hqi, hqo, hbl⟩
                        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                        first | rfl | cases hM
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases hM
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases hM
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              first | rfl | cases hM
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases hM
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n262) :: L263, .r00 :: []), ?_, Or.inl ⟨(.mAL, (.z0, n262) :: L263, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n262) ((qL L263))) (deltaR .r00 (.qr0)) && lStepOk .z0 (aClass n262) ((qL L263))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L263 = ql at *
          generalize aClass n262 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            first | rfl | cases hM
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              first | rfl | cases hM
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases hM
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L263 = ql at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L263 = ql at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_1 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r00 :: R270))) :
    let s : SegState := (.mDR, L, (.r00 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n271⟩, L272⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n271) :: L272, .r01 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n271) :: L272, .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n271) ((qL L272))) (deltaR .r01 ((qR R270))) && lStepOk .z0 (aClass n271) ((qL L272))) && rStepOk .r01 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L272 = ql at *
          generalize aClass n271 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23 ∧ (deltaL .z0 ac (ql)) = .ql23 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql18 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql17 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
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
    · refine ⟨evalCfg (.mAL, (.z0, n271) :: L272, .r01 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n271) :: L272, .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n271) ((qL L272))) (deltaR .r01 ((qR R270))) && lStepOk .z0 (aClass n271) ((qL L272))) && rStepOk .r01 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L272 = ql at *
          generalize aClass n271 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L272 = ql at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L272 = ql at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_2 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r01 :: R270))) :
    let s : SegState := (.mDR, L, (.r01 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n280⟩, L281⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n280) :: L281, .r02 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n280) :: L281, .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n280) ((qL L281))) (deltaR .r02 ((qR R270))) && lStepOk .z0 (aClass n280) ((qL L281))) && rStepOk .r02 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L281 = ql at *
          generalize aClass n280 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql18 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql17 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rcases hcur with ⟨hqi, hqo, hbl⟩
                          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                        · rcases hLf with hcur | hLf
                          · rcases hcur with ⟨hqi, hqo, hbl⟩
                            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                          · rcases hLf with hcur | hLf
                            · rw [hcur] at hM
                              cases qr; all_goals (try cases hr1); all_goals (cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n280) :: L281, .r02 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n280) :: L281, .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n280) ((qL L281))) (deltaR .r02 ((qR R270))) && lStepOk .z0 (aClass n280) ((qL L281))) && rStepOk .r02 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L281 = ql at *
          generalize aClass n280 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L281 = ql at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L281 = ql at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_3 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r02 :: R270))) :
    let s : SegState := (.mDR, L, (.r02 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n289⟩, L290⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R270 = qr at *
      generalize qL L290 = ql at *
      generalize aClass n289 = ac at *
      have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rw [hLf] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, (.z0, ((n289 + 1) + 1)) :: L290, .r01 :: R270), ?_, Or.inl ⟨(.mCR, (.z0, ((n289 + 1) + 1)) :: L290, .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aSucc (aClass n289))) ((qL L290))) (deltaR .r01 ((qR R270))) && lStepOk .z0 (aSucc (aSucc (aClass n289))) ((qL L290))) && rStepOk .r01 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L290 = ql at *
          generalize aClass n289 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 (aSucc (aSucc ac)) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc (aSucc ac)) (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 (aSucc (aSucc ac)) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc (aSucc ac)) (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 (aSucc (aSucc ac)) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc (aSucc ac)) (ql) = true))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L290 = ql at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L290 = ql at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_4 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r10 :: R270))) :
    let s : SegState := (.mDR, L, (.r10 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n298⟩, L299⟩
  · refine ⟨evalCfg (.mAL, [], .r00 :: .r00 :: R270), ?_, Or.inl ⟨(.mAL, [], .r00 :: .r00 :: R270), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .r00 (deltaR .r00 ((qR R270)))) && (rStepOk .r00 ((qR R270)) && rStepOk .r00 (deltaR .r00 ((qR R270))))) = true := by
        generalize qR R270 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n298) ((qL L299))) (deltaR .r00 (deltaR .r00 ((qR R270)))) && lStepOk .z0 (aClass n298) ((qL L299))) && (rStepOk .r00 ((qR R270)) && rStepOk .r00 (deltaR .r00 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L299 = ql at *
          generalize aClass n298 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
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
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with hcur | hLf
                    · rcases hcur with ⟨hqi, hqo, hbl⟩
                      rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                      cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n298) ((qL L299))) (deltaR .r00 (deltaR .r00 ((qR R270)))) && lStepOk .z0 (aClass n298) ((qL L299))) && (rStepOk .r00 ((qR R270)) && rStepOk .r00 (deltaR .r00 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L299 = ql at *
          generalize aClass n298 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L299 = ql at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L299 = ql at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_5 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r11 :: R270))) :
    let s : SegState := (.mDR, L, (.r11 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n307⟩, L308⟩
  · refine ⟨evalCfg (.mAL, [], .r00 :: .r01 :: R270), ?_, Or.inl ⟨(.mAL, [], .r00 :: .r01 :: R270), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .r00 (deltaR .r01 ((qR R270)))) && (rStepOk .r01 ((qR R270)) && rStepOk .r00 (deltaR .r01 ((qR R270))))) = true := by
        generalize qR R270 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n307) ((qL L308))) (deltaR .r00 (deltaR .r01 ((qR R270)))) && lStepOk .z0 (aClass n307) ((qL L308))) && (rStepOk .r01 ((qR R270)) && rStepOk .r00 (deltaR .r01 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L308 = ql at *
          generalize aClass n307 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 ac (ql)) = .ql3 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
              · rcases hLf with hcur | hLf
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
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n307) ((qL L308))) (deltaR .r00 (deltaR .r01 ((qR R270)))) && lStepOk .z0 (aClass n307) ((qL L308))) && (rStepOk .r01 ((qR R270)) && rStepOk .r00 (deltaR .r01 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L308 = ql at *
          generalize aClass n307 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L308 = ql at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L308 = ql at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_6 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r12 :: R270))) :
    let s : SegState := (.mDR, L, (.r12 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n316⟩, L317⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n316) ((qL L317))) (deltaR .r00 (deltaR .r02 ((qR R270)))) && lStepOk .z0 (aClass n316) ((qL L317))) && (rStepOk .r02 ((qR R270)) && rStepOk .r00 (deltaR .r02 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L317 = ql at *
          generalize aClass n316 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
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
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rw [hcur] at hM
                              cases qr; all_goals (try cases hr1); all_goals (cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rw [hLf] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n316) ((qL L317))) (deltaR .r00 (deltaR .r02 ((qR R270)))) && lStepOk .z0 (aClass n316) ((qL L317))) && (rStepOk .r02 ((qR R270)) && rStepOk .r00 (deltaR .r02 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L317 = ql at *
          generalize aClass n316 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L317 = ql at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L317 = ql at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_7 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r20 :: R270))) :
    let s : SegState := (.mDR, L, (.r20 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n325⟩, L326⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n325) ((qL L326))) (deltaR .r00 (deltaR .r10 ((qR R270)))) && lStepOk .z0 (aClass n325) ((qL L326))) && (rStepOk .r10 ((qR R270)) && rStepOk .r00 (deltaR .r10 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L326 = ql at *
          generalize aClass n325 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql18 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql17 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rcases hcur with ⟨hqi, hqo, hbl⟩
                          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                        · rcases hLf with hcur | hLf
                          · rcases hcur with ⟨hqi, hqo, hbl⟩
                            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                          · rcases hLf with hcur | hLf
                            · rw [hcur] at hM
                              cases qr; all_goals (try cases hr1); all_goals (cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n325) ((qL L326))) (deltaR .r00 (deltaR .r10 ((qR R270)))) && lStepOk .z0 (aClass n325) ((qL L326))) && (rStepOk .r10 ((qR R270)) && rStepOk .r00 (deltaR .r10 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L326 = ql at *
          generalize aClass n325 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L326 = ql at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L326 = ql at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_8 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r30 :: R270))) :
    let s : SegState := (.mDR, L, (.r30 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n336⟩, L337⟩
  · refine ⟨evalCfg (.mAL, [], .r00 :: .r20 :: R270), ?_, Or.inl ⟨(.mAL, [], .r00 :: .r20 :: R270), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .r00 (deltaR .r20 ((qR R270)))) && (rStepOk .r20 ((qR R270)) && rStepOk .r00 (deltaR .r20 ((qR R270))))) = true := by
        generalize qR R270 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n336) ((qL L337))) (deltaR .r00 (deltaR .r20 ((qR R270)))) && lStepOk .z0 (aClass n336) ((qL L337))) && (rStepOk .r20 ((qR R270)) && rStepOk .r00 (deltaR .r20 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L337 = ql at *
          generalize aClass n336 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 ac (ql)) = .ql3 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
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
              · rcases hLf with hcur | hLf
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
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n336) ((qL L337))) (deltaR .r00 (deltaR .r20 ((qR R270)))) && lStepOk .z0 (aClass n336) ((qL L337))) && (rStepOk .r20 ((qR R270)) && rStepOk .r00 (deltaR .r20 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L337 = ql at *
          generalize aClass n336 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L337 = ql at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L337 = ql at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_9 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r31 :: R270))) :
    let s : SegState := (.mDR, L, (.r31 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n345⟩, L346⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R270 = qr at *
      generalize qL L346 = ql at *
      generalize aClass n345 = ac at *
      have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rw [hLf] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, n345) :: L346, .r00 :: .r21 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n345) :: L346, .r00 :: .r21 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n345) ((qL L346))) (deltaR .r00 (deltaR .r21 ((qR R270)))) && lStepOk .z0 (aClass n345) ((qL L346))) && (rStepOk .r21 ((qR R270)) && rStepOk .r00 (deltaR .r21 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L346 = ql at *
          generalize aClass n345 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L346 = ql at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L346 = ql at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_10 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r50 :: R270))) :
    let s : SegState := (.mDR, L, (.r50 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n355⟩, L356⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R270 = qr at *
      generalize qL L356 = ql at *
      generalize aClass n355 = ac at *
      have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rw [hLf] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, n355) :: L356, .r00 :: .r40 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n355) :: L356, .r00 :: .r40 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n355) ((qL L356))) (deltaR .r00 (deltaR .r40 ((qR R270)))) && lStepOk .z0 (aClass n355) ((qL L356))) && (rStepOk .r40 ((qR R270)) && rStepOk .r00 (deltaR .r40 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L356 = ql at *
          generalize aClass n355 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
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
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L356 = ql at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L356 = ql at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mDR (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mDR, L, R)) :
    let s : SegState := (.mDR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R270⟩
  · exact step_sub_mDR_0 L hV
  · cases tok2
    · exact step_sub_mDR_1 L R270 hV
    · exact step_sub_mDR_2 L R270 hV
    · exact step_sub_mDR_3 L R270 hV
    · exact step_sub_mDR_4 L R270 hV
    · exact step_sub_mDR_5 L R270 hV
    · exact step_sub_mDR_6 L R270 hV
    · exact step_sub_mDR_7 L R270 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R270 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R270 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · exact step_sub_mDR_8 L R270 hV
    · exact step_sub_mDR_9 L R270 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R270 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · exact step_sub_mDR_10 L R270 hV


end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
