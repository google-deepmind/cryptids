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

theorem step_sub_mEL_0 (R : List RRec)
    (hV : ValidSeg (.mEL, [], R)) :
    let s : SegState := (.mEL, [], R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n161⟩, R162⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mAL, [], (.z1, n161) :: R162), ?_, Or.inl ⟨(.mAL, [], (.z1, n161) :: R162), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mAL (.ql0) (deltaR .z1 (aClass n161) ((qR R162))) && rStepOk .z1 (aClass n161) ((qR R162))) = true := by
          generalize qR R162 = qr at *
          generalize aClass n161 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R162 = qr at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R162 = qr at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R162 = qr at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_1 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l00 :: L169), R)) :
    let s : SegState := (.mEL, (.l00 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n170⟩, R171⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDL, L169, (.z3, n170) :: R171), ?_, Or.inl ⟨(.mDL, L169, (.z3, n170) :: R171), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mDL ((qL L169)) (deltaR .z3 (aClass n170) ((qR R171))) && rStepOk .z3 (aClass n170) ((qR R171))) = true := by
          generalize qL L169 = ql at *
          generalize qR R171 = qr at *
          generalize aClass n170 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z3 ac (qr)) = .qr9 ∧ rStepOk .z3 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z3 ac (qr)) = .qr9 ∧ rStepOk .z3 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z3 ac (qr)) = .qr8 ∧ rStepOk .z3 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z3 ac (qr)) = .qr8 ∧ rStepOk .z3 ac (qr) = true))))) := by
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
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, hL, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R171 = qr at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R171 = qr at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R171 = qr at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_2 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l01 :: L169), R)) :
    let s : SegState := (.mEL, (.l01 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n179⟩, R180⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨((1 : Fin 2) >> encLeft L169) <{{3}} (encRight ((.z2, n179) :: R180)), ?_, Or.inr (by simp only [Turing.ListBlank.head_cons]; rfl)⟩
      simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R180 = qr at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R180 = qr at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R180 = qr at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_3 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l10 :: L169), R)) :
    let s : SegState := (.mEL, (.l10 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n189⟩, R190⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l00 :: L169, (.z1, n189) :: R190), ?_, Or.inl ⟨(.mAL, .l00 :: L169, (.z1, n189) :: R190), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L169))) (deltaR .z1 (aClass n189) ((qR R190))) && lStepOk .l00 ((qL L169))) && rStepOk .z1 (aClass n189) ((qR R190))) = true := by
          generalize qL L169 = ql at *
          generalize qR R190 = qr at *
          generalize aClass n189 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
      generalize qR R190 = qr at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R190 = qr at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R190 = qr at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_4 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l11 :: L169), R)) :
    let s : SegState := (.mEL, (.l11 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n198⟩, R199⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l01 :: L169, (.z1, n198) :: R199), ?_, Or.inl ⟨(.mAL, .l01 :: L169, (.z1, n198) :: R199), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l01 ((qL L169))) (deltaR .z1 (aClass n198) ((qR R199))) && lStepOk .l01 ((qL L169))) && rStepOk .z1 (aClass n198) ((qR R199))) = true := by
          generalize qL L169 = ql at *
          generalize qR R199 = qr at *
          generalize aClass n198 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
      generalize qR R199 = qr at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R199 = qr at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R199 = qr at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_5 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l12 :: L169), R)) :
    let s : SegState := (.mEL, (.l12 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n207⟩, R208⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l02 :: L169, (.z1, n207) :: R208), ?_, Or.inl ⟨(.mAL, .l02 :: L169, (.z1, n207) :: R208), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l02 ((qL L169))) (deltaR .z1 (aClass n207) ((qR R208))) && lStepOk .l02 ((qL L169))) && rStepOk .z1 (aClass n207) ((qR R208))) = true := by
          generalize qL L169 = ql at *
          generalize qR R208 = qr at *
          generalize aClass n207 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
      generalize qR R208 = qr at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R208 = qr at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R208 = qr at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_6 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l20 :: L169), R)) :
    let s : SegState := (.mEL, (.l20 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n216⟩, R217⟩
  · refine ⟨evalCfg (.mAL, .l10 :: L169, []), ?_, Or.inl ⟨(.mAL, .l10 :: L169, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mAL (deltaL .l10 ((qL L169))) (.qr0) && lStepOk .l10 ((qL L169))) = true := by
        generalize qL L169 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mAL, .l10 :: L169, (.z1, n216) :: R217), ?_, Or.inl ⟨(.mAL, .l10 :: L169, (.z1, n216) :: R217), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L169))) (deltaR .z1 (aClass n216) ((qR R217))) && lStepOk .l10 ((qL L169))) && rStepOk .z1 (aClass n216) ((qR R217))) = true := by
          generalize qL L169 = ql at *
          generalize qR R217 = qr at *
          generalize aClass n216 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R217 = qr at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R217 = qr at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R217 = qr at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_7 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l21 :: L169), R)) :
    let s : SegState := (.mEL, (.l21 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n225⟩, R226⟩
  · refine ⟨evalCfg (.mAL, .l11 :: L169, []), ?_, Or.inl ⟨(.mAL, .l11 :: L169, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mAL (deltaL .l11 ((qL L169))) (.qr0) && lStepOk .l11 ((qL L169))) = true := by
        generalize qL L169 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mAL, .l11 :: L169, (.z1, n225) :: R226), ?_, Or.inl ⟨(.mAL, .l11 :: L169, (.z1, n225) :: R226), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L169))) (deltaR .z1 (aClass n225) ((qR R226))) && lStepOk .l11 ((qL L169))) && rStepOk .z1 (aClass n225) ((qR R226))) = true := by
          generalize qL L169 = ql at *
          generalize qR R226 = qr at *
          generalize aClass n225 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R226 = qr at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R226 = qr at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R226 = qr at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_8 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l22 :: L169), R)) :
    let s : SegState := (.mEL, (.l22 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n234⟩, R235⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l12 :: L169, (.z1, n234) :: R235), ?_, Or.inl ⟨(.mAL, .l12 :: L169, (.z1, n234) :: R235), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l12 ((qL L169))) (deltaR .z1 (aClass n234) ((qR R235))) && lStepOk .l12 ((qL L169))) && rStepOk .z1 (aClass n234) ((qR R235))) = true := by
          generalize qL L169 = ql at *
          generalize qR R235 = qr at *
          generalize aClass n234 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R235 = qr at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R235 = qr at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R235 = qr at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_9 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l30 :: L169), R)) :
    let s : SegState := (.mEL, (.l30 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n243⟩, R244⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l20 :: L169, (.z1, n243) :: R244), ?_, Or.inl ⟨(.mAL, .l20 :: L169, (.z1, n243) :: R244), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l20 ((qL L169))) (deltaR .z1 (aClass n243) ((qR R244))) && lStepOk .l20 ((qL L169))) && rStepOk .z1 (aClass n243) ((qR R244))) = true := by
          generalize qL L169 = ql at *
          generalize qR R244 = qr at *
          generalize aClass n243 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
      generalize qR R244 = qr at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R244 = qr at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R244 = qr at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_10 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l40 :: L169), R)) :
    let s : SegState := (.mEL, (.l40 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n253⟩, R254⟩
  · refine ⟨evalCfg (.mAL, .l30 :: L169, []), ?_, Or.inl ⟨(.mAL, .l30 :: L169, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mAL (deltaL .l30 ((qL L169))) (.qr0) && lStepOk .l30 ((qL L169))) = true := by
        generalize qL L169 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mAL, .l30 :: L169, (.z1, n253) :: R254), ?_, Or.inl ⟨(.mAL, .l30 :: L169, (.z1, n253) :: R254), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L169))) (deltaR .z1 (aClass n253) ((qR R254))) && lStepOk .l30 ((qL L169))) && rStepOk .z1 (aClass n253) ((qR R254))) = true := by
          generalize qL L169 = ql at *
          generalize qR R254 = qr at *
          generalize aClass n253 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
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
      generalize qR R254 = qr at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R254 = qr at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R254 = qr at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mEL (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, L, R)) :
    let s : SegState := (.mEL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L169⟩
  · exact step_sub_mEL_0 R hV
  · cases tok2
    · exact step_sub_mEL_1 L169 R hV
    · exact step_sub_mEL_2 L169 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L169 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mEL_3 L169 R hV
    · exact step_sub_mEL_4 L169 R hV
    · exact step_sub_mEL_5 L169 R hV
    · exact step_sub_mEL_6 L169 R hV
    · exact step_sub_mEL_7 L169 R hV
    · exact step_sub_mEL_8 L169 R hV
    · exact step_sub_mEL_9 L169 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L169 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mEL_10 L169 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L169 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))


end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
