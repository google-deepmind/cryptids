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

theorem step_sound_mAL (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mAL, L, R)) :
    let s : SegState := (.mAL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n363⟩, L364⟩
  · refine ⟨evalCfg (.mBR, (.z0, 0) :: [], R), ?_, Or.inl ⟨(.mBR, (.z0, 0) :: [], R), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, hR⟩
      have hok : (modeOk .mBR (deltaL .z0 .a0 (.ql0)) ((qR R)) && lStepOk .z0 .a0 (.ql0)) = true := by
        generalize qR R = qr at *
        cases qr
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, trivial⟩, hR⟩
  · cases s1
    · refine ⟨evalCfg (.mBR, (.z0, (n363 + 1)) :: L364, R), ?_, Or.inl ⟨(.mBR, (.z0, (n363 + 1)) :: L364, R), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, hR⟩
        have hok : (modeOk .mBR (deltaL .z0 (aSucc (aClass n363)) ((qL L364))) ((qR R)) && lStepOk .z0 (aSucc (aClass n363)) ((qL L364))) = true := by
          generalize qR R = qr at *
          generalize qL L364 = ql at *
          generalize aClass n363 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql11 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql11 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql2 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql5 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql5 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql5 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, hR⟩
    · refine ⟨evalCfg (.mBR, (.z0, 0) :: (.z0, n363) :: L364, R), ?_, Or.inl ⟨(.mBR, (.z0, 0) :: (.z0, n363) :: L364, R), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, hR⟩
        have hok : (modeOk .mBR (deltaL .z0 .a0 (deltaL .z0 (aClass n363) ((qL L364)))) ((qR R)) && (lStepOk .z0 (aClass n363) ((qL L364)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n363) ((qL L364))))) = true := by
          generalize qR R = qr at *
          generalize qL L364 = ql at *
          generalize aClass n363 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, hR⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L364 = ql at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L364 = ql at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_0 (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: []), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: []), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R374⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: [])) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, [], .r20 :: R374), ?_, Or.inl ⟨(.mAL, [], .r20 :: R374), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mAL (.ql0) (deltaR .r20 ((qR R374))) && rStepOk .r20 ((qR R374))) = true := by
          generalize qR R374 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R374 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R374 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R374 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_1 (n387 : ℕ) (L388 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: ((.z0, n387) :: L388)), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: ((.z0, n387) :: L388)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R389⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mALt, (.z0, n387) :: L388, .r20 :: R389), ?_, Or.inl ⟨(.mALt, (.z0, n387) :: L388, .r20 :: R389), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r20 ((qR R389))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r20 ((qR R389))) = true := by
          generalize qR R389 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql23 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R389 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rw [hLf] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R389 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rw [hLf] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R389 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rw [hLf] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_2 (n387 : ℕ) (L388 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: ((.z1, n387) :: L388)), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: ((.z1, n387) :: L388)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R404⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, (.z0, n387) :: L388, .r20 :: R404), ?_, Or.inl ⟨(.mAL, (.z0, n387) :: L388, .r20 :: R404), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r20 ((qR R404))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r20 ((qR R404))) = true := by
          generalize qR R404 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n387) :: L388, .r21 :: R404), ?_, Or.inl ⟨(.mAL, (.z0, n387) :: L388, .r21 :: R404), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r21 ((qR R404))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r21 ((qR R404))) = true := by
          generalize qR R404 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R404 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, n387) :: L388, .r40 :: R404), ?_, Or.inl ⟨(.mAL, (.z0, n387) :: L388, .r40 :: R404), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r40 ((qR R404))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r40 ((qR R404))) = true := by
          generalize qR R404 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_3 (n387 : ℕ) (L388 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: ((.z2, n387) :: L388)), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: ((.z2, n387) :: L388)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R419⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, (.z1, n387) :: L388, .r20 :: R419), ?_, Or.inl ⟨(.mAL, (.z1, n387) :: L388, .r20 :: R419), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z1 (aClass n387) ((qL L388))) (deltaR .r20 ((qR R419))) && lStepOk .z1 (aClass n387) ((qL L388))) && rStepOk .r20 ((qR R419))) = true := by
          generalize qR R419 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true)) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z1, n387) :: L388, .r21 :: R419), ?_, Or.inl ⟨(.mAL, (.z1, n387) :: L388, .r21 :: R419), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z1 (aClass n387) ((qL L388))) (deltaR .r21 ((qR R419))) && lStepOk .z1 (aClass n387) ((qL L388))) && rStepOk .r21 ((qR R419))) = true := by
          generalize qR R419 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true)) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R419 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z1, n387) :: L388, .r40 :: R419), ?_, Or.inl ⟨(.mAL, (.z1, n387) :: L388, .r40 :: R419), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z1 (aClass n387) ((qL L388))) (deltaR .r40 ((qR R419))) && lStepOk .z1 (aClass n387) ((qL L388))) && rStepOk .r40 ((qR R419))) = true := by
          generalize qR R419 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true)) := by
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
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_4 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n387⟩, L388⟩
  · exact step_sub_mALt_0 R hV
  · cases s372
    · exact step_sub_mALt_1 n387 L388 R hV
    · exact step_sub_mALt_2 n387 L388 R hV
    · exact step_sub_mALt_3 n387 L388 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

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
