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

theorem step_sub_mBR_0 (R : List RTok)
    (hV : ValidSeg (.mBR, [], R)) :
    let s : SegState := (.mBR, [], R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R10⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · exact drain_mBR_r10 ([]) R10 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL ([]) = ql_top at hM
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL ([]) = ql_top at hM
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL ([]) = ql_top at hM
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: [], .r11 :: R10), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: [], .r11 :: R10), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (.ql0)) (deltaR .r11 ((qR R10))) && lStepOk .z0 .a0 (.ql0)) && rStepOk .r11 ((qR R10))) = true := by
          generalize qR R10 = qr at *
          cases qr; all_goals (try cases hr1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: [], .r30 :: R10), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: [], .r30 :: R10), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (.ql0)) (deltaR .r30 ((qR R10))) && lStepOk .z0 .a0 (.ql0)) && rStepOk .r30 ((qR R10))) = true := by
          generalize qR R10 = qr at *
          cases qr; all_goals (try cases hr1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_1 (n23 : ℕ) (L24 : List LRec) (R25 : List RTok)
    (hV : ValidSeg (.mBR, ((.z0, n23) :: L24), (.r00 :: R25))) :
    let s : SegState := (.mBR, ((.z0, n23) :: L24), (.r00 :: R25))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R25 with _ | ⟨tok25, R26⟩
  · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, []), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (.qr0) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hLf with hcur | hLf
        · rw [hcur] at hM
          try cases hr1; all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            try cases hr1; all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              try cases hr1; all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                try cases hr1; all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  try cases hr1; all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases tok25
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r00 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r00 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r00 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r00 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r01 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r01 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r01 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r01 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r02 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r02 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r02 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r02 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r10 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r10 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r10 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r10 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R26 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R26 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r20 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r20 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r20 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r20 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r21 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r21 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r21 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r21 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R26 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r30 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r30 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r30 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r30 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r31 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r31 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r31 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r31 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r40 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r40 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r40 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r40 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r50 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r50 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r50 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r50 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_2 (n23 : ℕ) (L24 : List LRec) (R25 : List RTok)
    (hV : ValidSeg (.mBR, ((.z0, n23) :: L24), (.r01 :: R25))) :
    let s : SegState := (.mBR, ((.z0, n23) :: L24), (.r01 :: R25))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R25 with _ | ⟨tok39, R40⟩
  · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, []), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (.qr0) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hLf with hcur | hLf
        · rw [hcur] at hM
          try cases hr1; all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            try cases hr1; all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              try cases hr1; all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                try cases hr1; all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  try cases hr1; all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases tok39
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r10 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r10 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r10 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r10 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r11 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r11 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r11 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r11 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r12 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r12 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r12 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r12 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r20 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r20 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r20 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r20 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r30 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r30 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r30 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r30 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r40 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r40 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r40 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r40 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z1, (n23 + 1)) :: L24, .r31 :: R40), ?_, Or.inl ⟨(.mDR, (.z1, (n23 + 1)) :: L24, .r31 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aSucc (aClass n23)) ((qL L24))) (deltaR .r31 ((qR R40))) && lStepOk .z1 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r31 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql19 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z1, (n23 + 1)) :: L24, .r50 :: R40), ?_, Or.inl ⟨(.mDR, (.z1, (n23 + 1)) :: L24, .r50 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aSucc (aClass n23)) ((qL L24))) (deltaR .r50 ((qR R40))) && lStepOk .z1 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r50 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql19 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_3 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z0, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z0, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R25⟩
  · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, []), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (.qr0) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hLf with hcur | hLf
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
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases tok2
    · exact step_sub_mBR_1 n23 L24 R25 hV
    · exact step_sub_mBR_2 n23 L24 R25 hV
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r00 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r00 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mBR_r10 (((.z0, n23) :: L24)) R25 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R25 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R25 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r00 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r00 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql18 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql17 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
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
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r01 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r01 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r01 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r01 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql18 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql17 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql11) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R25 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r10 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r10 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r10 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r10 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r11 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r11 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r11 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r11 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r20 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r20 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r20 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r20 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql18 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql17 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql11) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r30 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r30 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r30 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r30 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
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
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_4 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z1, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z1, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R66⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L24 = ql at *
    generalize aClass n23 = ac at *
    have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
      cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
    rcases hLf with hcur | hLf
    · rw [hcur] at hM
      cases hM
    · rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases hM
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases hM
        · rw [hLf] at hM
          cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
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
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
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
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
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
    · exact drain_mBR_r10 (((.z1, n23) :: L24)) R66 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z1, n23) :: L24)) = ql_top at hM
      generalize qR R66 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z1, n23) :: L24)) = ql_top at hM
      generalize qR R66 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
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
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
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
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z1, n23) :: L24)) = ql_top at hM
      generalize qR R66 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r10 :: R66), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r10 :: R66), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R66))) && (lStepOk .z0 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R66))) = true := by
          generalize qR R66 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql4 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)))) := by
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r11 :: R66), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r11 :: R66), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R66))) && (lStepOk .z0 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R66))) = true := by
          generalize qR R66 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql4 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)))) := by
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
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
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r30 :: R66), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r30 :: R66), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R66))) && (lStepOk .z0 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R66))) = true := by
          generalize qR R66 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql4 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)))) := by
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
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩


end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
