/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB---4RB2RB4LA_2LB3LA3LB0RA0RB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---4RB2RB4LA_2LB3LA3LB0RA0RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH4RB2RB4LA_2LB3LA3LB0RA0RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---4RB2RB4LA_2LB3LA3LB0RA0RB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 0, 2 => some (some 1, Stmt.write 4 Dir.right)
  | 0, 3 => some (some 1, Stmt.write 2 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 4 Dir.left)
  | 1, 0 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 3 Dir.left)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 1, 3 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 4 => some (some 1, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

open Counter

theorem default_head5 : (default : zB).head = 0 := rfl
theorem default_tail5 : (default : zB).tail = default := rfl

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, default_head5]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write, default_head5, default_tail5, listblank_append_cons, listblank_append_nil])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1))

/-- Right-facing head modes for `1RB---4RB2RB4LA_2LB3LA3LB0RA0RB`. -/
inductive SegMode where
  | mAR
  | mBR
deriving DecidableEq

/-- Left half-tape sub-alphabet `{0, 1, 2, 4}` (omitting `3`). -/
inductive SymL where
  | l0
  | l1
  | l2
  | l4
deriving DecidableEq

/-- Right half-tape non-blank sub-alphabet `{2, 3, 4}` (omitting `1` and `0`). -/
inductive SymR where
  | r2
  | r3
  | r4
deriving DecidableEq

@[simp]
def lSym : SymL → Fin 5
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l4 => 4

@[simp]
def rSym : SymR → Fin 5
  | .r2 => 2
  | .r3 => 3
  | .r4 => 4

@[simp]
def lWord (x : SymL) : List (Fin 5) := [lSym x]

@[simp]
def rWord (x : SymR) : List (Fin 5) := [rSym x]

@[simp]
def encL : List SymL → zB
  | [] => (1 : Fin 5) >> default
  | x :: xs => lSym x >> encL xs

@[simp]
def encR : List SymR → zB
  | [] => default
  | x :: xs => rSym x >> encR xs

abbrev SegState := SegMode × List SymL × List SymR

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.1.map lWord), .gadget [1]]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.map rWord)]

theorem encWordsTail_lWord :
    ∀ Ls : List SymL, WordRunStack.encWordsTail lWord ((1 : Fin 5) >> default) Ls = encL Ls
  | [] => rfl
  | x :: Ls => by
    simp only [WordRunStack.encWordsTail, lWord, encL, listblank_append_cons, listblank_append_nil]
    exact congrArg (lSym x >> ·) (encWordsTail_lWord Ls)

@[simp]
theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.1 := by
  simp only [segsL, WordRunStack.evalSegmentedHalf_finWord_gadget,
    listblank_append_cons, listblank_append_nil]
  exact encWordsTail_lWord s.2.1

theorem encWords_rWord :
    ∀ Rs : List SymR, WordRunStack.encWords rWord Rs = encR Rs
  | [] => rfl
  | x :: Rs => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (rSym x >> ·) (encWords_rWord Rs)

@[simp]
theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2 := by
  simp only [segsR, WordRunStack.evalSegmentedHalf_finWord_map]
  exact encWords_rWord s.2.2

theorem noFactor_3_encL :
    ∀ Ls : List SymL, WordRunStack.NoFactor [(3 : Fin 5)] (encL Ls)
  | [] =>
    WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5)] (1 : Fin 5) default
      (WordRunStack.noFactor_default [(3 : Fin 5)] 0 (by decide) (by decide))
      0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | x :: Ls => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5)] _ (encL Ls)
        (noFactor_3_encL Ls) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [(3 : Fin 5)]
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_3_encL s.2.1)

theorem noFactor_1_encR :
    ∀ Rs : List SymR, WordRunStack.NoFactor [(1 : Fin 5)] (encR Rs)
  | [] => WordRunStack.noFactor_default [(1 : Fin 5)] 0 (by decide) (by decide)
  | x :: Rs => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(1 : Fin 5)] _ (encR Rs)
        (noFactor_1_encR Rs) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [(1 : Fin 5)]
    (fun s _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_1_encR s.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List SymL → List SymR → Cfg (Fin 5) (Fin 2)
  | .mAR, Ls, Rs => (applyView (.id []) (encL Ls)) {{0}}> (applyView (.id []) (encR Rs))
  | .mBR, Ls, Rs => (applyView (.id []) (encL Ls)) {{1}}> (applyView (.id []) (encR Rs))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 2) (vL vR : HalfTapeView (Fin 5)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

@[simp]
def s₀ : SegState := (.mBR, [], [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, encL, encR,
    listblank_append_nil, default_head5, default_tail5]
  execute

@[simp]
def cfgBL (Ls : List SymL) (Rs : List SymR) : Cfg (Fin 5) (Fin 2) :=
  (encL Ls) <{{1}} (encR Rs)

@[simp]
def cfgAL (Ls : List SymL) (Rs : List SymR) : Cfg (Fin 5) (Fin 2) :=
  (encL Ls) <{{0}} (encR Rs)

inductive BLRes where
  | toBR (Ls : List SymL) (Rs : List SymR)
  | toAL (Ls : List SymL) (Rs : List SymR)

@[simp]
def sweepBLOut : List SymL → List SymR → BLRes
  | [], Rs => .toBR [] (.r3 :: Rs)
  | .l0 :: Ls', Rs => sweepBLOut Ls' (.r2 :: Rs)
  | .l1 :: Ls', Rs => .toAL Ls' (.r3 :: Rs)
  | .l2 :: Ls', Rs => sweepBLOut Ls' (.r3 :: Rs)
  | .l4 :: Ls', Rs => .toBR (.l0 :: Ls') Rs

@[simp]
def evalBLRes : BLRes → Cfg (Fin 5) (Fin 2)
  | .toBR Ls Rs => evalCfg (.mBR, Ls, Rs)
  | .toAL Ls Rs => cfgAL Ls Rs

theorem step_cfgBL_nil (Rs : List SymR) :
    (cfgBL [] Rs) [target_tm]⊢⁺ evalCfg (.mBR, [], .r3 :: Rs) := by
  simp only [cfgBL, evalCfg, evalSegCfg, applyView, encL, encR, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l0 (Ls : List SymL) (Rs : List SymR) :
    (cfgBL (.l0 :: Ls) Rs) [target_tm]⊢⁺ cfgBL Ls (.r2 :: Rs) := by
  simp only [cfgBL, encL, encR, lSym, rSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l1 (Ls : List SymL) (Rs : List SymR) :
    (cfgBL (.l1 :: Ls) Rs) [target_tm]⊢⁺ cfgAL Ls (.r3 :: Rs) := by
  simp only [cfgBL, cfgAL, encL, encR, lSym, rSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l2 (Ls : List SymL) (Rs : List SymR) :
    (cfgBL (.l2 :: Ls) Rs) [target_tm]⊢⁺ cfgBL Ls (.r3 :: Rs) := by
  simp only [cfgBL, encL, encR, lSym, rSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l4 (Ls : List SymL) (Rs : List SymR) :
    (cfgBL (.l4 :: Ls) Rs) [target_tm]⊢⁺ evalCfg (.mBR, .l0 :: Ls, Rs) := by
  simp only [cfgBL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepBL (Ls : List SymL) (Rs : List SymR) :
    (cfgBL Ls Rs) [target_tm]⊢⁺ evalBLRes (sweepBLOut Ls Rs) := by
  induction Ls generalizing Rs with
  | nil =>
    simpa [sweepBLOut, evalBLRes] using step_cfgBL_nil Rs
  | cons x Ls' ih =>
    cases x with
    | l0 =>
      simp only [sweepBLOut]
      exact ReachesPlus.trans (step_cfgBL_l0 Ls' Rs) (ih (.r2 :: Rs))
    | l1 =>
      simpa [sweepBLOut, evalBLRes] using step_cfgBL_l1 Ls' Rs
    | l2 =>
      simp only [sweepBLOut]
      exact ReachesPlus.trans (step_cfgBL_l2 Ls' Rs) (ih (.r3 :: Rs))
    | l4 =>
      simpa [sweepBLOut, evalBLRes] using step_cfgBL_l4 Ls' Rs

theorem step_cfgAL_l0 (Ls : List SymL) (Rs : List SymR) :
    (cfgAL (.l0 :: Ls) Rs) [target_tm]⊢⁺ evalCfg (.mBR, .l1 :: Ls, Rs) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l2 (Ls : List SymL) (Rs : List SymR) :
    (cfgAL (.l2 :: Ls) Rs) [target_tm]⊢⁺ evalCfg (.mBR, .l4 :: Ls, Rs) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l4 (Ls : List SymL) (Rs : List SymR) :
    (cfgAL (.l4 :: Ls) Rs) [target_tm]⊢⁺ cfgAL Ls (.r4 :: Rs) := by
  simp only [cfgAL, encL, encR, lSym, rSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepAL (Ls : List SymL) (Rs : List SymR) :
    ∃ cfg', ((cfgAL Ls Rs) [target_tm]⊢* cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Ls generalizing Rs with
  | nil =>
    exact ⟨cfgAL [] Rs, ⟨0, rfl⟩, Or.inr rfl⟩
  | cons x Ls' ih =>
    cases x with
    | l0 =>
      exact ⟨evalCfg (.mBR, .l1 :: Ls', Rs), (step_cfgAL_l0 Ls' Rs).to_star,
        Or.inl ⟨(.mBR, .l1 :: Ls', Rs), trivial, rfl⟩⟩
    | l1 =>
      refine ⟨cfgAL (.l1 :: Ls') Rs, ⟨0, rfl⟩, Or.inr ?_⟩
      simp [cfgAL, encL, lSym, Turing.ListBlank.head_cons, step, target_tm]
    | l2 =>
      exact ⟨evalCfg (.mBR, .l4 :: Ls', Rs), (step_cfgAL_l2 Ls' Rs).to_star,
        Or.inl ⟨(.mBR, .l4 :: Ls', Rs), trivial, rfl⟩⟩
    | l4 =>
      rcases ih (.r4 :: Rs) with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesStar.trans (step_cfgAL_l4 Ls' Rs).to_star hstar, hout⟩

theorem finish_BLRes {c : Cfg (Fin 5) (Fin 2)} {res : BLRes}
    (h1 : c [target_tm]⊢⁺ evalBLRes res) :
    ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases res with
  | toBR Ls' Rs' =>
    exact ⟨evalCfg (.mBR, Ls', Rs'), h1, Or.inl ⟨(.mBR, Ls', Rs'), trivial, rfl⟩⟩
  | toAL Ls' Rs' =>
    rcases reach_sweepAL Ls' Rs' with ⟨cfg', hstar, hout⟩
    exact ⟨cfg', ReachesPlus.trans_star h1 hstar, hout⟩

theorem step_mAR_nil (Ls : List SymL) :
    (evalSegCfg .mAR Ls []) [target_tm]⊢⁺ evalCfg (.mBR, .l1 :: Ls, []) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mAR_r2 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR Ls (.r2 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBR, .l4 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_r3 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR Ls (.r3 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBR, .l2 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_r4 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR Ls (.r4 :: Rs)) [target_tm]⊢⁺ cfgAL Ls (.r4 :: Rs) := by
  simp only [evalSegCfg, cfgAL, applyView, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_nil (Ls : List SymL) :
    (evalSegCfg .mBR Ls []) [target_tm]⊢⁺ cfgBL Ls [.r2] := by
  simp only [evalSegCfg, cfgBL, applyView, encR, rSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mBR_r2 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR Ls (.r2 :: Rs)) [target_tm]⊢⁺ cfgBL Ls (.r3 :: Rs) := by
  simp only [evalSegCfg, cfgBL, applyView, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r3 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR Ls (.r3 :: Rs)) [target_tm]⊢⁺ evalCfg (.mAR, .l0 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r4 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR Ls (.r4 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBR, .l0 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem segmented_step_sound (m : SegMode) (Ls : List SymL) (Rs : List SymR) :
    ∃ cfg', ((evalSegCfg m Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mAR =>
    rcases Rs with _ | ⟨r, rem⟩
    · exact ⟨evalCfg (.mBR, .l1 :: Ls, []), step_mAR_nil Ls,
        Or.inl ⟨(.mBR, .l1 :: Ls, []), trivial, rfl⟩⟩
    · cases r with
      | r2 =>
        exact ⟨evalCfg (.mBR, .l4 :: Ls, rem), step_mAR_r2 Ls rem,
          Or.inl ⟨(.mBR, .l4 :: Ls, rem), trivial, rfl⟩⟩
      | r3 =>
        exact ⟨evalCfg (.mBR, .l2 :: Ls, rem), step_mAR_r3 Ls rem,
          Or.inl ⟨(.mBR, .l2 :: Ls, rem), trivial, rfl⟩⟩
      | r4 =>
        rcases reach_sweepAL Ls (.r4 :: rem) with ⟨cfg', hstar, hout⟩
        exact ⟨cfg', ReachesPlus.trans_star (step_mAR_r4 Ls rem) hstar, hout⟩
  | mBR =>
    rcases Rs with _ | ⟨r, rem⟩
    · exact finish_BLRes (ReachesPlus.trans (step_mBR_nil Ls) (reach_sweepBL Ls [.r2]))
    · cases r with
      | r2 =>
        exact finish_BLRes (ReachesPlus.trans (step_mBR_r2 Ls rem) (reach_sweepBL Ls (.r3 :: rem)))
      | r3 =>
        exact ⟨evalCfg (.mAR, .l0 :: Ls, rem), step_mBR_r3 Ls rem,
          Or.inl ⟨(.mAR, .l0 :: Ls, rem), trivial, rfl⟩⟩
      | r4 =>
        exact ⟨evalCfg (.mBR, .l0 :: Ls, rem), step_mBR_r4 Ls rem,
          Or.inl ⟨(.mBR, .l0 :: Ls, rem), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.mAR, .mBR], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH4RB2RB4LA_2LB3LA3LB0RA0RB
