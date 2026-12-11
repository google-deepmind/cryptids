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
# Busy Beaver Machine `1RB2RA3LA4LA2RB_2LA---3LB1RA3RA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2RA3LA4LA2RB_2LA---3LB1RA3RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2RA3LA4LA2RB_2LAHHH3LB1RA3RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2RA3LA4LA2RB_2LA---3LB1RA3RA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 0, 2 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 4 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => none
  | 1, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 1, 3 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 3 Dir.right)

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

/-- Right-facing head modes for `1RB2RA3LA4LA2RB_2LA---3LB1RA3RA`. -/
inductive SegMode where
  | mAR
  | mBR
deriving DecidableEq

/-- Left half-tape sub-alphabet `{1, 2, 3}` (omitting `4` and `0`). -/
inductive SymL where
  | l1
  | l2
  | l3
deriving DecidableEq

/-- Right half-tape sub-alphabet `{2, 3, 4}` (omitting `1` and `0`). -/
inductive SymR where
  | r2
  | r3
  | r4
deriving DecidableEq

@[simp]
def lSym : SymL → Fin 5
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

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
  | [] => default
  | x :: xs => lSym x >> encL xs

@[simp]
def encR : List SymR → zB
  | [] => default
  | x :: xs => rSym x >> encR xs

@[simp]
def prepend3 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (3 : Fin 5) >> prepend3 k t

@[simp]
def pushR3 : ℕ → List SymR → List SymR
  | 0, Rs => Rs
  | k + 1, Rs => .r3 :: pushR3 k Rs

theorem encR_pushR3 : ∀ (k : ℕ) (Rs : List SymR), encR (pushR3 k Rs) = prepend3 k (encR Rs)
  | 0, _ => rfl
  | k + 1, Rs => by
    simp only [pushR3, encR, rSym, prepend3]
    exact congrArg ((3 : Fin 5) >> ·) (encR_pushR3 k Rs)

abbrev SegState := SegMode × ℕ × List SymL × List SymR

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [3] s.2.1, .finWord (s.2.2.2.map rWord)]

theorem encWords_lWord :
    ∀ Ls : List SymL, WordRunStack.encWords lWord Ls = encL Ls
  | [] => rfl
  | x :: Ls => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, lWord, encL,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (lSym x >> ·) (encWords_lWord Ls)

@[simp]
theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.2.1 := by
  simp only [segsL, WordRunStack.evalSegmentedHalf_finWord_map]
  exact encWords_lWord s.2.2.1

theorem encWords_rWord :
    ∀ Rs : List SymR, WordRunStack.encWords rWord Rs = encR Rs
  | [] => rfl
  | x :: Rs => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (rSym x >> ·) (encWords_rWord Rs)

theorem pow3_append_eq_prepend3 :
    ∀ (k : ℕ) (t : zB), (([3] : List (Fin 5)) ^ k) +> t = prepend3 k t
  | 0, _ => rfl
  | k + 1, t => by
    change ([3] ++ ([3] ^ k)) +> t = (3 : Fin 5) >> prepend3 k t
    simp only [List.cons_append, List.nil_append, listblank_append_cons,
      pow3_append_eq_prepend3 k t]

@[simp]
theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prepend3 s.2.1 (encR s.2.2.2) := by
  have hfin : evalSegmentedHalf [.finWord (s.2.2.2.map rWord)] = encR s.2.2.2 := by
    rw [WordRunStack.evalSegmentedHalf_finWord_map]
    exact encWords_rWord s.2.2.2
  rw [segsR, evalSegmentedHalf, evalSegRegion, hfin]
  exact pow3_append_eq_prepend3 s.2.1 (encR s.2.2.2)

theorem noFactor_4_encL :
    ∀ Ls : List SymL, WordRunStack.NoFactor [(4 : Fin 5)] (encL Ls)
  | [] => WordRunStack.noFactor_default [(4 : Fin 5)] 0 (by decide) (by decide)
  | x :: Ls => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(4 : Fin 5)] _ (encL Ls)
        (noFactor_4_encL Ls) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [(4 : Fin 5)]
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_4_encL s.2.2.1)

theorem noFactor_1_encR :
    ∀ Rs : List SymR, WordRunStack.NoFactor [(1 : Fin 5)] (encR Rs)
  | [] => WordRunStack.noFactor_default [(1 : Fin 5)] 0 (by decide) (by decide)
  | x :: Rs => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(1 : Fin 5)] _ (encR Rs)
        (noFactor_1_encR Rs) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_1_prepend3 :
    ∀ (k : ℕ) {t : zB}, WordRunStack.NoFactor [(1 : Fin 5)] t →
      WordRunStack.NoFactor [(1 : Fin 5)] (prepend3 k t)
  | 0, _, ht => ht
  | k + 1, t, ht =>
    WordRunStack.noFactor_cons_of_nth_ne [(1 : Fin 5)] (3 : Fin 5) (prepend3 k t)
      (noFactor_1_prepend3 k ht) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [(1 : Fin 5)]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1_prepend3 s.2.1 (noFactor_1_encR s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → ℕ → List SymL → List SymR → Cfg (Fin 5) (Fin 2)
  | .mAR, k, Ls, Rs =>
    (applyView (.id []) (encL Ls)) {{0}}> (applyView (.id []) (prepend3 k (encR Rs)))
  | .mBR, k, Ls, Rs =>
    (applyView (.id []) (encL Ls)) {{1}}> (applyView (.id []) (prepend3 k (encR Rs)))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2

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
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

@[simp]
def s₀ : SegState := (.mBR, 0, [.l1], [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, prepend3, encL, encR, lSym,
    listblank_append_nil, default_head5, default_tail5]
  execute

@[simp]
def cfgAL (Ls : List SymL) (k : ℕ) (Rs : List SymR) : Cfg (Fin 5) (Fin 2) :=
  (encL Ls) <{{0}} (prepend3 k (encR Rs))

@[simp]
def cfgBL (Ls : List SymL) (k : ℕ) (Rs : List SymR) : Cfg (Fin 5) (Fin 2) :=
  (encL Ls) <{{1}} (prepend3 k (encR Rs))

@[simp]
def sweepALOut : List SymL → ℕ → List SymR → SegState
  | [], k, Rs => (.mBR, k, [.l1], Rs)
  | .l1 :: Ls', k, Rs => (.mAR, k, .l2 :: Ls', Rs)
  | .l2 :: Ls', k, Rs => sweepALOut Ls' (k + 1) Rs
  | .l3 :: Ls', k, Rs => sweepALOut Ls' 0 (.r4 :: pushR3 k Rs)

theorem step_cfgAL_nil (k : ℕ) (Rs : List SymR) :
    (cfgAL [] k Rs) [target_tm]⊢⁺ evalCfg (.mBR, k, [.l1], Rs) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_cfgAL_l1 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgAL (.l1 :: Ls) k Rs) [target_tm]⊢⁺ evalCfg (.mAR, k, .l2 :: Ls, Rs) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l2 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgAL (.l2 :: Ls) k Rs) [target_tm]⊢⁺ cfgAL Ls (k + 1) Rs := by
  simp only [cfgAL, encL, lSym, prepend3,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l3 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgAL (.l3 :: Ls) k Rs) [target_tm]⊢⁺ cfgAL Ls 0 (.r4 :: pushR3 k Rs) := by
  simp only [cfgAL, encL, encR, lSym, rSym, prepend3, encR_pushR3,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepAL (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgAL Ls k Rs) [target_tm]⊢⁺ evalCfg (sweepALOut Ls k Rs) := by
  induction Ls generalizing k Rs with
  | nil =>
    simpa [sweepALOut] using step_cfgAL_nil k Rs
  | cons x Ls' ih =>
    cases x with
    | l1 =>
      simpa [sweepALOut] using step_cfgAL_l1 Ls' k Rs
    | l2 =>
      simp only [sweepALOut]
      exact ReachesPlus.trans (step_cfgAL_l2 Ls' k Rs) (ih (k + 1) Rs)
    | l3 =>
      simp only [sweepALOut]
      exact ReachesPlus.trans (step_cfgAL_l3 Ls' k Rs) (ih 0 (.r4 :: pushR3 k Rs))

theorem step_cfgBL_nil (k : ℕ) (Rs : List SymR) :
    (cfgBL [] k Rs) [target_tm]⊢⁺ evalCfg (.mBR, 0, [.l1], .r2 :: pushR3 k Rs) := by
  simp only [cfgBL, evalCfg, evalSegCfg, applyView, prepend3, encL, encR, lSym, rSym,
    encR_pushR3, listblank_append_nil, default_head5, default_tail5]
  execute

theorem step_cfgBL_l2 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgBL (.l2 :: Ls) k Rs) [target_tm]⊢⁺ cfgBL Ls (k + 1) Rs := by
  simp only [cfgBL, encL, lSym, prepend3,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l3 (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    (cfgBL (.l3 :: Ls) k Rs) [target_tm]⊢⁺ evalCfg (.mAR, k, .l1 :: Ls, Rs) := by
  simp only [cfgBL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepBL (Ls : List SymL) (k : ℕ) (Rs : List SymR) :
    ∃ cfg', ((cfgBL Ls k Rs) [target_tm]⊢* cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Ls generalizing k Rs with
  | nil =>
    exact ⟨evalCfg (.mBR, 0, [.l1], .r2 :: pushR3 k Rs), (step_cfgBL_nil k Rs).to_star,
      Or.inl ⟨(.mBR, 0, [.l1], .r2 :: pushR3 k Rs), trivial, rfl⟩⟩
  | cons x Ls' ih =>
    cases x with
    | l1 =>
      refine ⟨cfgBL (.l1 :: Ls') k Rs, ⟨0, rfl⟩, Or.inr ?_⟩
      simp [cfgBL, encL, lSym, Turing.ListBlank.head_cons, step, target_tm]
    | l2 =>
      rcases ih (k + 1) Rs with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesStar.trans (step_cfgBL_l2 Ls' k Rs).to_star hstar, hout⟩
    | l3 =>
      exact ⟨evalCfg (.mAR, k, .l1 :: Ls', Rs), (step_cfgBL_l3 Ls' k Rs).to_star,
        Or.inl ⟨(.mAR, k, .l1 :: Ls', Rs), trivial, rfl⟩⟩

theorem step_mAR_succ (k : ℕ) (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR (k + 1) Ls Rs) [target_tm]⊢⁺ cfgAL Ls 0 (.r4 :: pushR3 k Rs) := by
  simp only [evalSegCfg, cfgAL, applyView, prepend3, encR, rSym, encR_pushR3,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_nil (Ls : List SymL) :
    (evalSegCfg .mAR 0 Ls []) [target_tm]⊢⁺ evalCfg (.mBR, 0, .l1 :: Ls, []) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encL, encR, lSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mAR_r2 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR 0 Ls (.r2 :: Rs)) [target_tm]⊢⁺ cfgAL Ls 1 Rs := by
  simp only [evalSegCfg, cfgAL, applyView, prepend3, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_r3 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR 0 Ls (.r3 :: Rs)) [target_tm]⊢⁺ cfgAL Ls 0 (.r4 :: Rs) := by
  simp only [evalSegCfg, cfgAL, applyView, prepend3, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_r4 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mAR 0 Ls (.r4 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBR, 0, .l2 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encL, encR, lSym, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_succ (k : ℕ) (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR (k + 1) Ls Rs) [target_tm]⊢⁺ evalCfg (.mAR, k, .l1 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_nil (Ls : List SymL) :
    (evalSegCfg .mBR 0 Ls []) [target_tm]⊢⁺ cfgAL Ls 0 [.r2] := by
  simp only [evalSegCfg, cfgAL, applyView, prepend3, encR, rSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mBR_r2 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR 0 Ls (.r2 :: Rs)) [target_tm]⊢⁺ cfgBL Ls 1 Rs := by
  simp only [evalSegCfg, cfgBL, applyView, prepend3, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r3 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR 0 Ls (.r3 :: Rs)) [target_tm]⊢⁺ evalCfg (.mAR, 0, .l1 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encL, encR, lSym, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r4 (Ls : List SymL) (Rs : List SymR) :
    (evalSegCfg .mBR 0 Ls (.r4 :: Rs)) [target_tm]⊢⁺ evalCfg (.mAR, 0, .l3 :: Ls, Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encL, encR, lSym, rSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem segmented_step_sound (m : SegMode) (k : ℕ) (Ls : List SymL) (Rs : List SymR) :
    ∃ cfg', ((evalSegCfg m k Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mAR =>
    cases k with
    | succ k' =>
      let s' := sweepALOut Ls 0 (.r4 :: pushR3 k' Rs)
      exact ⟨evalCfg s',
        ReachesPlus.trans (step_mAR_succ k' Ls Rs) (reach_sweepAL Ls 0 (.r4 :: pushR3 k' Rs)),
        Or.inl ⟨s', trivial, rfl⟩⟩
    | zero =>
      rcases Rs with _ | ⟨r, rem⟩
      · exact ⟨evalCfg (.mBR, 0, .l1 :: Ls, []), step_mAR_nil Ls,
          Or.inl ⟨(.mBR, 0, .l1 :: Ls, []), trivial, rfl⟩⟩
      · cases r with
        | r2 =>
          let s' := sweepALOut Ls 1 rem
          exact ⟨evalCfg s',
            ReachesPlus.trans (step_mAR_r2 Ls rem) (reach_sweepAL Ls 1 rem),
            Or.inl ⟨s', trivial, rfl⟩⟩
        | r3 =>
          let s' := sweepALOut Ls 0 (.r4 :: rem)
          exact ⟨evalCfg s',
            ReachesPlus.trans (step_mAR_r3 Ls rem) (reach_sweepAL Ls 0 (.r4 :: rem)),
            Or.inl ⟨s', trivial, rfl⟩⟩
        | r4 =>
          exact ⟨evalCfg (.mBR, 0, .l2 :: Ls, rem), step_mAR_r4 Ls rem,
            Or.inl ⟨(.mBR, 0, .l2 :: Ls, rem), trivial, rfl⟩⟩
  | mBR =>
    cases k with
    | succ k' =>
      exact ⟨evalCfg (.mAR, k', .l1 :: Ls, Rs), step_mBR_succ k' Ls Rs,
        Or.inl ⟨(.mAR, k', .l1 :: Ls, Rs), trivial, rfl⟩⟩
    | zero =>
      rcases Rs with _ | ⟨r, rem⟩
      · let s' := sweepALOut Ls 0 [.r2]
        exact ⟨evalCfg s',
          ReachesPlus.trans (step_mBR_nil Ls) (reach_sweepAL Ls 0 [.r2]),
          Or.inl ⟨s', trivial, rfl⟩⟩
      · cases r with
        | r2 =>
          rcases reach_sweepBL Ls 1 rem with ⟨cfg', hstar, hout⟩
          exact ⟨cfg', ReachesPlus.trans_star (step_mBR_r2 Ls rem) hstar, hout⟩
        | r3 =>
          exact ⟨evalCfg (.mAR, 0, .l1 :: Ls, rem), step_mBR_r3 Ls rem,
            Or.inl ⟨(.mAR, 0, .l1 :: Ls, rem), trivial, rfl⟩⟩
        | r4 =>
          exact ⟨evalCfg (.mAR, 0, .l3 :: Ls, rem), step_mBR_r4 Ls rem,
            Or.inl ⟨(.mAR, 0, .l3 :: Ls, rem), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2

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

end BusyBeaver.M_1RB2RA3LA4LA2RB_2LAHHH3LB1RA3RA
