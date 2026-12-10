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
# Busy Beaver Machine `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 0, 2 => some (some 1, Stmt.write 0 Dir.right)
  | 0, 3 => some (some 0, Stmt.write 0 Dir.left)
  | 0, 4 => some (some 0, Stmt.write 2 Dir.right)
  | 1, 0 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 2 => some (some 0, Stmt.write 3 Dir.right)
  | 1, 3 => some (some 1, Stmt.write 4 Dir.left)
  | 1, 4 => some (some 1, Stmt.write 0 Dir.left)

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

/-- Active head modes for `1RB---0RB0LA2RA_2LB2LA3RA4LB0LB`. -/
inductive SegMode where
  | mAR
  | mBR
  | mBL
deriving DecidableEq

/-- Left half-tape sub-alphabet `{0, 1, 2, 3}` (omitting `4`). -/
inductive TokL where
  | l0
  | l1
  | l2
  | l3
deriving DecidableEq

/-- Right half-tape sub-alphabet `{0, 2, 4}` (omitting `1` and `3`). -/
inductive TokR where
  | r0
  | r2
  | r4
deriving DecidableEq

@[simp]
def lSym : TokL → Fin 5
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2
  | .l3 => 3

@[simp]
def rSym : TokR → Fin 5
  | .r0 => 0
  | .r2 => 2
  | .r4 => 4

@[simp]
def lWord (x : TokL) : List (Fin 5) := [lSym x]

@[simp]
def rWord (x : TokR) : List (Fin 5) := [rSym x]

@[simp]
def prepend1 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (1 : Fin 5) >> prepend1 k t

@[simp]
def encL (k1 : ℕ) : List TokL → zB
  | [] => prepend1 k1 default
  | x :: xs => lSym x >> encL k1 xs

@[simp]
def encR : List TokR → zB
  | [] => default
  | x :: xs => rSym x >> encR xs

abbrev SegState := SegMode × List TokL × ℕ × List TokR

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.1.map lWord), .reg [1] s.2.2.1]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.2.map rWord)]

theorem pow1_append_default :
    ∀ k1 : ℕ, (([1] : List (Fin 5)) ^ k1) +> (default : zB) = prepend1 k1 default
  | 0 => rfl
  | k1 + 1 => by
    change ([1] ++ ([1] ^ k1)) +> (default : zB) = (1 : Fin 5) >> prepend1 k1 default
    simp only [List.cons_append, List.nil_append, listblank_append_cons, pow1_append_default k1]

theorem encWordsTail_lWord (k1 : ℕ) :
    ∀ L : List TokL, WordRunStack.encWordsTail lWord (prepend1 k1 default) L = encL k1 L
  | [] => rfl
  | x :: L => by
    simp only [WordRunStack.encWordsTail, lWord, encL, listblank_append_cons, listblank_append_nil]
    exact congrArg (lSym x >> ·) (encWordsTail_lWord k1 L)

private theorem evalSegmentedHalf_finWord_reg {Γ α : Type*} [Inhabited Γ]
    (w : α → List Γ) (u : List Γ) (n : ℕ) (xs : List α) :
    evalSegmentedHalf [.finWord (xs.map w), .reg u n] =
      WordRunStack.encWordsTail w ((u ^ n) +> default) xs := by
  simp only [evalSegmentedHalf, evalSegRegion]
  exact WordRunStack.evalSegRegion_finWord_map w xs ((u ^ n) +> default)

@[simp]
theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.2.1 s.2.1 := by
  rw [segsL, evalSegmentedHalf_finWord_reg, pow1_append_default]
  exact encWordsTail_lWord s.2.2.1 s.2.1

theorem encWords_rWord :
    ∀ R : List TokR, WordRunStack.encWords rWord R = encR R
  | [] => rfl
  | x :: R => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (rSym x >> ·) (encWords_rWord R)

@[simp]
theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rw [segsR, WordRunStack.evalSegmentedHalf_finWord_map]
  exact encWords_rWord s.2.2.2

theorem noFactor_4_prepend1 :
    ∀ k1 : ℕ, WordRunStack.NoFactor [(4 : Fin 5)] (prepend1 k1 default)
  | 0 => WordRunStack.noFactor_default [(4 : Fin 5)] 0 (by decide) (by decide)
  | k1 + 1 =>
    WordRunStack.noFactor_cons_of_nth_ne [(4 : Fin 5)] (1 : Fin 5) (prepend1 k1 default)
      (noFactor_4_prepend1 k1) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_4_encL (k1 : ℕ) :
    ∀ L : List TokL, WordRunStack.NoFactor [(4 : Fin 5)] (encL k1 L)
  | [] => noFactor_4_prepend1 k1
  | x :: L => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(4 : Fin 5)] _ (encL k1 L)
        (noFactor_4_encL k1 L) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [(4 : Fin 5)]
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_4_encL s.2.2.1 s.2.1)

theorem noFactor_1_encR :
    ∀ R : List TokR, WordRunStack.NoFactor [(1 : Fin 5)] (encR R)
  | [] => WordRunStack.noFactor_default [(1 : Fin 5)] 0 (by decide) (by decide)
  | x :: R => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(1 : Fin 5)] _ (encR R)
        (noFactor_1_encR R) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [(1 : Fin 5)]
    (fun s _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_1_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List TokL → ℕ → List TokR → Cfg (Fin 5) (Fin 2)
  | .mAR, L, k1, R => (applyView (.id []) (encL k1 L)) {{0}}> (applyView (.id []) (encR R))
  | .mBR, L, k1, R => (applyView (.id []) (encL k1 L)) {{1}}> (applyView (.id []) (encR R))
  | .mBL, L, k1, R => (applyView (.id []) (encL k1 L)) <{{1}} (applyView (.id []) (encR R))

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
    rintro ⟨_, L, k1, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, k1, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, k1, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

@[simp]
def s₀ : SegState := (.mBR, [], 1, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, encL, prepend1, encR,
    listblank_append_nil, default_head5, default_tail5]
  execute

@[simp]
def cfgAL (L : List TokL) (k1 : ℕ) (R : List TokR) : Cfg (Fin 5) (Fin 2) :=
  (encL k1 L) <{{0}} (encR R)

theorem step_cfgAL_nil_zero (R : List TokR) :
    (cfgAL [] 0 R) [target_tm]⊢⁺ evalCfg (.mBR, [], 1, R) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, prepend1, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_cfgAL_l0 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (cfgAL (.l0 :: L) k1 R) [target_tm]⊢⁺ evalCfg (.mBR, .l1 :: L, k1, R) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l2 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (cfgAL (.l2 :: L) k1 R) [target_tm]⊢⁺ evalCfg (.mBR, .l0 :: L, k1, R) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l3 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (cfgAL (.l3 :: L) k1 R) [target_tm]⊢⁺ cfgAL L k1 (.r0 :: R) := by
  simp only [cfgAL, encL, encR, lSym, rSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem drainL3_reach (L : List TokL) (k1 : ℕ) (R : List TokR) :
    ∃ cfg', ((cfgAL L k1 R) [target_tm]⊢* cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing k1 R with
  | nil =>
    cases k1 with
    | zero =>
      exact ⟨evalCfg (.mBR, [], 1, R), (step_cfgAL_nil_zero R).to_star,
        Or.inl ⟨(.mBR, [], 1, R), trivial, rfl⟩⟩
    | succ k =>
      refine ⟨cfgAL [] (k + 1) R, ⟨0, rfl⟩, Or.inr ?_⟩
      simp [cfgAL, encL, prepend1, Turing.ListBlank.head_cons, step, target_tm]
  | cons x xs ih =>
    cases x with
    | l0 =>
      exact ⟨evalCfg (.mBR, .l1 :: xs, k1, R), (step_cfgAL_l0 xs k1 R).to_star,
        Or.inl ⟨(.mBR, .l1 :: xs, k1, R), trivial, rfl⟩⟩
    | l1 =>
      refine ⟨cfgAL (.l1 :: xs) k1 R, ⟨0, rfl⟩, Or.inr ?_⟩
      simp [cfgAL, encL, lSym, Turing.ListBlank.head_cons, step, target_tm]
    | l2 =>
      exact ⟨evalCfg (.mBR, .l0 :: xs, k1, R), (step_cfgAL_l2 xs k1 R).to_star,
        Or.inl ⟨(.mBR, .l0 :: xs, k1, R), trivial, rfl⟩⟩
    | l3 =>
      rcases ih k1 (.r0 :: R) with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesStar.trans (step_cfgAL_l3 xs k1 R).to_star hstar, hout⟩

theorem stepOut_trans {c1 c2 : Cfg (Fin 5) (Fin 2)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hout⟩
  exact ⟨cfg', ReachesPlus.trans h1 h2p, hout⟩

theorem step_mBL_nil_zero (R : List TokR) :
    (evalSegCfg .mBL [] 0 R) [target_tm]⊢⁺ evalCfg (.mBL, [], 0, .r2 :: R) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, prepend1, encR, rSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mBL_nil_succ (k : ℕ) (R : List TokR) :
    (evalSegCfg .mBL [] (k + 1) R) [target_tm]⊢⁺ cfgAL [] k (.r2 :: R) := by
  simp only [evalSegCfg, cfgAL, applyView, encL, prepend1, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_l0 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBL (.l0 :: L) k1 R) [target_tm]⊢⁺ evalSegCfg .mBL L k1 (.r2 :: R) := by
  simp only [evalSegCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_l1 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBL (.l1 :: L) k1 R) [target_tm]⊢⁺ cfgAL L k1 (.r2 :: R) := by
  simp only [evalSegCfg, cfgAL, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_l2 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBL (.l2 :: L) k1 R) [target_tm]⊢⁺ evalCfg (.mAR, .l3 :: L, k1, R) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, lSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_l3 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBL (.l3 :: L) k1 R) [target_tm]⊢⁺ evalSegCfg .mBL L k1 (.r4 :: R) := by
  simp only [evalSegCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_mBL_sweep (L : List TokL) (k1 : ℕ) (R : List TokR) :
    ∃ cfg', ((evalSegCfg .mBL L k1 R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing k1 R with
  | nil =>
    cases k1 with
    | zero =>
      exact ⟨evalCfg (.mBL, [], 0, .r2 :: R), step_mBL_nil_zero R,
        Or.inl ⟨(.mBL, [], 0, .r2 :: R), trivial, rfl⟩⟩
    | succ k =>
      rcases drainL3_reach [] k (.r2 :: R) with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesPlus.trans_star (step_mBL_nil_succ k R) hstar, hout⟩
  | cons x xs ih =>
    cases x with
    | l0 =>
      exact stepOut_trans (step_mBL_l0 xs k1 R) (ih k1 (.r2 :: R))
    | l1 =>
      rcases drainL3_reach xs k1 (.r2 :: R) with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesPlus.trans_star (step_mBL_l1 xs k1 R) hstar, hout⟩
    | l2 =>
      exact ⟨evalCfg (.mAR, .l3 :: xs, k1, R), step_mBL_l2 xs k1 R,
        Or.inl ⟨(.mAR, .l3 :: xs, k1, R), trivial, rfl⟩⟩
    | l3 =>
      exact stepOut_trans (step_mBL_l3 xs k1 R) (ih k1 (.r4 :: R))

theorem step_mAR_nil (L : List TokL) (k1 : ℕ) :
    (evalSegCfg .mAR L k1 []) [target_tm]⊢⁺ evalCfg (.mBR, .l1 :: L, k1, []) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mAR_r0 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mAR L k1 (.r0 :: R)) [target_tm]⊢⁺ evalCfg (.mBR, .l1 :: L, k1, R) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_r2 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mAR L k1 (.r2 :: R)) [target_tm]⊢⁺ evalCfg (.mBR, .l0 :: L, k1, R) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_r4 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mAR L k1 (.r4 :: R)) [target_tm]⊢⁺ evalCfg (.mAR, .l2 :: L, k1, R) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_nil (L : List TokL) (k1 : ℕ) :
    (evalSegCfg .mBR L k1 []) [target_tm]⊢⁺ evalCfg (.mBL, L, k1, [.r2]) := by
  simp only [evalSegCfg, evalCfg, applyView, encR, rSym, listblank_append_nil,
    default_head5, default_tail5]
  execute

theorem step_mBR_r0 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBR L k1 (.r0 :: R)) [target_tm]⊢⁺ evalCfg (.mBL, L, k1, .r2 :: R) := by
  simp only [evalSegCfg, evalCfg, applyView, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r2 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBR L k1 (.r2 :: R)) [target_tm]⊢⁺ evalCfg (.mAR, .l3 :: L, k1, R) := by
  simp only [evalSegCfg, evalCfg, applyView, encL, encR, lSym, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r4 (L : List TokL) (k1 : ℕ) (R : List TokR) :
    (evalSegCfg .mBR L k1 (.r4 :: R)) [target_tm]⊢⁺ evalCfg (.mBL, L, k1, .r0 :: R) := by
  simp only [evalSegCfg, evalCfg, applyView, encR, rSym, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem segmented_step_sound (m : SegMode) (L : List TokL) (k1 : ℕ) (R : List TokR) :
    ∃ cfg', ((evalSegCfg m L k1 R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mAR =>
    rcases R with _ | ⟨r, rs⟩
    · exact ⟨evalCfg (.mBR, .l1 :: L, k1, []), step_mAR_nil L k1,
        Or.inl ⟨(.mBR, .l1 :: L, k1, []), trivial, rfl⟩⟩
    · cases r with
      | r0 =>
        exact ⟨evalCfg (.mBR, .l1 :: L, k1, rs), step_mAR_r0 L k1 rs,
          Or.inl ⟨(.mBR, .l1 :: L, k1, rs), trivial, rfl⟩⟩
      | r2 =>
        exact ⟨evalCfg (.mBR, .l0 :: L, k1, rs), step_mAR_r2 L k1 rs,
          Or.inl ⟨(.mBR, .l0 :: L, k1, rs), trivial, rfl⟩⟩
      | r4 =>
        exact ⟨evalCfg (.mAR, .l2 :: L, k1, rs), step_mAR_r4 L k1 rs,
          Or.inl ⟨(.mAR, .l2 :: L, k1, rs), trivial, rfl⟩⟩
  | mBR =>
    rcases R with _ | ⟨r, rs⟩
    · exact ⟨evalCfg (.mBL, L, k1, [.r2]), step_mBR_nil L k1,
        Or.inl ⟨(.mBL, L, k1, [.r2]), trivial, rfl⟩⟩
    · cases r with
      | r0 =>
        exact ⟨evalCfg (.mBL, L, k1, .r2 :: rs), step_mBR_r0 L k1 rs,
          Or.inl ⟨(.mBL, L, k1, .r2 :: rs), trivial, rfl⟩⟩
      | r2 =>
        exact ⟨evalCfg (.mAR, .l3 :: L, k1, rs), step_mBR_r2 L k1 rs,
          Or.inl ⟨(.mAR, .l3 :: L, k1, rs), trivial, rfl⟩⟩
      | r4 =>
        exact ⟨evalCfg (.mBL, L, k1, .r0 :: rs), step_mBR_r4 L k1 rs,
          Or.inl ⟨(.mBL, L, k1, .r0 :: rs), trivial, rfl⟩⟩
  | mBL =>
    exact reach_mBL_sweep L k1 R

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.mAR, .mBR, .mBL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH0RB0LA2RA_2LB2LA3RA4LB0LB
