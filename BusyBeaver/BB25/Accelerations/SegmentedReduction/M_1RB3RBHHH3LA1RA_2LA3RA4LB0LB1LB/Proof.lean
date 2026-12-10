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
# Busy Beaver Machine `1RB3RB---3LA1RA_2LA3RA4LB0LB1LB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB3RB---3LA1RA_2LA3RA4LB0LB1LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB3RB---3LA1RA_2LA3RA4LB0LB1LB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 3 Dir.right)
  | 0, 2 => none
  | 0, 3 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 4 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 3 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 4 Dir.left)
  | 1, 3 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 4 => some (some 1, Stmt.write 1 Dir.left)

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

/-- State-`B` (`q = 1`) boundary modes for `1RB3RB---3LA1RA_2LA3RA4LB0LB1LB`. -/
inductive SegMode where
  | mBR
  | mBL
deriving DecidableEq

/-- Left half-tape non-blank sub-alphabet `{1, 3}` (omitting `0`, `2`, and `4`). -/
inductive SymL where
  | l1
  | l3
deriving DecidableEq

/-- Right half-tape self-delimiting frame grammar `{[0], [1], [4], [3]^m ++ [2]}`
    (omitting factor `[3, 0]`). -/
inductive RFrame where
  | r0
  | r1
  | r4
  | r32 (m : ℕ)
deriving DecidableEq

@[simp]
def lSym : SymL → Fin 5
  | .l1 => 1
  | .l3 => 3

@[simp]
def lWord (x : SymL) : List (Fin 5) := [lSym x]

@[simp]
def rWord : RFrame → List (Fin 5)
  | .r0 => [0]
  | .r1 => [1]
  | .r4 => [4]
  | .r32 m => (([3] : List (Fin 5)) ^ m) ++ [2]

@[simp]
def prepend3 : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (3 : Fin 5) >> prepend3 k t

@[simp]
def encL : List SymL → zB
  | [] => default
  | x :: xs => lSym x >> encL xs

@[simp]
def pushL3 : ℕ → List SymL → List SymL
  | 0, Ls => Ls
  | k + 1, Ls => .l3 :: pushL3 k Ls

theorem encL_pushL3 : ∀ (k : ℕ) (Ls : List SymL), encL (pushL3 k Ls) = prepend3 k (encL Ls)
  | 0, _ => rfl
  | k + 1, Ls => by
    simp only [pushL3, encL, lSym, prepend3]
    exact congrArg ((3 : Fin 5) >> ·) (encL_pushL3 k Ls)

@[simp]
def encR : List RFrame → zB
  | [] => default
  | .r0 :: xs => (0 : Fin 5) >> encR xs
  | .r1 :: xs => (1 : Fin 5) >> encR xs
  | .r4 :: xs => (4 : Fin 5) >> encR xs
  | .r32 m :: xs => prepend3 m ((2 : Fin 5) >> encR xs)

abbrev SegState := SegMode × ℕ × List SymL × List RFrame

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [3] s.2.1, .finWord (s.2.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.2.map rWord)]

theorem encWords_lWord :
    ∀ Ls : List SymL, WordRunStack.encWords lWord Ls = encL Ls
  | [] => rfl
  | x :: Ls => by
    simp only [WordRunStack.encWords, WordRunStack.encWordsTail, lWord, encL,
      listblank_append_cons, listblank_append_nil]
    exact congrArg (lSym x >> ·) (encWords_lWord Ls)

theorem pow3_append_eq_prepend3 :
    ∀ (k : ℕ) (t : zB), (([3] : List (Fin 5)) ^ k) +> t = prepend3 k t
  | 0, _ => rfl
  | k + 1, t => by
    change ([3] ++ ([3] ^ k)) +> t = (3 : Fin 5) >> prepend3 k t
    simp only [List.cons_append, List.nil_append, listblank_append_cons,
      pow3_append_eq_prepend3 k t]

@[simp]
theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prepend3 s.2.1 (encL s.2.2.1) := by
  have hfin : evalSegmentedHalf [.finWord (s.2.2.1.map lWord)] = encL s.2.2.1 := by
    rw [WordRunStack.evalSegmentedHalf_finWord_map]
    exact encWords_lWord s.2.2.1
  rw [segsL, evalSegmentedHalf, evalSegRegion, hfin]
  exact pow3_append_eq_prepend3 s.2.1 (encL s.2.2.1)

theorem encWords_rWord :
    ∀ Rs : List RFrame, WordRunStack.encWords rWord Rs = encR Rs
  | [] => rfl
  | x :: Rs => by
    cases x with
    | r0 =>
      simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
        listblank_append_cons, listblank_append_nil]
      exact congrArg ((0 : Fin 5) >> ·) (encWords_rWord Rs)
    | r1 =>
      simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
        listblank_append_cons, listblank_append_nil]
      exact congrArg ((1 : Fin 5) >> ·) (encWords_rWord Rs)
    | r4 =>
      simp only [WordRunStack.encWords, WordRunStack.encWordsTail, rWord, encR,
        listblank_append_cons, listblank_append_nil]
      exact congrArg ((4 : Fin 5) >> ·) (encWords_rWord Rs)
    | r32 m =>
      rw [WordRunStack.encWords_cons, encWords_rWord Rs]
      simp only [rWord, encR]
      rw [WordRunStack.append_assoc_blank]
      simp only [listblank_append_cons, listblank_append_nil]
      exact pow3_append_eq_prepend3 m ((2 : Fin 5) >> encR Rs)

@[simp]
theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rw [segsR, WordRunStack.evalSegmentedHalf_finWord_map]
  exact encWords_rWord s.2.2.2

theorem noFactor_4_encL :
    ∀ Ls : List SymL, WordRunStack.NoFactor [(4 : Fin 5)] (encL Ls)
  | [] => WordRunStack.noFactor_default [(4 : Fin 5)] 0 (by decide) (by decide)
  | x :: Ls => by
    cases x <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [(4 : Fin 5)] _ (encL Ls)
        (noFactor_4_encL Ls) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_4_prepend3 :
    ∀ (k : ℕ) {t : zB}, WordRunStack.NoFactor [(4 : Fin 5)] t →
      WordRunStack.NoFactor [(4 : Fin 5)] (prepend3 k t)
  | 0, _, ht => ht
  | k + 1, t, ht =>
    WordRunStack.noFactor_cons_of_nth_ne [(4 : Fin 5)] (3 : Fin 5) (prepend3 k t)
      (noFactor_4_prepend3 k ht) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [(4 : Fin 5)]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_4_prepend3 s.2.1 (noFactor_4_encL s.2.2.1))

theorem noFactor_30_prepend3_two :
    ∀ (m : ℕ) {t : zB}, WordRunStack.NoFactor [(3 : Fin 5), (0 : Fin 5)] t →
      WordRunStack.NoFactor [(3 : Fin 5), (0 : Fin 5)] (prepend3 m ((2 : Fin 5) >> t))
  | 0, t, ht =>
    WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5), (0 : Fin 5)] (2 : Fin 5) t ht
      0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | 1, t, ht =>
    WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5), (0 : Fin 5)] (3 : Fin 5) ((2 : Fin 5) >> t)
      (noFactor_30_prepend3_two 0 ht)
      1 (by decide) (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | m + 2, t, ht =>
    WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5), (0 : Fin 5)] (3 : Fin 5)
      ((3 : Fin 5) >> prepend3 m ((2 : Fin 5) >> t))
      (noFactor_30_prepend3_two (m + 1) ht)
      1 (by decide) (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_30_encR :
    ∀ Rs : List RFrame, WordRunStack.NoFactor [(3 : Fin 5), (0 : Fin 5)] (encR Rs)
  | [] =>
    WordRunStack.noFactor_default [(3 : Fin 5), (0 : Fin 5)] 0 (by decide) (by decide)
  | x :: Rs => by
    cases x with
    | r0 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5), (0 : Fin 5)] (0 : Fin 5) (encR Rs)
        (noFactor_30_encR Rs) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
    | r1 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5), (0 : Fin 5)] (1 : Fin 5) (encR Rs)
        (noFactor_30_encR Rs) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
    | r4 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [(3 : Fin 5), (0 : Fin 5)] (4 : Fin 5) (encR Rs)
        (noFactor_30_encR Rs) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
    | r32 m =>
      exact noFactor_30_prepend3_two m (noFactor_30_encR Rs)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [(3 : Fin 5), (0 : Fin 5)]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_30_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → ℕ → List SymL → List RFrame → Cfg (Fin 5) (Fin 2)
  | .mBR, k, Ls, Rs =>
    (applyView (.id []) (prepend3 k (encL Ls))) {{1}}> (applyView (.id []) (encR Rs))
  | .mBL, k, Ls, Rs =>
    (applyView (.id []) (prepend3 k (encL Ls))) <{{1}} (applyView (.id []) (encR Rs))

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
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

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
def cfgAL (Ls : List SymL) (m : ℕ) (Rs : List RFrame) : Cfg (Fin 5) (Fin 2) :=
  (encL Ls) <{{0}} (encR (.r32 m :: Rs))

@[simp]
def sweepALOut : List SymL → ℕ → List RFrame → SegState
  | [], m, Rs => (.mBR, 0, [.l1], .r32 m :: Rs)
  | .l1 :: Ls', m, Rs => (.mBR, 1, Ls', .r32 m :: Rs)
  | .l3 :: Ls', m, Rs => sweepALOut Ls' (m + 1) Rs

theorem step_cfgAL_nil (m : ℕ) (Rs : List RFrame) :
    (cfgAL [] m Rs) [target_tm]⊢⁺ evalCfg (.mBR, 0, [.l1], .r32 m :: Rs) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, prepend3, encL, lSym,
    listblank_append_nil, default_head5, default_tail5]
  execute

theorem step_cfgAL_l1 (Ls : List SymL) (m : ℕ) (Rs : List RFrame) :
    (cfgAL (.l1 :: Ls) m Rs) [target_tm]⊢⁺ evalCfg (.mBR, 1, Ls, .r32 m :: Rs) := by
  simp only [cfgAL, evalCfg, evalSegCfg, applyView, prepend3, encL, lSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAL_l3 (Ls : List SymL) (m : ℕ) (Rs : List RFrame) :
    (cfgAL (.l3 :: Ls) m Rs) [target_tm]⊢⁺ cfgAL Ls (m + 1) Rs := by
  simp only [cfgAL, encL, encR, lSym, prepend3,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepAL (Ls : List SymL) (m : ℕ) (Rs : List RFrame) :
    (cfgAL Ls m Rs) [target_tm]⊢⁺ evalCfg (sweepALOut Ls m Rs) := by
  induction Ls generalizing m Rs with
  | nil =>
    simpa [sweepALOut] using step_cfgAL_nil m Rs
  | cons x Ls' ih =>
    cases x with
    | l1 =>
      simpa [sweepALOut] using step_cfgAL_l1 Ls' m Rs
    | l3 =>
      simp only [sweepALOut]
      exact ReachesPlus.trans (step_cfgAL_l3 Ls' m Rs) (ih (m + 1) Rs)

@[simp]
def cfgAR (k : ℕ) (Ls : List SymL) (Rs : List RFrame) : Cfg (Fin 5) (Fin 2) :=
  (prepend3 k (encL Ls)) {{0}}> (encR Rs)

theorem step_cfgAR_nil (k : ℕ) (Ls : List SymL) :
    (cfgAR k Ls []) [target_tm]⊢⁺ evalCfg (.mBR, 0, .l1 :: pushL3 k Ls, []) := by
  simp only [cfgAR, evalCfg, evalSegCfg, applyView, prepend3, encL, encR, lSym, encL_pushL3,
    listblank_append_nil, default_head5, default_tail5]
  execute

theorem step_cfgAR_r0 (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (cfgAR k Ls (.r0 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBR, 0, .l1 :: pushL3 k Ls, Rs) := by
  simp only [cfgAR, evalCfg, evalSegCfg, applyView, prepend3, encL, encR, lSym, encL_pushL3,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAR_r1 (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (cfgAR k Ls (.r1 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBR, k + 1, Ls, Rs) := by
  simp only [cfgAR, evalCfg, evalSegCfg, applyView, prepend3, encR,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAR_r4 (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (cfgAR k Ls (.r4 :: Rs)) [target_tm]⊢⁺ cfgAR 0 (.l1 :: pushL3 k Ls) Rs := by
  simp only [cfgAR, prepend3, encL, encR, lSym, encL_pushL3,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgAR_r32_succ (k : ℕ) (Ls : List SymL) (m : ℕ) (Rs : List RFrame) :
    (cfgAR k Ls (.r32 (m + 1) :: Rs)) [target_tm]⊢⁺ cfgAL (pushL3 k Ls) (m + 1) Rs := by
  simp only [cfgAR, cfgAL, prepend3, encR, encL_pushL3,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepAR (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    ∃ cfg', ((cfgAR k Ls Rs) [target_tm]⊢* cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Rs generalizing k Ls with
  | nil =>
    exact ⟨evalCfg (.mBR, 0, .l1 :: pushL3 k Ls, []), (step_cfgAR_nil k Ls).to_star,
      Or.inl ⟨(.mBR, 0, .l1 :: pushL3 k Ls, []), trivial, rfl⟩⟩
  | cons f rem ih =>
    cases f with
    | r0 =>
      exact ⟨evalCfg (.mBR, 0, .l1 :: pushL3 k Ls, rem), (step_cfgAR_r0 k Ls rem).to_star,
        Or.inl ⟨(.mBR, 0, .l1 :: pushL3 k Ls, rem), trivial, rfl⟩⟩
    | r1 =>
      exact ⟨evalCfg (.mBR, k + 1, Ls, rem), (step_cfgAR_r1 k Ls rem).to_star,
        Or.inl ⟨(.mBR, k + 1, Ls, rem), trivial, rfl⟩⟩
    | r4 =>
      rcases ih 0 (.l1 :: pushL3 k Ls) with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesStar.trans (step_cfgAR_r4 k Ls rem).to_star hstar, hout⟩
    | r32 m =>
      cases m with
      | zero =>
        refine ⟨cfgAR k Ls (.r32 0 :: rem), ⟨0, rfl⟩, Or.inr ?_⟩
        simp [cfgAR, encR, prepend3, Turing.ListBlank.head_cons, step, target_tm]
      | succ m' =>
        let s' := sweepALOut (pushL3 k Ls) (m' + 1) rem
        exact ⟨evalCfg s',
          (ReachesPlus.trans (step_cfgAR_r32_succ k Ls m' rem)
            (reach_sweepAL (pushL3 k Ls) (m' + 1) rem)).to_star,
          Or.inl ⟨s', trivial, rfl⟩⟩

@[simp]
def cfgBL (Ls : List SymL) (Rs : List RFrame) : Cfg (Fin 5) (Fin 2) :=
  (encL Ls) <{{1}} (encR Rs)

theorem step_cfgBL_nil (Rs : List RFrame) :
    (cfgBL [] Rs) [target_tm]⊢⁺ evalCfg (.mBR, 0, [.l1], .r32 0 :: Rs) := by
  simp only [cfgBL, evalCfg, evalSegCfg, applyView, prepend3, encL, encR, lSym,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head5, default_tail5]
  execute

theorem step_cfgBL_l1 (Ls : List SymL) (Rs : List RFrame) :
    (cfgBL (.l1 :: Ls) Rs) [target_tm]⊢⁺ cfgAR 1 Ls Rs := by
  simp only [cfgBL, cfgAR, prepend3, encL, lSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgBL_l3 (Ls : List SymL) (Rs : List RFrame) :
    (cfgBL (.l3 :: Ls) Rs) [target_tm]⊢⁺ cfgBL Ls (.r0 :: Rs) := by
  simp only [cfgBL, encL, encR, lSym,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem reach_sweepBL (Ls : List SymL) (Rs : List RFrame) :
    ∃ cfg', ((cfgBL Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Ls generalizing Rs with
  | nil =>
    exact ⟨evalCfg (.mBR, 0, [.l1], .r32 0 :: Rs), step_cfgBL_nil Rs,
      Or.inl ⟨(.mBR, 0, [.l1], .r32 0 :: Rs), trivial, rfl⟩⟩
  | cons x Ls' ih =>
    cases x with
    | l1 =>
      rcases reach_sweepAR 1 Ls' Rs with ⟨cfg', hstar, hout⟩
      exact ⟨cfg', ReachesPlus.trans_star (step_cfgBL_l1 Ls' Rs) hstar, hout⟩
    | l3 =>
      rcases ih (.r0 :: Rs) with ⟨cfg', hplus, hout⟩
      exact ⟨cfg', ReachesPlus.trans (step_cfgBL_l3 Ls' Rs) hplus, hout⟩

theorem step_mBR_nil (k : ℕ) (Ls : List SymL) :
    (evalSegCfg .mBR k Ls []) [target_tm]⊢⁺ cfgAL (pushL3 k Ls) 0 [] := by
  simp only [evalSegCfg, cfgAL, applyView, prepend3, encR, encL_pushL3,
    listblank_append_nil, default_head5, default_tail5]
  execute

theorem step_mBR_r0 (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (evalSegCfg .mBR k Ls (.r0 :: Rs)) [target_tm]⊢⁺ cfgAL (pushL3 k Ls) 0 Rs := by
  simp only [evalSegCfg, cfgAL, applyView, prepend3, encR, encL_pushL3,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r1 (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (evalSegCfg .mBR k Ls (.r1 :: Rs)) [target_tm]⊢⁺ cfgAR (k + 1) Ls Rs := by
  simp only [evalSegCfg, cfgAR, applyView, prepend3, encR,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r4 (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (evalSegCfg .mBR k Ls (.r4 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBL, k, Ls, .r1 :: Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, encR,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r32_zero (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (evalSegCfg .mBR k Ls (.r32 0 :: Rs)) [target_tm]⊢⁺ evalCfg (.mBL, k, Ls, .r4 :: Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encR,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_r32_succ (k : ℕ) (Ls : List SymL) (m : ℕ) (Rs : List RFrame) :
    (evalSegCfg .mBR k Ls (.r32 (m + 1) :: Rs)) [target_tm]⊢⁺
      evalCfg (.mBL, k, Ls, .r0 :: .r32 m :: Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encR,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_succ (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    (evalSegCfg .mBL (k + 1) Ls Rs) [target_tm]⊢⁺ evalCfg (.mBL, k, Ls, .r0 :: Rs) := by
  simp only [evalSegCfg, evalCfg, applyView, prepend3, encR,
    listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem segmented_step_sound (mode : SegMode) (k : ℕ) (Ls : List SymL) (Rs : List RFrame) :
    ∃ cfg', ((evalSegCfg mode k Ls Rs) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases mode with
  | mBR =>
    rcases Rs with _ | ⟨f, rem⟩
    · let s' := sweepALOut (pushL3 k Ls) 0 []
      exact ⟨evalCfg s',
        ReachesPlus.trans (step_mBR_nil k Ls) (reach_sweepAL (pushL3 k Ls) 0 []),
        Or.inl ⟨s', trivial, rfl⟩⟩
    · cases f with
      | r0 =>
        let s' := sweepALOut (pushL3 k Ls) 0 rem
        exact ⟨evalCfg s',
          ReachesPlus.trans (step_mBR_r0 k Ls rem) (reach_sweepAL (pushL3 k Ls) 0 rem),
          Or.inl ⟨s', trivial, rfl⟩⟩
      | r1 =>
        rcases reach_sweepAR (k + 1) Ls rem with ⟨cfg', hstar, hout⟩
        exact ⟨cfg', ReachesPlus.trans_star (step_mBR_r1 k Ls rem) hstar, hout⟩
      | r4 =>
        exact ⟨evalCfg (.mBL, k, Ls, .r1 :: rem), step_mBR_r4 k Ls rem,
          Or.inl ⟨(.mBL, k, Ls, .r1 :: rem), trivial, rfl⟩⟩
      | r32 m =>
        cases m with
        | zero =>
          exact ⟨evalCfg (.mBL, k, Ls, .r4 :: rem), step_mBR_r32_zero k Ls rem,
            Or.inl ⟨(.mBL, k, Ls, .r4 :: rem), trivial, rfl⟩⟩
        | succ m' =>
          exact ⟨evalCfg (.mBL, k, Ls, .r0 :: .r32 m' :: rem),
            step_mBR_r32_succ k Ls m' rem,
            Or.inl ⟨(.mBL, k, Ls, .r0 :: .r32 m' :: rem), trivial, rfl⟩⟩
  | mBL =>
    cases k with
    | succ k' =>
      exact ⟨evalCfg (.mBL, k', Ls, .r0 :: Rs), step_mBL_succ k' Ls Rs,
        Or.inl ⟨(.mBL, k', Ls, .r0 :: Rs), trivial, rfl⟩⟩
    | zero =>
      simpa [evalSegCfg, applyView, prepend3] using reach_sweepBL Ls Rs

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.mBR, .mBL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB3RBHHH3LA1RA_2LA3RA4LB0LB1LB
