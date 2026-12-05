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
# Busy Beaver Machine `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Five head modes of Holdout `#227` (`1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB`). -/
inductive SegMode where
  | mAR0
  | mB
  | mD
  | mEL
  | mFL
deriving DecidableEq, Repr

/-- Left half-tape parameterized odd one-run word `0 :: 1^(2m+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: 1 :: oWord m

@[simp]
def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → ℕ → zB
  | [], b => (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ b) +> default)
  | m :: L, b => oneWord m +> encLeft L b

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

abbrev SegState := SegMode × List ℕ × ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map oneWord), .gadget [0], .reg [1] s.2.2.1]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_oneWord (L : List ℕ) (b : ℕ) :
    evalSegRegion (.finWord (L.map oneWord)) +>
      ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ b) +> (default : zB))) = encLeft L b := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons m rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (oneWord m) (evalSegRegion (.finWord (rest.map oneWord))) _

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, b, R)) = encLeft L b := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, ListBlank.append, evalSegRegion_oneWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, b, R)) = encRight R :=
  evalSegRegion_zWord R

/-- `([1] ^ b) +> default` keeps the factor `001` forbidden: every cell before `default` is `1`. -/
theorem noFactor_001_ones_pow (b : ℕ) :
    WordRunStack.NoFactor [0, 0, 1] ((([1] : List (Fin 2)) ^ b) +> (default : zB)) := by
  induction b with
  | zero =>
    simp only [pow_zero_list, listblank_append_nil]
    exact WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | succ b ih =>
    simp only [pow_succ_list, cons_append_list, List.nil_append, listblank_append_cons]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

/-- `oWord m = 1^(2m+1)` keeps the factor `001` forbidden: every cell it prepends is `1`. -/
theorem noFactor_001_oWord (m : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oWord m +> t) := by
  induction m with
  | zero =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ m ih =>
    simp only [oWord, ListBlank.append]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

/-- The factor `001` never occurs in `encLeft L b`: adjacent `0`s only occur in the blank tail. -/
theorem noFactor_001_encLeft (b : ℕ) :
    ∀ L : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLeft L b)
  | [] => by
    cases b with
    | zero =>
      simp only [encLeft, pow_zero_list, listblank_append_nil, zero_cons_default]
      exact WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
    | succ b =>
      simp only [encLeft]
      refine WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) _
        (noFactor_001_ones_pow (b + 1)) 1 (by decide) ?_
      rw [WordRunStack.nth_cons_one]
      simp only [pow_succ_list, cons_append_list, List.nil_append, listblank_append_cons,
        WordRunStack.nth_cons_zero]
      decide
  | m :: L => by
    simp only [encLeft, oneWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) _
      (noFactor_001_oWord m _ (noFactor_001_encLeft b L)) 1 (by decide) ?_
    rw [WordRunStack.nth_cons_one]
    cases m <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, L, b, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft b L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAR0, L, b, R => (applyView (.id []) (encLeft L b)) {{0}}> (applyView (.id []) (encRight R))
  | .mB, L, b, R => (applyView (.tail []) (encLeft L b)) {{1}}> (applyView (.id []) (encRight R))
  | .mD, L, b, R => (applyView (.tail []) (encLeft L b)) {{3}}> (applyView (.id []) (encRight R))
  | .mEL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{4}} (applyView (.id []) (encRight R))
  | .mFL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{5}} (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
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
  | mAR0 =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mB =>
    refine ⟨1, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mD =>
    refine ⟨3, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mEL =>
    refine ⟨4, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mFL =>
    refine ⟨5, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, L, b, R⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mAR0 => exact ⟨0, applyView (.id []) (encLeft L b), Or.inr (Or.inr rfl)⟩
  | mB => exact ⟨1, applyView (.tail []) (encLeft L b), Or.inr (Or.inr rfl)⟩
  | mD => exact ⟨3, applyView (.tail []) (encLeft L b), Or.inr (Or.inr rfl)⟩
  | mEL => exact ⟨4, applyView (.tail []) (encLeft L b), Or.inr (Or.inl rfl)⟩
  | mFL => exact ⟨5, applyView (.tail []) (encLeft L b), Or.inr (Or.inl rfl)⟩

@[simp]
def push11L : List ℕ → ℕ → List ℕ × ℕ
  | [], b => ([], b + 2)
  | m :: L, b => ((m + 1) :: L, b)

@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | k :: R => (k + 1) :: R

@[simp]
def push0Iter : ℕ → List ℕ → List ℕ
  | 0, R => R
  | n + 1, R => push0Iter n (push0R R)

@[simp]
def cfgC (L : List ℕ) (b : ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (applyView (.tail []) (encLeft L b)) <{{2}} (applyView (.id []) (encRight R))

@[simp]
def s₀ : SegState := (.mB, [], 1, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mB [] 1 [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
    listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_C_halt (R : List ℕ) :
    (step target_tm (cfgC [] 0 R)).isNone := by
  simp [cfgC, applyView, encLeft, pow_zero_list, listblank_append_nil,
    zero_cons_default, default_head, default_tail, step, target_tm]

theorem step_C_nil_1 (R : List ℕ) :
    (cfgC [] 1 R) [target_tm]⊢⁺ evalSegCfg .mEL [] 0 (0 :: 0 :: R) := by
  simp only [cfgC, evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
    listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_C_nil_succ2 (b : ℕ) (R : List ℕ) :
    (cfgC [] (b + 2) R) [target_tm]⊢⁺ evalSegCfg .mAR0 [] b (0 :: R) := by
  simp only [cfgC, evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
    listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_C_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (cfgC (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mEL L b (0 :: 0 :: R) := by
  cases L <;> (
    simp only [cfgC, evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_C_succ (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (cfgC ((m + 1) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mAR0 (m :: L) b (0 :: R) := by
  simp only [cfgC, evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_C_closed (L : List ℕ) (b : ℕ) (R : List ℕ)
    {c₀ : Cfg (Fin 2) (Fin 6)} (hc₀ : c₀ [target_tm]⊢⁺ cfgC L b R) :
    ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | mL, L⟩
  · rcases b with _ | _ | b'
    · exact ⟨cfgC [] 0 R, hc₀, Or.inr (step_C_halt R)⟩
    · exact ⟨evalCfg (.mEL, [], 0, 0 :: 0 :: R),
        stepPlus_trans hc₀ (step_C_nil_1 R),
        Or.inl ⟨(.mEL, [], 0, 0 :: 0 :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAR0, [], b', 0 :: R),
        stepPlus_trans hc₀ (step_C_nil_succ2 b' R),
        Or.inl ⟨(.mAR0, [], b', 0 :: R), trivial, rfl⟩⟩
  · exact ⟨evalCfg (.mEL, L, b, 0 :: 0 :: R),
      stepPlus_trans hc₀ (step_C_0 L b R),
      Or.inl ⟨(.mEL, L, b, 0 :: 0 :: R), trivial, rfl⟩⟩
  · exact ⟨evalCfg (.mAR0, mL :: L, b, 0 :: R),
      stepPlus_trans hc₀ (step_C_succ mL L b R),
      Or.inl ⟨(.mAR0, mL :: L, b, 0 :: R), trivial, rfl⟩⟩

theorem step_mAR0_nil (L : List ℕ) (b : ℕ) :
    (evalSegCfg .mAR0 L b []) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) b [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR0_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAR0 L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (0 :: L) b R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR0_succ (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAR0 L b ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mB (0 :: L) b (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_nil (L : List ℕ) (b : ℕ) :
    (evalSegCfg .mD L b []) [target_tm]⊢⁺ evalSegCfg .mEL L b [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mD L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR0 L b R := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mD_succ (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mD L b ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mEL L b (0 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mB_nil_to_C (L : List ℕ) (b : ℕ) :
    (evalSegCfg .mB L b []) [target_tm]⊢⁺ cfgC L b [0] := by
  simp only [evalSegCfg, cfgC, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mB_0_nil (L : List ℕ) (b : ℕ) :
    (evalSegCfg .mB L b [0]) [target_tm]⊢⁺
      evalSegCfg .mB (push11L L b).1 (push11L L b).2 [] := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push11L,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mB_0_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mB L b (0 :: 0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mD (push11L L b).1 (push11L L b).2 R := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push11L,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mB_0_succ (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mB L b (0 :: (k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mB (push11L L b).1 (push11L L b).2 (k :: R) := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push11L,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mB_succ_to_C (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mB L b ((k + 1) :: R)) [target_tm]⊢⁺ cfgC L b (0 :: k :: R) := by
  simp only [evalSegCfg, cfgC, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_nil_0 (R : List ℕ) :
    (evalSegCfg .mEL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 0 (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
    listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_nil_step (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL [] (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mEL [] b (push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL_nil_succ (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL [] (b + 1) R) [target_tm]⊢⁺
      evalSegCfg .mB [] 0 (0 :: push0Iter (b + 1) R) := by
  induction b generalizing R with
  | zero =>
    simp only [push0Iter]
    exact stepPlus_trans (step_mEL_nil_step 0 R) (step_mEL_nil_0 (push0R R))
  | succ b ih =>
    simp only [push0Iter]
    exact stepPlus_trans (step_mEL_nil_step (b + 1) R) (ih (push0R R))

theorem step_mEL_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mFL L b (0 :: push0R R) := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL_succ (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mEL ((m + 1) :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mEL (m :: L) b (push0R (push0R R)) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFL_nil_0 (R : List ℕ) :
    (evalSegCfg .mFL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 0 R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
    listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_nil_1_to_C (R : List ℕ) :
    (evalSegCfg .mFL [] 1 R) [target_tm]⊢⁺ cfgC [] 0 (0 :: push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, cfgC, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFL_nil_succ2 (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mFL [] (b + 2) R) [target_tm]⊢⁺ evalSegCfg .mB [] (b + 2) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
    listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_0_to_C (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mFL (0 :: L) b R) [target_tm]⊢⁺ cfgC L b (0 :: push0R R) := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, cfgC, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFL_succ (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mFL ((m + 1) :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mB ((m + 1) :: L) b R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem stepOut_trans {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hend⟩
  exact ⟨cfg', stepPlus_trans h1 h2p, hend⟩

theorem step_mB_zero_drain (L : List ℕ) (b : ℕ) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mB L b (0 :: R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L b with
  | nil =>
    exact ⟨evalCfg (.mB, (push11L L b).1, (push11L L b).2, []), step_mB_0_nil L b,
        Or.inl ⟨(.mB, (push11L L b).1, (push11L L b).2, []), trivial, rfl⟩⟩
  | cons d R₂ ih =>
    rcases d with _ | _ | kR₂
    · exact ⟨evalCfg (.mD, (push11L L b).1, (push11L L b).2, R₂), step_mB_0_0 L b R₂,
        Or.inl ⟨(.mD, (push11L L b).1, (push11L L b).2, R₂), trivial, rfl⟩⟩
    · exact stepOut_trans (step_mB_0_succ 0 L b R₂) (ih (push11L L b).1 (push11L L b).2)
    · exact ⟨evalCfg (.mB, (push11L L b).1, (push11L L b).2, (kR₂ + 1) :: R₂),
        step_mB_0_succ (kR₂ + 1) L b R₂,
        Or.inl ⟨(.mB, (push11L L b).1, (push11L L b).2, (kR₂ + 1) :: R₂), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg m L b R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mAR0 =>
    rcases R with _ | ⟨_ | kR, R⟩
    · exact ⟨evalCfg (.mB, 0 :: L, b, []), step_mAR0_nil L b,
        Or.inl ⟨(.mB, 0 :: L, b, []), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mD, 0 :: L, b, R), step_mAR0_0 L b R,
        Or.inl ⟨(.mD, 0 :: L, b, R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mB, 0 :: L, b, kR :: R), step_mAR0_succ kR L b R,
        Or.inl ⟨(.mB, 0 :: L, b, kR :: R), trivial, rfl⟩⟩
  | mD =>
    rcases R with _ | ⟨_ | kR, R⟩
    · exact ⟨evalCfg (.mEL, L, b, [0]), step_mD_nil L b,
        Or.inl ⟨(.mEL, L, b, [0]), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mAR0, L, b, R), step_mD_0 L b R,
        Or.inl ⟨(.mAR0, L, b, R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mEL, L, b, 0 :: kR :: R), step_mD_succ kR L b R,
        Or.inl ⟨(.mEL, L, b, 0 :: kR :: R), trivial, rfl⟩⟩
  | mB =>
    rcases R with _ | ⟨_ | kR, R⟩
    · exact step_C_closed L b [0] (step_mB_nil_to_C L b)
    · exact step_mB_zero_drain L b R
    · exact step_C_closed L b (0 :: kR :: R) (step_mB_succ_to_C kR L b R)
  | mEL =>
    rcases L with _ | ⟨_ | mL, L⟩
    · rcases b with _ | b'
      · exact ⟨evalCfg (.mB, [], 0, 0 :: R), step_mEL_nil_0 R,
          Or.inl ⟨(.mB, [], 0, 0 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mB, [], 0, 0 :: push0Iter (b' + 1) R), step_mEL_nil_succ b' R,
          Or.inl ⟨(.mB, [], 0, 0 :: push0Iter (b' + 1) R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mFL, L, b, 0 :: push0R R), step_mEL_0 L b R,
        Or.inl ⟨(.mFL, L, b, 0 :: push0R R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mEL, mL :: L, b, push0R (push0R R)), step_mEL_succ mL L b R,
        Or.inl ⟨(.mEL, mL :: L, b, push0R (push0R R)), trivial, rfl⟩⟩
  | mFL =>
    rcases L with _ | ⟨_ | mL, L⟩
    · rcases b with _ | _ | b'
      · exact ⟨evalCfg (.mB, [], 0, R), step_mFL_nil_0 R,
          Or.inl ⟨(.mB, [], 0, R), trivial, rfl⟩⟩
      · exact step_C_closed [] 0 (0 :: push0R R) (step_mFL_nil_1_to_C R)
      · exact ⟨evalCfg (.mB, [], b' + 2, R), step_mFL_nil_succ2 b' R,
          Or.inl ⟨(.mB, [], b' + 2, R), trivial, rfl⟩⟩
    · exact step_C_closed L b (0 :: push0R R) (step_mFL_0_to_C L b R)
    · exact ⟨evalCfg (.mB, (mL + 1) :: L, b, R), step_mFL_succ mL L b R,
        Or.inl ⟨(.mB, (mL + 1) :: L, b, R), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem is_segmented_cryptid_tm : IsSegmentedCryptid target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mAR0, .mB, .mD, .mEL, .mFL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB
