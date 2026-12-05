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
# Busy Beaver Machine `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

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

/-- Five head modes of Holdout `#635` (`1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`). -/
inductive SegMode where
  | mAR0
  | mB
  | mCL
  | mDL
  | mAL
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
  | .mCL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{2}} (applyView (.id []) (encRight R))
  | .mDL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{3}} (applyView (.id []) (encRight R))
  | .mAL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{0}} (applyView (.id []) (encRight R))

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
  | mCL =>
    refine ⟨2, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDL =>
    refine ⟨3, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, b, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAL =>
    refine ⟨0, .tail [], .id [], by decide, by decide, ?_⟩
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
  | mCL => exact ⟨2, applyView (.tail []) (encLeft L b), Or.inr (Or.inl rfl)⟩
  | mDL => exact ⟨3, applyView (.tail []) (encLeft L b), Or.inr (Or.inl rfl)⟩
  | mAL => exact ⟨0, applyView (.tail []) (encLeft L b), Or.inr (Or.inl rfl)⟩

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
def stepMacro : SegMode → List ℕ → ℕ → List ℕ → Option SegState
  | .mAR0, L, b, [] => some (.mB, 0 :: L, b, [])
  | .mAR0, L, b, 0 :: R =>
    let lb := push11L L b
    some (.mB, lb.1, lb.2, R)
  | .mAR0, L, b, (k + 1) :: R => some (.mB, 0 :: L, b, k :: R)
  | .mB, L, b, [] => some (.mAL, L, b, [0, 0])
  | .mB, L, b, 0 :: R => some (.mAR0, L, b, R)
  | .mB, L, b, 1 :: R => some (.mDL, L, b, 0 :: push0R R)
  | .mB, L, b, (k + 2) :: R => some (.mAL, L, b, 0 :: 0 :: k :: R)
  | .mCL, [], 0, R => some (.mB, [], 1, 0 :: 0 :: R)
  | .mCL, [], b + 1, R => some (.mB, [], 1, 0 :: 0 :: push0Iter (b + 1) R)
  | .mCL, 0 :: L, b, R => some (.mDL, L, b, 0 :: push0R R)
  | .mCL, (m + 1) :: L, b, R => some (.mCL, m :: L, b, push0R (push0R R))
  | .mDL, [], 0, R => some (.mB, [], 1, 0 :: R)
  | .mDL, [], 1, R => some (.mAL, [], 0, 0 :: 0 :: R)
  | .mDL, [], b + 2, R => some (.mAR0, [], b, push0R R)
  | .mDL, 0 :: L, b, R => some (.mAL, L, b, 0 :: 0 :: R)
  | .mDL, (m + 1) :: L, b, R => some (.mAR0, m :: L, b, push0R R)
  | .mAL, [], 0, R => some (.mB, [], 1, R)
  | .mAL, [], 1, R => some (.mB, [], 2, R)
  | .mAL, [], 2, _ => none
  | .mAL, [], b + 3, R => some (.mCL, [], b, 1 :: push0R R)
  | .mAL, 0 :: L, b, R =>
    let lb := push11L L b
    some (.mB, lb.1, lb.2, R)
  | .mAL, 1 :: L, b, R => some (.mDL, L, b, 0 :: 1 :: push0R R)
  | .mAL, (m + 2) :: L, b, R => some (.mCL, m :: L, b, 2 :: push0R R)

@[simp]
def s₀ : SegState := (.mB, [], 1, [])

theorem stepMacro_none_iff (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    stepMacro m L b R = none ↔ (m = .mAL ∧ L = [] ∧ b = 2) := by
  rcases L with _ | ⟨_ | _ | mL, L⟩ <;>
    rcases b with _ | _ | _ | b' <;>
    rcases R with _ | ⟨_ | _ | kR, R⟩ <;>
    cases m <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mB [] 1 [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR0_nil (L : List ℕ) (b : ℕ) :
    (evalSegCfg .mAR0 L b []) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) b [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR0_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAR0 L b (0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mB (push11L L b).1 (push11L L b).2 R := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push11L,
      pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAR0_succ (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAR0 L b ((k + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mB (0 :: L) b (k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mB_nil (L : List ℕ) (b : ℕ) :
    (evalSegCfg .mB L b []) [target_tm]⊢⁺ evalSegCfg .mAL L b [0, 0] := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mB_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mB L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR0 L b R := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mB_1 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mB L b (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mDL L b (0 :: push0R R) := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mB_succ2 (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mB L b ((k + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mAL L b (0 :: 0 :: k :: R) := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_nil_0 (R : List ℕ) :
    (evalSegCfg .mCL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil_step (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mCL [] b (push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_nil_succ (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL [] (b + 1) R) [target_tm]⊢⁺
      evalSegCfg .mB [] 1 (0 :: 0 :: push0Iter (b + 1) R) := by
  induction b generalizing R with
  | zero =>
    simp only [push0Iter]
    exact stepPlus_trans (step_mCL_nil_step 0 R) (step_mCL_nil_0 (push0R R))
  | succ b ih =>
    simp only [push0Iter]
    exact stepPlus_trans (step_mCL_nil_step (b + 1) R) (ih (push0R R))

theorem step_mCL_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mDL L b (0 :: push0R R) := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCL_succ (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mCL ((m + 1) :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mCL (m :: L) b (push0R (push0R R)) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mDL_nil_0 (R : List ℕ) :
    (evalSegCfg .mDL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_nil_1 (R : List ℕ) :
    (evalSegCfg .mDL [] 1 R) [target_tm]⊢⁺ evalSegCfg .mAL [] 0 (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_nil_succ2 (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mDL [] (b + 2) R) [target_tm]⊢⁺ evalSegCfg .mAR0 [] b (push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mDL_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mDL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mAL L b (0 :: 0 :: R) := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mDL_succ (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mDL ((m + 1) :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mAR0 (m :: L) b (push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_nil_0 (R : List ℕ) :
    (evalSegCfg .mAL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil_1 (R : List ℕ) :
    (evalSegCfg .mAL [] 1 R) [target_tm]⊢⁺ evalSegCfg .mB [] 2 R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil_2_halts (R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mAL [] 2 R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mAL [] 2 R) [target_tm]⊢⁺
      ((default : zB) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> encRight R)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, default_head]

theorem step_mAL_nil_succ3 (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAL [] (b + 3) R) [target_tm]⊢⁺ evalSegCfg .mCL [] b (1 :: push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      pow_zero_list, pow_succ_list, cons_append_list, List.nil_append,
      listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_0 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAL (0 :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mB (push11L L b).1 (push11L L b).2 R := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push11L,
      pow_zero_list, pow_succ_list, cons_append_list, listblank_append_nil, listblank_append_cons,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_1 (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAL (1 :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mDL L b (0 :: 1 :: push0R R) := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_succ2 (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalSegCfg .mAL ((m + 2) :: L) b R) [target_tm]⊢⁺
      evalSegCfg .mCL (m :: L) b (2 :: push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0R,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem segmented_step_sound (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ)
    (m' : SegMode) (L' : List ℕ) (b' : ℕ) (R' : List ℕ)
    (h : stepMacro m L b R = some (m', L', b', R')) :
    (evalSegCfg m L b R) [target_tm]⊢⁺ evalSegCfg m' L' b' R' := by
  cases m with
  | mAR0 =>
    rcases R with _ | ⟨_ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAR0_nil L b
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAR0_0 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAR0_succ kR L b R
  | mB =>
    rcases R with _ | ⟨_ | _ | kR, R⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mB_nil L b
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mB_0 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mB_1 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mB_succ2 kR L b R
  | mCL =>
    rcases L with _ | ⟨_ | mL, L⟩
    · rcases b with _ | b'
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mCL_nil_0 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mCL_nil_succ b' R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mCL_0 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mCL_succ mL L b R
  | mDL =>
    rcases L with _ | ⟨_ | mL, L⟩
    · rcases b with _ | _ | b'
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mDL_nil_0 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mDL_nil_1 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mDL_nil_succ2 b' R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mDL_0 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mDL_succ mL L b R
  | mAL =>
    rcases L with _ | ⟨_ | _ | mL, L⟩
    · rcases b with _ | _ | _ | b'
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAL_nil_0 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAL_nil_1 R
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAL_nil_succ3 b' R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAL_0 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAL_1 L b R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact step_mAL_succ2 mL L b R

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mAR0_drain (L : List ℕ) (b : ℕ) (R : List ℕ) :
    ∃ cfg', ((evalSegCfg .mAR0 L b R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L b with
  | nil =>
    exact ⟨_, step_mAR0_nil L b, Or.inl ⟨(_, _, _, _), trivial, rfl⟩⟩
  | cons d Rt ih =>
    rcases d with _ | _ | kR
    · exact ⟨_, step_mAR0_0 L b Rt, Or.inl ⟨(_, _, _, _), trivial, rfl⟩⟩
    · exact stepOut_trans
        (stepPlus_trans (step_mAR0_succ 0 L b Rt) (step_mB_0 (0 :: L) b Rt))
        (ih (0 :: L) b)
    · exact ⟨_, step_mAR0_succ (kR + 1) L b Rt, Or.inl ⟨(_, _, _, _), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, b, R⟩
  cases hm : m with
  | mAR0 => exact step_mAR0_drain L b R
  | _ =>
    rw [← hm]
    cases hsm : stepMacro m L b R with
    | some s' =>
      rcases s' with ⟨m', L', b', R'⟩
      exact ⟨evalCfg (m', L', b', R'), segmented_step_sound m L b R m' L' b' R' hsm,
        Or.inl ⟨(m', L', b', R'), trivial, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff m L b R).mp hsm with ⟨rfl, rfl, rfl⟩
      rcases step_mAL_nil_2_halts R with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩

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
    ⟨[.mAR0, .mB, .mCL, .mDL, .mAL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC
