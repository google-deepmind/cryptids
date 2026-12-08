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
public import BusyBeaver.Calculi.ProofKit

/-!
# Busy Beaver Machine `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def A : Fin 6 := 0
def B : Fin 6 := 1
def C : Fin 6 := 2
def D : Fin 6 := 3
def E : Fin 6 := 4
def F : Fin 6 := 5

/-- Five separator modes of Holdout `#132` (`1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`). -/
inductive SegMode where
  | mA
  | mB
  | mC
  | mD
  | mE
deriving DecidableEq, Repr

/-- Left digit word `1^a ++ [0]`. -/
def lWord (a : ℕ) : List (Fin 2) := (([1] : List (Fin 2)) ^ a) ++ [0]

/-- Right digit word `1^(d+1) ++ [0]`. -/
def rWord (d : ℕ) : List (Fin 2) := (([1] : List (Fin 2)) ^ (d + 1)) ++ [0]

/-- Left digit stack (inside-out order: head `a` is closest to the TM head). -/
def encLeft : List ℕ → zB
  | [] => default
  | a :: L => ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ a)

/-- Right digit stack (inside-out order: head `d` is closest to the TM head). -/
def encRight : List ℕ → zB
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight R).cons 0)

@[simp] theorem encLeft_nil : encLeft [] = default := rfl
@[simp] theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft (a :: L) = ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ a) := rfl
@[simp] theorem encRight_nil : encRight [] = default := rfl
@[simp] theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight R).cons 0) := rfl

/-- Increment the head digit of a left stack (or push `1` if empty), corresponding to `.cons 1`. -/
def bumpHeadL : List ℕ → List ℕ
  | [] => [1]
  | a :: L => (a + 1) :: L

/-- Increment the head digit of a right stack (or push `0` if empty), corresponding to `.cons 1`. -/
def bumpHeadR : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R

@[simp] theorem encLeft_cons_one (L : List ℕ) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHeadL L) := by
  cases L <;> simp [encLeft, bumpHeadL, HPow.hPow, List.replicate, List.flatten, zero_cons_default]

@[simp] theorem encRight_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encRight R = encRight (bumpHeadR R) := by
  cases R <;> simp [encRight, bumpHeadR, HPow.hPow, List.replicate, List.flatten, zero_cons_default]

local macro "gfinish" : tactic => `(tactic| (refine ⟨0, ?_⟩; simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]; try rfl))
local macro "gexecute" n:num : tactic => `(tactic| (
  iterate $n gstep
  gfinish))

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem evalSegRegion_lWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons a rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih, lWord]
    rw [listblank_append_right_assoc, listblank_append_right_assoc]
    rfl

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons d rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih, rWord]
    rw [listblank_append_right_assoc, listblank_append_right_assoc]
    rfl

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem noFactor_001_ones (k : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] ((([1] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, listblank_append_cons]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encRight : ∀ R : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | d :: R => by
    rw [encRight_cons]
    refine noFactor_001_ones (d + 1) ((encRight R).cons 0) ?_
    cases R with
    | nil =>
      change WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> default)
      rw [zero_cons_default]
      exact WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
    | cons d' R' =>
      refine WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (encRight (d' :: R'))
        (noFactor_001_encRight (d' :: R')) 1 (by decide) ?_
      rw [WordRunStack.nth_cons_succ, encRight_cons]
      simp only [pow_succ_list, cons_append_list, listblank_append_cons, WordRunStack.nth_cons_zero]
      decide

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encRight R⟩⟩

def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

def cfg_E (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, encRight R⟩⟩

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mA, L, R => cfg_A L R
  | .mB, L, R => cfg_B L R
  | .mC, L, R => cfg_C L R
  | .mD, L, R => cfg_D L R
  | .mE, L, R => cfg_E L R

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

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
  | mA =>
    refine ⟨A, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mB =>
    refine ⟨B, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mC =>
    refine ⟨C, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mD =>
    refine ⟨D, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mE =>
    refine ⟨E, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl

theorem segsL_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vR,
      (evalCfg s = ⟨some q, ⟨0, evalSegmentedHalf (segsL s), vR⟩⟩) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) <{{q}} vR) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) {{q}}> vR) := by
  rintro ⟨m, L, R⟩ _
  cases m with
  | mA => exact ⟨A, encRight R, Or.inl (by rw [evalSegmentedHalf_segsL]; rfl)⟩
  | mB => exact ⟨B, encRight R, Or.inl (by rw [evalSegmentedHalf_segsL]; rfl)⟩
  | mC => exact ⟨C, encRight R, Or.inl (by rw [evalSegmentedHalf_segsL]; rfl)⟩
  | mD => exact ⟨D, encRight R, Or.inl (by rw [evalSegmentedHalf_segsL]; rfl)⟩
  | mE => exact ⟨E, encRight R, Or.inl (by rw [evalSegmentedHalf_segsL]; rfl)⟩

/-- State `C` walks left across `1^k` (`C, 1 -> 1LC`). -/
theorem c_walk_left (k : ℕ) (l r : zB) :
    ((l <+ (([1] : List (Fin 2)) ^ k)) <{{C}} r) [target_tm]⊢*
    (l <{{C}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero =>
    dsimp [HPow.hPow, List.replicate, List.flatten]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : k + 1 = 1 + k := by omega
    rw [h_split, list_pow_add, listblank_append_right_assoc]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ k)) <+ (([1] : List (Fin 2)) ^ 1)) <{{C}} r)
        [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{C}} (([1] : List (Fin 2)) ^ 1 +> r)) := by
      dsimp [HPow.hPow, List.replicate, List.flatten]
      gexecute 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l (([1] : List (Fin 2)) ^ 1 +> r)) ?_
    rw [← listblank_append_right_assoc, list_pow_add_comm]

theorem rule_A_nil (L : List ℕ) :
    (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHeadL L) []) := by
  unfold cfg_A cfg_B
  rw [encRight_nil, ← encLeft_cons_one L]
  gexecute 1

theorem rule_A_zero (L R : List ℕ) :
    (cfg_A L (0 :: R)) [target_tm]⊢⁺ (cfg_E (bumpHeadL (bumpHeadL L)) R) := by
  unfold cfg_A cfg_E
  rw [encRight_cons 0 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 2

theorem rule_A_one (L R : List ℕ) :
    (cfg_A L (1 :: R)) [target_tm]⊢⁺ (cfg_A (bumpHeadL (bumpHeadL (bumpHeadL L))) R) := by
  unfold cfg_A
  rw [encRight_cons 1 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 5

theorem rule_A_ge2 (L R : List ℕ) (d : ℕ) :
    (cfg_A L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHeadL (bumpHeadL L)) (d :: R)) := by
  unfold cfg_A cfg_C
  rw [encRight_cons (d + 2) R, encRight_cons d R]
  have h1 : d + 2 + 1 = 3 + d := by omega
  have h2 : d + 1 = 1 + d := by omega
  rw [h1, h2, list_pow_add, list_pow_add, listblank_append_right_assoc, listblank_append_right_assoc]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 4

theorem rule_B_nil (R : List ℕ) :
    (cfg_B [] R) [target_tm]⊢⁺ (cfg_C [] (bumpHeadR R)) := by
  unfold cfg_B cfg_C
  rw [encLeft_nil, ← encRight_cons_one R]
  gexecute 1

theorem rule_B_zero (L R : List ℕ) :
    (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_C L (bumpHeadR R)) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons 0 L, ← encRight_cons_one R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 1

theorem rule_B_succ_nil (L : List ℕ) (a : ℕ) :
    (cfg_B ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_C L [a + 1]) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons (a + 1) L, encRight_nil]
  have h_pre : (⟨some B, ⟨0, ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)), default⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{C}} ((([1] : List (Fin 2)) ^ 1) +> ((encRight []).cons 0))) := by
    dsimp [HPow.hPow, List.replicate, List.flatten]
    gexecute 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1) ((encLeft L).cons 0) ((([1] : List (Fin 2)) ^ 1) +> ((encRight []).cons 0))) ?_
  rw [listblank_right_pow_add, ← encRight_cons (a + 1) []]
  gfinish

theorem rule_B_succ_cons (L R : List ℕ) (a d : ℕ) :
    (cfg_B ((a + 1) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_C L ((a + d + 2) :: R)) := by
  unfold cfg_B cfg_C
  rw [encLeft_cons (a + 1) L, encRight_cons d R]
  have h_pre : (⟨some B, ⟨0, ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)), (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight R).cons 0)⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{C}} ((([1] : List (Fin 2)) ^ (d + 2)) +> ((encRight R).cons 0))) := by
    dsimp [HPow.hPow, List.replicate, List.flatten]
    gexecute 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1) ((encLeft L).cons 0) ((([1] : List (Fin 2)) ^ (d + 2)) +> ((encRight R).cons 0))) ?_
  rw [listblank_right_pow_add]
  have h_add : (a + 1) + (d + 2) = (a + d + 2) + 1 := by omega
  rw [h_add, ← encRight_cons (a + d + 2) R]
  gfinish

theorem rule_C_nil (R : List ℕ) :
    (cfg_C [] R) [target_tm]⊢⁺ (cfg_A [1] R) := by
  unfold cfg_C cfg_A
  rw [encLeft_cons 1 [], encLeft_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 2

theorem rule_C_zero (L R : List ℕ) :
    (cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_A (bumpHeadL L) R) := by
  unfold cfg_C cfg_A
  rw [encLeft_cons 0 L]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 2

theorem rule_C_one_nil (R : List ℕ) :
    (cfg_C [1] R) [target_tm]⊢⁺ (cfg_C [] (1 :: R)) := by
  unfold cfg_C
  rw [encLeft_cons 1 [], encLeft_nil, encRight_cons 1 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 5

theorem rule_C_one_zero (L R : List ℕ) :
    (cfg_C (1 :: 0 :: L) R) [target_tm]⊢⁺ (cfg_C L (1 :: R)) := by
  unfold cfg_C
  rw [encLeft_cons 1 (0 :: L), encLeft_cons 0 L, encRight_cons 1 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 5

theorem rule_C_one_succ (L R : List ℕ) (b : ℕ) :
    (cfg_C (1 :: (b + 1) :: L) R) [target_tm]⊢⁺ (cfg_C L ((b + 2) :: R)) := by
  unfold cfg_C
  rw [encLeft_cons 1 ((b + 1) :: L), encLeft_cons (b + 1) L]
  have h_pre : (⟨some C, ⟨0, ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))).cons 0) <+ (([1] : List (Fin 2)) ^ 1), encRight R⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (b + 1))) <{{C}} ((([1] : List (Fin 2)) ^ 2) +> ((encRight R).cons 0))) := by
    dsimp [HPow.hPow, List.replicate, List.flatten]
    gexecute 5
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (b + 1) ((encLeft L).cons 0) ((([1] : List (Fin 2)) ^ 2) +> ((encRight R).cons 0))) ?_
  rw [listblank_right_pow_add, ← encRight_cons (b + 2) R]
  gfinish

theorem rule_C_ge2 (L R : List ℕ) (a : ℕ) :
    (cfg_C ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_A (1 :: a :: L) R) := by
  unfold cfg_C cfg_A
  rw [encLeft_cons (a + 2) L, encLeft_cons 1 (a :: L), encLeft_cons a L]
  rw [← listblank_append_pow_add ((encLeft L).cons 0) a 2]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 4

theorem rule_D_nil (L : List ℕ) :
    (cfg_D L []) [target_tm]⊢⁺ (cfg_A (bumpHeadL L) []) := by
  unfold cfg_D cfg_A
  rw [encRight_nil]
  gexecute 1

theorem rule_D_zero (L R : List ℕ) :
    (cfg_D L (0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: bumpHeadL L) R) := by
  unfold cfg_D
  rw [encRight_cons 0 R, encLeft_cons 0 (bumpHeadL L)]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 2

theorem rule_D_one_nil (R : List ℕ) :
    (cfg_D [] (1 :: R)) [target_tm]⊢⁺ (cfg_C [] (2 :: R)) := by
  unfold cfg_D cfg_C
  rw [encLeft_nil, encRight_cons 1 R, encRight_cons 2 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 7

theorem rule_D_one_zero (L R : List ℕ) :
    (cfg_D (0 :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_C L (2 :: R)) := by
  unfold cfg_D cfg_C
  rw [encLeft_cons 0 L, encRight_cons 1 R, encRight_cons 2 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 7

theorem rule_D_one_succ (L R : List ℕ) (a : ℕ) :
    (cfg_D ((a + 1) :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_C L ((a + 3) :: R)) := by
  unfold cfg_D cfg_C
  rw [encLeft_cons (a + 1) L, encRight_cons 1 R]
  have h_pre : (⟨some D, ⟨0, ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)), (([1] : List (Fin 2)) ^ 2) +> ((encRight R).cons 0)⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> ((encRight R).cons 0))) := by
    dsimp [HPow.hPow, List.replicate, List.flatten]
    gexecute 7
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1) ((encLeft L).cons 0) ((([1] : List (Fin 2)) ^ 3) +> ((encRight R).cons 0))) ?_
  rw [listblank_right_pow_add, ← encRight_cons (a + 3) R]
  gfinish

theorem rule_D_ge2 (L R : List ℕ) (d : ℕ) :
    (cfg_D L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHeadL (bumpHeadL L)) (d :: R)) := by
  unfold cfg_D cfg_B
  rw [encRight_cons (d + 2) R, encRight_cons d R]
  have h_split : d + 2 + 1 = 2 + (d + 1) := by omega
  rw [h_split, list_pow_add, listblank_append_right_assoc]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 4

def cfg_Halt (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some F, ⟨0, encLeft (bumpHeadL L), default⟩⟩

theorem rule_E_nil (L : List ℕ) :
    ((cfg_E L []) [target_tm]⊢⁺ (cfg_Halt L)) ∧ (step target_tm (cfg_Halt L)).isNone := by
  refine ⟨?_, rfl⟩
  unfold cfg_E cfg_Halt
  rw [encRight_nil]
  gexecute 1

theorem rule_E_zero (L R : List ℕ) :
    (cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_A (bumpHeadL (bumpHeadL L)) R) := by
  unfold cfg_E cfg_A
  rw [encRight_cons 0 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 2

theorem rule_E_one (L R : List ℕ) :
    (cfg_E L (1 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: bumpHeadL (bumpHeadL L)) R) := by
  unfold cfg_E cfg_D
  rw [encRight_cons 1 R, encLeft_cons 0 (bumpHeadL (bumpHeadL L))]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 3

theorem rule_E_two_nil (R : List ℕ) :
    (cfg_E [] (2 :: R)) [target_tm]⊢⁺ (cfg_C [] (3 :: R)) := by
  unfold cfg_E cfg_C
  rw [encLeft_nil, encRight_cons 2 R, encRight_cons 3 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 9

theorem rule_E_two_zero (L R : List ℕ) :
    (cfg_E (0 :: L) (2 :: R)) [target_tm]⊢⁺ (cfg_C L (3 :: R)) := by
  unfold cfg_E cfg_C
  rw [encLeft_cons 0 L, encRight_cons 2 R, encRight_cons 3 R]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 9

theorem rule_E_two_succ (L R : List ℕ) (a : ℕ) :
    (cfg_E ((a + 1) :: L) (2 :: R)) [target_tm]⊢⁺ (cfg_C L ((a + 4) :: R)) := by
  unfold cfg_E cfg_C
  rw [encLeft_cons (a + 1) L, encRight_cons 2 R]
  have h_pre : (⟨some E, ⟨0, ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)), (([1] : List (Fin 2)) ^ 3) +> ((encRight R).cons 0)⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{C}} ((([1] : List (Fin 2)) ^ 4) +> ((encRight R).cons 0))) := by
    dsimp [HPow.hPow, List.replicate, List.flatten]
    gexecute 9
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1) ((encLeft L).cons 0) ((([1] : List (Fin 2)) ^ 4) +> ((encRight R).cons 0))) ?_
  rw [listblank_right_pow_add, ← encRight_cons (a + 4) R]
  gfinish

theorem rule_E_ge3 (L R : List ℕ) (d : ℕ) :
    (cfg_E L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHeadL (bumpHeadL (bumpHeadL L))) (d :: R)) := by
  unfold cfg_E cfg_B
  rw [encRight_cons (d + 3) R, encRight_cons d R]
  have h_split : d + 3 + 1 = 3 + (d + 1) := by omega
  rw [h_split, list_pow_add, listblank_append_right_assoc]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 5

def s₀ : SegState := (.mB, [1], [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  change (init []) [target_tm]⊢⁺ cfg_B [1] []
  unfold cfg_B
  rw [encLeft_cons 1 [], encLeft_nil, encRight_nil]
  dsimp [HPow.hPow, List.replicate, List.flatten]
  gexecute 1

theorem stepOut_trans {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hend⟩
  exact ⟨cfg', stepPlus_trans h1 h2p, hend⟩

theorem step_mA_drain (L R : List ℕ) :
    ∃ cfg', ((evalCfg (.mA, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    exact ⟨evalCfg (.mB, bumpHeadL L, []), rule_A_nil L,
        Or.inl ⟨(.mB, bumpHeadL L, []), trivial, rfl⟩⟩
  | cons d R ih =>
    rcases d with _ | _ | d
    · exact ⟨evalCfg (.mE, bumpHeadL (bumpHeadL L), R), rule_A_zero L R,
        Or.inl ⟨(.mE, bumpHeadL (bumpHeadL L), R), trivial, rfl⟩⟩
    · exact stepOut_trans (rule_A_one L R) (ih (bumpHeadL (bumpHeadL (bumpHeadL L))))
    · exact ⟨evalCfg (.mC, bumpHeadL (bumpHeadL L), d :: R), rule_A_ge2 L R d,
        Or.inl ⟨(.mC, bumpHeadL (bumpHeadL L), d :: R), trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L R : List ℕ) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mA => exact step_mA_drain L R
  | mB =>
    rcases L with _ | ⟨_ | a, L⟩
    · exact ⟨evalCfg (.mC, [], bumpHeadR R), rule_B_nil R,
        Or.inl ⟨(.mC, [], bumpHeadR R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mC, L, bumpHeadR R), rule_B_zero L R,
        Or.inl ⟨(.mC, L, bumpHeadR R), trivial, rfl⟩⟩
    · rcases R with _ | ⟨d, R⟩
      · exact ⟨evalCfg (.mC, L, [a + 1]), rule_B_succ_nil L a,
          Or.inl ⟨(.mC, L, [a + 1]), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, (a + d + 2) :: R), rule_B_succ_cons L R a d,
          Or.inl ⟨(.mC, L, (a + d + 2) :: R), trivial, rfl⟩⟩
  | mC =>
    rcases L with _ | ⟨_ | _ | a, L⟩
    · exact ⟨evalCfg (.mA, [1], R), rule_C_nil R,
        Or.inl ⟨(.mA, [1], R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA, bumpHeadL L, R), rule_C_zero L R,
        Or.inl ⟨(.mA, bumpHeadL L, R), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | b, L⟩
      · exact ⟨evalCfg (.mC, [], 1 :: R), rule_C_one_nil R,
          Or.inl ⟨(.mC, [], 1 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, 1 :: R), rule_C_one_zero L R,
          Or.inl ⟨(.mC, L, 1 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, (b + 2) :: R), rule_C_one_succ L R b,
          Or.inl ⟨(.mC, L, (b + 2) :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mA, 1 :: a :: L, R), rule_C_ge2 L R a,
        Or.inl ⟨(.mA, 1 :: a :: L, R), trivial, rfl⟩⟩
  | mD =>
    rcases R with _ | ⟨_ | _ | d, R⟩
    · exact ⟨evalCfg (.mA, bumpHeadL L, []), rule_D_nil L,
        Or.inl ⟨(.mA, bumpHeadL L, []), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mD, 0 :: bumpHeadL L, R), rule_D_zero L R,
        Or.inl ⟨(.mD, 0 :: bumpHeadL L, R), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | a, L⟩
      · exact ⟨evalCfg (.mC, [], 2 :: R), rule_D_one_nil R,
          Or.inl ⟨(.mC, [], 2 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, 2 :: R), rule_D_one_zero L R,
          Or.inl ⟨(.mC, L, 2 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, (a + 3) :: R), rule_D_one_succ L R a,
          Or.inl ⟨(.mC, L, (a + 3) :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mB, bumpHeadL (bumpHeadL L), d :: R), rule_D_ge2 L R d,
        Or.inl ⟨(.mB, bumpHeadL (bumpHeadL L), d :: R), trivial, rfl⟩⟩
  | mE =>
    rcases R with _ | ⟨_ | _ | _ | d, R⟩
    · exact ⟨cfg_Halt L, (rule_E_nil L).1, Or.inr (rule_E_nil L).2⟩
    · exact ⟨evalCfg (.mA, bumpHeadL (bumpHeadL L), R), rule_E_zero L R,
        Or.inl ⟨(.mA, bumpHeadL (bumpHeadL L), R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mD, 0 :: bumpHeadL (bumpHeadL L), R), rule_E_one L R,
        Or.inl ⟨(.mD, 0 :: bumpHeadL (bumpHeadL L), R), trivial, rfl⟩⟩
    · rcases L with _ | ⟨_ | a, L⟩
      · exact ⟨evalCfg (.mC, [], 3 :: R), rule_E_two_nil R,
          Or.inl ⟨(.mC, [], 3 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, 3 :: R), rule_E_two_zero L R,
          Or.inl ⟨(.mC, L, 3 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mC, L, (a + 4) :: R), rule_E_two_succ L R a,
          Or.inl ⟨(.mC, L, (a + 4) :: R), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mB, bumpHeadL (bumpHeadL (bumpHeadL L)), d :: R), rule_E_ge3 L R d,
        Or.inl ⟨(.mB, bumpHeadL (bumpHeadL (bumpHeadL L)), d :: R), trivial, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2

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
    ⟨[.mA, .mB, .mC, .mD, .mE], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA
