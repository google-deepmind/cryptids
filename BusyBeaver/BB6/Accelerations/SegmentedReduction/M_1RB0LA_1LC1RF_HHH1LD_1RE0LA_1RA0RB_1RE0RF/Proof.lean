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
# Busy Beaver Machine `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.right)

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

/-- Three head modes of Holdout `#762` (`1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF`). -/
inductive SegMode where
  | mF
  | mA
  | mD
deriving DecidableEq, Repr

/-- Left half-tape word-stack alphabet: `L0 = [0]`, `L101 = [1, 0, 1]`, `L1111 = [1, 1, 1, 1]`. -/
inductive TokL where
  | L0
  | L101
  | L1111
deriving DecidableEq, Repr

@[simp]
def wordL : TokL → List (Fin 2)
  | .L0 => [0]
  | .L101 => [1, 0, 1]
  | .L1111 => [1, 1, 1, 1]

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List TokL → zB
  | [] => default
  | t :: L => wordL t +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

/-- Prepends a single `0` onto the right zero-run stack `encRight R`. -/
@[simp]
def push0 : List ℕ → List ℕ
  | [] => []
  | k :: R => (k + 1) :: R

theorem encRight_push0 (R : List ℕ) :
    encRight (push0 R) = (0 : Fin 2) >> encRight R := by
  cases R with
  | nil => simp [push0, encRight, zero_cons_default]
  | cons k rs => rfl

@[simp]
def pfxR : SegMode → List (Fin 2)
  | .mF => []
  | .mA => [0]
  | .mD => [1, 1]

abbrev SegState := SegMode × List TokL × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map wordL)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (pfxR s.1), .finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_wordL (L : List TokL) :
    evalSegRegion (.finWord (L.map wordL)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (wordL t) (evalSegRegion (.finWord (rest.map wordL))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List TokL) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_wordL L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List TokL) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = applyView (.id (pfxR m)) (encRight R) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, applyView, evalSegRegion_zWord]

theorem noFactor_01110_zero_cons (L : List TokL)
    (ih : WordRunStack.NoFactor [0, 1, 1, 1, 0] (encLeft L)) :
    WordRunStack.NoFactor [0, 1, 1, 1, 0] ((0 : Fin 2) >> encLeft L) := by
  cases L with
  | nil =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ]; decide)
  | cons t ls =>
    cases t with
    | L0 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ ih 1 (by decide)
        (by simp only [encLeft, wordL, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    | L101 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ ih 2 (by decide)
        (by simp only [encLeft, wordL, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    | L1111 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ ih 4 (by decide)
        (by simp only [encLeft, wordL, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_01110_zero_one_cons (L : List TokL)
    (h1 : WordRunStack.NoFactor [0, 1, 1, 1, 0] ((1 : Fin 2) >> encLeft L)) :
    WordRunStack.NoFactor [0, 1, 1, 1, 0] ((0 : Fin 2) >> (1 : Fin 2) >> encLeft L) := by
  cases L with
  | nil =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; decide)
  | cons t ls =>
    cases t with
    | L0 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ h1 2 (by decide)
        (by simp only [encLeft, wordL, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    | L101 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ h1 3 (by decide)
        (by simp only [encLeft, wordL, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    | L1111 =>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (0 : Fin 2) _ h1 4 (by decide)
        (by simp only [encLeft, wordL, ListBlank.append, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

/-- The factor `[0, 1, 1, 1, 0]` never occurs in `encLeft L`: runs of `1`s between `0`s have
    length `4k + {0, 1, 2} ≠ 3`. -/
theorem noFactor_01110_encLeft : ∀ L : List TokL, WordRunStack.NoFactor [0, 1, 1, 1, 0] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 1, 1, 1, 0] 1 (by decide) (by decide)
  | t :: L => by
    have ih := noFactor_01110_encLeft L
    cases t with
    | L0 =>
      simp only [encLeft, wordL, ListBlank.append]
      exact noFactor_01110_zero_cons L ih
    | L101 =>
      simp only [encLeft, wordL, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h2 := noFactor_01110_zero_one_cons L h1
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (1 : Fin 2) _ h2 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | L1111 =>
      simp only [encLeft, wordL, ListBlank.append]
      have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h2 := WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (1 : Fin 2) _ h1 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      have h3 := WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (1 : Fin 2) _ h2 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 1, 0] (1 : Fin 2) _ h3 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 1, 1, 1, 0]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_01110_encLeft L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List TokL → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mF, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))
  | .mA, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id [0]) (encRight R))
  | .mD, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id [1, 1]) (encRight R))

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
  | mF =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mD =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mF => exact ⟨5, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mA => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mD => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

@[simp]
def stepA : List TokL → List ℕ → SegState
  | [], R => (.mF, [.L101], R)
  | .L0 :: L, R => (.mD, L, R)
  | .L101 :: L, R => stepA L (0 :: 0 :: push0 R)
  | .L1111 :: L, R => stepA L (push0 (push0 (push0 (push0 R))))

@[simp]
def stepMacro : SegMode → List TokL → List ℕ → Option SegState
  | .mF, L, [] => some (.mA, L, [1, 0])
  | .mF, L, 0 :: R => some (.mF, .L0 :: L, R)
  | .mF, _, [1] => none
  | .mF, L, 1 :: 0 :: R => some (.mF, .L101 :: L, R)
  | .mF, _, 1 :: (_ + 1) :: _ => none
  | .mF, L, 2 :: R => some (.mA, L, push0 (push0 R))
  | .mF, L, 3 :: R => some (.mF, .L1111 :: L, R)
  | .mF, L, (k + 4) :: R => some (.mA, L, 1 :: 0 :: k :: R)
  | .mA, L, R => some (stepA L R)
  | .mD, [], R => some (.mF, [.L101], R)
  | .mD, .L0 :: L, R => some (.mF, .L101 :: L, R)
  | .mD, .L101 :: L, R => some (.mA, L, 0 :: 0 :: 0 :: 0 :: R)
  | .mD, .L1111 :: L, R => some (.mA, L, 3 :: 0 :: R)

@[simp]
def s₀ : SegState := (.mF, [.L101], [])

theorem stepMacro_none_iff (m : SegMode) (L : List TokL) (R : List ℕ) :
    stepMacro m L R = none ↔
      (m = .mF ∧ (R = [1] ∨ ∃ k R', R = 1 :: (k + 1) :: R')) := by
  cases m <;> cases R with
  | nil => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
  | cons r1 rs1 =>
    cases r1 with
    | zero => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
    | succ r1' =>
      cases r1' with
      | zero =>
        cases rs1 with
        | nil => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
        | cons r2 rs2 =>
          cases r2 <;> cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
      | succ r1'' =>
        cases r1'' with
        | zero => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
        | succ r1''' =>
          cases r1''' with
          | zero => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
          | succ k => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mF [.L101] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mF_nil (L : List TokL) :
    (evalSegCfg .mF L []) [target_tm]⊢⁺ evalSegCfg .mA L [1, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mF_0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mF L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mF (.L0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mF_1_0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mF L (1 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mF (.L101 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mF_2 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mF L (2 :: R)) [target_tm]⊢⁺ evalSegCfg .mA L (push0 (push0 R)) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRight_push0, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mF_3 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mF L (3 :: R)) [target_tm]⊢⁺ evalSegCfg .mF (.L1111 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mF_succ4 (k : ℕ) (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mF L ((k + 4) :: R)) [target_tm]⊢⁺ evalSegCfg .mA L (1 :: 0 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_nil (R : List ℕ) :
    (evalSegCfg .mA [] R) [target_tm]⊢⁺ evalSegCfg .mF [.L101] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_L0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mA (.L0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_L101 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mA (.L101 :: L) R) [target_tm]⊢⁺ evalSegCfg .mA L (0 :: 0 :: push0 R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRight_push0, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_L1111 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mA (.L1111 :: L) R) [target_tm]⊢⁺
      evalSegCfg .mA L (push0 (push0 (push0 (push0 R)))) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, encRight_push0, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem stepA_sound (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mA L R) [target_tm]⊢⁺ evalCfg (stepA L R) := by
  induction L generalizing R with
  | nil => exact step_mA_nil R
  | cons lt ls ih =>
    cases lt with
    | L0 => exact step_mA_L0 ls R
    | L101 => exact stepPlus_trans (step_mA_L101 ls R) (ih (0 :: 0 :: push0 R))
    | L1111 => exact stepPlus_trans (step_mA_L1111 ls R) (ih (push0 (push0 (push0 (push0 R)))))

theorem step_mD_nil (R : List ℕ) :
    (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mF [.L101] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_L0 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD (.L0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mF (.L101 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_L101 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD (.L101 :: L) R) [target_tm]⊢⁺ evalSegCfg .mA L (0 :: 0 :: 0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_L1111 (L : List TokL) (R : List ℕ) :
    (evalSegCfg .mD (.L1111 :: L) R) [target_tm]⊢⁺ evalSegCfg .mA L (3 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mF_1_nil_halts (L : List TokL) :
    ∃ cfg_h, ((evalSegCfg .mF L [1]) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mF L [1]) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (encLeft L))) <{{2}}
        (ListBlank.cons (1 : Fin 2) (default : zB))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem step_mF_1_succ_halts (k : ℕ) (L : List TokL) (R' : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mF L (1 :: (k + 1) :: R')) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mF L (1 :: (k + 1) :: R')) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (encLeft L))) <{{2}}
        (ListBlank.cons (1 : Fin 2) (zWord k +> encRight R'))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, wordL, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem segmented_step_sound (m : SegMode) (L : List TokL) (R : List ℕ)
    (m' : SegMode) (L' : List TokL) (R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mF =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mF_nil L
    | cons r1 rs1 =>
      cases r1 with
      | zero =>
        simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mF_0 L rs1
      | succ r1' =>
        cases r1' with
        | zero =>
          cases rs1 with
          | nil => simp [stepMacro] at h
          | cons r2 rs2 =>
            cases r2 with
            | zero =>
              simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mF_1_0 L rs2
            | succ k => simp [stepMacro] at h
        | succ r1'' =>
          cases r1'' with
          | zero =>
            simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mF_2 L rs1
          | succ r1''' =>
            cases r1''' with
            | zero =>
              simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mF_3 L rs1
            | succ k =>
              simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mF_succ4 k L rs1
  | mA =>
    simp only [stepMacro, Option.some.injEq] at h
    have h_a := stepA_sound L R
    rw [h] at h_a
    exact h_a
  | mD =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil R
    | cons lt ls =>
      cases lt with
      | L0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_L0 ls R
      | L101 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_L101 ls R
      | L1111 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_L1111 ls R

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hsm : stepMacro m L R with
  | some s' =>
    rcases s' with ⟨m', L', R'⟩
    exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
      Or.inl ⟨(m', L', R'), trivial, rfl⟩⟩
  | none =>
    rcases (stepMacro_none_iff m L R).mp hsm with ⟨rfl, rfl | ⟨k, R', rfl⟩⟩
    · rcases step_mF_1_nil_halts L with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩
    · rcases step_mF_1_succ_halts k L R' with ⟨cfg_h, hplus, hhalt⟩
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
    ⟨[.mF, .mA, .mD], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF
