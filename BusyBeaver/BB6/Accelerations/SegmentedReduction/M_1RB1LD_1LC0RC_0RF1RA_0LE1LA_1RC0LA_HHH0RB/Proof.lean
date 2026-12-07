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
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1;
             step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Five boundary-aligned head modes of Holdout `#763` (`1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`). -/
inductive SegMode where
  | BR
  | D0
  | CL
  | AL
  | C0
deriving DecidableEq, Repr

def ones : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => 1 :: ones n

def sepLWord (b : ℕ) : List (Fin 2) :=
  1 :: 0 :: match b % 4 with
    | 0 => []
    | 1 => [0]
    | 2 => [0, 0]
    | _ => [0, 0, 0]

def lWord (a b : ℕ) : List (Fin 2) :=
  ones a ++ sepLWord b

def sepRWord (b : ℕ) : List (Fin 2) :=
  1 :: 0 :: match b % 2 with
    | 0 => []
    | _ => [0]

def rWord : ℕ → ℕ → List (Fin 2)
  | 0, _ => [1, 0, 0]
  | 1, _ => [1, 1, 0, 0]
  | d + 2, b => 1 :: 1 :: (ones d ++ sepRWord b)

def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | (a, b) :: L => lWord a b +> encLeft L

def encRight : List (ℕ × ℕ) → zB
  | [] => default
  | (d, b) :: R => rWord d b +> encRight R

abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def topOnes : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: _ => a + 1

@[simp]
def sepZeroL (b : ℕ) : List (Fin 2) :=
  0 :: match b % 4 with
    | 0 => []
    | 1 => [0]
    | 2 => [0, 0]
    | _ => [0, 0, 0]

@[simp]
def restWordsL : List (ℕ × ℕ) → List (List (Fin 2))
  | [] => []
  | (_, b) :: Lt => sepZeroL b :: Lt.map (fun p => lWord p.1 p.2)

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] (topOnes s.2.1), .finWord (restWordsL s.2.1)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map fun p => rWord p.1 p.2)]

@[simp]
def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .D0, L, R => ⟨some 2, ⟨0, applyView (.id []) (encLeft L), applyView (.id []) (encRight R)⟩⟩
  | .CL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))
  | .AL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .C0, L, R => ⟨some 3, ⟨0, applyView (.id []) (encLeft L), applyView (.id []) (encRight R)⟩⟩

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (L.map fun p => lWord p.1 p.2)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord a b)
      (evalSegRegion (.finWord (rest.map fun p => lWord p.1 p.2))) default

theorem evalSegRegion_rWord (R : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (R.map fun p => rWord p.1 p.2)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    rcases p with ⟨d, b⟩
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord d b)
      (evalSegRegion (.finWord (rest.map fun p => rWord p.1 p.2))) default

theorem pow_one_ones : ∀ a : ℕ, (([1] : List (Fin 2)) ^ (a + 1)) = ones a ++ [1]
  | 0 => rfl
  | a + 1 => by
    change (1 : Fin 2) :: (([1] : List (Fin 2)) ^ (a + 1)) = 1 :: (ones a ++ [1])
    rw [pow_one_ones a]

theorem lWord_eq_pow_append (a b : ℕ) :
    lWord a b = (([1] : List (Fin 2)) ^ (a + 1)) ++ sepZeroL b := by
  rw [pow_one_ones a, List.append_assoc]
  rfl

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L := by
  cases L with
  | nil => simp [segsL, topOnes, restWordsL, evalSegmentedHalf, evalSegRegion, encLeft, listblank_append_nil]
  | cons p Lt =>
    rcases p with ⟨a, b⟩
    simp only [segsL, topOnes, restWordsL, evalSegmentedHalf, evalSegRegion, listblank_append_nil]
    rw [append_assoc_blank (sepZeroL b), evalSegRegion_lWord, ← append_assoc_blank, ← lWord_eq_pow_append]
    rfl

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

def badPat : List (Fin 2) := [0, 0, 0, 1]

def GoodR (t : zB) : Prop :=
  WordRunStack.NoFactor badPat t ∧ (t = default ∨ t.nth 0 = 1)

theorem goodR_default : GoodR default :=
  ⟨WordRunStack.noFactor_default badPat 3 (by decide) (by decide), Or.inl rfl⟩

theorem goodR_cons_one_of_noFactor {t : zB} (ht : WordRunStack.NoFactor badPat t) :
    GoodR ((1 : Fin 2) >> t) := by
  refine ⟨WordRunStack.noFactor_cons_of_nth_ne badPat 1 t ht 0 (by decide) ?_, Or.inr ?_⟩
  · rw [ListBlank.nth_zero, Turing.ListBlank.head_cons]
    decide
  · rw [ListBlank.nth_zero, Turing.ListBlank.head_cons]

theorem goodR_cons_one {t : zB} (h : GoodR t) : GoodR ((1 : Fin 2) >> t) :=
  goodR_cons_one_of_noFactor h.1

theorem goodR_cons_one_zero {t : zB} (h : GoodR t) :
    GoodR ((1 : Fin 2) >> (0 : Fin 2) >> t) := by
  rcases h.2 with rfl | ht1
  · rw [zero_cons_default]
    exact goodR_cons_one goodR_default
  · refine goodR_cons_one_of_noFactor
      (WordRunStack.noFactor_cons_of_nth_ne badPat 0 t h.1 1 (by decide) ?_)
    rw [WordRunStack.nth_cons_succ, ht1]
    decide

theorem goodR_cons_one_zero_zero {t : zB} (h : GoodR t) :
    GoodR ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t) := by
  rcases h.2 with rfl | ht1
  · rw [zero_cons_default, zero_cons_default]
    exact goodR_cons_one goodR_default
  · have h0 : WordRunStack.NoFactor badPat ((0 : Fin 2) >> t) := by
      refine WordRunStack.noFactor_cons_of_nth_ne badPat 0 t h.1 1 (by decide) ?_
      rw [WordRunStack.nth_cons_succ, ht1]
      decide
    refine goodR_cons_one_of_noFactor
      (WordRunStack.noFactor_cons_of_nth_ne badPat 0 ((0 : Fin 2) >> t) h0 2 (by decide) ?_)
    rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht1]
    decide

theorem goodR_ones (d : ℕ) {t : zB} (h : GoodR t) :
    GoodR ((ones d) +> t) := by
  induction d with
  | zero => exact h
  | succ d ih => exact goodR_cons_one ih

theorem goodR_rWord (d b : ℕ) {t : zB} (h : GoodR t) :
    GoodR (rWord d b +> t) := by
  rcases d with _ | _ | d
  · exact goodR_cons_one_zero_zero h
  · exact goodR_cons_one (goodR_cons_one_zero_zero h)
  · dsimp only [rWord, List.cons_append, ListBlank.append]
    rw [append_assoc_blank]
    refine goodR_cons_one (goodR_cons_one (goodR_ones d ?_))
    dsimp only [sepRWord, List.cons_append, ListBlank.append]
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rw [hb0]
      exact goodR_cons_one_zero h
    · rw [hb1]
      exact goodR_cons_one_zero_zero h

theorem goodR_encRight (R : List (ℕ × ℕ)) : GoodR (encRight R) := by
  induction R with
  | nil => exact goodR_default
  | cons p R' ih => exact goodR_rWord p.1 p.2 ih

def bumpHeadL : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 1)]
  | (a, b) :: L => (a + 1, b) :: L

def bumpHeadLN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => bumpHeadL L
  | d + 1, L => bumpHeadLN d (bumpHeadL L)

def decSepL (r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if r = 0 then bumpHeadL L else (0, r - 1) :: L

def bumpHeadR : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 1)]
  | (0, _) :: R => (1, 1) :: R
  | (1, _) :: R => (2, 1) :: R
  | (d + 2, b) :: R => (d + 3, b) :: R

def LastGe1 : List (ℕ × ℕ) → Prop
  | [] => True
  | [(d, _)] => 1 ≤ d
  | _ :: y :: R => LastGe1 (y :: R)

def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .BR => s.2.1 ≠ [] ∧ LastGe1 s.2.2
  | .D0 => LastGe1 s.2.2
  | .C0 => s.2.2 ≠ [] ∧ LastGe1 s.2.2
  | .AL => s.2.1 ≠ [] ∧ LastGe1 s.2.2 ∧ (∀ b L', s.2.1 = (0, b) :: L' → s.2.2 ≠ [])
  | .CL => s.2.1 ≠ [] ∧ s.2.2 ≠ [] ∧ LastGe1 (bumpHeadR s.2.2)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR badPat
    (fun ⟨m, L, R⟩ _ => by
      rw [evalSegmentedHalf_segsR]
      exact (goodR_encRight R).1)

def badPatL : List (Fin 2) := [0, 0, 0, 0, 0, 1]

def GoodL (t : zB) : Prop :=
  WordRunStack.NoFactor badPatL t ∧ (t = default ∨ t.nth 0 = 1)

theorem goodL_default : GoodL default :=
  ⟨WordRunStack.noFactor_default badPatL 5 (by decide) (by decide), Or.inl rfl⟩

theorem goodL_cons_one_of_noFactor {t : zB} (ht : WordRunStack.NoFactor badPatL t) :
    GoodL ((1 : Fin 2) >> t) := by
  refine ⟨WordRunStack.noFactor_cons_of_nth_ne badPatL 1 t ht 0 (by decide) ?_, Or.inr ?_⟩
  · rw [ListBlank.nth_zero, Turing.ListBlank.head_cons]; decide
  · rw [ListBlank.nth_zero, Turing.ListBlank.head_cons]

theorem goodL_cons_one {t : zB} (h : GoodL t) : GoodL ((1 : Fin 2) >> t) :=
  goodL_cons_one_of_noFactor h.1

theorem goodL_ones (a : ℕ) {t : zB} (h : GoodL t) : GoodL (ones a +> t) := by
  induction a with
  | zero => exact h
  | succ a ih => exact goodL_cons_one ih

theorem goodL_sepLWord (b : ℕ) {t : zB} (h : GoodL t) : GoodL (sepLWord b +> t) := by
  dsimp only [sepLWord, List.cons_append, ListBlank.append]
  have hmod : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases h.2 with rfl | ht1
  · rcases hmod with hb0 | hb1 | hb2 | hb3
    · rw [hb0]; simp only [ListBlank.append, zero_cons_default]; exact goodL_cons_one goodL_default
    · rw [hb1]; simp only [ListBlank.append, zero_cons_default]; exact goodL_cons_one goodL_default
    · rw [hb2]; simp only [ListBlank.append, zero_cons_default]; exact goodL_cons_one goodL_default
    · rw [hb3]; simp only [ListBlank.append, zero_cons_default]; exact goodL_cons_one goodL_default
  · have h0 : WordRunStack.NoFactor badPatL ((0 : Fin 2) >> t) := by
      refine WordRunStack.noFactor_cons_of_nth_ne badPatL 0 t h.1 1 (by decide) ?_
      rw [WordRunStack.nth_cons_succ, ht1]; decide
    have h00 : WordRunStack.NoFactor badPatL ((0 : Fin 2) >> (0 : Fin 2) >> t) := by
      refine WordRunStack.noFactor_cons_of_nth_ne badPatL 0 ((0 : Fin 2) >> t) h0 2 (by decide) ?_
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht1]; decide
    have h000 : WordRunStack.NoFactor badPatL ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t) := by
      refine WordRunStack.noFactor_cons_of_nth_ne badPatL 0 ((0 : Fin 2) >> (0 : Fin 2) >> t) h00 3 (by decide) ?_
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht1]; decide
    have h0000 : WordRunStack.NoFactor badPatL ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t) := by
      refine WordRunStack.noFactor_cons_of_nth_ne badPatL 0 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t) h000 4 (by decide) ?_
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht1]; decide
    have hmod : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hmod with hb0 | hb1 | hb2 | hb3
    · rw [hb0]; exact goodL_cons_one_of_noFactor h0
    · rw [hb1]; exact goodL_cons_one_of_noFactor h00
    · rw [hb2]; exact goodL_cons_one_of_noFactor h000
    · rw [hb3]; exact goodL_cons_one_of_noFactor h0000

theorem goodL_encLeft : ∀ L : List (ℕ × ℕ), GoodL (encLeft L)
  | [] => goodL_default
  | (a, b) :: L => by
    dsimp only [encLeft, lWord]
    rw [append_assoc_blank]
    exact goodL_ones a (goodL_sepLWord b (goodL_encLeft L))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL badPatL
    (fun ⟨_, L, _⟩ _ => by
      rw [evalSegmentedHalf_segsL]
      exact (goodL_encLeft L).1)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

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
  | BR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | D0 =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | CL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | AL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | C0 =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl

def stepMacro : SegMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Option SegState
  | .BR, [], _ => none
  | .BR, L, [] => some (.AL, bumpHeadL L, [])
  | .BR, _, (0, _) :: _ => none
  | .BR, L, (1, _) :: R' => some (.AL, (2, 0) :: L, R')
  | .BR, L, (2, b) :: R' =>
      if b % 2 = 0 then some (.BR, (1, 0) :: bumpHeadL L, R')
      else some (.BR, bumpHeadL L, (1, 1) :: R')
  | .BR, L, (d + 3, b) :: R' => some (.BR, bumpHeadLN d L, (2, b) :: R')
  | .D0, _, [] => none
  | .D0, _, [(0, _)] => none
  | .D0, _, (0, _) :: (0, _) :: _ => none
  | .D0, L, (0, _) :: (1, _) :: R'' =>
      some (.D0, (0, 2) :: L, bumpHeadR (bumpHeadR (bumpHeadR R'')))
  | .D0, L, (0, _) :: (2, b₂) :: R'' =>
      if b₂ % 2 = 0 then some (.BR, (1, 0) :: (0, 3) :: L, R'')
      else some (.BR, (0, 3) :: L, (1, 1) :: R'')
  | .D0, L, (0, _) :: (d₂ + 3, b₂) :: R'' =>
      some (.BR, (0, 3) :: L, (d₂ + 2, b₂) :: R'')
  | .D0, _, (1, _) :: _ => none
  | .D0, L, (2, b) :: R' =>
      if b % 2 = 0 then some (.BR, (1, 2) :: L, R')
      else some (.AL, (2, 2) :: L, R')
  | .D0, L, (3, b) :: R' =>
      if b % 2 = 0 then some (.BR, (1, 0) :: (0, 1) :: L, R')
      else some (.BR, (0, 1) :: L, (1, 1) :: R')
  | .D0, L, (d + 4, b) :: R' => some (.BR, (0, 1) :: L, (d + 2, b) :: R')
  | .CL, [], _ => none
  | .CL, (0, b) :: L', R => some (.BR, decSepL (b % 4) L', bumpHeadR R)
  | .CL, (a + 1, b) :: L', R => some (.AL, (a, b) :: L', bumpHeadR R)
  | .AL, [], _ => none
  | .AL, (0, b) :: L', R =>
      if b % 4 = 0 then some (.C0, L', bumpHeadR R)
      else some (.D0, decSepL (b % 4 - 1) L', bumpHeadR R)
  | .AL, (a + 1, b) :: L', R => some (.CL, (a, b) :: L', bumpHeadR R)
  | .C0, [], R => some (.D0, [(0, 1)], R)
  | .C0, [(0, b)], R =>
      if b % 4 = 0 then some (.BR, [(1, 0), (0, 1)], R)
      else some (.BR, (1, 0) :: decSepL (b % 4 - 1) [], R)
  | .C0, (0, b) :: (0, b') :: L'', R =>
      if b % 4 = 0 then
        if b' % 4 = 0 then some (.C0, L'', (2, 0) :: R)
        else some (.D0, decSepL (b' % 4 - 1) L'', (2, 0) :: R)
      else some (.BR, (1, 0) :: decSepL (b % 4 - 1) ((0, b') :: L''), R)
  | .C0, (0, b) :: (a' + 1, b') :: L'', R =>
      if b % 4 = 0 then some (.CL, (a', b') :: L'', (2, 0) :: R)
      else some (.BR, (1, 0) :: decSepL (b % 4 - 1) ((a' + 1, b') :: L''), R)
  | .C0, (1, b) :: L', R =>
      if b % 4 = 0 then some (.C0, L', (0, 1) :: R)
      else some (.D0, decSepL (b % 4 - 1) L', (0, 1) :: R)
  | .C0, (a + 2, b) :: L', R => some (.CL, (a, b) :: L', (0, 1) :: R)

def s₀ : SegState := (.BR, [(0, 1)], [])

theorem one_cons_encLeft (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHeadL L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp only [bumpHeadL, encLeft, lWord, ones, sepLWord, List.nil_append, ListBlank.append,
      zero_cons_default]
  · rfl

theorem one_cons_encRight (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHeadR R) := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, R'⟩
  · simp only [bumpHeadR, encRight, rWord, ListBlank.append, zero_cons_default]
  · rfl
  · rfl
  · rfl

theorem mod2_cases (b : ℕ) : b % 2 = 0 ∨ b % 2 = 1 := by omega

theorem mod4_cases (b : ℕ) : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega

theorem encLeft_zero_0 {b : ℕ} (hb : b % 4 = 0) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  dsimp [encLeft, lWord, ones, sepLWord]
  rw [hb]
  rfl

def sepLTail (r : ℕ) (L : List (ℕ × ℕ)) : zB :=
  match r with
  | 1 => encLeft L
  | 2 => (0 : Fin 2) >> encLeft L
  | _ => (0 : Fin 2) >> (0 : Fin 2) >> encLeft L

theorem encLeft_zero_pos {b : ℕ} (hb : b % 4 ≠ 0) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> sepLTail (b % 4) L ∧
      ((1 : Fin 2) >> sepLTail (b % 4) L) = encLeft (decSepL (b % 4 - 1) L) := by
  rcases mod4_cases b with h0 | h1 | h2 | h3
  · exact False.elim (hb h0)
  · refine ⟨?_, ?_⟩
    · dsimp [encLeft, lWord, ones, sepLWord, sepLTail]
      rw [h1]
      rfl
    · rw [h1]
      exact one_cons_encLeft L
  · refine ⟨?_, ?_⟩
    · dsimp [encLeft, lWord, ones, sepLWord, sepLTail]
      rw [h2]
      rfl
    · rw [h2]
      rfl
  · refine ⟨?_, ?_⟩
    · dsimp [encLeft, lWord, ones, sepLWord, sepLTail]
      rw [h3]
      rfl
    · rw [h3]
      rfl

theorem encRight_two_even {b : ℕ} (hb : b % 2 = 0) (R : List (ℕ × ℕ)) :
    encRight ((2, b) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  dsimp [encRight, rWord, ones, sepRWord]
  rw [hb]
  rfl

theorem encRight_two_odd {b : ℕ} (hb : b % 2 = 1) (R : List (ℕ × ℕ)) :
    encRight ((2, b) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  dsimp [encRight, rWord, ones, sepRWord]
  rw [hb]
  rfl

theorem encRight_three_even {b : ℕ} (hb : b % 2 = 0) (R : List (ℕ × ℕ)) :
    encRight ((3, b) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  dsimp [encRight, rWord, ones, sepRWord]
  rw [hb]
  rfl

theorem encRight_three_odd {b : ℕ} (hb : b % 2 = 1) (R : List (ℕ × ℕ)) :
    encRight ((3, b) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  dsimp [encRight, rWord, ones, sepRWord]
  rw [hb]
  rfl

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  simp only [init, Tape.mk₁, Tape.mk₂, ListBlank.mk, s₀, evalCfg, evalSegCfg, applyView,
    encLeft, encRight, lWord, ones, sepLWord, List.nil_append, ListBlank.append,
    zero_cons_default]
  execute

theorem raw_BR_nil (X : zB) :
    (((1 : Fin 2) >> X) {{1}}> default) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> X) <{{0}} default) := by
  execute

theorem raw_BR_zero_halts (X Y : zB) :
    ∃ cfg_h, ((X {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (X {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> X) {{5}}> ((0 : Fin 2) >> Y)) := by
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem raw_BR_one (X Y : zB) :
    (X {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> X) <{{0}} Y) := by
  execute

theorem raw_BR_two_even (X Y : zB) :
    (X {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> X) {{1}}> Y) := by
  execute

theorem raw_BR_step_one (X Z : zB) :
    (X {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
      (((1 : Fin 2) >> X) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute

theorem step_BR_ge3_one (d b : ℕ) (L R' : List (ℕ × ℕ)) :
    (evalSegCfg .BR L ((d + 3, b) :: R')) [target_tm]⊢⁺
      evalSegCfg .BR (bumpHeadL L) ((d + 2, b) :: R') := by
  dsimp only [evalSegCfg, applyView, listblank_append_nil]
  rw [← one_cons_encLeft L]
  cases d <;> exact raw_BR_step_one (encLeft L) _

theorem br_drain_ge3 (d b : ℕ) (L R' : List (ℕ × ℕ)) :
    (evalSegCfg .BR L ((d + 3, b) :: R')) [target_tm]⊢⁺
      evalSegCfg .BR (bumpHeadLN d L) ((2, b) :: R') := by
  induction d generalizing L with
  | zero =>
    exact step_BR_ge3_one 0 b L R'
  | succ d ih =>
    exact stepPlus_trans (step_BR_ge3_one (d + 1) b L R') (ih (bumpHeadL L))

theorem raw_D0_nil_halts (X : zB) :
    ∃ cfg_h, ((⟨some 2, ⟨0, X, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (⟨some 2, ⟨0, X, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (((0 : Fin 2) >> X) {{5}}> default) := by
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm, default_head]

theorem raw_D0_zero_zero_halts (X Y : zB) :
    ∃ cfg_h,
      ((⟨some 2, ⟨0, X,
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
          (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 :
      (⟨some 2, ⟨0, X,
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
          (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> X) {{5}}> ((0 : Fin 2) >> Y)) := by
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem raw_D0_zero_one (X Y : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ⟨some 2, ⟨0,
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X,
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_D0_zero_two_even (X Y : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) {{1}}> Y) := by
  execute

theorem raw_D0_zero_ge3 (X Z : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) {{1}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute

theorem raw_D0_one_halts (X Y : zB) :
    ∃ cfg_h,
      ((⟨some 2, ⟨0, X,
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 :
      (⟨some 2, ⟨0, X,
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) {{5}}>
        ((0 : Fin 2) >> Y)) := by
    execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem raw_D0_two_even (X Y : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) {{1}}> Y) := by
  execute

theorem raw_D0_two_odd (X Y : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) <{{0}} Y) := by
  execute

theorem raw_D0_three_even (X Y : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) {{1}}> Y) := by
  execute

theorem raw_D0_ge3 (X Z : zB) :
    (⟨some 2, ⟨0, X,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) {{1}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute

theorem raw_CL_zero (X Y : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> X) <{{3}} Y) [target_tm]⊢⁺
      (((1 : Fin 2) >> X) {{1}}> ((1 : Fin 2) >> Y)) := by
  execute

theorem raw_CL_succ (X Y : zB) :
    (((1 : Fin 2) >> X) <{{3}} Y) [target_tm]⊢⁺
      (X <{{0}} ((1 : Fin 2) >> Y)) := by
  execute

theorem raw_AL_zero_0 (X Y : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> X) <{{0}} Y) [target_tm]⊢⁺
      ⟨some 3, ⟨0, X, (1 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_AL_zero_pos (X Y : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) <{{0}} Y) [target_tm]⊢⁺
      ⟨some 2, ⟨0, (1 : Fin 2) >> X, (1 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_AL_succ (X Y : zB) :
    (((1 : Fin 2) >> X) <{{0}} Y) [target_tm]⊢⁺
      (X <{{3}} ((1 : Fin 2) >> Y)) := by
  execute

theorem raw_C0_nil (Y : zB) :
    (⟨some 3, ⟨0, default, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some 2, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default, Y⟩⟩ := by
  execute

theorem raw_C0_zero_pos (Z Y : zB) :
    (⟨some 3, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z, Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z) {{1}}> Y) := by
  execute

theorem raw_C0_zero_0_0 (X Y : zB) :
    (⟨some 3, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ⟨some 3, ⟨0, X, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_C0_zero_0_pos (Z Y : zB) :
    (⟨some 3, ⟨0,
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z, Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ⟨some 2, ⟨0, (1 : Fin 2) >> Z,
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_C0_zero_0_succ (X Y : zB) :
    (⟨some 3, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      (X <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Y)) := by
  execute

theorem raw_C0_one_0 (X Y : zB) :
    (⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ⟨some 3, ⟨0, X, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_C0_one_pos (Z Y : zB) :
    (⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z, Y⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ⟨some 2, ⟨0, (1 : Fin 2) >> Z, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y⟩⟩ := by
  execute

theorem raw_C0_ge2 (X Y : zB) :
    (⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (X <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Y)) := by
  execute

theorem stepMacro_sound :
    ∀ s : SegState, ValidSeg s →
      match stepMacro s.1 s.2.1 s.2.2 with
      | some s' => (evalCfg s) [target_tm]⊢⁺ evalCfg s'
      | none => ∃ c, ((evalCfg s) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone := by
  rintro ⟨m, L, R⟩ hValid
  cases m with
  | BR =>
    rcases L with _ | ⟨⟨a, bL⟩, L'⟩
    · exact False.elim (hValid.1 rfl)
    · rcases R with _ | ⟨⟨_ | _ | _ | d, bR⟩, R'⟩
      · dsimp [stepMacro, evalCfg, evalSegCfg, applyView, bumpHeadL]
        cases a <;> exact raw_BR_nil _
      · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
        exact raw_BR_zero_halts _ (encRight R')
      · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
        exact raw_BR_one (encLeft ((a, bL) :: L')) (encRight R')
      · dsimp [stepMacro]
        rcases mod2_cases bR with hb0 | hb1
        · rw [if_pos hb0]
          dsimp [evalCfg, evalSegCfg, applyView]
          have h10 : encLeft ((1, 0) :: bumpHeadL ((a, bL) :: L')) =
              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHeadL ((a, bL) :: L')) := rfl
          rw [encRight_two_even hb0 R', h10, ← one_cons_encLeft ((a, bL) :: L')]
          exact raw_BR_two_even (encLeft ((a, bL) :: L')) (encRight R')
        · have hne : bR % 2 ≠ 0 := by omega
          rw [if_neg hne]
          dsimp [evalCfg, evalSegCfg, applyView]
          rw [encRight_two_odd hb1 R', ← one_cons_encLeft ((a, bL) :: L')]
          exact raw_BR_step_one (encLeft ((a, bL) :: L')) ((0 : Fin 2) >> (0 : Fin 2) >> encRight R')
      · dsimp [stepMacro, evalCfg]
        exact br_drain_ge3 d bR ((a, bL) :: L') R'
  | D0 =>
    rcases R with _ | ⟨⟨_ | _ | _ | _ | d, bR⟩, R'⟩
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      exact raw_D0_nil_halts (encLeft L)
    · rcases R' with _ | ⟨⟨_ | _ | _ | d₂, b₂⟩, R''⟩
      · exact False.elim (Nat.not_succ_le_zero 0 hValid)
      · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
        exact raw_D0_zero_zero_halts (encLeft L) (encRight R'')
      · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
        rw [← one_cons_encRight (bumpHeadR (bumpHeadR R'')),
            ← one_cons_encRight (bumpHeadR R''),
            ← one_cons_encRight R'']
        exact raw_D0_zero_one (encLeft L) (encRight R'')
      · dsimp [stepMacro]
        have hR0 : encRight ((0, bR) :: (2, b₂) :: R'') =
            (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight ((2, b₂) :: R'') := rfl
        rcases mod2_cases b₂ with hb0 | hb1
        · rw [if_pos hb0]
          dsimp [evalCfg, evalSegCfg, applyView]
          rw [hR0, encRight_two_even hb0 R'']
          exact raw_D0_zero_two_even (encLeft L) (encRight R'')
        · have hne : b₂ % 2 ≠ 0 := by omega
          rw [if_neg hne]
          dsimp [evalCfg, evalSegCfg, applyView]
          rw [hR0, encRight_two_odd hb1 R'']
          exact raw_D0_zero_ge3 (encLeft L) ((0 : Fin 2) >> (0 : Fin 2) >> encRight R'')
      · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
        cases d₂ <;> exact raw_D0_zero_ge3 (encLeft L) _
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      exact raw_D0_one_halts (encLeft L) (encRight R')
    · dsimp [stepMacro]
      rcases mod2_cases bR with hb0 | hb1
      · rw [if_pos hb0]
        dsimp [evalCfg, evalSegCfg, applyView]
        rw [encRight_two_even hb0 R']
        exact raw_D0_two_even (encLeft L) (encRight R')
      · have hne : bR % 2 ≠ 0 := by omega
        rw [if_neg hne]
        dsimp [evalCfg, evalSegCfg, applyView]
        rw [encRight_two_odd hb1 R']
        exact raw_D0_two_odd (encLeft L) (encRight R')
    · dsimp [stepMacro]
      rcases mod2_cases bR with hb0 | hb1
      · rw [if_pos hb0]
        dsimp [evalCfg, evalSegCfg, applyView]
        rw [encRight_three_even hb0 R']
        exact raw_D0_three_even (encLeft L) (encRight R')
      · have hne : bR % 2 ≠ 0 := by omega
        rw [if_neg hne]
        dsimp [evalCfg, evalSegCfg, applyView]
        rw [encRight_three_odd hb1 R']
        exact raw_D0_ge3 (encLeft L) ((0 : Fin 2) >> (0 : Fin 2) >> encRight R')
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      cases d <;> exact raw_D0_ge3 (encLeft L) _
  | CL =>
    rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · exact False.elim (hValid.1 rfl)
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      rw [← one_cons_encRight R]
      rcases mod4_cases b with h0 | h1 | h2 | h3
      · rw [encLeft_zero_0 h0 L', h0]
        dsimp [decSepL]
        rw [← one_cons_encLeft L']
        exact raw_CL_zero (encLeft L') (encRight R)
      · dsimp [encLeft, lWord, ones, sepLWord]
        rw [h1]
        exact raw_CL_zero ((0 : Fin 2) >> encLeft L') (encRight R)
      · dsimp [encLeft, lWord, ones, sepLWord]
        rw [h2]
        exact raw_CL_zero ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L') (encRight R)
      · dsimp [encLeft, lWord, ones, sepLWord]
        rw [h3]
        exact raw_CL_zero ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L') (encRight R)
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      rw [← one_cons_encRight R]
      exact raw_CL_succ (encLeft ((a, b) :: L')) (encRight R)
  | AL =>
    rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · exact False.elim (hValid.1 rfl)
    · dsimp [stepMacro]
      by_cases hb : b % 4 = 0
      · rw [if_pos hb]
        dsimp [evalCfg, evalSegCfg, applyView]
        rw [encLeft_zero_0 hb L', ← one_cons_encRight R]
        exact raw_AL_zero_0 (encLeft L') (encRight R)
      · rw [if_neg hb]
        dsimp [evalCfg, evalSegCfg, applyView]
        rcases encLeft_zero_pos hb L' with ⟨hL1, hL2⟩
        rw [hL1, ← hL2, ← one_cons_encRight R]
        exact raw_AL_zero_pos _ (encRight R)
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      rw [← one_cons_encRight R]
      exact raw_AL_succ (encLeft ((a, b) :: L')) (encRight R)
  | C0 =>
    rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      exact raw_C0_nil (encRight R)
    · rcases L' with _ | ⟨⟨_ | a', b'⟩, L''⟩
      · dsimp [stepMacro]
        by_cases hb : b % 4 = 0
        · rw [if_pos hb]
          dsimp [evalCfg, evalSegCfg, applyView]
          have h10 : encLeft [(1, 0), (0, 1)] =
              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHeadL []) := rfl
          have h00 : encLeft [] = ((0 : Fin 2) >> (default : zB)) := zero_cons_default.symm
          rw [encLeft_zero_0 hb [], h00, h10, ← one_cons_encLeft []]
          exact raw_C0_zero_pos default (encRight R)
        · rw [if_neg hb]
          dsimp [evalCfg, evalSegCfg, applyView]
          have h10 : encLeft ((1, 0) :: decSepL (b % 4 - 1) []) =
              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft (decSepL (b % 4 - 1) []) := rfl
          rcases encLeft_zero_pos hb [] with ⟨hL1, hL2⟩
          rw [hL1, h10, ← hL2]
          exact raw_C0_zero_pos _ (encRight R)
      · dsimp [stepMacro]
        by_cases hb : b % 4 = 0
        · rw [if_pos hb]
          by_cases hb' : b' % 4 = 0
          · rw [if_pos hb']
            dsimp [evalCfg, evalSegCfg, applyView]
            rw [encLeft_zero_0 hb ((0, b') :: L''), encLeft_zero_0 hb' L'']
            exact raw_C0_zero_0_0 (encLeft L'') (encRight R)
          · rw [if_neg hb']
            dsimp [evalCfg, evalSegCfg, applyView]
            rw [encLeft_zero_0 hb ((0, b') :: L'')]
            rcases encLeft_zero_pos hb' L'' with ⟨hL1, hL2⟩
            rw [hL1, ← hL2]
            exact raw_C0_zero_0_pos _ (encRight R)
        · rw [if_neg hb]
          dsimp [evalCfg, evalSegCfg, applyView]
          have h10 : encLeft ((1, 0) :: decSepL (b % 4 - 1) ((0, b') :: L'')) =
              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                encLeft (decSepL (b % 4 - 1) ((0, b') :: L'')) := rfl
          rcases encLeft_zero_pos hb ((0, b') :: L'') with ⟨hL1, hL2⟩
          rw [hL1, h10, ← hL2]
          exact raw_C0_zero_pos _ (encRight R)
      · dsimp [stepMacro]
        by_cases hb : b % 4 = 0
        · rw [if_pos hb]
          dsimp [evalCfg, evalSegCfg, applyView]
          rw [encLeft_zero_0 hb ((a' + 1, b') :: L'')]
          exact raw_C0_zero_0_succ (encLeft ((a', b') :: L'')) (encRight R)
        · rw [if_neg hb]
          dsimp [evalCfg, evalSegCfg, applyView]
          have h10 : encLeft ((1, 0) :: decSepL (b % 4 - 1) ((a' + 1, b') :: L'')) =
              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                encLeft (decSepL (b % 4 - 1) ((a' + 1, b') :: L'')) := rfl
          rcases encLeft_zero_pos hb ((a' + 1, b') :: L'') with ⟨hL1, hL2⟩
          rw [hL1, h10, ← hL2]
          exact raw_C0_zero_pos _ (encRight R)
    · dsimp [stepMacro]
      by_cases hb : b % 4 = 0
      · rw [if_pos hb]
        dsimp [evalCfg, evalSegCfg, applyView]
        have h1 : encLeft ((1, b) :: L') = (1 : Fin 2) >> encLeft ((0, b) :: L') := rfl
        rw [h1, encLeft_zero_0 hb L']
        exact raw_C0_one_0 (encLeft L') (encRight R)
      · rw [if_neg hb]
        dsimp [evalCfg, evalSegCfg, applyView]
        have h1 : encLeft ((1, b) :: L') = (1 : Fin 2) >> encLeft ((0, b) :: L') := rfl
        rcases encLeft_zero_pos hb L' with ⟨hL1, hL2⟩
        rw [h1, hL1, ← hL2]
        exact raw_C0_one_pos _ (encRight R)
    · dsimp [stepMacro, evalCfg, evalSegCfg, applyView]
      exact raw_C0_ge2 (encLeft ((a, b) :: L')) (encRight R)

theorem bumpHeadL_ne_nil (L : List (ℕ × ℕ)) : bumpHeadL L ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> exact List.cons_ne_nil _ _

theorem bumpHeadLN_ne_nil (d : ℕ) (L : List (ℕ × ℕ)) : bumpHeadLN d L ≠ [] := by
  induction d generalizing L with
  | zero => exact bumpHeadL_ne_nil L
  | succ d ih => exact ih (bumpHeadL L)

theorem decSepL_ne_nil (r : ℕ) (L : List (ℕ × ℕ)) : decSepL r L ≠ [] := by
  dsimp only [decSepL]
  split_ifs
  · exact bumpHeadL_ne_nil L
  · exact List.cons_ne_nil _ _

theorem bumpHeadR_ne_nil (R : List (ℕ × ℕ)) : bumpHeadR R ≠ [] := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, R'⟩ <;> exact List.cons_ne_nil _ _

theorem lastGe1_cons_pos {d b : ℕ} {R : List (ℕ × ℕ)} (hd : 1 ≤ d) (hR : LastGe1 R) :
    LastGe1 ((d, b) :: R) := by
  cases R with
  | nil => exact hd
  | cons y R' => exact hR

theorem lastGe1_cons_nonempty (p : ℕ × ℕ) {R : List (ℕ × ℕ)} (hne : R ≠ []) (hR : LastGe1 R) :
    LastGe1 (p :: R) := by
  rcases R with _ | ⟨y, R'⟩
  · exact False.elim (hne rfl)
  · exact hR

theorem lastGe1_tail (p : ℕ × ℕ) (R : List (ℕ × ℕ)) (h : LastGe1 (p :: R)) :
    LastGe1 R := by
  cases R with
  | nil => trivial
  | cons y R' => exact h

theorem lastGe1_bumpHeadR_of_ne_nil {R : List (ℕ × ℕ)} (hne : R ≠ []) (h : LastGe1 R) :
    LastGe1 (bumpHeadR R) := by
  rcases R with _ | ⟨⟨_ | _ | d, b⟩, R'⟩
  · exact False.elim (hne rfl)
  · exact lastGe1_cons_pos (by omega) (lastGe1_tail (0, b) R' h)
  · exact lastGe1_cons_pos (by omega) (lastGe1_tail (1, b) R' h)
  · exact lastGe1_cons_pos (by omega) (lastGe1_tail (d + 2, b) R' h)

theorem lastGe1_bumpHeadR_two (R : List (ℕ × ℕ)) (h : LastGe1 R) :
    LastGe1 (bumpHeadR (bumpHeadR R)) := by
  rcases R with _ | ⟨p, R'⟩
  · exact le_rfl
  · exact lastGe1_bumpHeadR_of_ne_nil (bumpHeadR_ne_nil (p :: R'))
      (lastGe1_bumpHeadR_of_ne_nil (List.cons_ne_nil p R') h)

theorem al_guard_bumpHeadL {L R : List (ℕ × ℕ)} (hL : L ≠ []) :
    ∀ b₀ L₀, bumpHeadL L = (0, b₀) :: L₀ → R ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact False.elim (hL rfl)
  · intro b₀ L₀ h
    dsimp [bumpHeadL] at h
    injection h with h1 _
    injection h1 with h2 _
    omega

theorem stepMacro_valid :
    ValidSeg s₀ ∧
      ∀ (s s' : SegState), ValidSeg s → stepMacro s.1 s.2.1 s.2.2 = some s' → ValidSeg s' := by
  refine ⟨⟨List.cons_ne_nil _ _, trivial⟩, ?_⟩
  rintro ⟨m, L, R⟩ s' hValid hStep
  cases m with
  | BR =>
    rcases L with _ | ⟨⟨a, bL⟩, L'⟩
    · dsimp [stepMacro] at hStep; cases hStep
    · rcases R with _ | ⟨⟨_ | _ | _ | d, bR⟩, R'⟩
      · dsimp [stepMacro] at hStep
        injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact ⟨bumpHeadL_ne_nil _, trivial, al_guard_bumpHeadL (List.cons_ne_nil _ _)⟩
      · dsimp [stepMacro] at hStep; cases hStep
      · dsimp [stepMacro] at hStep
        injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        refine ⟨List.cons_ne_nil _ _, lastGe1_tail (1, bR) R' hValid.2, ?_⟩
        intro b₀ L₀ h; cases h
      · dsimp [stepMacro] at hStep
        have hTail : LastGe1 R' := lastGe1_tail (2, bR) R' hValid.2
        split_ifs at hStep with hb
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, hTail⟩
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨bumpHeadL_ne_nil _, lastGe1_cons_pos (by omega) hTail⟩
      · dsimp [stepMacro] at hStep
        injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        have hTail : LastGe1 R' := lastGe1_tail (d + 3, bR) R' hValid.2
        exact ⟨bumpHeadLN_ne_nil d _, lastGe1_cons_pos (by omega) hTail⟩
  | D0 =>
    rcases R with _ | ⟨⟨_ | _ | _ | _ | d, bR⟩, R'⟩
    · dsimp [stepMacro] at hStep; cases hStep
    · rcases R' with _ | ⟨⟨_ | _ | _ | d₂, b₂⟩, R''⟩
      · dsimp [stepMacro] at hStep; cases hStep
      · dsimp [stepMacro] at hStep; cases hStep
      · dsimp [stepMacro] at hStep
        injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        have hTail : LastGe1 R'' := lastGe1_tail (1, b₂) R'' hValid
        exact lastGe1_bumpHeadR_of_ne_nil (bumpHeadR_ne_nil _)
          (lastGe1_bumpHeadR_two R'' hTail)
      · dsimp [stepMacro] at hStep
        have hTail : LastGe1 R'' := lastGe1_tail (2, b₂) R'' hValid
        split_ifs at hStep with hb₂
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, hTail⟩
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, lastGe1_cons_pos (by omega) hTail⟩
      · dsimp [stepMacro] at hStep
        injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        have hTail : LastGe1 R'' := lastGe1_tail (d₂ + 3, b₂) R'' hValid
        exact ⟨List.cons_ne_nil _ _, lastGe1_cons_pos (by omega) hTail⟩
    · dsimp [stepMacro] at hStep; cases hStep
    · dsimp [stepMacro] at hStep
      have hTail : LastGe1 R' := lastGe1_tail (2, bR) R' hValid
      split_ifs at hStep with hb
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact ⟨List.cons_ne_nil _ _, hTail⟩
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        refine ⟨List.cons_ne_nil _ _, hTail, ?_⟩
        intro b₀ L₀ h; cases h
    · dsimp [stepMacro] at hStep
      have hTail : LastGe1 R' := lastGe1_tail (3, bR) R' hValid
      split_ifs at hStep with hb
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact ⟨List.cons_ne_nil _ _, hTail⟩
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact ⟨List.cons_ne_nil _ _, lastGe1_cons_pos (by omega) hTail⟩
    · dsimp [stepMacro] at hStep
      injection hStep with hStep; subst hStep
      dsimp only [ValidSeg]
      have hTail : LastGe1 R' := lastGe1_tail (d + 4, bR) R' hValid
      exact ⟨List.cons_ne_nil _ _, lastGe1_cons_pos (by omega) hTail⟩
  | CL =>
    rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · dsimp [stepMacro] at hStep; cases hStep
    · dsimp [stepMacro] at hStep
      injection hStep with hStep; subst hStep
      dsimp only [ValidSeg]
      exact ⟨decSepL_ne_nil (b % 4) L', hValid.2.2⟩
    · dsimp [stepMacro] at hStep
      injection hStep with hStep; subst hStep
      dsimp only [ValidSeg]
      exact ⟨List.cons_ne_nil _ _, hValid.2.2, fun _ _ _ => bumpHeadR_ne_nil R⟩
  | AL =>
    rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · dsimp [stepMacro] at hStep; cases hStep
    · have hRne : R ≠ [] := hValid.2.2 b L' rfl
      have hBump : LastGe1 (bumpHeadR R) := lastGe1_bumpHeadR_of_ne_nil hRne hValid.2.1
      dsimp [stepMacro] at hStep
      split_ifs at hStep with hb
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact ⟨bumpHeadR_ne_nil R, hBump⟩
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact hBump
    · dsimp [stepMacro] at hStep
      injection hStep with hStep; subst hStep
      dsimp only [ValidSeg]
      exact ⟨List.cons_ne_nil _ _, bumpHeadR_ne_nil R, lastGe1_bumpHeadR_two R hValid.2.1⟩
  | C0 =>
    have hRne : R ≠ [] := hValid.1
    have hRlast : LastGe1 R := hValid.2
    have h01 : LastGe1 ((0, 1) :: R) := lastGe1_cons_nonempty (0, 1) hRne hRlast
    have h20 : LastGe1 ((2, 0) :: R) := lastGe1_cons_pos (by omega) hRlast
    rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
    · dsimp [stepMacro] at hStep
      injection hStep with hStep; subst hStep
      dsimp only [ValidSeg]
      exact hRlast
    · rcases L' with _ | ⟨⟨_ | a', b'⟩, L''⟩
      · dsimp [stepMacro] at hStep
        split_ifs at hStep <;>
          { injection hStep with hStep; subst hStep; dsimp only [ValidSeg]; exact ⟨List.cons_ne_nil _ _, hRlast⟩ }
      · dsimp [stepMacro] at hStep
        split_ifs at hStep with hb hb'
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, h20⟩
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact h20
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, hRlast⟩
      · dsimp [stepMacro] at hStep
        split_ifs at hStep with hb
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, lastGe1_cons_pos (by omega) hRlast⟩
        · injection hStep with hStep; subst hStep
          dsimp only [ValidSeg]
          exact ⟨List.cons_ne_nil _ _, hRlast⟩
    · dsimp [stepMacro] at hStep
      split_ifs at hStep with hb
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact ⟨List.cons_ne_nil _ _, h01⟩
      · injection hStep with hStep; subst hStep
        dsimp only [ValidSeg]
        exact h01
    · dsimp [stepMacro] at hStep
      injection hStep with hStep; subst hStep
      dsimp only [ValidSeg]
      exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, lastGe1_cons_pos (by omega) hRlast⟩

theorem stepMacro_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  have hSound := stepMacro_sound s hs
  cases hStep : stepMacro s.1 s.2.1 s.2.2 with
  | none =>
    rw [hStep] at hSound
    rcases hSound with ⟨c, hc, hhalt⟩
    exact ⟨c, hc, Or.inr hhalt⟩
  | some s' =>
    rw [hStep] at hSound
    exact ⟨evalCfg s', hSound, Or.inl ⟨s', stepMacro_valid.2 s s' hs hStep, rfl⟩⟩

theorem step_BR_list_ind (L R : List (ℕ × ℕ)) (hs : ValidSeg (.BR, L, R)) :
    ∃ cfg', ((evalCfg (.BR, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil => exact stepMacro_closed (.BR, L, []) hs
  | cons p R' ih =>
    rcases p with ⟨d, bR⟩
    by_cases h2 : d = 2 ∧ bR % 2 = 0
    · rcases h2 with ⟨rfl, hb0⟩
      have hStep : stepMacro .BR L ((2, bR) :: R') = some (.BR, (1, 0) :: bumpHeadL L, R') := by
        rcases L with _ | ⟨⟨a, bL⟩, L'⟩
        · exact False.elim (hs.1 rfl)
        · dsimp [stepMacro]; rw [if_pos hb0]
      have hOne : (evalCfg (.BR, L, (2, bR) :: R')) [target_tm]⊢⁺ evalCfg (.BR, (1, 0) :: bumpHeadL L, R') := by
        have hSound := stepMacro_sound (.BR, L, (2, bR) :: R') hs
        rw [hStep] at hSound
        exact hSound
      have hVal' : ValidSeg (.BR, (1, 0) :: bumpHeadL L, R') :=
        stepMacro_valid.2 (.BR, L, (2, bR) :: R') _ hs hStep
      rcases ih ((1, 0) :: bumpHeadL L) hVal' with ⟨cfg', hPlus, hPost⟩
      exact ⟨cfg', stepPlus_trans hOne hPlus, hPost⟩
    · exact stepMacro_closed (.BR, L, (d, bR) :: R') hs

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | BR => exact step_BR_list_ind L R hs
  | D0 => exact stepMacro_closed (.D0, L, R) hs
  | CL => exact stepMacro_closed (.CL, L, R) hs
  | AL => exact stepMacro_closed (.AL, L, R) hs
  | C0 => exact stepMacro_closed (.C0, L, R) hs

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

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
    ⟨[.BR, .D0, .CL, .AL, .C0], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, stepMacro_valid.1, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB
