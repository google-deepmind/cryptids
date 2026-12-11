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
# Busy Beaver Machine `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_HHH1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

/-- Six boundary-aligned head modes of `target_tm`. -/
inductive SegMode where
  | mAB
  | mAR
  | mBL
  | mDR
  | mDL
  | mDB
deriving DecidableEq, Repr

/-- Half-tape stack of odd interior `1`-runs plus a positive bottom `1`-run (`none` when empty). -/
abbrev OddBotStack := Option (List ℕ × ℕ)

/-- Positive `1`-run word `1^(d+1) ++ [0]`. -/
@[simp]
def rWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: rWord d

/-- Odd `1`-run word `1^(2a+1) ++ [0]`. -/
@[simp]
def oddWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: 1 :: oddWord a

/-- Bottom `1`-run half-tape `1^(b+1) ++ default`. -/
@[simp]
def botTape : ℕ → zB
  | 0 => (1 : Fin 2) >> default
  | b + 1 => (1 : Fin 2) >> botTape b

@[simp]
def encRun : List ℕ → zB
  | [] => default
  | d :: R => rWord d +> encRun R

@[simp]
def encOddList : List ℕ → zB → zB
  | [], tail => tail
  | a :: as, tail => oddWord a +> encOddList as tail

@[simp]
def encOddBot : OddBotStack → zB
  | none => default
  | some (as, b) => encOddList as (botTape b)

@[simp]
def segsOddBot : OddBotStack → List (SegRegionKind (Fin 2))
  | none => []
  | some (as, b) => [.finWord (as.map oddWord), .reg [1] (b + 1)]

theorem encOddBot_some_head (p : List ℕ × ℕ) :
    (encOddBot (some p)).head = 1 := by
  rcases p with ⟨_ | ⟨_ | a, as⟩, _ | b⟩ <;>
    simp [encOddBot, encOddList, oddWord, botTape, ListBlank.append, Turing.ListBlank.head_cons]

theorem one_cons_encOddBot_some_tail (p : List ℕ × ℕ) :
    ((1 : Fin 2) >> (encOddBot (some p)).tail) = encOddBot (some p) := by
  rw [← encOddBot_some_head p, Turing.ListBlank.cons_head_tail]

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head, encOddBot_some_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail, encOddBot_some_head, one_cons_encOddBot_some_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

@[simp]
def bumpRun : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R

def sweepOddDL : ℕ → List ℕ → List ℕ
  | 0, R => bumpRun R
  | a + 1, R => sweepOddDL a (bumpRun (bumpRun R))

@[simp]
def dropBot : ℕ → OddBotStack
  | 0 => none
  | b + 1 => some ([], b)

@[simp]
def bump2OddBot : OddBotStack → OddBotStack
  | none => some ([], 1)
  | some ([], b) => some ([], b + 2)
  | some (a :: as, b) => some ((a + 1) :: as, b)

@[simp]
def push0OddBot : OddBotStack → OddBotStack
  | none => some ([], 0)
  | some (as, b) => some (0 :: as, b)

theorem cons_one_encRun (R : List ℕ) :
    ((1 : Fin 2) >> encRun R) = encRun (bumpRun R) := by
  rcases R with _ | ⟨d, R⟩ <;> simp [bumpRun, encRun, rWord, ListBlank.append, zero_cons_default]

theorem cons_11_encOddBot (O : OddBotStack) :
    ((1 : Fin 2) >> (1 : Fin 2) >> encOddBot O) = encOddBot (bump2OddBot O) := by
  rcases O with _ | ⟨_ | ⟨a, as⟩, b⟩ <;>
    simp [bump2OddBot, encOddBot, encOddList, oddWord, botTape, ListBlank.append]

theorem cons_10_encOddBot (O : OddBotStack) :
    ((1 : Fin 2) >> (0 : Fin 2) >> encOddBot O) = encOddBot (push0OddBot O) := by
  rcases O with _ | ⟨as, b⟩ <;>
    simp [push0OddBot, encOddBot, encOddList, oddWord, botTape, ListBlank.append, zero_cons_default]

theorem encOddBot_some_nil (b : ℕ) :
    encOddBot (some ([], b)) = (1 : Fin 2) >> encOddBot (dropBot b) := by
  cases b <;> rfl

/-- Segmented state `(mode, O, R)`. -/
abbrev SegState := SegMode × OddBotStack × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  segsOddBot s.2.1

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRun R := by
  induction R with
  | nil => simp [evalSegRegion, encRun, listblank_append_nil]
  | cons d rest ih =>
    simp only [List.map_cons, evalSegRegion, encRun, ← ih]
    exact listblank_append_right_assoc (rWord d) (evalSegRegion (.finWord (rest.map rWord))) default

theorem evalSegRegion_reg_ones (b : ℕ) :
    (([1] : List (Fin 2)) ^ (b + 1)) +> (default : zB) = botTape b := by
  induction b with
  | zero =>
    rw [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil]
    rfl
  | succ b ih =>
    rw [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih]
    rfl

theorem evalSegRegion_oddWord (as : List ℕ) (tail : zB) :
    evalSegRegion (.finWord (as.map oddWord)) +> tail = encOddList as tail := by
  induction as with
  | nil => simp [evalSegRegion, encOddList, listblank_append_nil]
  | cons a rest ih =>
    simp only [List.map_cons, evalSegRegion, encOddList, ← ih]
    exact listblank_append_right_assoc (oddWord a) (evalSegRegion (.finWord (rest.map oddWord))) tail

theorem evalSegmentedHalf_segsOddBot (O : OddBotStack) :
    evalSegmentedHalf (segsOddBot O) = encOddBot O := by
  rcases O with _ | ⟨as, b⟩
  · simp [segsOddBot, evalSegmentedHalf, encOddBot]
  · simp only [segsOddBot, evalSegmentedHalf, evalSegRegion, encOddBot]
    rw [evalSegRegion_reg_ones b]
    exact evalSegRegion_oddWord as (botTape b)

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (O : OddBotStack) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, O, R)) = encOddBot O :=
  evalSegmentedHalf_segsOddBot O

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (O : OddBotStack) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, O, R)) = encRun R :=
  evalSegRegion_rWord R

theorem encRun_nth_zero (d : ℕ) (R : List ℕ) :
    (encRun (d :: R)).nth 0 = 1 := by
  cases d <;> simp only [encRun, rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_rWord_nil (d : ℕ) :
    WordRunStack.NoFactor [0, 0, 1] (rWord d +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  induction d with
  | zero =>
    simp only [rWord, ListBlank.append, zero_cons_default]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) default hd 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_rWord_cons (d : ℕ) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (rWord d +> t) := by
  induction d with
  | zero =>
    simp only [rWord, ListBlank.append]
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> t) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
        (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encRun :
    ∀ R : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encRun R)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | [d] => noFactor_001_rWord_nil d
  | d :: d' :: R =>
    noFactor_001_rWord_cons d (encRun (d' :: R)) (encRun_nth_zero d' R)
      (noFactor_001_encRun (d' :: R))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encRun R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨_, _ | ⟨as, b⟩, R⟩ <;> simp [segsL, segsR, segsOddBot]

@[simp]
def evalSegCfg : SegMode → OddBotStack → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAB, O, R => ⟨some 0, ⟨0, applyView (.id []) (encOddBot O), applyView (.id []) (encRun R)⟩⟩
  | .mAR, O, R => (applyView (.id []) (encOddBot O)) {{0}}> (applyView (.id []) (encRun R))
  | .mBL, O, R => (applyView (.id []) (encOddBot O)) <{{1}} (applyView (.id []) (encRun R))
  | .mDR, O, R => (applyView (.id []) (encOddBot O)) {{3}}> (applyView (.id []) (encRun R))
  | .mDL, O, R => (applyView (.id []) (encOddBot O)) <{{3}} (applyView (.id []) (encRun R))
  | .mDB, O, R => ⟨some 3, ⟨0, applyView (.id []) (encOddBot O), applyView (.id []) (encRun R)⟩⟩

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
  | mAB =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, O, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, O, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, O, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, O, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, O, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDB =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, O, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inl rfl

theorem botTape_nth_zero (b : ℕ) : (botTape b).nth 0 = 1 := by
  cases b <;> simp only [botTape, WordRunStack.nth_cons_zero]

theorem noFactor_001_botTape : ∀ b : ℕ, WordRunStack.NoFactor [0, 0, 1] (botTape b)
  | 0 =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) default
      (WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)) 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | b + 1 =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) (botTape b)
      (noFactor_001_botTape b) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem encOddList_nth_zero (as : List ℕ) (b : ℕ) :
    (encOddList as (botTape b)).nth 0 = 1 := by
  rcases as with _ | ⟨_ | a, as⟩
  · exact botTape_nth_zero b
  · simp only [encOddList, oddWord, ListBlank.append, WordRunStack.nth_cons_zero]
  · simp only [encOddList, oddWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_oddWord_cons (a : ℕ) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oddWord a +> t) := by
  induction a with
  | zero => exact noFactor_001_rWord_cons 0 t ht0 ht
  | succ a ih =>
    simp only [oddWord, ListBlank.append]
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> (oddWord a +> t)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encOddList (b : ℕ) :
    ∀ as : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encOddList as (botTape b))
  | [] => noFactor_001_botTape b
  | a :: as =>
    noFactor_001_oddWord_cons a (encOddList as (botTape b))
      (encOddList_nth_zero as b) (noFactor_001_encOddList b as)

theorem noFactor_001_encOddBot :
    ∀ O : OddBotStack, WordRunStack.NoFactor [0, 0, 1] (encOddBot O)
  | none => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | some (as, b) => noFactor_001_encOddList b as

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, O, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encOddBot O)

/-- Entry configuration reached from blank tape in 10 step(s). -/
def s₀ : SegState := (.mDR, some ([], 0), [0, 1])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  dsimp only [init, Tape.mk₁, Tape.mk₂, s₀, evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

/-- Exact macro-step function (`none` iff the configuration halts in 2 or 3 micro-steps). -/
@[simp]
def sweepAB : List ℕ → OddBotStack → SegState
  | [], none => (.mDR, (some ([], 0)), [0, 1])
  | [], some ([], b) => (.mDR, dropBot b, [0, 0])
  | [], some (0 :: as, b) => (.mDB, some (as, b), [0, 0])
  | [], some ((a + 1) :: as, b) => (.mDR, some (a :: as, b), [1, 0])
  | 0 :: R, O => sweepAB R (bump2OddBot O)
  | (d + 1) :: R, O => (.mBL, bump2OddBot O, d :: R)

def stepMacro : SegState → Option SegState
  | (.mAB, O, R) => some (sweepAB R O)
  | (.mAR, O, []) =>
    match O with
    | none => some (.mDR, (some ([], 0)), [0, 1])
    | some ([], b) => some (.mDR, dropBot b, [0, 0])
    | some (0 :: as, b) => some (.mDB, some (as, b), [0, 0])
    | some ((a + 1) :: as, b) => some (.mDR, some (a :: as, b), [1, 0])
  | (.mAR, none, 0 :: R) => some (.mBL, none, R)
  | (.mAR, some ([], 0), 0 :: R) => some (.mAB, none, bumpRun (bumpRun (bumpRun R)))
  | (.mAR, some ([], b + 1), 0 :: R) =>
    some (.mAR, dropBot b, bumpRun (bumpRun (bumpRun (bumpRun R))))
  | (.mAR, some (0 :: as, b), 0 :: R) =>
    some (.mAB, some (as, b), bumpRun (bumpRun (bumpRun R)))
  | (.mAR, some ((a + 1) :: as, b), 0 :: R) =>
    some (.mAR, some (a :: as, b), bumpRun (bumpRun (bumpRun (bumpRun R))))
  | (.mAR, O, 1 :: R) => some (.mAB, push0OddBot O, R)
  | (.mAR, O, (d + 2) :: R) => some (.mBL, push0OddBot O, d :: R)
  | (.mBL, none, _) => none
  | (.mBL, some p, R) => some (.mAR, some p, R)
  | (.mDR, O, []) =>
    match O with
    | none => some (.mAB, none, [0])
    | some ([], 0) => none
    | some ([], 1) => some (.mDR, (some ([], 0)), [0, 1])
    | some ([], b + 2) => some (.mDR, dropBot b, [0, 0])
    | some (0 :: [], 0) => some (.mAB, none, [2])
    | some (0 :: [], b + 1) => some (.mAR, dropBot b, [3])
    | some (0 :: 0 :: as, b) => some (.mAB, some (as, b), [2])
    | some (0 :: (a + 1) :: as, b) => some (.mAR, some (a :: as, b), [3])
    | some (1 :: as, b) => some (.mDB, some (as, b), [0, 0])
    | some ((a + 2) :: as, b) => some (.mDR, some (a :: as, b), [1, 0])
  | (.mDR, O, d :: R) => some (.mDL, O, d :: R)
  | (.mDL, none, R) => some (.mAB, none, (0 :: R))
  | (.mDL, some ([], 0), R) => some (.mDB, none, bumpRun R)
  | (.mDL, some ([], b + 1), R) => some (.mDR, dropBot b, bumpRun (bumpRun R))
  | (.mDL, some (a :: as, b), R) => some (.mDB, some (as, b), sweepOddDL a R)
  | (.mDB, none, R) => some (.mAB, none, (0 :: R))
  | (.mDB, some ([], 0), _) => none
  | (.mDB, some ([], 1), R) => some (.mDR, (some ([], 0)), 0 :: 1 :: R)
  | (.mDB, some ([], b + 2), R) => some (.mDR, dropBot b, 0 :: 0 :: R)
  | (.mDB, some (0 :: [], 0), R) => some (.mAB, none, 2 :: R)
  | (.mDB, some (0 :: [], b + 1), R) => some (.mAR, dropBot b, 3 :: R)
  | (.mDB, some (0 :: 0 :: as, b), R) => some (.mAB, some (as, b), 2 :: R)
  | (.mDB, some (0 :: (a + 1) :: as, b), R) => some (.mAR, some (a :: as, b), 3 :: R)
  | (.mDB, some (1 :: as, b), R) => some (.mDB, some (as, b), 0 :: 0 :: R)
  | (.mDB, some ((a + 2) :: as, b), R) => some (.mDR, some (a :: as, b), 1 :: 0 :: R)

theorem step_AR_nil_none :
    (evalCfg (.mAR, none, [])) [target_tm]⊢⁺ evalCfg (.mDR, (some ([], 0)), [0, 1]) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_nil_bot (b : ℕ) :
    (evalCfg (.mAR, some ([], b), [])) [target_tm]⊢⁺ evalCfg (.mDR, dropBot b, [0, 0]) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [encOddBot_some_nil b]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_nil_cons0 (as : List ℕ) (b : ℕ) :
    (evalCfg (.mAR, some (0 :: as, b), [])) [target_tm]⊢⁺ evalCfg (.mDB, some (as, b), [0, 0]) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_nil_cons_succ (a : ℕ) (as : List ℕ) (b : ℕ) :
    (evalCfg (.mAR, some ((a + 1) :: as, b), [])) [target_tm]⊢⁺
      evalCfg (.mDR, some (a :: as, b), [1, 0]) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AB_0 (O : OddBotStack) (R : List ℕ) :
    (evalCfg (.mAB, O, 0 :: R)) [target_tm]⊢⁺ evalCfg (.mAB, bump2OddBot O, R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_11_encOddBot O]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_AB_succ (O : OddBotStack) (d : ℕ) (R : List ℕ) :
    (evalCfg (.mAB, O, (d + 1) :: R)) [target_tm]⊢⁺ evalCfg (.mBL, bump2OddBot O, d :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_11_encOddBot O]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_0_none (R : List ℕ) :
    (evalCfg (.mAR, none, 0 :: R)) [target_tm]⊢⁺ evalCfg (.mBL, none, R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_0_bot0 (R : List ℕ) :
    (evalCfg (.mAR, some ([], 0), 0 :: R)) [target_tm]⊢⁺
      evalCfg (.mAB, none, bumpRun (bumpRun (bumpRun R))) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_one_encRun (bumpRun (bumpRun R)), ← cons_one_encRun (bumpRun R), ← cons_one_encRun R]
  try simp only [encOddBot, encOddList, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_0_bot_succ (b : ℕ) (R : List ℕ) :
    (evalCfg (.mAR, some ([], b + 1), 0 :: R)) [target_tm]⊢⁺
      evalCfg (.mAR, dropBot b, bumpRun (bumpRun (bumpRun (bumpRun R)))) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  have hb : encOddBot (some ([], b + 1)) = (1 : Fin 2) >> (1 : Fin 2) >> encOddBot (dropBot b) := by
    rw [show encOddBot (some ([], b + 1)) = (1 : Fin 2) >> encOddBot (some ([], b)) from rfl,
        encOddBot_some_nil b]
  rw [hb, ← cons_one_encRun (bumpRun (bumpRun (bumpRun R))),
      ← cons_one_encRun (bumpRun (bumpRun R)), ← cons_one_encRun (bumpRun R), ← cons_one_encRun R]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_0_cons0 (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mAR, some (0 :: as, b), 0 :: R)) [target_tm]⊢⁺
      evalCfg (.mAB, some (as, b), bumpRun (bumpRun (bumpRun R))) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_one_encRun (bumpRun (bumpRun R)), ← cons_one_encRun (bumpRun R), ← cons_one_encRun R]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_0_cons_succ (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mAR, some ((a + 1) :: as, b), 0 :: R)) [target_tm]⊢⁺
      evalCfg (.mAR, some (a :: as, b), bumpRun (bumpRun (bumpRun (bumpRun R)))) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_one_encRun (bumpRun (bumpRun (bumpRun R))),
      ← cons_one_encRun (bumpRun (bumpRun R)), ← cons_one_encRun (bumpRun R), ← cons_one_encRun R]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_1 (O : OddBotStack) (R : List ℕ) :
    (evalCfg (.mAR, O, 1 :: R)) [target_tm]⊢⁺ evalCfg (.mAB, push0OddBot O, R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_10_encOddBot O]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_AR_succ2 (O : OddBotStack) (d : ℕ) (R : List ℕ) :
    (evalCfg (.mAR, O, (d + 2) :: R)) [target_tm]⊢⁺ evalCfg (.mBL, push0OddBot O, d :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_10_encOddBot O]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_BL_none_halts (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mBL, none, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some 5, ⟨0, default, (1 : Fin 2) >> (1 : Fin 2) >> encRun R⟩⟩, ?_, rfl⟩
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, default_head, default_tail]
  execute

theorem step_BL_some (p : List ℕ × ℕ) (R : List ℕ) :
    (evalCfg (.mBL, some p, R)) [target_tm]⊢⁺ evalCfg (.mAR, some p, R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot_some_head, one_cons_encOddBot_some_tail]
  execute

theorem step_DR_cons (O : OddBotStack) (d : ℕ) (R : List ℕ) :
    (evalCfg (.mDR, O, d :: R)) [target_tm]⊢⁺ evalCfg (.mDL, O, d :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  cases d <;> (
    try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute)

theorem step_DL_none (R : List ℕ) :
    (evalCfg (.mDL, none, R)) [target_tm]⊢⁺ evalCfg (.mAB, none, (0 :: R)) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_DL_bot0 (R : List ℕ) :
    (evalCfg (.mDL, some ([], 0), R)) [target_tm]⊢⁺ evalCfg (.mDB, none, bumpRun R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_one_encRun R]
  try simp only [encOddBot, encOddList, botTape, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DL_bot_succ (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDL, some ([], b + 1), R)) [target_tm]⊢⁺
      evalCfg (.mDR, dropBot b, bumpRun (bumpRun R)) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  have hb : encOddBot (some ([], b + 1)) = (1 : Fin 2) >> (1 : Fin 2) >> encOddBot (dropBot b) := by
    rw [show encOddBot (some ([], b + 1)) = (1 : Fin 2) >> encOddBot (some ([], b)) from rfl,
        encOddBot_some_nil b]
  rw [hb, ← cons_one_encRun (bumpRun R), ← cons_one_encRun R]
  try simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DL_cons0 (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDL, some (0 :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mDB, some (as, b), bumpRun R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_one_encRun R]
  try simp only [encOddBot, encOddList, oddWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

theorem step_DL_cons_succ (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDL, some ((a + 1) :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mDR, some (a :: as, b), bumpRun (bumpRun R)) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  rw [← cons_one_encRun (bumpRun R), ← cons_one_encRun R]
  try simp only [encOddBot, encOddList, oddWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

theorem step_DL_cons_sweep (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDL, some (a :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mDB, some (as, b), sweepOddDL a R) := by
  induction a generalizing R with
  | zero => exact step_DL_cons0 as b R
  | succ a ih =>
    have h1 := step_DL_cons_succ a as b R
    have h2 : (evalCfg (.mDR, some (a :: as, b), bumpRun (bumpRun R))) [target_tm]⊢⁺
        evalCfg (.mDL, some (a :: as, b), bumpRun (bumpRun R)) := by
      rcases R with _ | ⟨d, R⟩
      · exact step_DR_cons (some (a :: as, b)) 1 []
      · exact step_DR_cons (some (a :: as, b)) (d + 2) R
    exact stepPlus_trans (stepPlus_trans h1 h2) (ih (bumpRun (bumpRun R)))

theorem step_DB_none (R : List ℕ) :
    (evalCfg (.mDB, none, R)) [target_tm]⊢⁺ evalCfg (.mAB, none, (0 :: R)) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_DB_bot0_halts (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mDB, some ([], 0), R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some 5, ⟨0, default, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRun R⟩⟩, ?_, rfl⟩
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, botTape, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_DB_bot1 (R : List ℕ) :
    (evalCfg (.mDB, some ([], 1), R)) [target_tm]⊢⁺
      evalCfg (.mDR, (some ([], 0)), 0 :: 1 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_DB_bot_succ2 (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDB, some ([], b + 2), R)) [target_tm]⊢⁺
      evalCfg (.mDR, dropBot b, 0 :: 0 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  have hb : encOddBot (some ([], b + 2)) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encOddBot (dropBot b) := by
    rw [show encOddBot (some ([], b + 2)) = (1 : Fin 2) >> (1 : Fin 2) >> encOddBot (some ([], b)) from rfl,
        encOddBot_some_nil b]
  rw [hb]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DB_cons0_bot0 (R : List ℕ) :
    (evalCfg (.mDB, some (0 :: [], 0), R)) [target_tm]⊢⁺ evalCfg (.mAB, none, 2 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, botTape, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_DB_cons0_bot_succ (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDB, some (0 :: [], b + 1), R)) [target_tm]⊢⁺ evalCfg (.mAR, dropBot b, 3 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  have hb : encOddBot (some (0 :: [], b + 1)) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encOddBot (dropBot b) := by
    change (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encOddBot (some ([], b)) = _
    rw [encOddBot_some_nil b]
  rw [hb]
  try simp only [encRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DB_cons0_cons0 (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDB, some (0 :: 0 :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mAB, some (as, b), 2 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DB_cons0_cons_succ (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDB, some (0 :: (a + 1) :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mAR, some (a :: as, b), 3 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DB_cons1 (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDB, some (1 :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mDB, some (as, b), 0 :: 0 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_DB_cons_succ2 (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) :
    (evalCfg (.mDB, some ((a + 2) :: as, b), R)) [target_tm]⊢⁺
      evalCfg (.mDR, some (a :: as, b), 1 :: 0 :: R) := by
  dsimp only [evalCfg, evalSegCfg, applyView, ListBlank.append]
  try simp only [encOddBot, encOddList, oddWord, encRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_AB_sweep (R : List ℕ) (O : OddBotStack) :
    (evalCfg (.mAB, O, R)) [target_tm]⊢⁺ evalCfg (sweepAB R O) := by
  induction R generalizing O with
  | nil =>
    have heq : evalCfg (.mAB, O, []) = evalCfg (.mAR, O, []) := rfl
    rw [heq]
    rcases O with _ | ⟨_ | ⟨_ | a, as⟩, b⟩
    · exact step_AR_nil_none
    · exact step_AR_nil_bot b
    · exact step_AR_nil_cons0 as b
    · exact step_AR_nil_cons_succ a as b
  | cons d R ih =>
    cases d with
    | zero => exact stepPlus_trans (step_AB_0 O R) (ih (bump2OddBot O))
    | succ d => exact step_AB_succ O d R

theorem segmented_step_sound (s s' : SegState) (h : stepMacro s = some s') :
    (evalCfg s) [target_tm]⊢⁺ evalCfg s' := by
  rcases s with ⟨m, O, R⟩
  cases m with
  | mAB =>
    simp only [stepMacro, Option.some.injEq] at h
    rw [← h]
    exact step_AB_sweep R O
  | mAR =>
    rcases R with _ | ⟨_ | _ | d, R⟩
    · rcases O with _ | ⟨_ | ⟨_ | a, as⟩, b⟩
      · simp [stepMacro] at h; subst h; exact step_AR_nil_none
      · simp [stepMacro] at h; subst h; exact step_AR_nil_bot b
      · simp [stepMacro] at h; subst h; exact step_AR_nil_cons0 as b
      · simp [stepMacro] at h; subst h; exact step_AR_nil_cons_succ a as b
    · rcases O with _ | ⟨_ | ⟨_ | a, as⟩, _ | b⟩
      · simp [stepMacro] at h; subst h; exact step_AR_0_none R
      · simp [stepMacro] at h; subst h; exact step_AR_0_bot0 R
      · simp [stepMacro] at h; subst h; exact step_AR_0_bot_succ b R
      · simp [stepMacro] at h; subst h; exact step_AR_0_cons0 as 0 R
      · simp [stepMacro] at h; subst h; exact step_AR_0_cons0 as (b + 1) R
      · simp [stepMacro] at h; subst h; exact step_AR_0_cons_succ a as 0 R
      · simp [stepMacro] at h; subst h; exact step_AR_0_cons_succ a as (b + 1) R
    · simp [stepMacro] at h; subst h; exact step_AR_1 O R
    · simp [stepMacro] at h; subst h; exact step_AR_succ2 O d R
  | mBL =>
    rcases O with _ | p
    · simp [stepMacro] at h
    · simp [stepMacro] at h; subst h; exact step_BL_some p R
  | mDR =>
    rcases R with _ | ⟨d, R⟩
    · have heq : evalCfg (.mDR, O, []) = evalCfg (.mDB, O, []) := rfl
      rw [heq]
      rcases O with _ | ⟨_ | ⟨_ | _ | a, as⟩, b⟩
      · simp [stepMacro] at h; subst h; exact step_DB_none []
      · rcases b with _ | _ | b
        · simp [stepMacro] at h
        · simp [stepMacro] at h; subst h; exact step_DB_bot1 []
        · simp [stepMacro] at h; subst h; exact step_DB_bot_succ2 b []
      · rcases as with _ | ⟨_ | a2, as2⟩
        · rcases b with _ | b
          · simp [stepMacro] at h; subst h; exact step_DB_cons0_bot0 []
          · simp [stepMacro] at h; subst h; exact step_DB_cons0_bot_succ b []
        · simp [stepMacro] at h; subst h; exact step_DB_cons0_cons0 as2 b []
        · simp [stepMacro] at h; subst h; exact step_DB_cons0_cons_succ a2 as2 b []
      · simp [stepMacro] at h; subst h; exact step_DB_cons1 as b []
      · simp [stepMacro] at h; subst h; exact step_DB_cons_succ2 a as b []
    · simp [stepMacro] at h; subst h; exact step_DR_cons O d R
  | mDL =>
    rcases O with _ | ⟨_ | ⟨a, as⟩, b⟩
    · simp [stepMacro] at h; subst h; exact step_DL_none R
    · rcases b with _ | b
      · simp [stepMacro] at h; subst h; exact step_DL_bot0 R
      · simp [stepMacro] at h; subst h; exact step_DL_bot_succ b R
    · simp [stepMacro] at h; subst h; exact step_DL_cons_sweep a as b R
  | mDB =>
    rcases O with _ | ⟨_ | ⟨_ | _ | a, as⟩, b⟩
    · simp [stepMacro] at h; subst h; exact step_DB_none R
    · rcases b with _ | _ | b
      · simp [stepMacro] at h
      · simp [stepMacro] at h; subst h; exact step_DB_bot1 R
      · simp [stepMacro] at h; subst h; exact step_DB_bot_succ2 b R
    · rcases as with _ | ⟨_ | a2, as2⟩
      · rcases b with _ | b
        · simp [stepMacro] at h; subst h; exact step_DB_cons0_bot0 R
        · simp [stepMacro] at h; subst h; exact step_DB_cons0_bot_succ b R
      · simp [stepMacro] at h; subst h; exact step_DB_cons0_cons0 as2 b R
      · simp [stepMacro] at h; subst h; exact step_DB_cons0_cons_succ a2 as2 b R
    · simp [stepMacro] at h; subst h; exact step_DB_cons1 as b R
    · simp [stepMacro] at h; subst h; exact step_DB_cons_succ2 a as b R

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    exact ⟨evalCfg s', segmented_step_sound s s' hsm, Or.inl ⟨s', trivial, rfl⟩⟩
  | none =>
    rcases s with ⟨m, O, R⟩
    cases m with
    | mAB =>
      simp [stepMacro] at hsm
    | mAR =>
      rcases R with _ | ⟨_ | _ | d, R⟩
      · rcases O with _ | ⟨_ | ⟨_ | a, as⟩, b⟩ <;> simp [stepMacro] at hsm
      · rcases O with _ | ⟨_ | ⟨_ | a, as⟩, _ | b⟩ <;> simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
    | mBL =>
      rcases O with _ | p
      · rcases step_BL_none_halts R with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · simp [stepMacro] at hsm
    | mDR =>
      rcases R with _ | ⟨d, R⟩
      · have heq : evalCfg (.mDR, O, []) = evalCfg (.mDB, O, []) := rfl
        rw [heq]
        rcases O with _ | ⟨_ | ⟨_ | _ | a, as⟩, b⟩
        · simp [stepMacro] at hsm
        · rcases b with _ | _ | b
          · rcases step_DB_bot0_halts [] with ⟨cfg_h, hplus, hhalt⟩
            exact ⟨cfg_h, hplus, Or.inr hhalt⟩
          · simp [stepMacro] at hsm
          · simp [stepMacro] at hsm
        · rcases as with _ | ⟨_ | a2, as2⟩
          · rcases b with _ | b <;> simp [stepMacro] at hsm
          · simp [stepMacro] at hsm
          · simp [stepMacro] at hsm
        · simp [stepMacro] at hsm
        · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
    | mDL =>
      rcases O with _ | ⟨_ | ⟨a, as⟩, _ | b⟩ <;> simp [stepMacro] at hsm
    | mDB =>
      rcases O with _ | ⟨_ | ⟨_ | _ | a, as⟩, b⟩
      · simp [stepMacro] at hsm
      · rcases b with _ | _ | b
        · rcases step_DB_bot0_halts R with ⟨cfg_h, hplus, hhalt⟩
          exact ⟨cfg_h, hplus, Or.inr hhalt⟩
        · simp [stepMacro] at hsm
        · simp [stepMacro] at hsm
      · rcases as with _ | ⟨_ | a2, as2⟩
        · rcases b with _ | b <;> simp [stepMacro] at hsm
        · simp [stepMacro] at hsm
        · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm
      · simp [stepMacro] at hsm

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mAB, .mAR, .mBL, .mDR, .mDL, .mDB], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_HHH1LA
