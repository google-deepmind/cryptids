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
# Busy Beaver Machine `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-- Nullary head modes at the left tape boundary (`L = []`) for Holdout `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` (`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`, `E1=225`). -/
inductive SegMode
  | mA00
  | mC00
  | mC10

/-- Segmented state: boundary mode plus right tape body preceding the anchored `[1]` gadget. -/
abbrev SegState := SegMode × List (Fin 2)

/-- Left-side sweep tokens emitted during rightward `D>` scans and drained by `<A`/`<C`. -/
inductive LTok
  | r1
  | r0111

def lTokWord : LTok → List (Fin 2)
  | .r1 => [1]
  | .r0111 => [0, 1, 1, 1]

def encL : List LTok → ListBlank (Fin 2)
  | [] => ([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))
  | t :: ls => lTokWord t +> encL ls

def potL : List LTok → ℕ
  | [] => 0
  | .r1 :: ls => potL ls
  | .r0111 :: ls => potL ls + 10

def countZeros : List (Fin 2) → ℕ
  | [] => 0
  | ⟨0, _⟩ :: xs => 1 + countZeros xs
  | ⟨1, _⟩ :: xs => countZeros xs

def countOnes : List (Fin 2) → ℕ
  | [] => 0
  | ⟨0, _⟩ :: xs => countOnes xs
  | ⟨1, _⟩ :: xs => 1 + countOnes xs

def pairs00 : List (Fin 2) → ℕ
  | [] => 0
  | [_] => 0
  | ⟨0, _⟩ :: ⟨0, _⟩ :: xs => 1 + pairs00 (0 :: xs)
  | _ :: b :: xs => pairs00 (b :: xs)

def modeSuf : SegMode → List (Fin 2)
  | .mA00 => [0, 0]
  | .mC00 => [0, 0]
  | .mC10 => [0, 1]

def modeSlack : SegMode → ℕ
  | .mA00 => 1
  | .mC00 => 0
  | .mC10 => 0

def leadBonus : List (Fin 2) → ℕ
  | ⟨0, _⟩ :: _ => 0
  | _ => 2

def sweepBonus : Bool → ℕ
  | false => 0
  | true => 1

def ValidSeg (s : SegState) : Prop :=
  countOnes (modeSuf s.1 ++ s.2 ++ [1]) + 2 * pairs00 (modeSuf s.1 ++ s.2 ++ [1]) ≤
    5 * countZeros (modeSuf s.1 ++ s.2 ++ [1]) + modeSlack s.1

def modeOf (s : SegState) : SegMode := s.1

def bitWord (b : Fin 2) : List (Fin 2) := [b]

def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.map bitWord), .gadget [1]]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  match s.1 with
  | .mA00 => evalSegmentedHalf (segsL s) <{{0}} (([0, 0] : List (Fin 2)) +> evalSegmentedHalf (segsR s))
  | .mC00 => evalSegmentedHalf (segsL s) <{{2}} (([0, 0] : List (Fin 2)) +> evalSegmentedHalf (segsR s))
  | .mC10 => evalSegmentedHalf (segsL s) <{{2}} (([0, 1] : List (Fin 2)) +> evalSegmentedHalf (segsR s))

private theorem zMz (config : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm config 0 = some config := rfl

private theorem zMs (config : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm config (n + 1) =
      Option.bind (multiStep target_tm config n) (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem zMt {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n m : ℕ}
    (h1 : c₁ [target_tm]⊢^{n} c₂) (h2 : c₂ [target_tm]⊢^{m} c₃) :
    c₁ [target_tm]⊢^{n + m} c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ n m h1 h2

private theorem zRp_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h1 with ⟨n1, hn1, h1'⟩
  rcases h2 with ⟨n2, hn2, h2'⟩
  exact ⟨n1 + n2, by omega, zMt h1' h2'⟩

private theorem z00 :
    Turing.ListBlank.cons (0 : Fin 2) (default : ListBlank (Fin 2)) = default := by
  apply Turing.ListBlank.ext
  intro i
  cases i <;> rfl

private theorem zDh : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem zDt : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem listBlank_append_cons (a : Fin 2) (xs : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    ((a :: xs) +> lb) = a >> (xs +> lb) := rfl

private theorem listBlank_append_append (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    ((xs ++ ys) +> lb) = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.cons_append, listBlank_append_cons, ih]

private theorem evalFinWord_bitWord (xs : List (Fin 2)) :
    evalSegRegion (.finWord (xs.map bitWord)) = xs := by
  induction xs with
  | nil => simp [evalSegRegion]
  | cons b xs ih =>
      simp [evalSegRegion, bitWord, ih]

private theorem evalSegsL_eq (s : SegState) :
    evalSegmentedHalf (segsL s) = (default : ListBlank (Fin 2)) := rfl

private theorem evalSegsR_eq (s : SegState) :
    evalSegmentedHalf (segsR s) = (s.2 ++ [1]) +> (default : ListBlank (Fin 2)) := by
  simp only [segsR, evalSegmentedHalf, evalFinWord_bitWord, evalSegRegion]
  rw [listBlank_append_append]

private theorem countZeros_append (xs ys : List (Fin 2)) :
    countZeros (xs ++ ys) = countZeros xs + countZeros ys := by
  induction xs with
  | nil => simp [countZeros]
  | cons b xs ih =>
      match b with
      | ⟨0, _⟩ => simp [countZeros, ih]; omega
      | ⟨1, _⟩ => simp [countZeros, ih]

private theorem countOnes_append (xs ys : List (Fin 2)) :
    countOnes (xs ++ ys) = countOnes xs + countOnes ys := by
  induction xs with
  | nil => simp [countOnes]
  | cons b xs ih =>
      match b with
      | ⟨0, _⟩ => simp [countOnes, ih]
      | ⟨1, _⟩ => simp [countOnes, ih]; omega

private theorem countZeros_replicate_one (m : ℕ) :
    countZeros (List.replicate m (1 : Fin 2)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, countZeros, ih]

private theorem countOnes_replicate_one (m : ℕ) :
    countOnes (List.replicate m (1 : Fin 2)) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, countOnes, ih]; omega

private theorem countZeros_cons0 (xs : List (Fin 2)) :
    countZeros ((0 : Fin 2) :: xs) = 1 + countZeros xs := rfl

private theorem countZeros_cons1 (xs : List (Fin 2)) :
    countZeros ((1 : Fin 2) :: xs) = countZeros xs := rfl

private theorem countOnes_cons0 (xs : List (Fin 2)) :
    countOnes ((0 : Fin 2) :: xs) = countOnes xs := rfl

private theorem countOnes_cons1 (xs : List (Fin 2)) :
    countOnes ((1 : Fin 2) :: xs) = 1 + countOnes xs := rfl

private theorem leadBonus_cons0 (xs : List (Fin 2)) :
    leadBonus ((0 : Fin 2) :: xs) = 0 := rfl

private theorem leadBonus_cons1 (xs : List (Fin 2)) :
    leadBonus ((1 : Fin 2) :: xs) = 2 := rfl

private theorem pairs00_cons_one (xs : List (Fin 2)) :
    pairs00 ((1 : Fin 2) :: xs) = pairs00 xs := by
  cases xs with
  | nil => rfl
  | cons b xs =>
      match b with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl

private theorem pairs00_cons_zero_one (xs : List (Fin 2)) :
    pairs00 ((0 : Fin 2) :: (1 : Fin 2) :: xs) = pairs00 xs := by
  change pairs00 ((1 : Fin 2) :: xs) = pairs00 xs
  exact pairs00_cons_one xs

private theorem pairs00_cons_zero_zero (xs : List (Fin 2)) :
    pairs00 ((0 : Fin 2) :: (0 : Fin 2) :: xs) = 1 + pairs00 ((0 : Fin 2) :: xs) := rfl

private theorem pairs00_cons_zero_split (xs : List (Fin 2)) :
    2 * pairs00 ((0 : Fin 2) :: (xs ++ [1])) + leadBonus xs =
      2 * pairs00 (xs ++ [1]) + 2 := by
  cases xs with
  | nil => rfl
  | cons b xs =>
      match b with
      | ⟨0, _⟩ =>
          change 2 * pairs00 ((0 : Fin 2) :: (0 : Fin 2) :: (xs ++ [1])) + 0 =
            2 * pairs00 ((0 : Fin 2) :: (xs ++ [1])) + 2
          rw [pairs00_cons_zero_zero]
          omega
      | ⟨1, _⟩ =>
          change 2 * pairs00 ((0 : Fin 2) :: (1 : Fin 2) :: (xs ++ [1])) + 2 =
            2 * pairs00 ((1 : Fin 2) :: (xs ++ [1])) + 2
          rw [pairs00_cons_zero_one, pairs00_cons_one]

private theorem pairs00_cons_zero_le (xs : List (Fin 2)) :
    pairs00 ((0 : Fin 2) :: xs) ≤ pairs00 xs + 1 := by
  cases xs with
  | nil => simp [pairs00]
  | cons b xs =>
      match b with
      | ⟨0, _⟩ =>
          change 1 + pairs00 ((0 : Fin 2) :: xs) ≤ pairs00 ((0 : Fin 2) :: xs) + 1
          omega
      | ⟨1, _⟩ =>
          change pairs00 ((1 : Fin 2) :: xs) ≤ pairs00 ((1 : Fin 2) :: xs) + 1
          omega

private theorem pairs00_cons_zero_ge (xs : List (Fin 2)) :
    pairs00 xs ≤ pairs00 ((0 : Fin 2) :: xs) := by
  cases xs with
  | nil => simp [pairs00]
  | cons b xs =>
      match b with
      | ⟨0, _⟩ =>
          change pairs00 ((0 : Fin 2) :: xs) ≤ 1 + pairs00 ((0 : Fin 2) :: xs)
          omega
      | ⟨1, _⟩ =>
          change pairs00 ((1 : Fin 2) :: xs) ≤ pairs00 ((1 : Fin 2) :: xs)
          omega

-- Micro-step lemmas for boundary modes

private theorem step_mA00 (r : ListBlank (Fin 2)) :
    ((default : ListBlank (Fin 2)) <{{0}} (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{3}
      ((default : ListBlank (Fin 2)) <{{2}} (([0, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_mC00 (r : ListBlank (Fin 2)) :
    ((default : ListBlank (Fin 2)) <{{2}} (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{5}
      ((default : ListBlank (Fin 2)) <{{0}} (([0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_mC10_enter (r : ListBlank (Fin 2)) :
    ((default : ListBlank (Fin 2)) <{{2}} (([0, 1] : List (Fin 2)) +> r)) [target_tm]⊢^{3}
      ((([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) {{3}}> r) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

-- Micro-step lemmas for scanRight (`l {{3}}> r`)

private theorem step_D_1 (l r : ListBlank (Fin 2)) :
    (l {{3}}> ((1 : Fin 2) >> r)) [target_tm]⊢^{1}
      (((1 : Fin 2) >> l) {{3}}> r) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

private theorem step_D_0001 (l r : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 0, 0, 1] : List (Fin 2)) +> r)) [target_tm]⊢^{4}
      ((([0, 1, 1, 1] : List (Fin 2)) +> l) {{3}}> r) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_D_010 (l r : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 1, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{5}
      (l <{{2}} (([0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_D_001 (l r : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 0, 1] : List (Fin 2)) +> r)) [target_tm]⊢^{5}
      (l <{{2}} (([0, 0, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_D_0000 (l r : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 0, 0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{7}
      (l <{{2}} (([0, 0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_D_halt011 (l r : ListBlank (Fin 2)) :
    ∃ cfg', ((l {{3}}> (([0, 1, 1] : List (Fin 2)) +> r)) [target_tm]⊢^{2} cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨((([1, 1] : List (Fin 2)) +> l) {{5}}> ((1 : Fin 2) >> r)), ?_, ?_⟩
  · simp only [zMs, zMz, Option.bind_some, Option.map,
      step, target_tm, Turing.Tape.write, Turing.Tape.move,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Turing.ListBlank.append]
  · simp [step, target_tm]

private theorem step_D_end1 (l : ListBlank (Fin 2)) :
    (l {{3}}> (([1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{9}
      (l <{{0}} (([0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_D_end01 (l : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{5}
      (l <{{2}} (([0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_D_end001 (l : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{5}
      (l <{{2}} (default : ListBlank (Fin 2))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, z00]

private theorem step_D_end0001 (l : ListBlank (Fin 2)) :
    (l {{3}}> (([0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) [target_tm]⊢^{11}
      ((([0, 1, 1, 1] : List (Fin 2)) +> l) <{{2}}
        (([0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

-- Micro-step lemmas for sweepLeft (`encL L <{{0/2}} r`)

private theorem step_AL_r1 (l r : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> l) <{{0}} r) [target_tm]⊢^{1} (l <{{2}} ((0 : Fin 2) >> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

private theorem step_CL_r1 (l r : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> l) <{{2}} r) [target_tm]⊢^{1} (l <{{0}} ((0 : Fin 2) >> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

private theorem step_AL_r0111 (l r : ListBlank (Fin 2)) :
    ((([0, 1, 1, 1] : List (Fin 2)) +> l) <{{0}} (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{6}
      (l <{{0}} (([0, 0, 0, 0, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_CL_r0111 (l r : ListBlank (Fin 2)) :
    ((([0, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{8}
      (l <{{2}} (([0, 0, 0, 0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append]

private theorem step_AL_base (r : ListBlank (Fin 2)) :
    ((([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) <{{0}}
      (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{5}
      ((default : ListBlank (Fin 2)) <{{2}} (([0, 0, 0, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_CL_base (r : ListBlank (Fin 2)) :
    ((([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) <{{2}}
      (([0, 0] : List (Fin 2)) +> r)) [target_tm]⊢^{7}
      ((default : ListBlank (Fin 2)) <{{0}} (([0, 0, 0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_AL_r0111_empty (l : ListBlank (Fin 2)) :
    ((([0, 1, 1, 1] : List (Fin 2)) +> l) <{{0}} (default : ListBlank (Fin 2))) [target_tm]⊢^{6}
      (l <{{0}} (([0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_CL_r0111_empty (l : ListBlank (Fin 2)) :
    ((([0, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} (default : ListBlank (Fin 2))) [target_tm]⊢^{8}
      (l <{{2}} (([0, 0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_AL_base_empty :
    ((([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) <{{0}}
      (default : ListBlank (Fin 2))) [target_tm]⊢^{5}
      ((default : ListBlank (Fin 2)) <{{2}}
        (([0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

private theorem step_CL_base_empty :
    ((([0, 1, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) <{{2}}
      (default : ListBlank (Fin 2))) [target_tm]⊢^{7}
      ((default : ListBlank (Fin 2)) <{{0}}
        (([0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2)))) := by
  simp only [zMs, zMz, Option.bind_some, Option.map,
    step, target_tm, Turing.Tape.write, Turing.Tape.move,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    Turing.ListBlank.append, zDh, zDt]

/-- Multi-step inductive leftward sweep draining the entire `List LTok` stack `L` to `default`. -/
theorem sweepLeft_sound (L : List LTok) :
    ∀ (isC : Bool) (body : List (Fin 2)),
      countOnes (([0, 0] ++ body) ++ [1]) + 2 * pairs00 (([0, 0] ++ body) ++ [1]) +
          leadBonus body ≤
        5 * countZeros (([0, 0] ++ body) ++ [1]) + potL L + 7 + sweepBonus isC →
      ∃ (m' : SegMode) (body' : List (Fin 2)) (n : ℕ),
        ValidSeg (m', body') ∧
        (if isC then (encL L <{{2}} ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))))
         else (encL L <{{0}} ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2)))))
          [target_tm]⊢^{n} evalCfg (m', body') := by
  induction L with
  | nil =>
      intro isC body hphi
      cases isC with
      | false =>
          refine ⟨.mC00, 0 :: 1 :: 0 :: body, 5, ?_, ?_⟩
          · simp only [ValidSeg, modeSuf, modeSlack, List.cons_append, List.nil_append,
              countOnes_cons0, countOnes_cons1, countZeros_cons0, countZeros_cons1,
              pairs00_cons_zero_zero, pairs00_cons_zero_one,
              potL, sweepBonus] at hphi ⊢
            omega
          · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL, Bool.false_eq_true, ↓reduceIte]
            have h1 := step_AL_base ((body ++ [1]) +> (default : ListBlank (Fin 2)))
            have heq1 :
                (([0, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                  ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
              simp only [List.cons_append, List.nil_append, listBlank_append_cons]
              rfl
            have heq2 :
                (([0, 0, 0, 1, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                  (([0, 0] : List (Fin 2)) +> (((0 :: 1 :: 0 :: body) ++ [1]) +> (default : ListBlank (Fin 2)))) := by
              simp only [List.cons_append, listBlank_append_cons]
              rfl
            rw [heq1, heq2] at h1
            exact h1
      | true =>
          refine ⟨.mA00, 0 :: 0 :: 1 :: body, 7, ?_, ?_⟩
          · have hsp := pairs00_cons_zero_split body
            simp only [ValidSeg, modeSuf, modeSlack, List.cons_append, List.nil_append,
              countOnes_cons0, countOnes_cons1, countZeros_cons0, countZeros_cons1,
              pairs00_cons_zero_zero, pairs00_cons_zero_one,
              potL, sweepBonus] at hphi ⊢
            omega
          · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL, ↓reduceIte]
            have h1 := step_CL_base ((body ++ [1]) +> (default : ListBlank (Fin 2)))
            have heq1 :
                (([0, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                  ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
              simp only [List.cons_append, List.nil_append, listBlank_append_cons]
              rfl
            have heq2 :
                (([0, 0, 0, 0, 1] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                  (([0, 0] : List (Fin 2)) +> (((0 :: 0 :: 1 :: body) ++ [1]) +> (default : ListBlank (Fin 2)))) := by
              simp only [List.cons_append, listBlank_append_cons]
              rfl
            rw [heq1, heq2] at h1
            exact h1
  | cons tok Ls ih =>
      intro isC body hphi
      cases tok with
      | r1 =>
          cases isC with
          | false =>
              have hphi' :
                  countOnes (([0, 0] ++ (0 :: body)) ++ [1]) +
                      2 * pairs00 (([0, 0] ++ (0 :: body)) ++ [1]) +
                      leadBonus (0 :: body) ≤
                    5 * countZeros (([0, 0] ++ (0 :: body)) ++ [1]) +
                      potL Ls + 7 + sweepBonus true := by
                simp only [List.cons_append, List.nil_append, countOnes_cons0, countZeros_cons0,
                  pairs00_cons_zero_zero, leadBonus_cons0, potL, sweepBonus] at hphi ⊢
                omega
              rcases ih true (0 :: body) hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 1 + n, hval, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, encL, lTokWord]
              have h1 := step_AL_r1 (encL Ls) ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2)))
              have heqL : (([1] : List (Fin 2)) +> encL Ls) = (1 : Fin 2) >> encL Ls := rfl
              have heqR :
                  ((0 : Fin 2) >> ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    ((([0, 0] ++ (0 :: body)) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, List.nil_append, listBlank_append_cons]
              rw [heqL]
              rw [heqR] at h1
              simp only [↓reduceIte] at hreach
              exact zMt h1 hreach
          | true =>
              have hphi' :
                  countOnes (([0, 0] ++ (0 :: body)) ++ [1]) +
                      2 * pairs00 (([0, 0] ++ (0 :: body)) ++ [1]) +
                      leadBonus (0 :: body) ≤
                    5 * countZeros (([0, 0] ++ (0 :: body)) ++ [1]) +
                      potL Ls + 7 + sweepBonus false := by
                simp only [List.cons_append, List.nil_append, countOnes_cons0, countZeros_cons0,
                  pairs00_cons_zero_zero, leadBonus_cons0, potL, sweepBonus] at hphi ⊢
                omega
              rcases ih false (0 :: body) hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 1 + n, hval, ?_⟩
              simp only [↓reduceIte, encL, lTokWord]
              have h1 := step_CL_r1 (encL Ls) ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2)))
              have heqL : (([1] : List (Fin 2)) +> encL Ls) = (1 : Fin 2) >> encL Ls := rfl
              have heqR :
                  ((0 : Fin 2) >> ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    ((([0, 0] ++ (0 :: body)) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, List.nil_append, listBlank_append_cons]
              rw [heqL]
              rw [heqR] at h1
              simp only [Bool.false_eq_true, ↓reduceIte] at hreach
              exact zMt h1 hreach
      | r0111 =>
          cases isC with
          | false =>
              have hphi' :
                  countOnes (([0, 0] ++ (0 :: 0 :: 1 :: 0 :: body)) ++ [1]) +
                      2 * pairs00 (([0, 0] ++ (0 :: 0 :: 1 :: 0 :: body)) ++ [1]) +
                      leadBonus (0 :: 0 :: 1 :: 0 :: body) ≤
                    5 * countZeros (([0, 0] ++ (0 :: 0 :: 1 :: 0 :: body)) ++ [1]) +
                      potL Ls + 7 + sweepBonus false := by
                simp only [List.cons_append, List.nil_append, countOnes_cons0, countOnes_cons1,
                  countZeros_cons0, countZeros_cons1, pairs00_cons_zero_zero,
                  pairs00_cons_zero_one, leadBonus_cons0, potL, sweepBonus] at hphi ⊢
                omega
              rcases ih false (0 :: 0 :: 1 :: 0 :: body) hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 6 + n, hval, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, encL, lTokWord]
              have h1 := step_AL_r0111 (encL Ls) ((body ++ [1]) +> (default : ListBlank (Fin 2)))
              have heq1 :
                  (([0, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, List.nil_append, listBlank_append_cons]
                rfl
              have heq2 :
                  (([0, 0, 0, 0, 1, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    ((([0, 0] ++ (0 :: 0 :: 1 :: 0 :: body)) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, List.nil_append, listBlank_append_cons]
                rfl
              rw [heq1, heq2] at h1
              simp only [Bool.false_eq_true, ↓reduceIte] at hreach
              exact zMt h1 hreach
          | true =>
              have hphi' :
                  countOnes (([0, 0] ++ (0 :: 0 :: 0 :: 1 :: body)) ++ [1]) +
                      2 * pairs00 (([0, 0] ++ (0 :: 0 :: 0 :: 1 :: body)) ++ [1]) +
                      leadBonus (0 :: 0 :: 0 :: 1 :: body) ≤
                    5 * countZeros (([0, 0] ++ (0 :: 0 :: 0 :: 1 :: body)) ++ [1]) +
                      potL Ls + 7 + sweepBonus true := by
                have hsp := pairs00_cons_zero_split body
                simp only [List.cons_append, List.nil_append, countOnes_cons0, countOnes_cons1,
                  countZeros_cons0, countZeros_cons1, pairs00_cons_zero_zero,
                  pairs00_cons_zero_one, leadBonus_cons0, potL, sweepBonus] at hphi ⊢
                omega
              rcases ih true (0 :: 0 :: 0 :: 1 :: body) hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 8 + n, hval, ?_⟩
              simp only [↓reduceIte, encL, lTokWord]
              have h1 := step_CL_r0111 (encL Ls) ((body ++ [1]) +> (default : ListBlank (Fin 2)))
              have heq1 :
                  (([0, 0] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, List.nil_append, listBlank_append_cons]
                rfl
              have heq2 :
                  (([0, 0, 0, 0, 0, 1] : List (Fin 2)) +> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) =
                    ((([0, 0] ++ (0 :: 0 :: 0 :: 1 :: body)) ++ [1]) +> (default : ListBlank (Fin 2))) := by
                simp only [List.cons_append, List.nil_append, listBlank_append_cons]
                rfl
              rw [heq1, heq2] at h1
              simp only [↓reduceIte] at hreach
              exact zMt h1 hreach

/-- Unconditional leftward sweep draining `List LTok` when the right tape is blank (`default`). -/
theorem sweepLeft_empty_sound (L : List LTok) :
    ∀ (isC : Bool),
      ∃ (m' : SegMode) (body' : List (Fin 2)) (n : ℕ),
        ValidSeg (m', body') ∧
        (if isC then (encL L <{{2}} (default : ListBlank (Fin 2)))
         else (encL L <{{0}} (default : ListBlank (Fin 2))))
          [target_tm]⊢^{n} evalCfg (m', body') := by
  induction L with
  | nil =>
      intro isC
      cases isC with
      | false =>
          refine ⟨.mC00, [0], 5, ?_, ?_⟩
          · unfold ValidSeg; decide
          · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL, Bool.false_eq_true, ↓reduceIte]
            have h1 := step_AL_base_empty
            have heq :
                (([0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) =
                  (([0, 0] : List (Fin 2)) +> (([0] ++ [1]) +> (default : ListBlank (Fin 2)))) := by
              simp only [List.cons_append, List.nil_append, listBlank_append_cons]
              rfl
            rw [heq] at h1
            exact h1
      | true =>
          refine ⟨.mA00, [0, 0], 7, ?_, ?_⟩
          · unfold ValidSeg; decide
          · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL, ↓reduceIte]
            have h1 := step_CL_base_empty
            have heq :
                (([0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) =
                  (([0, 0] : List (Fin 2)) +> (([0, 0] ++ [1]) +> (default : ListBlank (Fin 2)))) := by
              simp only [List.cons_append, List.nil_append, listBlank_append_cons]
              rfl
            rw [heq] at h1
            exact h1
  | cons tok Ls ih =>
      intro isC
      cases tok with
      | r1 =>
          cases isC with
          | false =>
              rcases ih true with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 1 + n, hval, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, encL, lTokWord]
              have h1 := step_AL_r1 (encL Ls) (default : ListBlank (Fin 2))
              have heqL : (([1] : List (Fin 2)) +> encL Ls) = (1 : Fin 2) >> encL Ls := rfl
              rw [heqL]
              rw [z00] at h1
              simp only [↓reduceIte] at hreach
              exact zMt h1 hreach
          | true =>
              rcases ih false with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 1 + n, hval, ?_⟩
              simp only [↓reduceIte, encL, lTokWord]
              have h1 := step_CL_r1 (encL Ls) (default : ListBlank (Fin 2))
              have heqL : (([1] : List (Fin 2)) +> encL Ls) = (1 : Fin 2) >> encL Ls := rfl
              rw [heqL]
              rw [z00] at h1
              simp only [Bool.false_eq_true, ↓reduceIte] at hreach
              exact zMt h1 hreach
      | r0111 =>
          cases isC with
          | false =>
              have hphi' :
                  countOnes (([0, 0] ++ [0, 0]) ++ [1]) + 2 * pairs00 (([0, 0] ++ [0, 0]) ++ [1]) +
                      leadBonus [0, 0] ≤
                    5 * countZeros (([0, 0] ++ [0, 0]) ++ [1]) + potL Ls + 7 + sweepBonus false := by
                change 1 + 2 * 3 + 0 ≤ 5 * 4 + potL Ls + 7 + 0
                omega
              rcases sweepLeft_sound Ls false [0, 0] hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 6 + n, hval, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, encL, lTokWord]
              have h1 := step_AL_r0111_empty (encL Ls)
              have heq :
                  (([0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) =
                    ((([0, 0] ++ [0, 0]) ++ [1]) +> (default : ListBlank (Fin 2))) := rfl
              rw [heq] at h1
              simp only [Bool.false_eq_true, ↓reduceIte] at hreach
              exact zMt h1 hreach
          | true =>
              have hphi' :
                  countOnes (([0, 0] ++ [0, 0, 0]) ++ [1]) +
                      2 * pairs00 (([0, 0] ++ [0, 0, 0]) ++ [1]) +
                      leadBonus [0, 0, 0] ≤
                    5 * countZeros (([0, 0] ++ [0, 0, 0]) ++ [1]) + potL Ls + 7 + sweepBonus true := by
                change 1 + 2 * 4 + 0 ≤ 5 * 5 + potL Ls + 7 + 1
                omega
              rcases sweepLeft_sound Ls true [0, 0, 0] hphi' with ⟨m', body', n, hval, hreach⟩
              refine ⟨m', body', 8 + n, hval, ?_⟩
              simp only [↓reduceIte, encL, lTokWord]
              have h1 := step_CL_r0111_empty (encL Ls)
              have heq :
                  (([0, 0, 0, 0, 0, 1] : List (Fin 2)) +> (default : ListBlank (Fin 2))) =
                    ((([0, 0] ++ [0, 0, 0]) ++ [1]) +> (default : ListBlank (Fin 2))) := rfl
              rw [heq] at h1
              simp only [↓reduceIte] at hreach
              exact zMt h1 hreach

/-- Helper wrapper turning a bounce into `<A`/`<C` at `k ≥ 1` steps plus `sweepLeft_sound` into `⊢⁺`. -/
private theorem bounce_to_sweep {c₀ : Cfg (Fin 2) (Fin 6)} {k : ℕ} (hk : 1 ≤ k)
    {isC : Bool} {body : List (Fin 2)} {L : List LTok}
    (h1 : c₀ [target_tm]⊢^{k}
      (if isC then (encL L <{{2}} ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))))
       else (encL L <{{0}} ((([0, 0] ++ body) ++ [1]) +> (default : ListBlank (Fin 2))))))
    (hphi : countOnes (([0, 0] ++ body) ++ [1]) + 2 * pairs00 (([0, 0] ++ body) ++ [1]) +
        leadBonus body ≤
      5 * countZeros (([0, 0] ++ body) ++ [1]) + potL L + 7 + sweepBonus isC) :
    ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases sweepLeft_sound L isC body hphi with ⟨m', body', n, hval, h2⟩
  refine ⟨evalCfg (m', body'), ⟨k + n, by omega, zMt h1 h2⟩, Or.inl ⟨(m', body'), hval, rfl⟩⟩

/-- Multi-step rightward `D>` scan over `body` by structural list-bound recursion. -/
theorem scanRight_sound (bound : List (Fin 2)) :
    ∀ (body : List (Fin 2)) (L : List LTok),
      body.length ≤ bound.length →
      countOnes (body ++ [1]) + 2 * pairs00 (body ++ [1]) ≤
        5 * countZeros (body ++ [1]) + potL L + 4 →
      ∃ cfg',
        ((encL L {{3}}> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction bound with
  | nil =>
      intro body L hlen _
      cases body with
      | nil =>
          have h1 := step_D_end1 (encL L)
          exact bounce_to_sweep (k := 9) (by omega) (isC := false) (body := [0, 0]) (L := L)
            (by simpa using h1) (by change 1 + 2 * 3 + 0 ≤ 5 * 4 + potL L + 7 + 0; omega)
      | cons _ _ => simp at hlen
  | cons _ tl ih =>
      intro body L hlen hphi
      match body with
      | [] =>
          have h1 := step_D_end1 (encL L)
          exact bounce_to_sweep (k := 9) (by omega) (isC := false) (body := [0, 0]) (L := L)
            (by simpa using h1) (by change 1 + 2 * 3 + 0 ≤ 5 * 4 + potL L + 7 + 0; omega)
      | [0] =>
          have h1 := step_D_end01 (encL L)
          exact bounce_to_sweep (k := 5) (by omega) (isC := true) (body := []) (L := L)
            (by simpa using h1) (by change 1 + 2 * 1 + 2 ≤ 5 * 2 + potL L + 7 + 1; omega)
      | [0, 0] =>
          have h1 := step_D_end001 (encL L)
          rcases sweepLeft_empty_sound L true with ⟨m', body', n, hval, h2⟩
          simp only [↓reduceIte] at h2
          exact ⟨evalCfg (m', body'), ⟨5 + n, by omega, zMt h1 h2⟩, Or.inl ⟨(m', body'), hval, rfl⟩⟩
      | [0, 0, 0] =>
          have h1 := step_D_end0001 (encL L)
          have h1' :
              ((encL L) {{3}}> (([0, 0, 0] ++ [1]) +> (default : ListBlank (Fin 2))))
                [target_tm]⊢^{11}
              (if true then (encL (.r0111 :: L) <{{2}} ((([0, 0] ++ [0]) ++ [1]) +> (default : ListBlank (Fin 2))))
               else (encL (.r0111 :: L) <{{0}} ((([0, 0] ++ [0]) ++ [1]) +> (default : ListBlank (Fin 2))))) := by
            simpa [encL, lTokWord] using h1
          exact bounce_to_sweep (k := 11) (by omega) (isC := true) (body := [0])
            (L := .r0111 :: L) h1' (by change 1 + 2 * 2 + 0 ≤ 5 * 3 + (potL L + 10) + 7 + 1; omega)
      | [0, 1] =>
          rcases step_D_halt011 (encL L) (default : ListBlank (Fin 2)) with ⟨cfg', h1, hnone⟩
          exact ⟨cfg', ⟨2, by omega, h1⟩, Or.inr hnone⟩
      | 1 :: rest =>
          have hlen' : rest.length ≤ tl.length := by simp at hlen; omega
          have hphi' :
              countOnes (rest ++ [1]) + 2 * pairs00 (rest ++ [1]) ≤
                5 * countZeros (rest ++ [1]) + potL (.r1 :: L) + 4 := by
            simp only [List.cons_append, countOnes_cons1, countZeros_cons1, pairs00_cons_one,
              potL] at hphi ⊢
            omega
          rcases ih rest (.r1 :: L) hlen' hphi' with ⟨cfg', h2, hpost⟩
          have h1 := step_D_1 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
          have h1' :
              ((encL L) {{3}}> (((1 :: rest) ++ [1]) +> (default : ListBlank (Fin 2))))
                [target_tm]⊢⁺
              ((encL (.r1 :: L)) {{3}}> ((rest ++ [1]) +> (default : ListBlank (Fin 2)))) :=
            ⟨1, by omega, h1⟩
          exact ⟨cfg', zRp_trans h1' h2, hpost⟩
      | 0 :: 1 :: 1 :: rest =>
          rcases step_D_halt011 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2))) with
            ⟨cfg', h1, hnone⟩
          exact ⟨cfg', ⟨2, by omega, h1⟩, Or.inr hnone⟩
      | 0 :: 1 :: 0 :: rest =>
          have h1 := step_D_010 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
          have hge := pairs00_cons_zero_ge (rest ++ [1])
          have hphi' :
              countOnes (([0, 0] ++ (1 :: rest)) ++ [1]) +
                  2 * pairs00 (([0, 0] ++ (1 :: rest)) ++ [1]) +
                  leadBonus (1 :: rest) ≤
                5 * countZeros (([0, 0] ++ (1 :: rest)) ++ [1]) +
                  potL L + 7 + sweepBonus true := by
            simp only [List.cons_append, List.nil_append, countOnes_cons0, countOnes_cons1,
              countZeros_cons0, countZeros_cons1, pairs00_cons_zero_zero,
              pairs00_cons_zero_one, leadBonus_cons1, sweepBonus] at hphi ⊢
            omega
          exact bounce_to_sweep (k := 5) (by omega) (isC := true) (body := 1 :: rest) (L := L)
            (by simpa [List.cons_append, listBlank_append_cons] using h1) hphi'
      | 0 :: 0 :: 1 :: rest =>
          have h1 := step_D_001 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
          have hle := pairs00_cons_zero_le (rest ++ [1])
          have hphi' :
              countOnes (([0, 0] ++ (0 :: rest)) ++ [1]) +
                  2 * pairs00 (([0, 0] ++ (0 :: rest)) ++ [1]) +
                  leadBonus (0 :: rest) ≤
                5 * countZeros (([0, 0] ++ (0 :: rest)) ++ [1]) +
                  potL L + 7 + sweepBonus true := by
            simp only [List.cons_append, List.nil_append, countOnes_cons0, countOnes_cons1,
              countZeros_cons0, countZeros_cons1, pairs00_cons_zero_zero,
              pairs00_cons_zero_one, leadBonus_cons0, sweepBonus] at hphi ⊢
            omega
          exact bounce_to_sweep (k := 5) (by omega) (isC := true) (body := 0 :: rest) (L := L)
            (by simpa [List.cons_append, listBlank_append_cons] using h1) hphi'
      | 0 :: 0 :: 0 :: 1 :: rest =>
          have hlen' : rest.length ≤ tl.length := by simp at hlen; omega
          have hphi' :
              countOnes (rest ++ [1]) + 2 * pairs00 (rest ++ [1]) ≤
                5 * countZeros (rest ++ [1]) + potL (.r0111 :: L) + 4 := by
            simp only [List.cons_append, countOnes_cons0, countOnes_cons1, countZeros_cons0,
              countZeros_cons1, pairs00_cons_zero_zero, pairs00_cons_zero_one,
              potL] at hphi ⊢
            omega
          rcases ih rest (.r0111 :: L) hlen' hphi' with ⟨cfg', h2, hpost⟩
          have h1 := step_D_0001 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
          have h1' :
              ((encL L) {{3}}> (((0 :: 0 :: 0 :: 1 :: rest) ++ [1]) +> (default : ListBlank (Fin 2))))
                [target_tm]⊢⁺
              ((encL (.r0111 :: L)) {{3}}> ((rest ++ [1]) +> (default : ListBlank (Fin 2)))) :=
            ⟨4, by omega, by simpa [encL, lTokWord, List.cons_append, listBlank_append_cons] using h1⟩
          exact ⟨cfg', zRp_trans h1' h2, hpost⟩
      | 0 :: 0 :: 0 :: 0 :: rest =>
          have h1 := step_D_0000 (encL L) ((rest ++ [1]) +> (default : ListBlank (Fin 2)))
          have hge := pairs00_cons_zero_ge (rest ++ [1])
          have hphi' :
              countOnes (([0, 0] ++ (0 :: 1 :: rest)) ++ [1]) +
                  2 * pairs00 (([0, 0] ++ (0 :: 1 :: rest)) ++ [1]) +
                  leadBonus (0 :: 1 :: rest) ≤
                5 * countZeros (([0, 0] ++ (0 :: 1 :: rest)) ++ [1]) +
                  potL L + 7 + sweepBonus true := by
            simp only [List.cons_append, List.nil_append, countOnes_cons0, countOnes_cons1,
              countZeros_cons0, countZeros_cons1, pairs00_cons_zero_zero,
              pairs00_cons_zero_one, leadBonus_cons0, sweepBonus] at hphi ⊢
            omega
          exact bounce_to_sweep (k := 7) (by omega) (isC := true) (body := 0 :: 1 :: rest) (L := L)
            (by simpa [List.cons_append, listBlank_append_cons] using h1) hphi'

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, body⟩
  cases m with
  | mA00 =>
      refine ⟨evalCfg (.mC10, 0 :: body), ?_, Or.inl ⟨(.mC10, 0 :: body), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, List.cons_append, listBlank_append_cons]
        exact ⟨3, by omega, step_mA00 ((body ++ [1]) +> (default : ListBlank (Fin 2)))⟩
      · simp only [ValidSeg, modeSuf, modeSlack, List.cons_append, List.nil_append,
          countOnes_cons0, countOnes_cons1, countZeros_cons0, countZeros_cons1,
          pairs00_cons_zero_zero, pairs00_cons_zero_one] at hs ⊢
        omega
  | mC00 =>
      refine ⟨evalCfg (.mA00, 1 :: body), ?_, Or.inl ⟨(.mA00, 1 :: body), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, List.cons_append, listBlank_append_cons]
        exact ⟨5, by omega, step_mC00 ((body ++ [1]) +> (default : ListBlank (Fin 2)))⟩
      · have hge := pairs00_cons_zero_ge (body ++ [1])
        simp only [ValidSeg, modeSuf, modeSlack, List.cons_append, List.nil_append,
          countOnes_cons0, countOnes_cons1, countZeros_cons0, countZeros_cons1,
          pairs00_cons_zero_zero, pairs00_cons_zero_one] at hs ⊢
        omega
  | mC10 =>
      have hphi :
          countOnes (body ++ [1]) + 2 * pairs00 (body ++ [1]) ≤
            5 * countZeros (body ++ [1]) + potL [] + 4 := by
        simp only [ValidSeg, modeSuf, modeSlack, List.cons_append, List.nil_append,
          countOnes_cons0, countOnes_cons1, countZeros_cons0, countZeros_cons1,
          pairs00_cons_zero_one, potL] at hs ⊢
        omega
      rcases scanRight_sound body body [] (le_refl _) hphi with ⟨cfg', hscan, hpost⟩
      have henter :
          (evalCfg (.mC10, body)) [target_tm]⊢⁺
            ((encL []) {{3}}> ((body ++ [1]) +> (default : ListBlank (Fin 2)))) := by
        simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, encL]
        exact ⟨3, by omega, step_mC10_enter ((body ++ [1]) +> (default : ListBlank (Fin 2)))⟩
      exact ⟨cfg', zRp_trans henter hscan, hpost⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

private theorem init_reaches_s0 :
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  refine ⟨(.mA00, [0, 0, 1, 0]), ?_, ?_⟩
  · unfold ValidSeg; decide
  · have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
        ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
    rw [h_init]
    refine ⟨20, by omega, ?_⟩
    simp only [evalCfg, evalSegsL_eq, evalSegsR_eq, List.cons_append, List.nil_append,
      zMs, zMz, Option.bind_some, Option.map,
      step, target_tm, Turing.Tape.write, Turing.Tape.move,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Turing.ListBlank.append, zDh, zDt]

private theorem listBlank_nth_append_lt (xs : List (Fin 2)) (lb : ListBlank (Fin 2))
    (i : ℕ) (hi : i < xs.length) :
    (xs +> lb).nth i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [listBlank_append_cons, Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons,
            List.getElem_cons_succ]
          exact ih i (by simpa using hi)

private theorem listBlank_nth_append_ge (xs : List (Fin 2)) (lb : ListBlank (Fin 2))
    (i : ℕ) (hi : xs.length ≤ i) :
    (xs +> lb).nth i = lb.nth (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
          simp only [listBlank_append_cons, Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons,
            List.length_cons, Nat.succ_sub_succ_eq_sub]
          exact ih i (by simpa using hi)

private theorem listBlank_append_one_eq {u v : List (Fin 2)}
    (h : ((u ++ [1]) +> (default : ListBlank (Fin 2))) =
         ((v ++ [1]) +> (default : ListBlank (Fin 2)))) :
    u ++ [1] = v ++ [1] := by
  have hlen : u.length = v.length := by
    rcases lt_trichotomy u.length v.length with hlt | heq | hgt
    · have h1 := congrArg (fun lb => lb.nth v.length) h
      have hl : ((u ++ [1]) +> (default : ListBlank (Fin 2))).nth v.length = 0 := by
        rw [listBlank_nth_append_ge (u ++ [1]) default v.length (by simp; omega)]
        rfl
      have hr : ((v ++ [1]) +> (default : ListBlank (Fin 2))).nth v.length = 1 := by
        rw [listBlank_nth_append_lt (v ++ [1]) default v.length (by simp)]
        simp
      rw [hl, hr] at h1
      exact absurd h1 (by decide)
    · exact heq
    · have h1 := congrArg (fun lb => lb.nth u.length) h
      have hl : ((u ++ [1]) +> (default : ListBlank (Fin 2))).nth u.length = 1 := by
        rw [listBlank_nth_append_lt (u ++ [1]) default u.length (by simp)]
        simp
      have hr : ((v ++ [1]) +> (default : ListBlank (Fin 2))).nth u.length = 0 := by
        rw [listBlank_nth_append_ge (v ++ [1]) default u.length (by simp; omega)]
        rfl
      rw [hl, hr] at h1
      exact absurd h1 (by decide)
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have h1 := congrArg (fun lb => lb.nth i) h
    rw [listBlank_nth_append_lt (u ++ [1]) default i hi1,
      listBlank_nth_append_lt (v ++ [1]) default i hi2] at h1
    exact h1

private theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  apply IsTrulyNowhereDenseFamily.toIsNowhereDenseFamily
  apply isTrulyNowhereDenseFamily_of_noFactor ValidSeg (fun s => evalSegmentedHalf (segsL s))
    [1] (by decide)
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  simp only [evalSegsL_eq, Nat.add_zero, List.getElem_cons_zero] at h0
  change (0 : Fin 2) = 1 at h0
  exact absurd h0 (by decide)

private theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  intro s _ n
  let pref : List (Fin 2) := (List.range n).map (fun i => (evalSegmentedHalf (segsR s)).nth i)
  have hplen : pref.length = n := by simp [pref]
  let M : ℕ := 5 * countZeros pref + 12
  let t : ListBlank (Fin 2) :=
    ((pref ++ List.replicate M (1 : Fin 2)) ++ [1]) +> (default : ListBlank (Fin 2))
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    have hi_p : i < pref.length := by omega
    have hi_w : i < ((pref ++ List.replicate M (1 : Fin 2)) ++ [1]).length := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
    dsimp only [t]
    rw [listBlank_nth_append_lt _ default i hi_w]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_left hi_p]
    simp [pref, List.getElem_map, List.getElem_range]
  · intro s' hs' heq
    rcases s' with ⟨m', body'⟩
    dsimp only at heq
    rw [evalSegsR_eq] at heq
    have hlist := listBlank_append_one_eq heq
    have hzeros_eq := congrArg countZeros hlist
    have hones_eq := congrArg countOnes hlist
    have hbound : countOnes (body' ++ [1]) ≤ 5 * countZeros (body' ++ [1]) + 11 := by
      unfold ValidSeg at hs'
      cases m' <;>
        simp only [modeSuf, modeSlack, List.cons_append, List.nil_append,
          countOnes_cons0, countOnes_cons1, countZeros_cons0, countZeros_cons1] at hs' <;>
        omega
    rw [hzeros_eq, hones_eq] at hbound
    simp only [countZeros_append, countZeros_replicate_one, countZeros,
      countOnes_append, countOnes_replicate_one, countOnes] at hbound
    dsimp only [M] at hbound
    omega

private theorem seg_modes_valid :
    ∃ modes : List SegMode, 1 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : SegMode, m ∈ modes := by
  refine ⟨[.mA00, .mC00, .mC10], by decide, by decide, ?_⟩
  intro m
  cases m <;> simp

private theorem seg_lengths_valid :
    ∀ s : SegState, ValidSeg s → (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  intro s _
  simp [segsL, segsR]

private theorem seg_views_valid :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mA00 =>
      refine ⟨0, .id [], .id [0, 0], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨ms, body⟩
      simp only [modeOf] at hm
      subst hm
      exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mC00 =>
      refine ⟨2, .id [], .id [0, 0], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨ms, body⟩
      simp only [modeOf] at hm
      subst hm
      exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mC10 =>
      refine ⟨2, .id [], .id [0, 1], by decide, by decide, ?_⟩
      intro s _ hm
      rcases s with ⟨ms, body⟩
      simp only [modeOf] at hm
      subst hm
      exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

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
    seg_modes_valid
    seg_lengths_valid
    seg_views_valid
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_s0
    segmented_system_closed

end BusyBeaver.M_1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LCHHH
