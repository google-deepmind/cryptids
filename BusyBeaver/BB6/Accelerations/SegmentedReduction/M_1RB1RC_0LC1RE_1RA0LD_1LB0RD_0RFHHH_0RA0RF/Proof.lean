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
public import BusyBeaver.Calculi.RunWin

/-!
# Busy Beaver Machine `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.Calculi.RunWin`
and defines `target_tm` for `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open BusyBeaver.RunWin
local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open BusyBeaver

/-- Three zero-separator widths `{1, 2, 3}` for left half-tape runs. -/
inductive Sep3 where
  | s0
  | s1
  | s2
deriving DecidableEq, Repr

/-- Right half-tape transducer tokens `[0, 1]` and `[0, 1, 0]`, avoiding `[1, 1]`. -/
inductive TokR where
  | t01
  | t010
deriving DecidableEq, Repr

/-- Two sweep-reversal boundary modes of `target_tm`: left-sweep `<{{C}}` and right-sweep `{{A}}>`. -/
inductive SegMode where
  | mCL
  | mAR
deriving DecidableEq, Repr

/-- Six internal finite-automaton states for the rightward transducer sweep across `List TokR`. -/
inductive RightSt where
  | sC0
  | sA0
  | sA3
  | sE0
  | sF1
  | sF2
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `{1, 2, 3}` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def sepZeros : Sep3 → zB → zB
  | .s0, t => (0 : Fin 2) >> t
  | .s1, t => (0 : Fin 2) >> (0 : Fin 2) >> t
  | .s2, t => (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t

/-- Finite zero-separator gadget word (`[0]`, `[0, 0]`, or `[0, 0, 0]`). -/
def sepList : Sep3 → List (Fin 2)
  | .s0 => [0]
  | .s1 => [0, 0]
  | .s2 => [0, 0, 0]

/-- Curried helper for `lWord` recursing strictly on `d : ℕ`. -/
def lWordAux : ℕ → Sep3 → List (Fin 2)
  | 0, .s0 => [1, 0]
  | 0, .s1 => [1, 0, 0]
  | 0, .s2 => [1, 0, 0, 0]
  | d + 1, b => 1 :: lWordAux d b

/-- Left half-tape word `1^(d+1) ++ 0^(1+b)` (`b ∈ {0, 1, 2}`), forbidding `[0, 0, 0, 0, 1]`. -/
def lWord (p : ℕ × Sep3) : List (Fin 2) := lWordAux p.1 p.2

/-- Right half-tape token word (`[0, 1]` or `[0, 1, 0]`), forbidding `[1, 1]`. -/
def rWord : TokR → List (Fin 2)
  | .t01 => [0, 1]
  | .t010 => [0, 1, 0]

/-- Direct right-folded left half-tape stack encoding. -/
def encLeft : List (ℕ × Sep3) → zB
  | [] => default
  | (d, b) :: L => (1 : Fin 2) >> prependOnes d (sepZeros b (encLeft L))

/-- Direct right-folded right half-tape token stack encoding. -/
def encRight : List TokR → zB
  | [] => default
  | .t01 :: R => (0 : Fin 2) >> (1 : Fin 2) >> encRight R
  | .t010 :: R => (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R

/-- Non-empty segmented left half-tape: active head counter/separator `(d, b)` plus inner stack. -/
abbrev NEL := (ℕ × Sep3) × List (ℕ × Sep3)

def toList (u : NEL) : List (ℕ × Sep3) := u.1 :: u.2

def bumpNEL : NEL → NEL
  | ((d, b), Lt) => ((d + 1, b), Lt)

def push100NEL : NEL → NEL
  | (p, Lt) => ((0, .s1), p :: Lt)

def push1000NEL : NEL → NEL
  | (p, Lt) => ((0, .s2), p :: Lt)

def bumpList : List (ℕ × Sep3) → NEL
  | [] => ((0, .s0), [])
  | (d, b) :: Lt => ((d + 1, b), Lt)

def push10List : List (ℕ × Sep3) → NEL
  | [] => ((0, .s0), [])
  | p :: Lt => ((0, .s0), p :: Lt)

def push100List : List (ℕ × Sep3) → NEL
  | [] => ((0, .s0), [])
  | p :: Lt => ((0, .s1), p :: Lt)

abbrev SegState := SegMode × NEL × List TokR

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (_ : SegState) : Prop := True

/-- Three-region left half-tape: active `[1]` counter `.reg`, separator `.gadget`, and stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] (s.2.1.1.1 + 1), .gadget (sepList s.2.1.1.2), .finWord (s.2.1.2.map lWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  induction n with
  | zero => simp [prependOnes]
  | succ k ih =>
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc,
      ListBlank.append_cons, ListBlank.append_nil, ih]
    rfl

theorem sepList_append_eq (b : Sep3) (t : zB) :
    sepList b +> t = sepZeros b t := by
  cases b <;> rfl

theorem lWord_append_eq (d : ℕ) (b : Sep3) (t : zB) :
    lWord (d, b) +> t = (1 : Fin 2) >> prependOnes d (sepZeros b t) := by
  dsimp only [lWord]
  induction d with
  | zero =>
    cases b <;> rfl
  | succ d ih =>
    simp only [lWordAux, List.cons_append, ListBlank.append_cons]
    change (1 : Fin 2) >> (lWordAux d b +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes d (sepZeros b t)
    rw [ih]

theorem rWord_append_eq (tok : TokR) (R : List TokR) :
    rWord tok +> encRight R = encRight (tok :: R) := by
  cases tok <;> rfl

theorem evalSegmentedHalf_lWord :
    ∀ L : List (ℕ × Sep3), evalSegmentedHalf [.finWord (L.map lWord)] = encLeft L
  | [] => by simp [encLeft, evalSegmentedHalf, evalSegRegion]
  | (d, b) :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, encLeft, lWord_append_eq]

theorem evalSegmentedHalf_rWord :
    ∀ R : List TokR, evalSegmentedHalf [.finWord (R.map rWord)] = encRight R
  | [] => by simp [encRight, evalSegmentedHalf, evalSegRegion]
  | tok :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, rWord_append_eq]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encLeft (toList s.2.1) := by
  rcases s with ⟨_, ⟨⟨d, b⟩, Lt⟩, _⟩
  simp only [segsL, toList, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ (d + 1)) +>
    (sepList b +> evalSegmentedHalf [.finWord (Lt.map lWord)]) =
    (1 : Fin 2) >> prependOnes d (sepZeros b (encLeft Lt))
  rw [evalSegmentedHalf_lWord, sepList_append_eq, ones_pow_append]
  rfl

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encRight s.2.2 :=
  evalSegmentedHalf_rWord s.2.2

theorem noFactor_00001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem sepZeros_default (b : Sep3) : sepZeros b (default : zB) = default := by
  cases b <;> simp only [sepZeros, ListBlank.cons_zero_default]

theorem noFactor_00001_sepZeros_cons (b : Sep3) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 1] (sepZeros b t) := by
  have h0 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 t ht 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, ht0]; decide)
  cases b with
  | s0 => exact h0
  | s1 =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h0 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, ht0]; decide)
  | s2 =>
    have h00 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h0 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, ht0]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h00 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
              WordRunStack.nth_cons_one, ht0]; decide)

theorem noFactor_00001_encLeft :
    ∀ L : List (ℕ × Sep3), WordRunStack.NoFactor [0, 0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | [(d, b)] => by
    simp only [encLeft, sepZeros_default]
    exact noFactor_00001_prependOnes (d + 1) default
      (WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide))
  | (d, b) :: (d2, b2) :: rest => by
    have ih := noFactor_00001_encLeft ((d2, b2) :: rest)
    have ht0 : (encLeft ((d2, b2) :: rest)).nth 0 = 1 :=
      WordRunStack.nth_cons_zero 1 _
    exact noFactor_00001_prependOnes (d + 1) _
      (noFactor_00001_sepZeros_cons b _ ht0 ih)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 1]
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_00001_encLeft (toList s.2.1))

theorem encRight_nth_zero : ∀ R : List TokR, (encRight R).nth 0 = 0
  | [] => WordRunStack.nth_default 0
  | .t01 :: _ => WordRunStack.nth_cons_zero 0 _
  | .t010 :: _ => WordRunStack.nth_cons_zero 0 _

theorem noFactor_11_encRight : ∀ R : List TokR, WordRunStack.NoFactor [1, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [1, 1] 0 (by decide) (by decide)
  | .t01 :: rest => by
    have ih := noFactor_11_encRight rest
    have ht0 := encRight_nth_zero rest
    have h1 : WordRunStack.NoFactor [1, 1] ((1 : Fin 2) >> encRight rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1] 1 _ ih 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, ht0]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1] 0 _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .t010 :: rest => by
    have ih := noFactor_11_encRight rest
    have h0 : WordRunStack.NoFactor [1, 1] ((0 : Fin 2) >> encRight rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1] 0 _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h1 : WordRunStack.NoFactor [1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> encRight rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1] 1 _ h0 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1] 0 _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1]
    (fun s _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_11_encRight s.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  match s.1 with
  | .mCL => (encLeft (toList s.2.1)) <{{(2 : Fin 6)}} (encRight s.2.2)
  | .mAR => (encLeft (toList s.2.1)) {{(0 : Fin 6)}}> (encRight s.2.2)

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, u, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, u, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

theorem cons_1_toList (u : NEL) :
    (1 : Fin 2) >> encLeft (toList u) = encLeft (toList (bumpNEL u)) := by
  rcases u with ⟨⟨d, b⟩, Lt⟩
  rfl

theorem cons_100_toList (u : NEL) :
    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft (toList u) =
      encLeft (toList (push100NEL u)) := rfl

theorem cons_1000_toList (u : NEL) :
    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft (toList u) =
      encLeft (toList (push1000NEL u)) := rfl

theorem cons_1_encLeft (L : List (ℕ × Sep3)) :
    (1 : Fin 2) >> encLeft L = encLeft (toList (bumpList L)) := by
  rcases L with _ | ⟨⟨d, b⟩, Lt⟩
  · simp only [encLeft, bumpList, toList, prependOnes, sepZeros, ListBlank.cons_zero_default]
  · rfl

theorem cons_10_encLeft (L : List (ℕ × Sep3)) :
    (1 : Fin 2) >> (0 : Fin 2) >> encLeft L = encLeft (toList (push10List L)) := by
  rcases L with _ | ⟨p, Lt⟩
  · simp only [encLeft, push10List, toList, prependOnes, sepZeros, ListBlank.cons_zero_default]
  · rfl

theorem cons_100_encLeft (L : List (ℕ × Sep3)) :
    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L = encLeft (toList (push100List L)) := by
  rcases L with _ | ⟨p, Lt⟩
  · simp only [encLeft, push100List, toList, prependOnes, sepZeros, ListBlank.cons_zero_default]
  · rfl

def s₀ : SegState := (.mCL, ((0, .s0), []), [])

theorem init_reaches_segmented_system : ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  dsimp only [s₀, evalCfg, toList, encLeft, encRight, prependOnes, sepZeros]
  exact symRun_blank_plus_of_eq target_tm ⟨some 0, .mid [] 0 []⟩ ⟨some 2, .mid [] 1 []⟩ 1
    eval_init (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil,
      ListBlank.cons_zero_default, eval_headLeft_cons]) rfl

/-- Monotone stack-weight measure for full leftward `<{{C}}` sweep termination. -/
def weightL : List (ℕ × Sep3) → ℕ
  | [] => 0
  | (d, _) :: Lt => d + 1 + weightL Lt

def weightNEL (u : NEL) : ℕ := u.1.1 + 1 + weightL u.2

/-- Full leftward `<{{C}}` sweep across `u : NEL` until reversing into `.mAR` or halting. -/
def stepCL : NEL → List TokR → Option SegState
  | ((0, _), []), R => some (.mAR, ((0, .s0), []), .t010 :: R)
  | ((0, .s0), _ :: _), _ => none
  | ((0, .s1), p :: Lt), R => stepCL (p, Lt) (.t010 :: R)
  | ((0, .s2), p :: Lt), R => some (.mAR, bumpNEL (p, Lt), .t010 :: R)
  | ((1, .s0), Lt), R => some (.mAR, bumpList Lt, .t01 :: R)
  | ((1, .s1), Lt), R => some (.mAR, push10List Lt, .t01 :: R)
  | ((1, .s2), Lt), R => some (.mAR, push100List Lt, .t01 :: R)
  | ((d + 2, b), Lt), R => stepCL ((d, b), Lt) (.t01 :: R)
termination_by u _ => weightNEL u
decreasing_by all_goals (simp [weightNEL, weightL]; try omega)

/-- Full rightward transducer sweep across `R : List TokR` returning `u'` at `.mCL` (`R' = []`). -/
def stepRightL : RightSt → NEL → List TokR → NEL
  | .sC0, u, [] => bumpNEL (bumpNEL u)
  | .sA0, u, [] => bumpNEL u
  | .sA3, u, [] => push1000NEL u
  | .sE0, u, [] => push100NEL u
  | .sF1, u, [] => push100NEL u
  | .sF2, u, [] => push1000NEL u
  | .sC0, u, .t01 :: Rt => stepRightL .sC0 (bumpNEL (bumpNEL u)) Rt
  | .sC0, u, .t010 :: Rt => stepRightL .sA0 (bumpNEL (bumpNEL (bumpNEL u))) Rt
  | .sA0, u, .t01 :: Rt => stepRightL .sE0 (bumpNEL (bumpNEL u)) Rt
  | .sA0, u, .t010 :: Rt => stepRightL .sF1 (bumpNEL (bumpNEL u)) Rt
  | .sA3, u, .t01 :: Rt => stepRightL .sE0 (bumpNEL (push1000NEL u)) Rt
  | .sA3, u, .t010 :: Rt => stepRightL .sF1 (bumpNEL (push1000NEL u)) Rt
  | .sE0, u, .t01 :: Rt => stepRightL .sF2 u Rt
  | .sE0, u, .t010 :: Rt => stepRightL .sA3 u Rt
  | .sF1, u, .t01 :: Rt => stepRightL .sC0 (push100NEL u) Rt
  | .sF1, u, .t010 :: Rt => stepRightL .sA0 (bumpNEL (push100NEL u)) Rt
  | .sF2, u, .t01 :: Rt => stepRightL .sC0 (push1000NEL u) Rt
  | .sF2, u, .t010 :: Rt => stepRightL .sA0 (bumpNEL (push1000NEL u)) Rt

def evalRight : RightSt → NEL → List TokR → Cfg (Fin 2) (Fin 6)
  | .sC0, u, R => (encLeft (toList u)) {{(2 : Fin 6)}}> (encRight R)
  | .sA0, u, R => (encLeft (toList u)) {{(0 : Fin 6)}}> (encRight R)
  | .sA3, u, R => ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft (toList u)) {{(0 : Fin 6)}}> (encRight R)
  | .sE0, u, R => (encLeft (toList u)) {{(4 : Fin 6)}}> (encRight R)
  | .sF1, u, R => ((0 : Fin 2) >> encLeft (toList u)) {{(5 : Fin 6)}}> (encRight R)
  | .sF2, u, R => ((0 : Fin 2) >> (0 : Fin 2) >> encLeft (toList u)) {{(5 : Fin 6)}}> (encRight R)

def stepMacro : SegMode → NEL → List TokR → Option SegState
  | .mCL, u, R => stepCL u R
  | .mAR, u, R => some (.mCL, stepRightL .sA0 u R, [])

theorem step_CL_0_s1 (p : ℕ × Sep3) (Lt : List (ℕ × Sep3)) (R : List TokR) :
    (evalCfg (.mCL, ((0, .s1), p :: Lt), R)) [target_tm]⊢⁺
      evalCfg (.mCL, (p, Lt), .t010 :: R) := by
  dsimp only [evalCfg, toList, encLeft, encRight, prependOnes, sepZeros]
  exact symRun_open_plus_of_eq (encLeft (p :: Lt)) (encRight R) target_tm
    ⟨some 2, .mid [0, 0] 1 []⟩ ⟨some 2, .leftHead [0, 1, 0]⟩ 2
    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
      eval_headLeft_cons]; rfl)
    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]; rfl) rfl

theorem step_CL_pair (d : ℕ) (b : Sep3) (Lt : List (ℕ × Sep3)) (R : List TokR) :
    (evalCfg (.mCL, ((d + 2, b), Lt), R)) [target_tm]⊢⁺
      evalCfg (.mCL, ((d, b), Lt), .t01 :: R) := by
  dsimp only [evalCfg, toList, encLeft, encRight, prependOnes]
  exact symRun_open_plus_of_eq ((1 : Fin 2) >> prependOnes d (sepZeros b (encLeft Lt)))
    (encRight R) target_tm ⟨some 2, .mid [1] 1 []⟩ ⟨some 2, .leftHead [0, 1]⟩ 3
    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
      eval_headLeft_cons])
    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl

theorem step_CL_0_s0_halts (p : ℕ × Sep3) (Lt : List (ℕ × Sep3)) (R : List TokR) :
    ∃ cfg', ((evalCfg (.mCL, ((0, .s0), p :: Lt), R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases p with ⟨d2, b2⟩
  refine ⟨⟨some 4, ⟨1, (1 : Fin 2) >> prependOnes d2 (sepZeros b2 (encLeft Lt)),
    (0 : Fin 2) >> encRight R⟩⟩, ?_, by bb_halt⟩
  dsimp only [evalCfg, toList, encLeft, prependOnes, sepZeros]
  exact symRun_open_plus_of_eq (prependOnes d2 (sepZeros b2 (encLeft Lt))) (encRight R) target_tm
    ⟨some 2, .mid [0, 1] 1 []⟩ ⟨some 4, .mid [1] 1 [0]⟩ 2
    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
      eval_headLeft_cons]; rfl)
    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]; rfl) rfl

theorem step_CL_sweep : ∀ (u : NEL) (R : List TokR) (s' : SegState),
    stepCL u R = some s' → (evalCfg (.mCL, u, R)) [target_tm]⊢⁺ evalCfg s'
  | ((0, b), []), R, s', h => by
    cases b <;> (
      simp only [stepCL, Option.some.injEq] at h; subst h
      dsimp only [evalCfg, toList, encLeft, encRight, prependOnes, sepZeros])
    · exact symRun_blankL_plus_of_eq (encRight R) target_tm
        ⟨some 2, .mid [0] 1 []⟩ ⟨some 0, .mid [1] 0 [1, 0]⟩ 3
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headLeft_cons])
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          ListBlank.cons_zero_default, eval_headRight_cons]) rfl
    · exact symRun_blankL_plus_of_eq (encRight R) target_tm
        ⟨some 2, .mid [0, 0] 1 []⟩ ⟨some 0, .mid [1] 0 [1, 0]⟩ 3
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headLeft_cons])
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          ListBlank.cons_zero_default, eval_headRight_cons]) rfl
    · exact symRun_blankL_plus_of_eq (encRight R) target_tm
        ⟨some 2, .mid [0, 0, 0] 1 []⟩ ⟨some 0, .mid [1] 0 [1, 0]⟩ 3
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headLeft_cons])
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          ListBlank.cons_zero_default, eval_headRight_cons]) rfl
  | ((0, .s0), p :: Lt), R, s', h => by simp [stepCL] at h
  | ((0, .s1), p :: Lt), R, s', h => by
    simp only [stepCL] at h
    exact ReachesPlus.trans (step_CL_0_s1 p Lt R) (step_CL_sweep (p, Lt) (.t010 :: R) s' h)
  | ((0, .s2), p :: Lt), R, s', h => by
    simp only [stepCL, Option.some.injEq] at h; subst h
    dsimp only [evalCfg]; rw [← cons_1_toList]
    dsimp only [toList, encLeft, encRight, prependOnes, sepZeros]
    exact symRun_open_plus_of_eq (encLeft (p :: Lt)) (encRight R) target_tm
      ⟨some 2, .mid [0, 0, 0] 1 []⟩ ⟨some 0, .mid [1] 0 [1, 0]⟩ 3
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons]; rfl) rfl
  | ((1, .s0), Lt), R, s', h => by
    simp only [stepCL, Option.some.injEq] at h; subst h
    dsimp only [evalCfg]; rw [← cons_1_encLeft]
    dsimp only [toList, encLeft, encRight, prependOnes, sepZeros]
    exact symRun_open_plus_of_eq (encLeft Lt) (encRight R) target_tm
      ⟨some 2, .mid [1, 0] 1 []⟩ ⟨some 0, .mid [1] 0 [1]⟩ 4
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons]) rfl
  | ((1, .s1), Lt), R, s', h => by
    simp only [stepCL, Option.some.injEq] at h; subst h
    dsimp only [evalCfg]; rw [← cons_10_encLeft]
    dsimp only [toList, encLeft, encRight, prependOnes, sepZeros]
    exact symRun_open_plus_of_eq (encLeft Lt) (encRight R) target_tm
      ⟨some 2, .mid [1, 0, 0] 1 []⟩ ⟨some 0, .mid [1, 0] 0 [1]⟩ 4
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons]) rfl
  | ((1, .s2), Lt), R, s', h => by
    simp only [stepCL, Option.some.injEq] at h; subst h
    dsimp only [evalCfg]; rw [← cons_100_encLeft]
    dsimp only [toList, encLeft, encRight, prependOnes, sepZeros]
    exact symRun_open_plus_of_eq (encLeft Lt) (encRight R) target_tm
      ⟨some 2, .mid [1, 0, 0, 0] 1 []⟩ ⟨some 0, .mid [1, 0, 0] 0 [1]⟩ 4
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons]) rfl
  | ((d + 2, b), Lt), R, s', h => by
    simp only [stepCL] at h
    exact ReachesPlus.trans (step_CL_pair d b Lt R) (step_CL_sweep ((d, b), Lt) (.t01 :: R) s' h)
termination_by u _ _ _ => weightNEL u
decreasing_by all_goals (simp [weightNEL, weightL]; try omega)

theorem step_CL_halts : ∀ (u : NEL) (R : List TokR),
    stepCL u R = none →
      ∃ cfg', ((evalCfg (.mCL, u, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
  | ((0, b), []), R, h => by cases b <;> simp [stepCL] at h
  | ((0, .s0), p :: Lt), R, _ => step_CL_0_s0_halts p Lt R
  | ((0, .s1), p :: Lt), R, h => by
    simp only [stepCL] at h
    rcases step_CL_halts (p, Lt) (.t010 :: R) h with ⟨cfg', hp, hn⟩
    exact ⟨cfg', ReachesPlus.trans (step_CL_0_s1 p Lt R) hp, hn⟩
  | ((0, .s2), p :: Lt), R, h => by simp [stepCL] at h
  | ((1, .s0), Lt), R, h => by simp [stepCL] at h
  | ((1, .s1), Lt), R, h => by simp [stepCL] at h
  | ((1, .s2), Lt), R, h => by simp [stepCL] at h
  | ((d + 2, b), Lt), R, h => by
    simp only [stepCL] at h
    rcases step_CL_halts ((d, b), Lt) (.t01 :: R) h with ⟨cfg', hp, hn⟩
    exact ⟨cfg', ReachesPlus.trans (step_CL_pair d b Lt R) hp, hn⟩
termination_by u _ _ => weightNEL u
decreasing_by all_goals (simp [weightNEL, weightL]; try omega)

theorem step_right_nil (st : RightSt) (u : NEL) :
    (evalRight st u []) [target_tm]⊢⁺ evalCfg (.mCL, stepRightL st u [], []) := by
  cases st with
  | sC0 =>
    dsimp only [evalRight, evalCfg, stepRightL, encRight]
    rw [← cons_1_toList, ← cons_1_toList]
    exact symRun_blankR_plus_of_eq (encLeft (toList u)) target_tm
      ⟨some 2, .mid [] 0 []⟩ ⟨some 2, .mid [1] 1 []⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]) rfl
  | sA0 =>
    dsimp only [evalRight, evalCfg, stepRightL, encRight]
    rw [← cons_1_toList]
    exact symRun_blankR_plus_of_eq (encLeft (toList u)) target_tm
      ⟨some 0, .mid [] 0 []⟩ ⟨some 2, .mid [] 1 []⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]) rfl
  | sA3 =>
    dsimp only [evalRight, evalCfg, stepRightL, encRight]
    rw [← cons_1000_toList]
    exact symRun_blankR_plus_of_eq (encLeft (toList u)) target_tm
      ⟨some 0, .mid [0, 0, 0] 0 []⟩ ⟨some 2, .mid [0, 0, 0] 1 []⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]) rfl
  | sE0 =>
    dsimp only [evalRight, evalCfg, stepRightL, encRight]
    rw [← cons_100_toList]
    exact symRun_blankR_plus_of_eq (encLeft (toList u)) target_tm
      ⟨some 4, .mid [] 0 []⟩ ⟨some 2, .mid [0, 0] 1 []⟩ 3
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]) rfl
  | sF1 =>
    dsimp only [evalRight, evalCfg, stepRightL, encRight]
    rw [← cons_100_toList]
    exact symRun_blankR_plus_of_eq (encLeft (toList u)) target_tm
      ⟨some 5, .mid [0] 0 []⟩ ⟨some 2, .mid [0, 0] 1 []⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]) rfl
  | sF2 =>
    dsimp only [evalRight, evalCfg, stepRightL, encRight]
    rw [← cons_1000_toList]
    exact symRun_blankR_plus_of_eq (encLeft (toList u)) target_tm
      ⟨some 5, .mid [0, 0] 0 []⟩ ⟨some 2, .mid [0, 0, 0] 1 []⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default]; rfl)
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headLeft_cons]) rfl

theorem step_right_t01 (st : RightSt) (u : NEL) (Rt : List TokR) :
    ∃ st' u', stepRightL st u (.t01 :: Rt) = stepRightL st' u' Rt ∧
      ((evalRight st u (.t01 :: Rt)) [target_tm]⊢⁺ evalRight st' u' Rt) := by
  cases st with
  | sC0 =>
    refine ⟨.sC0, bumpNEL (bumpNEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 2, .mid [] 0 [1]⟩ ⟨some 2, .rightHead [1, 1]⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sA0 =>
    refine ⟨.sE0, bumpNEL (bumpNEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 0, .mid [] 0 [1]⟩ ⟨some 4, .rightHead [1, 1]⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sA3 =>
    refine ⟨.sE0, bumpNEL (push1000NEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1000_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 0, .mid [0, 0, 0] 0 [1]⟩ ⟨some 4, .rightHead [1, 1, 0, 0, 0]⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sE0 =>
    refine ⟨.sF2, u, rfl, ?_⟩
    dsimp only [evalRight, encRight]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 4, .mid [] 0 [1]⟩ ⟨some 5, .rightHead [0, 0]⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sF1 =>
    refine ⟨.sC0, push100NEL u, rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_100_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 5, .mid [0] 0 [1]⟩ ⟨some 2, .rightHead [1, 0, 0]⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sF2 =>
    refine ⟨.sC0, push1000NEL u, rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1000_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 5, .mid [0, 0] 0 [1]⟩ ⟨some 2, .rightHead [1, 0, 0, 0]⟩ 1
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl

theorem step_right_t010 (st : RightSt) (u : NEL) (Rt : List TokR) :
    ∃ st' u', stepRightL st u (.t010 :: Rt) = stepRightL st' u' Rt ∧
      ((evalRight st u (.t010 :: Rt)) [target_tm]⊢⁺ evalRight st' u' Rt) := by
  cases st with
  | sC0 =>
    refine ⟨.sA0, bumpNEL (bumpNEL (bumpNEL u)), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1_toList, ← cons_1_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 2, .mid [] 0 [1, 0]⟩ ⟨some 0, .rightHead [1, 1, 1]⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sA0 =>
    refine ⟨.sF1, bumpNEL (bumpNEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 0, .mid [] 0 [1, 0]⟩ ⟨some 5, .rightHead [0, 1, 1]⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sA3 =>
    refine ⟨.sF1, bumpNEL (push1000NEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1000_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 0, .mid [0, 0, 0] 0 [1, 0]⟩ ⟨some 5, .rightHead [0, 1, 1, 0, 0, 0]⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sE0 =>
    refine ⟨.sA3, u, rfl, ?_⟩
    dsimp only [evalRight, encRight]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 4, .mid [] 0 [1, 0]⟩ ⟨some 0, .rightHead [0, 0, 0]⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sF1 =>
    refine ⟨.sA0, bumpNEL (push100NEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_100_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 5, .mid [0] 0 [1, 0]⟩ ⟨some 0, .rightHead [1, 1, 0, 0]⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl
  | sF2 =>
    refine ⟨.sA0, bumpNEL (push1000NEL u), rfl, ?_⟩
    dsimp only [evalRight, encRight]
    rw [← cons_1_toList, ← cons_1000_toList]
    exact symRun_open_plus_of_eq (encLeft (toList u)) (encRight Rt) target_tm
      ⟨some 5, .mid [0, 0] 0 [1, 0]⟩ ⟨some 0, .rightHead [1, 1, 0, 0, 0]⟩ 2
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons])
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl

theorem step_right_sweep (st : RightSt) (u : NEL) (R : List TokR) :
    (evalRight st u R) [target_tm]⊢⁺ evalCfg (.mCL, stepRightL st u R, []) := by
  induction R generalizing st u with
  | nil => exact step_right_nil st u
  | cons tok Rt ih =>
    cases tok with
    | t01 =>
      rcases step_right_t01 st u Rt with ⟨st', u', heq, hstep⟩
      rw [heq]; exact ReachesPlus.trans hstep (ih st' u')
    | t010 =>
      rcases step_right_t010 st u Rt with ⟨st', u', heq, hstep⟩
      rw [heq]; exact ReachesPlus.trans hstep (ih st' u')

theorem segmented_step_sound (m : SegMode) (u : NEL) (R : List TokR)
    (s' : SegState) (h : stepMacro m u R = some s') :
    (evalCfg (m, u, R)) [target_tm]⊢⁺ evalCfg s' := by
  cases m with
  | mCL => exact step_CL_sweep u R s' h
  | mAR =>
    simp only [stepMacro, Option.some.injEq] at h; subst h
    exact step_right_sweep .sA0 u R

theorem segmented_system_closed (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, u, R⟩
  cases hsm : stepMacro m u R with
  | some s' =>
    exact ⟨evalCfg s', segmented_step_sound m u R s' hsm, Or.inl ⟨s', trivial, rfl⟩⟩
  | none =>
    cases m with
    | mCL =>
      rcases step_CL_halts u R hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mAR => simp [stepMacro] at hsm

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
    ⟨[.mCL, .mAR], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF
