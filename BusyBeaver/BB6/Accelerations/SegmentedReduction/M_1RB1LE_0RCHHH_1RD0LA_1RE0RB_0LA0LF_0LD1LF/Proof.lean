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
# Busy Beaver Machine `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_0RCHHH_1RD0LA_1RE0RB_0LA0LF_0LD1LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic => `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

abbrev sB : Fin 6 := 3
abbrev sC : Fin 6 := 4
abbrev sD : Fin 6 := 0
abbrev sE : Fin 6 := 5
abbrev sF : Fin 6 := 1

/-- Empty-left Poincaré checkpoint modes `<{{q}}` at `pos = -1`. -/
inductive SegMode where
  | mB1
  | mB2
  | mD1
  deriving DecidableEq, Repr

/-- Sub-Kraft right half-tape prefix-code tokens (`Kraft = 7/8 < 1`, certifying `NoFactor [0, 0, 0, 1]`). -/
inductive RTok where
  | t1
  | t10
  | t100
  deriving DecidableEq, Repr

@[simp]
def rTokWord : RTok → List (Fin 2)
  | .t1 => [1]
  | .t10 => [1, 0]
  | .t100 => [1, 0, 0]

/-- Segmented system state `(mode, d, ts)`: leading unary `[1]^d` register `.reg` plus `RTok` `.finWord`. -/
abbrev SegState := SegMode × ℕ × List RTok

@[simp]
def ValidSeg (_ : SegState) : Prop := True

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

@[simp]
def encToks : List RTok → zB
  | [] => default
  | tok :: rest => rTokWord tok +> encToks rest

def addOnes : ℕ → List RTok → List RTok
  | 0, ts => ts
  | d + 1, ts => .t1 :: addOnes d ts

@[simp]
def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.map rTokWord)]

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let body := prependOnes s.2.1 (encToks s.2.2)
  match s.1 with
  | .mB1 => (default : zB) <{{sB}} ((0 : Fin 2) >> body)
  | .mB2 => (default : zB) <{{sB}} ((0 : Fin 2) >> (0 : Fin 2) >> body)
  | .mD1 => (default : zB) <{{sD}} ((0 : Fin 2) >> body)

theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  change (List.replicate n ([1] : List (Fin 2))).flatten +> t = prependOnes n t
  induction n with
  | zero => rfl
  | succ k ih =>
    change (1 : Fin 2) >> ((List.replicate k ([1] : List (Fin 2))).flatten +> t) =
      (1 : Fin 2) >> prependOnes k t
    rw [ih]

theorem evalSegmentedHalf_rTokWord :
    ∀ ts : List RTok, evalSegmentedHalf [.finWord (ts.map rTokWord)] = encToks ts
  | [] => by simp [encToks, evalSegmentedHalf, evalSegRegion]
  | tok :: rest => by
    have ih := evalSegmentedHalf_rTokWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih, encToks]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependOnes s.2.1 (encToks s.2.2) := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ s.2.1) +>
    evalSegmentedHalf [.finWord (s.2.2.map rTokWord)] = prependOnes s.2.1 (encToks s.2.2)
  rw [evalSegmentedHalf_rTokWord, ones_pow_append]

theorem prependOnes_encToks_eq (d : ℕ) (ts : List RTok) :
    prependOnes d (encToks ts) = encToks (addOnes d ts) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [prependOnes, addOnes, encToks, rTokWord, ih, ListBlank.append]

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
  | mB1 =>
    refine ⟨sB, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    apply Or.inr; apply Or.inl
    rw [evalSegmentedHalf_segsR]
    simp [evalCfg, segsL, evalSegmentedHalf, applyView, ListBlank.append]
  | mB2 =>
    refine ⟨sB, .id [], .id [0, 0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    apply Or.inr; apply Or.inl
    rw [evalSegmentedHalf_segsR]
    simp [evalCfg, segsL, evalSegmentedHalf, applyView, ListBlank.append]
  | mD1 =>
    refine ⟨sD, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, d, ts⟩ _ rfl
    apply Or.inr; apply Or.inl
    rw [evalSegmentedHalf_segsR]
    simp [evalCfg, segsL, evalSegmentedHalf, applyView, ListBlank.append]

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1]
    (fun _ _ => by
      simp only [segsL, evalSegmentedHalf]
      exact WordRunStack.noFactor_default [1] 0 (by decide) (by decide))

/-! ## Internal 3-mode `(mAR | mCR | mBL)` RLE macro engine and `[0, 0, 0, 1]` avoidance -/

inductive MacroMode where
  | mAR
  | mCR
  | mBL
  deriving DecidableEq, Repr

@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o

@[simp]
def lWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: lWord (z, o)

@[simp]
def rWord : ℕ × Bool → List (Fin 2)
  | (0, false) => [1, 0]
  | (0, true) => [1, 0, 0]
  | (d + 1, b) => 1 :: rWord (d, b)

@[simp]
def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | p :: L => lWord p +> encLeft L

@[simp]
def encRight : List (ℕ × Bool) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

/-- Normalizes `(d, ts)` into its exact canonical `List (ℕ × Bool)` right half-tape representation. -/
def toPairs : ℕ → List RTok → List (ℕ × Bool)
  | 0, [] => []
  | d + 1, [] => [(d, false)]
  | d, .t1 :: ts => toPairs (d + 1) ts
  | d, .t10 :: ts => (d, false) :: toPairs 0 ts
  | d, .t100 :: ts => (d, true) :: toPairs 0 ts

def pairsToToks : List (ℕ × Bool) → List RTok
  | [] => []
  | (d, false) :: Rt => addOnes d (.t10 :: pairsToToks Rt)
  | (d, true) :: Rt => addOnes d (.t100 :: pairsToToks Rt)

def pairsToSegR : List (ℕ × Bool) → ℕ × List RTok
  | [] => (0, [])
  | (d, false) :: Rt => (d, .t10 :: pairsToToks Rt)
  | (d, true) :: Rt => (d, .t100 :: pairsToToks Rt)

theorem prependOnes_rWord_eq (d : ℕ) (b : Bool) (t : zB) :
    prependOnes d (rWord (0, b) +> t) = rWord (d, b) +> t := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [prependOnes, ih, rWord, ListBlank.append]

theorem prependOnes_succ_default (d : ℕ) :
    prependOnes (d + 1) default = rWord (d, false) +> (default : zB) := by
  induction d with
  | zero => simp [prependOnes, rWord, ListBlank.append]
  | succ k ih =>
    change (1 : Fin 2) >> prependOnes (k + 1) default = rWord (k + 1, false) +> (default : zB)
    rw [ih]
    simp only [rWord, ListBlank.append]

theorem prependOnes_cons_one (d : ℕ) (t : zB) :
    prependOnes d ((1 : Fin 2) >> t) = prependOnes (d + 1) t := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [prependOnes, ih]

theorem prependOnes_encToks_eq_encRight (ts : List RTok) :
    ∀ d : ℕ, prependOnes d (encToks ts) = encRight (toPairs d ts) := by
  induction ts with
  | nil =>
    intro d
    cases d with
    | zero => rfl
    | succ k => exact prependOnes_succ_default k
  | cons tok rest ih =>
    intro d
    cases tok with
    | t1 =>
      simp only [encToks, rTokWord, ListBlank.append, prependOnes_cons_one, toPairs]
      exact ih (d + 1)
    | t10 =>
      have ih0 : encToks rest = encRight (toPairs 0 rest) := ih 0
      have h0 : rTokWord .t10 +> encToks rest = rWord (0, false) +> encToks rest := by
        simp only [rTokWord, rWord]
      simp only [encToks, h0, prependOnes_rWord_eq, toPairs, encRight, ← ih0]
    | t100 =>
      have ih0 : encToks rest = encRight (toPairs 0 rest) := ih 0
      have h0 : rTokWord .t100 +> encToks rest = rWord (0, true) +> encToks rest := by
        simp only [rTokWord, rWord]
      simp only [encToks, h0, prependOnes_rWord_eq, toPairs, encRight, ← ih0]

theorem encToks_pairsToToks :
    ∀ R : List (ℕ × Bool), encToks (pairsToToks R) = encRight R
  | [] => rfl
  | (d, false) :: Rt => by
    rw [pairsToToks, ← prependOnes_encToks_eq]
    have h0 : encToks (.t10 :: pairsToToks Rt) = rWord (0, false) +> encToks (pairsToToks Rt) := by
      simp only [encToks, rTokWord, rWord]
    rw [h0, prependOnes_rWord_eq, encToks_pairsToToks Rt, encRight]
  | (d, true) :: Rt => by
    rw [pairsToToks, ← prependOnes_encToks_eq]
    have h0 : encToks (.t100 :: pairsToToks Rt) = rWord (0, true) +> encToks (pairsToToks Rt) := by
      simp only [encToks, rTokWord, rWord]
    rw [h0, prependOnes_rWord_eq, encToks_pairsToToks Rt, encRight]

theorem body_pairsToSegR (R : List (ℕ × Bool)) :
    prependOnes (pairsToSegR R).1 (encToks (pairsToSegR R).2) = encRight R := by
  rcases R with _ | ⟨⟨d, _ | _⟩, Rt⟩
  · rfl
  · simp only [pairsToSegR]
    have h0 : encToks (.t10 :: pairsToToks Rt) = rWord (0, false) +> encToks (pairsToToks Rt) := by
      simp only [encToks, rTokWord, rWord]
    rw [h0, prependOnes_rWord_eq, encToks_pairsToToks, encRight]
  · simp only [pairsToSegR]
    have h0 : encToks (.t100 :: pairsToToks Rt) = rWord (0, true) +> encToks (pairsToToks Rt) := by
      simp only [encToks, rTokWord, rWord]
    rw [h0, prependOnes_rWord_eq, encToks_pairsToToks, encRight]

theorem encRight_nth_zero (p : ℕ × Bool) (R : List (ℕ × Bool)) :
    (encRight (p :: R)).nth 0 = 1 := by
  rcases p with ⟨_ | _, _ | _⟩ <;>
    simp only [encRight, rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_0001_rWord_nil (d : ℕ) (b : Bool) :
    WordRunStack.NoFactor [0, 0, 0, 1] (rWord (d, b) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  induction d with
  | zero =>
    cases b <;> (
      simp only [rWord, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ _ ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_rWord_cons (d : ℕ) (b : Bool) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (rWord (d, b) +> t) := by
  induction d with
  | zero =>
    cases b with
    | false =>
      simp only [rWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | true =>
      simp only [rWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ _ ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_encRight :
    ∀ R : List (ℕ × Bool), WordRunStack.NoFactor [0, 0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | [(d, b)] => noFactor_0001_rWord_nil d b
  | (d, b) :: p :: R =>
    noFactor_0001_rWord_cons d b (encRight (p :: R)) (encRight_nth_zero p R)
      (noFactor_0001_encRight (p :: R))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR, prependOnes_encToks_eq_encRight]
      exact noFactor_0001_encRight (toPairs s.2.1 s.2.2))

/-! ## Stack operations and 3-mode `stepMacro` soundness -/

def push0L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: L => (z + 1, o) :: L

def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: L => (0, o + 1) :: L
  | (z + 1, o) :: L => (0, 0) :: (z, o) :: L

def push10L (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  push1L (push0L L)

def push1LN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | d + 1, L => push1LN d (push1L L)

def peel1L : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, Lt => push0L Lt
  | o + 1, Lt => (0, o) :: Lt

def normHeadR : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | [(d, _)] => [(d, false)]
  | p :: q :: R => p :: q :: R

def push100R : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | p :: R => (0, true) :: p :: R

abbrev MacroState := MacroMode × List (ℕ × ℕ) × List (ℕ × Bool)

@[simp]
def evalMacroCfg : MacroMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (encLeft L) {{sB}}> (encRight R)
  | .mCR, L, R => (encLeft L) {{sD}}> (encRight R)
  | .mBL, L, R => (encLeft L) <{{sC}} (encRight R)

@[simp]
def evalMacro (s : MacroState) : Cfg (Fin 2) (Fin 6) :=
  evalMacroCfg s.1 s.2.1 s.2.2

theorem cons_zero_encLeft (L : List (ℕ × ℕ)) :
    ((0 : Fin 2) >> encLeft L) = encLeft (push0L L) := by
  rcases L with _ | ⟨⟨z, o⟩, L⟩
  · simp [encLeft, push0L]
  · simp [encLeft, push0L, lWord]

theorem cons_one_encLeft (L : List (ℕ × ℕ)) :
    ((1 : Fin 2) >> encLeft L) = encLeft (push1L L) := by
  rcases L with _ | ⟨⟨_ | z, o⟩, L⟩
  · simp [encLeft, push1L, lWord, oWord, ListBlank.append]
  · simp [encLeft, push1L, lWord, oWord]
  · simp [encLeft, push1L, lWord, oWord, ListBlank.append]

theorem cons_10_encLeft (L : List (ℕ × ℕ)) :
    ((1 : Fin 2) >> (0 : Fin 2) >> encLeft L) = encLeft (push10L L) := by
  rw [cons_zero_encLeft, cons_one_encLeft, push10L]

theorem push1LN_succ_eq (d : ℕ) (L : List (ℕ × ℕ)) :
    push1LN (d + 1) L = push1L (push1LN d L) := by
  induction d generalizing L with
  | zero => rfl
  | succ k ih => exact ih (push1L L)

theorem encLeft_zero_cons (o : ℕ) (Lt : List (ℕ × ℕ)) :
    encLeft ((0, o) :: Lt) = ((1 : Fin 2) >> encLeft (peel1L o Lt)) := by
  cases o with
  | zero =>
    simp only [peel1L, encLeft, lWord, oWord, ListBlank.append, ← cons_zero_encLeft]
  | succ k =>
    simp only [peel1L, encLeft, lWord, oWord, ListBlank.append]

theorem rWord_singleton (d : ℕ) (b : Bool) :
    rWord (d, b) +> (default : zB) = rWord (d, false) +> (default : zB) := by
  induction d with
  | zero => cases b <;> simp [rWord, ListBlank.append]
  | succ _ ih => simp only [rWord, ListBlank.append, ih]

theorem encRight_normHeadR (R : List (ℕ × Bool)) :
    encRight (normHeadR R) = encRight R := by
  rcases R with _ | ⟨⟨d, b⟩, _ | ⟨_, _⟩⟩
  · rfl
  · simp only [normHeadR, encRight, rWord_singleton]
  · rfl

theorem encRight_zero_false_cons (R : List (ℕ × Bool)) :
    encRight ((0, false) :: normHeadR R) = ((1 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  rcases R with _ | ⟨⟨d, b⟩, R⟩
  · simp [normHeadR, encRight, rWord, ListBlank.append]
  · rw [← encRight_normHeadR ((d, b) :: R)]
    simp [encRight, rWord, ListBlank.append]

theorem cons_100_encRight (R : List (ℕ × Bool)) :
    ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R) = encRight (push100R R) := by
  rcases R with _ | ⟨_, _⟩
  · simp [push100R, encRight, rWord, ListBlank.append]
  · simp [push100R, encRight, rWord, ListBlank.append]

def onesThen : ℕ → zB → zB
  | 0, tR => (1 : Fin 2) >> tR
  | o + 1, tR => onesThen o ((1 : Fin 2) >> tR)

theorem onesThen_cons_one (o : ℕ) (tR : zB) :
    onesThen o ((1 : Fin 2) >> tR) = ((1 : Fin 2) >> onesThen o tR) := by
  induction o generalizing tR with
  | zero => rfl
  | succ _ ih =>
    simp only [onesThen]
    exact ih ((1 : Fin 2) >> tR)

theorem onesThen_zero_eq (o : ℕ) (R : List (ℕ × Bool)) :
    onesThen o ((0 : Fin 2) >> encRight R) = encRight ((o, false) :: normHeadR R) := by
  rw [← encRight_normHeadR R]
  generalize normHeadR R = R'
  induction o with
  | zero =>
    rcases R' with _ | ⟨_, _⟩
    · simp [onesThen, encRight, rWord, ListBlank.append]
    · simp [onesThen, encRight, rWord, ListBlank.append]
  | succ _ ih =>
    simp only [onesThen, onesThen_cons_one, ih, encRight, rWord, ListBlank.append]

theorem encRight_succ_cons (d3 : ℕ) (b3 : Bool) (Rt3 : List (ℕ × Bool)) :
    encRight ((d3 + 1, b3) :: Rt3) = ((1 : Fin 2) >> encRight (normHeadR ((d3, b3) :: Rt3))) := by
  rcases Rt3 with _ | ⟨_, _⟩
  · simp only [normHeadR, encRight, rWord, ListBlank.append, rWord_singleton d3 b3]
  · simp only [normHeadR, encRight, rWord, ListBlank.append]

@[simp]
def stepFromSF0 : List (ℕ × ℕ) → List (ℕ × Bool) → MacroState
  | (0, o2) :: Lt2, R_pos => (.mAR, peel1L o2 Lt2, (0, false) :: normHeadR R_pos)
  | [], R_pos => (.mCR, [], (0, false) :: normHeadR R_pos)
  | (z2 + 1, o2) :: Lt2, R_pos => (.mCR, (z2, o2) :: Lt2, (0, false) :: normHeadR R_pos)

@[simp]
def stepFromSD0 (L0 : List (ℕ × ℕ)) (d : ℕ) : Bool → List (ℕ × Bool) → MacroState
  | _, [] => (.mAR, push10L (push1LN (d + 1) L0), [])
  | false, p :: Rt' => (.mAR, push10L (push1LN (d + 1) L0), normHeadR (p :: Rt'))
  | true, (d3 + 1, b3) :: Rt3 =>
    (.mAR, push1LN d L0, (0, false) :: (1, false) :: normHeadR ((d3, b3) :: Rt3))
  | true, [(0, _)] => (.mAR, push1LN d L0, [(0, false), (1, false)])
  | true, (0, false) :: p4 :: Rt4 =>
    (.mAR, push1LN d L0, (0, false) :: (1, true) :: normHeadR (p4 :: Rt4))
  | true, (0, true) :: p4 :: Rt4 =>
    (.mBL, push0L (push1L (push10L (push1L (push1L (push0L (push1LN d L0)))))),
      normHeadR (p4 :: Rt4))

@[simp]
def stepMacro : MacroMode → List (ℕ × ℕ) → List (ℕ × Bool) → Option MacroState
  | .mCR, L, [] => some (.mAR, push10L (push1L L), [])
  | .mCR, L, p :: Rt => some (.mBL, L, normHeadR (p :: Rt))
  | .mAR, L, [] => some (.mBL, push0L (push1L L), [])
  | .mAR, _, (_ + 1, _) :: _ => none
  | .mAR, L, [(0, _)] => some (.mAR, push10L (push0L L), [])
  | .mAR, L, (0, false) :: (d2, b2) :: Rt2 => some (stepFromSD0 (push0L L) d2 b2 Rt2)
  | .mAR, L, (0, true) :: p2 :: Rt2 => some (.mAR, push10L (push0L L), normHeadR (p2 :: Rt2))
  | .mBL, (0, 0) :: (0, o2) :: Lt2, R => some (.mAR, peel1L o2 Lt2, push100R R)
  | .mBL, [(0, 0)], [] => some (.mBL, [(1, 0)], [])
  | .mBL, [(0, 0)], p :: Rt => some (.mCR, [], (0, true) :: normHeadR (p :: Rt))
  | .mBL, (0, 0) :: (z2 + 1, o2) :: Lt2, [] =>
    some (.mBL, push0L (push1L ((z2, o2) :: Lt2)), [])
  | .mBL, (0, 0) :: (z2 + 1, o2) :: Lt2, p :: Rt =>
    some (.mCR, (z2, o2) :: Lt2, (0, true) :: normHeadR (p :: Rt))
  | .mBL, (0, o + 1) :: Lt, R => some (stepFromSF0 Lt ((o, false) :: normHeadR R))
  | .mBL, [], [] => some (.mCR, [], [])
  | .mBL, [], (d, b) :: Rt => some (stepFromSD0 [(0, 0)] d b Rt)
  | .mBL, (1, o) :: Lt, R => some (.mCR, peel1L o Lt, (0, false) :: normHeadR R)
  | .mBL, (z + 2, o) :: Lt, [] => some (.mCR, (z, o) :: Lt, [])
  | .mBL, (z + 2, o) :: Lt, (d, b) :: Rt =>
    some (stepFromSD0 (push1L ((z, o) :: Lt)) d b Rt)

theorem step_sD_succ (d : ℕ) (b : Bool) (L0 : List (ℕ × ℕ)) (tR : zB) :
    (⟨some sF, ⟨0, encLeft L0, rWord (d + 1, b) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some sF, ⟨0, encLeft (push1L L0), rWord (d, b) +> tR⟩⟩ := by
  rw [← cons_one_encLeft]
  simp only [rWord, ListBlank.append]
  execute

theorem step_sD_zero_false (L0 : List (ℕ × ℕ)) (tR : zB) :
    (⟨some sF, ⟨0, encLeft L0, rWord (0, false) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some sF, ⟨0, encLeft (push1L L0), (0 : Fin 2) >> tR⟩⟩ := by
  rw [← cons_one_encLeft]
  simp only [rWord, ListBlank.append]
  execute

theorem step_sD_zero_true (L0 : List (ℕ × ℕ)) (tR : zB) :
    (⟨some sF, ⟨0, encLeft L0, rWord (0, true) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some sF, ⟨0, encLeft (push1L L0), (0 : Fin 2) >> (0 : Fin 2) >> tR⟩⟩ := by
  rw [← cons_one_encLeft]
  simp only [rWord, ListBlank.append]
  execute

theorem sweep_sD_false (d : ℕ) (L0 : List (ℕ × ℕ)) (tR : zB) :
    (⟨some sF, ⟨0, encLeft L0, rWord (d, false) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some sF, ⟨0, encLeft (push1LN (d + 1) L0), (0 : Fin 2) >> tR⟩⟩ := by
  induction d generalizing L0 with
  | zero => exact step_sD_zero_false L0 tR
  | succ k ih => exact stepPlus_trans (step_sD_succ k false L0 tR) (ih (push1L L0))

theorem sweep_sD_true (d : ℕ) (L0 : List (ℕ × ℕ)) (tR : zB) :
    (⟨some sF, ⟨0, encLeft L0, rWord (d, true) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some sF, ⟨0, encLeft (push1LN (d + 1) L0), (0 : Fin 2) >> (0 : Fin 2) >> tR⟩⟩ := by
  induction d generalizing L0 with
  | zero => exact step_sD_zero_true L0 tR
  | succ k ih => exact stepPlus_trans (step_sD_succ k true L0 tR) (ih (push1L L0))

theorem step_fromSD0 (L0 : List (ℕ × ℕ)) (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) :
    (⟨some sF, ⟨0, encLeft L0, encRight ((d, b) :: Rt)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      evalMacro (stepFromSD0 L0 d b Rt) := by
  cases b with
  | false =>
    have hsw := sweep_sD_false d L0 (encRight Rt)
    refine stepPlus_trans hsw ?_
    rcases Rt with _ | ⟨_, _⟩
    · simp only [stepFromSD0, evalMacro, evalMacroCfg, encRight, ← cons_10_encLeft, default_head,
        default_tail]
      execute
    · simp only [stepFromSD0, evalMacro, evalMacroCfg, encRight_normHeadR, ← cons_10_encLeft]
      execute
  | true =>
    have hsw := sweep_sD_true d L0 (encRight Rt)
    rw [push1LN_succ_eq d L0, ← cons_one_encLeft] at hsw
    refine stepPlus_trans hsw ?_
    rcases Rt with _ | ⟨⟨_ | d3, b3⟩, Rt3⟩
    · simp only [stepFromSD0, evalMacro, evalMacroCfg, push1LN_succ_eq d L0,
        ← cons_10_encLeft, ← cons_one_encLeft, encRight, zero_cons_default, default_head,
        default_tail]
      execute
    · rcases b3 with _ | _ <;> rcases Rt3 with _ | ⟨p4, Rt4⟩
      · simp only [stepFromSD0, evalMacro, evalMacroCfg, encRight, rWord, ListBlank.append,
          zero_cons_default]
        execute
      · simp only [stepFromSD0, evalMacro, evalMacroCfg, encRight_normHeadR (p4 :: Rt4),
          encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
        execute
      · simp only [stepFromSD0, evalMacro, evalMacroCfg, encRight, rWord, ListBlank.append,
          zero_cons_default]
        execute
      · simp only [stepFromSD0, evalMacro, evalMacroCfg,
          ← cons_zero_encLeft, ← cons_one_encLeft, ← cons_10_encLeft,
          encRight_normHeadR (p4 :: Rt4), encRight, rWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
        execute; execute; execute
    · rw [encRight_succ_cons d3 b3 Rt3]
      simp only [stepFromSD0, evalMacro, evalMacroCfg, encRight, rWord, ListBlank.append,
        Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      execute

theorem sweep_sF (o : ℕ) (Lt : List (ℕ × ℕ)) (accR : zB) :
    (((oWord o +> encLeft Lt) <{{sE}} accR) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some sE, ⟨0, encLeft Lt, onesThen o accR⟩⟩ := by
  induction o generalizing accR with
  | zero =>
    simp only [oWord, onesThen, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons]
    execute
  | succ k ih =>
    have h1 : (((oWord (k + 1) +> encLeft Lt) <{{sE}} accR) : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ ((oWord k +> encLeft Lt) <{{sE}} ((1 : Fin 2) >> accR)) := by
      simp only [oWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      execute
    exact stepPlus_trans h1 (ih ((1 : Fin 2) >> accR))

theorem step_fromSF0 (Lt : List (ℕ × ℕ)) (R_pos : List (ℕ × Bool)) :
    (⟨some sE, ⟨0, encLeft Lt, encRight R_pos⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      evalMacro (stepFromSF0 Lt R_pos) := by
  rcases Lt with _ | ⟨⟨_ | z2, o2⟩, Lt2⟩
  · simp only [stepFromSF0, evalMacro, evalMacroCfg, encLeft, encRight_zero_false_cons]
    execute
  · simp only [stepFromSF0, evalMacro, evalMacroCfg, encLeft_zero_cons o2 Lt2,
      encRight_zero_false_cons, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  · simp only [stepFromSF0, evalMacro, evalMacroCfg, encRight_zero_false_cons]
    have hL : encLeft ((z2 + 1, o2) :: Lt2) = ((0 : Fin 2) >> encLeft ((z2, o2) :: Lt2)) := by
      simp [encLeft, lWord]
    rw [hL]
    simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute

theorem step_AR_halts (L : List (ℕ × ℕ)) (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) :
    ∃ cfg', ((evalMacroCfg .mAR L ((d + 1, b) :: Rt)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases d with _ | d'
  · cases b with
    | false =>
      refine ⟨⟨some sF, ⟨1, (0 : Fin 2) >> encLeft L, (0 : Fin 2) >> encRight Rt⟩⟩, ?_, ?_⟩
      · dsimp only [evalMacroCfg]
        simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons]
        execute
      · simp [step, target_tm]
    | true =>
      refine ⟨⟨some sF, ⟨1, (0 : Fin 2) >> encLeft L,
          (0 : Fin 2) >> (0 : Fin 2) >> encRight Rt⟩⟩, ?_, ?_⟩
      · dsimp only [evalMacroCfg]
        simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons]
        execute
      · simp [step, target_tm]
  · refine ⟨⟨some sF, ⟨1, (0 : Fin 2) >> encLeft L, rWord (d', b) +> encRight Rt⟩⟩, ?_, ?_⟩
    · dsimp only [evalMacroCfg]
      simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons]
      execute
    · simp [step, target_tm]

theorem macro_step_sound (m : MacroMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool))
    (m' : MacroMode) (L' : List (ℕ × ℕ)) (R' : List (ℕ × Bool))
    (h : stepMacro m L R = some (m', L', R')) :
    (evalMacroCfg m L R) [target_tm]⊢⁺ evalMacroCfg m' L' R' := by
  cases m with
  | mCR =>
    rcases R with _ | ⟨p, _⟩
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]; rw [← cons_10_encLeft, ← cons_one_encLeft]
      simp only [encRight, default_head, default_tail]
      execute
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]; rw [encRight_normHeadR]
      rcases p with ⟨_ | _, _ | _⟩ <;> (
        simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons]
        execute)
  | mAR =>
    rcases R with _ | ⟨⟨_ | _, _ | _⟩, _ | ⟨⟨d2, b2⟩, Rt2⟩⟩
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]; rw [← cons_zero_encLeft, ← cons_one_encLeft]
      simp only [encRight, default_head, default_tail]
      execute
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]; rw [← cons_10_encLeft, ← cons_zero_encLeft]
      simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp only [stepMacro, Option.some.injEq] at h
      change (evalMacroCfg .mAR L ((0, false) :: (d2, b2) :: Rt2)) [target_tm]⊢⁺
        evalMacro (m', L', R')
      rw [← h]
      have h1 : (evalMacroCfg .mAR L ((0, false) :: (d2, b2) :: Rt2)) [target_tm]⊢⁺
          ⟨some sF, ⟨0, encLeft (push0L L), encRight ((d2, b2) :: Rt2)⟩⟩ := by
        dsimp only [evalMacroCfg]; rw [← cons_zero_encLeft]
        simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons]
        execute
      exact stepPlus_trans h1 (step_fromSD0 (push0L L) d2 b2 Rt2)
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]; rw [← cons_10_encLeft, ← cons_zero_encLeft]
      simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]
      rw [← cons_10_encLeft, ← cons_zero_encLeft, encRight_normHeadR]
      simp only [encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons]
      execute
    all_goals simp [stepMacro] at h
  | mBL =>
    rcases L with _ | ⟨⟨_ | _ | z, o⟩, Lt⟩
    · rcases R with _ | ⟨⟨d, b⟩, Rt⟩
      · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp only [evalMacroCfg]
        simp only [encLeft, encRight, default_head, default_tail]
        execute
      · simp only [stepMacro, Option.some.injEq] at h
        change (evalMacroCfg .mBL [] ((d, b) :: Rt)) [target_tm]⊢⁺ evalMacro (m', L', R')
        rw [← h]
        have h1 : (evalMacroCfg .mBL [] ((d, b) :: Rt)) [target_tm]⊢⁺
            ⟨some sF, ⟨0, encLeft [(0, 0)], encRight ((d, b) :: Rt)⟩⟩ := by
          dsimp only [evalMacroCfg]
          simp only [encLeft, lWord, oWord, ListBlank.append, zero_cons_default, default_head,
            default_tail]
          execute
        exact stepPlus_trans h1 (step_fromSD0 [(0, 0)] d b Rt)
    · rcases o with _ | o
      · rcases Lt with _ | ⟨⟨_ | z2, o2⟩, Lt2⟩
        · rcases R with _ | ⟨p, Rt⟩
          · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            dsimp only [evalMacroCfg]
            simp only [encLeft, encRight, lWord, oWord, ListBlank.append,
              Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default]
            execute
          · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            dsimp only [evalMacroCfg]
            have hR : encRight ((0, true) :: normHeadR (p :: Rt)) =
                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight (p :: Rt)) := by
              rw [← encRight_normHeadR (p :: Rt)]
              simp [encRight, rWord, ListBlank.append]
            rw [hR]
            simp only [encLeft, lWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default]
            execute
        · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp only [evalMacroCfg]
          rw [← cons_100_encRight]
          have hL : encLeft ((0, 0) :: (0, o2) :: Lt2) =
              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft (peel1L o2 Lt2)) := by
            simp only [encLeft, lWord, oWord, ListBlank.append, ← encLeft_zero_cons o2 Lt2]
          rw [hL]
          simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
          execute
        · rcases R with _ | ⟨p, Rt⟩
          · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            dsimp only [evalMacroCfg]
            rw [← cons_zero_encLeft, ← cons_one_encLeft]
            have hL : encLeft ((0, 0) :: (z2 + 1, o2) :: Lt2) =
                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((z2, o2) :: Lt2)) := by
              simp [encLeft, lWord, oWord, ListBlank.append]
            rw [hL]
            simp only [encRight, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
            execute
          · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            dsimp only [evalMacroCfg]
            have hR : encRight ((0, true) :: normHeadR (p :: Rt)) =
                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight (p :: Rt)) := by
              rw [← encRight_normHeadR (p :: Rt)]
              simp [encRight, rWord, ListBlank.append]
            have hL : encLeft ((0, 0) :: (z2 + 1, o2) :: Lt2) =
                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((z2, o2) :: Lt2)) := by
              simp [encLeft, lWord, oWord, ListBlank.append]
            rw [hR, hL]
            simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
            execute
      · simp only [stepMacro, Option.some.injEq] at h
        change (evalMacroCfg .mBL ((0, o + 1) :: Lt) R) [target_tm]⊢⁺ evalMacro (m', L', R')
        rw [← h]
        have h1 : (evalMacroCfg .mBL ((0, o + 1) :: Lt) R) [target_tm]⊢⁺
            ((oWord o +> encLeft Lt) <{{sE}} ((0 : Fin 2) >> encRight R)) := by
          dsimp only [evalMacroCfg]
          simp only [encLeft, lWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons]
          execute
        have h2 := sweep_sF o Lt ((0 : Fin 2) >> encRight R)
        rw [onesThen_zero_eq o R] at h2
        exact stepPlus_trans (stepPlus_trans h1 h2) (step_fromSF0 Lt ((o, false) :: normHeadR R))
    · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [evalMacroCfg]
      rw [encRight_zero_false_cons]
      have hL : encLeft ((1, o) :: Lt) = ((0 : Fin 2) >> (1 : Fin 2) >> encLeft (peel1L o Lt)) := by
        simp only [encLeft, lWord, ListBlank.append, ← encLeft_zero_cons o Lt]
      rw [hL]
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      execute
    · rcases R with _ | ⟨⟨d, b⟩, Rt⟩
      · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp only [evalMacroCfg]
        have hL : encLeft ((z + 2, o) :: Lt) =
            ((0 : Fin 2) >> (0 : Fin 2) >> encLeft ((z, o) :: Lt)) := by
          simp [encLeft, lWord, ListBlank.append]
        rw [hL]
        simp only [encRight, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          default_head, default_tail]
        execute
      · simp only [stepMacro, Option.some.injEq] at h
        change (evalMacroCfg .mBL ((z + 2, o) :: Lt) ((d, b) :: Rt)) [target_tm]⊢⁺
          evalMacro (m', L', R')
        rw [← h]
        have h1 : (evalMacroCfg .mBL ((z + 2, o) :: Lt) ((d, b) :: Rt)) [target_tm]⊢⁺
            ⟨some sF, ⟨0, encLeft (push1L ((z, o) :: Lt)), encRight ((d, b) :: Rt)⟩⟩ := by
          dsimp only [evalMacroCfg]
          rw [← cons_one_encLeft]
          have hL : encLeft ((z + 2, o) :: Lt) =
              ((0 : Fin 2) >> (0 : Fin 2) >> encLeft ((z, o) :: Lt)) := by
            simp [encLeft, lWord, ListBlank.append]
          rw [hL]
          simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
          execute
        exact stepPlus_trans h1 (step_fromSD0 (push1L ((z, o) :: Lt)) d b Rt)

theorem macro_step_or_halt (m : MacroMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    (∃ m' L' R', stepMacro m L R = some (m', L', R') ∧
      (evalMacroCfg m L R) [target_tm]⊢⁺ evalMacroCfg m' L' R') ∨
    (∃ cfg', ((evalMacroCfg m L R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro m L R with
  | some s' =>
    rcases s' with ⟨m', L', R'⟩
    exact Or.inl ⟨m', L', R', rfl, macro_step_sound m L R m' L' R' hsm⟩
  | none =>
    cases m with
    | mCR => rcases R with _ | ⟨_, _⟩ <;> simp [stepMacro] at hsm
    | mAR =>
      rcases R with _ | ⟨⟨_ | d, b⟩, _ | ⟨p2, Rt2⟩⟩
      · simp [stepMacro] at hsm
      · cases b <;> simp [stepMacro] at hsm
      · cases b <;> rcases p2 with ⟨_, _⟩ <;> simp [stepMacro] at hsm
      · exact Or.inr (step_AR_halts L d b [])
      · exact Or.inr (step_AR_halts L d b (p2 :: Rt2))
    | mBL =>
      rcases L with _ | ⟨⟨_ | _ | _, _ | _⟩, _ | ⟨⟨_ | _, _⟩, _⟩⟩ <;>
        rcases R with _ | ⟨_, _⟩ <;> simp [stepMacro] at hsm

/-! ## Multi-token `List RTok` crystal sweep and empty-left `{mB1, mB2, mD1}` closure -/

def stripT100 : List (ℕ × ℕ) → List RTok → List (ℕ × ℕ) × List RTok
  | L, .t100 :: ts => stripT100 (push10L (push0L L)) ts
  | L, ts => (L, ts)

theorem step_mAR_t100 (L : List (ℕ × ℕ)) (tR : zB) :
    (((encLeft L) {{sB}}> (rTokWord .t100 +> tR)) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ((encLeft (push10L (push0L L))) {{sB}}> tR) := by
  rw [← cons_10_encLeft, ← cons_zero_encLeft]
  simp only [rTokWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

/-- Multi-step rightward parser inducting over `ts : List RTok` to consume any `.t100` crystal prefix. -/
theorem sweep_t100_prefix (ts : List RTok) (L : List (ℕ × ℕ)) :
    (((encLeft L) {{sB}}> encToks ts) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢*
      ((encLeft (stripT100 L ts).1) {{sB}}> encToks (stripT100 L ts).2) := by
  induction ts generalizing L with
  | nil =>
    dsimp only [stripT100]
    exact ReachesStar.refl target_tm _
  | cons tok rest ih =>
    cases tok with
    | t1 =>
      dsimp only [stripT100]
      exact ReachesStar.refl target_tm _
    | t10 =>
      dsimp only [stripT100]
      exact ReachesStar.refl target_tm _
    | t100 =>
      dsimp only [stripT100]
      exact stepStar_trans
        (stepPlus_stepStar (step_mAR_t100 L (encToks rest)))
        (ih (push10L (push0L L)))

/-- Exact `<{{sB}}` / `<{{sD}}` empty-left boundary states that exit immediately to `SegState`. -/
def isExitState : MacroState → Bool
  | (.mBL, [], _) => true
  | (.mCR, [], _) => true
  | (.mBL, [(0, _)], _) => true
  | (.mBL, [(1, 0)], _) => true
  | _ => false

def stepBox (s : MacroState) : Option MacroState :=
  if isExitState s then none else stepMacro s.1 s.2.1 s.2.2

def StepBoxRel (s' s : MacroState) : Prop :=
  stepBox s = some s'

theorem exit_mBL_to_mD1 (R : List (ℕ × Bool)) :
    (evalMacroCfg .mBL [] R) [target_tm]⊢⁺
      evalCfg (.mD1, (pairsToSegR R).1, (pairsToSegR R).2) := by
  dsimp only [evalMacroCfg]
  simp only [encLeft, evalCfg, body_pairsToSegR, default_head, default_tail]
  execute

theorem exit_mCR_nil_nil :
    evalMacroCfg .mCR [] [] = evalCfg (.mD1, 0, []) := by
  simp only [evalMacroCfg, evalCfg, prependOnes, encToks, encLeft, encRight,
    zero_cons_default, default_head, default_tail]

theorem exit_mCR_nil_cons (p : ℕ × Bool) (Rt : List (ℕ × Bool)) :
    (evalMacroCfg .mCR [] (p :: Rt)) [target_tm]⊢⁺
      evalCfg (.mD1, (pairsToSegR (normHeadR (p :: Rt))).1,
        (pairsToSegR (normHeadR (p :: Rt))).2) :=
  stepPlus_trans
    (macro_step_sound .mCR [] (p :: Rt) .mBL [] (normHeadR (p :: Rt)) rfl)
    (exit_mBL_to_mD1 (normHeadR (p :: Rt)))

theorem exit_mBL_00 (R : List (ℕ × Bool)) :
    (evalMacroCfg .mBL [(0, 0)] R) [target_tm]⊢⁺
      evalCfg (.mB2, (pairsToSegR R).1, (pairsToSegR R).2) := by
  dsimp only [evalMacroCfg]
  simp only [encLeft, lWord, oWord, evalCfg, body_pairsToSegR, ListBlank.append,
    zero_cons_default, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem exit_mBL_0_succ (o : ℕ) (R : List (ℕ × Bool)) :
    (evalMacroCfg .mBL [(0, o + 1)] R) [target_tm]⊢⁺
      evalCfg (.mB1, (pairsToSegR ((o, false) :: normHeadR R)).1,
        (pairsToSegR ((o, false) :: normHeadR R)).2) := by
  have h1 : (evalMacroCfg .mBL [(0, o + 1)] R) [target_tm]⊢⁺
      ((oWord o +> encLeft []) <{{sE}} ((0 : Fin 2) >> encRight R)) := by
    dsimp only [evalMacroCfg]
    simp only [encLeft, lWord, oWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons]
    execute
  have h2 := sweep_sF o [] ((0 : Fin 2) >> encRight R)
  rw [onesThen_zero_eq o R] at h2
  have h3 : (⟨some sE, ⟨0, encLeft [], encRight ((o, false) :: normHeadR R)⟩⟩ :
      Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      evalCfg (.mB1, (pairsToSegR ((o, false) :: normHeadR R)).1,
        (pairsToSegR ((o, false) :: normHeadR R)).2) := by
    simp only [encLeft, evalCfg, body_pairsToSegR, default_head, default_tail]
    execute
  exact stepPlus_trans (stepPlus_trans h1 h2) h3

theorem exit_mBL_10 (R : List (ℕ × Bool)) :
    (evalMacroCfg .mBL [(1, 0)] R) [target_tm]⊢⁺
      evalCfg (.mD1, (pairsToSegR (normHeadR ((0, false) :: normHeadR R))).1,
        (pairsToSegR (normHeadR ((0, false) :: normHeadR R))).2) :=
  stepPlus_trans
    (macro_step_sound .mBL [(1, 0)] R .mCR [] ((0, false) :: normHeadR R) rfl)
    (exit_mCR_nil_cons (0, false) (normHeadR R))

theorem exit_state_reaches_seg (s : MacroState) (hex : isExitState s = true) :
    ∃ s', ValidSeg s' ∧ ((evalMacro s) [target_tm]⊢* evalCfg s') := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR => simp [isExitState] at hex
  | mCR =>
    rcases L with _ | ⟨_, _⟩
    · rcases R with _ | ⟨p, Rt⟩
      · refine ⟨(.mD1, 0, []), trivial, ?_⟩
        dsimp only [evalMacro]
        rw [exit_mCR_nil_nil]
      · exact ⟨_, trivial, stepPlus_stepStar (exit_mCR_nil_cons p Rt)⟩
    · simp [isExitState] at hex
  | mBL =>
    rcases L with _ | ⟨⟨z, o⟩, Lt⟩
    · exact ⟨_, trivial, stepPlus_stepStar (exit_mBL_to_mD1 R)⟩
    · rcases Lt with _ | ⟨_, _⟩
      · rcases z with _ | _ | _
        · rcases o with _ | o
          · exact ⟨_, trivial, stepPlus_stepStar (exit_mBL_00 R)⟩
          · exact ⟨_, trivial, stepPlus_stepStar (exit_mBL_0_succ o R)⟩
        · rcases o with _ | _
          · exact ⟨_, trivial, stepPlus_stepStar (exit_mBL_10 R)⟩
          · simp [isExitState] at hex
        · simp [isExitState] at hex
      · simp [isExitState] at hex

/-! ## Elementary `ℕ[ω]` polynomial rank (`< ω^ω`) and `stepBox_terminates` -/

def pCoeff (p : List ℕ) (k : ℕ) : ℕ := p.getD k 0

theorem pCoeff_nil (k : ℕ) : pCoeff [] k = 0 := rfl
theorem pCoeff_cons_zero (a : ℕ) (p : List ℕ) : pCoeff (a :: p) 0 = a := rfl
theorem pCoeff_cons_succ (a : ℕ) (p : List ℕ) (k : ℕ) : pCoeff (a :: p) (k + 1) = pCoeff p k := rfl

theorem pCoeff_eq_zero_of_len_le (p : List ℕ) (k : ℕ) (hk : p.length ≤ k) : pCoeff p k = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a t ih =>
    cases k with
    | zero => simp at hk
    | succ k' => exact ih k' (by simp at hk; omega)

def pAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

theorem pCoeff_pAdd (p q : List ℕ) (k : ℕ) : pCoeff (pAdd p q) k = pCoeff p k + pCoeff q k := by
  induction p generalizing q k with
  | nil => simp [pAdd, pCoeff_nil]
  | cons a p' ih =>
    cases q with
    | nil => simp [pAdd, pCoeff_nil]
    | cons b q' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih q' k'

def pScale (c : ℕ) (p : List ℕ) : List ℕ := p.map (c * ·)

theorem pCoeff_pScale (c : ℕ) (p : List ℕ) (k : ℕ) : pCoeff (pScale c p) k = c * pCoeff p k := by
  induction p generalizing k with
  | nil => simp [pScale, pCoeff_nil]
  | cons a p' ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

def pShift (d : ℕ) (p : List ℕ) : List ℕ := List.replicate d 0 ++ p

theorem pCoeff_pShift (d : ℕ) (p : List ℕ) (k : ℕ) :
    pCoeff (pShift d p) k = if k < d then 0 else pCoeff p (k - d) := by
  induction d generalizing k with
  | zero => simp [pShift]
  | succ d' ih =>
    cases k with
    | zero => simp [pShift, List.replicate_succ, List.cons_append, pCoeff_cons_zero]
    | succ k' =>
      simp only [pShift, List.replicate_succ, List.cons_append, pCoeff_cons_succ]
      change pCoeff (pShift d' p) k' = _
      rw [ih k']
      by_cases h : k' < d'
      · have h1 : k' + 1 < d' + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ (k' + 1 < d' + 1) := by omega
        have h2 : k' + 1 - (d' + 1) = k' - d' := by omega
        simp [h, h1, h2]

def pMono (d c : ℕ) : List ℕ := List.replicate d 0 ++ [c]

theorem pCoeff_pMono (d c k : ℕ) : pCoeff (pMono d c) k = if k = d then c else 0 := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [pMono, pCoeff_cons_succ, pCoeff_nil]
  | succ d' ih =>
    cases k with
    | zero => simp [pMono, List.replicate_succ, List.cons_append, pCoeff_cons_zero]
    | succ k' =>
      simp only [pMono, List.replicate_succ, List.cons_append, pCoeff_cons_succ]
      change pCoeff (pMono d' c) k' = _
      rw [ih k']
      by_cases h : k' = d'
      · subst h; simp
      · simp [h]

def pStep (d ca cb : ℕ) (u : List ℕ) : List ℕ :=
  pAdd (pShift d (pScale ca u)) (pMono d cb)

theorem pCoeff_pStep (d ca cb : ℕ) (u : List ℕ) (k : ℕ) :
    pCoeff (pStep d ca cb u) k =
      (if k < d then 0 else ca * pCoeff u (k - d)) + (if k = d then cb else 0) := by
  simp only [pStep, pCoeff_pAdd, pCoeff_pShift, pCoeff_pScale, pCoeff_pMono]

def pAddNat (u : List ℕ) (c : ℕ) : List ℕ := pAdd u [c]

theorem pCoeff_pAddNat (u : List ℕ) (c k : ℕ) :
    pCoeff (pAddNat u c) k = pCoeff u k + (if k = 0 then c else 0) := by
  have h : [c] = pMono 0 c := rfl
  simp only [pAddNat, pCoeff_pAdd, h, pCoeff_pMono]

def PolyEq (p q : List ℕ) : Prop := ∀ k, pCoeff p k = pCoeff q k

def PolyLt (p q : List ℕ) : Prop :=
  ∃ k, pCoeff p k < pCoeff q k ∧ ∀ j, k < j → pCoeff p j = pCoeff q j

def PolyLe (p q : List ℕ) : Prop := PolyEq p q ∨ PolyLt p q

theorem polyEq_refl (p : List ℕ) : PolyEq p p := fun _ => rfl
theorem polyLe_refl (p : List ℕ) : PolyLe p p := Or.inl (polyEq_refl p)

theorem polyLt_trans {a b c : List ℕ} (hab : PolyLt a b) (hbc : PolyLt b c) : PolyLt a c := by
  rcases hab with ⟨k1, h1, heq1⟩
  rcases hbc with ⟨k2, h2, heq2⟩
  by_cases h : k1 < k2
  · refine ⟨k2, ?_, ?_⟩
    · rw [heq1 k2 h]; exact h2
    · intro j hj; rw [heq1 j (by omega), heq2 j hj]
  · by_cases h' : k2 < k1
    · refine ⟨k1, ?_, ?_⟩
      · rw [← heq2 k1 h']; exact h1
      · intro j hj; rw [heq1 j hj, heq2 j (by omega)]
    · have hk : k1 = k2 := by omega
      subst hk
      refine ⟨k1, by omega, ?_⟩
      intro j hj; rw [heq1 j hj, heq2 j hj]

theorem polyLt_of_eq_of_lt {a b c : List ℕ} (hab : PolyEq a b) (hbc : PolyLt b c) : PolyLt a c := by
  rcases hbc with ⟨k, hk, heq⟩
  exact ⟨k, by rw [hab k]; exact hk, fun j hj => by rw [hab j]; exact heq j hj⟩

theorem polyLt_of_lt_of_eq {a b c : List ℕ} (hab : PolyLt a b) (hbc : PolyEq b c) : PolyLt a c := by
  rcases hab with ⟨k, hk, heq⟩
  exact ⟨k, by rw [← hbc k]; exact hk, fun j hj => by rw [← hbc j]; exact heq j hj⟩

theorem polyLt_of_le_of_lt {a b c : List ℕ} (hab : PolyLe a b) (hbc : PolyLt b c) : PolyLt a c := by
  rcases hab with heq | hlt
  · exact polyLt_of_eq_of_lt heq hbc
  · exact polyLt_trans hlt hbc

theorem polyLt_of_lt_of_le {a b c : List ℕ} (hab : PolyLt a b) (hbc : PolyLe b c) : PolyLt a c := by
  rcases hbc with heq | hlt
  · exact polyLt_of_lt_of_eq hab heq
  · exact polyLt_trans hab hlt

theorem polyLe_trans {a b c : List ℕ} (hab : PolyLe a b) (hbc : PolyLe b c) : PolyLe a c := by
  rcases hab with heq1 | hlt1
  · rcases hbc with heq2 | hlt2
    · exact Or.inl (fun k => (heq1 k).trans (heq2 k))
    · exact Or.inr (polyLt_of_eq_of_lt heq1 hlt2)
  · exact Or.inr (polyLt_of_lt_of_le hlt1 hbc)

theorem pAddNat_mono_le {u v : List ℕ} (h : PolyLe u v) (c : ℕ) :
    PolyLe (pAddNat u c) (pAddNat v c) := by
  rcases h with heq | ⟨k, hk, htop⟩
  · exact Or.inl (fun j => by simp only [pCoeff_pAddNat, heq j])
  · refine Or.inr ⟨k, ?_, ?_⟩
    · simp only [pCoeff_pAddNat]; omega
    · intro j hj; simp only [pCoeff_pAddNat, htop j hj]

theorem pAddNat_mono_lt {u v : List ℕ} (h : PolyLt u v) (c : ℕ) :
    PolyLt (pAddNat u c) (pAddNat v c) := by
  rcases h with ⟨k, hk, htop⟩
  refine ⟨k, ?_, ?_⟩
  · simp only [pCoeff_pAddNat]; omega
  · intro j hj; simp only [pCoeff_pAddNat, htop j hj]

theorem polyLt_pAddNat (u : List ℕ) {c : ℕ} (hc : 0 < c) : PolyLt u (pAddNat u c) := by
  refine ⟨0, ?_, ?_⟩
  · simp [pCoeff_pAddNat]; omega
  · intro j hj
    have h0 : j ≠ 0 := by omega
    simp [pCoeff_pAddNat, h0]

theorem pStep_mono_le (d ca cb : ℕ) {u v : List ℕ} (h : PolyLe u v) :
    PolyLe (pStep d ca cb u) (pStep d ca cb v) := by
  rcases h with heq | ⟨k, hk, htop⟩
  · exact Or.inl (fun j => by simp only [pCoeff_pStep]; split_ifs <;> simp [heq (j - d)])
  · cases ca with
    | zero => exact Or.inl (fun j => by simp only [pCoeff_pStep]; split_ifs <;> simp)
    | succ ca' =>
      refine Or.inr ⟨k + d, ?_, ?_⟩
      · have hnd : ¬ (k + d < d) := by omega
        have hsub : k + d - d = k := by omega
        simp only [pCoeff_pStep, hnd, ↓reduceIte, hsub]
        have hm : (ca' + 1) * pCoeff u k < (ca' + 1) * pCoeff v k :=
          Nat.mul_lt_mul_of_pos_left hk (Nat.succ_pos ca')
        omega
      · intro j hj
        have hnd : ¬ (j < d) := by omega
        have hgt : k < j - d := by omega
        simp only [pCoeff_pStep, hnd, ↓reduceIte, htop (j - d) hgt]

theorem pStep_mono_lt (d : ℕ) {ca : ℕ} (hca : 0 < ca) (cb : ℕ) {u v : List ℕ} (h : PolyLt u v) :
    PolyLt (pStep d ca cb u) (pStep d ca cb v) := by
  rcases h with ⟨k, hk, htop⟩
  refine ⟨k + d, ?_, ?_⟩
  · have hnd : ¬ (k + d < d) := by omega
    have hsub : k + d - d = k := by omega
    simp only [pCoeff_pStep, hnd, ↓reduceIte, hsub]
    have hm : ca * pCoeff u k < ca * pCoeff v k := Nat.mul_lt_mul_of_pos_left hk hca
    omega
  · intro j hj
    have hnd : ¬ (j < d) := by omega
    have hgt : k < j - d := by omega
    simp only [pCoeff_pStep, hnd, ↓reduceIte, htop (j - d) hgt]

def trim : List ℕ → List ℕ
  | [] => []
  | a :: t =>
    match trim t with
    | [] => if a = 0 then [] else [a]
    | t' => a :: t'

theorem pCoeff_trim (p : List ℕ) (k : ℕ) : pCoeff (trim p) k = pCoeff p k := by
  induction p generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp only [trim]
    cases htr : trim t with
    | nil =>
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, pCoeff_nil]
        cases k with
        | zero => rfl
        | succ k' =>
          have := ih k'
          rw [htr, pCoeff_nil] at this
          exact this
      · simp only [ha, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' =>
          have := ih k'
          rw [htr, pCoeff_nil] at this
          simpa [pCoeff_cons_succ, pCoeff_nil] using this
    | cons b t' =>
      cases k with
      | zero => rfl
      | succ k' =>
        have := ih k'
        rw [htr] at this
        simpa [pCoeff_cons_succ] using this

theorem trim_last_pos (p : List ℕ) (h : trim p ≠ []) :
    0 < pCoeff (trim p) ((trim p).length - 1) := by
  induction p with
  | nil => exact absurd rfl h
  | cons a t ih =>
    simp only [trim] at h ⊢
    cases htr : trim t with
    | nil =>
      by_cases ha : a = 0
      · simp [ha, htr] at h
      · simp only [ha, ↓reduceIte, List.length_singleton, Nat.sub_self, pCoeff_cons_zero]
        omega
    | cons b t' =>
      have hne : trim t ≠ [] := by rw [htr]; exact List.cons_ne_nil b t'
      have hih := ih hne
      rw [htr] at hih
      simpa [List.length_cons, pCoeff_cons_succ] using hih

def pDeg (p : List ℕ) : ℕ := (trim p).length
def effDeg (p : List ℕ) : ℕ := max 1 (pDeg p)

theorem pCoeff_eq_zero_of_pDeg_le (p : List ℕ) (j : ℕ) (hj : pDeg p ≤ j) : pCoeff p j = 0 := by
  rw [← pCoeff_trim p j]
  exact pCoeff_eq_zero_of_len_le (trim p) j hj

theorem pCoeff_pDeg_pred_pos (p : List ℕ) (hp : 0 < pDeg p) : 0 < pCoeff p (pDeg p - 1) := by
  rw [← pCoeff_trim p]
  have hne : trim p ≠ [] := by
    intro h0; simp [pDeg, h0] at hp
  exact trim_last_pos p hne

theorem pDeg_eq_of_top (p : List ℕ) (n : ℕ)
    (hpos : 0 < pCoeff p n) (hzero : ∀ j, n < j → pCoeff p j = 0) :
    pDeg p = n + 1 := by
  by_contra hne
  by_cases hlt : pDeg p ≤ n
  · have := pCoeff_eq_zero_of_pDeg_le p n hlt
    omega
  · have hgt : n < pDeg p - 1 := by omega
    have h1 := hzero (pDeg p - 1) hgt
    have h2 := pCoeff_pDeg_pred_pos p (by omega)
    omega

theorem pDeg_eq_zero_of_all_zero (p : List ℕ) (h : ∀ j, pCoeff p j = 0) : pDeg p = 0 := by
  by_contra hne
  have hpos := pCoeff_pDeg_pred_pos p (by omega)
  have hz := h (pDeg p - 1)
  omega

theorem polyLt_of_pDeg_lt {p q : List ℕ} (h : pDeg p < pDeg q) : PolyLt p q := by
  refine ⟨pDeg q - 1, ?_, ?_⟩
  · have hp0 : pCoeff p (pDeg q - 1) = 0 := pCoeff_eq_zero_of_pDeg_le p _ (by omega)
    have hqpos : 0 < pCoeff q (pDeg q - 1) := pCoeff_pDeg_pred_pos q (by omega)
    omega
  · intro j hj
    rw [pCoeff_eq_zero_of_pDeg_le p j (by omega), pCoeff_eq_zero_of_pDeg_le q j (by omega)]

theorem polyLt_of_effDeg_lt {p q : List ℕ} (h : effDeg p < effDeg q) : PolyLt p q := by
  apply polyLt_of_pDeg_lt
  simp only [effDeg] at h
  omega

theorem effDeg_pAddNat (u : List ℕ) (c : ℕ) : effDeg (pAddNat u c) = effDeg u := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    by_cases hc : c = 0
    · have hz : pDeg (pAddNat u c) = 0 := pDeg_eq_zero_of_all_zero _ (fun j => by
        simp [pCoeff_pAddNat, hu0 j, hc])
      simp [effDeg, h0, hz]
    · have h1 : pDeg (pAddNat u c) = 1 := pDeg_eq_of_top _ 0
        (by simp [pCoeff_pAddNat, hu0 0]; omega)
        (fun j hj => by
          have hj0 : j ≠ 0 := by omega
          simp [pCoeff_pAddNat, hu0 j, hj0])
      simp [effDeg, h0, h1]
  · have hpos : 0 < pCoeff (pAddNat u c) (pDeg u - 1) := by
      have h1 := pCoeff_pDeg_pred_pos u (by omega)
      simp only [pCoeff_pAddNat]; omega
    have hzero : ∀ j, pDeg u - 1 < j → pCoeff (pAddNat u c) j = 0 := by
      intro j hj
      have hj0 : j ≠ 0 := by omega
      have hu := pCoeff_eq_zero_of_pDeg_le u j (by omega)
      simp [pCoeff_pAddNat, hu, hj0]
    have hd : pDeg (pAddNat u c) = pDeg u := by
      have := pDeg_eq_of_top (pAddNat u c) (pDeg u - 1) hpos hzero
      omega
    simp [effDeg, hd]

theorem effDeg_pStep (d : ℕ) {ca cb : ℕ} (hca : 0 < ca) (hcb : 0 < cb) (u : List ℕ) :
    effDeg (pStep d ca cb u) = effDeg u + d := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    have hd : pDeg (pStep d ca cb u) = d + 1 := pDeg_eq_of_top _ d
      (by simp [pCoeff_pStep, hu0, hcb])
      (fun j hj => by
        have h1 : ¬ (j < d) := by omega
        have h2 : j ≠ d := by omega
        simp [pCoeff_pStep, h1, h2, hu0])
    simp only [effDeg, h0, hd]; omega
  · have hpos : 0 < pCoeff (pStep d ca cb u) (pDeg u - 1 + d) := by
      have h1 := pCoeff_pDeg_pred_pos u (by omega)
      have hnd : ¬ (pDeg u - 1 + d < d) := by omega
      have hsub : pDeg u - 1 + d - d = pDeg u - 1 := by omega
      simp only [pCoeff_pStep, hnd, ↓reduceIte, hsub]
      have hm : 0 < ca * pCoeff u (pDeg u - 1) := Nat.mul_pos hca h1
      omega
    have hzero : ∀ j, pDeg u - 1 + d < j → pCoeff (pStep d ca cb u) j = 0 := by
      intro j hj
      have hnd : ¬ (j < d) := by omega
      have hne : j ≠ d := by omega
      have hu := pCoeff_eq_zero_of_pDeg_le u (j - d) (by omega)
      simp [pCoeff_pStep, hnd, hne, hu]
    have hd : pDeg (pStep d ca cb u) = pDeg u + d := by
      have := pDeg_eq_of_top (pStep d ca cb u) (pDeg u - 1 + d) hpos hzero
      omega
    simp only [effDeg, hd]; omega

theorem effDeg_le_of_polyLe {u v : List ℕ} (h : PolyLe u v) : effDeg u ≤ effDeg v := by
  by_contra hgt
  have hlt : effDeg v < effDeg u := by omega
  have hvu : PolyLt v u := polyLt_of_effDeg_lt hlt
  have huu : PolyLt u u := polyLt_of_le_of_lt h hvu
  rcases huu with ⟨k, hk, _⟩
  omega

/-! ### Elementary `WellFounded PolyLt` (`0` Mathlib ordinal imports) -/

inductive LexLt : List ℕ → List ℕ → Prop where
  | head {a b : ℕ} {as bs : List ℕ} : a < b → LexLt (a :: as) (b :: bs)
  | tail {a : ℕ} {as bs : List ℕ} : LexLt as bs → LexLt (a :: as) (a :: bs)

def MsbLt (p q : List ℕ) : Prop :=
  p.length < q.length ∨ (p.length = q.length ∧ LexLt p q)

theorem acc_lexLt_len (n : ℕ) :
    ∀ p : List ℕ, p.length = n → Acc (fun x y => x.length = n ∧ LexLt x y) p := by
  induction n with
  | zero =>
    intro p hp
    refine Acc.intro p (fun q hq => ?_)
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero hp
    subst hp0
    cases hq.2
  | succ k ih =>
    intro p hp
    cases p with
    | nil => simp at hp
    | cons a as =>
      have has : as.length = k := by simp at hp; exact hp
      have hmain : ∀ a : ℕ, ∀ as : List ℕ, as.length = k →
          Acc (fun x y => x.length = k + 1 ∧ LexLt x y) (a :: as) := by
        intro a0
        refine Nat.strongRecOn a0 (fun a1 iha => ?_)
        intro as0 has0
        have hacc_as : Acc (fun x y => x.length = k ∧ LexLt x y) as0 := ih as0 has0
        induction hacc_as with
        | intro as1 _ ihas =>
          refine Acc.intro (a1 :: as1) (fun q hq => ?_)
          cases q with
          | nil => cases hq.2
          | cons b bs =>
            have hbs : bs.length = k := by simp at hq; exact hq.1
            cases hq.2 with
            | head hba => exact iha b hba bs hbs
            | tail hlt => exact ihas bs ⟨hbs, hlt⟩ hbs
      exact hmain a as has

theorem wf_msbLt : WellFounded MsbLt := by
  refine ⟨fun p => ?_⟩
  have hlen : ∀ n : ℕ, ∀ p : List ℕ, p.length = n → Acc MsbLt p := by
    intro n0
    refine Nat.strongRecOn n0 (fun n1 ihn => ?_)
    intro p0 hp0
    have hacc := acc_lexLt_len n1 p0 hp0
    induction hacc with
    | intro p1 _ ihp =>
      refine Acc.intro p1 (fun q hq => ?_)
      rcases hq with hlt | ⟨heq, hlex⟩
      · exact ihn q.length (by omega) q rfl
      · exact ihp q ⟨by omega, hlex⟩ (by omega)
  exact hlen p.length p rfl

theorem exists_append_singleton_of_length_eq_succ {α : Type} {xs : List α} {m : ℕ}
    (h : xs.length = m + 1) : ∃ ys a, xs = ys ++ [a] := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, a, rfl⟩
  · simp at h
  · exact ⟨ys, a, List.concat_eq_append⟩

theorem lexLt_reverse_of_top (p q : List ℕ) (hlen : p.length = q.length)
    (k : ℕ) (hk : pCoeff p k < pCoeff q k) (htop : ∀ j, k < j → pCoeff p j = pCoeff q j) :
    LexLt p.reverse q.reverse := by
  have haux : ∀ n : ℕ, ∀ p q : List ℕ, p.length = n → q.length = n →
      ∀ k, pCoeff p k < pCoeff q k → (∀ j, k < j → pCoeff p j = pCoeff q j) →
      LexLt p.reverse q.reverse := by
    intro n
    induction n with
    | zero =>
      intro p q hp hq k hk _
      have hp0 := List.eq_nil_of_length_eq_zero hp
      have hq0 := List.eq_nil_of_length_eq_zero hq
      subst hp0; subst hq0
      simp [pCoeff_nil] at hk
    | succ m ih =>
      intro p q hp hq k hk htop
      rcases exists_append_singleton_of_length_eq_succ hp with ⟨p', a, rfl⟩
      rcases exists_append_singleton_of_length_eq_succ hq with ⟨q', b, rfl⟩
      have hp' : p'.length = m := by simp at hp; exact hp
      have hq' : q'.length = m := by simp at hq; exact hq
      have hget_last : ∀ (xs : List ℕ) (x : ℕ), pCoeff (xs ++ [x]) xs.length = x := by
        intro xs x
        induction xs with
        | nil => rfl
        | cons _ t iht => exact iht
      have hget_lt : ∀ (xs : List ℕ) (x j : ℕ), j < xs.length →
          pCoeff (xs ++ [x]) j = pCoeff xs j := by
        intro xs x j hj
        induction xs generalizing j with
        | nil => simp at hj
        | cons _ t iht =>
          cases j with
          | zero => rfl
          | succ j' => exact iht j' (by simp at hj; omega)
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      by_cases hkm : k = m
      · subst hkm
        apply LexLt.head
        have ha : pCoeff (p' ++ [a]) k = a := by rw [← hp']; exact hget_last p' a
        have hb : pCoeff (q' ++ [b]) k = b := by rw [← hq']; exact hget_last q' b
        omega
      · have hkl : k < m := by
          by_contra hge
          have hge' : m + 1 ≤ k := by omega
          have h0 : pCoeff (q' ++ [b]) k = 0 := pCoeff_eq_zero_of_len_le _ k (by simp [hq']; omega)
          omega
        have hab : a = b := by
          have ha : pCoeff (p' ++ [a]) m = a := by rw [← hp']; exact hget_last p' a
          have hb : pCoeff (q' ++ [b]) m = b := by rw [← hq']; exact hget_last q' b
          have heq := htop m hkl
          omega
        subst hab
        apply LexLt.tail
        refine ih p' q' hp' hq' k ?_ ?_
        · rw [← hget_lt p' a k (by omega), ← hget_lt q' a k (by omega)]
          exact hk
        · intro j hj
          by_cases hjm : j < m
          · rw [← hget_lt p' a j (by omega), ← hget_lt q' a j (by omega)]
            exact htop j hj
          · rw [pCoeff_eq_zero_of_len_le p' j (by omega), pCoeff_eq_zero_of_len_le q' j (by omega)]
  exact haux p.length p q rfl hlen.symm k hk htop

theorem polyLt_to_msbLt {p q : List ℕ} (h : PolyLt p q) :
    MsbLt (trim p).reverse (trim q).reverse := by
  rcases h with ⟨k, hk, htop⟩
  rw [← pCoeff_trim p k, ← pCoeff_trim q k] at hk
  have htop' : ∀ j, k < j → pCoeff (trim p) j = pCoeff (trim q) j := by
    intro j hj; rw [pCoeff_trim, pCoeff_trim]; exact htop j hj
  by_cases hlt : (trim p).length < (trim q).length
  · exact Or.inl (by simpa [List.length_reverse] using hlt)
  · by_cases hgt : (trim q).length < (trim p).length
    · exfalso
      have hkl : k < (trim q).length := by
        by_contra hge
        have hq0 := pCoeff_eq_zero_of_len_le (trim q) k (by omega)
        omega
      have hpos : 0 < pCoeff (trim p) ((trim p).length - 1) :=
        trim_last_pos p (by intro h0; simp [h0] at hgt)
      have hq0 : pCoeff (trim q) ((trim p).length - 1) = 0 :=
        pCoeff_eq_zero_of_len_le (trim q) _ (by omega)
      have heq := htop' ((trim p).length - 1) (by omega)
      omega
    · have heq : (trim p).length = (trim q).length := by omega
      exact Or.inr ⟨by simpa [List.length_reverse] using heq,
        lexLt_reverse_of_top (trim p) (trim q) heq k hk htop'⟩

theorem wf_polyLt : WellFounded PolyLt :=
  Subrelation.wf (fun h => polyLt_to_msbLt h) (InvImage.wf (fun p => (trim p).reverse) wf_msbLt)


/-! ### Composite `pStep` and `evalTop` / `apply0d00` / `sNorm` / `sSD0` inequalities -/

theorem effDeg_pStep_145 (u : List ℕ) : effDeg (pStep 1 4 5 u) = effDeg u + 1 :=
  effDeg_pStep 1 (by omega) (by omega) u

theorem effDeg_pStep_144 (u : List ℕ) : effDeg (pStep 1 4 4 u) = effDeg u + 1 :=
  effDeg_pStep 1 (by omega) (by omega) u

theorem effDeg_pStep_244 (u : List ℕ) : effDeg (pStep 2 4 4 u) = effDeg u + 2 :=
  effDeg_pStep 2 (by omega) (by omega) u

theorem effDeg_pStep_2412 (u : List ℕ) : effDeg (pStep 2 4 12 u) = effDeg u + 2 :=
  effDeg_pStep 2 (by omega) (by omega) u

theorem effDeg_pStep_111 (u : List ℕ) : effDeg (pStep 1 1 1 u) = effDeg u + 1 :=
  effDeg_pStep 1 (by omega) (by omega) u

theorem effDeg_pStep_211 (u : List ℕ) : effDeg (pStep 2 1 1 u) = effDeg u + 2 :=
  effDeg_pStep 2 (by omega) (by omega) u

theorem effDeg_pStep_141 (u : List ℕ) : effDeg (pStep 1 4 1 u) = effDeg u + 1 :=
  effDeg_pStep 1 (by omega) (by omega) u

theorem pStep_eq_of_eq (d a b : ℕ) {u v : List ℕ} (h : PolyEq u v) :
    PolyEq (pStep d a b u) (pStep d a b v) := fun j => by
  simp only [pCoeff_pStep, h (j - d)]

theorem pCoeff_pStep_pStep (d1 a1 b1 d2 a2 b2 : ℕ) (u : List ℕ) (k : ℕ) :
    pCoeff (pStep d1 a1 b1 (pStep d2 a2 b2 u)) k =
      (if k < d1 + d2 then 0 else a1 * a2 * pCoeff u (k - (d1 + d2))) +
      (if k = d1 + d2 then a1 * b2 else 0) +
      (if k = d1 then b1 else 0) := by
  simp only [pCoeff_pStep]
  by_cases h1 : k < d1
  · have h12 : k < d1 + d2 := by omega
    have hne1 : k ≠ d1 := by omega
    have hne12 : k ≠ d1 + d2 := by omega
    simp [h1, h12, hne1, hne12]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k - d1 < d2
    · have h12 : k < d1 + d2 := by omega
      have hne12 : k ≠ d1 + d2 := by omega
      have hne2 : k - d1 ≠ d2 := by omega
      simp [h2, h12, hne12, hne2]
    · have h12 : ¬ (k < d1 + d2) := by omega
      have hsub : k - d1 - d2 = k - (d1 + d2) := by omega
      have heq : (k - d1 = d2) ↔ (k = d1 + d2) := by omega
      simp only [h2, h12, ↓reduceIte, hsub, heq]
      split_ifs <;> ring

theorem pStep_lt_pStep {d a1 b1 a2 b2 : ℕ} (hA : a1 ≤ a2) (hB : b1 < b2) (u : List ℕ) :
    PolyLt (pStep d a1 b1 u) (pStep d a2 b2 u) := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    refine ⟨d, ?_, ?_⟩
    · simp [pCoeff_pStep, hu0, hB]
    · intro j hj
      have hnd : ¬ (j < d) := by omega
      have hne : j ≠ d := by omega
      simp [pCoeff_pStep, hnd, hne, hu0]
  · by_cases heq : a1 = a2
    · subst heq
      refine ⟨d, ?_, ?_⟩
      · simp only [pCoeff_pStep, Nat.lt_irrefl, ↓reduceIte]; omega
      · intro j hj
        have hnd : ¬ (j < d) := by omega
        have hne : j ≠ d := by omega
        simp [pCoeff_pStep, hnd, hne]
    · refine ⟨pDeg u - 1 + d, ?_, ?_⟩
      · have hnd : ¬ (pDeg u - 1 + d < d) := by omega
        have hsub : pDeg u - 1 + d - d = pDeg u - 1 := by omega
        have hpos : 0 < pCoeff u (pDeg u - 1) := pCoeff_pDeg_pred_pos u (by omega)
        have hmul : a1 * pCoeff u (pDeg u - 1) < a2 * pCoeff u (pDeg u - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        simp only [pCoeff_pStep, hnd, ↓reduceIte, hsub]
        split_ifs <;> omega
      · intro j hj
        have hnd : ¬ (j < d) := by omega
        have hne : j ≠ d := by omega
        have hu0 := pCoeff_eq_zero_of_pDeg_le u (j - d) (by omega)
        simp [pCoeff_pStep, hnd, hne, hu0]

theorem pStep_le_pStep {d a1 b1 a2 b2 : ℕ} (hA : a1 ≤ a2) (hB : b1 ≤ b2) (u : List ℕ) :
    PolyLe (pStep d a1 b1 u) (pStep d a2 b2 u) := by
  by_cases hBl : b1 < b2
  · exact Or.inr (pStep_lt_pStep hA hBl u)
  · have hb : b1 = b2 := by omega
    subst hb
    by_cases hAl : a1 < a2
    · by_cases h0 : pDeg u = 0
      · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
        exact Or.inl (fun j => by simp [pCoeff_pStep, hu0])
      · refine Or.inr ⟨pDeg u - 1 + d, ?_, ?_⟩
        · have hnd : ¬ (pDeg u - 1 + d < d) := by omega
          have hsub : pDeg u - 1 + d - d = pDeg u - 1 := by omega
          have hpos : 0 < pCoeff u (pDeg u - 1) := pCoeff_pDeg_pred_pos u (by omega)
          have hmul : a1 * pCoeff u (pDeg u - 1) < a2 * pCoeff u (pDeg u - 1) :=
            Nat.mul_lt_mul_of_pos_right hAl hpos
          simp only [pCoeff_pStep, hnd, ↓reduceIte, hsub]
          split_ifs <;> omega
        · intro j hj
          have hnd : ¬ (j < d) := by omega
          have hne : j ≠ d := by omega
          have hu0 := pCoeff_eq_zero_of_pDeg_le u (j - d) (by omega)
          simp [pCoeff_pStep, hnd, hne, hu0]
    · have ha : a1 = a2 := by omega
      subst ha
      exact polyLe_refl _

theorem pAddNat_pStep_lt_pStep {d a1 b1 c A B : ℕ} (hd : 0 < d)
    (hA : a1 ≤ A) (hB : b1 < B) (u : List ℕ) :
    PolyLt (pAddNat (pStep d a1 b1 u) c) (pStep d A B u) := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    refine ⟨d, ?_, ?_⟩
    · have hd0 : d ≠ 0 := by omega
      simp [pCoeff_pAddNat, pCoeff_pStep, hu0, hd0, hB]
    · intro j hj
      have hnd : ¬ (j < d) := by omega
      have hne : j ≠ d := by omega
      have hj0 : j ≠ 0 := by omega
      simp [pCoeff_pAddNat, pCoeff_pStep, hnd, hne, hj0, hu0]
  · by_cases heq : a1 = A
    · subst heq
      refine ⟨d, ?_, ?_⟩
      · have hd0 : d ≠ 0 := by omega
        simp only [pCoeff_pAddNat, pCoeff_pStep, Nat.lt_irrefl, ↓reduceIte, hd0]; omega
      · intro j hj
        have hnd : ¬ (j < d) := by omega
        have hne : j ≠ d := by omega
        have hj0 : j ≠ 0 := by omega
        simp [pCoeff_pAddNat, pCoeff_pStep, hnd, hne, hj0]
    · refine ⟨pDeg u - 1 + d, ?_, ?_⟩
      · have hnd : ¬ (pDeg u - 1 + d < d) := by omega
        have hsub : pDeg u - 1 + d - d = pDeg u - 1 := by omega
        have h0' : pDeg u - 1 + d ≠ 0 := by omega
        have hpos : 0 < pCoeff u (pDeg u - 1) := pCoeff_pDeg_pred_pos u (by omega)
        have hmul : a1 * pCoeff u (pDeg u - 1) < A * pCoeff u (pDeg u - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        simp only [pCoeff_pAddNat, pCoeff_pStep, hnd, ↓reduceIte, hsub, h0']
        split_ifs <;> omega
      · intro j hj
        have hnd : ¬ (j < d) := by omega
        have hne : j ≠ d := by omega
        have hj0 : j ≠ 0 := by omega
        have hu0 := pCoeff_eq_zero_of_pDeg_le u (j - d) (by omega)
        simp [pCoeff_pAddNat, pCoeff_pStep, hnd, hne, hj0, hu0]

theorem pStep_pStep_lt_pStep {d1 a1 b1 d2 a2 b2 A B : ℕ} (hd2 : 0 < d2)
    (hA : a1 * a2 ≤ A) (hB : a1 * b2 < B) (u : List ℕ) :
    PolyLt (pStep d1 a1 b1 (pStep d2 a2 b2 u)) (pStep (d1 + d2) A B u) := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    refine ⟨d1 + d2, ?_, ?_⟩
    · rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have hne : d2 ≠ 0 := by omega
      simp [hu0, hne]; exact hB
    · intro j hj
      rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have hnd : ¬ (j < d1 + d2) := by omega
      have hne1 : j ≠ d1 := by omega
      have hne12 : j ≠ d1 + d2 := by omega
      simp [hnd, hne1, hne12, hu0]
  · by_cases heq : a1 * a2 = A
    · refine ⟨d1 + d2, ?_, ?_⟩
      · rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hne : d1 + d2 ≠ d1 := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, hne, heq]
        omega
      · intro j hj
        rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (j < d1 + d2) := by omega
        have hne1 : j ≠ d1 := by omega
        have hne12 : j ≠ d1 + d2 := by omega
        simp [hnd, hne1, hne12, heq]
    · refine ⟨pDeg u - 1 + (d1 + d2), ?_, ?_⟩
      · rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (pDeg u - 1 + (d1 + d2) < d1 + d2) := by omega
        have hsub : pDeg u - 1 + (d1 + d2) - (d1 + d2) = pDeg u - 1 := by omega
        have hne1 : pDeg u - 1 + (d1 + d2) ≠ d1 := by omega
        have hpos : 0 < pCoeff u (pDeg u - 1) := pCoeff_pDeg_pred_pos u (by omega)
        have hmul : a1 * a2 * pCoeff u (pDeg u - 1) < A * pCoeff u (pDeg u - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        simp only [hnd, ↓reduceIte, hsub, hne1]
        split_ifs <;> omega
      · intro j hj
        rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (j < d1 + d2) := by omega
        have hne1 : j ≠ d1 := by omega
        have hne12 : j ≠ d1 + d2 := by omega
        have hu0 := pCoeff_eq_zero_of_pDeg_le u (j - (d1 + d2)) (by omega)
        simp [hnd, hne1, hne12, hu0]

theorem pStep_pStep0_lt_pStep {d1 a1 b1 a2 b2 A B : ℕ}
    (hA : a1 * a2 ≤ A) (hB : a1 * b2 + b1 < B) (u : List ℕ) :
    PolyLt (pStep d1 a1 b1 (pStep 0 a2 b2 u)) (pStep d1 A B u) := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    refine ⟨d1, ?_, ?_⟩
    · rw [pCoeff_pStep_pStep, pCoeff_pStep]
      simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, hu0]
      omega
    · intro j hj
      rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have hnd : ¬ (j < d1) := by omega
      have hne1 : j ≠ d1 := by omega
      simp [hnd, hne1, hu0]
  · by_cases heq : a1 * a2 = A
    · refine ⟨d1, ?_, ?_⟩
      · rw [pCoeff_pStep_pStep, pCoeff_pStep]
        simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, heq]
        omega
      · intro j hj
        rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (j < d1) := by omega
        have hne1 : j ≠ d1 := by omega
        simp [hnd, hne1, heq]
    · refine ⟨pDeg u - 1 + d1, ?_, ?_⟩
      · rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (pDeg u - 1 + d1 < d1) := by omega
        have hsub : pDeg u - 1 + d1 - d1 = pDeg u - 1 := by omega
        have hpos : 0 < pCoeff u (pDeg u - 1) := pCoeff_pDeg_pred_pos u (by omega)
        have hmul : a1 * a2 * pCoeff u (pDeg u - 1) < A * pCoeff u (pDeg u - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        simp only [Nat.add_zero, hnd, ↓reduceIte, hsub]
        split_ifs <;> omega
      · intro j hj
        rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (j < d1) := by omega
        have hne1 : j ≠ d1 := by omega
        have hu0 := pCoeff_eq_zero_of_pDeg_le u (j - d1) (by omega)
        simp [hnd, hne1, hu0]

theorem pStep_lt_pStep_pStep {d1 a1 b1 d2 a2 b2 A B : ℕ} (hd2 : 0 < d2)
    (hA : A ≤ a1 * a2) (hB : B < a1 * b2) (u : List ℕ) :
    PolyLt (pStep (d1 + d2) A B u) (pStep d1 a1 b1 (pStep d2 a2 b2 u)) := by
  by_cases h0 : pDeg u = 0
  · have hu0 : ∀ j, pCoeff u j = 0 := fun j => pCoeff_eq_zero_of_pDeg_le u j (by omega)
    refine ⟨d1 + d2, ?_, ?_⟩
    · rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have hne : d2 ≠ 0 := by omega
      simp [hu0, hne]; exact hB
    · intro j hj
      rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have hnd : ¬ (j < d1 + d2) := by omega
      have hne1 : j ≠ d1 := by omega
      have hne12 : j ≠ d1 + d2 := by omega
      simp [hnd, hne1, hne12, hu0]
  · by_cases heq : A = a1 * a2
    · refine ⟨d1 + d2, ?_, ?_⟩
      · rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hne : d1 + d2 ≠ d1 := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, hne, heq]
        omega
      · intro j hj
        rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (j < d1 + d2) := by omega
        have hne1 : j ≠ d1 := by omega
        have hne12 : j ≠ d1 + d2 := by omega
        simp [hnd, hne1, hne12, heq]
    · refine ⟨pDeg u - 1 + (d1 + d2), ?_, ?_⟩
      · rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (pDeg u - 1 + (d1 + d2) < d1 + d2) := by omega
        have hsub : pDeg u - 1 + (d1 + d2) - (d1 + d2) = pDeg u - 1 := by omega
        have hne1 : pDeg u - 1 + (d1 + d2) ≠ d1 := by omega
        have hpos : 0 < pCoeff u (pDeg u - 1) := pCoeff_pDeg_pred_pos u (by omega)
        have hmul : A * pCoeff u (pDeg u - 1) < a1 * a2 * pCoeff u (pDeg u - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        simp only [hnd, ↓reduceIte, hsub, hne1]
        split_ifs <;> omega
      · intro j hj
        rw [pCoeff_pStep_pStep, pCoeff_pStep]
        have hnd : ¬ (j < d1 + d2) := by omega
        have hne1 : j ≠ d1 := by omega
        have hne12 : j ≠ d1 + d2 := by omega
        have hu0 := pCoeff_eq_zero_of_pDeg_le u (j - (d1 + d2)) (by omega)
        simp [hnd, hne1, hne12, hu0]

theorem pAddNat_pStep_le_pStep_pAddNat (d a b c : ℕ) (ha : 0 < a) (u : List ℕ) :
    PolyLe (pAddNat (pStep d a b u) c) (pStep d a b (pAddNat u c)) := by
  by_cases hc : c = 0
  · subst hc
    exact Or.inl (fun j => by simp [pCoeff_pAddNat, pCoeff_pStep])
  · cases d with
    | zero =>
      by_cases ha1 : a = 1
      · subst ha1
        exact Or.inl (fun j => by simp [pCoeff_pAddNat, pCoeff_pStep]; split_ifs <;> omega)
      · refine Or.inr ⟨0, ?_, ?_⟩
        · simp only [pCoeff_pAddNat, pCoeff_pStep, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
          have : 1 * c < a * c := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          rw [Nat.mul_add]; omega
        · intro j hj
          have hj0 : j ≠ 0 := by omega
          simp [pCoeff_pAddNat, pCoeff_pStep, hj0]
    | succ d' =>
      refine Or.inr ⟨d' + 1, ?_, ?_⟩
      · have hne : d' + 1 ≠ 0 := by omega
        simp only [pCoeff_pAddNat, pCoeff_pStep, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hne]
        rw [Nat.mul_add]
        have : 0 < a * c := Nat.mul_pos ha (by omega)
        omega
      · intro j hj
        have hnd : ¬ (j < d' + 1) := by omega
        have hne : j ≠ d' + 1 := by omega
        have hj0 : j ≠ 0 := by omega
        have hsub0 : j - (d' + 1) ≠ 0 := by omega
        simp [pCoeff_pAddNat, pCoeff_pStep, hnd, hne, hj0, hsub0]

theorem pStep_add1_ge_pAddNat (d a b : ℕ) (ha : 0 < a) (u : List ℕ) :
    PolyLe (pAddNat (pStep d a b u) 1) (pStep d a b (pAddNat u 1)) :=
  pAddNat_pStep_le_pStep_pAddNat d a b 1 ha u

def pow4 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 4 * pow4 n

theorem pow4_pos (n : ℕ) : 0 < pow4 n := by
  induction n with
  | zero => decide
  | succ k ih => simp [pow4]; omega

def shift2 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1 + 2, 4 * t.2.1, 4 * t.2.2 - 1)

def pairAB : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, 0 => (2, 4, 4)
  | 0, 1 => (0, 3, 3)
  | 0, o + 2 => (o + 1, pow4 (o + 1), 5 * pow4 o + 2)
  | 1, 0 => (0, 1, 1)
  | 1, o + 1 => (o + 1, pow4 (o + 1), 5 * pow4 o + 1)
  | 2, 0 => (1, 4, 4)
  | 2, 1 => (2, 12, 15)
  | 2, o + 2 => shift2 (pairAB 0 (o + 2))
  | 3, 0 => (2, 4, 7)
  | 3, o + 1 => shift2 (pairAB 1 (o + 1))
  | z + 4, o => shift2 (pairAB (z + 2) o)

theorem pairAB_add4 (z o : ℕ) : pairAB (z + 4) o = shift2 (pairAB (z + 2) o) := rfl

theorem pairAB_pos (z o : ℕ) : 0 < (pairAB z o).2.1 ∧ 0 < (pairAB z o).2.2 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    match z, o with
    | 0, 0 => simp [pairAB]
    | 0, 1 => simp [pairAB]
    | 0, o + 2 =>
      have h1 := pow4_pos (o + 1); have h2 := pow4_pos o
      simp only [pairAB]; omega
    | 1, 0 => simp [pairAB]
    | 1, o + 1 =>
      have h1 := pow4_pos (o + 1); have h2 := pow4_pos o
      simp only [pairAB]; omega
    | 2, 0 => simp [pairAB]
    | 2, 1 => simp [pairAB]
    | 2, o + 2 =>
      have h1 := pow4_pos (o + 1); have h2 := pow4_pos o
      simp only [pairAB, shift2]; omega
    | 3, 0 => simp [pairAB]
    | 3, o + 1 =>
      have h1 := pow4_pos (o + 1); have h2 := pow4_pos o
      simp only [pairAB, shift2]; omega
    | z + 4, o =>
      have h := ih (z + 2) (by omega)
      simp only [pairAB, shift2]; omega

theorem pairAB_succ2_deg (z o : ℕ) (hne : z ≠ 0 ∨ o ≠ 0) :
    (pairAB (z + 2) o).1 = (pairAB z o).1 + 2 := by
  match z, o with
  | 0, 0 => simp at hne
  | 0, 1 => rfl
  | 0, o + 2 => rfl
  | 1, 0 => rfl
  | 1, o + 1 => rfl
  | z + 2, o => rfl

def evalPair (z o : ℕ) (u : List ℕ) : List ℕ :=
  let t := pairAB z o
  pStep t.1 t.2.1 t.2.2 u

theorem effDeg_evalPair (z o : ℕ) (u : List ℕ) :
    effDeg (evalPair z o u) = effDeg u + (pairAB z o).1 := by
  have hp := pairAB_pos z o
  exact effDeg_pStep (pairAB z o).1 hp.1 hp.2 u

def evalTop : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (0, 0) :: (0, 0) :: Lt => pStep 1 4 5 (evalTop Lt)
  | (z, o) :: Lt => evalPair z o (evalTop Lt)

theorem evalTop_cons_10 (Lt : List (ℕ × ℕ)) :
    PolyEq (evalTop ((1, 0) :: Lt)) (pAddNat (evalTop Lt) 1) := by
  intro k
  simp only [evalTop, evalPair, pairAB, pCoeff_pStep, pCoeff_pAddNat, Nat.sub_zero]
  split_ifs <;> omega

theorem evalTop_cons_00_00 (Lt : List (ℕ × ℕ)) :
    evalTop ((0, 0) :: (0, 0) :: Lt) = pStep 1 4 5 (evalTop Lt) := rfl

theorem evalTop_cons_ne00 (z o : ℕ) (h : z ≠ 0 ∨ o ≠ 0) (Lt : List (ℕ × ℕ)) :
    evalTop ((z, o) :: Lt) = evalPair z o (evalTop Lt) := by
  cases z with
  | zero =>
    cases o with
    | zero => simp at h
    | succ o' => rfl
  | succ z' => rfl

theorem evalTop_cons_00_ne00 (z o : ℕ) (h : z ≠ 0 ∨ o ≠ 0) (Lt : List (ℕ × ℕ)) :
    evalTop ((0, 0) :: (z, o) :: Lt) = pStep 2 4 4 (evalTop ((z, o) :: Lt)) := by
  cases z with
  | zero =>
    cases o with
    | zero => simp at h
    | succ o' => rfl
  | succ z' => rfl

theorem evalTop_cons_00_le (Lt : List (ℕ × ℕ)) :
    PolyLe (evalTop ((0, 0) :: Lt)) (pStep 2 4 4 (evalTop Lt)) := by
  have haux : ∀ n : ℕ, ∀ Lt : List (ℕ × ℕ), Lt.length ≤ n →
      PolyLe (evalTop ((0, 0) :: Lt)) (pStep 2 4 4 (evalTop Lt)) := by
    intro n
    induction n with
    | zero =>
      intro Lt hlen
      have h0 : Lt = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; exact polyLe_refl _
    | succ m ih =>
      intro Lt hlen
      cases Lt with
      | nil => exact polyLe_refl _
      | cons p Lt2 =>
        rcases p with ⟨z, o⟩
        by_cases hz : z = 0 ∧ o = 0
        · rcases hz with ⟨rfl, rfl⟩
          rw [evalTop_cons_00_00]
          cases Lt2 with
          | nil =>
            exact Or.inr (polyLt_of_effDeg_lt (by
              simp [evalTop, evalPair, pairAB, effDeg_pStep]))
          | cons q Lt3 =>
            rcases q with ⟨z3, o3⟩
            by_cases hz3 : z3 = 0 ∧ o3 = 0
            · rcases hz3 with ⟨rfl, rfl⟩
              have hih : PolyLe (evalTop ((0, 0) :: Lt3)) (pStep 2 4 4 (evalTop Lt3)) :=
                ih Lt3 (by simp at hlen; omega)
              rw [evalTop_cons_00_00]
              have h1 : PolyLe (pStep 1 4 5 (evalTop ((0, 0) :: Lt3)))
                  (pStep 1 4 5 (pStep 2 4 4 (evalTop Lt3))) :=
                pStep_mono_le 1 4 5 hih
              have h2 : PolyLt (pStep 1 4 5 (pStep 2 4 4 (evalTop Lt3)))
                  (pStep 3 16 18 (evalTop Lt3)) :=
                pStep_pStep_lt_pStep (by omega) (by omega) (by omega) (evalTop Lt3)
              have h3 : PolyLt (pStep 3 16 18 (evalTop Lt3))
                  (pStep 2 4 4 (pStep 1 4 5 (evalTop Lt3))) := by
                have hc : 3 = 2 + 1 := rfl; rw [hc]
                exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) (evalTop Lt3)
              exact Or.inr (polyLt_of_le_of_lt h1 (polyLt_trans h2 h3))
            · have hne3 : z3 ≠ 0 ∨ o3 ≠ 0 := by omega
              rw [evalTop_cons_00_ne00 z3 o3 hne3 Lt3]
              refine Or.inr (polyLt_of_effDeg_lt ?_)
              simp only [effDeg_pStep_145, effDeg_pStep_244]
              omega
        · have hne : z ≠ 0 ∨ o ≠ 0 := by omega
          rw [evalTop_cons_00_ne00 z o hne Lt2]
          exact polyLe_refl _
  exact haux Lt.length Lt le_rfl

theorem effDeg_evalTop_cons_00_le (Lt : List (ℕ × ℕ)) :
    effDeg (evalTop ((0, 0) :: Lt)) ≤ effDeg (evalTop Lt) + 2 := by
  have h := effDeg_le_of_polyLe (evalTop_cons_00_le Lt)
  rw [effDeg_pStep_244] at h
  exact h

def apply0d00 (u : List ℕ) : ℕ → List ℕ
  | 0 => pStep 1 4 5 u
  | d + 1 => evalPair 0 (d + 1) (pStep 2 4 4 u)

theorem apply0d00_mono_le (d : ℕ) {u v : List ℕ} (h : PolyLe u v) :
    PolyLe (apply0d00 u d) (apply0d00 v d) := by
  cases d with
  | zero => exact pStep_mono_le 1 4 5 h
  | succ d' =>
    simp only [apply0d00, evalPair]
    exact pStep_mono_le _ _ _ (pStep_mono_le 2 4 4 h)

theorem apply0d00_mono_lt (d : ℕ) {u v : List ℕ} (h : PolyLt u v) :
    PolyLt (apply0d00 u d) (apply0d00 v d) := by
  cases d with
  | zero => exact pStep_mono_lt 1 (by omega) 5 h
  | succ d' =>
    simp only [apply0d00, evalPair]
    have hp := pairAB_pos 0 (d' + 1)
    exact pStep_mono_lt _ hp.1 _ (pStep_mono_lt 2 (by omega) 4 h)

theorem effDeg_apply0d00 (u : List ℕ) (d : ℕ) :
    effDeg (apply0d00 u d) = effDeg u + (if d = 0 then 1 else (pairAB 0 d).1 + 2) := by
  cases d with
  | zero => simp [apply0d00, effDeg_pStep_145]
  | succ d' =>
    simp only [apply0d00, effDeg_evalPair, effDeg_pStep_244, Nat.succ_ne_zero, ↓reduceIte]
    omega

theorem apply0d00_add1_ge (u : List ℕ) (d : ℕ) :
    PolyLe (pAddNat (apply0d00 u d) 1) (apply0d00 (pAddNat u 1) d) := by
  cases d with
  | zero => exact pStep_add1_ge_pAddNat 1 4 5 (by omega) u
  | succ d' =>
    simp only [apply0d00, evalPair]
    have hp := pairAB_pos 0 (d' + 1)
    exact polyLe_trans
      (pStep_add1_ge_pAddNat _ _ _ hp.1 _)
      (pStep_mono_le _ _ _ (pStep_add1_ge_pAddNat 2 4 4 (by omega) u))

theorem evalTop_cons_0d_00_le (d : ℕ) (Lt : List (ℕ × ℕ)) :
    PolyLe (evalTop ((0, d) :: (0, 0) :: Lt)) (apply0d00 (evalTop Lt) d) := by
  cases d with
  | zero => exact polyLe_refl _
  | succ d' =>
    rw [evalTop_cons_ne00 0 (d' + 1) (Or.inr (Nat.succ_ne_zero d'))]
    simp only [apply0d00, evalPair]
    exact pStep_mono_le _ _ _ (evalTop_cons_00_le Lt)

/-- Key `push0L` bound for non-`(0,0)` heads: `evalPair (z+1) o u ≤ 4ω * evalPair z o u`. -/
theorem evalPair_succZ_le_4w (z o : ℕ) (hne : z ≠ 0 ∨ o ≠ 0) (u : List ℕ) :
    PolyLe (evalPair (z + 1) o u) (pStep 1 4 0 (evalPair z o u)) := by
  have haux : ∀ z : ℕ, ∀ o : ℕ, (z ≠ 0 ∨ o ≠ 0) →
      (pairAB (z + 1) o).1 = (pairAB z o).1 + 1 ∧
      (pairAB (z + 1) o).2.1 ≤ 4 * (pairAB z o).2.1 ∧
      (pairAB (z + 1) o).2.2 ≤ 4 * (pairAB z o).2.2 ∧
      (2 ≤ z → (pairAB (z + 1) o).2.2 < 4 * (pairAB z o).2.2) := by
    intro z0
    induction z0 using Nat.strongRecOn with
    | ind z ih =>
      intro o hne
      match z, o with
      | 0, 0 => simp at hne
      | 0, 1 => simp [pairAB, pow4]
      | 0, o + 2 =>
        have h1 := pow4_pos o
        dsimp only [Nat.zero_add, pairAB, pow4]; exact ⟨by omega, by omega, by omega, by omega⟩
      | 1, 0 => simp [pairAB]
      | 1, 1 => simp [pairAB, pow4]
      | 1, o + 2 =>
        have h1 := pow4_pos (o + 1); have h2 := pow4_pos o
        dsimp only [Nat.zero_add, pairAB, shift2, pow4]; exact ⟨by omega, by omega, by omega, by omega⟩
      | 2, 0 => simp [pairAB]
      | 2, 1 => simp [pairAB, shift2, pow4]
      | 2, o + 2 =>
        have h1 := pow4_pos (o + 1); have h2 := pow4_pos o
        dsimp only [Nat.zero_add, pairAB, shift2, pow4]; exact ⟨by omega, by omega, by omega, by omega⟩
      | 3, 0 => simp [pairAB, shift2]
      | 3, 1 => simp [pairAB, shift2, pow4]
      | 3, o + 2 =>
        have h0 := pow4_pos o
        dsimp only [Nat.zero_add, pairAB, shift2, pow4]
        exact ⟨by omega, by omega, by omega, by omega⟩
      | z + 4, o =>
        have h := ih (z + 2) (by omega) o (Or.inl (by omega))
        have hlt := h.2.2.2 (by omega)
        have hp1 := pairAB_pos (z + 3) o
        have hp2 := pairAB_pos (z + 2) o
        have h1 : z + 2 + 1 = z + 3 := rfl
        have h2 : z + 4 + 1 = (z + 1) + 4 := rfl
        have h3 : (z + 1) + 2 = z + 3 := rfl
        rw [h1] at h hlt
        rw [h2, pairAB_add4 z o, pairAB_add4 (z + 1) o, h3]
        simp only [shift2]
        exact ⟨by omega, by omega, by omega, by omega⟩
  rcases haux z o hne with ⟨hd, ha, hb, _⟩
  have hstep : PolyEq (pStep 1 4 0 (evalPair z o u))
      (pStep ((pairAB z o).1 + 1) (4 * (pairAB z o).2.1) (4 * (pairAB z o).2.2) u) := by
    intro k
    simp only [evalPair]
    rw [pCoeff_pStep_pStep, pCoeff_pStep]
    have heq : 1 + (pairAB z o).1 = (pairAB z o).1 + 1 := by omega
    rw [heq]
    split_ifs <;> omega
  refine polyLe_trans ?_ (Or.inl (fun k => (hstep k).symm))
  simp only [evalPair, hd]
  exact pStep_le_pStep ha hb u

/-- `evalTop (push0L (push0L Lt)) + 1 < evalTop ((0, 0) :: Lt)` for all `Lt`. -/
theorem evalTop_push0L2_add1_lt_00 (Lt : List (ℕ × ℕ)) :
    PolyLt (pAddNat (evalTop (push0L (push0L Lt))) 1) (evalTop ((0, 0) :: Lt)) := by
  cases Lt with
  | nil =>
    apply polyLt_of_effDeg_lt
    simp [push0L, evalTop, evalPair, pairAB, effDeg_pAddNat, effDeg_pStep]
  | cons p Lt2 =>
    rcases p with ⟨z, o⟩
    by_cases hz : z = 0 ∧ o = 0
    · rcases hz with ⟨rfl, rfl⟩
      simp only [push0L, evalTop_cons_00_00]
      rw [evalTop_cons_ne00 2 0 (Or.inl (by omega))]
      simp only [evalPair, pairAB]
      exact pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) (evalTop Lt2)
    · have hne : z ≠ 0 ∨ o ≠ 0 := by omega
      simp only [push0L]
      rw [evalTop_cons_00_ne00 z o hne Lt2, evalTop_cons_ne00 (z + 2) o (Or.inl (by omega)),
        evalTop_cons_ne00 z o hne Lt2]
      have hsub : ∀ z0 o0 : ℕ, (z0 ≠ 0 ∨ o0 ≠ 0) →
          (pairAB (z0 + 2) o0).1 = (pairAB z0 o0).1 + 2 ∧
          (pairAB (z0 + 2) o0).2.1 = 4 * (pairAB z0 o0).2.1 ∧
          ((pairAB z0 o0).1 = 0 → (pairAB (z0 + 2) o0).2.2 < 4 * (pairAB z0 o0).2.2 + 4) ∧
          (0 < (pairAB z0 o0).1 → (pairAB (z0 + 2) o0).2.2 < 4 * (pairAB z0 o0).2.2) := by
        intro z0 o0 hne0
        match z0, o0 with
        | 0, 0 => simp at hne0
        | 0, 1 => simp [pairAB]
        | 0, o' + 2 =>
          have h1 := pow4_pos o'
          have h2 := pow4_pos (o' + 1)
          dsimp only [Nat.zero_add, pairAB, shift2, pow4]
          refine ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
        | 1, 0 => simp [pairAB]
        | 1, o' + 1 =>
          have h1 := pow4_pos o'
          have h2 := pow4_pos (o' + 1)
          dsimp only [Nat.zero_add, pairAB, shift2, pow4]
          refine ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
        | 2, 0 => simp [pairAB, shift2]
        | 2, 1 => simp [pairAB, shift2]
        | 2, o' + 2 =>
          have h1 := pow4_pos o'
          have h2 := pow4_pos (o' + 1)
          dsimp only [Nat.zero_add, pairAB, shift2, pow4]
          refine ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
        | 3, 0 => simp [pairAB, shift2]
        | 3, o' + 1 =>
          have h1 := pow4_pos o'
          have h2 := pow4_pos (o' + 1)
          dsimp only [Nat.zero_add, pairAB, shift2, pow4]
          refine ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
        | z' + 4, o' =>
          have hp := pairAB_pos (z' + 2) o'
          dsimp only [pairAB, shift2]
          refine ⟨by omega, by omega, fun _ => by omega, fun _ => by omega⟩
      rcases hsub z o hne with ⟨hd, ha, hb0, hbpos⟩
      simp only [evalPair]
      by_cases hd0 : (pairAB z o).1 = 0
      · have h1 : PolyLt (pAddNat (pStep 2 (pairAB (z + 2) o).2.1 (pairAB (z + 2) o).2.2 (evalTop Lt2)) 1)
            (pStep 2 (4 * (pairAB z o).2.1) (4 * (pairAB z o).2.2 + 4) (evalTop Lt2)) := by
          have := hb0 hd0
          rw [← ha]
          exact pAddNat_pStep_lt_pStep (by omega) (le_refl _) (by omega) (evalTop Lt2)
        have h2 : PolyEq (pStep 2 (4 * (pairAB z o).2.1) (4 * (pairAB z o).2.2 + 4) (evalTop Lt2))
            (pStep 2 4 4 (pStep 0 (pairAB z o).2.1 (pairAB z o).2.2 (evalTop Lt2))) := by
          intro k
          rw [pCoeff_pStep_pStep, pCoeff_pStep]
          simp only [Nat.add_zero]
          split_ifs <;> omega
        rw [hd, hd0]
        exact polyLt_of_lt_of_eq h1 h2
      · have hdpos : 0 < (pairAB z o).1 := by omega
        have hb' := hbpos hdpos
        have h1 : PolyLt (pAddNat (pStep (2 + (pairAB z o).1) (pairAB (z + 2) o).2.1
            (pairAB (z + 2) o).2.2 (evalTop Lt2)) 1)
            (pStep (2 + (pairAB z o).1) (4 * (pairAB z o).2.1) (4 * (pairAB z o).2.2) (evalTop Lt2)) :=
          pAddNat_pStep_lt_pStep (by omega) (by omega) hb' (evalTop Lt2)
        have h2 : PolyLe (pStep (2 + (pairAB z o).1) (4 * (pairAB z o).2.1)
            (4 * (pairAB z o).2.2) (evalTop Lt2))
            (pStep 2 4 4 (pStep (pairAB z o).1 (pairAB z o).2.1 (pairAB z o).2.2 (evalTop Lt2))) := by
          refine Or.inr ⟨2, ?_, ?_⟩
          · rw [pCoeff_pStep_pStep, pCoeff_pStep]
            have hlt2 : 2 < 2 + (pairAB z o).1 := by omega
            simp [hlt2]
          · intro j hj
            rw [pCoeff_pStep_pStep, pCoeff_pStep]
            have hne2 : j ≠ 2 := by omega
            simp [hne2]
        have hcomm : (pairAB z o).1 + 2 = 2 + (pairAB z o).1 := by omega
        rw [hd, hcomm]
        exact polyLt_of_lt_of_le h1 h2

/-- `evalTop ((0, o) :: peel1L o2 Lt2) + 1 < apply0d00 (evalTop ((0, o2) :: Lt2)) o`. -/
theorem evalTop_0o_peel1L_add1_lt (o o2 : ℕ) (Lt2 : List (ℕ × ℕ)) :
    PolyLt (pAddNat (evalTop ((0, o) :: peel1L o2 Lt2)) 1)
      (apply0d00 (evalTop ((0, o2) :: Lt2)) o) := by
  cases o2 with
  | zero =>
    simp only [peel1L]
    cases Lt2 with
    | nil =>
      apply polyLt_of_effDeg_lt
      simp only [push0L, effDeg_pAddNat, effDeg_apply0d00]
      cases o with
      | zero => simp [evalTop, evalPair, pairAB, effDeg_pStep]
      | succ o' =>
        rw [evalTop_cons_ne00 0 (o' + 1) (Or.inr (Nat.succ_ne_zero o')), effDeg_evalPair]
        cases o' with
        | zero => simp [evalTop, evalPair, pairAB, effDeg_pStep_244]; omega
        | succ o'' =>
          simp only [evalTop, evalPair, pairAB, effDeg_pStep_244, Nat.succ_ne_zero, ↓reduceIte]
          omega
    | cons p Lt3 =>
      rcases p with ⟨z, o3⟩
      by_cases hz : z = 0 ∧ o3 = 0
      · rcases hz with ⟨rfl, rfl⟩
        simp only [push0L, evalTop_cons_00_00]
        cases o with
        | zero =>
          rw [evalTop_cons_00_ne00 1 0 (Or.inl (by omega))]
          have h1 : PolyEq (evalTop ((1, 0) :: Lt3)) (pStep 0 1 1 (evalTop Lt3)) := polyEq_refl _
          have h2 : PolyLt (pAddNat (pStep 2 4 4 (pStep 0 1 1 (evalTop Lt3))) 1)
              (pStep 2 16 20 (evalTop Lt3)) := by
            have heq : PolyEq (pStep 2 4 4 (pStep 0 1 1 (evalTop Lt3)))
                (pStep 2 4 8 (evalTop Lt3)) := by
              intro k; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.add_zero]; split_ifs <;> omega
            exact polyLt_of_eq_of_lt (b := pAddNat (pStep 2 4 8 (evalTop Lt3)) 1)
              (fun k => by simp only [pCoeff_pAddNat, heq k])
              (pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) (evalTop Lt3))
          have h3 : PolyLe (pStep 2 16 20 (evalTop Lt3))
              (pStep 1 4 5 (pStep 1 4 5 (evalTop Lt3))) := by
            refine Or.inr ⟨1, ?_, ?_⟩
            · rw [pCoeff_pStep, pCoeff_pStep_pStep]; simp
            · intro j hj
              have hne1 : j ≠ 1 := by omega
              rw [pCoeff_pStep, pCoeff_pStep_pStep]; simp [hne1]
          exact polyLt_of_lt_of_le h2 h3
        | succ o' =>
          rw [evalTop_cons_ne00 0 (o' + 1) (Or.inr (Nat.succ_ne_zero o'))]
          apply polyLt_of_effDeg_lt
          simp only [effDeg_pAddNat, effDeg_evalPair, effDeg_apply0d00, Nat.succ_ne_zero,
            ↓reduceIte, effDeg_pStep_145]
          rw [evalTop_cons_ne00 1 0 (Or.inl (by omega)), effDeg_evalPair]
          simp only [pairAB]; omega
      · have hne : z ≠ 0 ∨ o3 ≠ 0 := by omega
        simp only [push0L]
        rw [evalTop_cons_00_ne00 z o3 hne Lt3]
        have hpush : PolyLe (evalTop ((z + 1, o3) :: Lt3))
            (pStep 1 4 0 (evalTop ((z, o3) :: Lt3))) := by
          rw [evalTop_cons_ne00 (z + 1) o3 (Or.inl (by omega)), evalTop_cons_ne00 z o3 hne]
          exact evalPair_succZ_le_4w z o3 hne (evalTop Lt3)
        cases o with
        | zero =>
          have h1 : PolyLe (evalTop ((0, 0) :: (z + 1, o3) :: Lt3))
              (pStep 2 4 4 (pStep 1 4 0 (evalTop ((z, o3) :: Lt3)))) :=
            polyLe_trans (evalTop_cons_00_le _) (pStep_mono_le 2 4 4 hpush)
          have h2 : PolyLe (pAddNat (evalTop ((0, 0) :: (z + 1, o3) :: Lt3)) 1)
              (pAddNat (pStep 2 4 4 (pStep 1 4 0 (evalTop ((z, o3) :: Lt3)))) 1) :=
            pAddNat_mono_le h1 1
          have h3 : PolyLt (pAddNat (pStep 2 4 4 (pStep 1 4 0 (evalTop ((z, o3) :: Lt3)))) 1)
              (pStep 1 4 5 (pStep 2 4 4 (evalTop ((z, o3) :: Lt3)))) := by
            refine ⟨3, ?_, ?_⟩
            · simp [pCoeff_pAddNat, pCoeff_pStep_pStep]
            · intro j hj
              have hne0 : j ≠ 0 := by omega
              have hne1 : j ≠ 1 := by omega
              have hne2 : j ≠ 2 := by omega
              have hne3 : j ≠ 3 := by omega
              simp [pCoeff_pAddNat, pCoeff_pStep_pStep, hne0, hne1, hne2, hne3]
          exact polyLt_of_le_of_lt h2 h3
        | succ o' =>
          rw [evalTop_cons_ne00 0 (o' + 1) (Or.inr (Nat.succ_ne_zero o'))]
          apply polyLt_of_effDeg_lt
          have hd_le := effDeg_le_of_polyLe hpush
          have hd_p1 : effDeg (pStep 1 4 0 (evalTop ((z, o3) :: Lt3))) ≤
              effDeg (evalTop ((z, o3) :: Lt3)) + 1 := by
            have hle : PolyLe (pStep 1 4 0 (evalTop ((z, o3) :: Lt3)))
                (pStep 1 4 1 (evalTop ((z, o3) :: Lt3))) := pStep_le_pStep (le_refl 4) (by omega) _
            have := effDeg_le_of_polyLe hle
            rw [effDeg_pStep_141] at this
            exact this
          simp only [effDeg_pAddNat, effDeg_evalPair, effDeg_apply0d00, Nat.succ_ne_zero,
            ↓reduceIte, effDeg_pStep_244]
          omega
  | succ k =>
    simp only [peel1L]
    cases k with
    | zero =>
      have h1 : PolyLe (pAddNat (evalTop ((0, o) :: (0, 0) :: Lt2)) 1)
          (apply0d00 (pAddNat (evalTop Lt2) 1) o) :=
        polyLe_trans (pAddNat_mono_le (evalTop_cons_0d_00_le o Lt2) 1)
          (apply0d00_add1_ge (evalTop Lt2) o)
      have h2 : PolyLt (pAddNat (evalTop Lt2) 1) (evalTop ((0, 1) :: Lt2)) := by
        rw [evalTop_cons_ne00 0 1 (Or.inr (by omega))]
        simp only [evalPair, pairAB]
        have heq : PolyEq (pAddNat (evalTop Lt2) 1) (pStep 0 1 1 (evalTop Lt2)) := by
          intro j; simp only [pCoeff_pAddNat, pCoeff_pStep, Nat.sub_zero, Nat.one_mul]; split_ifs <;> omega
        exact polyLt_of_eq_of_lt heq (pStep_lt_pStep (by omega) (by omega) (evalTop Lt2))
      exact polyLt_of_le_of_lt h1 (apply0d00_mono_lt o h2)
    | succ k' =>
      cases o with
      | zero =>
        rw [evalTop_cons_00_ne00 0 (k' + 1) (Or.inr (Nat.succ_ne_zero k')),
          evalTop_cons_ne00 0 (k' + 1) (Or.inr (Nat.succ_ne_zero k')),
          evalTop_cons_ne00 0 (k' + 2) (Or.inr (Nat.succ_ne_zero _))]
        simp only [apply0d00, evalPair]
        cases k' with
        | zero =>
          simp only [pairAB]
          have h1 : PolyEq (pStep 2 4 4 (pStep 0 3 3 (evalTop Lt2))) (pStep 2 12 16 (evalTop Lt2)) := by
            intro j; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.add_zero]; split_ifs <;> omega
          have h2 : PolyLt (pAddNat (pStep 2 12 16 (evalTop Lt2)) 1) (pStep 2 16 28 (evalTop Lt2)) :=
            pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) (evalTop Lt2)
          have h3 : PolyLe (pStep 2 16 28 (evalTop Lt2))
              (pStep 1 4 5 (pStep 1 4 7 (evalTop Lt2))) := by
            refine Or.inr ⟨1, ?_, ?_⟩
            · rw [pCoeff_pStep, pCoeff_pStep_pStep]; simp
            · intro j hj
              have hne1 : j ≠ 1 := by omega
              rw [pCoeff_pStep, pCoeff_pStep_pStep]; simp [hne1]
          exact polyLt_of_eq_of_lt (fun j => by simp only [pCoeff_pAddNat, h1 j])
            (polyLt_of_lt_of_le h2 h3)
        | succ k'' =>
          simp only [pairAB]
          have hp := pow4_pos k''
          have h1 : PolyLt (pAddNat (pStep 2 4 4 (pStep (k'' + 1) (pow4 (k'' + 1)) (5 * pow4 k'' + 2) (evalTop Lt2))) 1)
              (pStep (k'' + 3) (4 * pow4 (k'' + 1)) (4 * (5 * pow4 k'' + 2) + 1) (evalTop Lt2)) := by
            refine ⟨k'' + 3, ?_, ?_⟩
            · have hne0 : 2 + (k'' + 1) ≠ 0 := by omega
              have hne2 : 2 + (k'' + 1) ≠ 2 := by omega
              have heq : k'' + 3 = 2 + (k'' + 1) := by omega
              rw [heq]
              simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
              simp only [hne0, hne2, Nat.lt_irrefl, Nat.sub_self, ↓reduceIte]
              omega
            · intro j hj
              have hne0 : j ≠ 0 := by omega
              have hne2 : j ≠ 2 := by omega
              have hnd1 : ¬ (j < 2 + (k'' + 1)) := by omega
              have hnd2 : ¬ (j < k'' + 3) := by omega
              have hne3 : j ≠ 2 + (k'' + 1) := by omega
              have hne3' : j ≠ k'' + 3 := by omega
              have hsub : j - (2 + (k'' + 1)) = j - (k'' + 3) := by omega
              simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [ hne0, hne2, hnd1, hnd2,
                hne3, hne3', hsub, ↓reduceIte]
          have h2 : PolyLt (pStep (k'' + 3) (4 * pow4 (k'' + 1)) (4 * (5 * pow4 k'' + 2) + 1) (evalTop Lt2))
              (pStep 1 4 5 (pStep (k'' + 2) (pow4 (k'' + 2)) (5 * pow4 (k'' + 1) + 2) (evalTop Lt2))) := by
            have hc : k'' + 3 = 1 + (k'' + 2) := by omega
            rw [hc]
            exact pStep_lt_pStep_pStep (by omega) (by simp only [pow4]; omega)
              (by simp only [pow4]; omega) (evalTop Lt2)
          exact polyLt_trans h1 h2
      | succ o' =>
        rw [evalTop_cons_ne00 0 (o' + 1) (Or.inr (Nat.succ_ne_zero o')),
          evalTop_cons_ne00 0 (k' + 1) (Or.inr (Nat.succ_ne_zero k')),
          evalTop_cons_ne00 0 (k' + 2) (Or.inr (Nat.succ_ne_zero _))]
        apply polyLt_of_effDeg_lt
        simp only [effDeg_pAddNat, effDeg_evalPair, effDeg_apply0d00, Nat.succ_ne_zero, ↓reduceIte]
        cases k' with
        | zero => simp only [pairAB]; omega
        | succ k'' => simp only [pairAB]; omega

/-- `sNorm` / `sSD0` structural upper bound on `R` (`NoBigTrue R`), parameterized by `strict : Bool`. -/
def NoBigTrue : List (ℕ × Bool) → Prop
  | [] => True
  | (d, b) :: R => (b = true → d = 0) ∧ NoBigTrue R

theorem noBigTrue_normHeadR {R : List (ℕ × Bool)} (h : NoBigTrue R) : NoBigTrue (normHeadR R) := by
  rcases R with _ | ⟨⟨d, b⟩, _ | ⟨q, Rt⟩⟩
  · trivial
  · simp [normHeadR, NoBigTrue]
  · exact h

mutual
def sNorm (strict : Bool) : List (ℕ × Bool) → List ℕ → List ℕ
  | [], u => u
  | [(0, _)], u => if strict then u else pAddNat u 1
  | [(d + 1, _)], u => apply0d00 u (d + 1)
  | (0, true) :: p :: Rt, u => sNorm strict (p :: Rt) (pAddNat u 1)
  | (0, false) :: p :: Rt, u => sSD0 strict (p :: Rt) u
  | (d + 1, false) :: p :: Rt, u => sNorm strict (p :: Rt) (apply0d00 u (d + 1))
  | (d + 1, true) :: p :: Rt, u => sNorm strict (p :: Rt) (pStep 2 4 12 (apply0d00 u (d + 1)))

def sSD0 (strict : Bool) : List (ℕ × Bool) → List ℕ → List ℕ
  | [], u => if strict then u else pAddNat u 1
  | [(d, _)], u => apply0d00 u d
  | (d, false) :: p :: Rt, u => sNorm strict (p :: Rt) (apply0d00 u d)
  | (0, true) :: p :: Rt, u => sNorm strict (p :: Rt) (pStep 2 4 12 u)
  | (d + 1, true) :: p :: Rt, u => sNorm strict (p :: Rt) (pStep 2 4 12 (apply0d00 u (d + 1)))
end

theorem sNorm_succ_cons (strict : Bool) (d' : ℕ) (b : Bool) (q : ℕ × Bool) (Rt2 : List (ℕ × Bool)) (u : List ℕ) :
    sNorm strict ((d' + 1, b) :: q :: Rt2) u = sSD0 strict ((d' + 1, b) :: q :: Rt2) u := by
  cases b <;> rfl

theorem sNorm_normHeadR (strict : Bool) (R : List (ℕ × Bool)) (u : List ℕ) :
    sNorm strict (normHeadR R) u = sNorm strict R u := by
  rcases R with _ | ⟨⟨_ | d, _ | _⟩, _ | ⟨q, Rt⟩⟩ <;> rfl

theorem sNorm_sSD0_mono (strict : Bool) (R : List (ℕ × Bool)) :
    (∀ u v, PolyLe u v → PolyLe (sNorm strict R u) (sNorm strict R v)) ∧
    (∀ u v, PolyLt u v → PolyLt (sNorm strict R u) (sNorm strict R v)) ∧
    (∀ u v, PolyLe u v → PolyLe (sSD0 strict R u) (sSD0 strict R v)) ∧
    (∀ u v, PolyLt u v → PolyLt (sSD0 strict R u) (sSD0 strict R v)) := by
  induction R with
  | nil =>
    refine ⟨fun _ _ h => h, fun _ _ h => h, ?_, ?_⟩
    · intro u v h; cases strict <;> simp [sSD0]
      · exact pAddNat_mono_le h 1
      · exact h
    · intro u v h; cases strict <;> simp [sSD0]
      · exact pAddNat_mono_lt h 1
      · exact h
  | cons p Rt ih =>
    rcases ih with ⟨hNle, hNlt, hSle, hSlt⟩
    rcases p with ⟨d, b⟩
    have hSle' : ∀ u v, PolyLe u v → PolyLe (sSD0 strict ((d, b) :: Rt) u) (sSD0 strict ((d, b) :: Rt) v) := by
      intro u v h
      cases Rt with
      | nil => exact apply0d00_mono_le d h
      | cons q Rt2 =>
        cases b with
        | false => exact hNle _ _ (apply0d00_mono_le d h)
        | true =>
          cases d with
          | zero => exact hNle _ _ (pStep_mono_le 2 4 12 h)
          | succ d' => exact hNle _ _ (pStep_mono_le 2 4 12 (apply0d00_mono_le (d' + 1) h))
    have hSlt' : ∀ u v, PolyLt u v → PolyLt (sSD0 strict ((d, b) :: Rt) u) (sSD0 strict ((d, b) :: Rt) v) := by
      intro u v h
      cases Rt with
      | nil => exact apply0d00_mono_lt d h
      | cons q Rt2 =>
        cases b with
        | false => exact hNlt _ _ (apply0d00_mono_lt d h)
        | true =>
          cases d with
          | zero => exact hNlt _ _ (pStep_mono_lt 2 (by omega) 12 h)
          | succ d' => exact hNlt _ _ (pStep_mono_lt 2 (by omega) 12 (apply0d00_mono_lt (d' + 1) h))
    refine ⟨?_, ?_, hSle', hSlt'⟩
    · intro u v h
      cases Rt with
      | nil =>
        cases d with
        | zero =>
          cases strict <;> simp [sNorm]
          · exact pAddNat_mono_le h 1
          · exact h
        | succ d' => exact apply0d00_mono_le (d' + 1) h
      | cons q Rt2 =>
        cases d with
        | zero =>
          cases b with
          | false => exact hSle _ _ h
          | true => exact hNle _ _ (pAddNat_mono_le h 1)
        | succ d' => rw [sNorm_succ_cons, sNorm_succ_cons]; exact hSle' _ _ h
    · intro u v h
      cases Rt with
      | nil =>
        cases d with
        | zero =>
          cases strict <;> simp [sNorm]
          · exact pAddNat_mono_lt h 1
          · exact h
        | succ d' => exact apply0d00_mono_lt (d' + 1) h
      | cons q Rt2 =>
        cases d with
        | zero =>
          cases b with
          | false => exact hSlt _ _ h
          | true => exact hNlt _ _ (pAddNat_mono_lt h 1)
        | succ d' => rw [sNorm_succ_cons, sNorm_succ_cons]; exact hSlt' _ _ h

theorem sNorm_mono_le (strict : Bool) (R : List (ℕ × Bool)) {u v : List ℕ} (h : PolyLe u v) :
    PolyLe (sNorm strict R u) (sNorm strict R v) := (sNorm_sSD0_mono strict R).1 u v h

theorem sNorm_mono_lt (strict : Bool) (R : List (ℕ × Bool)) {u v : List ℕ} (h : PolyLt u v) :
    PolyLt (sNorm strict R u) (sNorm strict R v) := (sNorm_sSD0_mono strict R).2.1 u v h

theorem sSD0_mono_lt (strict : Bool) (R : List (ℕ × Bool)) {u v : List ℕ} (h : PolyLt u v) :
    PolyLt (sSD0 strict R u) (sSD0 strict R v) := (sNorm_sSD0_mono strict R).2.2.2 u v h

theorem sNorm_sSD0_false_le_true_add1 (R : List (ℕ × Bool)) :
    (∀ u, PolyLe (sNorm false R u) (sNorm true R (pAddNat u 1))) ∧
    (∀ u, PolyLe (sSD0 false R u) (sSD0 true R (pAddNat u 1))) := by
  induction R with
  | nil =>
    refine ⟨fun u => Or.inr (polyLt_pAddNat u (by omega)), fun u => polyLe_refl _⟩
  | cons p Rt ih =>
    rcases ih with ⟨ihN, ihS⟩
    rcases p with ⟨d, b⟩
    have hS : ∀ u, PolyLe (sSD0 false ((d, b) :: Rt) u) (sSD0 true ((d, b) :: Rt) (pAddNat u 1)) := by
      intro u
      cases Rt with
      | nil =>
        exact apply0d00_mono_le d (Or.inr (polyLt_pAddNat u (by omega)))
      | cons q Rt2 =>
        cases b with
        | false =>
          exact polyLe_trans (ihN (apply0d00 u d))
            (sNorm_mono_le true (q :: Rt2) (apply0d00_add1_ge u d))
        | true =>
          cases d with
          | zero =>
            exact polyLe_trans (ihN (pStep 2 4 12 u))
              (sNorm_mono_le true (q :: Rt2) (pStep_add1_ge_pAddNat 2 4 12 (by omega) u))
          | succ d' =>
            exact polyLe_trans (ihN (pStep 2 4 12 (apply0d00 u (d' + 1))))
              (sNorm_mono_le true (q :: Rt2)
                (polyLe_trans (pStep_add1_ge_pAddNat 2 4 12 (by omega) _)
                  (pStep_mono_le 2 4 12 (apply0d00_add1_ge u (d' + 1)))))
    refine ⟨?_, hS⟩
    intro u
    cases Rt with
    | nil =>
      cases d with
      | zero => exact polyLe_refl _
      | succ d' => exact apply0d00_mono_le (d' + 1) (Or.inr (polyLt_pAddNat u (by omega)))
    | cons q Rt2 =>
      cases d with
      | zero =>
        cases b with
        | false => exact ihS u
        | true => exact ihN (pAddNat u 1)
      | succ d' => rw [sNorm_succ_cons, sNorm_succ_cons]; exact hS u

theorem sNorm_false_le_true_add1 (R : List (ℕ × Bool)) (u : List ℕ) :
    PolyLe (sNorm false R u) (sNorm true R (pAddNat u 1)) :=
  (sNorm_sSD0_false_le_true_add1 R).1 u

theorem sSD0_false_le_true_add1 (R : List (ℕ × Bool)) (u : List ℕ) :
    PolyLe (sSD0 false R u) (sSD0 true R (pAddNat u 1)) :=
  (sNorm_sSD0_false_le_true_add1 R).2 u

theorem polyLt_self_pStep_1_1_3 (X : List ℕ) : PolyLt X (pStep 1 1 3 X) :=
  polyLt_of_effDeg_lt (by simp [effDeg_pStep])

theorem polyLt_add1_pStep_1_1_3 (X : List ℕ) : PolyLt (pAddNat X 1) (pStep 1 1 3 X) :=
  polyLt_of_effDeg_lt (by simp [effDeg_pAddNat, effDeg_pStep])

theorem sNorm_lt_sSD0_of_w1 (strict : Bool) :
    ∀ n : ℕ, ∀ R : List (ℕ × Bool), R.length ≤ n → NoBigTrue R →
      ∀ X Y : List ℕ, PolyLt (pStep 1 1 3 X) Y →
        PolyLt (sNorm strict R X) (sSD0 strict R Y) := by
  intro n
  induction n with
  | zero =>
    intro R hlen _ X Y hXY
    have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hR
    have hlt : PolyLt X Y := polyLt_trans (polyLt_self_pStep_1_1_3 X) hXY
    cases strict <;> simp only [sNorm, sSD0, Bool.false_eq_true, ↓reduceIte]
    · exact polyLt_trans hlt (polyLt_pAddNat Y (by omega))
    · exact hlt
  | succ m ih =>
    intro R hlen hR X Y hXY
    have hltXY : PolyLt X Y := polyLt_trans (polyLt_self_pStep_1_1_3 X) hXY
    cases R with
    | nil =>
      cases strict <;> simp only [sNorm, sSD0, Bool.false_eq_true, ↓reduceIte]
      · exact polyLt_trans hltXY (polyLt_pAddNat Y (by omega))
      · exact hltXY
    | cons p Rt =>
      rcases p with ⟨d, b⟩
      rcases hR with ⟨hdb, hRt⟩
      cases Rt with
      | nil =>
        cases d with
        | zero =>
          simp only [sNorm, sSD0, apply0d00]
          have hYlt : PolyLt Y (pStep 1 4 5 Y) := polyLt_of_effDeg_lt (by simp [effDeg_pStep])
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact polyLt_trans (polyLt_trans (polyLt_add1_pStep_1_1_3 X) hXY) hYlt
          · exact polyLt_trans hltXY hYlt
        | succ d' =>
          exact apply0d00_mono_lt (d' + 1) hltXY
      | cons q Rt2 =>
        cases d with
        | succ d' =>
          rw [sNorm_succ_cons]; exact sSD0_mono_lt strict ((d' + 1, b) :: q :: Rt2) hltXY
        | zero =>
          cases b with
          | true =>
            simp only [sNorm, sSD0]
            have h1 : PolyLt (pAddNat X 1) (pStep 2 4 12 Y) :=
              polyLt_trans (polyLt_trans (polyLt_add1_pStep_1_1_3 X) hXY)
                (polyLt_of_effDeg_lt (by simp [effDeg_pStep]))
            exact sNorm_mono_lt strict (q :: Rt2) h1
          | false =>
            rcases q with ⟨dq, bq⟩
            rcases hRt with ⟨hdq, hRt2⟩
            cases Rt2 with
            | nil =>
              cases dq with
              | zero =>
                change PolyLt (pStep 1 4 5 X) (if strict then pStep 1 4 5 Y else pAddNat (pStep 1 4 5 Y) 1)
                have h1 : PolyLt (pStep 1 4 5 X) (pStep 1 4 5 Y) :=
                  pStep_mono_lt 1 (by omega) 5 hltXY
                cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · exact polyLt_trans h1 (polyLt_pAddNat _ (by omega))
                · exact h1
              | succ dq' =>
                change PolyLt (apply0d00 X (dq' + 1)) (apply0d00 (pStep 1 4 5 Y) (dq' + 1))
                exact apply0d00_mono_lt (dq' + 1)
                  (polyLt_trans hltXY (polyLt_of_effDeg_lt (by simp [effDeg_pStep])))
            | cons r Rt3 =>
              cases dq with
              | succ dq' =>
                cases bq with
                | true => exact absurd (hdq rfl) (Nat.succ_ne_zero dq')
                | false =>
                  change PolyLt (sNorm strict (r :: Rt3) (apply0d00 X (dq' + 1)))
                    (sNorm strict (r :: Rt3) (apply0d00 (pStep 1 4 5 Y) (dq' + 1)))
                  exact sNorm_mono_lt strict (r :: Rt3)
                    (apply0d00_mono_lt (dq' + 1)
                      (polyLt_trans hltXY (polyLt_of_effDeg_lt (by simp [effDeg_pStep]))))
              | zero =>
                cases bq with
                | true =>
                  change PolyLt (sNorm strict (r :: Rt3) (pStep 2 4 12 X))
                    (sNorm strict (r :: Rt3) (pAddNat (pStep 1 4 5 Y) 1))
                  have hmul : PolyEq (pStep 2 4 12 X) (pStep 1 4 0 (pStep 1 1 3 X)) := by
                    intro k; rw [pCoeff_pStep, pCoeff_pStep_pStep]; simp only [Nat.reduceAdd]; split_ifs <;> omega
                  have h1 : PolyLt (pStep 2 4 12 X) (pStep 1 4 0 Y) :=
                    polyLt_of_eq_of_lt hmul (pStep_mono_lt 1 (by omega) 0 hXY)
                  have h2 : PolyLt (pStep 1 4 0 Y) (pAddNat (pStep 1 4 5 Y) 1) :=
                    polyLt_trans (pStep_lt_pStep (le_refl 4) (by omega) Y)
                      (polyLt_pAddNat _ (by omega))
                  exact sNorm_mono_lt strict (r :: Rt3) (polyLt_trans h1 h2)
                | false =>
                  change PolyLt (sNorm strict (r :: Rt3) (pStep 1 4 5 X))
                    (sSD0 strict (r :: Rt3) (pStep 1 4 5 Y))
                  have hsub : PolyLt (pStep 1 1 3 (pStep 1 4 5 X)) (pStep 1 4 5 Y) := by
                    have h1 : PolyLt (pStep 1 1 3 (pStep 1 4 5 X)) (pStep 2 4 12 X) :=
                      pStep_pStep_lt_pStep (by omega) (by omega) (by omega) X
                    have hmul : PolyEq (pStep 2 4 12 X) (pStep 1 4 0 (pStep 1 1 3 X)) := by
                      intro k; rw [pCoeff_pStep, pCoeff_pStep_pStep]; simp only [Nat.reduceAdd]; split_ifs <;> omega
                    have h2 : PolyLt (pStep 2 4 12 X) (pStep 1 4 0 Y) :=
                      polyLt_of_eq_of_lt hmul (pStep_mono_lt 1 (by omega) 0 hXY)
                    have h3 : PolyLt (pStep 1 4 0 Y) (pStep 1 4 5 Y) :=
                      pStep_lt_pStep (le_refl 4) (by omega) Y
                    exact polyLt_trans (polyLt_trans h1 h2) h3
                  exact ih (r :: Rt3) (by simp only [List.length_cons] at hlen ⊢; omega) hRt2 _ _ hsub

theorem sSD0_lt_sNorm_of_4w2 (strict : Bool) (R : List (ℕ × Bool)) (hR : NoBigTrue R)
    (X Y : List ℕ) (hXY : PolyLt (pStep 2 4 12 X) Y) :
    PolyLt (sSD0 strict R X) (sNorm strict R Y) := by
  have hXltY : PolyLt X Y := polyLt_trans (polyLt_of_effDeg_lt (by simp [effDeg_pStep])) hXY
  have h4wltY : PolyLt (pStep 1 4 5 X) Y :=
    polyLt_trans (polyLt_of_effDeg_lt (by simp [effDeg_pStep])) hXY
  cases R with
  | nil =>
    cases strict <;> simp only [sSD0, sNorm, Bool.false_eq_true, ↓reduceIte]
    · exact polyLt_trans (polyLt_of_effDeg_lt (by simp [effDeg_pAddNat, effDeg_pStep])) hXY
    · exact hXltY
  | cons p Rt =>
    rcases p with ⟨d, b⟩
    rcases hR with ⟨hdb, hRt⟩
    cases Rt with
    | nil =>
      cases d with
      | zero =>
        simp only [sSD0, sNorm, apply0d00]
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact polyLt_trans h4wltY (polyLt_pAddNat Y (by omega))
        · exact h4wltY
      | succ d' => exact apply0d00_mono_lt (d' + 1) hXltY
    | cons q Rt2 =>
      cases d with
      | succ d' => rw [sNorm_succ_cons]; exact sSD0_mono_lt strict ((d' + 1, b) :: q :: Rt2) hXltY
      | zero =>
        cases b with
        | true =>
          simp only [sSD0, sNorm]
          exact sNorm_mono_lt strict (q :: Rt2) (polyLt_trans hXY (polyLt_pAddNat Y (by omega)))
        | false =>
          simp only [sSD0, sNorm, apply0d00]
          have hw1 : PolyLt (pStep 1 1 3 (pStep 1 4 5 X)) Y :=
            polyLt_trans (pStep_pStep_lt_pStep (by omega) (by omega) (by omega) X) hXY
          exact sNorm_lt_sSD0_of_w1 strict (q :: Rt2).length (q :: Rt2) le_rfl hRt _ _ hw1

theorem pStep_2_4_12_pStep_1_4_5_lt_pStep_1_4_5_pStep_2_4_12 (x : List ℕ) :
    PolyLt (pStep 2 4 12 (pStep 1 4 5 x)) (pStep 1 4 5 (pStep 2 4 12 x)) := by
  have h1 : PolyLt (pStep 2 4 12 (pStep 1 4 5 x)) (pStep 3 16 21 x) :=
    pStep_pStep_lt_pStep (by omega) (by omega) (by omega) x
  have h2 : PolyLt (pStep 3 16 21 x) (pStep 1 4 5 (pStep 2 4 12 x)) := by
    have hc : 3 = 1 + 2 := rfl; rw [hc]
    exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) x
  exact polyLt_trans h1 h2

/-! ### Pairwise `evalTop` / `apply0d00` algebraic inequalities for `drainMAR` and `sweepMBL` -/

theorem effDeg_evalTop_push1L_le (L0 : List (ℕ × ℕ)) (hL0 : L0 ≠ []) :
    effDeg (evalTop (push1L L0)) ≤ effDeg (evalTop L0) + 1 := by
  cases L0 with
  | nil => exact absurd rfl hL0
  | cons p Lt =>
    rcases p with ⟨z, o⟩
    cases z with
    | zero =>
      cases o with
      | zero =>
        simp only [push1L]
        rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
        simp only [pairAB]
        cases Lt with
        | nil => simp [evalTop, evalPair, pairAB, effDeg_pStep]; omega
        | cons q Lt2 =>
          rcases q with ⟨z2, o2⟩
          by_cases hz : z2 = 0 ∧ o2 = 0
          · rcases hz with ⟨rfl, rfl⟩
            rw [evalTop_cons_00_00, effDeg_pStep_145]
            have hle2 : effDeg (evalTop ((0, 0) :: Lt2)) ≤ effDeg (evalTop Lt2) + 2 :=
              effDeg_evalTop_cons_00_le Lt2
            have : effDeg (evalTop ((0, 0) :: (0, 0) :: Lt2)) = effDeg (evalTop Lt2) + 1 := by
              rw [evalTop_cons_00_00, effDeg_pStep_145]
            omega
          · have hne : z2 ≠ 0 ∨ o2 ≠ 0 := by omega
            rw [evalTop_cons_00_ne00 z2 o2 hne Lt2, effDeg_pStep_244]
            omega
      | succ o' =>
        simp only [push1L]
        rw [evalTop_cons_ne00 0 (o' + 2) (Or.inr (by omega)),
          evalTop_cons_ne00 0 (o' + 1) (Or.inr (by omega)), effDeg_evalPair, effDeg_evalPair]
        cases o' with
        | zero => simp [pairAB]
        | succ o'' => simp [pairAB]; omega
    | succ z' =>
      simp only [push1L]
      rw [evalTop_cons_ne00 (z' + 1) o (Or.inl (by omega)), effDeg_evalPair]
      by_cases hz : z' = 0 ∧ o = 0
      · rcases hz with ⟨rfl, rfl⟩
        rw [evalTop_cons_00_00, effDeg_pStep_145]
        simp [pairAB]
      · have hne : z' ≠ 0 ∨ o ≠ 0 := by omega
        rw [evalTop_cons_00_ne00 z' o hne Lt, effDeg_pStep_244,
          evalTop_cons_ne00 z' o hne Lt, effDeg_evalPair]
        have hdeg : (pairAB (z' + 1) o).1 = (pairAB z' o).1 + 1 := by
          have haux : ∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → (pairAB (a + 1) b).1 = (pairAB a b).1 + 1 := by
            intro a0
            induction a0 using Nat.strongRecOn with
            | ind a iha =>
              intro b hab
              match a, b with
              | 0, 0 => simp at hab
              | 0, 1 => rfl
              | 0, b' + 2 => rfl
              | 1, 0 => rfl
              | 1, 1 => rfl
              | 1, b' + 2 => rfl
              | 2, 0 => rfl
              | 2, 1 => rfl
              | 2, b' + 2 => rfl
              | 3, 0 => rfl
              | 3, 1 => rfl
              | 3, b' + 2 => simp only [pairAB, shift2]
              | a' + 4, b' =>
                have h := iha (a' + 2) (by omega) b' (Or.inl (by omega))
                have hc : a' + 2 + 1 = a' + 3 := rfl
                have h2 : a' + 4 + 1 = (a' + 1) + 4 := rfl
                have h3 : (a' + 1) + 2 = a' + 3 := rfl
                rw [hc] at h
                rw [h2, pairAB_add4 a' b', pairAB_add4 (a' + 1) b', h3]
                simp only [shift2]; omega
          exact haux z' o hne
        omega

theorem evalTop_1k_add1_lt_0sk (k : ℕ) (Lt2 : List (ℕ × ℕ)) :
    PolyLt (pAddNat (evalTop ((1, k) :: Lt2)) 1) (evalTop ((0, k + 1) :: Lt2)) := by
  rw [evalTop_cons_ne00 1 k (Or.inl (by omega)), evalTop_cons_ne00 0 (k + 1) (Or.inr (by omega))]
  simp only [evalPair]
  cases k with
  | zero =>
    simp only [pairAB]
    have heq : PolyEq (pAddNat (pStep 0 1 1 (evalTop Lt2)) 1) (pStep 0 1 2 (evalTop Lt2)) := by
      intro j; simp only [pCoeff_pAddNat, pCoeff_pStep, Nat.sub_zero, Nat.one_mul]; split_ifs <;> omega
    exact polyLt_of_eq_of_lt heq (pStep_lt_pStep (by omega) (by omega) (evalTop Lt2))
  | succ k' =>
    cases k' with
    | zero =>
      simp only [pairAB]
      exact pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) (evalTop Lt2)
    | succ k'' =>
      simp only [pairAB]
      exact pAddNat_pStep_lt_pStep (by omega) (le_refl _) (by omega) (evalTop Lt2)

theorem apply0d00_add1_lt_evalPair_1 (o' : ℕ) (u : List ℕ) :
    PolyLt (pAddNat (apply0d00 u o') 1) (evalPair 1 (o' + 1) u) := by
  cases o' with
  | zero =>
    simp only [apply0d00, evalPair, pairAB, pow4]
    exact pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) u
  | succ k =>
    cases k with
    | zero =>
      simp only [apply0d00, evalPair, pairAB]
      have h1 : PolyLt (pAddNat (pStep 0 3 3 (pStep 2 4 4 u)) 1) (pStep 2 12 13 u) := by
        have heq : PolyEq (pAddNat (pStep 0 3 3 (pStep 2 4 4 u)) 1) (pAddNat (pStep 2 12 12 u) 4) := by
          intro j; simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.zero_add]; split_ifs <;> omega
        exact polyLt_of_eq_of_lt heq (pAddNat_pStep_lt_pStep (by omega) (le_refl 12) (by omega) u)
      have h2 : PolyLt (pStep 2 12 13 u) (pStep 2 (pow4 2) (5 * pow4 1 + 1) u) :=
        pStep_lt_pStep (by simp [pow4]) (by simp [pow4]) u
      exact polyLt_trans h1 h2
    | succ k' =>
      simp only [apply0d00, evalPair, pairAB]
      have hp := pow4_pos k'
      have hp1 := pow4_pos (k' + 1)
      have h1 : PolyLt (pAddNat (pStep (k' + 1) (pow4 (k' + 1)) (5 * pow4 k' + 2) (pStep 2 4 4 u)) 1)
          (pStep (k' + 3) (4 * pow4 (k' + 1)) (4 * pow4 (k' + 1) + 1) u) := by
        refine ⟨k' + 3, ?_, ?_⟩
        · have hne0 : (k' + 1) + 2 ≠ 0 := by omega
          have hne1 : (k' + 1) + 2 ≠ k' + 1 := by omega
          have heq : k' + 3 = (k' + 1) + 2 := by omega
          rw [heq]
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
          simp only [hne0, hne1, Nat.lt_irrefl, Nat.sub_self, ↓reduceIte]
          have hmul2 : pow4 (k' + 1) * 4 = 4 * pow4 (k' + 1) := Nat.mul_comm _ _
          rw [hmul2]
          omega
        · intro j hj
          have hne0 : j ≠ 0 := by omega
          have hne1 : j ≠ k' + 1 := by omega
          have hnd1 : ¬ (j < (k' + 1) + 2) := by omega
          have hne3 : j ≠ (k' + 1) + 2 := by omega
          have hsub : j - ((k' + 1) + 2) = j - (k' + 3) := by omega
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [hne0, hne1, hnd1,
            hne3, hsub, ↓reduceIte]
          ring
      have h2 : PolyLt (pStep (k' + 3) (4 * pow4 (k' + 1)) (4 * pow4 (k' + 1) + 1) u)
          (pStep (k' + 3) (pow4 (k' + 3)) (5 * pow4 (k' + 2) + 1) u) :=
        pStep_lt_pStep (by simp only [pow4]; omega) (by simp only [pow4]; omega) u
      exact polyLt_trans h1 h2

theorem pStep_2_4_12_cB1_lt_evalPair_2_1 (u : List ℕ) :
    PolyLt (pStep 2 4 12 u) (evalPair 2 1 u) := by
  simp only [evalPair, pairAB]
  exact pStep_lt_pStep (by omega) (by omega) u

theorem pStep_2_4_12_apply0d00_lt_evalPair_2 (o' : ℕ) (u : List ℕ) :
    PolyLt (pStep 2 4 12 (apply0d00 u o')) (evalPair 2 (o' + 2) u) := by
  cases o' with
  | zero =>
    simp only [apply0d00, evalPair, pairAB, shift2, pow4]
    exact pStep_pStep_lt_pStep (by omega) (by omega) (by omega) u
  | succ k =>
    cases k with
    | zero =>
      simp only [apply0d00, evalPair, pairAB, shift2, pow4]
      have h1 : PolyEq (pStep 0 3 3 (pStep 2 4 4 u)) (pAddNat (pStep 2 12 12 u) 3) := by
        intro j; simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have h2 : PolyLt (pStep 2 4 12 (pAddNat (pStep 2 12 12 u) 3)) (pStep 4 48 49 u) := by
        refine ⟨4, ?_, ?_⟩
        · simp [pCoeff_pStep, pCoeff_pAddNat]; omega
        · intro j hj
          have h2' : ¬ (j < 2) := by omega
          have h4' : ¬ (j < 4) := by omega
          have hne2 : j ≠ 2 := by omega
          have hne4 : j ≠ 4 := by omega
          have hne20 : j - 2 ≠ 0 := by omega
          have hnd22 : ¬ (j - 2 < 2) := by omega
          have hne22 : j - 2 ≠ 2 := by omega
          have hsub : j - 2 - 2 = j - 4 := by omega
          simp only [pCoeff_pStep, pCoeff_pAddNat, h2', h4', hne2, hne4, hne20, hnd22, hne22,
            hsub, ↓reduceIte]
          ring
      have h3 : PolyLt (pStep 4 48 49 u) (pStep 4 64 87 u) :=
        pStep_lt_pStep (by omega) (by omega) u
      exact polyLt_of_eq_of_lt (pStep_eq_of_eq 2 4 12 h1)
        (polyLt_trans h2 h3)
    | succ k' =>
      simp only [apply0d00, evalPair, pairAB, shift2]
      have hp := pow4_pos k'
      have hp1 := pow4_pos (k' + 1)
      have h1 : PolyLt (pStep (k' + 1) (pow4 (k' + 1)) (5 * pow4 k' + 2) (pStep 2 4 4 u))
          (pStep (k' + 3) (pow4 (k' + 2)) (pow4 (k' + 2) + 1) u) := by
        have hc : (k' + 1) + 2 = k' + 3 := by omega
        rw [← hc]
        exact pStep_pStep_lt_pStep (by omega) (by simp only [pow4]; omega)
          (by simp only [pow4]; omega) u
      have h2 : PolyLt (pStep 2 4 12 (pStep (k' + 3) (pow4 (k' + 2)) (pow4 (k' + 2) + 1) u))
          (pStep (k' + 5) (4 * pow4 (k' + 2)) (4 * (pow4 (k' + 2) + 1) + 1) u) := by
        have hc : 2 + (k' + 3) = k' + 5 := by omega
        rw [← hc]
        exact pStep_pStep_lt_pStep (by omega) (le_refl _) (by omega) u
      have h3 : PolyLt (pStep (k' + 5) (4 * pow4 (k' + 2)) (4 * (pow4 (k' + 2) + 1) + 1) u)
          (pStep (k' + 5) (4 * pow4 (k' + 3)) (4 * (5 * pow4 (k' + 2) + 2) - 1) u) :=
        pStep_lt_pStep (by simp only [pow4]; omega) (by simp only [pow4]; omega) u
      exact polyLt_trans (pStep_mono_lt 2 (by omega) 12 h1) (polyLt_trans h2 h3)

theorem pStep_1_4_5_apply0d00_add1_lt_4w_evalPair_0 (o' : ℕ) (u : List ℕ) :
    PolyLt (pAddNat (pStep 1 4 5 (apply0d00 u o')) 1) (pStep 1 4 4 (evalPair 0 (o' + 2) u)) := by
  cases o' with
  | zero =>
    simp only [apply0d00, evalPair, pairAB, pow4]
    refine ⟨2, ?_, ?_⟩
    · simp [pCoeff_pAddNat, pCoeff_pStep_pStep]
    · intro j hj
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      have hnd : ¬ (j < 2) := by omega
      simp [pCoeff_pAddNat, pCoeff_pStep_pStep, h0, h1, h2, hnd]
  | succ k =>
    cases k with
    | zero =>
      simp only [apply0d00, evalPair, pairAB, pow4]
      have h1 : PolyEq (pStep 0 3 3 (pStep 2 4 4 u)) (pAddNat (pStep 2 12 12 u) 3) := by
        intro j; simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
      have h2 : PolyLt (pAddNat (pStep 1 4 5 (pAddNat (pStep 2 12 12 u) 3)) 1) (pStep 3 48 49 u) := by
        refine ⟨3, ?_, ?_⟩
        · simp [pCoeff_pAddNat, pCoeff_pStep]; omega
        · intro j hj
          have h0 : j ≠ 0 := by omega
          have h1' : j ≠ 1 := by omega
          have h3 : j ≠ 3 := by omega
          have hnd1 : ¬ (j < 1) := by omega
          have hnd3 : ¬ (j < 3) := by omega
          have h10 : j - 1 ≠ 0 := by omega
          have hnd12 : ¬ (j - 1 < 2) := by omega
          have hne12 : j - 1 ≠ 2 := by omega
          have hsub : j - 1 - 2 = j - 3 := by omega
          simp only [pCoeff_pAddNat, pCoeff_pStep, h0, h1', h3, hnd1, hnd3, h10, hnd12, hne12,
            hsub, ↓reduceIte]
          ring
      have h3 : PolyLt (pStep 3 48 49 u) (pStep 1 4 4 (pStep 2 16 22 u)) := by
        have hc : 3 = 1 + 2 := rfl
        rw [hc]
        exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) u
      exact polyLt_of_eq_of_lt
        (fun j => by simp only [pCoeff_pAddNat, pStep_eq_of_eq 1 4 5 h1 j])
        (polyLt_trans h2 h3)
    | succ k' =>
      simp only [apply0d00, evalPair, pairAB]
      have hp := pow4_pos k'
      have hp1 := pow4_pos (k' + 1)
      have h1 : PolyLt (pStep (k' + 1) (pow4 (k' + 1)) (5 * pow4 k' + 2) (pStep 2 4 4 u))
          (pStep (k' + 3) (pow4 (k' + 2)) (pow4 (k' + 2) + 1) u) := by
        have hc : (k' + 1) + 2 = k' + 3 := by omega
        rw [← hc]
        exact pStep_pStep_lt_pStep (by omega) (by simp only [pow4]; omega)
          (by simp only [pow4]; omega) u
      have h2 : PolyLt (pAddNat (pStep 1 4 5 (pStep (k' + 3) (pow4 (k' + 2)) (pow4 (k' + 2) + 1) u)) 1)
          (pStep (k' + 4) (4 * pow4 (k' + 2)) (4 * (pow4 (k' + 2) + 1) + 1) u) := by
        refine ⟨k' + 4, ?_, ?_⟩
        · have h0 : 1 + (k' + 3) ≠ 0 := by omega
          have h1' : 1 + (k' + 3) ≠ 1 := by omega
          have heq : k' + 4 = 1 + (k' + 3) := by omega
          rw [heq]
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
          simp only [h0, h1', Nat.lt_irrefl, Nat.sub_self, ↓reduceIte]
          omega
        · intro j hj
          have h0 : j ≠ 0 := by omega
          have h1' : j ≠ 1 := by omega
          have hnd1 : ¬ (j < 1 + (k' + 3)) := by omega
          have hnd2 : ¬ (j < k' + 4) := by omega
          have hne1 : j ≠ 1 + (k' + 3) := by omega
          have hne2 : j ≠ k' + 4 := by omega
          have hsub : j - (1 + (k' + 3)) = j - (k' + 4) := by omega
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [ h0, h1', hnd1, hnd2,
            hne1, hne2, hsub, ↓reduceIte]
      have h3 : PolyLt (pStep (k' + 4) (4 * pow4 (k' + 2)) (4 * (pow4 (k' + 2) + 1) + 1) u)
          (pStep 1 4 4 (pStep (k' + 3) (pow4 (k' + 3)) (5 * pow4 (k' + 2) + 2) u)) := by
        have hc : k' + 4 = 1 + (k' + 3) := by omega
        rw [hc]
        exact pStep_lt_pStep_pStep (by omega) (by simp only [pow4]; omega)
          (by simp only [pow4]; omega) u
      exact polyLt_trans (pAddNat_mono_lt (pStep_mono_lt 1 (by omega) 5 h1) 1) (polyLt_trans h2 h3)

theorem pStep_1_4_5_apply0d00_lt_evalPair_2 (o' : ℕ) (u : List ℕ) :
    PolyLt (pStep 1 4 5 (apply0d00 u o')) (evalPair 2 (o' + 2) u) := by
  have h1 : PolyLt (pStep 1 4 5 (apply0d00 u o')) (pStep 2 4 12 (apply0d00 u o')) :=
    polyLt_of_effDeg_lt (by simp [effDeg_pStep])
  exact polyLt_trans h1 (pStep_2_4_12_apply0d00_lt_evalPair_2 o' u)

theorem pStep_2_1_1_push1L_add1_lt_evalPair_z3 (z3 o2 : ℕ) (Lt2 : List (ℕ × ℕ)) :
    PolyLt (pAddNat (pStep 2 1 1 (evalTop (push1L ((z3, o2) :: Lt2)))) 1)
      (evalPair (z3 + 3) o2 (evalTop Lt2)) := by
  cases z3 with
  | zero =>
    cases o2 with
    | zero =>
      simp only [push1L, evalTop_cons_ne00 0 1 (Or.inr (by omega)), evalPair, pairAB]
      have h1 : PolyEq (pStep 2 1 1 (pStep 0 3 3 (evalTop Lt2))) (pStep 2 3 4 (evalTop Lt2)) := by
        intro j; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.add_zero]; split_ifs <;> omega
      exact polyLt_of_eq_of_lt (b := pAddNat (pStep 2 3 4 (evalTop Lt2)) 1)
        (fun j => by simp only [pCoeff_pAddNat, h1 j])
        (pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) (evalTop Lt2))
    | succ o' =>
      simp only [push1L, evalTop_cons_ne00 0 (o' + 2) (Or.inr (by omega)), evalPair]
      cases o' with
      | zero =>
        simp only [pairAB, shift2, pow4]
        have h1 : PolyLt (pAddNat (pStep 2 1 1 (pStep 1 4 7 (evalTop Lt2))) 1)
            (pStep 3 4 8 (evalTop Lt2)) := by
          refine ⟨3, ?_, ?_⟩
          · simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp
          · intro j hj
            have h0 : j ≠ 0 := by omega
            have h2 : j ≠ 2 := by omega
            have h3 : j ≠ 3 := by omega
            have hnd : ¬ (j < 3) := by omega
            simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp [h0, h2, h3, hnd]
        exact polyLt_trans h1 (pStep_lt_pStep (by omega) (by omega) (evalTop Lt2))
      | succ o'' =>
        simp only [pairAB, shift2]
        have hp := pow4_pos o''
        have hp1 := pow4_pos (o'' + 1)
        have h1 : PolyLt (pAddNat (pStep 2 1 1 (pStep (o'' + 2) (pow4 (o'' + 2))
            (5 * pow4 (o'' + 1) + 2) (evalTop Lt2))) 1)
            (pStep (o'' + 4) (pow4 (o'' + 2)) (5 * pow4 (o'' + 1) + 3) (evalTop Lt2)) := by
          refine ⟨o'' + 4, ?_, ?_⟩
          · have h0 : 2 + (o'' + 2) ≠ 0 := by omega
            have h2 : 2 + (o'' + 2) ≠ 2 := by omega
            have heq : o'' + 4 = 2 + (o'' + 2) := by omega
            rw [heq]
            simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
            simp only [h0, h2, Nat.lt_irrefl, Nat.sub_self, Nat.one_mul, ↓reduceIte]
            omega
          · intro j hj
            have h0 : j ≠ 0 := by omega
            have h2 : j ≠ 2 := by omega
            have hnd1 : ¬ (j < 2 + (o'' + 2)) := by omega
            have hnd2 : ¬ (j < o'' + 4) := by omega
            have hne1 : j ≠ 2 + (o'' + 2) := by omega
            have hne2 : j ≠ o'' + 4 := by omega
            have hsub : j - (2 + (o'' + 2)) = j - (o'' + 4) := by omega
            simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [ h0, h2, hnd1, hnd2,
              hne1, hne2, hsub, ↓reduceIte]
            ring
        have h2 : PolyLt (pStep (o'' + 4) (pow4 (o'' + 2)) (5 * pow4 (o'' + 1) + 3) (evalTop Lt2))
            (pStep (o'' + 4) (4 * pow4 (o'' + 2)) (4 * (5 * pow4 (o'' + 1) + 1) - 1) (evalTop Lt2)) :=
          pStep_lt_pStep (by simp only [pow4]; omega) (by simp only [pow4]; omega) (evalTop Lt2)
        exact polyLt_trans h1 h2
  | succ z' =>
    simp only [push1L]
    by_cases hz : z' = 0 ∧ o2 = 0
    · rcases hz with ⟨rfl, rfl⟩
      rw [evalTop_cons_00_00]
      simp only [evalPair, pairAB, shift2]
      have h1 : PolyLt (pAddNat (pStep 2 1 1 (pStep 1 4 5 (evalTop Lt2))) 1)
          (pStep 3 4 6 (evalTop Lt2)) := by
        refine ⟨3, ?_, ?_⟩
        · simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp
        · intro j hj
          have h0 : j ≠ 0 := by omega
          have h2 : j ≠ 2 := by omega
          have h3 : j ≠ 3 := by omega
          have hnd : ¬ (j < 3) := by omega
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp [h0, h2, h3, hnd]
      exact polyLt_trans h1 (pStep_lt_pStep (by omega) (by omega) (evalTop Lt2))
    · have hne : z' ≠ 0 ∨ o2 ≠ 0 := by omega
      rw [evalTop_cons_00_ne00 z' o2 hne Lt2, evalTop_cons_ne00 z' o2 hne Lt2]
      have hsh : (pairAB (z' + 4) o2).1 = (pairAB z' o2).1 + 4 ∧
          4 * (pairAB z' o2).2.1 < (pairAB (z' + 4) o2).2.1 ∧
          4 * (pairAB z' o2).2.2 + 6 < (pairAB (z' + 4) o2).2.2 := by
        match z', o2 with
        | 0, 0 => simp at hne
        | 0, 1 => simp [pairAB, shift2]
        | 0, o'' + 2 =>
          have h0 := pow4_pos o''; have h1 := pow4_pos (o'' + 1)
          dsimp only [Nat.zero_add, pairAB, shift2]
          exact ⟨by omega, by omega, by omega⟩
        | 1, 0 => simp [pairAB, shift2]
        | 1, o'' + 1 =>
          have h0 := pow4_pos o''; have h1 := pow4_pos (o'' + 1)
          dsimp only [Nat.zero_add, pairAB, shift2]
          exact ⟨by omega, by omega, by omega⟩
        | z'' + 2, o'' =>
          have hp' := pairAB_pos (z'' + 2) o''
          dsimp only [pairAB, shift2]
          exact ⟨by omega, by omega, by omega⟩
      rcases hsh with ⟨hd, ha, hb⟩
      simp only [evalPair]
      have h1 : PolyLt (pStep 2 4 4 (pStep (pairAB z' o2).1 (pairAB z' o2).2.1 (pairAB z' o2).2.2 (evalTop Lt2)))
          (pStep ((pairAB z' o2).1 + 2) (4 * (pairAB z' o2).2.1) (4 * (pairAB z' o2).2.2 + 5) (evalTop Lt2)) := by
        cases hdz : (pairAB z' o2).1 with
        | zero =>
          exact pStep_pStep0_lt_pStep (le_refl _) (by omega) (evalTop Lt2)
        | succ d' =>
          have hc : 2 + (d' + 1) = d' + 1 + 2 := by omega
          rw [← hc]
          exact pStep_pStep_lt_pStep (by omega) (le_refl _) (by omega) (evalTop Lt2)
      have h2 : PolyLt (pAddNat (pStep 2 1 1 (pStep ((pairAB z' o2).1 + 2) (4 * (pairAB z' o2).2.1)
          (4 * (pairAB z' o2).2.2 + 5) (evalTop Lt2))) 1)
          (pStep ((pairAB z' o2).1 + 4) (4 * (pairAB z' o2).2.1) (4 * (pairAB z' o2).2.2 + 6) (evalTop Lt2)) := by
        refine ⟨(pairAB z' o2).1 + 4, ?_, ?_⟩
        · have h0 : 2 + ((pairAB z' o2).1 + 2) ≠ 0 := by omega
          have h2' : 2 + ((pairAB z' o2).1 + 2) ≠ 2 := by omega
          have heq : (pairAB z' o2).1 + 4 = 2 + ((pairAB z' o2).1 + 2) := by omega
          rw [heq]
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]
          simp only [h0, h2', Nat.lt_irrefl, Nat.sub_self, Nat.one_mul, ↓reduceIte]
          omega
        · intro j hj
          have h0 : j ≠ 0 := by omega
          have h2' : j ≠ 2 := by omega
          have hnd1 : ¬ (j < 2 + ((pairAB z' o2).1 + 2)) := by omega
          have hnd2 : ¬ (j < (pairAB z' o2).1 + 4) := by omega
          have hne1 : j ≠ 2 + ((pairAB z' o2).1 + 2) := by omega
          have hne2 : j ≠ (pairAB z' o2).1 + 4 := by omega
          have hsub : j - (2 + ((pairAB z' o2).1 + 2)) = j - ((pairAB z' o2).1 + 4) := by omega
          simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [ h0, h2', hnd1, hnd2,
            hne1, hne2, hsub, ↓reduceIte]
          ring
      have h3 : PolyLt (pStep ((pairAB z' o2).1 + 4) (4 * (pairAB z' o2).2.1)
          (4 * (pairAB z' o2).2.2 + 6) (evalTop Lt2))
          (pStep (pairAB (z' + 4) o2).1 (pairAB (z' + 4) o2).2.1 (pairAB (z' + 4) o2).2.2 (evalTop Lt2)) := by
        rw [hd]
        exact pStep_lt_pStep (by omega) (by omega) (evalTop Lt2)
      exact polyLt_trans (pAddNat_mono_lt (pStep_mono_lt 2 (by omega) 1 h1) 1) (polyLt_trans h2 h3)

theorem effDeg_push1L2_le_z3 (z3 o2 : ℕ) (Lt2 : List (ℕ × ℕ)) :
    effDeg (evalTop (push1L (push1L ((z3, o2) :: Lt2)))) + 1 ≤
      effDeg (evalPair (z3 + 3) o2 (evalTop Lt2)) := by
  rw [effDeg_evalPair]
  cases z3 with
  | zero =>
    simp only [push1L]
    rw [evalTop_cons_ne00 0 (o2 + 2) (Or.inr (by omega)), effDeg_evalPair]
    cases o2 with
    | zero => simp [pairAB]
    | succ o' =>
      cases o' with
      | zero => simp [pairAB, shift2]
      | succ o'' => simp only [pairAB, shift2]; omega
  | succ z' =>
    simp only [push1L]
    rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
    simp only [pairAB]
    by_cases hz : z' = 0 ∧ o2 = 0
    · rcases hz with ⟨rfl, rfl⟩
      have := effDeg_evalTop_cons_00_le Lt2
      simp only [pairAB, shift2]; omega
    · have hne : z' ≠ 0 ∨ o2 ≠ 0 := by omega
      rw [evalTop_cons_ne00 z' o2 hne Lt2, effDeg_evalPair]
      have h1 := pairAB_succ2_deg z' o2 hne
      simp only [shift2] at *
      omega

theorem pStep_2_4_12_pStep_1_4_5_apply0d00_lt_16w3_evalPair_0 (o2 : ℕ) (u : List ℕ) :
    PolyLt (pStep 2 4 12 (pStep 1 4 5 (apply0d00 u o2)))
      (pStep 1 4 4 (pStep 2 4 4 (evalPair 0 (o2 + 2) u))) := by
  have ha : PolyLt (pStep 1 4 5 (apply0d00 u o2)) (pStep 1 4 4 (evalPair 0 (o2 + 2) u)) :=
    polyLt_trans (polyLt_pAddNat _ (by omega)) (pStep_1_4_5_apply0d00_add1_lt_4w_evalPair_0 o2 u)
  have hshift : ∀ P Q : List ℕ, (∃ k, 1 ≤ k ∧ pCoeff P k < pCoeff Q k ∧ ∀ j, k < j → pCoeff P j = pCoeff Q j) →
      PolyLt (pStep 2 4 12 P) (pStep 2 4 0 Q) := by
    intro P Q ⟨k, hk1, hlt, htop⟩
    refine ⟨k + 2, ?_, ?_⟩
    · have hnd : ¬ (k + 2 < 2) := by omega
      have hne : k + 2 ≠ 2 := by omega
      have hsub : k + 2 - 2 = k := by omega
      rw [pCoeff_pStep, pCoeff_pStep]
      simp only [hnd, hne, ↓reduceIte, hsub]
      have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 4 by omega)
      omega
    · intro j hj
      have hnd : ¬ (j < 2) := by omega
      have hne : j ≠ 2 := by omega
      rw [pCoeff_pStep, pCoeff_pStep]
      simp only [hnd, hne, ↓reduceIte, htop (j - 2) (by omega)]
  have hha : ∃ k, 1 ≤ k ∧ pCoeff (pStep 1 4 5 (apply0d00 u o2)) k <
      pCoeff (pStep 1 4 4 (evalPair 0 (o2 + 2) u)) k ∧
      ∀ j, k < j → pCoeff (pStep 1 4 5 (apply0d00 u o2)) j =
        pCoeff (pStep 1 4 4 (evalPair 0 (o2 + 2) u)) j := by
    rcases ha with ⟨k, hlt, htop⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp [pCoeff_pStep] at hlt
    · exact ⟨k, by omega, hlt, htop⟩
  have hlt2 := hshift _ _ hha
  have hleR : PolyLe (pStep 2 4 0 (pStep 1 4 4 (evalPair 0 (o2 + 2) u)))
      (pStep 1 4 4 (pStep 2 4 4 (evalPair 0 (o2 + 2) u))) := by
    refine Or.inr ⟨1, ?_, ?_⟩
    · simp [pCoeff_pStep_pStep]
    · intro j hj
      have hne1 : j ≠ 1 := by omega
      by_cases hj2 : j = 2
      · subst hj2; simp [pCoeff_pStep_pStep]
      · by_cases hj3 : j = 3
        · subst hj3; simp [pCoeff_pStep_pStep]
        · have hnd : ¬ (j < 3) := by omega
          simp only [pCoeff_pStep_pStep, hne1, hj2, hj3, hnd, ↓reduceIte]
  exact polyLt_of_lt_of_le hlt2 hleR

theorem w1_16w2_apply0d00_lt_16w3_evalPair_0 (o2 : ℕ) (u : List ℕ) :
    PolyLt (pStep 1 1 3 (pStep 1 4 5 (pStep 1 4 5 (apply0d00 u o2))))
      (pStep 1 4 4 (pStep 2 4 4 (evalPair 0 (o2 + 2) u))) :=
  polyLt_trans (pStep_pStep_lt_pStep (by omega) (by omega) (by omega) _)
    (pStep_2_4_12_pStep_1_4_5_apply0d00_lt_16w3_evalPair_0 o2 u)

theorem evalTop_push1L2_add_lt_4w_evalPair_z1 (c z2 o2 : ℕ) (Lt2 : List (ℕ × ℕ)) :
    PolyLt (pAddNat (evalTop (push1L (push1L ((z2, o2) :: Lt2)))) c)
      (pStep 1 4 4 (evalPair (z2 + 1) o2 (evalTop Lt2))) := by
  cases z2 with
  | zero =>
    simp only [push1L]
    rw [evalTop_cons_ne00 0 (o2 + 2) (Or.inr (by omega))]
    simp only [evalPair]
    cases o2 with
    | zero =>
      simp only [pairAB, pow4]
      have h1 : PolyEq (pStep 1 4 4 (pStep 0 1 1 (evalTop Lt2))) (pStep 1 4 8 (evalTop Lt2)) := by
        intro j; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.add_zero]; split_ifs <;> omega
      exact polyLt_of_lt_of_eq (pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) _)
        (fun j => (h1 j).symm)
    | succ k =>
      cases k with
      | zero =>
        simp only [pairAB, pow4]
        have h1 : PolyLt (pAddNat (pStep 2 16 22 (evalTop Lt2)) c) (pStep 2 16 23 (evalTop Lt2)) :=
          pAddNat_pStep_lt_pStep (by omega) (le_refl 16) (by omega) _
        have h2 : PolyLt (pStep 2 16 23 (evalTop Lt2)) (pStep 1 4 4 (pStep 1 4 6 (evalTop Lt2))) := by
          have hc : 2 = 1 + 1 := rfl; rw [hc]
          exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) _
        exact polyLt_trans h1 h2
      | succ k' =>
        simp only [pairAB]
        have hp := pow4_pos (k' + 1)
        have h1 : PolyLt (pAddNat (pStep (k' + 3) (pow4 (k' + 3)) (5 * pow4 (k' + 2) + 2) (evalTop Lt2)) c)
            (pStep (k' + 3) (pow4 (k' + 3)) (5 * pow4 (k' + 2) + 3) (evalTop Lt2)) :=
          pAddNat_pStep_lt_pStep (by omega) (le_refl _) (by omega) _
        have h2 : PolyLt (pStep (k' + 3) (pow4 (k' + 3)) (5 * pow4 (k' + 2) + 3) (evalTop Lt2))
            (pStep 1 4 4 (pStep (k' + 2) (pow4 (k' + 2)) (5 * pow4 (k' + 1) + 1) (evalTop Lt2))) := by
          have hc : k' + 3 = 1 + (k' + 2) := by omega
          have hp2 : pow4 (k' + 2) = 4 * pow4 (k' + 1) := rfl
          have hp3 : pow4 (k' + 3) = 4 * pow4 (k' + 2) := rfl
          rw [hp3, hc]
          exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) _
        exact polyLt_trans h1 h2
  | succ z' =>
    simp only [push1L]
    rw [evalTop_cons_ne00 0 1 (Or.inr (by omega))]
    by_cases hz : z' = 0 ∧ o2 = 0
    · rcases hz with ⟨rfl, rfl⟩
      simp only [evalPair, pairAB]
      have h0 : PolyLe (pStep 0 3 3 (evalTop ((0, 0) :: Lt2)))
          (pStep 0 3 3 (pStep 2 4 4 (evalTop Lt2))) :=
        pStep_mono_le 0 3 3 (evalTop_cons_00_le Lt2)
      have h1 : PolyEq (pAddNat (pStep 0 3 3 (pStep 2 4 4 (evalTop Lt2))) c)
          (pAddNat (pStep 2 12 12 (evalTop Lt2)) (3 + c)) := by
        intro j; simp only [pCoeff_pAddNat]; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.zero_add]; split_ifs <;> omega
      have h2 : PolyLt (pAddNat (pStep 2 12 12 (evalTop Lt2)) (3 + c))
          (pStep 2 16 15 (evalTop Lt2)) :=
        pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) _
      have h3 : PolyLt (pStep 2 16 15 (evalTop Lt2))
          (pStep 1 4 4 (pStep 1 4 4 (evalTop Lt2))) := by
        have hc : 2 = 1 + 1 := rfl; rw [hc]
        exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) _
      exact polyLt_of_le_of_lt (pAddNat_mono_le h0 c)
        (polyLt_of_eq_of_lt h1 (polyLt_trans h2 h3))
    · have hne : z' ≠ 0 ∨ o2 ≠ 0 := by omega
      apply polyLt_of_effDeg_lt
      simp only [effDeg_pAddNat, effDeg_evalPair, effDeg_pStep_144, pairAB]
      rw [evalTop_cons_ne00 z' o2 hne Lt2, effDeg_evalPair]
      have hdeg := pairAB_succ2_deg z' o2 hne
      have hc : z' + 1 + 1 = z' + 2 := rfl
      rw [hc]
      omega

theorem effDeg_00_00_push1L2_lt_4w_00_z1 (z2 o2 : ℕ) (Lt3 : List (ℕ × ℕ)) :
    effDeg (evalTop ((0, 0) :: (0, 0) :: push1L (push1L ((z2, o2) :: Lt3)))) <
      effDeg (pStep 1 4 4 (evalTop ((0, 0) :: (z2 + 1, o2) :: Lt3))) := by
  rw [evalTop_cons_00_00, evalTop_cons_00_ne00 (z2 + 1) o2 (Or.inl (by omega)),
    evalTop_cons_ne00 (z2 + 1) o2 (Or.inl (by omega))]
  simp only [effDeg_pStep_145, effDeg_pStep_144, effDeg_pStep_244, effDeg_evalPair]
  cases z2 with
  | zero =>
    simp only [push1L]
    rw [evalTop_cons_ne00 0 (o2 + 2) (Or.inr (by omega)), effDeg_evalPair]
    cases o2 with
    | zero => simp [pairAB]
    | succ o' =>
      cases o' with
      | zero => simp [pairAB]
      | succ o'' => simp [pairAB]; omega
  | succ z' =>
    simp only [push1L]
    rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
    simp only [pairAB]
    by_cases hz : z' = 0 ∧ o2 = 0
    · rcases hz with ⟨rfl, rfl⟩
      have h1 := effDeg_evalTop_cons_00_le Lt3
      simp only [pairAB]; omega
    · have hne : z' ≠ 0 ∨ o2 ≠ 0 := by omega
      rw [evalTop_cons_ne00 z' o2 hne Lt3, effDeg_evalPair]
      have hdeg := pairAB_succ2_deg z' o2 hne
      have hc : z' + 1 + 1 = z' + 2 := rfl
      rw [hc]
      omega

theorem w1_00_00_push1L2_add1_lt_4w_00_z1 (z2 o2 : ℕ) (Lt3 : List (ℕ × ℕ)) :
    PolyLt (pStep 1 1 3 (pAddNat (evalTop ((0, 0) :: (0, 0) :: push1L (push1L ((z2, o2) :: Lt3)))) 1))
      (pStep 1 4 4 (evalTop ((0, 0) :: (z2 + 1, o2) :: Lt3))) := by
  rw [evalTop_cons_00_00, evalTop_cons_00_ne00 (z2 + 1) o2 (Or.inl (by omega)),
    evalTop_cons_ne00 (z2 + 1) o2 (Or.inl (by omega))]
  set X := evalTop (push1L (push1L ((z2, o2) :: Lt3)))
  set Y := evalPair (z2 + 1) o2 (evalTop Lt3)
  have h1 : PolyLt (pStep 1 1 3 (pAddNat (pStep 1 4 5 X) 1)) (pStep 2 4 12 X) := by
    refine ⟨2, ?_, ?_⟩
    · simp [pCoeff_pStep, pCoeff_pAddNat]
    · intro j hj
      have hnd1 : ¬ (j < 1) := by omega
      have hne1 : j ≠ 1 := by omega
      have hnd2 : ¬ (j < 2) := by omega
      have hne2 : j ≠ 2 := by omega
      have h10 : j - 1 ≠ 0 := by omega
      have hnd11 : ¬ (j - 1 < 1) := by omega
      have hne11 : j - 1 ≠ 1 := by omega
      have hsub : j - 1 - 1 = j - 2 := by omega
      simp only [pCoeff_pStep, pCoeff_pAddNat, hnd1, hne1, hnd2, hne2, h10, hnd11, hne11,
        hsub, ↓reduceIte]
      ring
  have hXY : PolyLt (pAddNat X 1) (pStep 1 4 4 Y) :=
    evalTop_push1L2_add_lt_4w_evalPair_z1 1 z2 o2 Lt3
  have hha : ∃ k, 1 ≤ k ∧ pCoeff X k < pCoeff (pStep 1 4 4 Y) k ∧
      ∀ j, k < j → pCoeff X j = pCoeff (pStep 1 4 4 Y) j := by
    rcases hXY with ⟨k, hlt, htop⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp [pCoeff_pAddNat, pCoeff_pStep] at hlt
    · refine ⟨k, by omega, ?_, ?_⟩
      · simpa [pCoeff_pAddNat, hk0] using hlt
      · intro j hj
        have hj0 : j ≠ 0 := by omega
        simpa [pCoeff_pAddNat, hj0] using htop j hj
  have h2 : PolyLt (pStep 2 4 12 X) (pStep 2 4 0 (pStep 1 4 4 Y)) := by
    rcases hha with ⟨k, hk1, hlt, htop⟩
    refine ⟨k + 2, ?_, ?_⟩
    · have hnd : ¬ (k + 2 < 2) := by omega
      have hne : k + 2 ≠ 2 := by omega
      have hsub : k + 2 - 2 = k := by omega
      rw [pCoeff_pStep, pCoeff_pStep]
      simp only [hnd, hne, ↓reduceIte, hsub]
      have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 4 by omega)
      omega
    · intro j hj
      have hnd : ¬ (j < 2) := by omega
      have hne : j ≠ 2 := by omega
      simp only [pCoeff_pStep, hnd, hne, ↓reduceIte, htop (j - 2) (by omega)]
  have h3 : PolyLe (pStep 2 4 0 (pStep 1 4 4 Y)) (pStep 1 4 4 (pStep 2 4 4 Y)) := by
    refine Or.inr ⟨1, ?_, ?_⟩
    · simp [pCoeff_pStep_pStep]
    · intro j hj
      have hne1 : j ≠ 1 := by omega
      by_cases hj2 : j = 2
      · subst hj2; simp [pCoeff_pStep_pStep]
      · by_cases hj3 : j = 3
        · subst hj3; simp [pCoeff_pStep_pStep]
        · have hnd : ¬ (j < 3) := by omega
          simp only [pCoeff_pStep_pStep, hne1, hj2, hj3, hnd, ↓reduceIte]
  exact polyLt_trans h1 (polyLt_of_lt_of_le h2 h3)


/-! ### `stepBox` helpers, 6-way `drainMAR`, 4-way `sweepMBL`, `c4b_acc`, and `stepBox_terminates` -/

theorem acc_of_none {s : MacroState} (h : stepBox s = none) : Acc StepBoxRel s :=
  Acc.intro s (fun _ hrel => by simp [StepBoxRel, h] at hrel)

theorem acc_of_step {s s' : MacroState} (h : stepBox s = some s') (hacc : Acc StepBoxRel s') :
    Acc StepBoxRel s :=
  Acc.intro s (fun s'' hrel => by
    rw [StepBoxRel, h] at hrel
    cases Option.some.inj hrel
    exact hacc)

theorem acc_of_stepBox_eq {s1 s2 : MacroState} (heq : stepBox s1 = stepBox s2)
    (hacc : Acc StepBoxRel s2) : Acc StepBoxRel s1 := by
  cases h : stepBox s2 with
  | none => exact acc_of_none (heq.trans h)
  | some s' =>
    exact acc_of_step (heq.trans h) (hacc.inv h)

theorem push10L_eq_cons_00 (L : List (ℕ × ℕ)) : push10L L = (0, 0) :: L := by
  cases L with
  | nil => rfl
  | cons p Lt => rcases p with ⟨z, o⟩; rfl

theorem push1LN_push0L (d : ℕ) (L : List (ℕ × ℕ)) :
    push1LN (d + 1) (push0L L) = (0, d) :: L := by
  induction d with
  | zero => exact push10L_eq_cons_00 L
  | succ k ih =>
    rw [push1LN_succ_eq (k + 1) (push0L L), ih]
    rfl

theorem push1LN_10 (d : ℕ) (Lt : List (ℕ × ℕ)) :
    push1LN (d + 1) ((1, 0) :: Lt) = (0, d) :: (0, 0) :: Lt :=
  push1LN_push0L d ((0, 0) :: Lt)

theorem normHeadR_normHeadR (R : List (ℕ × Bool)) : normHeadR (normHeadR R) = normHeadR R := by
  rcases R with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩ <;> rfl

theorem normHeadR_cons_cons (p q : ℕ × Bool) (R : List (ℕ × Bool)) :
    normHeadR (p :: q :: R) = p :: q :: R := rfl

theorem stepBox_mAR_normHeadR (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    stepBox (.mAR, L, normHeadR R) = stepBox (.mAR, L, R) := by
  rcases R with _ | ⟨⟨_ | _, _ | _⟩, _ | ⟨_, _⟩⟩ <;> rfl

theorem stepBox_mAR_zeroF_normHeadR (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    stepBox (.mAR, L, (0, false) :: normHeadR R) = stepBox (.mAR, L, (0, false) :: R) := by
  rcases R with _ | ⟨⟨_, _ | _⟩, _ | ⟨_, _⟩⟩ <;> rfl

theorem stepBox_mAR_zeroF_oneT_normHeadR (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    stepBox (.mAR, L, (0, false) :: (1, true) :: normHeadR R) =
      stepBox (.mAR, L, (0, false) :: (1, true) :: R) := by
  rcases R with _ | ⟨⟨_ | _, _ | _⟩, _ | ⟨_, _⟩⟩ <;> rfl

theorem acc_mAR_of_normHeadR {L : List (ℕ × ℕ)} {R : List (ℕ × Bool)}
    (h : Acc StepBoxRel (.mAR, L, R)) : Acc StepBoxRel (.mAR, L, normHeadR R) :=
  acc_of_stepBox_eq (stepBox_mAR_normHeadR L R) h

theorem acc_mAR_zeroF_of_normHeadR {L : List (ℕ × ℕ)} {R : List (ℕ × Bool)}
    (h : Acc StepBoxRel (.mAR, L, (0, false) :: R)) :
    Acc StepBoxRel (.mAR, L, (0, false) :: normHeadR R) :=
  acc_of_stepBox_eq (stepBox_mAR_zeroF_normHeadR L R) h

theorem acc_mAR_zeroF_oneT_of_normHeadR {L : List (ℕ × ℕ)} {R : List (ℕ × Bool)}
    (h : Acc StepBoxRel (.mAR, L, (0, false) :: (1, true) :: R)) :
    Acc StepBoxRel (.mAR, L, (0, false) :: (1, true) :: normHeadR R) :=
  acc_of_stepBox_eq (stepBox_mAR_zeroF_oneT_normHeadR L R) h

theorem stepBox_4step_macro (L0 : List (ℕ × ℕ)) (d : ℕ) (p4 : ℕ × Bool) (Rt4 : List (ℕ × Bool))
    (hacc : Acc StepBoxRel (.mAR, (0, 0) :: (1, 0) :: push1LN d L0, (0, false) :: normHeadR (p4 :: Rt4))) :
    Acc StepBoxRel (stepFromSD0 L0 d true ((0, true) :: p4 :: Rt4)) := by
  have hL : push0L (push1L (push10L (push1L (push1L (push0L (push1LN d L0)))))) =
      (1, 1) :: (0, 1) :: push1LN d L0 := by
    have h1 : push1L (push0L (push1LN d L0)) = (0, 0) :: push1LN d L0 := push10L_eq_cons_00 _
    rw [h1]
    simp only [push1L, push10L_eq_cons_00, push0L]
  have hR_ne : ∃ q Rq, normHeadR (p4 :: Rt4) = q :: Rq := by
    rcases Rt4 with _ | ⟨q, Rt4'⟩
    · exact ⟨(p4.1, false), [], rfl⟩
    · exact ⟨p4, q :: Rt4', rfl⟩
  rcases hR_ne with ⟨q, Rq, hR⟩
  have hnn : normHeadR (q :: Rq) = q :: Rq := by rw [← hR, normHeadR_normHeadR]
  simp only [stepFromSD0, hL, hR] at hacc ⊢
  refine acc_of_step (s' := (.mCR, (0, 0) :: (0, 1) :: push1LN d L0, (0, false) :: q :: Rq)) ?_ ?_
  · simp [stepBox, isExitState, stepMacro, peel1L, hnn]
  refine acc_of_step (s' := (.mBL, (0, 0) :: (0, 1) :: push1LN d L0, (0, false) :: q :: Rq)) ?_ ?_
  · simp [stepBox, isExitState, stepMacro, normHeadR]
  refine acc_of_step (s' := (.mAR, (0, 0) :: push1LN d L0, (0, true) :: (0, false) :: q :: Rq)) ?_ ?_
  · simp [stepBox, isExitState, stepMacro, peel1L, push100R]
  refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: push1LN d L0, (0, false) :: q :: Rq)) ?_ hacc
  simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00, normHeadR]

theorem stepBox_mBL_1_0_step {Lt : List (ℕ × ℕ)} (hLt : Lt ≠ []) (R : List (ℕ × Bool))
    (hacc : Acc StepBoxRel (.mBL, push0L Lt, (0, false) :: normHeadR R)) :
    Acc StepBoxRel (.mBL, (1, 0) :: Lt, R) := by
  cases Lt with
  | nil => exact absurd rfl hLt
  | cons p Lt2 =>
    rcases p with ⟨z, o⟩
    refine acc_of_step (s' := (.mCR, (z + 1, o) :: Lt2, (0, false) :: normHeadR R)) ?_ ?_
    · simp [stepBox, isExitState, stepMacro, peel1L, push0L]
    refine acc_of_step (s' := (.mBL, (z + 1, o) :: Lt2, normHeadR ((0, false) :: normHeadR R))) ?_ ?_
    · simp [stepBox, isExitState, stepMacro]
    cases R with
    | nil => exact hacc
    | cons q Rt =>
      have hne : ∃ q' Rt', normHeadR (q :: Rt) = q' :: Rt' := by
        rcases Rt with _ | ⟨r, Rt'⟩
        · exact ⟨(q.1, false), [], rfl⟩
        · exact ⟨q, r :: Rt', rfl⟩
      rcases hne with ⟨q', Rt', hq'⟩
      rw [hq'] at hacc ⊢
      exact hacc

theorem stepBox_mBL_1_succ_step (o : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool))
    (hacc : Acc StepBoxRel (.mBL, (0, o) :: Lt, (0, false) :: normHeadR R)) :
    Acc StepBoxRel (.mBL, (1, o + 1) :: Lt, R) := by
  refine acc_of_step (s' := (.mCR, (0, o) :: Lt, (0, false) :: normHeadR R)) ?_ ?_
  · simp [stepBox, isExitState, stepMacro, peel1L]
  refine acc_of_step (s' := (.mBL, (0, o) :: Lt, normHeadR ((0, false) :: normHeadR R))) ?_ ?_
  · simp [stepBox, isExitState, stepMacro]
  cases R with
  | nil => exact hacc
  | cons q Rt =>
    have hne : ∃ q' Rt', normHeadR (q :: Rt) = q' :: Rt' := by
      rcases Rt with _ | ⟨r, Rt'⟩
      · exact ⟨(q.1, false), [], rfl⟩
      · exact ⟨q, r :: Rt', rfl⟩
    rcases hne with ⟨q', Rt', hq'⟩
    rw [hq'] at hacc ⊢
    exact hacc

/-! ### 6-way structural `drainMAR` induction on `R` (`NoBigTrue R`) -/

def DrainInv (B : List ℕ) (R : List (ℕ × Bool)) : Prop :=
  (∀ Lt, PolyLt (sNorm false R (evalTop Lt)) B → Acc StepBoxRel (.mAR, (0, 0) :: Lt, R)) ∧
  (∀ Lt, PolyLt (sSD0 false R (evalTop Lt)) B → Acc StepBoxRel (.mAR, (0, 0) :: Lt, (0, false) :: R)) ∧
  (∀ Lt v, effDeg (evalTop Lt) + 2 ≤ effDeg v → PolyLt (sNorm false R v) B →
    Acc StepBoxRel (.mAR, (0, 0) :: Lt, (0, false) :: R)) ∧
  (∀ L0 v, L0 ≠ [] → effDeg (evalTop L0) + 2 ≤ effDeg v → PolyLt (sNorm false R v) B →
    Acc StepBoxRel (stepFromSD0 L0 0 true R)) ∧
  (R ≠ [] → ∀ L0 v, effDeg (evalTop L0) + 2 ≤ effDeg v → PolyLt (sSD0 false R v) B →
    Acc StepBoxRel (.mAR, L0, (0, false) :: (1, true) :: R)) ∧
  (R ≠ [] → ∀ L0 v, effDeg (evalTop L0) + 2 ≤ effDeg v → PolyLt (sNorm false R (pStep 1 4 5 v)) B →
    Acc StepBoxRel (.mAR, (0, 0) :: L0, (0, false) :: (1, true) :: R))

theorem drainMAR_6way (B : List ℕ)
    (hC4b : ∀ Lt', PolyLt (evalTop Lt') B → Acc StepBoxRel (.mAR, (0, 0) :: Lt', [])) :
    ∀ n : ℕ, ∀ R : List (ℕ × Bool), R.length ≤ n → NoBigTrue R → DrainInv B R := by
  intro n
  induction n with
  | zero =>
    intro R hlen _
    have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Lt h; exact hC4b Lt h
    · intro Lt h
      refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: Lt, [])) (by
        simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
      exact hC4b ((1, 0) :: Lt) (polyLt_of_eq_of_lt (evalTop_cons_10 Lt) h)
    · intro Lt v hdeg hv
      refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: Lt, [])) (by
        simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
      have hlt : PolyLt (evalTop ((1, 0) :: Lt)) v := by
        refine polyLt_of_eq_of_lt (evalTop_cons_10 Lt) (polyLt_of_effDeg_lt ?_)
        rw [effDeg_pAddNat]; omega
      exact hC4b ((1, 0) :: Lt) (polyLt_trans hlt hv)
    · intro L0 v hL0 hdeg hv
      simp only [stepFromSD0, push1LN, push10L_eq_cons_00]
      have h1 := effDeg_evalTop_push1L_le L0 hL0
      have hlt : PolyLt (evalTop (push1L L0)) v := polyLt_of_effDeg_lt (by omega)
      exact hC4b (push1L L0) (polyLt_trans hlt hv)
    · intro hne; exact absurd rfl hne
    · intro hne; exact absurd rfl hne
  | succ m ih =>
    intro R hlen hR
    cases R with
    | nil =>
      exact ih [] (by simp) trivial
    | cons p Rt =>
      rcases p with ⟨d, b⟩
      rcases hR with ⟨hdb, hRt⟩
      have hIH_Rt : DrainInv B Rt := ih Rt (by simp at hlen; omega) hRt
      -- 1. Prove IH_U2
      have hU2 : ∀ L0 v, effDeg (evalTop L0) + 2 ≤ effDeg v →
          PolyLt (sNorm false ((d, b) :: Rt) (pStep 1 4 5 v)) B →
          Acc StepBoxRel (.mAR, (0, 0) :: L0, (0, false) :: (1, true) :: (d, b) :: Rt) := by
        intro L0 v hdeg hv
        have hstep1 : stepBox (.mAR, (0, 0) :: L0, (0, false) :: (1, true) :: (d, b) :: Rt) =
            some (stepFromSD0 ((1, 0) :: L0) 1 true ((d, b) :: Rt)) := by
          simp [stepBox, isExitState, stepMacro, push0L]
        refine acc_of_step hstep1 ?_
        have hL1 : push1LN 1 ((1, 0) :: L0) = (0, 0) :: (0, 0) :: L0 := push1LN_10 0 L0
        cases Rt with
        | nil =>
          cases d with
          | zero =>
            simp only [stepFromSD0, hL1]
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: (0, 0) :: (0, 0) :: L0, [])) (by
              simp [stepBox, isExitState, stepMacro, push0L, push1LN, push1L, push10L_eq_cons_00]) ?_
            have hlt : PolyLt (evalTop ((0, 1) :: (0, 0) :: (0, 0) :: L0))
                (sNorm false [(0, b)] (pStep 1 4 5 v)) := by
              apply polyLt_of_effDeg_lt
              rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair, evalTop_cons_00_00]
              simp only [pairAB, sNorm, Bool.false_eq_true, ↓reduceIte, effDeg_pAddNat, effDeg_pStep_145]
              omega
            exact hC4b _ (polyLt_trans hlt hv)
          | succ d' =>
            simp only [stepFromSD0, hL1, normHeadR]
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: (0, 0) :: (0, 0) :: L0, [(d', false)])) (by
              simp [stepBox, isExitState, stepMacro, push0L, push1LN, push1L, push10L_eq_cons_00, normHeadR]) ?_
            cases d' with
            | succ d'' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
            | zero =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: (0, 0) :: L0, [])) (by
                simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
              have hlt : PolyLt (evalTop ((1, 0) :: (0, 1) :: (0, 0) :: (0, 0) :: L0))
                  (sNorm false [(1, b)] (pStep 1 4 5 v)) := by
                refine polyLt_of_eq_of_lt (evalTop_cons_10 _) (polyLt_of_effDeg_lt ?_)
                rw [effDeg_pAddNat, evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair,
                  evalTop_cons_00_00]
                simp only [pairAB, sNorm, effDeg_apply0d00, effDeg_pStep_145, Nat.succ_ne_zero, ↓reduceIte]
                omega
              exact hC4b _ (polyLt_trans hlt hv)
        | cons q Rt2 =>
          cases d with
          | succ d' =>
            cases b with
            | true => exact absurd (hdb rfl) (Nat.succ_ne_zero d')
            | false =>
              simp only [stepFromSD0, hL1, normHeadR]
              refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: (0, 0) :: (0, 0) :: L0, (d', false) :: q :: Rt2)) (by
                simp [stepBox, isExitState, stepMacro, push0L, push1LN, push1L, push10L_eq_cons_00, normHeadR]) ?_
              cases d' with
              | succ d'' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
              | zero =>
                have hdeg' : effDeg (evalTop ((0, 1) :: (0, 0) :: (0, 0) :: L0)) + 2 ≤
                    effDeg (apply0d00 (pStep 1 4 5 v) 1) := by
                  rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair, evalTop_cons_00_00]
                  simp only [pairAB, effDeg_apply0d00, effDeg_pStep_145, Nat.succ_ne_zero, ↓reduceIte]
                  omega
                exact hIH_Rt.2.2.1 _ _ hdeg' hv
          | zero =>
            cases b with
            | false =>
              simp only [stepFromSD0, hL1]
              have hdeg' : effDeg (evalTop ((0, 0) :: (0, 0) :: L0)) + 2 ≤ effDeg (pStep 1 4 5 v) := by
                rw [evalTop_cons_00_00, effDeg_pStep_145, effDeg_pStep_145]
                omega
              exact acc_mAR_zeroF_oneT_of_normHeadR (hIH_Rt.2.2.2.2.1 (List.cons_ne_nil q Rt2) _ _ hdeg' hv)
            | true =>
              refine stepBox_4step_macro ((1, 0) :: L0) 1 q Rt2 ?_
              rw [hL1]
              have hdeg' : effDeg (evalTop ((1, 0) :: (0, 0) :: (0, 0) :: L0)) + 2 ≤
                  effDeg (pAddNat (pStep 1 4 5 v) 1) := by
                have heq := evalTop_cons_10 ((0, 0) :: (0, 0) :: L0)
                have hdeq : effDeg (evalTop ((1, 0) :: (0, 0) :: (0, 0) :: L0)) =
                    effDeg (pAddNat (evalTop ((0, 0) :: (0, 0) :: L0)) 1) :=
                  Nat.le_antisymm (effDeg_le_of_polyLe (Or.inl heq))
                    (effDeg_le_of_polyLe (Or.inl (fun k => (heq k).symm)))
                rw [hdeq, effDeg_pAddNat, effDeg_pAddNat, evalTop_cons_00_00, effDeg_pStep_145, effDeg_pStep_145]
                omega
              exact acc_mAR_zeroF_of_normHeadR (hIH_Rt.2.2.1 _ _ hdeg' hv)
      -- 2. Prove IH_U1
      have hU1 : ∀ L0 v, effDeg (evalTop L0) + 2 ≤ effDeg v →
          PolyLt (sSD0 false ((d, b) :: Rt) v) B →
          Acc StepBoxRel (.mAR, L0, (0, false) :: (1, true) :: (d, b) :: Rt) := by
        intro L0 v hdeg hv
        have hstep1 : stepBox (.mAR, L0, (0, false) :: (1, true) :: (d, b) :: Rt) =
            some (stepFromSD0 (push0L L0) 1 true ((d, b) :: Rt)) := by
          simp [stepBox, isExitState, stepMacro]
        refine acc_of_step hstep1 ?_
        have hL1 : push1LN 1 (push0L L0) = (0, 0) :: L0 := push1LN_push0L 0 L0
        cases Rt with
        | nil =>
          cases d with
          | zero =>
            simp only [stepFromSD0, hL1]
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: (0, 0) :: L0, [])) (by
              simp [stepBox, isExitState, stepMacro, push0L, push1LN, push1L, push10L_eq_cons_00]) ?_
            have hlt : PolyLt (evalTop ((0, 1) :: (0, 0) :: L0)) (sSD0 false [(0, b)] v) := by
              apply polyLt_of_effDeg_lt
              rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
              have h00 := effDeg_evalTop_cons_00_le L0
              simp only [pairAB, sSD0, apply0d00, effDeg_pStep_145]
              omega
            exact hC4b _ (polyLt_trans hlt hv)
          | succ d' =>
            simp only [stepFromSD0, hL1, normHeadR]
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: (0, 0) :: L0, [(d', false)])) (by
              simp [stepBox, isExitState, stepMacro, push0L, push1LN, push1L, push10L_eq_cons_00, normHeadR]) ?_
            cases d' with
            | succ d'' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
            | zero =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: (0, 1) :: (0, 0) :: L0, [])) (by
                simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
              have hlt : PolyLt (evalTop ((1, 0) :: (0, 1) :: (0, 0) :: L0))
                  (sSD0 false [(1, b)] v) := by
                refine polyLt_of_eq_of_lt (evalTop_cons_10 _) (polyLt_of_effDeg_lt ?_)
                rw [effDeg_pAddNat, evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
                have h00 := effDeg_evalTop_cons_00_le L0
                simp only [pairAB, sSD0, effDeg_apply0d00, Nat.succ_ne_zero, ↓reduceIte]
                omega
              exact hC4b _ (polyLt_trans hlt hv)
        | cons q Rt2 =>
          cases d with
          | succ d' =>
            cases b with
            | true => exact absurd (hdb rfl) (Nat.succ_ne_zero d')
            | false =>
              simp only [stepFromSD0, hL1, normHeadR]
              refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: (0, 0) :: L0, (d', false) :: q :: Rt2)) (by
                simp [stepBox, isExitState, stepMacro, push0L, push1LN, push1L, push10L_eq_cons_00, normHeadR]) ?_
              cases d' with
              | succ d'' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
              | zero =>
                have hdeg' : effDeg (evalTop ((0, 1) :: (0, 0) :: L0)) + 2 ≤ effDeg (apply0d00 v 1) := by
                  rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
                  have h00 := effDeg_evalTop_cons_00_le L0
                  simp only [pairAB, effDeg_apply0d00, Nat.succ_ne_zero, ↓reduceIte]
                  omega
                exact hIH_Rt.2.2.1 _ _ hdeg' hv
          | zero =>
            cases b with
            | false =>
              simp only [stepFromSD0, hL1]
              exact acc_mAR_zeroF_oneT_of_normHeadR (hIH_Rt.2.2.2.2.2 (List.cons_ne_nil q Rt2) L0 v hdeg hv)
            | true =>
              refine stepBox_4step_macro (push0L L0) 1 q Rt2 ?_
              rw [hL1]
              have hdeg' : effDeg (evalTop ((1, 0) :: (0, 0) :: L0)) + 2 ≤ effDeg (pStep 2 4 12 v) := by
                have heq := evalTop_cons_10 ((0, 0) :: L0)
                have hdeq : effDeg (evalTop ((1, 0) :: (0, 0) :: L0)) =
                    effDeg (pAddNat (evalTop ((0, 0) :: L0)) 1) :=
                  Nat.le_antisymm (effDeg_le_of_polyLe (Or.inl heq))
                    (effDeg_le_of_polyLe (Or.inl (fun k => (heq k).symm)))
                have h00 := effDeg_evalTop_cons_00_le L0
                rw [hdeq, effDeg_pAddNat, effDeg_pStep_2412]
                omega
              exact acc_mAR_zeroF_of_normHeadR (hIH_Rt.2.2.1 _ _ hdeg' hv)
      -- 3. Prove IH_T
      have hT : ∀ L0 v, L0 ≠ [] → effDeg (evalTop L0) + 2 ≤ effDeg v →
          PolyLt (sNorm false ((d, b) :: Rt) v) B →
          Acc StepBoxRel (stepFromSD0 L0 0 true ((d, b) :: Rt)) := by
        intro L0 v _ hdeg hv
        have hstep01 : push10L (push1LN 2 (push0L L0)) = (0, 0) :: (0, 1) :: L0 := by
          rw [push10L_eq_cons_00, push1LN_push0L 1 L0]
        cases Rt with
        | nil =>
          cases d with
          | zero =>
            simp only [stepFromSD0, push1LN]
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: L0, [])) (by
              simp [stepBox, isExitState, stepMacro, hstep01]) ?_
            have hlt : PolyLt (evalTop ((0, 1) :: L0)) (sNorm false [(0, b)] v) := by
              apply polyLt_of_effDeg_lt
              rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
              simp only [pairAB, sNorm, Bool.false_eq_true, ↓reduceIte, effDeg_pAddNat]
              omega
            exact hC4b _ (polyLt_trans hlt hv)
          | succ d' =>
            simp only [stepFromSD0, push1LN, normHeadR]
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: L0, [(d', false)])) (by
              simp [stepBox, isExitState, stepMacro, hstep01, normHeadR]) ?_
            cases d' with
            | succ d'' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
            | zero =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: (0, 1) :: L0, [])) (by
                simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
              have hlt : PolyLt (evalTop ((1, 0) :: (0, 1) :: L0)) (sNorm false [(1, b)] v) := by
                refine polyLt_of_eq_of_lt (evalTop_cons_10 _) (polyLt_of_effDeg_lt ?_)
                rw [effDeg_pAddNat, evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
                simp only [pairAB, sNorm, effDeg_apply0d00, Nat.succ_ne_zero, ↓reduceIte]
                omega
              exact hC4b _ (polyLt_trans hlt hv)
        | cons q Rt2 =>
          cases d with
          | succ d' =>
            cases b with
            | true => exact absurd (hdb rfl) (Nat.succ_ne_zero d')
            | false =>
              simp only [stepFromSD0, push1LN, normHeadR]
              refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 1) :: L0, (d', false) :: q :: Rt2)) (by
                simp [stepBox, isExitState, stepMacro, hstep01, normHeadR]) ?_
              cases d' with
              | succ d'' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
              | zero =>
                have hdeg' : effDeg (evalTop ((0, 1) :: L0)) + 2 ≤ effDeg (apply0d00 v 1) := by
                  rw [evalTop_cons_ne00 0 1 (Or.inr (by omega)), effDeg_evalPair]
                  simp only [pairAB, effDeg_apply0d00, Nat.succ_ne_zero, ↓reduceIte]
                  omega
                exact hIH_Rt.2.2.1 _ _ hdeg' hv
          | zero =>
            cases b with
            | false =>
              simp only [stepFromSD0, push1LN]
              exact acc_mAR_zeroF_oneT_of_normHeadR (hIH_Rt.2.2.2.2.1 (List.cons_ne_nil q Rt2) L0 v hdeg hv)
            | true =>
              refine stepBox_4step_macro L0 0 q Rt2 ?_
              simp only [push1LN]
              have hdeg' : effDeg (evalTop ((1, 0) :: L0)) + 2 ≤ effDeg (pAddNat v 1) := by
                have heq := evalTop_cons_10 L0
                have hdeq : effDeg (evalTop ((1, 0) :: L0)) = effDeg (pAddNat (evalTop L0) 1) :=
                  Nat.le_antisymm (effDeg_le_of_polyLe (Or.inl heq))
                    (effDeg_le_of_polyLe (Or.inl (fun k => (heq k).symm)))
                rw [hdeq, effDeg_pAddNat, effDeg_pAddNat]
                omega
              exact acc_mAR_zeroF_of_normHeadR (hIH_Rt.2.2.1 _ _ hdeg' hv)
      -- 4. Prove IH_S
      have hS : ∀ Lt, PolyLt (sSD0 false ((d, b) :: Rt) (evalTop Lt)) B →
          Acc StepBoxRel (.mAR, (0, 0) :: Lt, (0, false) :: (d, b) :: Rt) := by
        intro Lt hlt
        refine acc_of_step (s' := stepFromSD0 ((1, 0) :: Lt) d b Rt) (by
          simp [stepBox, isExitState, stepMacro, push0L]) ?_
        cases Rt with
        | nil =>
          simp only [stepFromSD0, push10L_eq_cons_00, push1LN_10]
          exact hC4b _ (polyLt_of_le_of_lt (evalTop_cons_0d_00_le d Lt) hlt)
        | cons q Rt2 =>
          cases b with
          | false =>
            simp only [stepFromSD0, push10L_eq_cons_00, push1LN_10]
            have hle := sNorm_mono_le false (q :: Rt2) (evalTop_cons_0d_00_le d Lt)
            exact acc_mAR_of_normHeadR (hIH_Rt.1 _ (polyLt_of_le_of_lt hle hlt))
          | true =>
            have hd0 : d = 0 := hdb rfl
            subst hd0
            have hdeg' : effDeg (evalTop ((1, 0) :: Lt)) + 2 ≤ effDeg (pStep 2 4 12 (evalTop Lt)) := by
              have heq := evalTop_cons_10 Lt
              have hdeq : effDeg (evalTop ((1, 0) :: Lt)) = effDeg (pAddNat (evalTop Lt) 1) :=
                Nat.le_antisymm (effDeg_le_of_polyLe (Or.inl heq))
                  (effDeg_le_of_polyLe (Or.inl (fun k => (heq k).symm)))
              rw [hdeq, effDeg_pAddNat, effDeg_pStep_2412]
            exact hIH_Rt.2.2.2.1 ((1, 0) :: Lt) _ (List.cons_ne_nil _ _) hdeg' hlt
      -- 5. Prove IH_S2
      have hS2 : ∀ Lt v, effDeg (evalTop Lt) + 2 ≤ effDeg v →
          PolyLt (sNorm false ((d, b) :: Rt) v) B →
          Acc StepBoxRel (.mAR, (0, 0) :: Lt, (0, false) :: (d, b) :: Rt) := by
        intro Lt v hdeg hv
        have hlt_v : PolyLt (evalTop Lt) v := polyLt_of_effDeg_lt (by omega)
        cases Rt with
        | nil =>
          cases d with
          | zero =>
            refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 0) :: (0, 0) :: Lt, [])) (by
              simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00, push1LN_10]) ?_
            have hlt : PolyLt (evalTop ((0, 0) :: (0, 0) :: Lt)) (sNorm false [(0, b)] v) := by
              apply polyLt_of_effDeg_lt
              rw [evalTop_cons_00_00]
              simp only [sNorm, Bool.false_eq_true, ↓reduceIte, effDeg_pAddNat, effDeg_pStep_145]
              omega
            exact hC4b _ (polyLt_trans hlt hv)
          | succ d' =>
            exact hS Lt (polyLt_trans (sSD0_mono_lt false [(d' + 1, b)] hlt_v) hv)
        | cons q Rt2 =>
          cases d with
          | succ d' =>
            rw [sNorm_succ_cons] at hv; exact hS Lt (polyLt_trans (sSD0_mono_lt false ((d' + 1, b) :: q :: Rt2) hlt_v) hv)
          | zero =>
            cases b with
            | true =>
              refine acc_of_step (s' := stepFromSD0 ((1, 0) :: Lt) 0 true (q :: Rt2)) (by
                simp [stepBox, isExitState, stepMacro, push0L]) ?_
              have hdeg' : effDeg (evalTop ((1, 0) :: Lt)) + 2 ≤ effDeg (pAddNat v 1) := by
                have heq := evalTop_cons_10 Lt
                have hdeq : effDeg (evalTop ((1, 0) :: Lt)) = effDeg (pAddNat (evalTop Lt) 1) :=
                  Nat.le_antisymm (effDeg_le_of_polyLe (Or.inl heq))
                    (effDeg_le_of_polyLe (Or.inl (fun k => (heq k).symm)))
                rw [hdeq, effDeg_pAddNat, effDeg_pAddNat]
                omega
              exact hIH_Rt.2.2.2.1 ((1, 0) :: Lt) _ (List.cons_ne_nil _ _) hdeg' hv
            | false =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 0) :: (0, 0) :: Lt, normHeadR (q :: Rt2))) (by
                simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00, push1LN_10]) ?_
              refine acc_mAR_of_normHeadR ?_
              rcases q with ⟨dq, bq⟩
              rcases hRt with ⟨hdq, hRt2⟩
              cases Rt2 with
              | nil =>
                cases dq with
                | succ dq' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
                | zero =>
                  refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: (0, 0) :: (0, 0) :: Lt, [])) (by
                    simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
                  have hlt : PolyLt (evalTop ((1, 0) :: (0, 0) :: (0, 0) :: Lt))
                      (sSD0 false [(0, bq)] v) := by
                    refine polyLt_of_eq_of_lt (evalTop_cons_10 _) (polyLt_of_effDeg_lt ?_)
                    rw [effDeg_pAddNat, evalTop_cons_00_00]
                    simp only [sSD0, apply0d00, effDeg_pStep_145]
                    omega
                  exact hC4b _ (polyLt_trans hlt hv)
              | cons r Rt3 =>
                have hIH_Rt2 : DrainInv B (r :: Rt3) := ih (r :: Rt3) (by simp only [List.length_cons] at hlen ⊢; omega) hRt2
                cases dq with
                | succ dq' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
                | zero =>
                  cases bq with
                  | true =>
                    refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: (0, 0) :: (0, 0) :: Lt, normHeadR (r :: Rt3))) (by
                      simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
                    have hlt1 : PolyLt (evalTop ((1, 0) :: (0, 0) :: (0, 0) :: Lt)) (pStep 2 4 12 v) := by
                      refine polyLt_of_eq_of_lt (evalTop_cons_10 _) (polyLt_of_effDeg_lt ?_)
                      rw [effDeg_pAddNat, evalTop_cons_00_00]
                      simp only [effDeg_pStep_145, effDeg_pStep_2412]
                      omega
                    exact acc_mAR_of_normHeadR
                      (hIH_Rt2.1 _ (polyLt_trans (sNorm_mono_lt false (r :: Rt3) hlt1) hv))
                  | false =>
                    have hdeg' : effDeg (evalTop ((0, 0) :: (0, 0) :: Lt)) + 2 ≤
                        effDeg (apply0d00 v 0) := by
                      rw [evalTop_cons_00_00]
                      simp only [apply0d00, effDeg_pStep_145]
                      omega
                    exact hIH_Rt2.2.2.1 _ _ hdeg' hv
      -- 6. Prove IH_N
      have hN : ∀ Lt, PolyLt (sNorm false ((d, b) :: Rt) (evalTop Lt)) B →
          Acc StepBoxRel (.mAR, (0, 0) :: Lt, (d, b) :: Rt) := by
        intro Lt hlt
        cases d with
        | succ d' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
        | zero =>
          cases Rt with
          | nil =>
            refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: Lt, [])) (by
              simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
            exact hC4b _ (polyLt_of_eq_of_lt (evalTop_cons_10 Lt) hlt)
          | cons q Rt2 =>
            cases b with
            | false => exact hIH_Rt.2.1 Lt hlt
            | true =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: Lt, normHeadR (q :: Rt2))) (by
                simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
              have heq := sNorm_mono_le false (q :: Rt2) (Or.inl (evalTop_cons_10 Lt))
              exact acc_mAR_of_normHeadR (hIH_Rt.1 _ (polyLt_of_le_of_lt heq hlt))
      exact ⟨hN, hS, hS2, hT, fun _ => hU1, fun _ => hU2⟩

/-! ### 4-way mutual `sweepMBL` induction on `mblMeasure L` -/

def sumZO : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (z, o) :: Lt => z + o + sumZO Lt

def mblMeasure (L : List (ℕ × ℕ)) : ℕ := 2 * L.length + sumZO L

def MblInv (B : List ℕ) (n : ℕ) : Prop :=
  (∀ Lt R, R ≠ [] → NoBigTrue R → mblMeasure ((0, 0) :: Lt) ≤ n →
    PolyLe (sNorm true R (evalTop Lt)) B → Acc StepBoxRel (.mBL, (0, 0) :: Lt, R)) ∧
  (∀ Lt o R, R ≠ [] → NoBigTrue R → mblMeasure ((0, o + 1) :: Lt) ≤ n →
    PolyLe (sNorm true R (apply0d00 (evalTop Lt) o)) B → Acc StepBoxRel (.mBL, (0, o + 1) :: Lt, R)) ∧
  (∀ Lt R, R ≠ [] → NoBigTrue R → mblMeasure ((1, 0) :: Lt) ≤ n →
    PolyLe (sSD0 true R (pStep 1 4 4 (evalTop Lt))) B →
    Acc StepBoxRel (.mBL, (1, 0) :: Lt, (0, false) :: R)) ∧
  (∀ Lt R, R ≠ [] → NoBigTrue R → mblMeasure ((1, 0) :: Lt) ≤ n →
    PolyLe (sNorm true R (pStep 1 4 4 (evalTop Lt))) B →
    Acc StepBoxRel (.mBL, (1, 0) :: Lt, (0, true) :: R))

theorem pStep_1_4_5_cB1_add1_lt_4w_evalPair_0_1 (u : List ℕ) :
    PolyLt (pAddNat (pStep 1 4 5 u) 1) (pStep 1 4 4 (evalPair 0 1 u)) := by
  simp only [evalPair, pairAB]
  have heq : PolyEq (pStep 1 4 4 (pStep 0 3 3 u)) (pStep 1 12 16 u) := by
    intro j; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.add_zero]; split_ifs <;> omega
  exact polyLt_of_lt_of_eq (pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) u)
    (fun j => (heq j).symm)

theorem pStep_2_4_12_pStep_1_4_5_lt_16w3_evalPair_0_1 (u : List ℕ) :
    PolyLt (pStep 2 4 12 (pStep 1 4 5 u)) (pStep 1 4 4 (pStep 2 4 4 (evalPair 0 1 u))) := by
  simp only [evalPair, pairAB]
  have h1 : PolyLt (pStep 2 4 12 (pStep 1 4 5 u)) (pStep 3 16 21 u) :=
    pStep_pStep_lt_pStep (by omega) (by omega) (by omega) u
  have heq : PolyEq (pStep 2 4 4 (pStep 0 3 3 u)) (pStep 2 12 16 u) := by
    intro j; rw [pCoeff_pStep_pStep, pCoeff_pStep]; simp only [Nat.add_zero]; split_ifs <;> omega
  have h2 : PolyLt (pStep 3 16 21 u) (pStep 1 4 4 (pStep 2 12 16 u)) := by
    have hc : 3 = 1 + 2 := rfl; rw [hc]
    exact pStep_lt_pStep_pStep (by omega) (by omega) (by omega) u
  have h3 : PolyEq (pStep 1 4 4 (pStep 2 12 16 u)) (pStep 1 4 4 (pStep 2 4 4 (pStep 0 3 3 u))) :=
    pStep_eq_of_eq 1 4 4 (fun j => (heq j).symm)
  exact polyLt_of_lt_of_eq (polyLt_trans h1 h2) h3

theorem w1_16w2_cB1_lt_16w3_evalPair_0_1 (u : List ℕ) :
    PolyLt (pStep 1 1 3 (pStep 1 4 5 (pStep 1 4 5 u)))
      (pStep 1 4 4 (pStep 2 4 4 (evalPair 0 1 u))) :=
  polyLt_trans (pStep_pStep_lt_pStep (by omega) (by omega) (by omega) _)
    (pStep_2_4_12_pStep_1_4_5_lt_16w3_evalPair_0_1 u)

theorem pAddNat_16w2_16_lt_16w2_20 (u : List ℕ) :
    PolyLt (pAddNat (pStep 1 4 5 (pStep 1 4 4 u)) 1) (pStep 1 4 4 (pStep 1 4 5 u)) := by
  refine ⟨2, ?_, ?_⟩
  · simp [pCoeff_pAddNat, pCoeff_pStep_pStep]
  · intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ 2 := by omega
    have hnd : ¬ (j < 2) := by omega
    simp [pCoeff_pAddNat, pCoeff_pStep_pStep, h0, h1, h2, hnd]

theorem pStep_16w2_16_lt_16w2_20 (u : List ℕ) :
    PolyLt (pStep 1 4 5 (pStep 1 4 4 u)) (pStep 1 4 4 (pStep 1 4 5 u)) :=
  polyLt_trans (polyLt_pAddNat _ (by omega)) (pAddNat_16w2_16_lt_16w2_20 u)

theorem normHeadR_ne_nil {R : List (ℕ × Bool)} (h : R ≠ []) : normHeadR R ≠ [] := by
  rcases R with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩
  · exact absurd rfl h
  · simp [normHeadR]
  · simp [normHeadR]

theorem sweepMBL_4way (B : List ℕ)
    (hC4b : ∀ Lt', PolyLt (evalTop Lt') B → Acc StepBoxRel (.mAR, (0, 0) :: Lt', [])) :
    ∀ n : ℕ, MblInv B n := by
  have hDrain : ∀ R : List (ℕ × Bool), NoBigTrue R → DrainInv B R :=
    fun R hR => drainMAR_6way B hC4b R.length R le_rfl hR
  intro n0
  refine Nat.strongRecOn n0 (fun n ih => ?_)
  -- 1. Prove cB1
  have hB1 : ∀ Lt R, R ≠ [] → NoBigTrue R → mblMeasure ((0, 0) :: Lt) ≤ n →
      PolyLe (sNorm true R (evalTop Lt)) B → Acc StepBoxRel (.mBL, (0, 0) :: Lt, R) := by
    intro Lt R hRne hR hmeas hB
    cases R with
    | nil => exact absurd rfl hRne
    | cons p Rt =>
      cases Lt with
      | nil => exact acc_of_none (by simp [stepBox, isExitState])
      | cons q Lt2 =>
        rcases q with ⟨z2, o2⟩
        cases z2 with
        | zero =>
          refine acc_of_step (s' := (.mAR, peel1L o2 Lt2, (0, true) :: p :: Rt)) (by
            simp [stepBox, isExitState, stepMacro, push100R]) ?_
          refine acc_of_step (s' := (.mAR, (0, 0) :: push0L (peel1L o2 Lt2), normHeadR (p :: Rt))) (by
            simp [stepBox, isExitState, stepMacro, push10L_eq_cons_00]) ?_
          have hlt_peel : PolyLt (pAddNat (evalTop (push0L (peel1L o2 Lt2))) 1)
              (evalTop ((0, o2) :: Lt2)) := by
            cases o2 with
            | zero => exact evalTop_push0L2_add1_lt_00 Lt2
            | succ k => exact evalTop_1k_add1_lt_0sk k Lt2
          have hltB : PolyLt (sNorm false (p :: Rt) (evalTop (push0L (peel1L o2 Lt2)))) B :=
            polyLt_of_le_of_lt (sNorm_false_le_true_add1 (p :: Rt) _)
              (polyLt_of_lt_of_le (sNorm_mono_lt true (p :: Rt) hlt_peel) hB)
          exact acc_mAR_of_normHeadR ((hDrain (p :: Rt) hR).1 _ hltB)
        | succ z2' =>
          refine acc_of_step (s' := (.mCR, (z2', o2) :: Lt2, (0, true) :: normHeadR (p :: Rt))) (by
            simp [stepBox, isExitState, stepMacro]) ?_
          have hR'ne : normHeadR (p :: Rt) ≠ [] := normHeadR_ne_nil (List.cons_ne_nil p Rt)
          have hR' : NoBigTrue (normHeadR (p :: Rt)) := noBigTrue_normHeadR hR
          have hnorm_cons : normHeadR ((0, true) :: normHeadR (p :: Rt)) =
              (0, true) :: normHeadR (p :: Rt) := by
            cases h : normHeadR (p :: Rt) with
            | nil => exact absurd h hR'ne
            | cons _ _ => rfl
          refine acc_of_step (s' := (.mBL, (z2', o2) :: Lt2, (0, true) :: normHeadR (p :: Rt))) (by
            simp [stepBox, isExitState, stepMacro, hnorm_cons]) ?_
          have hB' : PolyLe (sNorm true (normHeadR (p :: Rt)) (evalTop ((z2' + 1, o2) :: Lt2))) B := by
            simpa only [sNorm_normHeadR] using hB
          cases z2' with
          | zero =>
            cases o2 with
            | zero =>
              have hlt_m : mblMeasure ((0, 0) :: Lt2) < n := by
                simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
              have hB1' : PolyLe (sNorm true ((0, true) :: normHeadR (p :: Rt)) (evalTop Lt2)) B := by
                cases hnr : normHeadR (p :: Rt) with
                | nil => exact absurd hnr hR'ne
                | cons r Rr =>
                  simp only [sNorm]
                  rw [hnr] at hB'
                  exact polyLe_trans (sNorm_mono_le true (r :: Rr)
                    (Or.inl (fun k => (evalTop_cons_10 Lt2 k).symm))) hB'
              exact (ih _ hlt_m).1 Lt2 ((0, true) :: normHeadR (p :: Rt)) (List.cons_ne_nil _ _)
                ⟨fun _ => rfl, hR'⟩ le_rfl hB1'
            | succ o' =>
              have hlt_m : mblMeasure ((0, o' + 1) :: Lt2) < n := by
                simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
              have hBsf : PolyLe (sNorm true ((0, true) :: normHeadR (p :: Rt))
                  (apply0d00 (evalTop Lt2) o')) B := by
                cases hnr : normHeadR (p :: Rt) with
                | nil => exact absurd hnr hR'ne
                | cons r Rr =>
                  simp only [sNorm]
                  rw [hnr] at hB'
                  rw [evalTop_cons_ne00 1 (o' + 1) (Or.inl (by omega))] at hB'
                  exact polyLe_trans (Or.inr (sNorm_mono_lt true (r :: Rr)
                    (apply0d00_add1_lt_evalPair_1 o' (evalTop Lt2)))) hB'
              exact (ih _ hlt_m).2.1 Lt2 o' ((0, true) :: normHeadR (p :: Rt)) (List.cons_ne_nil _ _)
                ⟨fun _ => rfl, hR'⟩ le_rfl hBsf
          | succ z2'' =>
            cases z2'' with
            | zero =>
              cases o2 with
              | zero =>
                have hlt_m : mblMeasure ((1, 0) :: Lt2) < n := by
                  simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                exact (ih _ hlt_m).2.2.2 Lt2 (normHeadR (p :: Rt)) hR'ne hR' le_rfl hB'
              | succ o' =>
                refine stepBox_mBL_1_succ_step o' Lt2 ((0, true) :: normHeadR (p :: Rt)) ?_
                rw [hnorm_cons]
                have hR2 : NoBigTrue ((0, false) :: (0, true) :: normHeadR (p :: Rt)) :=
                  ⟨fun h => Bool.noConfusion h, ⟨fun _ => rfl, hR'⟩⟩
                cases o' with
                | zero =>
                  have hlt_m : mblMeasure ((0, 0) :: Lt2) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, true) :: normHeadR (p :: Rt))
                      (evalTop Lt2)) B := by
                    cases hnr : normHeadR (p :: Rt) with
                    | nil => exact absurd hnr hR'ne
                    | cons r Rr =>
                      simp only [sNorm, sSD0]
                      rw [hnr] at hB'
                      rw [evalTop_cons_ne00 2 1 (Or.inl (by omega))] at hB'
                      exact polyLe_trans (Or.inr (sNorm_mono_lt true (r :: Rr)
                        (pStep_2_4_12_cB1_lt_evalPair_2_1 (evalTop Lt2)))) hB'
                  exact (ih _ hlt_m).1 Lt2 _ (List.cons_ne_nil _ _) hR2 le_rfl hB2
                | succ o'' =>
                  have hlt_m : mblMeasure ((0, o'' + 1) :: Lt2) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, true) :: normHeadR (p :: Rt))
                      (apply0d00 (evalTop Lt2) o'')) B := by
                    cases hnr : normHeadR (p :: Rt) with
                    | nil => exact absurd hnr hR'ne
                    | cons r Rr =>
                      simp only [sNorm, sSD0]
                      rw [hnr] at hB'
                      rw [evalTop_cons_ne00 2 (o'' + 2) (Or.inl (by omega))] at hB'
                      exact polyLe_trans (Or.inr (sNorm_mono_lt true (r :: Rr)
                        (pStep_2_4_12_apply0d00_lt_evalPair_2 o'' (evalTop Lt2)))) hB'
                  exact (ih _ hlt_m).2.1 Lt2 o'' _ (List.cons_ne_nil _ _) hR2 le_rfl hB2
            | succ z3 =>
              refine acc_of_step (s' := stepFromSD0 (push1L ((z3, o2) :: Lt2)) 0 true (normHeadR (p :: Rt))) (by
                simp [stepBox, isExitState, stepMacro]) ?_
              have hL0ne : push1L ((z3, o2) :: Lt2) ≠ [] := by
                cases z3 <;> simp [push1L]
              let v := pStep 2 1 1 (evalTop (push1L ((z3, o2) :: Lt2)))
              have hdeg : effDeg (evalTop (push1L ((z3, o2) :: Lt2))) + 2 ≤ effDeg v := by
                simp only [v, effDeg_pStep_211]; omega
              have hvlt : PolyLt (sNorm false (normHeadR (p :: Rt)) v) B := by
                rw [evalTop_cons_ne00 (z3 + 3) o2 (Or.inl (by omega))] at hB'
                exact polyLt_of_le_of_lt (sNorm_false_le_true_add1 _ v)
                  (polyLt_of_lt_of_le (sNorm_mono_lt true _
                    (pStep_2_1_1_push1L_add1_lt_evalPair_z3 z3 o2 Lt2)) hB')
              exact (hDrain (normHeadR (p :: Rt)) hR').2.2.2.1 _ v hL0ne hdeg hvlt
  -- 2. Prove cSF
  have hSF : ∀ Lt o R, R ≠ [] → NoBigTrue R → mblMeasure ((0, o + 1) :: Lt) ≤ n →
      PolyLe (sNorm true R (apply0d00 (evalTop Lt) o)) B → Acc StepBoxRel (.mBL, (0, o + 1) :: Lt, R) := by
    intro Lt o R hRne hR hmeas hB
    cases R with
    | nil => exact absurd rfl hRne
    | cons p Rt =>
      cases Lt with
      | nil => exact acc_of_none (by simp [stepBox, isExitState])
      | cons q Lt2 =>
        rcases q with ⟨z2, o2⟩
        have hR'ne : normHeadR (p :: Rt) ≠ [] := normHeadR_ne_nil (List.cons_ne_nil p Rt)
        have hR' : NoBigTrue (normHeadR (p :: Rt)) := noBigTrue_normHeadR hR
        have hB' : PolyLe (sNorm true (normHeadR (p :: Rt)) (apply0d00 (evalTop ((z2, o2) :: Lt2)) o)) B := by
          simpa only [sNorm_normHeadR] using hB
        have hR'cons : ∃ r Rr, normHeadR (p :: Rt) = r :: Rr := by
          cases hnr : normHeadR (p :: Rt) with
          | nil => exact absurd hnr hR'ne
          | cons r Rr => exact ⟨r, Rr, rfl⟩
        rcases hR'cons with ⟨r0, Rr0, hR'eq⟩
        cases z2 with
        | zero =>
          refine acc_of_step (s' := (.mAR, peel1L o2 Lt2, (0, false) :: (o, false) :: normHeadR (p :: Rt))) (by
            simp only [stepBox, isExitState, stepMacro, stepFromSF0]; rw [hR'eq]; rfl) ?_
          refine acc_of_step (s' := (.mAR, (0, 0) :: (0, o) :: peel1L o2 Lt2, normHeadR (normHeadR (p :: Rt)))) (by
            cases hnr : normHeadR (p :: Rt) with
            | nil => exact absurd hnr hR'ne
            | cons r Rr =>
              simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN_push0L]) ?_
          rw [normHeadR_normHeadR]
          have hltB : PolyLt (sNorm false (normHeadR (p :: Rt)) (evalTop ((0, o) :: peel1L o2 Lt2))) B :=
            polyLt_of_le_of_lt (sNorm_false_le_true_add1 _ _)
              (polyLt_of_lt_of_le (sNorm_mono_lt true _ (evalTop_0o_peel1L_add1_lt o o2 Lt2)) hB')
          exact (hDrain (normHeadR (p :: Rt)) hR').1 _ hltB
        | succ z2' =>
          refine acc_of_step (s' := (.mCR, (z2', o2) :: Lt2, (0, false) :: (o, false) :: normHeadR (p :: Rt))) (by
            simp only [stepBox, isExitState, stepMacro, stepFromSF0]; rw [hR'eq]; rfl) ?_
          refine acc_of_step (s' := (.mBL, (z2', o2) :: Lt2, (0, false) :: (o, false) :: normHeadR (p :: Rt))) (by
            simp [stepBox, isExitState, stepMacro, normHeadR]) ?_
          have hRo : NoBigTrue ((o, false) :: normHeadR (p :: Rt)) :=
            ⟨fun h => Bool.noConfusion h, hR'⟩
          have hR0o : NoBigTrue ((0, false) :: (o, false) :: normHeadR (p :: Rt)) :=
            ⟨fun h => Bool.noConfusion h, hRo⟩
          have hsNorm_R0o : ∀ x, sNorm true ((0, false) :: (o, false) :: normHeadR (p :: Rt)) x =
              sNorm true (normHeadR (p :: Rt)) (apply0d00 x o) := by
            intro x
            cases hnr : normHeadR (p :: Rt) with
            | nil => exact absurd hnr hR'ne
            | cons r Rr => rfl
          cases z2' with
          | zero =>
            cases o2 with
            | zero =>
              have hlt_m : mblMeasure ((0, 0) :: Lt2) < n := by
                simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
              have hB1' : PolyLe (sNorm true ((0, false) :: (o, false) :: normHeadR (p :: Rt))
                  (evalTop Lt2)) B := by
                rw [hsNorm_R0o]
                have hle : PolyLe (evalTop Lt2) (evalTop ((1, 0) :: Lt2)) :=
                  Or.inr (polyLt_of_lt_of_eq (polyLt_pAddNat _ (by omega))
                    (fun k => (evalTop_cons_10 Lt2 k).symm))
                exact polyLe_trans (sNorm_mono_le true _ (apply0d00_mono_le o hle)) hB'
              exact (ih _ hlt_m).1 Lt2 _ (List.cons_ne_nil _ _) hR0o le_rfl hB1'
            | succ o' =>
              have hlt_m : mblMeasure ((0, o' + 1) :: Lt2) < n := by
                simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
              have hBsf' : PolyLe (sNorm true ((0, false) :: (o, false) :: normHeadR (p :: Rt))
                  (apply0d00 (evalTop Lt2) o')) B := by
                rw [hsNorm_R0o]
                rw [evalTop_cons_ne00 1 (o' + 1) (Or.inl (by omega))] at hB'
                have hlt1 : PolyLt (apply0d00 (evalTop Lt2) o') (evalPair 1 (o' + 1) (evalTop Lt2)) :=
                  polyLt_trans (polyLt_pAddNat _ (by omega))
                    (apply0d00_add1_lt_evalPair_1 o' (evalTop Lt2))
                exact polyLe_trans (Or.inr (sNorm_mono_lt true _ (apply0d00_mono_lt o hlt1))) hB'
              exact (ih _ hlt_m).2.1 Lt2 o' _ (List.cons_ne_nil _ _) hR0o le_rfl hBsf'
          | succ z2'' =>
            cases z2'' with
            | zero =>
              cases o2 with
              | zero =>
                have hlt_m : mblMeasure ((1, 0) :: Lt2) < n := by
                  simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                have hBz1 : PolyLe (sSD0 true ((o, false) :: normHeadR (p :: Rt))
                    (pStep 1 4 4 (evalTop Lt2))) B := by
                  cases hnr : normHeadR (p :: Rt) with
                  | nil => exact absurd hnr hR'ne
                  | cons r Rr =>
                    rw [hnr] at hB'
                    exact hB'
                exact (ih _ hlt_m).2.2.1 Lt2 ((o, false) :: normHeadR (p :: Rt)) (List.cons_ne_nil _ _)
                  hRo le_rfl hBz1
              | succ o' =>
                refine stepBox_mBL_1_succ_step o' Lt2 ((0, false) :: (o, false) :: normHeadR (p :: Rt)) ?_
                simp only [normHeadR_cons_cons]
                have hR3 : NoBigTrue ((0, false) :: (0, false) :: (o, false) :: normHeadR (p :: Rt)) :=
                  ⟨fun h => Bool.noConfusion h, hR0o⟩
                have hs3 : ∀ x, sNorm true ((0, false) :: (0, false) :: (o, false) :: normHeadR (p :: Rt)) x =
                    sNorm true ((o, false) :: normHeadR (p :: Rt)) (pStep 1 4 5 x) := fun _ => rfl
                rw [evalTop_cons_ne00 2 (o' + 1) (Or.inl (by omega))] at hB'
                cases o' with
                | zero =>
                  have hlt_m : mblMeasure ((0, 0) :: Lt2) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (o, false) :: normHeadR (p :: Rt))
                      (evalTop Lt2)) B := by
                    rw [hs3]
                    cases o with
                    | zero =>
                      cases hnr : normHeadR (p :: Rt) with
                      | nil => exact absurd hnr hR'ne
                      | cons r Rr =>
                        simp only [sNorm]
                        rw [hnr] at hB' hR'
                        have h4w2 : PolyLt (pStep 2 4 12 (pStep 1 4 5 (evalTop Lt2)))
                            (pStep 1 4 5 (evalPair 2 1 (evalTop Lt2))) :=
                          polyLt_trans (pStep_2_4_12_pStep_1_4_5_lt_pStep_1_4_5_pStep_2_4_12 _)
                            (pStep_mono_lt 1 (by omega) 5 (pStep_2_4_12_cB1_lt_evalPair_2_1 _))
                        exact polyLe_trans (Or.inr (sSD0_lt_sNorm_of_4w2 true (r :: Rr) hR' _ _ h4w2)) hB'
                    | succ o_s =>
                      cases hnr : normHeadR (p :: Rt) with
                      | nil => exact absurd hnr hR'ne
                      | cons r Rr =>
                        simp only [sNorm]
                        rw [hnr] at hB'
                        have hlt1 : PolyLt (pStep 1 4 5 (evalTop Lt2)) (evalPair 2 1 (evalTop Lt2)) :=
                          polyLt_of_effDeg_lt (by simp [evalPair, pairAB, effDeg_pStep])
                        exact polyLe_trans (Or.inr (sNorm_mono_lt true (r :: Rr)
                          (apply0d00_mono_lt (o_s + 1) hlt1))) hB'
                  exact (ih _ hlt_m).1 Lt2 _ (List.cons_ne_nil _ _) hR3 le_rfl hB2
                | succ o'' =>
                  have hlt_m : mblMeasure ((0, o'' + 1) :: Lt2) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (o, false) :: normHeadR (p :: Rt))
                      (apply0d00 (evalTop Lt2) o'')) B := by
                    rw [hs3]
                    cases o with
                    | zero =>
                      cases hnr : normHeadR (p :: Rt) with
                      | nil => exact absurd hnr hR'ne
                      | cons r Rr =>
                        simp only [sNorm, apply0d00]
                        rw [hnr] at hB' hR'
                        have h4w2 : PolyLt (pStep 2 4 12 (pStep 1 4 5 (apply0d00 (evalTop Lt2) o'')))
                            (pStep 1 4 5 (evalPair 2 (o'' + 2) (evalTop Lt2))) :=
                          polyLt_trans (pStep_2_4_12_pStep_1_4_5_lt_pStep_1_4_5_pStep_2_4_12 _)
                            (pStep_mono_lt 1 (by omega) 5 (pStep_2_4_12_apply0d00_lt_evalPair_2 o'' _))
                        exact polyLe_trans (Or.inr (sSD0_lt_sNorm_of_4w2 true (r :: Rr) hR' _ _ h4w2)) hB'
                    | succ o_s =>
                      cases hnr : normHeadR (p :: Rt) with
                      | nil => exact absurd hnr hR'ne
                      | cons r Rr =>
                        simp only [sNorm]
                        rw [hnr] at hB'
                        exact polyLe_trans (Or.inr (sNorm_mono_lt true (r :: Rr)
                          (apply0d00_mono_lt (o_s + 1)
                            (pStep_1_4_5_apply0d00_lt_evalPair_2 o'' (evalTop Lt2))))) hB'
                  exact (ih _ hlt_m).2.1 Lt2 o'' _ (List.cons_ne_nil _ _) hR3 le_rfl hB2
            | succ z3 =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z3, o2) :: Lt2)),
                  (o, false) :: normHeadR (p :: Rt))) (by
                simp only [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN]
                rw [hR'eq]; rfl) ?_
              cases o with
              | succ o_s => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
              | zero =>
                rw [evalTop_cons_ne00 (z3 + 3) o2 (Or.inl (by omega))] at hB'
                let v := pStep 1 1 1 (evalPair (z3 + 3) o2 (evalTop Lt2))
                have hdeg : effDeg (evalTop (push1L (push1L ((z3, o2) :: Lt2)))) + 2 ≤ effDeg v := by
                  have h1 := effDeg_push1L2_le_z3 z3 o2 Lt2
                  simp only [v, effDeg_pStep_111]
                  omega
                have hvlt : PolyLt (sNorm false (normHeadR (p :: Rt)) v) B := by
                  have hltv : PolyLt (pAddNat v 1) (apply0d00 (evalPair (z3 + 3) o2 (evalTop Lt2)) 0) :=
                    pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) _
                  exact polyLt_of_le_of_lt (sNorm_false_le_true_add1 _ v)
                    (polyLt_of_lt_of_le (sNorm_mono_lt true _ hltv) hB')
                exact (hDrain (normHeadR (p :: Rt)) hR').2.2.1 _ v hdeg hvlt
  -- 3. Prove cZ1
  have hZ1 : ∀ Lt R, R ≠ [] → NoBigTrue R → mblMeasure ((1, 0) :: Lt) ≤ n →
      PolyLe (sSD0 true R (pStep 1 4 4 (evalTop Lt))) B →
      Acc StepBoxRel (.mBL, (1, 0) :: Lt, (0, false) :: R) := by
    intro Lt R hRne hR hmeas hB
    cases Lt with
    | nil => exact acc_of_none (by simp [stepBox, isExitState])
    | cons q Lt2 =>
      refine stepBox_mBL_1_0_step (List.cons_ne_nil q Lt2) ((0, false) :: R) ?_
      have hnorm : normHeadR ((0, false) :: R) = (0, false) :: R := by
        cases R with
        | nil => exact absurd rfl hRne
        | cons _ _ => rfl
      rw [hnorm]
      rcases q with ⟨z2, o2⟩
      simp only [push0L]
      cases z2 with
      | zero =>
        cases o2 with
        | zero =>
          cases Lt2 with
          | nil => exact acc_of_none (by simp [stepBox, isExitState])
          | cons q3 Lt3 =>
            refine stepBox_mBL_1_0_step (List.cons_ne_nil q3 Lt3) ((0, false) :: (0, false) :: R) ?_
            simp only [normHeadR_cons_cons]
            rcases q3 with ⟨z3, o3⟩
            simp only [push0L]
            cases z3 with
            | zero =>
              cases o3 with
              | zero =>
                have hlt_m : mblMeasure ((1, 0) :: Lt3) < n := by
                  simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                have hBz : PolyLe (sSD0 true ((0, false) :: (0, false) :: R)
                    (pStep 1 4 4 (evalTop Lt3))) B := by
                  rw [evalTop_cons_00_00] at hB
                  have hs : sSD0 true ((0, false) :: (0, false) :: R) (pStep 1 4 4 (evalTop Lt3)) =
                      sSD0 true R (pStep 1 4 5 (pStep 1 4 4 (evalTop Lt3))) := by
                    cases R with
                    | nil => exact absurd rfl hRne
                    | cons _ _ => rfl
                  rw [hs]
                  exact polyLe_trans (Or.inr (sSD0_mono_lt true R
                    (pStep_16w2_16_lt_16w2_20 (evalTop Lt3)))) hB
                exact (ih _ hlt_m).2.2.1 Lt3 ((0, false) :: (0, false) :: R) (List.cons_ne_nil _ _)
                  ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h, hR⟩⟩ le_rfl hBz
              | succ o3' =>
                refine stepBox_mBL_1_succ_step o3' Lt3 ((0, false) :: (0, false) :: (0, false) :: R) ?_
                simp only [normHeadR_cons_cons]
                have hR4 : NoBigTrue ((0, false) :: (0, false) :: (0, false) :: (0, false) :: R) :=
                  ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h,
                    ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h, hR⟩⟩⟩⟩
                have hs4 : ∀ x, sNorm true ((0, false) :: (0, false) :: (0, false) :: (0, false) :: R) x =
                    sNorm true R (pStep 1 4 5 (pStep 1 4 5 x)) := by
                  intro x
                  cases R with
                  | nil => exact absurd rfl hRne
                  | cons _ _ => rfl
                rw [evalTop_cons_00_ne00 0 (o3' + 1) (Or.inr (by omega)),
                  evalTop_cons_ne00 0 (o3' + 1) (Or.inr (by omega))] at hB
                cases o3' with
                | zero =>
                  have hlt_m : mblMeasure ((0, 0) :: Lt3) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, false) :: (0, false) :: R)
                      (evalTop Lt3)) B := by
                    rw [hs4]
                    exact polyLe_trans (Or.inr (sNorm_lt_sSD0_of_w1 true R.length R le_rfl hR
                      _ _ (w1_16w2_cB1_lt_16w3_evalPair_0_1 (evalTop Lt3)))) hB
                  exact (ih _ hlt_m).1 Lt3 _ (List.cons_ne_nil _ _) hR4 le_rfl hB2
                | succ o3'' =>
                  have hlt_m : mblMeasure ((0, o3'' + 1) :: Lt3) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, false) :: (0, false) :: R)
                      (apply0d00 (evalTop Lt3) o3'')) B := by
                    rw [hs4]
                    exact polyLe_trans (Or.inr (sNorm_lt_sSD0_of_w1 true R.length R le_rfl hR
                      _ _ (w1_16w2_apply0d00_lt_16w3_evalPair_0 o3'' (evalTop Lt3)))) hB
                  exact (ih _ hlt_m).2.1 Lt3 o3'' _ (List.cons_ne_nil _ _) hR4 le_rfl hB2
            | succ z3' =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z3', o3) :: Lt3)),
                  (0, false) :: (0, false) :: R)) (by
                simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN,
                  normHeadR]) ?_
              refine acc_of_step (s' := (.mAR, (0, 0) :: (0, 0) :: (0, 0) :: push1L (push1L ((z3', o3) :: Lt3)),
                  normHeadR R)) (by
                cases R with
                | nil => exact absurd rfl hRne
                | cons _ _ =>
                  simp [stepBox, isExitState, stepMacro, stepFromSD0, push0L, push10L_eq_cons_00,
                    push1LN_10]) ?_
              have hltB : PolyLt (sNorm false R (evalTop ((0, 0) :: (0, 0) :: push1L (push1L ((z3', o3) :: Lt3))))) B :=
                polyLt_of_le_of_lt (sNorm_false_le_true_add1 R _)
                  (polyLt_of_lt_of_le
                    (sNorm_lt_sSD0_of_w1 true R.length R le_rfl hR _ _
                      (w1_00_00_push1L2_add1_lt_4w_00_z1 z3' o3 Lt3))
                    hB)
              exact acc_mAR_of_normHeadR ((hDrain R hR).1 _ hltB)
        | succ o2' =>
          refine stepBox_mBL_1_succ_step o2' Lt2 ((0, false) :: (0, false) :: R) ?_
          simp only [normHeadR_cons_cons]
          have hR3 : NoBigTrue ((0, false) :: (0, false) :: (0, false) :: R) :=
            ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h,
              ⟨fun h => Bool.noConfusion h, hR⟩⟩⟩
          have hs3 : ∀ x, sNorm true ((0, false) :: (0, false) :: (0, false) :: R) x =
              sSD0 true R (pStep 1 4 5 x) := by
            intro x
            cases R with
            | nil => exact absurd rfl hRne
            | cons _ _ => rfl
          rw [evalTop_cons_ne00 0 (o2' + 1) (Or.inr (by omega))] at hB
          cases o2' with
          | zero =>
            have hlt_m : mblMeasure ((0, 0) :: Lt2) < n := by
              simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
            have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, false) :: R)
                (evalTop Lt2)) B := by
              rw [hs3]
              have hlt1 : PolyLt (pStep 1 4 5 (evalTop Lt2)) (pStep 1 4 4 (evalPair 0 1 (evalTop Lt2))) :=
                polyLt_trans (polyLt_pAddNat _ (by omega))
                  (pStep_1_4_5_cB1_add1_lt_4w_evalPair_0_1 (evalTop Lt2))
              exact polyLe_trans (Or.inr (sSD0_mono_lt true R hlt1)) hB
            exact (ih _ hlt_m).1 Lt2 _ (List.cons_ne_nil _ _) hR3 le_rfl hB2
          | succ o2'' =>
            have hlt_m : mblMeasure ((0, o2'' + 1) :: Lt2) < n := by
              simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
            have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, false) :: R)
                (apply0d00 (evalTop Lt2) o2'')) B := by
              rw [hs3]
              have hlt1 : PolyLt (pStep 1 4 5 (apply0d00 (evalTop Lt2) o2''))
                  (pStep 1 4 4 (evalPair 0 (o2'' + 2) (evalTop Lt2))) :=
                polyLt_trans (polyLt_pAddNat _ (by omega))
                  (pStep_1_4_5_apply0d00_add1_lt_4w_evalPair_0 o2'' (evalTop Lt2))
              exact polyLe_trans (Or.inr (sSD0_mono_lt true R hlt1)) hB
            exact (ih _ hlt_m).2.1 Lt2 o2'' _ (List.cons_ne_nil _ _) hR3 le_rfl hB2
      | succ z2' =>
        refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z2', o2) :: Lt2)), (0, false) :: R)) (by
          cases R with
          | nil => exact absurd rfl hRne
          | cons _ _ =>
            simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN, normHeadR]) ?_
        rw [evalTop_cons_ne00 (z2' + 1) o2 (Or.inl (by omega))] at hB
        have hltB : PolyLt (sSD0 false R (evalTop (push1L (push1L ((z2', o2) :: Lt2))))) B :=
          polyLt_of_le_of_lt (sSD0_false_le_true_add1 R _)
            (polyLt_of_lt_of_le (sSD0_mono_lt true R
              (evalTop_push1L2_add_lt_4w_evalPair_z1 1 z2' o2 Lt2)) hB)
        exact (hDrain R hR).2.1 _ hltB
  -- 4. Prove cZ1T
  have hZ1T : ∀ Lt R, R ≠ [] → NoBigTrue R → mblMeasure ((1, 0) :: Lt) ≤ n →
      PolyLe (sNorm true R (pStep 1 4 4 (evalTop Lt))) B →
      Acc StepBoxRel (.mBL, (1, 0) :: Lt, (0, true) :: R) := by
    intro Lt R hRne hR hmeas hB
    cases Lt with
    | nil => exact acc_of_none (by simp [stepBox, isExitState])
    | cons q Lt2 =>
      refine stepBox_mBL_1_0_step (List.cons_ne_nil q Lt2) ((0, true) :: R) ?_
      have hnorm : normHeadR ((0, true) :: R) = (0, true) :: R := by
        cases R with
        | nil => exact absurd rfl hRne
        | cons _ _ => rfl
      rw [hnorm]
      rcases q with ⟨z2, o2⟩
      simp only [push0L]
      cases z2 with
      | zero =>
        cases o2 with
        | zero =>
          cases Lt2 with
          | nil => exact acc_of_none (by simp [stepBox, isExitState])
          | cons q3 Lt3 =>
            refine stepBox_mBL_1_0_step (List.cons_ne_nil q3 Lt3) ((0, false) :: (0, true) :: R) ?_
            simp only [normHeadR_cons_cons]
            rcases q3 with ⟨z3, o3⟩
            simp only [push0L]
            cases z3 with
            | zero =>
              cases o3 with
              | zero =>
                have hlt_m : mblMeasure ((1, 0) :: Lt3) < n := by
                  simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                have hBz : PolyLe (sSD0 true ((0, false) :: (0, true) :: R)
                    (pStep 1 4 4 (evalTop Lt3))) B := by
                  rw [evalTop_cons_00_00] at hB
                  have hs : sSD0 true ((0, false) :: (0, true) :: R) (pStep 1 4 4 (evalTop Lt3)) =
                      sNorm true R (pAddNat (pStep 1 4 5 (pStep 1 4 4 (evalTop Lt3))) 1) := by
                    cases R with
                    | nil => exact absurd rfl hRne
                    | cons _ _ => rfl
                  rw [hs]
                  exact polyLe_trans (Or.inr (sNorm_mono_lt true R
                    (pAddNat_16w2_16_lt_16w2_20 (evalTop Lt3)))) hB
                exact (ih _ hlt_m).2.2.1 Lt3 ((0, false) :: (0, true) :: R) (List.cons_ne_nil _ _)
                  ⟨fun h => Bool.noConfusion h, ⟨fun _ => rfl, hR⟩⟩ le_rfl hBz
              | succ o3' =>
                refine stepBox_mBL_1_succ_step o3' Lt3 ((0, false) :: (0, false) :: (0, true) :: R) ?_
                simp only [normHeadR_cons_cons]
                have hR4 : NoBigTrue ((0, false) :: (0, false) :: (0, false) :: (0, true) :: R) :=
                  ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h,
                    ⟨fun h => Bool.noConfusion h, ⟨fun _ => rfl, hR⟩⟩⟩⟩
                have hs4 : ∀ x, sNorm true ((0, false) :: (0, false) :: (0, false) :: (0, true) :: R) x =
                    sNorm true R (pStep 2 4 12 (pStep 1 4 5 x)) := by
                  intro x
                  cases R with
                  | nil => exact absurd rfl hRne
                  | cons _ _ => rfl
                rw [evalTop_cons_00_ne00 0 (o3' + 1) (Or.inr (by omega)),
                  evalTop_cons_ne00 0 (o3' + 1) (Or.inr (by omega))] at hB
                cases o3' with
                | zero =>
                  have hlt_m : mblMeasure ((0, 0) :: Lt3) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, false) :: (0, true) :: R)
                      (evalTop Lt3)) B := by
                    rw [hs4]
                    exact polyLe_trans (Or.inr (sNorm_mono_lt true R
                      (pStep_2_4_12_pStep_1_4_5_lt_16w3_evalPair_0_1 (evalTop Lt3)))) hB
                  exact (ih _ hlt_m).1 Lt3 _ (List.cons_ne_nil _ _) hR4 le_rfl hB2
                | succ o3'' =>
                  have hlt_m : mblMeasure ((0, o3'' + 1) :: Lt3) < n := by
                    simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
                  have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, false) :: (0, true) :: R)
                      (apply0d00 (evalTop Lt3) o3'')) B := by
                    rw [hs4]
                    exact polyLe_trans (Or.inr (sNorm_mono_lt true R
                      (pStep_2_4_12_pStep_1_4_5_apply0d00_lt_16w3_evalPair_0 o3'' (evalTop Lt3)))) hB
                  exact (ih _ hlt_m).2.1 Lt3 o3'' _ (List.cons_ne_nil _ _) hR4 le_rfl hB2
            | succ z3' =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z3', o3) :: Lt3)),
                  (0, false) :: (0, true) :: R)) (by
                simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN,
                  normHeadR]) ?_
              refine acc_of_step (s' := stepFromSD0 ((1, 0) :: push1L (push1L ((z3', o3) :: Lt3))) 0 true R) (by
                simp [stepBox, isExitState, stepMacro, push0L]) ?_
              let v := pStep 1 1 1 (evalTop ((0, 0) :: (z3' + 1, o3) :: Lt3))
              have hdeg : effDeg (evalTop ((1, 0) :: push1L (push1L ((z3', o3) :: Lt3)))) + 2 ≤ effDeg v := by
                have heq := evalTop_cons_10 (push1L (push1L ((z3', o3) :: Lt3)))
                have hdeq : effDeg (evalTop ((1, 0) :: push1L (push1L ((z3', o3) :: Lt3)))) =
                    effDeg (pAddNat (evalTop (push1L (push1L ((z3', o3) :: Lt3)))) 1) :=
                  Nat.le_antisymm (effDeg_le_of_polyLe (Or.inl heq))
                    (effDeg_le_of_polyLe (Or.inl (fun k => (heq k).symm)))
                have h1 := effDeg_00_00_push1L2_lt_4w_00_z1 z3' o3 Lt3
                rw [evalTop_cons_00_00, effDeg_pStep_145, effDeg_pStep_144] at h1
                rw [hdeq, effDeg_pAddNat]
                simp only [v, effDeg_pStep_111]
                omega
              have hvlt : PolyLt (sNorm false R v) B :=
                polyLt_of_le_of_lt (sNorm_false_le_true_add1 R v)
                  (polyLt_of_lt_of_le (sNorm_mono_lt true R
                    (pAddNat_pStep_lt_pStep (by omega) (by omega) (by omega) _)) hB)
              exact (hDrain R hR).2.2.2.1 _ v (List.cons_ne_nil _ _) hdeg hvlt
        | succ o2' =>
          refine stepBox_mBL_1_succ_step o2' Lt2 ((0, false) :: (0, true) :: R) ?_
          simp only [normHeadR_cons_cons]
          have hR3 : NoBigTrue ((0, false) :: (0, false) :: (0, true) :: R) :=
            ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h, ⟨fun _ => rfl, hR⟩⟩⟩
          have hs3 : ∀ x, sNorm true ((0, false) :: (0, false) :: (0, true) :: R) x =
              sNorm true R (pAddNat (pStep 1 4 5 x) 1) := by
            intro x
            cases R with
            | nil => exact absurd rfl hRne
            | cons _ _ => rfl
          rw [evalTop_cons_ne00 0 (o2' + 1) (Or.inr (by omega))] at hB
          cases o2' with
          | zero =>
            have hlt_m : mblMeasure ((0, 0) :: Lt2) < n := by
              simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
            have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, true) :: R)
                (evalTop Lt2)) B := by
              rw [hs3]
              exact polyLe_trans (Or.inr (sNorm_mono_lt true R
                (pStep_1_4_5_cB1_add1_lt_4w_evalPair_0_1 (evalTop Lt2)))) hB
            exact (ih _ hlt_m).1 Lt2 _ (List.cons_ne_nil _ _) hR3 le_rfl hB2
          | succ o2'' =>
            have hlt_m : mblMeasure ((0, o2'' + 1) :: Lt2) < n := by
              simp only [mblMeasure, sumZO, List.length_cons] at hmeas ⊢; omega
            have hB2 : PolyLe (sNorm true ((0, false) :: (0, false) :: (0, true) :: R)
                (apply0d00 (evalTop Lt2) o2'')) B := by
              rw [hs3]
              exact polyLe_trans (Or.inr (sNorm_mono_lt true R
                (pStep_1_4_5_apply0d00_add1_lt_4w_evalPair_0 o2'' (evalTop Lt2)))) hB
            exact (ih _ hlt_m).2.1 Lt2 o2'' _ (List.cons_ne_nil _ _) hR3 le_rfl hB2
      | succ z2' =>
        refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z2', o2) :: Lt2)), (0, true) :: R)) (by
          cases R with
          | nil => exact absurd rfl hRne
          | cons _ _ =>
            simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN, normHeadR]) ?_
        refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: push1L (push1L ((z2', o2) :: Lt2)), normHeadR R)) (by
          cases R with
          | nil => exact absurd rfl hRne
          | cons _ _ =>
            simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
        rw [evalTop_cons_ne00 (z2' + 1) o2 (Or.inl (by omega))] at hB
        have hlt2 : PolyLt (pAddNat (evalTop ((1, 0) :: push1L (push1L ((z2', o2) :: Lt2)))) 1)
            (pStep 1 4 4 (evalPair (z2' + 1) o2 (evalTop Lt2))) := by
          have heq1 := evalTop_cons_10 (push1L (push1L ((z2', o2) :: Lt2)))
          have heq2 : PolyEq (pAddNat (evalTop ((1, 0) :: push1L (push1L ((z2', o2) :: Lt2)))) 1)
              (pAddNat (evalTop (push1L (push1L ((z2', o2) :: Lt2)))) 2) := by
            intro k
            simp only [pCoeff_pAddNat, heq1 k]
            split_ifs <;> omega
          exact polyLt_of_eq_of_lt heq2 (evalTop_push1L2_add_lt_4w_evalPair_z1 2 z2' o2 Lt2)
        have hltB : PolyLt (sNorm false R (evalTop ((1, 0) :: push1L (push1L ((z2', o2) :: Lt2))))) B :=
          polyLt_of_le_of_lt (sNorm_false_le_true_add1 R _)
            (polyLt_of_lt_of_le (sNorm_mono_lt true R hlt2) hB)
        exact acc_mAR_of_normHeadR ((hDrain R hR).1 _ hltB)
  exact ⟨hB1, hSF, hZ1, hZ1T⟩

/-! ### Top-level `c4b_acc`, `wMAR`, arbitrary-state `mAR/mBL/mCR`, and `stepBox_terminates` -/

theorem c4b_acc : ∀ Lt : List (ℕ × ℕ), Acc StepBoxRel (.mAR, (0, 0) :: Lt, []) := by
  have hmain : ∀ B : List ℕ, ∀ Lt : List (ℕ × ℕ), evalTop Lt = B →
      Acc StepBoxRel (.mAR, (0, 0) :: Lt, []) := by
    intro B0
    refine wf_polyLt.induction (C := fun B => ∀ Lt : List (ℕ × ℕ), evalTop Lt = B → Acc StepBoxRel (.mAR, (0, 0) :: Lt, [])) B0 (fun B ih => ?_)
    intro Lt hEq
    subst hEq
    have hC4b : ∀ Lt', PolyLt (evalTop Lt') (evalTop Lt) → Acc StepBoxRel (.mAR, (0, 0) :: Lt', []) :=
      fun Lt' hlt => ih (evalTop Lt') hlt Lt' rfl
    refine acc_of_step (s' := (.mBL, (1, 1) :: Lt, [])) (by
      simp [stepBox, isExitState, stepMacro, push0L, push1L]) ?_
    refine acc_of_step (s' := (.mCR, (0, 0) :: Lt, [(0, false)])) (by
      simp [stepBox, isExitState, stepMacro, peel1L, normHeadR]) ?_
    refine acc_of_step (s' := (.mBL, (0, 0) :: Lt, [(0, false)])) (by
      simp [stepBox, isExitState, stepMacro, normHeadR]) ?_
    exact (sweepMBL_4way (evalTop Lt) hC4b (mblMeasure ((0, 0) :: Lt))).1 Lt [(0, false)]
      (List.cons_ne_nil _ _) ⟨fun h => Bool.noConfusion h, trivial⟩ le_rfl (polyLe_refl _)
  exact fun Lt => hmain (evalTop Lt) Lt rfl

theorem mAR_empty_acc (L : List (ℕ × ℕ)) : Acc StepBoxRel (.mAR, L, []) := by
  have hC4b : ∀ (B : List ℕ) (Lt' : List (ℕ × ℕ)), PolyLt (evalTop Lt') B →
      Acc StepBoxRel (.mAR, (0, 0) :: Lt', []) := fun _ Lt' _ => c4b_acc Lt'
  cases L with
  | nil =>
    refine acc_of_step (s' := (.mBL, [(1, 0)], [])) (by
      simp [stepBox, isExitState, stepMacro, push0L, push1L]) ?_
    exact acc_of_none (by simp [stepBox, isExitState])
  | cons p Lt =>
    rcases p with ⟨z, o⟩
    cases z with
    | zero =>
      cases o with
      | zero => exact c4b_acc Lt
      | succ o' =>
        refine acc_of_step (s' := (.mBL, (1, o' + 2) :: Lt, [])) (by
          simp [stepBox, isExitState, stepMacro, push0L, push1L]) ?_
        refine stepBox_mBL_1_succ_step (o' + 1) Lt [] ?_
        simp only [normHeadR]
        let B := sNorm true [(0, false)] (apply0d00 (evalTop Lt) o')
        exact (sweepMBL_4way B (hC4b B) (mblMeasure ((0, o' + 1) :: Lt))).2.1 Lt o' [(0, false)]
          (List.cons_ne_nil _ _) ⟨fun h => Bool.noConfusion h, trivial⟩ le_rfl (polyLe_refl B)
    | succ z' =>
      refine acc_of_step (s' := (.mBL, (1, 0) :: (z', o) :: Lt, [])) (by
        simp [stepBox, isExitState, stepMacro, push0L, push1L]) ?_
      refine stepBox_mBL_1_0_step (List.cons_ne_nil (z', o) Lt) [] ?_
      simp only [normHeadR, push0L]
      cases z' with
      | succ z'' =>
        refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z'', o) :: Lt)), [])) (by
          simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN]) ?_
        exact c4b_acc _
      | zero =>
        cases o with
        | succ o' =>
          refine stepBox_mBL_1_succ_step o' Lt [(0, false)] ?_
          simp only [normHeadR]
          cases o' with
          | zero =>
            let B := sNorm true [(0, false), (0, false)] (evalTop Lt)
            exact (sweepMBL_4way B (hC4b B) (mblMeasure ((0, 0) :: Lt))).1 Lt
              [(0, false), (0, false)] (List.cons_ne_nil _ _)
              ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h, trivial⟩⟩
              le_rfl (polyLe_refl B)
          | succ o'' =>
            let B := sNorm true [(0, false), (0, false)] (apply0d00 (evalTop Lt) o'')
            exact (sweepMBL_4way B (hC4b B) (mblMeasure ((0, o'' + 1) :: Lt))).2.1 Lt o''
              [(0, false), (0, false)] (List.cons_ne_nil _ _)
              ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h, trivial⟩⟩
              le_rfl (polyLe_refl B)
        | zero =>
          cases Lt with
          | nil => exact acc_of_none (by simp [stepBox, isExitState])
          | cons q Lt2 =>
            refine stepBox_mBL_1_0_step (List.cons_ne_nil q Lt2) [(0, false)] ?_
            simp only [normHeadR, push0L]
            rcases q with ⟨z2, o2⟩
            cases z2 with
            | succ z2' =>
              refine acc_of_step (s' := (.mAR, (0, 0) :: push1L (push1L ((z2', o2) :: Lt2)), [(0, false)])) (by
                simp [stepBox, isExitState, stepMacro, stepFromSD0, push10L_eq_cons_00, push1LN,
                  normHeadR]) ?_
              refine acc_of_step (s' := (.mAR, (0, 0) :: (1, 0) :: push1L (push1L ((z2', o2) :: Lt2)), [])) (by
                simp [stepBox, isExitState, stepMacro, push0L, push10L_eq_cons_00]) ?_
              exact c4b_acc _
            | zero =>
              cases o2 with
              | zero =>
                let B := sSD0 true [(0, false)] (pStep 1 4 4 (evalTop Lt2))
                exact (sweepMBL_4way B (hC4b B) (mblMeasure ((1, 0) :: Lt2))).2.2.1 Lt2
                  [(0, false)] (List.cons_ne_nil _ _) ⟨fun h => Bool.noConfusion h, trivial⟩
                  le_rfl (polyLe_refl B)
              | succ o2' =>
                refine stepBox_mBL_1_succ_step o2' Lt2 [(0, false), (0, false)] ?_
                simp only [normHeadR_cons_cons]
                cases o2' with
                | zero =>
                  let B := sNorm true [(0, false), (0, false), (0, false)] (evalTop Lt2)
                  exact (sweepMBL_4way B (hC4b B) (mblMeasure ((0, 0) :: Lt2))).1 Lt2
                    [(0, false), (0, false), (0, false)] (List.cons_ne_nil _ _)
                    ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h,
                      ⟨fun h => Bool.noConfusion h, trivial⟩⟩⟩ le_rfl (polyLe_refl B)
                | succ o2'' =>
                  let B := sNorm true [(0, false), (0, false), (0, false)] (apply0d00 (evalTop Lt2) o2'')
                  exact (sweepMBL_4way B (hC4b B) (mblMeasure ((0, o2'' + 1) :: Lt2))).2.1 Lt2 o2''
                    [(0, false), (0, false), (0, false)] (List.cons_ne_nil _ _)
                    ⟨fun h => Bool.noConfusion h, ⟨fun h => Bool.noConfusion h,
                      ⟨fun h => Bool.noConfusion h, trivial⟩⟩⟩ le_rfl (polyLe_refl B)

def wMAR : List (ℕ × Bool) → ℕ
  | [] => 0
  | (d, true) :: R => 2 * d + 30 + wMAR R
  | (d, false) :: R => 2 * d + 20 + wMAR R

theorem wMAR_normHeadR_le (R : List (ℕ × Bool)) : wMAR (normHeadR R) ≤ wMAR R := by
  rcases R with _ | ⟨⟨d, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp [normHeadR, wMAR]

theorem mAR_any_acc : ∀ R : List (ℕ × Bool), ∀ L : List (ℕ × ℕ), Acc StepBoxRel (.mAR, L, R) := by
  have hmain : ∀ w : ℕ, ∀ R : List (ℕ × Bool), wMAR R ≤ w →
      ∀ L : List (ℕ × ℕ), Acc StepBoxRel (.mAR, L, R) := by
    intro w0
    refine Nat.strongRecOn w0 (fun w ih => ?_)
    intro R hw L
    cases R with
    | nil => exact mAR_empty_acc L
    | cons p Rt =>
      rcases p with ⟨d, b⟩
      cases d with
      | succ d' => exact acc_of_none (by simp [stepBox, isExitState, stepMacro])
      | zero =>
        cases Rt with
        | nil =>
          refine acc_of_step (s' := (.mAR, push10L (push0L L), [])) (by
            simp [stepBox, isExitState, stepMacro]) ?_
          exact mAR_empty_acc _
        | cons p2 Rt2 =>
          cases b with
          | true =>
            refine acc_of_step (s' := (.mAR, push10L (push0L L), normHeadR (p2 :: Rt2))) (by
              simp [stepBox, isExitState, stepMacro]) ?_
            have hle := wMAR_normHeadR_le (p2 :: Rt2)
            exact ih (wMAR (normHeadR (p2 :: Rt2))) (by simp only [wMAR] at hw; omega) _ le_rfl _
          | false =>
            rcases p2 with ⟨d2, b2⟩
            refine acc_of_step (s' := stepFromSD0 (push0L L) d2 b2 Rt2) (by
              simp [stepBox, isExitState, stepMacro]) ?_
            cases Rt2 with
            | nil => exact mAR_empty_acc _
            | cons p3 Rt3 =>
              cases b2 with
              | false =>
                simp only [stepFromSD0]
                have hle := wMAR_normHeadR_le (p3 :: Rt3)
                exact ih (wMAR (normHeadR (p3 :: Rt3))) (by simp only [wMAR] at hw; omega) _ le_rfl _
              | true =>
                rcases p3 with ⟨d3, b3⟩
                cases d3 with
                | succ d3' =>
                  simp only [stepFromSD0]
                  refine acc_of_step (s' := (.mAR, push10L (push1LN 2 (push0L (push1LN d2 (push0L L)))),
                      normHeadR (normHeadR ((d3', b3) :: Rt3)))) (by
                    cases hnr : normHeadR ((d3', b3) :: Rt3) with
                    | nil => exact absurd hnr (normHeadR_ne_nil (List.cons_ne_nil _ _))
                    | cons r Rr => simp [stepBox, isExitState, stepMacro, stepFromSD0]) ?_
                  rw [normHeadR_normHeadR]
                  have hle := wMAR_normHeadR_le ((d3', b3) :: Rt3)
                  have hlt : wMAR (normHeadR ((d3', b3) :: Rt3)) < w := by
                    cases b3 <;> simp only [wMAR] at hw hle ⊢ <;> omega
                  exact ih _ hlt _ le_rfl _
                | zero =>
                  cases Rt3 with
                  | nil =>
                    simp only [stepFromSD0]
                    refine acc_of_step (s' := (.mAR, push10L (push1LN 2 (push0L (push1LN d2 (push0L L)))), [])) (by
                      simp [stepBox, isExitState, stepMacro, stepFromSD0]) ?_
                    exact mAR_empty_acc _
                  | cons p4 Rt4 =>
                    cases b3 with
                    | false =>
                      simp only [stepFromSD0]
                      have hle := wMAR_normHeadR_le (p4 :: Rt4)
                      have hlt : wMAR ((0, false) :: (1, true) :: normHeadR (p4 :: Rt4)) < w := by
                        simp only [wMAR] at hw ⊢; omega
                      exact ih _ hlt _ le_rfl _
                    | true =>
                      refine stepBox_4step_macro (push0L L) d2 p4 Rt4 ?_
                      have hle := wMAR_normHeadR_le (p4 :: Rt4)
                      have hlt : wMAR ((0, false) :: normHeadR (p4 :: Rt4)) < w := by
                        simp only [wMAR] at hw ⊢; omega
                      exact ih _ hlt _ le_rfl _
  exact fun R L => hmain (wMAR R) R le_rfl L

theorem stepFromSD0_any_acc (L0 : List (ℕ × ℕ)) (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) :
    Acc StepBoxRel (stepFromSD0 L0 d b Rt) := by
  cases b with
  | false =>
    cases Rt with
    | nil => exact mAR_any_acc _ _
    | cons _ _ => exact mAR_any_acc _ _
  | true =>
    cases Rt with
    | nil => exact mAR_any_acc _ _
    | cons p3 Rt3 =>
      rcases p3 with ⟨d3, b3⟩
      cases d3 with
      | succ d3' => exact mAR_any_acc _ _
      | zero =>
        cases Rt3 with
        | nil => exact mAR_any_acc _ _
        | cons p4 Rt4 =>
          cases b3 with
          | false => exact mAR_any_acc _ _
          | true =>
            exact stepBox_4step_macro L0 d p4 Rt4 (mAR_any_acc _ _)

theorem mBL_any_acc : ∀ L : List (ℕ × ℕ), ∀ R : List (ℕ × Bool), Acc StepBoxRel (.mBL, L, R) := by
  have hmain : ∀ n : ℕ, ∀ L : List (ℕ × ℕ), mblMeasure L ≤ n →
      ∀ R : List (ℕ × Bool), Acc StepBoxRel (.mBL, L, R) := by
    intro n0
    refine Nat.strongRecOn n0 (fun n ih => ?_)
    intro L hn R
    cases L with
    | nil => exact acc_of_none (by simp [stepBox, isExitState])
    | cons p Lt =>
      rcases p with ⟨z, o⟩
      cases z with
      | zero =>
        cases o with
        | zero =>
          cases Lt with
          | nil => exact acc_of_none (by simp [stepBox, isExitState])
          | cons q Lt2 =>
            rcases q with ⟨z2, o2⟩
            cases z2 with
            | zero =>
              refine acc_of_step (s' := (.mAR, peel1L o2 Lt2, push100R R)) (by
                simp [stepBox, isExitState, stepMacro]) ?_
              exact mAR_any_acc _ _
            | succ z2' =>
              cases R with
              | nil =>
                refine acc_of_step (s' := (.mBL, push0L (push1L ((z2', o2) :: Lt2)), [])) (by
                  simp [stepBox, isExitState, stepMacro]) ?_
                have hlt : mblMeasure (push0L (push1L ((z2', o2) :: Lt2))) < n := by
                  cases z2' <;> simp only [push1L, push0L, mblMeasure, sumZO, List.length_cons] at hn ⊢ <;> omega
                exact ih _ hlt _ le_rfl []
              | cons r Rt =>
                refine acc_of_step (s' := (.mCR, (z2', o2) :: Lt2, (0, true) :: normHeadR (r :: Rt))) (by
                  simp [stepBox, isExitState, stepMacro]) ?_
                refine acc_of_step (s' := (.mBL, (z2', o2) :: Lt2, normHeadR ((0, true) :: normHeadR (r :: Rt)))) (by
                  simp [stepBox, isExitState, stepMacro]) ?_
                have hlt : mblMeasure ((z2', o2) :: Lt2) < n := by
                  simp only [mblMeasure, sumZO, List.length_cons] at hn ⊢; omega
                exact ih _ hlt _ le_rfl _
        | succ o' =>
          cases Lt with
          | nil => exact acc_of_none (by simp [stepBox, isExitState])
          | cons q Lt2 =>
            rcases q with ⟨z2, o2⟩
            cases z2 with
            | zero =>
              refine acc_of_step (s' := (.mAR, peel1L o2 Lt2,
                  (0, false) :: normHeadR ((o', false) :: normHeadR R))) (by
                simp [stepBox, isExitState, stepMacro, stepFromSF0]) ?_
              exact mAR_any_acc _ _
            | succ z2' =>
              refine acc_of_step (s' := (.mCR, (z2', o2) :: Lt2,
                  (0, false) :: normHeadR ((o', false) :: normHeadR R))) (by
                simp [stepBox, isExitState, stepMacro, stepFromSF0]) ?_
              refine acc_of_step (s' := (.mBL, (z2', o2) :: Lt2,
                  normHeadR ((0, false) :: normHeadR ((o', false) :: normHeadR R)))) (by
                simp [stepBox, isExitState, stepMacro]) ?_
              have hlt : mblMeasure ((z2', o2) :: Lt2) < n := by
                simp only [mblMeasure, sumZO, List.length_cons] at hn ⊢; omega
              exact ih _ hlt _ le_rfl _
      | succ z' =>
        cases z' with
        | zero =>
          cases o with
          | zero =>
            cases Lt with
            | nil => exact acc_of_none (by simp [stepBox, isExitState])
            | cons q Lt2 =>
              refine stepBox_mBL_1_0_step (List.cons_ne_nil q Lt2) R ?_
              have hlt : mblMeasure (push0L (q :: Lt2)) < n := by
                rcases q with ⟨z2, o2⟩
                simp only [push0L, mblMeasure, sumZO, List.length_cons] at hn ⊢; omega
              exact ih _ hlt _ le_rfl _
          | succ o' =>
            refine stepBox_mBL_1_succ_step o' Lt R ?_
            have hlt : mblMeasure ((0, o') :: Lt) < n := by
              simp only [mblMeasure, sumZO, List.length_cons] at hn ⊢; omega
            exact ih _ hlt _ le_rfl _
        | succ z'' =>
          cases R with
          | nil =>
            refine acc_of_step (s' := (.mCR, (z'', o) :: Lt, [])) (by
              simp [stepBox, isExitState, stepMacro]) ?_
            refine acc_of_step (s' := (.mAR, push10L (push1L ((z'', o) :: Lt)), [])) (by
              simp [stepBox, isExitState, stepMacro]) ?_
            exact mAR_any_acc _ _
          | cons r Rt =>
            rcases r with ⟨d, b⟩
            refine acc_of_step (s' := stepFromSD0 (push1L ((z'', o) :: Lt)) d b Rt) (by
              simp [stepBox, isExitState, stepMacro]) ?_
            exact stepFromSD0_any_acc _ d b Rt
  exact fun L R => hmain (mblMeasure L) L le_rfl R

/-- Every single-excursion `stepBox` transition sequence terminates in finite time. -/
theorem stepBox_terminates (s : MacroState) : Acc StepBoxRel s := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR => exact mAR_any_acc R L
  | mBL => exact mBL_any_acc L R
  | mCR =>
    cases L with
    | nil => exact acc_of_none (by simp [stepBox, isExitState])
    | cons p Lt =>
      cases R with
      | nil =>
        refine acc_of_step (s' := (.mAR, push10L (push1L (p :: Lt)), [])) (by
          simp [stepBox, isExitState, stepMacro]) ?_
        exact mAR_any_acc _ _
      | cons r Rt =>
        refine acc_of_step (s' := (.mBL, p :: Lt, normHeadR (r :: Rt))) (by
          simp [stepBox, isExitState, stepMacro]) ?_
        exact mBL_any_acc _ _


theorem macro_drains_of_acc (s : MacroState) (hacc : Acc StepBoxRel s) :
    ∃ cfg', ((evalMacro s) [target_tm]⊢* cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction hacc with
  | intro s _ ih =>
    cases hex : isExitState s with
    | true =>
      rcases exit_state_reaches_seg s hex with ⟨s', hvs, hst⟩
      exact ⟨evalCfg s', hst, Or.inl ⟨s', hvs, rfl⟩⟩
    | false =>
      rcases macro_step_or_halt s.1 s.2.1 s.2.2 with ⟨m', L', R', hsm, hplus⟩ | ⟨cfgH, hplus, hh⟩
      · have hbox : StepBoxRel (m', L', R') s := by
          simp only [StepBoxRel, stepBox, hex, Bool.false_eq_true, ↓reduceIte, hsm]
        rcases ih (m', L', R') hbox with ⟨cfg', hstar, hout⟩
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar hplus) hstar, hout⟩
      · exact ⟨cfgH, stepPlus_stepStar hplus, Or.inr hh⟩

theorem finish_from_macro (c0 : Cfg (Fin 2) (Fin 6)) (m : MacroMode)
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool))
    (h0 : c0 [target_tm]⊢⁺ evalMacroCfg m L R) :
    ∃ cfg', (c0 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases macro_drains_of_acc (m, L, R) (stepBox_terminates (m, L, R)) with ⟨cfgM, hstar, hout⟩
  exact ⟨cfgM, stepPlus_stepStar_stepPlus h0 hstar, hout⟩

theorem step_mB1_to_mD1 (d : ℕ) (ts : List RTok) :
    (evalCfg (.mB1, d, ts)) [target_tm]⊢⁺ evalCfg (.mD1, 0, .t10 :: addOnes d ts) := by
  have hbody : prependOnes 0 (encToks (.t10 :: addOnes d ts)) =
      ((1 : Fin 2) >> (0 : Fin 2) >> prependOnes d (encToks ts)) := by
    rw [prependOnes, encToks, ← prependOnes_encToks_eq]
    rfl
  simp only [evalCfg, hbody, default_head, default_tail]
  execute

theorem step_mB2_to_mD1 (d : ℕ) (ts : List RTok) :
    (evalCfg (.mB2, d, ts)) [target_tm]⊢⁺ evalCfg (.mD1, 0, .t100 :: addOnes d ts) := by
  have hbody : prependOnes 0 (encToks (.t100 :: addOnes d ts)) =
      ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> prependOnes d (encToks ts)) := by
    rw [prependOnes, encToks, ← prependOnes_encToks_eq]
    rfl
  simp only [evalCfg, hbody, default_head, default_tail]
  execute

theorem step_mD1_t10 (ts : List RTok) :
    (evalCfg (.mD1, 0, .t10 :: ts)) [target_tm]⊢⁺
      evalMacroCfg .mAR (stripT100 [(0, 0), (0, 1)] ts).1
        (toPairs 0 (stripT100 [(0, 0), (0, 1)] ts).2) := by
  have h1 : (evalCfg (.mD1, 0, .t10 :: ts)) [target_tm]⊢⁺
      ((encLeft [(0, 0), (0, 1)]) {{sB}}> encToks ts) := by
    simp only [evalCfg, prependOnes, encToks, rTokWord, encLeft, lWord, oWord,
      ListBlank.append, zero_cons_default, default_head, default_tail]
    execute
  have h2 := sweep_t100_prefix ts [(0, 0), (0, 1)]
  have h3 := prependOnes_encToks_eq_encRight (stripT100 [(0, 0), (0, 1)] ts).2 0
  rw [prependOnes] at h3
  dsimp only [evalMacroCfg]
  rw [← h3]
  exact stepPlus_stepStar_stepPlus h1 h2

/-- Initial Blank-Left configuration `(mB2, 0, [.t100, .t1])` reached in 24 steps from the blank tape. -/
def s₀ : SegState := (.mB2, 0, [.t100, .t1])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [s₀, evalCfg, prependOnes, encToks, rTokWord, ListBlank.append]
  simp only [default_head, default_tail]
  execute; execute; execute; execute

theorem segmented_step_sound (s : SegState) (_ : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, d, ts⟩
  cases m with
  | mB1 =>
    exact ⟨evalCfg (.mD1, 0, .t10 :: addOnes d ts), step_mB1_to_mD1 d ts,
      Or.inl ⟨(.mD1, 0, .t10 :: addOnes d ts), trivial, rfl⟩⟩
  | mB2 =>
    exact ⟨evalCfg (.mD1, 0, .t100 :: addOnes d ts), step_mB2_to_mD1 d ts,
      Or.inl ⟨(.mD1, 0, .t100 :: addOnes d ts), trivial, rfl⟩⟩
  | mD1 =>
    rcases d with _ | d'
    · rcases ts with _ | ⟨_ | _ | _, rest⟩
      · have h0 : (evalCfg (.mD1, 0, [])) [target_tm]⊢⁺
            evalMacroCfg .mAR [(0, 0), (0, 0)] [] := by
          simp only [evalCfg, prependOnes, encToks, evalMacroCfg, encLeft, encRight,
            lWord, oWord, ListBlank.append, zero_cons_default, default_head, default_tail]
          execute
        exact finish_from_macro _ _ _ _ h0
      · have hR := prependOnes_encToks_eq_encRight (.t1 :: rest) 0
        cases hp : toPairs 0 (.t1 :: rest) with
        | nil =>
          have h0 : (evalCfg (.mD1, 0, .t1 :: rest)) [target_tm]⊢⁺
              evalMacroCfg .mAR [(0, 0), (0, 0)] [] := by
            simp only [evalCfg, hR, hp, evalMacroCfg, encLeft, encRight, lWord, oWord,
              ListBlank.append, zero_cons_default, default_head, default_tail]
            execute
          exact finish_from_macro _ _ _ _ h0
        | cons kb Rt =>
          have h1 : (evalCfg (.mD1, 0, .t1 :: rest)) [target_tm]⊢⁺
              ⟨some sF, ⟨0, encLeft [(0, 0)], encRight (kb :: Rt)⟩⟩ := by
            simp only [evalCfg, hR, hp, encLeft, lWord, oWord, ListBlank.append,
              zero_cons_default, default_head, default_tail]
            execute
          have h2 := stepPlus_trans h1 (step_fromSD0 [(0, 0)] kb.1 kb.2 Rt)
          exact finish_from_macro _ _ _ _ h2
      · exact finish_from_macro _ _ _ _ (step_mD1_t10 rest)
      · have hR := prependOnes_encToks_eq_encRight (.t100 :: rest) 0
        have hp : toPairs 0 (.t100 :: rest) = (0, true) :: toPairs 0 rest := rfl
        have h1 : (evalCfg (.mD1, 0, .t100 :: rest)) [target_tm]⊢⁺
            ⟨some sF, ⟨0, encLeft [(0, 0)], encRight ((0, true) :: toPairs 0 rest)⟩⟩ := by
          simp only [evalCfg, hR, hp, encLeft, lWord, oWord, ListBlank.append,
            zero_cons_default, default_head, default_tail]
          execute
        have h2 := stepPlus_trans h1 (step_fromSD0 [(0, 0)] 0 true (toPairs 0 rest))
        exact finish_from_macro _ _ _ _ h2
    · have hR := prependOnes_encToks_eq_encRight ts (d' + 1)
      cases hp : toPairs (d' + 1) ts with
      | nil =>
        have h0 : (evalCfg (.mD1, d' + 1, ts)) [target_tm]⊢⁺
            evalMacroCfg .mAR [(0, 0), (0, 0)] [] := by
          simp only [evalCfg, hR, hp, evalMacroCfg, encLeft, encRight, lWord, oWord,
            ListBlank.append, zero_cons_default, default_head, default_tail]
          execute
        exact finish_from_macro _ _ _ _ h0
      | cons kb Rt =>
        have h1 : (evalCfg (.mD1, d' + 1, ts)) [target_tm]⊢⁺
            ⟨some sF, ⟨0, encLeft [(0, 0)], encRight (kb :: Rt)⟩⟩ := by
          simp only [evalCfg, hR, hp, encLeft, lWord, oWord, ListBlank.append,
            zero_cons_default, default_head, default_tail]
          execute
        have h2 := stepPlus_trans h1 (step_fromSD0 [(0, 0)] kb.1 kb.2 Rt)
        exact finish_from_macro _ _ _ _ h2

theorem segmented_system_closed :
    ∀ s : SegState, ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound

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
    ⟨[.mB1, .mB2, .mD1], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LE_0RCHHH_1RD0LA_1RE0RB_0LA0LF_0LD1LF
