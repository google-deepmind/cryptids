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
# Busy Beaver Machine `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open BusyBeaver

/-- Four boundary modes for `target_tm` (`<{{C}}` and `{{B}}>` with optional leading `0` on `L`). -/
inductive SegMode where
  | mCL
  | mCL0
  | mBR
  | mBR0
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Unary `1`-run stack word `1^(d+1) ++ [0]`, forbidding `[0, 0, 1]`. -/
def sWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: sWord d

/-- Right-folded unary `1`-run stack encoding. -/
def encStack : List ℕ → zB
  | [] => default
  | d :: xs => (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> encStack xs)

/-- Increments the top `1`-run of a stack (creating `[0]` on an empty half-tape). -/
def bumpStack : List ℕ → List ℕ
  | [] => [0]
  | d :: xs => (d + 1) :: xs

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Every non-last entry of the left stack is even (`a % 2 = 0`). -/
def EvenNonLast : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a % 2 = 0 ∧ EvenNonLast (b :: xs)

/-- Non-last head entry is odd (`a % 2 = 1`) and all deeper non-last entries are even. -/
def OddHeadEvenTail : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a % 2 = 1 ∧ EvenNonLast (b :: xs)

def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .mCL => EvenNonLast s.2.1.tail
  | .mCL0 => EvenNonLast s.2.1
  | .mBR => OddHeadEvenTail s.2.1
  | .mBR0 => EvenNonLast s.2.1

/-- Three-region left half-tape: active `[1]` counter `.reg`, separator `.gadget`, and stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.2.1 with
  | [] => []
  | d :: Lt => [.reg [1] (d + 1), .gadget [0], .finWord (Lt.map sWord)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map sWord)]

theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  induction n with
  | zero => simp [prependOnes]
  | succ k ih =>
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc,
      ListBlank.append_cons, ListBlank.append_nil, ih]
    rfl

theorem sWord_append_eq (d : ℕ) (t : zB) :
    sWord d +> t = (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> t) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sWord, List.cons_append, ListBlank.append_cons]
    change (1 : Fin 2) >> (sWord d +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> t)
    rw [ih]

theorem evalSegmentedHalf_sWord :
    ∀ xs : List ℕ, evalSegmentedHalf [.finWord (xs.map sWord)] = encStack xs
  | [] => by simp [encStack, evalSegmentedHalf, evalSegRegion]
  | d :: rest => by
    have ih := evalSegmentedHalf_sWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, encStack, sWord_append_eq]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encStack s.2.1 := by
  rcases s with ⟨_, _ | ⟨d, Lt⟩, _⟩
  · simp [segsL, encStack, evalSegmentedHalf]
  · simp only [segsL, evalSegmentedHalf, evalSegRegion]
    change (([1] : List (Fin 2)) ^ (d + 1)) +>
      (([0] : List (Fin 2)) +> evalSegmentedHalf [.finWord (Lt.map sWord)]) =
      (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> encStack Lt)
    rw [ListBlank.append_cons, ListBlank.append_nil, evalSegmentedHalf_sWord, ones_pow_append]
    rfl

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encStack s.2.2 :=
  evalSegmentedHalf_sWord s.2.2

theorem noFactor_001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ j ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encStack :
    ∀ xs : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encStack xs)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | [d] => by
    simp only [encStack, ListBlank.cons_zero_default]
    exact noFactor_001_prependOnes (d + 1) default
      (WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide))
  | d :: d2 :: rest => by
    have ih := noFactor_001_encStack (d2 :: rest)
    have ht0 : (encStack (d2 :: rest)).nth 0 = 1 :=
      WordRunStack.nth_cons_zero 1 _
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> encStack (d2 :: rest)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ ih 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, ht0]; decide)
    exact noFactor_001_prependOnes (d + 1) _ h0

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun s _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encStack s.2.1)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun s _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_encStack s.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨_, _ | ⟨d, Lt⟩, _⟩ <;> simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  match s.1 with
  | .mCL => (encStack s.2.1) <{{(2 : Fin 6)}} (encStack s.2.2)
  | .mCL0 => ((0 : Fin 2) >> encStack s.2.1) <{{(2 : Fin 6)}} (encStack s.2.2)
  | .mBR => (encStack s.2.1) {{(1 : Fin 6)}}> (encStack s.2.2)
  | .mBR0 => ((0 : Fin 2) >> encStack s.2.1) {{(1 : Fin 6)}}> (encStack s.2.2)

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
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mCL0 =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mBR0 =>
    refine ⟨1, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

theorem cons_1_encStack (xs : List ℕ) :
    (1 : Fin 2) >> encStack xs = encStack (bumpStack xs) := by
  rcases xs with _ | ⟨d, rest⟩
  · simp only [encStack, bumpStack, prependOnes, ListBlank.cons_zero_default]
  · rfl

theorem evenNonLast_tail {x : ℕ} {xs : List ℕ} (h : EvenNonLast (x :: xs)) :
    EvenNonLast xs := by
  rcases xs with _ | ⟨y, ys⟩
  · trivial
  · exact h.2

theorem oddHead_to_evenTail {L : List ℕ} (h : OddHeadEvenTail L) :
    EvenNonLast L.tail := by
  rcases L with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · trivial
  · trivial
  · exact h.2

theorem oddHead_bump_bump {L : List ℕ} (h : OddHeadEvenTail L) :
    OddHeadEvenTail (bumpStack (bumpStack L)) := by
  rcases L with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · trivial
  · trivial
  · exact ⟨by have := h.1; omega, h.2⟩

theorem oddHead_cons_one {L : List ℕ} (h : EvenNonLast L) :
    OddHeadEvenTail (1 :: L) := by
  rcases L with _ | ⟨b, xs⟩
  · trivial
  · exact ⟨rfl, h⟩

theorem evenNonLast_bump {L : List ℕ} (h : OddHeadEvenTail L) :
    EvenNonLast (bumpStack L) := by
  rcases L with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · trivial
  · trivial
  · exact ⟨by have := h.1; omega, h.2⟩

theorem evenNonLast_cons_zero {L : List ℕ} (h : EvenNonLast L) :
    EvenNonLast (0 :: L) := by
  rcases L with _ | ⟨b, xs⟩
  · trivial
  · exact ⟨rfl, h⟩

theorem oddHead_succ_cons {b : ℕ} {Lt : List ℕ} (h : EvenNonLast (b :: Lt)) :
    OddHeadEvenTail ((b + 1) :: Lt) := by
  rcases Lt with _ | ⟨c, xs⟩
  · trivial
  · exact ⟨by have := h.1; omega, h.2⟩

theorem evenNonLast_pred2_cons {a b : ℕ} {Lt : List ℕ} (h : EvenNonLast ((a + 2) :: b :: Lt)) :
    EvenNonLast (a :: b :: Lt) :=
  ⟨by have := h.1; omega, h.2⟩

def s₀ : SegState := (.mBR, [0], [])

theorem init_reaches_segmented_system : ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  dsimp only [s₀, evalCfg, encStack, prependOnes]
  bb_steps

theorem step_CL_nil_halts (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mCL, [], R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨some 5, ⟨0, default, (0 : Fin 2) >> encStack R⟩⟩, ?_, by bb_halt⟩
  dsimp only [evalCfg, encStack]
  bb_steps

theorem step_CL_0_nil (R : List ℕ) :
    (evalCfg (.mCL, [0], R)) [target_tm]⊢⁺ evalCfg (.mCL0, [0], bumpStack R) := by
  dsimp only [evalCfg]
  rw [← cons_1_encStack]
  dsimp only [encStack, prependOnes]
  bb_steps

theorem step_CL_0_0 (Lt R : List ℕ) :
    (evalCfg (.mCL, 0 :: 0 :: Lt, R)) [target_tm]⊢⁺ evalCfg (.mCL0, Lt, 1 :: R) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_CL_0_succ (a2 : ℕ) (Lt R : List ℕ) :
    (evalCfg (.mCL, 0 :: (a2 + 1) :: Lt, R)) [target_tm]⊢⁺
      evalCfg (.mCL, a2 :: Lt, 1 :: R) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_CL_succ (a : ℕ) (Lt R : List ℕ) :
    (evalCfg (.mCL, (a + 1) :: Lt, R)) [target_tm]⊢⁺
      evalCfg (.mCL, a :: Lt, bumpStack R) := by
  dsimp only [evalCfg]
  rw [← cons_1_encStack]
  dsimp only [encStack, prependOnes]
  bb_steps

theorem step_CL0_nil_halts (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mCL0, [], R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨some 5, ⟨0, default, (0 : Fin 2) >> encStack R⟩⟩, ?_, by bb_halt⟩
  dsimp only [evalCfg, encStack]
  bb_steps

theorem step_CL0_0_nil (R : List ℕ) :
    (evalCfg (.mCL0, [0], R)) [target_tm]⊢⁺ evalCfg (.mBR, [0], 0 :: R) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_CL0_1_nil (R : List ℕ) :
    (evalCfg (.mCL0, [1], R)) [target_tm]⊢⁺ evalCfg (.mBR, [], 0 :: R) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_CL0_0_cons (b : ℕ) (Lt R : List ℕ) :
    (evalCfg (.mCL0, 0 :: b :: Lt, R)) [target_tm]⊢⁺
      evalCfg (.mBR, (b + 1) :: Lt, 0 :: R) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_CL0_ge2 (a : ℕ) (Lt R : List ℕ) :
    (evalCfg (.mCL0, (a + 2) :: Lt, R)) [target_tm]⊢⁺
      evalCfg (.mBR0, a :: Lt, 0 :: R) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

def modeBR : Bool → SegMode
  | false => .mBR
  | true => .mBR0

theorem step_BR_nil (L : List ℕ) :
    (evalCfg (.mBR, L, [])) [target_tm]⊢⁺ evalCfg (.mCL, L, [0]) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_BR0_nil (L : List ℕ) :
    (evalCfg (.mBR0, L, [])) [target_tm]⊢⁺ evalCfg (.mCL0, L, [0]) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_BR_0 (L Rt : List ℕ) :
    (evalCfg (.mBR, L, 0 :: Rt)) [target_tm]⊢⁺
      evalCfg (.mBR, bumpStack (bumpStack L), Rt) := by
  dsimp only [evalCfg]
  rw [← cons_1_encStack, ← cons_1_encStack]
  dsimp only [encStack, prependOnes]
  bb_steps

theorem step_BR0_0 (L Rt : List ℕ) :
    (evalCfg (.mBR0, L, 0 :: Rt)) [target_tm]⊢⁺
      evalCfg (.mBR, 1 :: L, Rt) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_BR_1 (L Rt : List ℕ) :
    (evalCfg (.mBR, L, 1 :: Rt)) [target_tm]⊢⁺
      evalCfg (.mCL0, bumpStack L, bumpStack Rt) := by
  dsimp only [evalCfg]
  rw [← cons_1_encStack, ← cons_1_encStack]
  dsimp only [encStack, prependOnes]
  bb_steps

theorem step_BR0_1 (L Rt : List ℕ) :
    (evalCfg (.mBR0, L, 1 :: Rt)) [target_tm]⊢⁺
      evalCfg (.mCL0, 0 :: L, bumpStack Rt) := by
  dsimp only [evalCfg]
  rw [← cons_1_encStack]
  dsimp only [encStack, prependOnes]
  bb_steps

theorem step_BR_ge2 (d : ℕ) (L Rt : List ℕ) :
    (evalCfg (.mBR, L, (d + 2) :: Rt)) [target_tm]⊢⁺
      evalCfg (.mBR0, bumpStack L, d :: Rt) := by
  dsimp only [evalCfg]
  rw [← cons_1_encStack]
  dsimp only [encStack, prependOnes]
  bb_steps

theorem step_BR0_ge2 (d : ℕ) (L Rt : List ℕ) :
    (evalCfg (.mBR0, L, (d + 2) :: Rt)) [target_tm]⊢⁺
      evalCfg (.mBR0, 0 :: L, d :: Rt) := by
  dsimp only [evalCfg, encStack, prependOnes]
  bb_steps

theorem step_BR_sweep (R : List ℕ) (z0 : Bool) (L : List ℕ)
    (hv : ValidSeg (modeBR z0, L, R)) :
    ∃ cfg', ((evalCfg (modeBR z0, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing z0 L with
  | nil =>
    cases z0 with
    | false =>
      exact ⟨evalCfg (.mCL, L, [0]), step_BR_nil L,
        Or.inl ⟨(.mCL, L, [0]), oddHead_to_evenTail hv, rfl⟩⟩
    | true =>
      exact ⟨evalCfg (.mCL0, L, [0]), step_BR0_nil L,
        Or.inl ⟨(.mCL0, L, [0]), hv, rfl⟩⟩
  | cons d Rt ih =>
    rcases d with _ | _ | d
    · cases z0 with
      | false =>
        rcases ih false (bumpStack (bumpStack L)) (oddHead_bump_bump hv) with ⟨cfg', hp, hpost⟩
        exact ⟨cfg', ReachesPlus.trans (step_BR_0 L Rt) hp, hpost⟩
      | true =>
        rcases ih false (1 :: L) (oddHead_cons_one hv) with ⟨cfg', hp, hpost⟩
        exact ⟨cfg', ReachesPlus.trans (step_BR0_0 L Rt) hp, hpost⟩
    · cases z0 with
      | false =>
        exact ⟨evalCfg (.mCL0, bumpStack L, bumpStack Rt), step_BR_1 L Rt,
          Or.inl ⟨(.mCL0, bumpStack L, bumpStack Rt), evenNonLast_bump hv, rfl⟩⟩
      | true =>
        exact ⟨evalCfg (.mCL0, 0 :: L, bumpStack Rt), step_BR0_1 L Rt,
          Or.inl ⟨(.mCL0, 0 :: L, bumpStack Rt), evenNonLast_cons_zero hv, rfl⟩⟩
    · cases z0 with
      | false =>
        exact ⟨evalCfg (.mBR0, bumpStack L, d :: Rt), step_BR_ge2 d L Rt,
          Or.inl ⟨(.mBR0, bumpStack L, d :: Rt), evenNonLast_bump hv, rfl⟩⟩
      | true =>
        exact ⟨evalCfg (.mBR0, 0 :: L, d :: Rt), step_BR0_ge2 d L Rt,
          Or.inl ⟨(.mBR0, 0 :: L, d :: Rt), evenNonLast_cons_zero hv, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L R : List ℕ) (hv : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCL =>
    rcases L with _ | ⟨_ | a, Lt⟩
    · rcases step_CL_nil_halts R with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    · rcases Lt with _ | ⟨_ | a2, Lt2⟩
      · exact ⟨evalCfg (.mCL0, [0], bumpStack R), step_CL_0_nil R,
          Or.inl ⟨(.mCL0, [0], bumpStack R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL0, Lt2, 1 :: R), step_CL_0_0 Lt2 R,
          Or.inl ⟨(.mCL0, Lt2, 1 :: R), evenNonLast_tail hv, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, a2 :: Lt2, 1 :: R), step_CL_0_succ a2 Lt2 R,
          Or.inl ⟨(.mCL, a2 :: Lt2, 1 :: R), evenNonLast_tail hv, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, a :: Lt, bumpStack R), step_CL_succ a Lt R,
        Or.inl ⟨(.mCL, a :: Lt, bumpStack R), hv, rfl⟩⟩
  | mCL0 =>
    rcases L with _ | ⟨_ | _ | a, Lt⟩
    · rcases step_CL0_nil_halts R with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    · rcases Lt with _ | ⟨b, Lt2⟩
      · exact ⟨evalCfg (.mBR, [0], 0 :: R), step_CL0_0_nil R,
          Or.inl ⟨(.mBR, [0], 0 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBR, (b + 1) :: Lt2, 0 :: R), step_CL0_0_cons b Lt2 R,
          Or.inl ⟨(.mBR, (b + 1) :: Lt2, 0 :: R), oddHead_succ_cons hv.2, rfl⟩⟩
    · rcases Lt with _ | ⟨b, Lt2⟩
      · exact ⟨evalCfg (.mBR, [], 0 :: R), step_CL0_1_nil R,
          Or.inl ⟨(.mBR, [], 0 :: R), trivial, rfl⟩⟩
      · exact absurd hv.1 (by decide)
    · rcases Lt with _ | ⟨b, Lt2⟩
      · exact ⟨evalCfg (.mBR0, [a], 0 :: R), step_CL0_ge2 a [] R,
          Or.inl ⟨(.mBR0, [a], 0 :: R), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBR0, a :: b :: Lt2, 0 :: R), step_CL0_ge2 a (b :: Lt2) R,
          Or.inl ⟨(.mBR0, a :: b :: Lt2, 0 :: R), evenNonLast_pred2_cons hv, rfl⟩⟩
  | mBR => exact step_BR_sweep R false L hv
  | mBR0 => exact step_BR_sweep R true L hv

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hv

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
    ⟨[.mCL, .mCL0, .mBR, .mBR0], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA
