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
# Busy Beaver Machine `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter
open BusyBeaver

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Five directed boundary modes of `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`. -/
inductive SegMode where
  | mAR
  | mBR
  | mDL
  | mAL
  | mEL
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Prepends `k` leading `0`-blocks (`zWord 0 = [1]`) onto a zero-run stack. -/
def zeroBlocks : ℕ → List ℕ → List ℕ
  | 0, Rs => Rs
  | k + 1, Rs => 0 :: zeroBlocks k Rs

/-- Zero-run codeword `z ↦ 0^z ++ [1]`. -/
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

/-- Direct right-folded zero-run stack encoding on `ListBlank (Fin 2)`. -/
def encZs : List ℕ → zB
  | [] => default
  | z :: Zs => prependZeros z ((1 : Fin 2) >> encZs Zs)

abbrev SegState := SegMode × ℕ × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Left stack invariant bounding zero-runs by `z ≤ 2` (`NoFactor [0, 0, 0, 1]`). -/
def ValidLs : List ℕ → Prop
  | [] => True
  | 0 :: rest => ValidLs rest
  | 1 :: rest => ValidLs rest
  | 2 :: rest => ValidLs rest
  | (_ + 3) :: _ => False

/-- Right stack invariant forbidding `[0, 0, 1, 1, 0]` (`(d + 2) :: 0 :: []` and `(d + 2) :: 0 :: (y + 1) :: _`). -/
def ValidRs : List ℕ → Prop
  | [] => True
  | 0 :: rest => ValidRs rest
  | 1 :: rest => ValidRs rest
  | (_ + 2) :: [] => True
  | (_ + 2) :: (y + 1) :: rest => ValidRs ((y + 1) :: rest)
  | (_ + 2) :: 0 :: [] => False
  | (_ + 2) :: 0 :: (_ + 1) :: _ => False
  | (_ + 2) :: 0 :: 0 :: rest => ValidRs (0 :: 0 :: rest)

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mAR, k, Ls, Rs) => k = 0 ∧ ValidLs Ls ∧ ValidRs Rs ∧ (Ls = [] ∨ ∃ l L', Ls = (l + 1) :: L')
  | (.mBR, k, Ls, Rs) => k = 0 ∧ ValidLs Ls ∧ ValidRs Rs ∧ (∃ L', Ls = 0 :: L')
  | (.mDL, k, Ls, Rs) => 1 ≤ k ∧ ValidLs Ls ∧ ValidRs Rs
  | (.mAL, k, Ls, Rs) =>
      k = 0 ∧ ValidLs Ls ∧ ValidRs Rs ∧ ((∃ r R', Rs = (r + 1) :: R') ∨ (∃ R', Rs = 0 :: 0 :: R'))
  | (.mEL, k, Ls, Rs) =>
      k = 0 ∧ ValidLs Ls ∧ ValidRs Rs ∧
        ((∃ r R', Rs = 0 :: (r + 1) :: R') ∨ (∃ R', Rs = 0 :: 0 :: 0 :: R'))

/-- Left half-tape `0^z 1` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map zWord)]

/-- Two-region right half-tape: leading `[1]^k` unary sweep run `.reg` plus `0^z 1` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.2.map zWord)]

theorem prependOnes_cons_right (k : ℕ) (t : zB) :
    prependOnes k ((1 : Fin 2) >> t) = (1 : Fin 2) >> prependOnes k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependOnes, ih]

theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  induction n generalizing t with
  | zero => simp [prependOnes]
  | succ k ih =>
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc,
      ListBlank.append_cons, ListBlank.append_nil, ih t]
    rfl

theorem prependOnes_encZs (k : ℕ) (Rs : List ℕ) :
    prependOnes k (encZs Rs) = encZs (zeroBlocks k Rs) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependOnes, zeroBlocks, encZs, prependZeros, ih]

theorem validRs_zeroBlocks (k : ℕ) (Rs : List ℕ) (hR : ValidRs Rs) :
    ValidRs (zeroBlocks k Rs) := by
  induction k with
  | zero => exact hR
  | succ _ ih => exact ih

theorem zWord_append (z : ℕ) (t : zB) :
    zWord z +> t = prependZeros z ((1 : Fin 2) >> t) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [zWord, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem evalSegmentedHalf_zWord :
    ∀ Zs : List ℕ, evalSegmentedHalf [.finWord (Zs.map zWord)] = encZs Zs
  | [] => by simp [encZs, evalSegmentedHalf, evalSegRegion]
  | z :: rest => by
    have ih := evalSegmentedHalf_zWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    exact zWord_append z (encZs rest)

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encZs s.2.2.1 := by
  rcases s with ⟨_, _, Ls, _⟩
  exact evalSegmentedHalf_zWord Ls

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependOnes s.2.1 (encZs s.2.2.2) := by
  rcases s with ⟨_, k, _, Rs⟩
  have h1 := evalSegmentedHalf_zWord Rs
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, ones_pow_append]

theorem noFactor_0001_encZs :
    ∀ Ls : List ℕ, ValidLs Ls → WordRunStack.NoFactor [0, 0, 0, 1] (encZs Ls)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | z :: rest, hv => by
    rcases z with _ | _ | _ | _
    · have ih := noFactor_0001_encZs rest hv
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    · have ih := noFactor_0001_encZs rest hv
      have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ ih 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · have ih := noFactor_0001_encZs rest hv
      have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ ih 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      have h01 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
          (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · cases hv

theorem validSeg_validLs (s : SegState) (hv : ValidSeg s) : ValidLs s.2.2.1 := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m <;> exact hv.2.1

theorem validSeg_validRs (s : SegState) (hv : ValidSeg s) : ValidRs s.2.2.2 := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m
  · exact hv.2.2.1
  · exact hv.2.2.1
  · exact hv.2.2
  · exact hv.2.2.1
  · exact hv.2.2.1

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_encZs s.2.2.1 (validSeg_validLs s hv))

theorem validRs_tail : ∀ Rs : List ℕ, ValidRs Rs → ValidRs Rs.tail
  | [], _ => trivial
  | z :: rest, hv => by
    rcases z with _ | _ | _
    · exact hv
    · exact hv
    · rcases rest with _ | ⟨_ | _, rest2⟩
      · trivial
      · rcases rest2 with _ | ⟨_ | _, _⟩
        · cases hv
        · exact hv
        · cases hv
      · exact hv

theorem noFactor_00110_prependZeros_1 (d : ℕ) (v : zB)
    (hv_ok : v.nth 0 = 0 ∨ v.nth 1 = 1)
    (h1v : WordRunStack.NoFactor [0, 0, 1, 1, 0] ((1 : Fin 2) >> v)) :
    WordRunStack.NoFactor [0, 0, 1, 1, 0] (prependZeros (d + 2) ((1 : Fin 2) >> v)) := by
  have h01v : WordRunStack.NoFactor [0, 0, 1, 1, 0] ((0 : Fin 2) >> (1 : Fin 2) >> v) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1, 0] 0 _ h1v 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  induction d with
  | zero =>
    simp only [prependZeros]
    rcases hv_ok with hv0 | hv1
    · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1, 0] 0 _ h01v 3 (by decide)
        (by
          rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, hv0]
          decide)
    · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1, 0] 0 _ h01v 4 (by decide)
        (by
          rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, hv1]
          decide)
  | succ _ ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1, 0] 0 _ ih 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_00110_encZs :
    ∀ Rs : List ℕ, ValidRs Rs → WordRunStack.NoFactor [0, 0, 1, 1, 0] (encZs Rs)
  | [], _ => WordRunStack.noFactor_default [0, 0, 1, 1, 0] 2 (by decide) (by decide)
  | z :: rest, hv => by
    have hrest : ValidRs rest := validRs_tail (z :: rest) hv
    have ih := noFactor_00110_encZs rest hrest
    have h1 : WordRunStack.NoFactor [0, 0, 1, 1, 0] ((1 : Fin 2) >> encZs rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1, 0] 1 _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    rcases z with _ | _ | d
    · exact h1
    · simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1, 0] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · have hv_ok : (encZs rest).nth 0 = 0 ∨ (encZs rest).nth 1 = 1 := by
        rcases rest with _ | ⟨_ | y, rest2⟩
        · exact Or.inl (by simp [encZs])
        · rcases rest2 with _ | ⟨_ | _, rest3⟩
          · cases hv
          · exact Or.inr (by simp [encZs, prependZeros, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero])
          · cases hv
        · exact Or.inl (by simp [encZs, prependZeros, WordRunStack.nth_cons_zero])
      exact noFactor_00110_prependZeros_1 d (encZs rest) hv_ok h1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1, 1, 0]
    (fun s hv => by
      rw [evalSegmentedHalf_segsR, prependOnes_encZs]
      exact noFactor_00110_encZs (zeroBlocks s.2.1 s.2.2.2)
        (validRs_zeroBlocks s.2.1 s.2.2.2 (validSeg_validRs s hv)))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encZs s.2.2.1
  let Rb := prependOnes s.2.1 (encZs s.2.2.2)
  match s.1 with
  | .mAR => Lb {{(0 : Fin 6)}}> Rb
  | .mBR => Lb {{(1 : Fin 6)}}> Rb
  | .mDL => Lb <{{(3 : Fin 6)}} Rb
  | .mAL => Lb <{{(0 : Fin 6)}} Rb
  | .mEL => Lb <{{(4 : Fin 6)}} Rb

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
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mBR, 0, [0], [])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨rfl, trivial, trivial, ⟨[], rfl⟩⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependOnes, encZs, prependZeros]
  execute

/-- Pops the leading bit from a zero-run encoded half-tape `Zs`. -/
def popBitZ : List ℕ → Fin 2 × List ℕ
  | [] => (0, [])
  | 0 :: Zs' => (1, Zs')
  | (z + 1) :: Zs' => (0, z :: Zs')

theorem encZs_unfold (Zs : List ℕ) :
    encZs Zs = (popBitZ Zs).1 >> encZs (popBitZ Zs).2 := by
  rcases Zs with _ | ⟨_ | r, R'⟩
  · simp [encZs, popBitZ]
  · rfl
  · rfl

theorem validRs_popBit (Zs : List ℕ) (hv : ValidRs Zs) : ValidRs (popBitZ Zs).2 := by
  rcases Zs with _ | ⟨_ | _ | _ | d, R'⟩
  · trivial
  · exact hv
  · exact hv
  · exact validRs_tail (2 :: R') hv
  · dsimp only [popBitZ]
    rcases R' with _ | ⟨_ | y, R2⟩
    · trivial
    · rcases R2 with _ | ⟨_ | _, _⟩
      · cases hv
      · exact hv
      · cases hv
    · exact hv

theorem validLs_popBit (Ls : List ℕ) (hv : ValidLs Ls) : ValidLs (popBitZ Ls).2 := by
  rcases Ls with _ | ⟨_ | _ | _ | _, L'⟩
  · trivial
  · exact hv
  · exact hv
  · exact hv
  · cases hv

/-- Macro-step from `.mAR`. -/
def stepAR (Ls Rs : List ℕ) : SegState :=
  if (popBitZ Rs).1 = 1 then
    (.mAL, 0, (popBitZ Ls).2, 1 :: (popBitZ Rs).2)
  else
    (.mBR, 0, 0 :: Ls, (popBitZ Rs).2)

theorem step_AR_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAR, k, Ls, Rs)) :
    ValidSeg (stepAR Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAR Ls Rs)) := by
  rcases hv with ⟨rfl, hL, hR, hLshape⟩
  have hR1 : ValidRs (popBitZ Rs).2 := validRs_popBit Rs hR
  have hLpop0 : (popBitZ Ls).1 = 0 := by
    rcases hLshape with rfl | ⟨l, L', rfl⟩ <;> rfl
  dsimp only [stepAR]
  cases hb : (popBitZ Rs).1 using Fin.cases with
  | zero =>
    simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false]
    refine ⟨⟨rfl, hL, hR1, ⟨Ls, rfl⟩⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Rs, hb]
    dsimp only [encZs, prependZeros]
    execute
  | succ i =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    change ValidSeg (if (1 : Fin 2) = 1 then (.mAL, 0, (popBitZ Ls).2, 1 :: (popBitZ Rs).2) else _) ∧
      ((evalCfg (.mAR, 0, Ls, Rs)) [target_tm]⊢⁺
        evalCfg (if (1 : Fin 2) = 1 then (.mAL, 0, (popBitZ Ls).2, 1 :: (popBitZ Rs).2) else _))
    simp only [ite_true]
    refine ⟨⟨rfl, validLs_popBit Ls hL, hR1, Or.inl ⟨0, (popBitZ Rs).2, rfl⟩⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Rs, hb, encZs_unfold Ls, hLpop0]
    change (((0 : Fin 2) >> encZs (popBitZ Ls).2) {{(0 : Fin 6)}}> ((1 : Fin 2) >> encZs (popBitZ Rs).2))
      [target_tm]⊢⁺
      ((encZs (popBitZ Ls).2) <{{(0 : Fin 6)}} (encZs (1 :: (popBitZ Rs).2)))
    dsimp only [encZs, prependZeros]
    execute

/-- Macro-step from `.mBR` (inlining `C>`, `D>`, `F>`, and `<B`). -/
def stepBR (L_tail Rs : List ℕ) : Option SegState :=
  let p1 := popBitZ Rs
  if p1.1 = 1 then
    some (.mAR, 0, 1 :: L_tail, p1.2)
  else
    let R1 := p1.2
    let p2 := popBitZ R1
    if p2.1 = 1 then
      let R2 := p2.2
      let p3 := popBitZ R2
      if p3.1 = 1 then
        none
      else
        some (.mAR, 0, 2 :: L_tail, R2)
    else
      let R2 := p2.2
      let p3 := popBitZ R2
      if p3.1 = 1 then
        some (.mBR, 0, 0 :: 1 :: L_tail, 0 :: p3.2)
      else
        some (.mDL, 1, 2 :: L_tail, p3.2)

/-- Top-level wrapper for `.mBR` dispatching on `Ls = 0 :: L_tail`. -/
def stepBRFull : List ℕ → List ℕ → Option SegState
  | 0 :: Lt, Rs => stepBR Lt Rs
  | _, _ => none

theorem step_BR_sound (k : ℕ) (Ls Rs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mBR, k, Ls, Rs)) (h : stepBRFull Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨rfl, hL, hR, L_tail, rfl⟩
  have hLt : ValidLs L_tail := hL
  change stepBR L_tail Rs = some s' at h
  dsimp only [stepBR] at h
  have hR1 : ValidRs (popBitZ Rs).2 := validRs_popBit Rs hR
  cases hb1 : (popBitZ Rs).1 using Fin.cases with
  | succ i1 =>
    have hi1 : i1 = 0 := Fin.ext (by omega); subst hi1
    rw [hb1] at h
    change (if (1 : Fin 2) = 1 then some (.mAR, 0, 1 :: L_tail, (popBitZ Rs).2) else _) = some s' at h
    simp only [ite_true, Option.some.injEq] at h
    subst h
    refine ⟨⟨rfl, hLt, hR1, Or.inr ⟨0, L_tail, rfl⟩⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Rs, hb1]
    change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((1 : Fin 2) >> encZs (popBitZ Rs).2)) [target_tm]⊢⁺
      ((encZs (1 :: L_tail)) {{(0 : Fin 6)}}> (encZs (popBitZ Rs).2))
    dsimp only [encZs, prependZeros]
    execute
  | zero =>
    rw [hb1] at h
    simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false] at h
    set R1 := (popBitZ Rs).2
    have hR2 : ValidRs (popBitZ R1).2 := validRs_popBit R1 hR1
    cases hb2 : (popBitZ R1).1 using Fin.cases with
    | succ i2 =>
      have hi2 : i2 = 0 := Fin.ext (by omega); subst hi2
      rw [hb2] at h
      change (if (1 : Fin 2) = 1 then _ else _) = some s' at h
      simp only [ite_true] at h
      set R2 := (popBitZ R1).2
      cases hb3 : (popBitZ R2).1 using Fin.cases with
      | succ i3 =>
        have hi3 : i3 = 0 := Fin.ext (by omega); subst hi3
        rw [hb3] at h
        change (if (1 : Fin 2) = 1 then none else _) = some s' at h
        simp only [ite_true] at h
        cases h
      | zero =>
        rw [hb3] at h
        simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨⟨rfl, hLt, hR2, Or.inr ⟨1, L_tail, rfl⟩⟩, ?_⟩
        dsimp only [evalCfg, prependOnes]
        rw [encZs_unfold Rs, hb1]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encZs R1)) [target_tm]⊢⁺
          ((encZs (2 :: L_tail)) {{(0 : Fin 6)}}> (encZs R2))
        rw [encZs_unfold R1, hb2]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> encZs R2)) [target_tm]⊢⁺
          ((encZs (2 :: L_tail)) {{(0 : Fin 6)}}> (encZs R2))
        rw [encZs_unfold R2, hb3]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}>
          ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encZs (popBitZ R2).2)) [target_tm]⊢⁺
          ((encZs (2 :: L_tail)) {{(0 : Fin 6)}}> ((0 : Fin 2) >> encZs (popBitZ R2).2))
        dsimp only [encZs, prependZeros]
        execute
    | zero =>
      rw [hb2] at h
      simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false] at h
      set R2 := (popBitZ R1).2
      have hR3 : ValidRs (popBitZ R2).2 := validRs_popBit R2 hR2
      cases hb3 : (popBitZ R2).1 using Fin.cases with
      | succ i3 =>
        have hi3 : i3 = 0 := Fin.ext (by omega); subst hi3
        rw [hb3] at h
        change (if (1 : Fin 2) = 1 then some (.mBR, 0, 0 :: 1 :: L_tail, 0 :: (popBitZ R2).2) else _) = some s' at h
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨⟨rfl, hLt, hR3, ⟨1 :: L_tail, rfl⟩⟩, ?_⟩
        dsimp only [evalCfg, prependOnes]
        rw [encZs_unfold Rs, hb1]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encZs R1)) [target_tm]⊢⁺
          ((encZs (0 :: 1 :: L_tail)) {{(1 : Fin 6)}}> (encZs (0 :: (popBitZ R2).2)))
        rw [encZs_unfold R1, hb2]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> encZs R2)) [target_tm]⊢⁺
          ((encZs (0 :: 1 :: L_tail)) {{(1 : Fin 6)}}> (encZs (0 :: (popBitZ R2).2)))
        rw [encZs_unfold R2, hb3]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}>
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encZs (popBitZ R2).2)) [target_tm]⊢⁺
          ((encZs (0 :: 1 :: L_tail)) {{(1 : Fin 6)}}> (encZs (0 :: (popBitZ R2).2)))
        dsimp only [encZs, prependZeros]
        execute
      | zero =>
        rw [hb3] at h
        simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨⟨by omega, hLt, hR3⟩, ?_⟩
        dsimp only [evalCfg, prependOnes]
        rw [encZs_unfold Rs, hb1]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encZs R1)) [target_tm]⊢⁺
          ((encZs (2 :: L_tail)) <{{(3 : Fin 6)}} ((1 : Fin 2) >> encZs (popBitZ R2).2))
        rw [encZs_unfold R1, hb2]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> encZs R2)) [target_tm]⊢⁺
          ((encZs (2 :: L_tail)) <{{(3 : Fin 6)}} ((1 : Fin 2) >> encZs (popBitZ R2).2))
        rw [encZs_unfold R2, hb3]
        change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}>
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encZs (popBitZ R2).2)) [target_tm]⊢⁺
          ((encZs (2 :: L_tail)) <{{(3 : Fin 6)}} ((1 : Fin 2) >> encZs (popBitZ R2).2))
        dsimp only [encZs, prependZeros]
        execute

theorem step_BR_halts (k : ℕ) (Ls Rs : List ℕ)
    (hv : ValidSeg (.mBR, k, Ls, Rs)) (h : stepBRFull Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨rfl, _, _, L_tail, rfl⟩
  change stepBR L_tail Rs = none at h
  dsimp only [stepBR] at h
  cases hb1 : (popBitZ Rs).1 using Fin.cases with
  | succ i1 =>
    have hi1 : i1 = 0 := Fin.ext (by omega); subst hi1
    rw [hb1] at h
    change (if (1 : Fin 2) = 1 then some _ else _) = none at h
    simp only [ite_true] at h
    cases h
  | zero =>
    rw [hb1] at h
    simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false] at h
    set R1 := (popBitZ Rs).2
    cases hb2 : (popBitZ R1).1 using Fin.cases with
    | zero =>
      rw [hb2] at h
      simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false] at h
      set R2 := (popBitZ R1).2
      cases hb3 : (popBitZ R2).1 using Fin.cases with
      | zero =>
        rw [hb3] at h
        simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false] at h
        cases h
      | succ i3 =>
        have hi3 : i3 = 0 := Fin.ext (by omega); subst hi3
        rw [hb3] at h
        change (if (1 : Fin 2) = 1 then some _ else _) = none at h
        simp only [ite_true] at h
        cases h
    | succ i2 =>
      have hi2 : i2 = 0 := Fin.ext (by omega); subst hi2
      rw [hb2] at h
      change (if (1 : Fin 2) = 1 then _ else _) = none at h
      simp only [ite_true] at h
      set R2 := (popBitZ R1).2
      cases hb3 : (popBitZ R2).1 using Fin.cases with
      | zero =>
        rw [hb3] at h
        simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false] at h
        cases h
      | succ i3 =>
        have hi3 : i3 = 0 := Fin.ext (by omega); subst hi3
        refine ⟨((encZs (0 :: 1 :: L_tail)) {{(5 : Fin 6)}}> ((1 : Fin 2) >> encZs (popBitZ R2).2)), ?_, ?_⟩
        · dsimp only [evalCfg, prependOnes]
          rw [encZs_unfold Rs, hb1]
          change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encZs R1)) [target_tm]⊢⁺ _
          rw [encZs_unfold R1, hb2]
          change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> encZs R2)) [target_tm]⊢⁺ _
          rw [encZs_unfold R2, hb3]
          change ((encZs (0 :: L_tail)) {{(1 : Fin 6)}}>
            ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encZs (popBitZ R2).2)) [target_tm]⊢⁺ _
          dsimp only [encZs, prependZeros]
          execute
        · simp [step, target_tm]

/-- Macro-step from `.mDL`. -/
def stepDL (k : ℕ) (Ls Rs : List ℕ) : SegState :=
  if (popBitZ Ls).1 = 1 then
    (.mAL, 0, (popBitZ Ls).2, zeroBlocks (k + 1) Rs)
  else
    (.mDL, k + 1, (popBitZ Ls).2, Rs)

theorem step_DL_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mDL, k, Ls, Rs)) :
    ValidSeg (stepDL k Ls Rs) ∧ ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepDL k Ls Rs)) := by
  rcases hv with ⟨hk, hL, hR⟩
  have hL1 : ValidLs (popBitZ Ls).2 := validLs_popBit Ls hL
  dsimp only [stepDL]
  cases hb : (popBitZ Ls).1 using Fin.cases with
  | zero =>
    simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false]
    refine ⟨⟨by omega, hL1, hR⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Ls, hb]
    execute
  | succ i =>
    have hi : i = 0 := Fin.ext (by omega); subst hi
    rcases Nat.exists_eq_add_of_le hk with ⟨k', rfl⟩
    change ValidSeg (if (1 : Fin 2) = 1 then (.mAL, 0, (popBitZ Ls).2, zeroBlocks (1 + k' + 1) Rs) else _) ∧
      ((evalCfg (.mDL, 1 + k', Ls, Rs)) [target_tm]⊢⁺
        evalCfg (if (1 : Fin 2) = 1 then (.mAL, 0, (popBitZ Ls).2, zeroBlocks (1 + k' + 1) Rs) else _))
    simp only [ite_true]
    have hk_eq : 1 + k' + 1 = (k' + 1) + 1 := by omega
    rw [hk_eq]
    refine ⟨⟨rfl, hL1, validRs_zeroBlocks ((k' + 1) + 1) Rs hR, Or.inr ⟨zeroBlocks k' Rs, rfl⟩⟩, ?_⟩
    dsimp only [evalCfg]
    rw [encZs_unfold Ls, hb, ← prependOnes_encZs ((k' + 1) + 1) Rs]
    have h1k : 1 + k' = k' + 1 := by omega
    rw [h1k]
    change (((1 : Fin 2) >> encZs (popBitZ Ls).2) <{{(3 : Fin 6)}} (prependOnes (k' + 1) (encZs Rs))) [target_tm]⊢⁺
      ((encZs (popBitZ Ls).2) <{{(0 : Fin 6)}} ((1 : Fin 2) >> prependOnes (k' + 1) (encZs Rs)))
    execute

/-- Macro-step from `.mAL`. -/
def stepAL (Ls Rs : List ℕ) : SegState :=
  if (popBitZ Ls).1 = 1 then
    (.mEL, 0, (popBitZ Ls).2, 0 :: Rs)
  else
    (.mBR, 0, 0 :: (popBitZ Ls).2, Rs)

theorem step_AL_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAL, k, Ls, Rs)) :
    ValidSeg (stepAL Ls Rs) ∧ ((evalCfg (.mAL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAL Ls Rs)) := by
  rcases hv with ⟨rfl, hL, hR, hRshape⟩
  have hL1 : ValidLs (popBitZ Ls).2 := validLs_popBit Ls hL
  dsimp only [stepAL]
  cases hb : (popBitZ Ls).1 using Fin.cases with
  | zero =>
    simp only [show ((0 : Fin 2) = 1) = False by decide, ite_false]
    refine ⟨⟨rfl, hL1, hR, ⟨(popBitZ Ls).2, rfl⟩⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Ls, hb]
    dsimp only [encZs, prependZeros]
    execute
  | succ i =>
    have hi : i = 0 := Fin.ext (by omega); subst hi
    change ValidSeg (if (1 : Fin 2) = 1 then (.mEL, 0, (popBitZ Ls).2, 0 :: Rs) else _) ∧
      ((evalCfg (.mAL, 0, Ls, Rs)) [target_tm]⊢⁺
        evalCfg (if (1 : Fin 2) = 1 then (.mEL, 0, (popBitZ Ls).2, 0 :: Rs) else _))
    simp only [ite_true]
    have hEshape : (∃ r R', 0 :: Rs = 0 :: (r + 1) :: R') ∨ (∃ R', 0 :: Rs = 0 :: 0 :: 0 :: R') := by
      rcases hRshape with ⟨r, R', rfl⟩ | ⟨R', rfl⟩
      · exact Or.inl ⟨r, R', rfl⟩
      · exact Or.inr ⟨R', rfl⟩
    refine ⟨⟨rfl, hL1, hR, hEshape⟩, ?_⟩
    dsimp only [evalCfg, prependOnes]
    rw [encZs_unfold Ls, hb]
    change (((1 : Fin 2) >> encZs (popBitZ Ls).2) <{{(0 : Fin 6)}} (encZs Rs)) [target_tm]⊢⁺
      ((encZs (popBitZ Ls).2) <{{(4 : Fin 6)}} (encZs (0 :: Rs)))
    dsimp only [encZs, prependZeros]
    execute

/-- Inductive leftward `E`-sweep over `Ls : List ℕ` (consuming leading `0` blocks = `1` bits on `L`). -/
def stepELoop : List ℕ → ℕ → List ℕ → SegState
  | [], r, Rtail => (.mAL, 0, [], (r + 1) :: Rtail)
  | 0 :: Ls', r, Rtail => stepELoop Ls' (r + 1) Rtail
  | (z + 1) :: Ls', r, Rtail => (.mAL, 0, z :: Ls', (r + 1) :: Rtail)

theorem stepELoop_spec (Ls : List ℕ) (r : ℕ) (Rtail : List ℕ) (hL : ValidLs Ls) :
    ∃ Ls' r', stepELoop Ls r Rtail = (.mAL, 0, Ls', (r' + 1) :: Rtail) ∧ ValidLs Ls' := by
  induction Ls generalizing r with
  | nil => exact ⟨[], r, rfl, trivial⟩
  | cons z Ls'' ih =>
    rcases z with _ | _ | _ | _
    · exact ih (r + 1) hL
    · exact ⟨0 :: Ls'', r, rfl, hL⟩
    · exact ⟨1 :: Ls'', r, rfl, hL⟩
    · cases hL

theorem reach_EL_sweep (Ls : List ℕ) (r : ℕ) (Rtail : List ℕ) :
    ((encZs Ls) <{{(4 : Fin 6)}} (encZs (r :: Rtail))) [target_tm]⊢⁺
      evalCfg (stepELoop Ls r Rtail) := by
  induction Ls generalizing r with
  | nil =>
    dsimp only [stepELoop, evalCfg, prependOnes, encZs, prependZeros]
    execute
  | cons z Ls' ih =>
    rcases z with _ | z
    · have h1 : ((encZs (0 :: Ls')) <{{(4 : Fin 6)}} (encZs (r :: Rtail))) [target_tm]⊢⁺
          ((encZs Ls') <{{(4 : Fin 6)}} (encZs ((r + 1) :: Rtail))) := by
        dsimp only [encZs, prependZeros]
        execute
      exact stepPlus_trans h1 (ih (r + 1))
    · dsimp only [stepELoop, evalCfg, prependOnes, encZs, prependZeros]
      execute

/-- Macro-step from `.mEL`. -/
def stepEL (Ls : List ℕ) : List ℕ → Option SegState
  | r :: Rtail => some (stepELoop Ls r Rtail)
  | [] => none

theorem step_EL_sound (k : ℕ) (Ls Rs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨rfl, hL, hR, hRshape⟩
  rcases hRshape with ⟨r0, R', rfl⟩ | ⟨R', rfl⟩
  · simp only [stepEL, Option.some.injEq] at h
    subst h
    rcases stepELoop_spec Ls 0 ((r0 + 1) :: R') hL with ⟨Ls', r', heq, hLs'⟩
    have hRtail : ValidRs ((r0 + 1) :: R') := hR
    have hRfinal : ValidRs ((r' + 1) :: (r0 + 1) :: R') := by
      rcases r' with _ | d <;> exact hRtail
    refine ⟨?_, reach_EL_sweep Ls 0 ((r0 + 1) :: R')⟩
    rw [heq]
    exact ⟨rfl, hLs', hRfinal, Or.inl ⟨r', (r0 + 1) :: R', rfl⟩⟩
  · simp only [stepEL, Option.some.injEq] at h
    subst h
    rcases stepELoop_spec Ls 0 (0 :: 0 :: R') hL with ⟨Ls', r', heq, hLs'⟩
    have hRtail : ValidRs (0 :: 0 :: R') := hR
    have hRfinal : ValidRs ((r' + 1) :: 0 :: 0 :: R') := by
      rcases r' with _ | d <;> exact hRtail
    refine ⟨?_, reach_EL_sweep Ls 0 (0 :: 0 :: R')⟩
    rw [heq]
    exact ⟨rfl, hLs', hRfinal, Or.inl ⟨r', 0 :: 0 :: R', rfl⟩⟩

theorem step_EL_halts (k : ℕ) (Ls Rs : List ℕ)
    (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, _, _, ⟨r0, R', rfl⟩ | ⟨R', rfl⟩⟩ <;> simp [stepEL] at h

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepAR s.2.2.1 s.2.2.2)
  | .mBR => stepBRFull s.2.2.1 s.2.2.2
  | .mDL => some (stepDL s.2.1 s.2.2.1 s.2.2.2)
  | .mAL => some (stepAL s.2.2.1 s.2.2.2)
  | .mEL => stepEL s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mAR =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_AR_sound k Ls Rs hv
  | mBR => exact step_BR_sound k Ls Rs s' hv h
  | mDL =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_DL_sound k Ls Rs hv
  | mAL =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_AL_sound k Ls Rs hv
  | mEL => exact step_EL_sound k Ls Rs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, k, Ls, Rs⟩
    cases m with
    | mAR => simp [stepMacro] at hsm
    | mBR =>
      rcases step_BR_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mDL => simp [stepMacro] at hsm
    | mAL => simp [stepMacro] at hsm
    | mEL =>
      rcases step_EL_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩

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
    ⟨[.mAR, .mBR, .mDL, .mAL, .mEL], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LBHHH
