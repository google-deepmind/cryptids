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
# Busy Beaver Machine `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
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

/-- Six directed boundary modes of `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`. -/
inductive SegMode where
  | mAR
  | mBR
  | mCL
  | mDL
  | mAL
  | mEL
deriving DecidableEq, Repr

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Prepends `k` leading `1`-blocks (`zWord 1 = [0, 1]`) onto a zero-run stack. -/
def oneBlocks : ℕ → List ℕ → List ℕ
  | 0, Ls => Ls
  | k + 1, Ls => 1 :: oneBlocks k Ls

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

/-- Adjacent-block condition after `2` on the left zero-run stack (`z' ≤ 1`). -/
def okAfterTwo : List ℕ → Bool
  | [] => true
  | 0 :: _ => true
  | 1 :: _ => true
  | (_ + 2) :: _ => false

/-- Left stack invariant bounding zero-runs by `z ≤ 2` (`NoFactor [0, 0, 0, 1]`) and excluding `2 :: 2`. -/
def validLs : List ℕ → Bool
  | [] => true
  | 0 :: rest => validLs rest
  | 1 :: rest => validLs rest
  | 2 :: rest => okAfterTwo rest && validLs rest
  | (_ + 3) :: _ => false

/-- Successor block condition `z' ∈ {0, 2}` required after `z ≥ 3` on the right stack. -/
def goodNext : List ℕ → Bool
  | 0 :: _ => true
  | 2 :: _ => true
  | _ => false

/-- Interior condition after `0` on the right stack: `0 :: 2 :: rest` requires `goodNext rest`. -/
def okAfterZero : List ℕ → Bool
  | 2 :: rest => goodNext rest
  | _ => true

/-- Interior right stack invariant (`NoFactor [0, 0, 0, 1, 0, 1]`, plus `0 :: 2` successor guard). -/
def validRsBody : List ℕ → Bool
  | [] => true
  | 0 :: rest => okAfterZero rest && validRsBody rest
  | 1 :: rest => validRsBody rest
  | 2 :: rest => validRsBody rest
  | (_ + 3) :: rest => goodNext rest && validRsBody rest

/-- Boundary right stack invariant (`NoFactor [0, 0, 0, 1, 0, 1]`). -/
def validRsWeak : List ℕ → Bool
  | [] => true
  | 0 :: rest => validRsBody rest
  | 1 :: rest => validRsBody rest
  | 2 :: rest => validRsBody rest
  | (_ + 3) :: rest => goodNext rest && validRsBody rest

/-- Capped zero-run symbol (`0` = empty, `1` = `0`, `2` = `1`, `3` = `2`, `4` = `3+`). -/
def symCap : ℕ → Fin 5
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ + 3 => 4

/-- Top-2 summary of `Ls`. -/
def headL : List ℕ → Fin 5 × Fin 5
  | [] => (0, 0)
  | [a] => (symCap a, 0)
  | a :: b :: _ => (symCap a, symCap b)

/-- Top-3 summary of `Rs`. -/
def headR : List ℕ → Fin 5 × Fin 5 × Fin 5
  | [] => (0, 0, 0)
  | [a] => (symCap a, 0, 0)
  | [a, b] => (symCap a, symCap b, 0)
  | a :: b :: c :: _ => (symCap a, symCap b, symCap c)

/-- Symbolic `goodNext` check on `Fin 5` (`1` = `0`, `3` = `2`). -/
def gnSym : Fin 5 → Bool
  | 1 => true
  | 3 => true
  | _ => false

/-- Symbolic top-3 check distinguishing `validRsBody` from `validRsWeak`. -/
def validBodySym3 (zr : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (r0, r1, r2) := zr
  (!(r0 == 4) || gnSym r1) &&
  (!(r0 == 1 && r1 == 3) || gnSym r2) &&
  (!(r1 == 4) || gnSym r2)

/-- Mode-indexed boundary invariant over `(k == 0, headL Ls, headR Rs)`. -/
def validHead (m : SegMode) (kZero : Bool) (zl : Fin 5 × Fin 5) (zr : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (l0, l1) := zl
  let (r0, r1, r2) := zr
  match m with
  | .mAR =>
      (l0 == 2 || l0 == 3) &&
      validBodySym3 zr &&
      !(kZero && l0 == 3 && r0 == 1 && r1 == 2 && !gnSym r2)
  | .mBR =>
      kZero &&
      !(zl == (1, 3)) &&
      (!(r0 == 1) ||
        (!(zl == (0, 0) || zl == (2, 3) || l0 == 3) &&
         (!(r1 == 1 && r2 == 2) || l0 == 1))) &&
      (!(r0 == 3 && !gnSym r1) || !(zl == (1, 0) || zl == (1, 2))) &&
      (gnSym r0 || !(zl == (2, 1)))
  | .mCL =>
      kZero &&
      validBodySym3 zr &&
      (!(r0 == 1) || r1 == 1) &&
      (!(r0 == 3 && !gnSym r1 && l0 == 1) || l1 == 1) &&
      (gnSym r0 || !(zl == (2, 1)))
  | .mDL =>
      kZero &&
      r0 == 1 &&
      (!(r1 == 4) || gnSym r2) &&
      (!(r1 == 3 && !gnSym r2) || l0 == 1) &&
      (!(r1 == 1 && r2 == 2) || (l0 == 1 && l1 == 1))
  | .mAL =>
      kZero &&
      (!(r0 == 3 && !gnSym r1) || l0 == 2) &&
      (!(r0 == 2 && !gnSym r1) || !(zl == (1, 0) || zl == (1, 1) || zl == (1, 3))) &&
      (!(r0 == 1 && !gnSym r1) || !(zl == (1, 1)))
  | .mEL =>
      kZero &&
      r0 == 2 &&
      (!(r1 == 4) || gnSym r2) &&
      (!(r1 == 1 && r2 == 2) || l0 == 1)

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg (s : SegState) : Prop :=
  validLs s.2.2.1 = true ∧
  validRsWeak s.2.2.2 = true ∧
  validHead s.1 (s.2.1 == 0) (headL s.2.2.1) (headR s.2.2.2) = true

/-- Two-region left half-tape: leading `[0, 1]^k` sweep run `.reg` plus `0^z 1` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [0, 1] s.2.1, .finWord (s.2.2.1.map zWord)]

/-- Right half-tape `0^z 1` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map zWord)]

theorem zeroOne_pow_encZs :
    ∀ (k : ℕ) (Ls : List ℕ), (([0, 1] : List (Fin 2)) ^ k) +> encZs Ls = encZs (oneBlocks k Ls)
  | 0, Ls => by simp [oneBlocks]
  | k + 1, Ls => by
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc, zeroOne_pow_encZs k Ls]
    rfl

theorem validLs_oneBlocks (k : ℕ) (Ls : List ℕ) (hL : validLs Ls = true) :
    validLs (oneBlocks k Ls) = true := by
  induction k with
  | zero => exact hL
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
    evalSegmentedHalf (segsL s) = encZs (oneBlocks s.2.1 s.2.2.1) := by
  rcases s with ⟨_, k, Ls, _⟩
  have h1 := evalSegmentedHalf_zWord Ls
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, zeroOne_pow_encZs]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encZs s.2.2.2 := by
  rcases s with ⟨_, _, _, Rs⟩
  exact evalSegmentedHalf_zWord Rs

theorem noFactor_0001_encZs :
    ∀ Ls : List ℕ, validLs Ls = true → WordRunStack.NoFactor [0, 0, 0, 1] (encZs Ls)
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
    · simp only [validLs, Bool.and_eq_true] at hv
      have ih := noFactor_0001_encZs rest hv.2
      have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 1 _ ih 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      have h01 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h1 1 (by decide)
          (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · simp [validLs] at hv

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_encZs (oneBlocks s.2.1 s.2.2.1)
        (validLs_oneBlocks s.2.1 s.2.2.1 hv.1))

theorem validRsWeak_of_body (Rs : List ℕ) (hb : validRsBody Rs = true) :
    validRsWeak Rs = true := by
  rcases Rs with _ | ⟨_ | _ | _ | d, rest⟩
  · rfl
  · simp only [validRsBody, Bool.and_eq_true] at hb
    exact hb.2
  · exact hb
  · exact hb
  · exact hb

theorem noFactor_000101_prependZeros_1 (d : ℕ) (v : zB)
    (hv_ok : v.nth 0 = 1 ∨ v.nth 1 = 0)
    (h1v : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((1 : Fin 2) >> v)) :
    WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] (prependZeros (d + 3) ((1 : Fin 2) >> v)) := by
  have h01v : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> v) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h1v 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  have h001v : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> v) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h01v 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  induction d with
  | zero =>
    simp only [prependZeros]
    rcases hv_ok with hv0 | hv1
    · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h001v 4 (by decide)
        (by
          rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, hv0]
          decide)
    · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h001v 5 (by decide)
        (by
          rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, hv1]
          decide)
  | succ _ ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ ih 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)

theorem noFactor_000101_encZs :
    ∀ Rs : List ℕ, validRsWeak Rs = true → WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] (encZs Rs)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 1, 0, 1] 3 (by decide) (by decide)
  | z :: rest, hv => by
    rcases z with _ | _ | _ | d
    · have ih := noFactor_000101_encZs rest (validRsWeak_of_body rest hv)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 1 _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    · have ih := noFactor_000101_encZs rest (validRsWeak_of_body rest hv)
      have h1 : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 1 _ ih 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · have ih := noFactor_000101_encZs rest (validRsWeak_of_body rest hv)
      have h1 : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 1 _ ih 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      have h01 : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h1 1 (by decide)
          (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · simp only [validRsWeak, Bool.and_eq_true] at hv
      have ih := noFactor_000101_encZs rest (validRsWeak_of_body rest hv.2)
      have h1 : WordRunStack.NoFactor [0, 0, 0, 1, 0, 1] ((1 : Fin 2) >> encZs rest) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0, 1] 1 _ ih 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      have hv_ok : (encZs rest).nth 0 = 1 ∨ (encZs rest).nth 1 = 0 := by
        rcases rest with _ | ⟨_ | _ | _ | _, rest2⟩
        · simp [goodNext] at hv
        · exact Or.inl (by simp [encZs, prependZeros, WordRunStack.nth_cons_zero])
        · simp [goodNext] at hv
        · exact Or.inr (by simp [encZs, prependZeros, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero])
        · simp [goodNext] at hv
      exact noFactor_000101_prependZeros_1 d (encZs rest) hv_ok h1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1, 0, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_000101_encZs s.2.2.2 hv.2.1)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encZs (oneBlocks s.2.1 s.2.2.1)
  let Rb := encZs s.2.2.2
  match s.1 with
  | .mAR => Lb {{(0 : Fin 6)}}> Rb
  | .mBR => Lb {{(1 : Fin 6)}}> Rb
  | .mCL => Lb <{{(2 : Fin 6)}} Rb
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
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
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
  ⟨rfl, rfl, rfl⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, oneBlocks, encZs, prependZeros]
  execute

/-- Pops the leading bit (`true` = `1`, `false` = `0`) from a zero-run encoded half-tape `Zs`. -/
def popBitZ : List ℕ → Bool × List ℕ
  | [] => (false, [])
  | 0 :: Zs' => (true, Zs')
  | (z + 1) :: Zs' => (false, z :: Zs')

/-- Pushes a `0` bit onto a zero-run encoded half-tape `Zs` (`[] ↦ []` since `(0 : Fin 2) >> default = default`). -/
def pushZeroZ : List ℕ → List ℕ
  | [] => []
  | z :: Zs' => (z + 1) :: Zs'

theorem encZs_pushZeroZ (Zs : List ℕ) :
    (0 : Fin 2) >> encZs Zs = encZs (pushZeroZ Zs) := by
  rcases Zs with _ | ⟨z, Zs'⟩
  · simp [encZs, pushZeroZ]
  · rfl

theorem validLs_popBit (Ls : List ℕ) (hv : validLs Ls = true) :
    validLs (popBitZ Ls).2 = true := by
  rcases Ls with _ | ⟨_ | _ | _ | _, L'⟩
  · rfl
  · exact hv
  · exact hv
  · simp only [validLs, Bool.and_eq_true] at hv
    exact hv.2
  · simp [validLs] at hv

@[simp]
theorem headL_nil : headL [] = (0, 0) := rfl

@[simp]
theorem headL_cons (x : ℕ) (Ls : List ℕ) :
    headL (x :: Ls) = (symCap x, (headL Ls).1) := by
  rcases Ls with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> rfl

@[simp]
theorem headR_nil : headR [] = (0, 0, 0) := rfl

@[simp]
theorem headR_cons (x : ℕ) (Rs : List ℕ) :
    headR (x :: Rs) = (symCap x, (headR Rs).1, (headR Rs).2.1) := by
  rcases Rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> rfl

theorem headL_validLs (Ls : List ℕ) (hL : validLs Ls = true) :
    (headL Ls).1 ≠ 4 ∧ (headL Ls).2 ≠ 4 ∧ ¬ ((headL Ls).1 = 3 ∧ (headL Ls).2 = 3) := by
  rcases Ls with _ | ⟨_ | _ | _ | _, L1⟩
  · decide
  · rw [headL_cons]; simp only [symCap]
    rcases L1 with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validLs, symCap]
  · rw [headL_cons]; simp only [symCap]
    rcases L1 with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validLs, symCap]
  · simp only [validLs, Bool.and_eq_true] at hL
    rw [headL_cons]; simp only [symCap]
    rcases L1 with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [okAfterTwo, symCap]
  · simp [validLs] at hL

theorem gnSym_of_goodNext (Rs : List ℕ) (h : goodNext Rs = true) :
    gnSym (headR Rs).1 = true := by
  rcases Rs with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, symCap, gnSym]

theorem validRsBody_of_weak_sym3 (Rs : List ℕ) (hw : validRsWeak Rs = true)
    (hs : validBodySym3 (headR Rs) = true) :
    validRsBody Rs = true := by
  rcases Rs with _ | ⟨_ | _ | _ | d, R1⟩
  · rfl
  · simp only [validRsBody, Bool.and_eq_true]
    refine ⟨?_, hw⟩
    rcases R1 with _ | ⟨_ | _ | _ | _, R2⟩
    · rfl
    · rfl
    · rfl
    · rcases R2 with _ | ⟨_ | _ | _ | _, _⟩ <;>
        simp_all [symCap, validBodySym3, gnSym, okAfterZero, goodNext]
    · rfl
  · exact hw
  · exact hw
  · exact hw

theorem validBodySym3_of_body (Rs : List ℕ) (hb : validRsBody Rs = true) :
    validBodySym3 (headR Rs) = true := by
  rcases Rs with _ | ⟨_ | _ | _ | _, R1⟩
  · rfl
  · simp only [validRsBody, Bool.and_eq_true] at hb
    rcases R1 with _ | ⟨_ | _ | _ | _, R2⟩
    · rfl
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · have hgn := gnSym_of_goodNext R2 hb.1
      rw [headR_cons, headR_cons]; simp [validBodySym3, symCap, hgn]
    · simp only [validRsBody, Bool.and_eq_true] at hb
      have hgn := gnSym_of_goodNext R2 hb.2.1
      rw [headR_cons, headR_cons]; simp [validBodySym3, symCap, hgn]
  · simp only [validRsBody] at hb
    rcases R1 with _ | ⟨_ | _ | _ | _, R2⟩
    · rfl
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · simp only [validRsBody, Bool.and_eq_true] at hb
      have hgn := gnSym_of_goodNext R2 hb.1
      rw [headR_cons, headR_cons]; simp [validBodySym3, symCap, hgn]
  · simp only [validRsBody] at hb
    rcases R1 with _ | ⟨_ | _ | _ | _, R2⟩
    · rfl
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap]
    · simp only [validRsBody, Bool.and_eq_true] at hb
      have hgn := gnSym_of_goodNext R2 hb.1
      rw [headR_cons, headR_cons]; simp [validBodySym3, symCap, hgn]
  · simp only [validRsBody, Bool.and_eq_true] at hb
    rcases R1 with _ | ⟨_ | _ | _ | _, R2⟩
    · simp [goodNext] at hb
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap, gnSym]
    · simp [goodNext] at hb
    · rw [headR_cons, headR_cons]; simp [validBodySym3, symCap, gnSym]
    · simp [goodNext] at hb

theorem validRsWeak_pushZeroZ_of_zero_body (R' : List ℕ) (hb : validRsBody (0 :: R') = true) :
    validRsWeak (pushZeroZ R') = true := by
  simp only [validRsBody, Bool.and_eq_true] at hb
  rcases R' with _ | ⟨_ | _ | _ | d, rest⟩
  · rfl
  · have h2 := hb.2
    simp only [validRsBody, Bool.and_eq_true] at h2
    exact h2.2
  · exact hb.2
  · simp only [okAfterZero] at hb
    simp only [pushZeroZ, validRsWeak, Bool.and_eq_true]
    exact ⟨hb.1, hb.2⟩
  · exact hb.2

/-- Macro-step from `.mAR`. -/
def stepAR (k : ℕ) (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Rs
  cond p1.1
    (.mAL, 0, oneBlocks k Ls, pushZeroZ p1.2)
    (let p2 := popBitZ p1.2
     cond p2.1
       (.mAR, k + 1, Ls, p2.2)
       (.mCL, 0, 0 :: oneBlocks k Ls, p1.2))

theorem step_AR_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAR, k, Ls, Rs)) :
    ValidSeg (stepAR k Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAR k Ls Rs)) := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨hL, hRw, hH⟩
  have hLobs : validLs (oneBlocks k Ls) = true := validLs_oneBlocks k Ls hL
  have hRb : validRsBody Rs = true := by
    apply validRsBody_of_weak_sym3 Rs hRw
    have hH' := hH
    simp only [validHead, Bool.and_eq_true] at hH'
    exact hH'.1.2
  have hobs_head : (headL (oneBlocks k Ls)).1 = 2 ∨ (headL (oneBlocks k Ls)).1 = 3 := by
    cases k with
    | zero =>
      dsimp only [oneBlocks]
      have hH' := hH
      simp only [validHead, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hH'
      exact hH'.1.1
    | succ k' =>
      rw [oneBlocks, headL_cons]
      exact Or.inl rfl
  rcases Rs with _ | ⟨_ | _ | d, R'⟩
  · dsimp only [stepAR, popBitZ, cond, ValidSeg]
    refine ⟨⟨hLobs, rfl, ?_⟩, ?_⟩
    · rw [headL_cons]
      rcases hobs_head with ho | ho <;> simp [ho, symCap, validHead, validBodySym3]
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · have hWeak_push : validRsWeak (pushZeroZ R') = true :=
      validRsWeak_pushZeroZ_of_zero_body R' hRb
    simp only [validRsBody, Bool.and_eq_true] at hRb
    dsimp only [stepAR, popBitZ, cond, ValidSeg]
    refine ⟨⟨hLobs, hWeak_push, ?_⟩, ?_⟩
    · rw [headR_cons 0 R'] at hH
      cases k with
      | zero =>
        dsimp only [oneBlocks]
        rcases hobs_head with ho | ho
        · dsimp only [oneBlocks] at ho
          rcases R' with _ | ⟨_ | _ | _ | _, R2⟩
          · simp [pushZeroZ, validHead, ho]
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
        · dsimp only [oneBlocks] at ho
          rcases R' with _ | ⟨_ | _ | _ | _, R2⟩
          · simp [pushZeroZ, validHead, ho]
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
          · rw [headR_cons 1 R2] at hH
            rw [pushZeroZ, headR_cons]; simp only [symCap] at hH ⊢
            revert ho hH
            generalize headL Ls = zl
            generalize (headR R2).1 = a
            generalize (headR R2).2.1 = b
            rcases zl with ⟨l0, l1⟩
            revert l0 l1 a b
            decide
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
          · rw [pushZeroZ, headR_cons]; simp only [symCap]
            revert ho; generalize headL Ls = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
      | succ k' =>
        have ho : (headL (oneBlocks (k' + 1) Ls)).1 = 2 := by
          rw [oneBlocks, headL_cons]; rfl
        rcases R' with _ | ⟨_ | _ | _ | _, R2⟩
        · simp [pushZeroZ, validHead, ho]
        · rw [pushZeroZ, headR_cons]; simp only [symCap]
          revert ho; generalize headL (oneBlocks (k' + 1) Ls) = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
        · rw [pushZeroZ, headR_cons]; simp only [symCap]
          revert ho; generalize headL (oneBlocks (k' + 1) Ls) = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
        · rw [pushZeroZ, headR_cons]; simp only [symCap]
          revert ho; generalize headL (oneBlocks (k' + 1) Ls) = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
        · rw [pushZeroZ, headR_cons]; simp only [symCap]
          revert ho; generalize headL (oneBlocks (k' + 1) Ls) = zl; generalize (headR R2).1 = a; generalize (headR R2).2.1 = b; rcases zl with ⟨l0, l1⟩; revert l0 l1 a b; decide
    · dsimp only [evalCfg]
      rw [← encZs_pushZeroZ R']
      dsimp only [encZs, prependZeros]
      execute
  · simp only [validRsBody] at hRb
    dsimp only [stepAR, popBitZ, cond, ValidSeg]
    refine ⟨⟨hL, validRsWeak_of_body R' hRb, ?_⟩, ?_⟩
    · have hbs : validBodySym3 (headR R') = true := validBodySym3_of_body R' hRb
      have hk1 : (k + 1 == 0) = false := rfl
      rw [hk1]
      simp only [validHead, Bool.and_eq_true] at hH ⊢
      exact ⟨⟨hH.1.1, hbs⟩, rfl⟩
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · rcases d with _ | d'
    · simp only [validRsBody] at hRb
      dsimp only [stepAR, popBitZ, cond, ValidSeg]
      refine ⟨⟨hLobs, hRb, ?_⟩, ?_⟩
      · have hbs : validBodySym3 (headR (1 :: R')) = true := validBodySym3_of_body (1 :: R') hRb
        rw [headL_cons, headR_cons] at *
        simp only [symCap] at *
        revert hobs_head hbs
        generalize (headL (oneBlocks k Ls)).1 = l0'
        generalize (headR R').1 = s0
        generalize (headR R').2.1 = s1
        revert l0' s0 s1
        decide
      · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
        execute
    · simp only [validRsBody, Bool.and_eq_true] at hRb
      have hRb_next : validRsBody ((d' + 2) :: R') = true := by
        rcases d' with _ | d''
        · exact hRb.2
        · simp only [validRsBody, Bool.and_eq_true]
          exact hRb
      have hWeak_next : validRsWeak ((d' + 2) :: R') = true := validRsWeak_of_body ((d' + 2) :: R') hRb_next
      dsimp only [stepAR, popBitZ, cond, ValidSeg]
      refine ⟨⟨hLobs, hWeak_next, ?_⟩, ?_⟩
      · have hbs : validBodySym3 (headR ((d' + 2) :: R')) = true := validBodySym3_of_body ((d' + 2) :: R') hRb_next
        have hgn : gnSym (headR R').1 = true := gnSym_of_goodNext R' hRb.1
        rw [headL_cons, headR_cons] at *
        rcases d' with _ | d''
        · simp only [symCap] at *
          revert hobs_head hbs hgn
          generalize (headL (oneBlocks k Ls)).1 = l0'
          generalize (headR R').1 = s0
          generalize (headR R').2.1 = s1
          revert l0' s0 s1
          decide
        · simp only [symCap] at *
          revert hobs_head hbs hgn
          generalize (headL (oneBlocks k Ls)).1 = l0'
          generalize (headR R').1 = s0
          generalize (headR R').2.1 = s1
          revert l0' s0 s1
          decide
      · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
        execute

/-- Macro-step from `.mBR`. -/
def stepBR (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Rs
  cond p1.1
    (.mAR, 0, pushZeroZ Ls, p1.2)
    (.mCL, 0, Ls, Rs)

theorem step_BR_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mBR, k, Ls, Rs)) :
    ValidSeg (stepBR Ls Rs) ∧ ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBR Ls Rs)) := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨hL, hRw, hH⟩
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ _ => simp [validHead] at hH
  subst hk0
  rcases Rs with _ | ⟨_ | r, R'⟩
  · dsimp only [stepBR, popBitZ, cond, ValidSeg]
    refine ⟨⟨hL, hRw, ?_⟩, ?_⟩
    · revert hH
      generalize headL Ls = zl
      rcases zl with ⟨l0, l1⟩
      revert l0 l1
      decide
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · simp only [validRsWeak] at hRw
    rw [headR_cons 0 R'] at hH
    have hLpush : validLs (pushZeroZ Ls) = true := by
      rcases Ls with _ | ⟨_ | _ | _ | _, L1⟩
      · rfl
      · exact hL
      · simp only [pushZeroZ, validLs, Bool.and_eq_true]
        refine ⟨?_, hL⟩
        rcases L1 with _ | ⟨_ | _ | _ | _, _⟩ <;>
          simp_all [validHead, symCap, okAfterTwo, validLs]
      · simp [validHead, symCap] at hH
      · simp [validLs] at hL
    dsimp only [stepBR, popBitZ, cond, ValidSeg]
    refine ⟨⟨hLpush, validRsWeak_of_body R' hRw, ?_⟩, ?_⟩
    · have hbs : validBodySym3 (headR R') = true := validBodySym3_of_body R' hRw
      rcases Ls with _ | ⟨_ | _ | _ | _, L1⟩
      · simp [validHead, symCap] at hH
      · simp only [headL_cons, pushZeroZ, symCap] at hH ⊢
        revert hH hbs
        generalize (headL L1).1 = l1
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert l1 s0 s1 s2
        decide
      · simp only [headL_cons, pushZeroZ, symCap] at hH ⊢
        revert hH hbs
        generalize (headL L1).1 = l1
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert l1 s0 s1 s2
        decide
      · simp [validHead, symCap] at hH
      · simp [validLs] at hL
    · dsimp only [evalCfg, oneBlocks]
      rw [← encZs_pushZeroZ Ls]
      dsimp only [encZs, prependZeros]
      execute
  · dsimp only [stepBR, popBitZ, cond, ValidSeg]
    refine ⟨⟨hL, hRw, ?_⟩, ?_⟩
    · have hl_ok : (headL Ls).1 ≠ 4 ∧ (headL Ls).2 ≠ 4 :=
        ⟨(headL_validLs Ls hL).1, (headL_validLs Ls hL).2.1⟩
      have hbs : validBodySym3 (headR ((r + 1) :: R')) = true := by
        apply validBodySym3_of_body ((r + 1) :: R')
        rcases r with _ | _ | d
        · exact hRw
        · exact hRw
        · exact hRw
      rw [headR_cons] at hH hbs ⊢
      rcases r with _ | _ | d <;>
        (simp only [symCap] at hH hbs ⊢
         revert hH hbs hl_ok
         generalize headL Ls = zl
         generalize (headR R').1 = s0
         generalize (headR R').2.1 = s1
         rcases zl with ⟨l0, l1⟩
         revert l0 l1 s0 s1
         decide)
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute

/-- Macro-step from `.mCL`. -/
def stepCL (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Ls
  cond p1.1
    (.mDL, 0, p1.2, 0 :: Rs)
    (.mAL, 0, p1.2, 0 :: Rs)

theorem step_CL_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mCL, k, Ls, Rs)) :
    ValidSeg (stepCL Ls Rs) ∧ ((evalCfg (.mCL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepCL Ls Rs)) := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨hL, hRw, hH⟩
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ _ => simp [validHead] at hH
  subst hk0
  have hRb : validRsBody Rs = true := by
    apply validRsBody_of_weak_sym3 Rs hRw
    have hH' := hH
    simp only [validHead, Bool.and_eq_true] at hH'
    exact hH'.1.1.1.2
  have hL1 : validLs (popBitZ Ls).2 = true := validLs_popBit Ls hL
  rcases Ls with _ | ⟨_ | l, L'⟩
  · dsimp only [stepCL, popBitZ, cond, ValidSeg]
    refine ⟨⟨rfl, hRb, ?_⟩, ?_⟩
    · rw [headR_cons 0 Rs]
      revert hH
      generalize headR Rs = zr
      rcases zr with ⟨r0, r1, r2⟩
      revert r0 r1 r2
      decide
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · dsimp only [stepCL, popBitZ, cond, ValidSeg]
    refine ⟨⟨hL1, hRb, ?_⟩, ?_⟩
    · rw [headR_cons 0 Rs]
      rw [headL_cons 0 L'] at hH
      have hl_valid := headL_validLs L' hL1
      revert hH hl_valid
      generalize headL L' = zl'
      generalize headR Rs = zr
      rcases zl' with ⟨l0', l1'⟩
      rcases zr with ⟨r0, r1, r2⟩
      revert l0' l1' r0 r1 r2
      decide
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · dsimp only [stepCL, popBitZ, cond, ValidSeg]
    refine ⟨⟨hL1, hRb, ?_⟩, ?_⟩
    · rw [headR_cons 0 Rs, headL_cons l L']
      rw [headL_cons (l + 1) L'] at hH
      rcases l with _ | _ | _
      · simp only [symCap] at hH ⊢
        revert hH
        generalize (headL L').1 = l1'
        generalize headR Rs = zr
        rcases zr with ⟨r0, r1, r2⟩
        revert l1' r0 r1 r2
        decide
      · have hl1_ok : (headL L').1 ≠ 3 ∧ (headL L').1 ≠ 4 := by
          refine ⟨?_, ?_⟩ <;>
            (rcases L' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validLs, okAfterTwo, symCap])
        simp only [symCap] at hH ⊢
        revert hH hl1_ok
        generalize (headL L').1 = l1'
        generalize headR Rs = zr
        rcases zr with ⟨r0, r1, r2⟩
        revert l1' r0 r1 r2
        decide
      · simp [validLs] at hL
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute

/-- Macro-step from `.mDL`. -/
def stepDL (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Ls
  cond p1.1
    (.mEL, 0, p1.2, pushZeroZ Rs)
    (.mCL, 0, p1.2, 0 :: Rs)

theorem step_DL_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mDL, k, Ls, Rs)) :
    ValidSeg (stepDL Ls Rs) ∧ ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepDL Ls Rs)) := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨hL, hRw, hH⟩
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ _ => simp [validHead] at hH
  subst hk0
  have hRshape : ∃ R', Rs = 0 :: R' := by
    rcases Rs with _ | ⟨_ | r, R'⟩
    · simp [validHead] at hH
    · exact ⟨R', rfl⟩
    · rw [headR_cons] at hH
      rcases r with _ | _ | _ <;> simp [validHead, symCap] at hH
  rcases hRshape with ⟨R', rfl⟩
  simp only [validRsWeak] at hRw
  have hL1 : validLs (popBitZ Ls).2 = true := validLs_popBit Ls hL
  rcases Ls with _ | ⟨_ | l, L'⟩
  · have hRb0 : validRsBody (0 :: R') = true := by
      apply validRsBody_of_weak_sym3 (0 :: R') hRw
      rw [headR_cons 0 R'] at hH ⊢
      have hbs : validBodySym3 (headR R') = true := validBodySym3_of_body R' hRw
      revert hH hbs
      generalize headR R' = zr'
      rcases zr' with ⟨s0, s1, s2⟩
      revert s0 s1 s2
      decide
    dsimp only [stepDL, popBitZ, cond, ValidSeg]
    refine ⟨⟨rfl, hRb0, ?_⟩, ?_⟩
    · rw [headR_cons 0 (0 :: R'), headR_cons 0 R']
      rw [headR_cons 0 R'] at hH
      revert hH
      generalize headR R' = zr'
      rcases zr' with ⟨s0, s1, s2⟩
      revert s0 s1 s2
      decide
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · dsimp only [stepDL, popBitZ, cond, pushZeroZ, ValidSeg]
    refine ⟨⟨hL1, hRw, ?_⟩, ?_⟩
    · rw [headR_cons 1 R']
      rw [headR_cons 0 R', headL_cons 0 L'] at hH
      have hbs : validBodySym3 (headR R') = true := validBodySym3_of_body R' hRw
      revert hH hbs
      generalize headL L' = zl'
      generalize headR R' = zr'
      rcases zl' with ⟨l0', l1'⟩
      rcases zr' with ⟨s0, s1, s2⟩
      revert l0' l1' s0 s1 s2
      decide
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · have hRb0 : validRsBody (0 :: R') = true := by
      apply validRsBody_of_weak_sym3 (0 :: R') hRw
      rw [headR_cons 0 R'] at hH ⊢
      rw [headL_cons (l + 1) L'] at hH
      have hbs : validBodySym3 (headR R') = true := validBodySym3_of_body R' hRw
      rcases l with _ | _ | _ <;>
        (simp only [symCap] at hH ⊢
         revert hH hbs
         generalize (headL L').1 = l1'
         generalize headR R' = zr'
         rcases zr' with ⟨s0, s1, s2⟩
         revert l1' s0 s1 s2
         decide)
    dsimp only [stepDL, popBitZ, cond, ValidSeg]
    refine ⟨⟨hL1, hRb0, ?_⟩, ?_⟩
    · rw [headR_cons 0 (0 :: R'), headR_cons 0 R', headL_cons l L']
      rw [headR_cons 0 R', headL_cons (l + 1) L'] at hH
      rcases l with _ | _ | _
      · simp only [symCap] at hH ⊢
        revert hH
        generalize (headL L').1 = l1'
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert l1' s0 s1 s2
        decide
      · have hl1_ok : (headL L').1 ≠ 3 ∧ (headL L').1 ≠ 4 := by
          refine ⟨?_, ?_⟩ <;>
            (rcases L' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validLs, okAfterTwo, symCap])
        simp only [symCap] at hH ⊢
        revert hH hl1_ok
        generalize (headL L').1 = l1'
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert l1' s0 s1 s2
        decide
      · simp [validLs] at hL
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute

/-- Inductive leftward `A`-sweep over `Ls : List ℕ` (consuming leading `0`-blocks = `1` bits on `L`). -/
def stepALoop : List ℕ → List ℕ → SegState
  | [], Rs => (.mBR, 0, [0], Rs)
  | 0 :: Ls', Rs => stepALoop Ls' (pushZeroZ Rs)
  | (z + 1) :: Ls', Rs => (.mBR, 0, 0 :: z :: Ls', Rs)

theorem reach_AL_sweep (Ls : List ℕ) (Rs : List ℕ) :
    ((encZs Ls) <{{(0 : Fin 6)}} (encZs Rs)) [target_tm]⊢⁺
      evalCfg (stepALoop Ls Rs) := by
  induction Ls generalizing Rs with
  | nil =>
    dsimp only [stepALoop, evalCfg, oneBlocks, encZs, prependZeros]
    execute
  | cons z Ls' ih =>
    rcases z with _ | z
    · have h1 : ((encZs (0 :: Ls')) <{{(0 : Fin 6)}} (encZs Rs)) [target_tm]⊢⁺
          ((encZs Ls') <{{(0 : Fin 6)}} (encZs (pushZeroZ Rs))) := by
        rw [← encZs_pushZeroZ Rs]
        dsimp only [encZs, prependZeros]
        execute
      exact stepPlus_trans h1 (ih (pushZeroZ Rs))
    · dsimp only [stepALoop, evalCfg, oneBlocks, encZs, prependZeros]
      execute

/-- Invariant on `Rs` after sweeping `≥ 2` leading `0`-blocks in `stepALoop`. -/
def SweepR (Rs : List ℕ) : Prop :=
  Rs = [] ∨ ∃ r R', Rs = (r + 2) :: R' ∧ goodNext R' = true ∧ validRsBody R' = true

theorem sweepR_pushZeroZ (Rs : List ℕ) (hS : SweepR Rs) : SweepR (pushZeroZ Rs) := by
  rcases hS with rfl | ⟨r, R', rfl, hgn, hRb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨r + 1, R', rfl, hgn, hRb⟩

theorem sweepR_validRsWeak (Rs : List ℕ) (hS : SweepR Rs) : validRsWeak Rs = true := by
  rcases hS with rfl | ⟨_ | d, R', rfl, hgn, hRb⟩
  · rfl
  · exact hRb
  · simp [validRsWeak, hgn, hRb]

theorem stepALoop_sweepR_valid (Ls Rs : List ℕ) (hL : validLs Ls = true) (hS : SweepR Rs) :
    ValidSeg (stepALoop Ls Rs) := by
  induction Ls generalizing Rs with
  | nil =>
    dsimp only [stepALoop, ValidSeg]
    refine ⟨rfl, sweepR_validRsWeak Rs hS, ?_⟩
    rcases hS with rfl | ⟨_ | d, R', rfl, hgn, _⟩
    · rfl
    · rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, validHead, symCap, gnSym]
    · rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, validHead, symCap, gnSym]
  | cons z Ls' ih =>
    rcases z with _ | _ | _ | _
    · exact ih (pushZeroZ Rs) hL (sweepR_pushZeroZ Rs hS)
    · dsimp only [stepALoop, ValidSeg]
      refine ⟨hL, sweepR_validRsWeak Rs hS, ?_⟩
      rcases hS with rfl | ⟨_ | d, R', rfl, hgn, _⟩
      · rfl
      · rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, validHead, symCap, gnSym]
      · rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, validHead, symCap, gnSym]
    · simp only [validLs, Bool.and_eq_true] at hL
      dsimp only [stepALoop, ValidSeg]
      refine ⟨hL.2, sweepR_validRsWeak Rs hS, ?_⟩
      rcases hS with rfl | ⟨_ | d, R', rfl, hgn, _⟩
      · rfl
      · rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, validHead, symCap, gnSym]
      · rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [goodNext, validHead, symCap, gnSym]
    · simp [validLs] at hL

theorem step_AL_sound (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAL, k, Ls, Rs)) :
    ValidSeg (stepALoop Ls Rs) ∧ ((evalCfg (.mAL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop Ls Rs)) := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨hL, hRw, hH⟩
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ _ => simp [validHead] at hH
  subst hk0
  refine ⟨?_, reach_AL_sweep Ls Rs⟩
  rcases Ls with _ | ⟨_ | _ | _ | _, L1⟩
  · dsimp only [stepALoop, ValidSeg]
    refine ⟨rfl, hRw, ?_⟩
    revert hH
    generalize headR Rs = zr
    rcases zr with ⟨r0, r1, r2⟩
    revert r0 r1 r2
    decide
  · rcases L1 with _ | ⟨_ | _ | _ | _, L2⟩
    · -- Ls = [0]
      rcases Rs with _ | ⟨_ | _ | _ | d, R'⟩
      · exact ⟨rfl, rfl, rfl⟩
      · simp only [validRsWeak] at hRw
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨rfl, hRw, ?_⟩
        rw [headR_cons]
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert s0 s1 s2
        decide
      · simp only [validRsWeak] at hRw
        rw [headR_cons 1 R'] at hH
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨rfl, hRw, ?_⟩
        rw [headR_cons]
        revert hH
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert s0 s1 s2
        decide
      · simp only [validRsWeak] at hRw
        rw [headR_cons 2 R'] at hH
        have hgn : goodNext R' = true := by
          rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validHead, symCap, gnSym, goodNext]
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨rfl, by simp [validRsWeak, hgn, hRw], ?_⟩
        rw [headR_cons]
        revert hH
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert s0 s1 s2
        decide
      · simp only [validRsWeak, Bool.and_eq_true] at hRw
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨rfl, by simp [validRsWeak, hRw.1, hRw.2], ?_⟩
        rw [headR_cons]
        simp only [symCap]
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert s0 s1 s2
        decide
    · -- Ls = 0 :: 0 :: L2 -> enters SweepR
      dsimp only [stepALoop]
      apply stepALoop_sweepR_valid L2 (pushZeroZ (pushZeroZ Rs)) hL
      rcases Rs with _ | ⟨_ | _ | _ | d, R'⟩
      · exact Or.inl rfl
      · simp only [validRsWeak] at hRw
        rw [headR_cons 0 R'] at hH
        have hgn : goodNext R' = true := by
          rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validHead, symCap, gnSym, goodNext]
        exact Or.inr ⟨0, R', rfl, hgn, hRw⟩
      · simp only [validRsWeak] at hRw
        rw [headR_cons 1 R'] at hH
        have hgn : goodNext R' = true := by
          rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validHead, symCap, gnSym, goodNext]
        exact Or.inr ⟨1, R', rfl, hgn, hRw⟩
      · simp only [validRsWeak] at hRw
        rw [headR_cons 2 R'] at hH
        have hgn : goodNext R' = true := by
          rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validHead, symCap, gnSym, goodNext]
        exact Or.inr ⟨2, R', rfl, hgn, hRw⟩
      · simp only [validRsWeak, Bool.and_eq_true] at hRw
        exact Or.inr ⟨d + 3, R', rfl, hRw.1, hRw.2⟩
    · -- Ls = 0 :: 1 :: L2
      have hRw' : validRsWeak (pushZeroZ Rs) = true := by
        rcases Rs with _ | ⟨_ | _ | _ | d, R'⟩
        · rfl
        · simp only [validRsWeak] at hRw; exact hRw
        · simp only [validRsWeak] at hRw; exact hRw
        · simp only [validRsWeak] at hRw
          rw [headR_cons 2 R'] at hH
          have hgn : goodNext R' = true := by
            rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validHead, symCap, gnSym, goodNext]
          simp [pushZeroZ, validRsWeak, hgn, hRw]
        · exact hRw
      dsimp only [stepALoop, ValidSeg]
      refine ⟨hL, hRw', ?_⟩
      rw [headL_cons, headL_cons]
      simp only [symCap]
      rcases Rs with _ | ⟨_ | _ | _ | d, R'⟩
      · rfl
      · rw [pushZeroZ, headR_cons]; simp only [symCap]; generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
      · rw [pushZeroZ, headR_cons]; simp only [symCap]; generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
      · rw [pushZeroZ, headR_cons]; simp only [symCap]; generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
      · rw [pushZeroZ, headR_cons]; simp only [symCap]; generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
    · -- Ls = 0 :: 2 :: L2
      dsimp only [validLs] at hL
      simp only [validLs, Bool.and_eq_true] at hL
      rw [headL_cons, headL_cons] at hH
      simp only [symCap] at hH
      rcases Rs with _ | ⟨_ | _ | _ | d, R'⟩
      · exact ⟨hL.2, rfl, rfl⟩
      · simp only [validRsWeak] at hRw
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨hL.2, hRw, ?_⟩
        rw [headL_cons, headL_cons, headR_cons]
        simp only [symCap]
        generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
      · simp only [validRsWeak] at hRw
        rw [headR_cons 1 R'] at hH
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨hL.2, hRw, ?_⟩
        rw [headL_cons, headL_cons, headR_cons]
        simp only [symCap] at hH ⊢
        revert hH; generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
      · simp only [validRsWeak] at hRw
        rw [headR_cons 2 R'] at hH
        have hgn : goodNext R' = true := by
          rcases R' with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [validHead, symCap, gnSym, goodNext]
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨hL.2, by simp [validRsWeak, hgn, hRw], ?_⟩
        rw [headL_cons, headL_cons, headR_cons]
        simp only [symCap] at hH ⊢
        revert hH; generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
      · simp only [validRsWeak, Bool.and_eq_true] at hRw
        dsimp only [stepALoop, pushZeroZ, ValidSeg]
        refine ⟨hL.2, by simp [validRsWeak, hRw.1, hRw.2], ?_⟩
        rw [headL_cons, headL_cons, headR_cons]
        simp only [symCap]
        generalize headR R' = zr'; rcases zr' with ⟨s0, s1, s2⟩; revert s0 s1 s2; decide
    · simp [validLs] at hL
  · -- Ls = 1 :: L1
    dsimp only [stepALoop, ValidSeg]
    refine ⟨hL, hRw, ?_⟩
    rw [headL_cons 1 L1] at hH
    rw [headL_cons, headL_cons]
    simp only [symCap] at hH ⊢
    revert hH
    generalize (headL L1).1 = l1
    generalize headR Rs = zr
    rcases zr with ⟨r0, r1, r2⟩
    revert l1 r0 r1 r2
    decide
  · -- Ls = 2 :: L1
    simp only [validLs, Bool.and_eq_true] at hL
    dsimp only [stepALoop, ValidSeg]
    refine ⟨hL.2, hRw, ?_⟩
    rw [headL_cons 2 L1] at hH
    rw [headL_cons, headL_cons]
    simp only [symCap] at hH ⊢
    revert hH
    generalize (headL L1).1 = l1
    generalize headR Rs = zr
    rcases zr with ⟨r0, r1, r2⟩
    revert l1 r0 r1 r2
    decide
  · simp [validLs] at hL

/-- Macro-step from `.mEL` (only mode that can halt, at `F1`). -/
def stepEL (Ls Rs : List ℕ) : Option SegState :=
  let p1 := popBitZ Ls
  cond p1.1
    (let p2 := popBitZ p1.2
     cond p2.1
       none
       (some (.mBR, 0, p1.2, pushZeroZ Rs)))
    (let pr := popBitZ Rs
     cond pr.1
       none
       (some (.mBR, 0, 1 :: p1.2, pr.2)))

theorem step_EL_sound (k : ℕ) (Ls Rs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨hL, hRw, hH⟩
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ _ => simp [validHead] at hH
  subst hk0
  have hRshape : ∃ R', Rs = 1 :: R' := by
    rcases Rs with _ | ⟨_ | _ | r, R'⟩
    · simp [validHead] at hH
    · rw [headR_cons] at hH; simp [validHead, symCap] at hH
    · exact ⟨R', rfl⟩
    · rw [headR_cons] at hH; rcases r with _ | _ <;> simp [validHead, symCap] at hH
  rcases hRshape with ⟨R', rfl⟩
  simp only [validRsWeak] at hRw
  have hL1 : validLs (popBitZ Ls).2 = true := validLs_popBit Ls hL
  rcases Ls with _ | ⟨_ | l, L'⟩
  · dsimp only [stepEL, popBitZ, cond] at h
    injection h with h
    subst h
    dsimp only [ValidSeg]
    refine ⟨⟨rfl, hRw, ?_⟩, ?_⟩
    · rw [headR_cons 0 R']
      rw [headR_cons 1 R'] at hH
      simp only [headL_cons, headL_nil, headR_nil, symCap] at hH ⊢
      revert hH
      generalize headR R' = zr'
      rcases zr' with ⟨s0, s1, s2⟩
      revert s0 s1 s2
      decide
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
  · rcases L' with _ | ⟨_ | l2, L2⟩
    · dsimp only [stepEL, popBitZ, cond] at h
      injection h with h
      subst h
      dsimp only [ValidSeg]
      refine ⟨⟨rfl, hRw, ?_⟩, ?_⟩
      · rw [pushZeroZ, headR_cons 2 R']
        simp only [headL_nil, symCap]
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert s0 s1 s2
        decide
      · dsimp only [pushZeroZ, evalCfg, oneBlocks, encZs, prependZeros]
        execute
    · simp [stepEL, popBitZ, cond] at h
    · dsimp only [stepEL, popBitZ, cond] at h
      injection h with h
      subst h
      dsimp only [ValidSeg]
      refine ⟨⟨hL1, hRw, ?_⟩, ?_⟩
      · rw [pushZeroZ, headR_cons 2 R', headL_cons (l2 + 1) L2]
        rcases l2 with _ | _ | _
        · simp only [symCap]
          generalize (headL L2).1 = l1'
          generalize headR R' = zr'
          rcases zr' with ⟨s0, s1, s2⟩
          revert l1' s0 s1 s2
          decide
        · have hl1_ok : (headL L2).1 ≠ 3 ∧ (headL L2).1 ≠ 4 := by
            refine ⟨?_, ?_⟩ <;>
              (rcases L2 with _ | ⟨_ | _ | _ | _, _⟩ <;> simp_all [popBitZ, validLs, okAfterTwo, symCap])
          simp only [symCap]
          revert hl1_ok
          generalize (headL L2).1 = l1'
          generalize headR R' = zr'
          rcases zr' with ⟨s0, s1, s2⟩
          revert l1' s0 s1 s2
          decide
        · simp [popBitZ, validLs] at hL1
      · dsimp only [pushZeroZ, evalCfg, oneBlocks, encZs, prependZeros]
        execute
  · dsimp only [stepEL, popBitZ, cond] at h
    injection h with h
    subst h
    dsimp only [ValidSeg]
    refine ⟨⟨hL1, hRw, ?_⟩, ?_⟩
    · rw [headR_cons 0 R', headL_cons 1 (l :: L'), headL_cons l L']
      rw [headR_cons 1 R', headL_cons (l + 1) L'] at hH
      rcases l with _ | _ | _
      · simp only [symCap] at hH ⊢
        revert hH
        generalize (headL L').1 = l1'
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert l1' s0 s1 s2
        decide
      · simp only [symCap] at hH ⊢
        revert hH
        generalize (headL L').1 = l1'
        generalize headR R' = zr'
        rcases zr' with ⟨s0, s1, s2⟩
        revert l1' s0 s1 s2
        decide
      · simp [validLs] at hL
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute

theorem step_EL_halts (k : ℕ) (Ls Rs : List ℕ)
    (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  dsimp only [ValidSeg] at hv
  rcases hv with ⟨_, _, hH⟩
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ _ => simp [validHead] at hH
  subst hk0
  have hRshape : ∃ R', Rs = 1 :: R' := by
    rcases Rs with _ | ⟨_ | _ | r, R'⟩
    · simp [validHead] at hH
    · rw [headR_cons] at hH; simp [validHead, symCap] at hH
    · exact ⟨R', rfl⟩
    · rw [headR_cons] at hH; rcases r with _ | _ <;> simp [validHead, symCap] at hH
  rcases hRshape with ⟨R', rfl⟩
  rcases Ls with _ | ⟨_ | l, _ | ⟨_ | l2, L2⟩⟩
  · simp [stepEL, popBitZ, cond] at h
  · simp [stepEL, popBitZ, cond] at h
  · refine ⟨((1 : Fin 2) >> encZs L2) <{{(5 : Fin 6)}} (encZs (2 :: R')), ?_, ?_⟩
    · dsimp only [evalCfg, oneBlocks, encZs, prependZeros]
      execute
    · simp [step, target_tm, Turing.ListBlank.head_cons]
  · simp [stepEL, popBitZ, cond] at h
  · simp [stepEL, popBitZ, cond] at h
  · simp [stepEL, popBitZ, cond] at h
  · simp [stepEL, popBitZ, cond] at h

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepAR s.2.1 s.2.2.1 s.2.2.2)
  | .mBR => some (stepBR s.2.2.1 s.2.2.2)
  | .mCL => some (stepCL s.2.2.1 s.2.2.2)
  | .mDL => some (stepDL s.2.2.1 s.2.2.2)
  | .mAL => some (stepALoop s.2.2.1 s.2.2.2)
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
  | mBR =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_BR_sound k Ls Rs hv
  | mCL =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_CL_sound k Ls Rs hv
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
    | mBR => simp [stepMacro] at hsm
    | mCL => simp [stepMacro] at hsm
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
    ⟨[.mAR, .mBR, .mCL, .mDL, .mAL, .mEL], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH
