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
# Busy Beaver Machine `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1LC0RF_1LD0LB_1RE0RB_HHH1RA_0LA1RC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 1 Dir.right)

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

/-- Three boundary head modes of `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`. -/
inductive SegMode where
  | mAR
  | mDR
  | mCL
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Non-empty run of `d + 1` ones as a finite list. -/
def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | d + 1 => 1 :: onesWord d

/-- Right codeword `1^(d+1) ++ [0]`. -/
def sWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: sWord d

/-- Curried helper for `lBlockWord`: `0^(z+1) ++ 1^(a+1)`. -/
def lBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord a
  | z + 1, a => 0 :: lBlockAux z a

/-- Left stack codeword `(z, a) ↦ 0^(z+1) ++ 1^(a+1)`. -/
def lBlockWord (p : ℕ × ℕ) : List (Fin 2) :=
  lBlockAux p.1 p.2

/-- Direct right-folded left block stack encoding. -/
def encLs : List (ℕ × ℕ) → zB
  | [] => default
  | (z, a) :: Ls => prependZeros (z + 1) ((1 : Fin 2) >> prependOnes a (encLs Ls))

/-- Direct right-folded right unary stack encoding. -/
def encRs : List ℕ → zB
  | [] => default
  | d :: Rs => (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> encRs Rs)

abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Left stack invariant: every block `(0, a)` has `2 ≤ a`, and `(z + 1, a)` has `3 ≤ a`. -/
def ValidLs : List (ℕ × ℕ) → Prop
  | [] => True
  | (0, a) :: rest => 2 ≤ a ∧ ValidLs rest
  | (_ + 1, a) :: rest => 3 ≤ a ∧ ValidLs rest

/-- Coupling guard in `.mCL` preventing `(1, 3)` from entering a `≥ 2`-zero `FPUMP` sweep. -/
def GuardCL (l1 d0 : ℕ) : List (ℕ × ℕ) → Prop
  | (1, a) :: _ => a < 4 → 2 ≤ l1 + d0
  | _ => True

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mAR, l1, Ls, R) =>
    ValidLs Ls ∧ (5 ≤ l1 ∨ (2 ≤ l1 ∧ ∃ d1 Rt, R = 0 :: d1 :: Rt))
  | (.mDR, l1, Ls, _) =>
    ValidLs Ls ∧ 6 ≤ l1
  | (.mCL, l1, Ls, R) =>
    ValidLs Ls ∧ 1 ≤ l1 ∧
    match R with
    | [] => False
    | d0 :: _ => GuardCL l1 d0 Ls

/-- Two-region left half-tape: leading `[1]` run `.reg` plus `(z, a)` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lBlockWord)]

/-- Right half-tape unary stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map sWord)]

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

theorem onesWord_append (d : ℕ) (t : zB) :
    onesWord d +> t = (1 : Fin 2) >> prependOnes d t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [onesWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (onesWord d +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes d t
    rw [ih]

theorem sWord_append (d : ℕ) (t : zB) :
    sWord d +> t = (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> t) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (sWord d +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> t)
    rw [ih]

theorem lBlockAux_append (z a : ℕ) (t : zB) :
    lBlockAux z a +> t = prependZeros (z + 1) ((1 : Fin 2) >> prependOnes a t) := by
  induction z with
  | zero =>
    simp only [lBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord a +> t) =
      (0 : Fin 2) >> (1 : Fin 2) >> prependOnes a t
    rw [onesWord_append]
  | succ z ih =>
    simp only [lBlockAux, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem lBlockWord_append (p : ℕ × ℕ) (Ls : List (ℕ × ℕ)) :
    lBlockWord p +> encLs Ls = encLs (p :: Ls) := by
  rcases p with ⟨z, a⟩
  exact lBlockAux_append z a (encLs Ls)

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List (ℕ × ℕ), evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = encLs Ls
  | [] => by simp [encLs, evalSegmentedHalf, evalSegRegion]
  | p :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, lBlockWord_append]

theorem evalSegmentedHalf_rWord :
    ∀ Rs : List ℕ, evalSegmentedHalf [.finWord (Rs.map sWord)] = encRs Rs
  | [] => by simp [encRs, evalSegmentedHalf, evalSegRegion]
  | d :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    exact sWord_append d (encRs rest)

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prependOnes s.2.1 (encLs s.2.2.1) := by
  rcases s with ⟨_, l1, Ls, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ l1) +> evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = _
  rw [evalSegmentedHalf_lWord, ones_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encRs s.2.2.2 := by
  rcases s with ⟨_, _, _, Rs⟩
  exact evalSegmentedHalf_rWord Rs

theorem noFactor_010_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 0] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_prependZeros_11 (z : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [0, 1, 0] ((1 : Fin 2) >> (1 : Fin 2) >> u)) :
    WordRunStack.NoFactor [0, 1, 0] (prependZeros (z + 1) ((1 : Fin 2) >> (1 : Fin 2) >> u)) := by
  induction z with
  | zero =>
    simp only [prependZeros]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 0 _ hu 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | succ z' ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 0 _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_encLs :
    ∀ Ls : List (ℕ × ℕ), ValidLs Ls → WordRunStack.NoFactor [0, 1, 0] (encLs Ls)
  | [], _ => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | (z, a) :: rest, hv => by
    have h_pair : 2 ≤ a ∧ ValidLs rest := by
      cases z with
      | zero => exact hv
      | succ _ =>
        dsimp only [ValidLs] at hv
        exact ⟨by omega, hv.2⟩
    rcases h_pair with ⟨ha, hrest⟩
    rcases a with _ | a1
    · omega
    · have ih := noFactor_010_encLs rest hrest
      have h11 := noFactor_010_prependOnes (a1 + 2) (encLs rest) ih
      simp only [prependOnes] at h11
      exact noFactor_010_prependZeros_11 z (prependOnes a1 (encLs rest)) h11

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 1, 0]
    (fun s hv => by
      rcases s with ⟨m, l1, Ls, _⟩
      have hLs : ValidLs Ls := by cases m <;> exact hv.1
      rw [evalSegmentedHalf_segsL]
      exact noFactor_010_prependOnes l1 _ (noFactor_010_encLs Ls hLs))

theorem noFactor_001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encRs :
    ∀ Rs : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encRs Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | d :: rest => by
    have ih := noFactor_001_encRs rest
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> encRs rest) := by
      cases rest with
      | nil =>
        simp only [encRs, zero_cons_default] at ih ⊢
        exact ih
      | cons d2 rest2 =>
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ ih 1 (by decide)
          (by simp only [encRs]; rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h1 := noFactor_001_prependOnes (d + 1) ((0 : Fin 2) >> encRs rest) h0
    simpa only [encRs, prependOnes] using h1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_001_encRs s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := encRs s.2.2.2
  match s.1 with
  | .mAR => Lb {{(0 : Fin 6)}}> Rb
  | .mDR => Lb {{(3 : Fin 6)}}> Rb
  | .mCL => Lb <{{(2 : Fin 6)}} Rb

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
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mAR, 2, [], [0, 0])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨trivial, Or.inr ⟨by decide, 0, [], rfl⟩⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependOnes, encLs, encRs]
  simp only [zero_cons_default]
  execute

/-- Splits a right unary stack into its maximal leading-zero prefix and remainder. -/
def splitZeros : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | 0 :: xs =>
    let sr := splitZeros xs
    (0 :: sr.1, sr.2)
  | (d + 1) :: xs => ([], (d + 1) :: xs)

theorem splitZeros_spec (R : List ℕ) :
    R = (splitZeros R).1 ++ (splitZeros R).2 ∧
    (∀ x ∈ (splitZeros R).1, x = 0) ∧
    ((splitZeros R).2 = [] ∨ ∃ d Rt, (splitZeros R).2 = (d + 1) :: Rt) := by
  induction R with
  | nil =>
    refine ⟨rfl, ?_, Or.inl rfl⟩
    intro _ h
    simp [splitZeros] at h
  | cons x xs ih =>
    cases x with
    | zero =>
      rcases ih with ⟨heq, hzs, hrem⟩
      refine ⟨?_, ?_, hrem⟩
      · simp only [splitZeros, List.cons_append]
        exact congrArg (0 :: ·) heq
      · intro y hy
        simp only [splitZeros, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · rfl
        · exact hzs y hy'
    | succ d =>
      refine ⟨rfl, ?_, Or.inr ⟨d, xs, rfl⟩⟩
      intro _ h
      simp [splitZeros] at h

/-- Intermediate state-`F` zero-pumping configuration. -/
def fpumpCfg (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (prependZeros (zf0 + 2) ((1 : Fin 2) >> prependOnes a_u (encLs Ls_u))) {{(5 : Fin 6)}}> encRs R

/-- Output `(z_out, R_out)` of an `FPUMP` sweep over `k` leading zeros followed by `rem`. -/
def fpumpOut (zf0 k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (zf0 + 2 * k, [0])
  | 0 :: _ => (zf0 + 2 * k, [0])
  | (d + 1) :: Rt => (zf0 + 2 * k + 1, d :: Rt)

/-- Shifted output `(z_out - 3, R_out)` when `CL` on `(1, a_u + 1)` scans `0 :: 0 :: Rt`. -/
def fpumpOutCL00 (k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (2 * k + 1, [0])
  | 0 :: _ => (2 * k + 1, [0])
  | (d + 1) :: Rt => (2 * k + 2, d :: Rt)

theorem step_FPUMP_zero (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (Rt : List ℕ) :
    (fpumpCfg zf0 a_u Ls_u (0 :: Rt)) [target_tm]⊢⁺ fpumpCfg (zf0 + 2) a_u Ls_u Rt := by
  dsimp only [fpumpCfg, prependZeros, encRs, prependOnes]
  execute

theorem step_FPUMP_nil (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) :
    (fpumpCfg zf0 a_u Ls_u []) [target_tm]⊢⁺
      evalCfg (.mCL, 1, (zf0, a_u) :: Ls_u, [0]) := by
  dsimp only [fpumpCfg, evalCfg, prependZeros, prependOnes, encLs, encRs]
  simp only [zero_cons_default]
  execute

theorem step_FPUMP_pos (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (d : ℕ) (Rt : List ℕ) :
    (fpumpCfg zf0 a_u Ls_u ((d + 1) :: Rt)) [target_tm]⊢⁺
      evalCfg (.mCL, 1, (zf0 + 1, a_u) :: Ls_u, d :: Rt) := by
  dsimp only [fpumpCfg, evalCfg, prependZeros, prependOnes, encLs, encRs]
  execute

/-- Full-list `FPUMP` reachability across an arbitrary prefix `zs : List ℕ` of zero blocks. -/
theorem step_FPUMP_sweep (zs : List ℕ) (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (rem : List ℕ)
    (hzs : ∀ x ∈ zs, x = 0)
    (hrem : rem = [] ∨ ∃ d Rt, rem = (d + 1) :: Rt) :
    (fpumpCfg zf0 a_u Ls_u (zs ++ rem)) [target_tm]⊢⁺
      evalCfg (.mCL, 1, ((fpumpOut zf0 zs.length rem).1, a_u) :: Ls_u,
        (fpumpOut zf0 zs.length rem).2) := by
  induction zs generalizing zf0 with
  | nil =>
    rcases hrem with rfl | ⟨d, Rt, rfl⟩
    · simpa [fpumpOut] using step_FPUMP_nil zf0 a_u Ls_u
    · simpa [fpumpOut] using step_FPUMP_pos zf0 a_u Ls_u d Rt
  | cons x zs' ih =>
    have hx : x = 0 := hzs x (by simp)
    subst hx
    have hzs' : ∀ y ∈ zs', y = 0 := fun y hy => hzs y (by simp [hy])
    have h1 := step_FPUMP_zero zf0 a_u Ls_u (zs' ++ rem)
    have h2 := ih (zf0 + 2) hzs'
    have h_eq : fpumpOut (zf0 + 2) zs'.length rem = fpumpOut zf0 (0 :: zs').length rem := by
      cases rem with
      | nil => simp [fpumpOut]; omega
      | cons r rs => cases r <;> (simp [fpumpOut]; omega)
    rw [h_eq] at h2
    exact stepPlus_trans h1 h2

theorem fpumpOut_nonempty (zf0 k : ℕ) (rem : List ℕ) :
    ∃ d0 Rt, (fpumpOut zf0 k rem).2 = d0 :: Rt := by
  cases rem with
  | nil => exact ⟨0, [], rfl⟩
  | cons r rs =>
    cases r with
    | zero => exact ⟨0, [], rfl⟩
    | succ d => exact ⟨d, rs, rfl⟩

/-- Macro-transition from `.mAR`. -/
def stepAR (l1 : ℕ) (Ls : List (ℕ × ℕ)) : List ℕ → Option SegState
  | [] => some (.mCL, l1 + 1, Ls, [0])
  | [0] => none
  | 0 :: (d1 + 1) :: Rt => some (.mAR, l1 + 3, Ls, d1 :: Rt)
  | [0, 0] => some (.mAR, l1 + 3, Ls, [])
  | [0, 0, 0] => some (.mAR, l1 + 4, Ls, [])
  | 0 :: 0 :: 0 :: d3 :: Rt => some (.mCL, l1 + 5, Ls, (d3 + 1) :: Rt)
  | 0 :: 0 :: 1 :: Rt =>
    let sr := splitZeros Rt
    let out := fpumpOut 1 sr.1.length sr.2
    some (.mCL, 1, (out.1, l1 + 3) :: Ls, out.2)
  | 0 :: 0 :: (d2 + 2) :: Rt => some (.mCL, 1, (0, l1 + 3) :: Ls, d2 :: Rt)
  | (d0 + 1) :: Rt => some (.mDR, l1 + 1, Ls, d0 :: Rt)

/-- Macro-transition from `.mDR` (`6 ≤ l1` under `ValidSeg`). -/
def stepDR : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | l6 + 6, Ls, R =>
    match R with
    | [] => none
    | [0] => some (.mCL, 1, (2, l6 + 4) :: Ls, [0])
    | 0 :: d1 :: Rt => some (.mCL, 1, (1, l6 + 4) :: Ls, d1 :: Rt)
    | [1] => some (.mCL, 1, (0, l6 + 5) :: Ls, [0])
    | 1 :: d1 :: Rt => some (.mCL, 1, (0, l6 + 5) :: Ls, (d1 + 1) :: Rt)
    | 2 :: Rt =>
      let sr := splitZeros (0 :: Rt)
      let out := fpumpOut 0 sr.1.length sr.2
      some (.mCL, 1, (out.1, l6 + 5) :: Ls, out.2)
    | (d0 + 3) :: Rt => some (.mCL, 1, (1, l6 + 5) :: Ls, d0 :: Rt)
  | _, _, _ => none

/-- Macro-transition from `.mCL`. -/
def stepCL : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | 0, _, _ => none
  | _, _, [] => none
  | l1' + 2, Ls, d0 :: Rt => some (.mCL, l1' + 1, Ls, (d0 + 1) :: Rt)
  | 1, [], d0 :: Rt => some (.mAR, 2, [], 0 :: d0 :: Rt)
  | 1, (0, a1) :: Ls2, d0 :: Rt => some (.mCL, a1 + 1, Ls2, 0 :: d0 :: Rt)
  | 1, (1, 0) :: _, _ :: _ => none
  | 1, (1, a_u + 1) :: Ls2, (d0' + 1) :: Rt =>
    some (.mAR, 2, (0, a_u) :: Ls2, 0 :: d0' :: Rt)
  | 1, (1, a_u + 1) :: Ls2, 0 :: Rt =>
    let sr := splitZeros Rt
    let out := fpumpOutCL00 sr.1.length sr.2
    some (.mAR, 2, (out.1, a_u) :: Ls2, 0 :: out.2)
  | 1, (2, a1) :: Ls2, d0 :: Rt => some (.mAR, a1 + 3, Ls2, 0 :: d0 :: Rt)
  | 1, (z + 3, a1) :: Ls2, d0 :: Rt => some (.mAR, 2, (z, a1) :: Ls2, 0 :: d0 :: Rt)

theorem guardCL_of_sum_ge2 (l1 d0 : ℕ) (Ls : List (ℕ × ℕ)) (h : 2 ≤ l1 + d0) :
    GuardCL l1 d0 Ls := by
  rcases Ls with _ | ⟨⟨_ | _ | z, a⟩, rest⟩
  · trivial
  · trivial
  · exact fun _ => h
  · trivial

theorem validLs_cons_of_ge3 (z a : ℕ) (Ls : List (ℕ × ℕ)) (ha : 3 ≤ a) (hLs : ValidLs Ls) :
    ValidLs ((z, a) :: Ls) := by
  cases z with
  | zero => exact ⟨by omega, hLs⟩
  | succ _ => exact ⟨ha, hLs⟩

theorem guardCL_cons_of_ge4 (l1 d0 z a : ℕ) (Ls : List (ℕ × ℕ)) (ha : 4 ≤ a) :
    GuardCL l1 d0 ((z, a) :: Ls) := by
  cases z with
  | zero => trivial
  | succ z' =>
    cases z' with
    | zero => intro hlt; omega
    | succ _ => trivial

theorem step_AR_001_enter (l1 : ℕ) (Ls : List (ℕ × ℕ)) (Rt : List ℕ) :
    (evalCfg (.mAR, l1, Ls, 0 :: 0 :: 1 :: Rt)) [target_tm]⊢⁺
      fpumpCfg 1 (l1 + 3) Ls Rt := by
  dsimp only [evalCfg, fpumpCfg, prependZeros, prependOnes, encRs]
  execute

theorem step_AR_sound (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mAR, l1, Ls, R)) (h : stepAR l1 Ls R = some s') :
    ValidSeg s' ∧ ((evalCfg (.mAR, l1, Ls, R)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hLs, hm⟩
  have hl2 : 2 ≤ l1 := by
    rcases hm with h5 | ⟨h2, _⟩ <;> omega
  rcases R with _ | ⟨_ | d0, Rt⟩
  · -- R = []
    simp only [stepAR, Option.some.injEq] at h
    subst h
    have hl5 : 5 ≤ l1 := by
      rcases hm with h5 | ⟨_, _, _, hbad⟩
      · exact h5
      · cases hbad
    refine ⟨⟨hLs, by omega, guardCL_of_sum_ge2 (l1 + 1) 0 Ls (by omega)⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encRs]
    simp only [zero_cons_default]
    execute
  · -- R = 0 :: Rt
    rcases Rt with _ | ⟨_ | d1, Rt2⟩
    · simp [stepAR] at h
    · -- R = 0 :: 0 :: Rt2
      rcases Rt2 with _ | ⟨_ | _ | d2, Rt3⟩
      · -- R = [0, 0]
        simp only [stepAR, Option.some.injEq] at h
        subst h
        refine ⟨⟨hLs, Or.inl (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encRs]
        simp only [zero_cons_default]
        execute
      · -- R = 0 :: 0 :: 0 :: Rt3
        rcases Rt3 with _ | ⟨d3, Rt4⟩
        · -- R = [0, 0, 0]
          simp only [stepAR, Option.some.injEq] at h
          subst h
          refine ⟨⟨hLs, Or.inl (by omega)⟩, ?_⟩
          dsimp only [evalCfg, prependOnes, encRs]
          simp only [zero_cons_default]
          execute
        · -- R = 0 :: 0 :: 0 :: d3 :: Rt4
          simp only [stepAR, Option.some.injEq] at h
          subst h
          refine ⟨⟨hLs, by omega, guardCL_of_sum_ge2 (l1 + 5) (d3 + 1) Ls (by omega)⟩, ?_⟩
          dsimp only [evalCfg, prependOnes, encRs]
          execute
      · -- R = 0 :: 0 :: 1 :: Rt3
        simp only [stepAR, Option.some.injEq] at h
        subst h
        rcases splitZeros_spec Rt3 with ⟨heq, hzs, hrem⟩
        rcases fpumpOut_nonempty 1 (splitZeros Rt3).1.length (splitZeros Rt3).2 with ⟨d_out, Rt_out, hout⟩
        refine ⟨⟨validLs_cons_of_ge3 _ (l1 + 3) Ls (by omega) hLs, by decide, ?_⟩, ?_⟩
        · rw [hout]
          exact guardCL_cons_of_ge4 1 d_out _ (l1 + 3) Ls (by omega)
        · have h1 := step_AR_001_enter l1 Ls Rt3
          have h2 := step_FPUMP_sweep (splitZeros Rt3).1 1 (l1 + 3) Ls (splitZeros Rt3).2 hzs hrem
          rw [← heq] at h2
          exact stepPlus_trans h1 h2
      · -- R = 0 :: 0 :: (d2 + 2) :: Rt3
        simp only [stepAR, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hLs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        execute
    · -- R = 0 :: (d1 + 1) :: Rt2
      simp only [stepAR, Option.some.injEq] at h
      subst h
      refine ⟨⟨hLs, Or.inl (by omega)⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encRs]
      execute
  · -- R = (d0 + 1) :: Rt
    simp only [stepAR, Option.some.injEq] at h
    subst h
    have hl5 : 5 ≤ l1 := by
      rcases hm with h5 | ⟨_, _, _, hbad⟩
      · exact h5
      · cases hbad
    refine ⟨⟨hLs, by omega⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encRs]
    execute

theorem step_AR_halts (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ)
    (_ : ValidSeg (.mAR, l1, Ls, R)) (h : stepAR l1 Ls R = none) :
    ∃ cfg', ((evalCfg (.mAR, l1, Ls, R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases R with _ | ⟨_ | d0, Rt⟩
  · simp [stepAR] at h
  · rcases Rt with _ | ⟨_ | d1, Rt2⟩
    · -- R = [0]
      refine ⟨((1 : Fin 2) >> (1 : Fin 2) >> prependOnes l1 (encLs Ls)) {{(4 : Fin 6)}}> default, ?_, rfl⟩
      dsimp only [evalCfg, prependOnes, encRs]
      simp only [zero_cons_default]
      execute
    · rcases Rt2 with _ | ⟨_ | _ | d2, Rt3⟩
      · simp [stepAR] at h
      · cases Rt3 <;> simp [stepAR] at h
      · simp [stepAR] at h
      · simp [stepAR] at h
    · simp [stepAR] at h
  · simp [stepAR] at h

theorem step_DR_2_enter (l6 : ℕ) (Ls : List (ℕ × ℕ)) (Rt : List ℕ) :
    (evalCfg (.mDR, l6 + 6, Ls, 2 :: Rt)) [target_tm]⊢⁺
      fpumpCfg 0 (l6 + 5) Ls (0 :: Rt) := by
  dsimp only [evalCfg, fpumpCfg, prependZeros, prependOnes, encRs]
  execute

theorem step_DR_sound (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mDR, l1, Ls, R)) (h : stepDR l1 Ls R = some s') :
    ValidSeg s' ∧ ((evalCfg (.mDR, l1, Ls, R)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hLs, hl6⟩
  rcases l1 with _ | _ | _ | _ | _ | _ | l6
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases R with _ | ⟨_ | _ | _ | d0, Rt⟩
    · simp [stepDR] at h
    · -- R = 0 :: Rt
      rcases Rt with _ | ⟨d1, Rt2⟩
      · -- R = [0]
        simp only [stepDR, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hLs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        simp only [zero_cons_default]
        execute
      · -- R = 0 :: d1 :: Rt2
        simp only [stepDR, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hLs⟩, by decide, guardCL_cons_of_ge4 1 d1 1 (l6 + 4) Ls (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        execute
    · -- R = 1 :: Rt
      rcases Rt with _ | ⟨d1, Rt2⟩
      · -- R = [1]
        simp only [stepDR, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hLs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        simp only [zero_cons_default]
        execute
      · -- R = 1 :: d1 :: Rt2
        simp only [stepDR, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hLs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        execute
    · -- R = 2 :: Rt
      simp only [stepDR, Option.some.injEq] at h
      subst h
      rcases splitZeros_spec (0 :: Rt) with ⟨heq, hzs, hrem⟩
      rcases fpumpOut_nonempty 0 (splitZeros (0 :: Rt)).1.length (splitZeros (0 :: Rt)).2 with ⟨d_out, Rt_out, hout⟩
      refine ⟨⟨validLs_cons_of_ge3 _ (l6 + 5) Ls (by omega) hLs, by decide, ?_⟩, ?_⟩
      · rw [hout]
        exact guardCL_cons_of_ge4 1 d_out _ (l6 + 5) Ls (by omega)
      · have h1 := step_DR_2_enter l6 Ls Rt
        have h2 := step_FPUMP_sweep (splitZeros (0 :: Rt)).1 0 (l6 + 5) Ls (splitZeros (0 :: Rt)).2 hzs hrem
        rw [← heq] at h2
        exact stepPlus_trans h1 h2
    · -- R = (d0 + 3) :: Rt
      simp only [stepDR, Option.some.injEq] at h
      subst h
      refine ⟨⟨⟨by omega, hLs⟩, by decide, guardCL_cons_of_ge4 1 d0 1 (l6 + 5) Ls (by omega)⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
      execute

theorem step_DR_halts (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ)
    (hv : ValidSeg (.mDR, l1, Ls, R)) (h : stepDR l1 Ls R = none) :
    ∃ cfg', ((evalCfg (.mDR, l1, Ls, R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, hl6⟩
  rcases l1 with _ | _ | _ | _ | _ | _ | l6
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases R with _ | ⟨_ | _ | _ | d0, Rt⟩
    · -- R = []
      refine ⟨((1 : Fin 2) >> prependOnes (l6 + 6) (encLs Ls)) {{(4 : Fin 6)}}> default, ?_, rfl⟩
      dsimp only [evalCfg, prependOnes, encRs]
      execute
    · cases Rt <;> simp [stepDR] at h
    · cases Rt <;> simp [stepDR] at h
    · simp [stepDR] at h
    · simp [stepDR] at h

theorem step_CL_z1_enter (a_u : ℕ) (Ls2 : List (ℕ × ℕ)) (R : List ℕ) :
    (evalCfg (.mCL, 1, (1, a_u + 1) :: Ls2, R)) [target_tm]⊢⁺
      fpumpCfg 0 a_u Ls2 (0 :: R) := by
  dsimp only [evalCfg, fpumpCfg, prependZeros, prependOnes, encLs, encRs]
  execute

theorem step_CL_z_ge3 (z a1 : ℕ) (Ls2 : List (ℕ × ℕ)) (R : List ℕ) :
    (evalCfg (.mCL, 1, (z + 3, a1) :: Ls2, R)) [target_tm]⊢⁺
      evalCfg (.mAR, 2, (z, a1) :: Ls2, 0 :: R) := by
  dsimp only [evalCfg, prependZeros, prependOnes, encLs, encRs]
  execute

theorem fpumpOutCL00_nonempty (k : ℕ) (rem : List ℕ) :
    ∃ d1 Rt', (fpumpOutCL00 k rem).2 = d1 :: Rt' := by
  cases rem with
  | nil => exact ⟨0, [], rfl⟩
  | cons r rs =>
    cases r with
    | zero => exact ⟨0, [], rfl⟩
    | succ d => exact ⟨d, rs, rfl⟩

theorem fpumpOut_zero_add2 (k : ℕ) (rem : List ℕ) :
    fpumpOut 0 (k + 2) rem = ((fpumpOutCL00 k rem).1 + 3, (fpumpOutCL00 k rem).2) := by
  cases rem with
  | nil => simp [fpumpOut, fpumpOutCL00]; omega
  | cons r rs =>
    cases r <;> (simp [fpumpOut, fpumpOutCL00]; omega)

theorem step_CL_sound (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mCL, l1, Ls, R)) (h : stepCL l1 Ls R = some s') :
    ValidSeg s' ∧ ((evalCfg (.mCL, l1, Ls, R)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hLs, hl1, hm⟩
  rcases R with _ | ⟨d0, Rt⟩
  · cases hm
  · rcases l1 with _ | _ | l1'
    · omega
    · -- l1 = 1
      rcases Ls with _ | ⟨⟨_ | _ | _ | z, a1⟩, Ls2⟩
      · -- Ls = []
        simp only [stepCL, Option.some.injEq] at h
        subst h
        refine ⟨⟨trivial, Or.inr ⟨by decide, d0, Rt, rfl⟩⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encLs, encRs]
        execute
      · -- Ls = (0, a1) :: Ls2
        simp only [stepCL, Option.some.injEq] at h
        subst h
        rcases hLs with ⟨ha1, hLs2⟩
        refine ⟨⟨hLs2, by omega, guardCL_of_sum_ge2 (a1 + 1) 0 Ls2 (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        execute
      · -- Ls = (1, a1) :: Ls2
        rcases hLs with ⟨ha1, hLs2⟩
        rcases a1 with _ | a_u
        · omega
        · rcases d0 with _ | d0'
          · -- d0 = 0
            simp only [stepCL, Option.some.injEq] at h
            subst h
            have ha_u3 : 3 ≤ a_u := by
              dsimp only [GuardCL] at hm
              rcases Nat.lt_or_ge (a_u + 1) 4 with hlt | hge
              · have hbad := hm hlt
                omega
              · omega
            rcases splitZeros_spec Rt with ⟨heq, hzs, hrem⟩
            rcases fpumpOutCL00_nonempty (splitZeros Rt).1.length (splitZeros Rt).2 with ⟨d_out, Rt_out, hout⟩
            refine ⟨⟨validLs_cons_of_ge3 _ a_u Ls2 ha_u3 hLs2, Or.inr ⟨by decide, d_out, Rt_out, ?_⟩⟩, ?_⟩
            · rw [hout]
            · have h1 := step_CL_z1_enter a_u Ls2 (0 :: Rt)
              have heq2 : (0 :: 0 :: Rt : List ℕ) = (0 :: 0 :: (splitZeros Rt).1) ++ (splitZeros Rt).2 := by
                simp only [List.cons_append]
                exact congrArg (fun t => 0 :: 0 :: t) heq
              have hzs2 : ∀ x ∈ (0 :: 0 :: (splitZeros Rt).1 : List ℕ), x = 0 := by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | rfl | hx'
                · rfl
                · rfl
                · exact hzs x hx'
              have h2 := step_FPUMP_sweep (0 :: 0 :: (splitZeros Rt).1) 0 a_u Ls2 (splitZeros Rt).2 hzs2 hrem
              rw [← heq2] at h2
              have hlen : (0 :: 0 :: (splitZeros Rt).1).length = (splitZeros Rt).1.length + 2 := rfl
              rw [hlen, fpumpOut_zero_add2] at h2
              have h3 := step_CL_z_ge3 (fpumpOutCL00 (splitZeros Rt).1.length (splitZeros Rt).2).1
                a_u Ls2 (fpumpOutCL00 (splitZeros Rt).1.length (splitZeros Rt).2).2
              exact stepPlus_trans (stepPlus_trans h1 h2) h3
          · -- d0 = d0' + 1
            simp only [stepCL, Option.some.injEq] at h
            subst h
            refine ⟨⟨⟨by omega, hLs2⟩, Or.inr ⟨by decide, d0', Rt, rfl⟩⟩, ?_⟩
            have h1 := step_CL_z1_enter a_u Ls2 ((d0' + 1) :: Rt)
            have h2 := step_FPUMP_sweep [0] 0 a_u Ls2 ((d0' + 1) :: Rt)
              (by intro x hx; simp at hx; exact hx) (Or.inr ⟨d0', Rt, rfl⟩)
            simp only [List.singleton_append, List.length_singleton, fpumpOut] at h2
            have h3 := step_CL_z_ge3 0 a_u Ls2 (d0' :: Rt)
            exact stepPlus_trans (stepPlus_trans h1 h2) h3
      · -- Ls = (2, a1) :: Ls2
        simp only [stepCL, Option.some.injEq] at h
        subst h
        rcases hLs with ⟨ha1, hLs2⟩
        refine ⟨⟨hLs2, Or.inl (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encLs, encRs]
        execute
      · -- Ls = (z + 3, a1) :: Ls2
        simp only [stepCL, Option.some.injEq] at h
        subst h
        rcases hLs with ⟨ha1, hLs2⟩
        exact ⟨⟨validLs_cons_of_ge3 z a1 Ls2 ha1 hLs2, Or.inr ⟨by decide, d0, Rt, rfl⟩⟩,
          step_CL_z_ge3 z a1 Ls2 (d0 :: Rt)⟩
    · -- l1 = l1' + 2
      simp only [stepCL, Option.some.injEq] at h
      subst h
      have hg' : GuardCL (l1' + 1) (d0 + 1) Ls := by
        rcases Ls with _ | ⟨⟨_ | _ | z, a⟩, rest⟩
        · trivial
        · trivial
        · dsimp only [GuardCL] at hm ⊢
          intro hlt
          have := hm hlt
          omega
        · trivial
      refine ⟨⟨hLs, by omega, hg'⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encRs]
      execute

theorem step_CL_halts (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ)
    (hv : ValidSeg (.mCL, l1, Ls, R)) (h : stepCL l1 Ls R = none) :
    ∃ cfg', ((evalCfg (.mCL, l1, Ls, R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hLs, hl1, hm⟩
  rcases R with _ | ⟨d0, Rt⟩
  · cases hm
  · rcases l1 with _ | _ | l1'
    · omega
    · rcases Ls with _ | ⟨⟨_ | _ | _ | z, a1⟩, Ls2⟩
      · simp [stepCL] at h
      · simp [stepCL] at h
      · rcases hLs with ⟨ha1, _⟩
        rcases a1 with _ | a_u
        · omega
        · cases d0 <;> simp [stepCL] at h
      · simp [stepCL] at h
      · simp [stepCL] at h
    · simp [stepCL] at h

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => stepAR s.2.1 s.2.2.1 s.2.2.2
  | .mDR => stepDR s.2.1 s.2.2.1 s.2.2.2
  | .mCL => stepCL s.2.1 s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, l1, Ls, Rs⟩
  cases m with
  | mAR => exact step_AR_sound l1 Ls Rs s' hv h
  | mDR => exact step_DR_sound l1 Ls Rs s' hv h
  | mCL => exact step_CL_sound l1 Ls Rs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, l1, Ls, Rs⟩
    cases m with
    | mAR =>
      rcases step_AR_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mDR =>
      rcases step_DR_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mCL =>
      rcases step_CL_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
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
    ⟨[.mAR, .mDR, .mCL], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RD_1LC0RF_1LD0LB_1RE0RB_HHH1RA_0LA1RC
