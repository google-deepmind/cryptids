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
# Busy Beaver Machine `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0LE_HHH1LD_1LE1LB_1RA0LF_0RD1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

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

/-- Three boundary head modes of `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`. -/
inductive SegMode where
  | mDL
  | mBL
  | mAR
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

/-- Left unary codeword `1^(d+1) ++ [0]`. -/
def sWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: sWord d

/-- Curried helper for `rBlockWord`: `0^(z+1) ++ 1^(a+1)`. -/
def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord a
  | z + 1, a => 0 :: rBlockAux z a

/-- Right stack codeword `(z, a) ↦ 0^(z+1) ++ 1^(a+1)`. -/
def rBlockWord (p : ℕ × ℕ) : List (Fin 2) :=
  rBlockAux p.1 p.2

/-- Direct right-folded right block stack encoding. -/
def encRs : List (ℕ × ℕ) → zB
  | [] => default
  | (z, a) :: Rs => prependZeros (z + 1) ((1 : Fin 2) >> prependOnes a (encRs Rs))

/-- Direct right-folded left unary stack encoding. -/
def encLs : List ℕ → zB
  | [] => default
  | d :: Ls => (1 : Fin 2) >> prependOnes d ((0 : Fin 2) >> encLs Ls)

abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Right stack invariant: every block `(0, a)` has `2 ≤ a`, and `(z + 1, a)` has `3 ≤ a`. -/
def ValidRs : List (ℕ × ℕ) → Prop
  | [] => True
  | (0, a) :: rest => 2 ≤ a ∧ ValidRs rest
  | (_ + 1, a) :: rest => 3 ≤ a ∧ ValidRs rest

/-- Coupling guard in `.mAR` preventing `(1, 3)` from entering a `≥ 2`-zero `FPUMP` sweep. -/
def GuardAR (r1 d0 : ℕ) : List (ℕ × ℕ) → Prop
  | (1, a) :: _ => a < 4 → 2 ≤ r1 + d0
  | _ => True

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mDL, r1, Rs, L) =>
    ValidRs Rs ∧ (5 ≤ r1 ∨ (2 ≤ r1 ∧ ∃ d1 Lt, L = 0 :: d1 :: Lt))
  | (.mBL, r1, Rs, _) =>
    ValidRs Rs ∧ 6 ≤ r1
  | (.mAR, r1, Rs, L) =>
    ValidRs Rs ∧ 1 ≤ r1 ∧
    match L with
    | [] => False
    | d0 :: _ => GuardAR r1 d0 Rs

/-- Left half-tape unary stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map sWord)]

/-- Two-region right half-tape: leading `[1]` run `.reg` plus `(z, a)` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map rBlockWord)]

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

theorem rBlockAux_append (z a : ℕ) (t : zB) :
    rBlockAux z a +> t = prependZeros (z + 1) ((1 : Fin 2) >> prependOnes a t) := by
  induction z with
  | zero =>
    simp only [rBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord a +> t) =
      (0 : Fin 2) >> (1 : Fin 2) >> prependOnes a t
    rw [onesWord_append]
  | succ z ih =>
    simp only [rBlockAux, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem rBlockWord_append (p : ℕ × ℕ) (Rs : List (ℕ × ℕ)) :
    rBlockWord p +> encRs Rs = encRs (p :: Rs) := by
  rcases p with ⟨z, a⟩
  exact rBlockAux_append z a (encRs Rs)

theorem evalSegmentedHalf_rWord :
    ∀ Rs : List (ℕ × ℕ), evalSegmentedHalf [.finWord (Rs.map rBlockWord)] = encRs Rs
  | [] => by simp [encRs, evalSegmentedHalf, evalSegRegion]
  | p :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, rBlockWord_append]

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List ℕ, evalSegmentedHalf [.finWord (Ls.map sWord)] = encLs Ls
  | [] => by simp [encLs, evalSegmentedHalf, evalSegRegion]
  | d :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih]
    exact sWord_append d (encLs rest)

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encLs s.2.2.2 := by
  rcases s with ⟨_, _, _, Ls⟩
  exact evalSegmentedHalf_lWord Ls

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependOnes s.2.1 (encRs s.2.2.1) := by
  rcases s with ⟨_, r1, Rs, _⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ r1) +> evalSegmentedHalf [.finWord (Rs.map rBlockWord)] = _
  rw [evalSegmentedHalf_rWord, ones_pow_append]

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

theorem noFactor_010_encRs :
    ∀ Rs : List (ℕ × ℕ), ValidRs Rs → WordRunStack.NoFactor [0, 1, 0] (encRs Rs)
  | [], _ => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | (z, a) :: rest, hv => by
    have h_pair : 2 ≤ a ∧ ValidRs rest := by
      cases z with
      | zero => exact hv
      | succ _ =>
        dsimp only [ValidRs] at hv
        exact ⟨by omega, hv.2⟩
    rcases h_pair with ⟨ha, hrest⟩
    rcases a with _ | a1
    · omega
    · have ih := noFactor_010_encRs rest hrest
      have h11 := noFactor_010_prependOnes (a1 + 2) (encRs rest) ih
      simp only [prependOnes] at h11
      exact noFactor_010_prependZeros_11 z (prependOnes a1 (encRs rest)) h11

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1, 0]
    (fun s hv => by
      rcases s with ⟨m, r1, Rs, _⟩
      have hRs : ValidRs Rs := by cases m <;> exact hv.1
      rw [evalSegmentedHalf_segsR]
      exact noFactor_010_prependOnes r1 _ (noFactor_010_encRs Rs hRs))

theorem noFactor_001_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLs :
    ∀ Ls : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLs Ls)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | d :: rest => by
    have ih := noFactor_001_encLs rest
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> encLs rest) := by
      cases rest with
      | nil =>
        simp only [encLs, zero_cons_default] at ih ⊢
        exact ih
      | cons d2 rest2 =>
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ ih 1 (by decide)
          (by simp only [encLs]; rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h1 := noFactor_001_prependOnes (d + 1) ((0 : Fin 2) >> encLs rest) h0
    simpa only [encLs, prependOnes] using h1

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_001_encLs s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encLs s.2.2.2
  let Rb := prependOnes s.2.1 (encRs s.2.2.1)
  match s.1 with
  | .mDL => Lb <{{(3 : Fin 6)}} Rb
  | .mBL => Lb <{{(1 : Fin 6)}} Rb
  | .mAR => Lb {{(0 : Fin 6)}}> Rb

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
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, r1, Rs, Ls⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, r1, Rs, Ls⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, r1, Rs, Ls⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mAR, 3, [], [0])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨trivial, by decide, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependOnes, encRs, encLs]
  simp only [zero_cons_default]
  execute

/-- Splits a left unary stack into its maximal leading-zero prefix and remainder. -/
def splitZeros : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | 0 :: xs =>
    let sr := splitZeros xs
    (0 :: sr.1, sr.2)
  | (d + 1) :: xs => ([], (d + 1) :: xs)

theorem splitZeros_spec (L : List ℕ) :
    L = (splitZeros L).1 ++ (splitZeros L).2 ∧
    (∀ x ∈ (splitZeros L).1, x = 0) ∧
    ((splitZeros L).2 = [] ∨ ∃ d Lt, (splitZeros L).2 = (d + 1) :: Lt) := by
  induction L with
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
def fpumpCfg (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (L : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  encLs L <{{(5 : Fin 6)}} (prependZeros (zf0 + 2) ((1 : Fin 2) >> prependOnes a_u (encRs Rs_u)))

/-- Output `(z_out, L_out)` of an `FPUMP` sweep over `k` leading zeros followed by `rem`. -/
def fpumpOut (zf0 k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (zf0 + 2 * k, [0])
  | 0 :: _ => (zf0 + 2 * k, [0])
  | (d + 1) :: Lt => (zf0 + 2 * k + 1, d :: Lt)

/-- Shifted output `(z_out - 3, L_out)` when `AR` on `(1, a_u + 1)` scans `0 :: 0 :: Lt`. -/
def fpumpOutAR00 (k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (2 * k + 1, [0])
  | 0 :: _ => (2 * k + 1, [0])
  | (d + 1) :: Lt => (2 * k + 2, d :: Lt)

theorem step_FPUMP_zero (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (Lt : List ℕ) :
    (fpumpCfg zf0 a_u Rs_u (0 :: Lt)) [target_tm]⊢⁺ fpumpCfg (zf0 + 2) a_u Rs_u Lt := by
  dsimp only [fpumpCfg, prependZeros, encLs, prependOnes]
  execute

theorem step_FPUMP_nil (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) :
    (fpumpCfg zf0 a_u Rs_u []) [target_tm]⊢⁺
      evalCfg (.mAR, 1, (zf0, a_u) :: Rs_u, [0]) := by
  dsimp only [fpumpCfg, evalCfg, prependZeros, prependOnes, encRs, encLs]
  simp only [zero_cons_default]
  execute

theorem step_FPUMP_pos (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (d : ℕ) (Lt : List ℕ) :
    (fpumpCfg zf0 a_u Rs_u ((d + 1) :: Lt)) [target_tm]⊢⁺
      evalCfg (.mAR, 1, (zf0 + 1, a_u) :: Rs_u, d :: Lt) := by
  dsimp only [fpumpCfg, evalCfg, prependZeros, prependOnes, encRs, encLs]
  execute

/-- Full-list `FPUMP` reachability across an arbitrary prefix `zs : List ℕ` of zero blocks. -/
theorem step_FPUMP_sweep (zs : List ℕ) (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (rem : List ℕ)
    (hzs : ∀ x ∈ zs, x = 0)
    (hrem : rem = [] ∨ ∃ d Lt, rem = (d + 1) :: Lt) :
    (fpumpCfg zf0 a_u Rs_u (zs ++ rem)) [target_tm]⊢⁺
      evalCfg (.mAR, 1, ((fpumpOut zf0 zs.length rem).1, a_u) :: Rs_u,
        (fpumpOut zf0 zs.length rem).2) := by
  induction zs generalizing zf0 with
  | nil =>
    rcases hrem with rfl | ⟨d, Lt, rfl⟩
    · simpa [fpumpOut] using step_FPUMP_nil zf0 a_u Rs_u
    · simpa [fpumpOut] using step_FPUMP_pos zf0 a_u Rs_u d Lt
  | cons x zs' ih =>
    have hx : x = 0 := hzs x (by simp)
    subst hx
    have hzs' : ∀ y ∈ zs', y = 0 := fun y hy => hzs y (by simp [hy])
    have h1 := step_FPUMP_zero zf0 a_u Rs_u (zs' ++ rem)
    have h2 := ih (zf0 + 2) hzs'
    have h_eq : fpumpOut (zf0 + 2) zs'.length rem = fpumpOut zf0 (0 :: zs').length rem := by
      cases rem with
      | nil => simp [fpumpOut]; omega
      | cons r rs => cases r <;> (simp [fpumpOut]; omega)
    rw [h_eq] at h2
    exact stepPlus_trans h1 h2

theorem fpumpOut_nonempty (zf0 k : ℕ) (rem : List ℕ) :
    ∃ d0 Lt, (fpumpOut zf0 k rem).2 = d0 :: Lt := by
  cases rem with
  | nil => exact ⟨0, [], rfl⟩
  | cons r rs =>
    cases r with
    | zero => exact ⟨0, [], rfl⟩
    | succ d => exact ⟨d, rs, rfl⟩

/-- Macro-transition from `.mDL`. -/
def stepDL (r1 : ℕ) (Rs : List (ℕ × ℕ)) : List ℕ → Option SegState
  | [] => some (.mAR, r1 + 1, Rs, [0])
  | [0] => none
  | 0 :: (d1 + 1) :: Lt => some (.mDL, r1 + 3, Rs, d1 :: Lt)
  | [0, 0] => some (.mDL, r1 + 3, Rs, [])
  | [0, 0, 0] => some (.mDL, r1 + 4, Rs, [])
  | 0 :: 0 :: 0 :: d3 :: Lt => some (.mAR, r1 + 5, Rs, (d3 + 1) :: Lt)
  | 0 :: 0 :: 1 :: Lt =>
    let sr := splitZeros Lt
    let out := fpumpOut 1 sr.1.length sr.2
    some (.mAR, 1, (out.1, r1 + 3) :: Rs, out.2)
  | 0 :: 0 :: (d2 + 2) :: Lt => some (.mAR, 1, (0, r1 + 3) :: Rs, d2 :: Lt)
  | (d0 + 1) :: Lt => some (.mBL, r1 + 1, Rs, d0 :: Lt)

/-- Macro-transition from `.mBL` (`6 ≤ r1` under `ValidSeg`). -/
def stepBL : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | r6 + 6, Rs, L =>
    match L with
    | [] => none
    | [0] => some (.mAR, 1, (2, r6 + 4) :: Rs, [0])
    | 0 :: d1 :: Lt => some (.mAR, 1, (1, r6 + 4) :: Rs, d1 :: Lt)
    | [1] => some (.mAR, 1, (0, r6 + 5) :: Rs, [0])
    | 1 :: d1 :: Lt => some (.mAR, 1, (0, r6 + 5) :: Rs, (d1 + 1) :: Lt)
    | 2 :: Lt =>
      let sr := splitZeros (0 :: Lt)
      let out := fpumpOut 0 sr.1.length sr.2
      some (.mAR, 1, (out.1, r6 + 5) :: Rs, out.2)
    | (d0 + 3) :: Lt => some (.mAR, 1, (1, r6 + 5) :: Rs, d0 :: Lt)
  | _, _, _ => none

/-- Macro-transition from `.mAR`. -/
def stepAR : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | 0, _, _ => none
  | _, _, [] => none
  | r1' + 2, Rs, d0 :: Lt => some (.mAR, r1' + 1, Rs, (d0 + 1) :: Lt)
  | 1, [], d0 :: Lt => some (.mDL, 2, [], 0 :: d0 :: Lt)
  | 1, (0, a1) :: Rs2, d0 :: Lt => some (.mAR, a1 + 1, Rs2, 0 :: d0 :: Lt)
  | 1, (1, 0) :: _, _ :: _ => none
  | 1, (1, a_u + 1) :: Rs2, (d0' + 1) :: Lt =>
    some (.mDL, 2, (0, a_u) :: Rs2, 0 :: d0' :: Lt)
  | 1, (1, a_u + 1) :: Rs2, 0 :: Lt =>
    let sr := splitZeros Lt
    let out := fpumpOutAR00 sr.1.length sr.2
    some (.mDL, 2, (out.1, a_u) :: Rs2, 0 :: out.2)
  | 1, (2, a1) :: Rs2, d0 :: Lt => some (.mDL, a1 + 3, Rs2, 0 :: d0 :: Lt)
  | 1, (z + 3, a1) :: Rs2, d0 :: Lt => some (.mDL, 2, (z, a1) :: Rs2, 0 :: d0 :: Lt)

theorem guardAR_of_sum_ge2 (r1 d0 : ℕ) (Rs : List (ℕ × ℕ)) (h : 2 ≤ r1 + d0) :
    GuardAR r1 d0 Rs := by
  rcases Rs with _ | ⟨⟨_ | _ | z, a⟩, rest⟩
  · trivial
  · trivial
  · exact fun _ => h
  · trivial

theorem validRs_cons_of_ge3 (z a : ℕ) (Rs : List (ℕ × ℕ)) (ha : 3 ≤ a) (hRs : ValidRs Rs) :
    ValidRs ((z, a) :: Rs) := by
  cases z with
  | zero => exact ⟨by omega, hRs⟩
  | succ _ => exact ⟨ha, hRs⟩

theorem guardAR_cons_of_ge4 (r1 d0 z a : ℕ) (Rs : List (ℕ × ℕ)) (ha : 4 ≤ a) :
    GuardAR r1 d0 ((z, a) :: Rs) := by
  cases z with
  | zero => trivial
  | succ z' =>
    cases z' with
    | zero => intro hlt; omega
    | succ _ => trivial

theorem step_DL_001_enter (r1 : ℕ) (Rs : List (ℕ × ℕ)) (Lt : List ℕ) :
    (evalCfg (.mDL, r1, Rs, 0 :: 0 :: 1 :: Lt)) [target_tm]⊢⁺
      fpumpCfg 1 (r1 + 3) Rs Lt := by
  dsimp only [evalCfg, fpumpCfg, prependZeros, prependOnes, encLs]
  execute

theorem step_DL_sound (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mDL, r1, Rs, L)) (h : stepDL r1 Rs L = some s') :
    ValidSeg s' ∧ ((evalCfg (.mDL, r1, Rs, L)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hRs, hm⟩
  have hr2 : 2 ≤ r1 := by
    rcases hm with h5 | ⟨h2, _⟩ <;> omega
  rcases L with _ | ⟨_ | d0, Lt⟩
  · -- L = []
    simp only [stepDL, Option.some.injEq] at h
    subst h
    have hr5 : 5 ≤ r1 := by
      rcases hm with h5 | ⟨_, _, _, hbad⟩
      · exact h5
      · cases hbad
    refine ⟨⟨hRs, by omega, guardAR_of_sum_ge2 (r1 + 1) 0 Rs (by omega)⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encLs]
    simp only [zero_cons_default]
    execute
  · -- L = 0 :: Lt
    rcases Lt with _ | ⟨_ | d1, Lt2⟩
    · simp [stepDL] at h
    · -- L = 0 :: 0 :: Lt2
      rcases Lt2 with _ | ⟨_ | _ | d2, Lt3⟩
      · -- L = [0, 0]
        simp only [stepDL, Option.some.injEq] at h
        subst h
        refine ⟨⟨hRs, Or.inl (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encLs]
        simp only [zero_cons_default]
        execute
      · -- L = 0 :: 0 :: 0 :: Lt3
        rcases Lt3 with _ | ⟨d3, Lt4⟩
        · -- L = [0, 0, 0]
          simp only [stepDL, Option.some.injEq] at h
          subst h
          refine ⟨⟨hRs, Or.inl (by omega)⟩, ?_⟩
          dsimp only [evalCfg, prependOnes, encLs]
          simp only [zero_cons_default]
          execute
        · -- L = 0 :: 0 :: 0 :: d3 :: Lt4
          simp only [stepDL, Option.some.injEq] at h
          subst h
          refine ⟨⟨hRs, by omega, guardAR_of_sum_ge2 (r1 + 5) (d3 + 1) Rs (by omega)⟩, ?_⟩
          dsimp only [evalCfg, prependOnes, encLs]
          execute
      · -- L = 0 :: 0 :: 1 :: Lt3
        simp only [stepDL, Option.some.injEq] at h
        subst h
        rcases splitZeros_spec Lt3 with ⟨heq, hzs, hrem⟩
        rcases fpumpOut_nonempty 1 (splitZeros Lt3).1.length (splitZeros Lt3).2 with ⟨d_out, Lt_out, hout⟩
        refine ⟨⟨validRs_cons_of_ge3 _ (r1 + 3) Rs (by omega) hRs, by decide, ?_⟩, ?_⟩
        · rw [hout]
          exact guardAR_cons_of_ge4 1 d_out _ (r1 + 3) Rs (by omega)
        · have h1 := step_DL_001_enter r1 Rs Lt3
          have h2 := step_FPUMP_sweep (splitZeros Lt3).1 1 (r1 + 3) Rs (splitZeros Lt3).2 hzs hrem
          rw [← heq] at h2
          exact stepPlus_trans h1 h2
      · -- L = 0 :: 0 :: (d2 + 2) :: Lt3
        simp only [stepDL, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hRs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        execute
    · -- L = 0 :: (d1 + 1) :: Lt2
      simp only [stepDL, Option.some.injEq] at h
      subst h
      refine ⟨⟨hRs, Or.inl (by omega)⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encLs]
      execute
  · -- L = (d0 + 1) :: Lt
    simp only [stepDL, Option.some.injEq] at h
    subst h
    have hr5 : 5 ≤ r1 := by
      rcases hm with h5 | ⟨_, _, _, hbad⟩
      · exact h5
      · cases hbad
    refine ⟨⟨hRs, by omega⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encLs]
    execute

theorem step_DL_halts (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ)
    (_ : ValidSeg (.mDL, r1, Rs, L)) (h : stepDL r1 Rs L = none) :
    ∃ cfg', ((evalCfg (.mDL, r1, Rs, L)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases L with _ | ⟨_ | d0, Lt⟩
  · simp [stepDL] at h
  · rcases Lt with _ | ⟨_ | d1, Lt2⟩
    · -- L = [0]
      refine ⟨default <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes r1 (encRs Rs)), ?_, rfl⟩
      dsimp only [evalCfg, prependOnes, encLs]
      simp only [zero_cons_default]
      execute
    · rcases Lt2 with _ | ⟨_ | _ | d2, Lt3⟩
      · simp [stepDL] at h
      · cases Lt3 <;> simp [stepDL] at h
      · simp [stepDL] at h
      · simp [stepDL] at h
    · simp [stepDL] at h
  · simp [stepDL] at h

theorem step_BL_2_enter (r6 : ℕ) (Rs : List (ℕ × ℕ)) (Lt : List ℕ) :
    (evalCfg (.mBL, r6 + 6, Rs, 2 :: Lt)) [target_tm]⊢⁺
      fpumpCfg 0 (r6 + 5) Rs (0 :: Lt) := by
  dsimp only [evalCfg, fpumpCfg, prependZeros, prependOnes, encLs]
  execute

theorem step_BL_sound (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mBL, r1, Rs, L)) (h : stepBL r1 Rs L = some s') :
    ValidSeg s' ∧ ((evalCfg (.mBL, r1, Rs, L)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hRs, hr6⟩
  rcases r1 with _ | _ | _ | _ | _ | _ | r6
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases L with _ | ⟨_ | _ | _ | d0, Lt⟩
    · simp [stepBL] at h
    · -- L = 0 :: Lt
      rcases Lt with _ | ⟨d1, Lt2⟩
      · -- L = [0]
        simp only [stepBL, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hRs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        simp only [zero_cons_default]
        execute
      · -- L = 0 :: d1 :: Lt2
        simp only [stepBL, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hRs⟩, by decide, guardAR_cons_of_ge4 1 d1 1 (r6 + 4) Rs (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        execute
    · -- L = 1 :: Lt
      rcases Lt with _ | ⟨d1, Lt2⟩
      · -- L = [1]
        simp only [stepBL, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hRs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        simp only [zero_cons_default]
        execute
      · -- L = 1 :: d1 :: Lt2
        simp only [stepBL, Option.some.injEq] at h
        subst h
        refine ⟨⟨⟨by omega, hRs⟩, by decide, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        execute
    · -- L = 2 :: Lt
      simp only [stepBL, Option.some.injEq] at h
      subst h
      rcases splitZeros_spec (0 :: Lt) with ⟨heq, hzs, hrem⟩
      rcases fpumpOut_nonempty 0 (splitZeros (0 :: Lt)).1.length (splitZeros (0 :: Lt)).2 with ⟨d_out, Lt_out, hout⟩
      refine ⟨⟨validRs_cons_of_ge3 _ (r6 + 5) Rs (by omega) hRs, by decide, ?_⟩, ?_⟩
      · rw [hout]
        exact guardAR_cons_of_ge4 1 d_out _ (r6 + 5) Rs (by omega)
      · have h1 := step_BL_2_enter r6 Rs Lt
        have h2 := step_FPUMP_sweep (splitZeros (0 :: Lt)).1 0 (r6 + 5) Rs (splitZeros (0 :: Lt)).2 hzs hrem
        rw [← heq] at h2
        exact stepPlus_trans h1 h2
    · -- L = (d0 + 3) :: Lt
      simp only [stepBL, Option.some.injEq] at h
      subst h
      refine ⟨⟨⟨by omega, hRs⟩, by decide, guardAR_cons_of_ge4 1 d0 1 (r6 + 5) Rs (by omega)⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
      execute

theorem step_BL_halts (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ)
    (hv : ValidSeg (.mBL, r1, Rs, L)) (h : stepBL r1 Rs L = none) :
    ∃ cfg', ((evalCfg (.mBL, r1, Rs, L)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, hr6⟩
  rcases r1 with _ | _ | _ | _ | _ | _ | r6
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases L with _ | ⟨_ | _ | _ | d0, Lt⟩
    · -- L = []
      refine ⟨default <{{(2 : Fin 6)}} ((1 : Fin 2) >> prependOnes (r6 + 6) (encRs Rs)), ?_, rfl⟩
      dsimp only [evalCfg, prependOnes, encLs]
      execute
    · cases Lt <;> simp [stepBL] at h
    · cases Lt <;> simp [stepBL] at h
    · simp [stepBL] at h
    · simp [stepBL] at h

theorem step_AR_z1_enter (a_u : ℕ) (Rs2 : List (ℕ × ℕ)) (L : List ℕ) :
    (evalCfg (.mAR, 1, (1, a_u + 1) :: Rs2, L)) [target_tm]⊢⁺
      fpumpCfg 0 a_u Rs2 (0 :: L) := by
  dsimp only [evalCfg, fpumpCfg, prependZeros, prependOnes, encRs, encLs]
  execute

theorem step_AR_z_ge3 (z a1 : ℕ) (Rs2 : List (ℕ × ℕ)) (L : List ℕ) :
    (evalCfg (.mAR, 1, (z + 3, a1) :: Rs2, L)) [target_tm]⊢⁺
      evalCfg (.mDL, 2, (z, a1) :: Rs2, 0 :: L) := by
  dsimp only [evalCfg, prependZeros, prependOnes, encRs, encLs]
  execute

theorem fpumpOutAR00_nonempty (k : ℕ) (rem : List ℕ) :
    ∃ d1 Lt', (fpumpOutAR00 k rem).2 = d1 :: Lt' := by
  cases rem with
  | nil => exact ⟨0, [], rfl⟩
  | cons r rs =>
    cases r with
    | zero => exact ⟨0, [], rfl⟩
    | succ d => exact ⟨d, rs, rfl⟩

theorem fpumpOut_zero_add2 (k : ℕ) (rem : List ℕ) :
    fpumpOut 0 (k + 2) rem = ((fpumpOutAR00 k rem).1 + 3, (fpumpOutAR00 k rem).2) := by
  cases rem with
  | nil => simp [fpumpOut, fpumpOutAR00]; omega
  | cons r rs =>
    cases r <;> (simp [fpumpOut, fpumpOutAR00]; omega)

theorem step_AR_sound (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mAR, r1, Rs, L)) (h : stepAR r1 Rs L = some s') :
    ValidSeg s' ∧ ((evalCfg (.mAR, r1, Rs, L)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hRs, hr1, hm⟩
  rcases L with _ | ⟨d0, Lt⟩
  · cases hm
  · rcases r1 with _ | _ | r1'
    · omega
    · -- r1 = 1
      rcases Rs with _ | ⟨⟨_ | _ | _ | z, a1⟩, Rs2⟩
      · -- Rs = []
        simp only [stepAR, Option.some.injEq] at h
        subst h
        refine ⟨⟨trivial, Or.inr ⟨by decide, d0, Lt, rfl⟩⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encRs, encLs]
        execute
      · -- Rs = (0, a1) :: Rs2
        simp only [stepAR, Option.some.injEq] at h
        subst h
        rcases hRs with ⟨ha1, hRs2⟩
        refine ⟨⟨hRs2, by omega, guardAR_of_sum_ge2 (a1 + 1) 0 Rs2 (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        execute
      · -- Rs = (1, a1) :: Rs2
        rcases hRs with ⟨ha1, hRs2⟩
        rcases a1 with _ | a_u
        · omega
        · rcases d0 with _ | d0'
          · -- d0 = 0
            simp only [stepAR, Option.some.injEq] at h
            subst h
            have ha_u3 : 3 ≤ a_u := by
              dsimp only [GuardAR] at hm
              rcases Nat.lt_or_ge (a_u + 1) 4 with hlt | hge
              · have hbad := hm hlt
                omega
              · omega
            rcases splitZeros_spec Lt with ⟨heq, hzs, hrem⟩
            rcases fpumpOutAR00_nonempty (splitZeros Lt).1.length (splitZeros Lt).2 with ⟨d_out, Lt_out, hout⟩
            refine ⟨⟨validRs_cons_of_ge3 _ a_u Rs2 ha_u3 hRs2, Or.inr ⟨by decide, d_out, Lt_out, ?_⟩⟩, ?_⟩
            · rw [hout]
            · have h1 := step_AR_z1_enter a_u Rs2 (0 :: Lt)
              have heq2 : (0 :: 0 :: Lt : List ℕ) = (0 :: 0 :: (splitZeros Lt).1) ++ (splitZeros Lt).2 := by
                simp only [List.cons_append]
                exact congrArg (fun t => 0 :: 0 :: t) heq
              have hzs2 : ∀ x ∈ (0 :: 0 :: (splitZeros Lt).1 : List ℕ), x = 0 := by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | rfl | hx'
                · rfl
                · rfl
                · exact hzs x hx'
              have h2 := step_FPUMP_sweep (0 :: 0 :: (splitZeros Lt).1) 0 a_u Rs2 (splitZeros Lt).2 hzs2 hrem
              rw [← heq2] at h2
              have hlen : (0 :: 0 :: (splitZeros Lt).1).length = (splitZeros Lt).1.length + 2 := rfl
              rw [hlen, fpumpOut_zero_add2] at h2
              have h3 := step_AR_z_ge3 (fpumpOutAR00 (splitZeros Lt).1.length (splitZeros Lt).2).1
                a_u Rs2 (fpumpOutAR00 (splitZeros Lt).1.length (splitZeros Lt).2).2
              exact stepPlus_trans (stepPlus_trans h1 h2) h3
          · -- d0 = d0' + 1
            simp only [stepAR, Option.some.injEq] at h
            subst h
            refine ⟨⟨⟨by omega, hRs2⟩, Or.inr ⟨by decide, d0', Lt, rfl⟩⟩, ?_⟩
            have h1 := step_AR_z1_enter a_u Rs2 ((d0' + 1) :: Lt)
            have h2 := step_FPUMP_sweep [0] 0 a_u Rs2 ((d0' + 1) :: Lt)
              (by intro x hx; simp at hx; exact hx) (Or.inr ⟨d0', Lt, rfl⟩)
            simp only [List.singleton_append, List.length_singleton, fpumpOut] at h2
            have h3 := step_AR_z_ge3 0 a_u Rs2 (d0' :: Lt)
            exact stepPlus_trans (stepPlus_trans h1 h2) h3
      · -- Rs = (2, a1) :: Rs2
        simp only [stepAR, Option.some.injEq] at h
        subst h
        rcases hRs with ⟨ha1, hRs2⟩
        refine ⟨⟨hRs2, Or.inl (by omega)⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, prependZeros, encRs, encLs]
        execute
      · -- Rs = (z + 3, a1) :: Rs2
        simp only [stepAR, Option.some.injEq] at h
        subst h
        rcases hRs with ⟨ha1, hRs2⟩
        exact ⟨⟨validRs_cons_of_ge3 z a1 Rs2 ha1 hRs2, Or.inr ⟨by decide, d0, Lt, rfl⟩⟩,
          step_AR_z_ge3 z a1 Rs2 (d0 :: Lt)⟩
    · -- r1 = r1' + 2
      simp only [stepAR, Option.some.injEq] at h
      subst h
      have hg' : GuardAR (r1' + 1) (d0 + 1) Rs := by
        rcases Rs with _ | ⟨⟨_ | _ | z, a⟩, rest⟩
        · trivial
        · trivial
        · dsimp only [GuardAR] at hm ⊢
          intro hlt
          have := hm hlt
          omega
        · trivial
      refine ⟨⟨hRs, by omega, hg'⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encLs]
      execute

theorem step_AR_halts (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ)
    (hv : ValidSeg (.mAR, r1, Rs, L)) (h : stepAR r1 Rs L = none) :
    ∃ cfg', ((evalCfg (.mAR, r1, Rs, L)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hRs, hr1, hm⟩
  rcases L with _ | ⟨d0, Lt⟩
  · cases hm
  · rcases r1 with _ | _ | r1'
    · omega
    · rcases Rs with _ | ⟨⟨_ | _ | _ | z, a1⟩, Rs2⟩
      · simp [stepAR] at h
      · simp [stepAR] at h
      · rcases hRs with ⟨ha1, _⟩
        rcases a1 with _ | a_u
        · omega
        · cases d0 <;> simp [stepAR] at h
      · simp [stepAR] at h
      · simp [stepAR] at h
    · simp [stepAR] at h

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mDL => stepDL s.2.1 s.2.2.1 s.2.2.2
  | .mBL => stepBL s.2.1 s.2.2.1 s.2.2.2
  | .mAR => stepAR s.2.1 s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, r1, Rs, Ls⟩
  cases m with
  | mDL => exact step_DL_sound r1 Rs Ls s' hv h
  | mBL => exact step_BL_sound r1 Rs Ls s' hv h
  | mAR => exact step_AR_sound r1 Rs Ls s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, r1, Rs, Ls⟩
    cases m with
    | mDL =>
      rcases step_DL_halts r1 Rs Ls hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mBL =>
      rcases step_BL_halts r1 Rs Ls hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mAR =>
      rcases step_AR_halts r1 Rs Ls hv hsm with ⟨cfg', hp, hn⟩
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
    ⟨[.mDL, .mBL, .mAR], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RE_1LC0LE_HHH1LD_1LE1LB_1RA0LF_0RD1LA
