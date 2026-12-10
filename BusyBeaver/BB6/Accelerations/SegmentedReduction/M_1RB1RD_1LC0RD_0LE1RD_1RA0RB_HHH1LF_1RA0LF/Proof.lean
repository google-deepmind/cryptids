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
# Busy Beaver Machine `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1LC0RD_0LE1RD_1RA0RB_HHH1LF_1RA0LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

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

/-- Two boundary head modes of `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`:
    rightward entry `.mA` (`A = 0`) and leftward unary sweep `.mF` (`F = 5`). -/
inductive SegMode where
  | mA
  | mF
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Run of `a + 2` ones as a finite list. -/
def onesWord2 : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | a + 1 => 1 :: onesWord2 a

/-- Curried helper for `lBlockWord`: `0^(z+1) ++ 1^(a+2)`. -/
def lBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord2 a
  | z + 1, a => 0 :: lBlockAux z a

/-- Left stack codeword `(z, a) ↦ 0^(z+1) ++ 1^(a+2)`. -/
def lBlockWord (p : ℕ × ℕ) : List (Fin 2) :=
  lBlockAux p.1 p.2

/-- Right stack codeword `z ↦ 0^z ++ [1]`. -/
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

/-- Direct right-folded left block stack encoding. -/
def encLs : List (ℕ × ℕ) → zB
  | [] => default
  | (z, a) :: Ls => prependZeros (z + 1) ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes a (encLs Ls))

/-- Direct right-folded right zero-run stack encoding. -/
def encZs : List ℕ → zB
  | [] => default
  | z :: Zs => prependZeros z ((1 : Fin 2) >> encZs Zs)

abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Right stack invariant forbidding `(d + 2) :: 0` (`[0, 0, 1, 1]` on the right half-tape). -/
def ValidZs : List ℕ → Prop
  | [] => True
  | 0 :: rest => ValidZs rest
  | 1 :: rest => ValidZs rest
  | (_ + 2) :: [] => True
  | (_ + 2) :: 0 :: _ => False
  | (_ + 2) :: (y + 1) :: rest => ValidZs ((y + 1) :: rest)

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mA, k, _, Zs) => 1 ≤ k ∧ ValidZs Zs
  | (.mF, _, _, Zs) => ValidZs Zs ∧ ∃ Zt, Zs = 0 :: 1 :: Zt

/-- Two-region left half-tape: leading `[1]` run `.reg` plus `(z, a)` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lBlockWord)]

/-- Right half-tape `0^z 1` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map zWord)]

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

theorem onesWord2_append (a : ℕ) (t : zB) :
    onesWord2 a +> t = (1 : Fin 2) >> (1 : Fin 2) >> prependOnes a t := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [onesWord2, ListBlank.append_cons]
    change (1 : Fin 2) >> (onesWord2 a +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> prependOnes a t
    rw [ih]

theorem lBlockAux_append (z a : ℕ) (t : zB) :
    lBlockAux z a +> t = prependZeros (z + 1) ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes a t) := by
  induction z with
  | zero =>
    simp only [lBlockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord2 a +> t) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> prependOnes a t
    rw [onesWord2_append]
  | succ z ih =>
    simp only [lBlockAux, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem lBlockWord_append (p : ℕ × ℕ) (Ls : List (ℕ × ℕ)) :
    lBlockWord p +> encLs Ls = encLs (p :: Ls) := by
  rcases p with ⟨z, a⟩
  exact lBlockAux_append z a (encLs Ls)

theorem zWord_append (z : ℕ) (t : zB) :
    zWord z +> t = prependZeros z ((1 : Fin 2) >> t) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [zWord, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List (ℕ × ℕ), evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = encLs Ls
  | [] => by simp [encLs, evalSegmentedHalf, evalSegRegion]
  | p :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, lBlockWord_append]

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
    evalSegmentedHalf (segsL s) = prependOnes s.2.1 (encLs s.2.2.1) := by
  rcases s with ⟨_, k, Ls, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ k) +> evalSegmentedHalf [.finWord (Ls.map lBlockWord)] = _
  rw [evalSegmentedHalf_lWord, ones_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encZs s.2.2.2 := by
  rcases s with ⟨_, _, _, Zs⟩
  exact evalSegmentedHalf_zWord Zs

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
  | succ _ ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] 0 _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_encLs :
    ∀ Ls : List (ℕ × ℕ), WordRunStack.NoFactor [0, 1, 0] (encLs Ls)
  | [] => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | (z, a) :: rest => by
    have ih := noFactor_010_encLs rest
    have h11 := noFactor_010_prependOnes (a + 2) (encLs rest) ih
    simp only [prependOnes] at h11
    exact noFactor_010_prependZeros_11 z (prependOnes a (encLs rest)) h11

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 1, 0]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_010_prependOnes s.2.1 _ (noFactor_010_encLs s.2.2.1))

theorem noFactor_0011_prependZeros_10 (d : ℕ) (v : zB)
    (hv0 : v.nth 0 = 0)
    (h1v : WordRunStack.NoFactor [0, 0, 1, 1] ((1 : Fin 2) >> v)) :
    WordRunStack.NoFactor [0, 0, 1, 1] (prependZeros (d + 2) ((1 : Fin 2) >> v)) := by
  have h01v : WordRunStack.NoFactor [0, 0, 1, 1] ((0 : Fin 2) >> (1 : Fin 2) >> v) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1] 0 _ h1v 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  induction d with
  | zero =>
    simp only [prependZeros]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1] 0 _ h01v 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, hv0]
        decide)
  | succ _ ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1] 0 _ ih 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem validZs_tail : ∀ Zs : List ℕ, ValidZs Zs → ValidZs Zs.tail
  | [], _ => trivial
  | z :: rest, hv => by
    rcases z with _ | _ | _
    · exact hv
    · exact hv
    · rcases rest with _ | ⟨_ | _, _⟩
      · trivial
      · cases hv
      · exact hv

theorem noFactor_0011_encZs :
    ∀ Zs : List ℕ, ValidZs Zs → WordRunStack.NoFactor [0, 0, 1, 1] (encZs Zs)
  | [], _ => WordRunStack.noFactor_default [0, 0, 1, 1] 2 (by decide) (by decide)
  | z :: rest, hv => by
    have hrest : ValidZs rest := validZs_tail (z :: rest) hv
    have ih := noFactor_0011_encZs rest hrest
    have h1 : WordRunStack.NoFactor [0, 0, 1, 1] ((1 : Fin 2) >> encZs rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1] 1 _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    rcases z with _ | _ | d
    · exact h1
    · simp only [encZs, prependZeros]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    · have hv0 : (encZs rest).nth 0 = 0 := by
        rcases rest with _ | ⟨_ | y, rest2⟩
        · simp [encZs]
        · cases hv
        · simp [encZs, prependZeros, WordRunStack.nth_cons_zero]
      exact noFactor_0011_prependZeros_10 d (encZs rest) hv0 h1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1, 1]
    (fun s hv => by
      rcases s with ⟨m, _, _, Zs⟩
      have hZ : ValidZs Zs := by
        cases m with
        | mA => exact hv.2
        | mF => exact hv.1
      rw [evalSegmentedHalf_segsR]
      exact noFactor_0011_encZs Zs hZ)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := encZs s.2.2.2
  match s.1 with
  | .mA => Lb {{(0 : Fin 6)}}> Rb
  | .mF => Lb <{{(5 : Fin 6)}} Rb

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
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Zs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mF =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Zs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mA, 1, [], [0, 1])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨by decide, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependOnes, encLs, encZs, prependZeros]
  execute

/-- Intermediate invariant on `(k, Ls)` during the rightward `D` sweep (`k ≠ 1` and non-empty if `k = 0`). -/
def ValidLD (k : ℕ) (Ls : List (ℕ × ℕ)) : Prop :=
  (k = 0 ∧ Ls ≠ []) ∨ 2 ≤ k

/-- Pushes `0 :: 0` onto a valid `(k, Ls)` left half-tape representation. -/
def push00 : ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | k2 + 2, Ls => (0, (1, k2) :: Ls)
  | _, (z, a) :: Ls' => (0, (z + 2, a) :: Ls')
  | _, [] => (0, [])

theorem push00_spec (k : ℕ) (Ls : List (ℕ × ℕ)) (hL : ValidLD k Ls) :
    ValidLD (push00 k Ls).1 (push00 k Ls).2 ∧
    ((0 : Fin 2) >> (0 : Fin 2) >> prependOnes k (encLs Ls)) =
      prependOnes (push00 k Ls).1 (encLs (push00 k Ls).2) := by
  rcases k with _ | _ | k2
  · rcases hL with ⟨_, hne⟩ | hge
    · cases Ls with
      | nil => exact absurd rfl hne
      | cons p Ls' =>
        rcases p with ⟨z, a⟩
        exact ⟨Or.inl ⟨rfl, by simp [push00]⟩, rfl⟩
    · omega
  · rcases hL with ⟨h0, _⟩ | hge <;> omega
  · exact ⟨Or.inl ⟨rfl, by simp [push00]⟩, rfl⟩

/-- Intermediate rightward state-`D` (`q = 3`) configuration with optional leading `1` (`p`). -/
def cfgD (p : Bool) (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes k (encLs Ls)
  match p with
  | false => Lb {{(3 : Fin 6)}}> (encZs Zs)
  | true => Lb {{(3 : Fin 6)}}> ((1 : Fin 2) >> encZs Zs)

/-- Intermediate leftward state-`E` (`q = 4`) configuration at turnaround `1 :: Zt`. -/
def cfgE (k : ℕ) (Ls : List (ℕ × ℕ)) (Zt : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (prependOnes k (encLs Ls)) <{{(4 : Fin 6)}} (encZs (1 :: Zt))

/-- Structural full-list output `(k_E, Ls_E, Zt)` of the rightward `D` sweep across `Zs : List ℕ`. -/
def sweepDOut : List ℕ → Bool → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ) × List ℕ
  | [], false, k, Ls => (k + 2, Ls, [])
  | [], true, k, Ls => (k, Ls, [])
  | 0 :: Zs', false, k, Ls => sweepDOut Zs' true k Ls
  | 0 :: Zs', true, k, Ls =>
    let q := push00 k Ls
    sweepDOut Zs' false q.1 q.2
  | 1 :: Zs', false, k, Ls => sweepDOut Zs' false (k + 2) Ls
  | 2 :: Zs', false, k, Ls => sweepDOut Zs' false 0 ((0, k) :: Ls)
  | 3 :: Zs', false, k, Ls => sweepDOut Zs' false 0 ((1, k) :: Ls)
  | (d + 4) :: Zs', false, k, Ls => (k + 2, Ls, d :: Zs')
  | (d + 1) :: Zs', true, k, Ls => (k, Ls, d :: Zs')

theorem validZs_pred_cons (d : ℕ) (Zs' : List ℕ) (hv : ValidZs ((d + 1) :: Zs')) :
    ValidZs (d :: Zs') := by
  rcases Zs' with _ | ⟨_ | y, rest⟩
  · rcases d with _ | _ | _ <;> trivial
  · rcases d with _ | d1
    · exact hv
    · cases hv
  · have hrest : ValidZs ((y + 1) :: rest) := validZs_tail ((d + 1) :: (y + 1) :: rest) hv
    rcases d with _ | _ | _ <;> exact hrest

theorem step_D_nil_false (k : ℕ) (Ls : List (ℕ × ℕ)) :
    (cfgD false k Ls []) [target_tm]⊢⁺ cfgE (k + 2) Ls [] := by
  dsimp only [cfgD, cfgE, prependOnes, encZs, prependZeros]
  execute

theorem step_D_nil_true (k : ℕ) (Ls : List (ℕ × ℕ)) :
    (cfgD true k Ls []) [target_tm]⊢⁺ cfgE k Ls [] := by
  dsimp only [cfgD, cfgE, encZs, prependZeros]
  execute

theorem step_D_11_step (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) (hL : ValidLD k Ls) :
    (cfgD true k Ls (0 :: Zs')) [target_tm]⊢⁺ cfgD false (push00 k Ls).1 (push00 k Ls).2 Zs' := by
  rcases push00_spec k Ls hL with ⟨_, heq⟩
  dsimp only [cfgD, encZs, prependZeros]
  rw [← heq]
  execute

theorem step_D_01_step (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) :
    (cfgD false k Ls (1 :: Zs')) [target_tm]⊢⁺ cfgD false (k + 2) Ls Zs' := by
  dsimp only [cfgD, prependOnes, encZs, prependZeros]
  execute

theorem step_D_001_step (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) :
    (cfgD false k Ls (2 :: Zs')) [target_tm]⊢⁺ cfgD false 0 ((0, k) :: Ls) Zs' := by
  dsimp only [cfgD, prependOnes, encLs, encZs, prependZeros]
  execute

theorem step_D_0001_step (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) :
    (cfgD false k Ls (3 :: Zs')) [target_tm]⊢⁺ cfgD false 0 ((1, k) :: Ls) Zs' := by
  dsimp only [cfgD, prependOnes, encLs, encZs, prependZeros]
  execute

theorem step_D_ge4_false (d k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) :
    (cfgD false k Ls ((d + 4) :: Zs')) [target_tm]⊢⁺ cfgE (k + 2) Ls (d :: Zs') := by
  dsimp only [cfgD, cfgE, prependOnes, encZs, prependZeros]
  execute

theorem step_D_ge1_true (d k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) :
    (cfgD true k Ls ((d + 1) :: Zs')) [target_tm]⊢⁺ cfgE k Ls (d :: Zs') := by
  dsimp only [cfgD, cfgE, encZs, prependZeros]
  execute

/-- Full-list `List ℕ` inductive sweep in state `D` from `cfgD` to turnaround `cfgE`. -/
theorem reach_sweepD_to_E (Zs : List ℕ) (p : Bool) (k : ℕ) (Ls : List (ℕ × ℕ))
    (hL : ValidLD k Ls) (hZ : ValidZs Zs) :
    ValidLD (sweepDOut Zs p k Ls).1 (sweepDOut Zs p k Ls).2.1 ∧
    ValidZs (1 :: (sweepDOut Zs p k Ls).2.2) ∧
    ((cfgD p k Ls Zs) [target_tm]⊢⁺
      cfgE (sweepDOut Zs p k Ls).1 (sweepDOut Zs p k Ls).2.1 (sweepDOut Zs p k Ls).2.2) := by
  induction Zs generalizing p k Ls with
  | nil =>
    cases p with
    | false =>
      dsimp only [sweepDOut]
      exact ⟨Or.inr (by omega), trivial, step_D_nil_false k Ls⟩
    | true =>
      dsimp only [sweepDOut]
      exact ⟨hL, trivial, step_D_nil_true k Ls⟩
  | cons z Zs' ih =>
    cases p with
    | false =>
      rcases z with _ | _ | _ | _ | d
      · -- z = 0
        have hZ' : ValidZs Zs' := validZs_tail (0 :: Zs') hZ
        simpa only [sweepDOut, cfgD, encZs, prependZeros] using ih true k Ls hL hZ'
      · -- z = 1
        have hZ' : ValidZs Zs' := validZs_tail (1 :: Zs') hZ
        rcases ih false (k + 2) Ls (Or.inr (by omega)) hZ' with ⟨hL2, hZ2, hr2⟩
        exact ⟨hL2, hZ2, stepPlus_trans (step_D_01_step k Ls Zs') hr2⟩
      · -- z = 2
        have hZ' : ValidZs Zs' := validZs_tail (2 :: Zs') hZ
        rcases ih false 0 ((0, k) :: Ls) (Or.inl ⟨rfl, by simp⟩) hZ' with ⟨hL2, hZ2, hr2⟩
        exact ⟨hL2, hZ2, stepPlus_trans (step_D_001_step k Ls Zs') hr2⟩
      · -- z = 3
        have hZ' : ValidZs Zs' := validZs_tail (3 :: Zs') hZ
        rcases ih false 0 ((1, k) :: Ls) (Or.inl ⟨rfl, by simp⟩) hZ' with ⟨hL2, hZ2, hr2⟩
        exact ⟨hL2, hZ2, stepPlus_trans (step_D_0001_step k Ls Zs') hr2⟩
      · -- z = d + 4
        dsimp only [sweepDOut]
        have hZd : ValidZs (1 :: d :: Zs') :=
          validZs_pred_cons d Zs'
            (validZs_pred_cons (d + 1) Zs'
              (validZs_pred_cons (d + 2) Zs'
                (validZs_pred_cons (d + 3) Zs' hZ)))
        exact ⟨Or.inr (by omega), hZd, step_D_ge4_false d k Ls Zs'⟩
    | true =>
      rcases z with _ | d
      · -- z = 0
        have hZ' : ValidZs Zs' := validZs_tail (0 :: Zs') hZ
        rcases push00_spec k Ls hL with ⟨hLp, _⟩
        rcases ih false (push00 k Ls).1 (push00 k Ls).2 hLp hZ' with ⟨hL2, hZ2, hr2⟩
        exact ⟨hL2, hZ2, stepPlus_trans (step_D_11_step k Ls Zs' hL) hr2⟩
      · -- z = d + 1
        simp only [sweepDOut]
        have hZd : ValidZs (1 :: d :: Zs') := validZs_pred_cons d Zs' hZ
        exact ⟨hL, hZd, step_D_ge1_true d k Ls Zs'⟩

/-- Computes `(k_E, Ls_E, Zt)` reached at `cfgE` starting from `(.mA, k1 + 1, Ls, Zs)`. -/
def stepAToEOut (k1 : ℕ) (Ls : List (ℕ × ℕ)) : List ℕ → ℕ × List (ℕ × ℕ) × List ℕ
  | [] => sweepDOut [] true (k1 + 2) Ls
  | 0 :: Zs' => sweepDOut Zs' false (k1 + 2) Ls
  | 1 :: Zs' => sweepDOut Zs' false 0 ((0, k1) :: Ls)
  | (d + 2) :: Zs' => sweepDOut (d :: Zs') true (k1 + 2) Ls

theorem reach_A_to_E (k1 : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (hZ : ValidZs Zs) :
    ValidLD (stepAToEOut k1 Ls Zs).1 (stepAToEOut k1 Ls Zs).2.1 ∧
    ValidZs (1 :: (stepAToEOut k1 Ls Zs).2.2) ∧
    ((evalCfg (.mA, k1 + 1, Ls, Zs)) [target_tm]⊢⁺
      cfgE (stepAToEOut k1 Ls Zs).1 (stepAToEOut k1 Ls Zs).2.1 (stepAToEOut k1 Ls Zs).2.2) := by
  rcases Zs with _ | ⟨_ | _ | d, Zs'⟩
  · -- Zs = []
    have h1 : (evalCfg (.mA, k1 + 1, Ls, [])) [target_tm]⊢⁺ cfgD true (k1 + 2) Ls [] := by
      dsimp only [evalCfg, cfgD, prependOnes, encZs]
      execute
    rcases reach_sweepD_to_E [] true (k1 + 2) Ls (Or.inr (by omega)) trivial with ⟨hL2, hZ2, h2⟩
    exact ⟨hL2, hZ2, stepPlus_trans h1 h2⟩
  · -- Zs = 0 :: Zs'
    have h1 : (evalCfg (.mA, k1 + 1, Ls, 0 :: Zs')) [target_tm]⊢⁺ cfgD false (k1 + 2) Ls Zs' := by
      dsimp only [evalCfg, cfgD, prependOnes, encZs, prependZeros]
      execute
    rcases reach_sweepD_to_E Zs' false (k1 + 2) Ls (Or.inr (by omega)) (validZs_tail (0 :: Zs') hZ) with ⟨hL2, hZ2, h2⟩
    exact ⟨hL2, hZ2, stepPlus_trans h1 h2⟩
  · -- Zs = 1 :: Zs'
    have h1 : (evalCfg (.mA, k1 + 1, Ls, 1 :: Zs')) [target_tm]⊢⁺ cfgD false 0 ((0, k1) :: Ls) Zs' := by
      dsimp only [evalCfg, cfgD, prependOnes, encLs, encZs, prependZeros]
      execute
    rcases reach_sweepD_to_E Zs' false 0 ((0, k1) :: Ls) (Or.inl ⟨rfl, by simp⟩) (validZs_tail (1 :: Zs') hZ) with ⟨hL2, hZ2, h2⟩
    exact ⟨hL2, hZ2, stepPlus_trans h1 h2⟩
  · -- Zs = (d + 2) :: Zs'
    have h1 : (evalCfg (.mA, k1 + 1, Ls, (d + 2) :: Zs')) [target_tm]⊢⁺ cfgD true (k1 + 2) Ls (d :: Zs') := by
      dsimp only [evalCfg, cfgD, prependOnes, encZs, prependZeros]
      execute
    have hZd : ValidZs (d :: Zs') := validZs_pred_cons d Zs' (validZs_pred_cons (d + 1) Zs' hZ)
    rcases reach_sweepD_to_E (d :: Zs') true (k1 + 2) Ls (Or.inr (by omega)) hZd with ⟨hL2, hZ2, h2⟩
    exact ⟨hL2, hZ2, stepPlus_trans h1 h2⟩

/-- Macro-transition from `.mA` (`none` when `cfgE` halts at `k_E = 0`). -/
def stepA : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | 0, _, _ => none
  | k1 + 1, Ls, Zs =>
    let out := stepAToEOut k1 Ls Zs
    match out.1 with
    | 0 => none
    | kF + 1 => some (.mF, kF, out.2.1, 0 :: 1 :: out.2.2)

theorem step_A_sound (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mA, k, Ls, Zs)) (h : stepA k Ls Zs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mA, k, Ls, Zs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hk, hZ⟩
  rcases k with _ | k1
  · omega
  · rcases reach_A_to_E k1 Ls Zs hZ with ⟨_, hZ2, hrE⟩
    dsimp only [stepA] at h
    cases hkE : (stepAToEOut k1 Ls Zs).1 with
    | zero =>
      rw [hkE] at h
      cases h
    | succ kF =>
      rw [hkE, Option.some.injEq] at h
      subst h
      rw [hkE] at hrE
      have hEF : (cfgE (kF + 1) (stepAToEOut k1 Ls Zs).2.1 (stepAToEOut k1 Ls Zs).2.2) [target_tm]⊢⁺
          evalCfg (.mF, kF, (stepAToEOut k1 Ls Zs).2.1, 0 :: 1 :: (stepAToEOut k1 Ls Zs).2.2) := by
        dsimp only [cfgE, evalCfg, prependOnes, encZs, prependZeros]
        execute
      exact ⟨⟨hZ2, ⟨(stepAToEOut k1 Ls Zs).2.2, rfl⟩⟩, stepPlus_trans hrE hEF⟩

theorem step_A_halts (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ)
    (hv : ValidSeg (.mA, k, Ls, Zs)) (h : stepA k Ls Zs = none) :
    ∃ cfg', ((evalCfg (.mA, k, Ls, Zs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hk, hZ⟩
  rcases k with _ | k1
  · omega
  · rcases reach_A_to_E k1 Ls Zs hZ with ⟨_, _, hrE⟩
    dsimp only [stepA] at h
    cases hkE : (stepAToEOut k1 Ls Zs).1 with
    | zero =>
      rw [hkE] at hrE
      refine ⟨cfgE 0 (stepAToEOut k1 Ls Zs).2.1 (stepAToEOut k1 Ls Zs).2.2, hrE, ?_⟩
      cases hLs : (stepAToEOut k1 Ls Zs).2.1 with
      | nil => simp [cfgE, prependOnes, encLs, step, target_tm]
      | cons p rest =>
        rcases p with ⟨z, a⟩
        simp [cfgE, prependOnes, encLs, prependZeros, step, target_tm]
    | succ kF =>
      rw [hkE] at h
      cases h

/-- Pops the leading `0` of `encLs Ls` when `F` turns around into `.mA`. -/
def popLs : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (1, [])
  | (0, a) :: Ls' => (a + 3, Ls')
  | (z + 1, a) :: Ls' => (1, (z, a) :: Ls')

theorem popLs_pos (Ls : List (ℕ × ℕ)) : 1 ≤ (popLs Ls).1 := by
  rcases Ls with _ | ⟨⟨_ | z, a⟩, Ls'⟩ <;> (dsimp [popLs]; omega)

theorem step_F_turn (Ls : List (ℕ × ℕ)) (z : ℕ) (Zs' : List ℕ) :
    ((encLs Ls) <{{(5 : Fin 6)}} (encZs (z :: Zs'))) [target_tm]⊢⁺
      evalCfg (.mA, (popLs Ls).1, (popLs Ls).2, z :: Zs') := by
  rcases Ls with _ | ⟨⟨_ | zL, a⟩, Ls'⟩
  · dsimp only [popLs, evalCfg, prependOnes, encLs]
    execute
  · dsimp only [popLs, evalCfg, prependOnes, encLs, prependZeros]
    execute
  · dsimp only [popLs, evalCfg, prependOnes, encLs, prependZeros]
    execute

theorem step_F_one (k : ℕ) (Ls : List (ℕ × ℕ)) (z : ℕ) (Zs' : List ℕ) :
    ((prependOnes (k + 1) (encLs Ls)) <{{(5 : Fin 6)}} (encZs (z :: Zs'))) [target_tm]⊢⁺
      ((prependOnes k (encLs Ls)) <{{(5 : Fin 6)}} (encZs ((z + 1) :: Zs'))) := by
  dsimp only [prependOnes, encZs, prependZeros]
  execute

theorem reach_F_sweep (k : ℕ) (Ls : List (ℕ × ℕ)) (z : ℕ) (Zs' : List ℕ) :
    ((prependOnes k (encLs Ls)) <{{(5 : Fin 6)}} (encZs (z :: Zs'))) [target_tm]⊢⁺
      evalCfg (.mA, (popLs Ls).1, (popLs Ls).2, (z + k) :: Zs') := by
  induction k generalizing z with
  | zero =>
    simpa only [prependOnes, Nat.add_zero] using step_F_turn Ls z Zs'
  | succ k ih =>
    have h1 := step_F_one k Ls z Zs'
    have h2 := ih (z + 1)
    have heq : z + 1 + k = z + (k + 1) := by omega
    rw [heq] at h2
    exact stepPlus_trans h1 h2

/-- Macro-transition from `.mF`. -/
def stepF (k : ℕ) (Ls : List (ℕ × ℕ)) : List ℕ → Option SegState
  | z :: Zs' => some (.mA, (popLs Ls).1, (popLs Ls).2, (z + k) :: Zs')
  | [] => none

theorem step_F_sound (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (s' : SegState)
    (hv : ValidSeg (.mF, k, Ls, Zs)) (h : stepF k Ls Zs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mF, k, Ls, Zs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hZ, Zt, rfl⟩
  simp only [stepF, Nat.zero_add, Option.some.injEq] at h
  subst h
  have hZ' : ValidZs (k :: 1 :: Zt) := by
    have h1Zt : ValidZs (1 :: Zt) := hZ
    rcases k with _ | _ | _ <;> exact h1Zt
  exact ⟨⟨popLs_pos Ls, hZ'⟩, by simpa only [evalCfg, Nat.zero_add] using reach_F_sweep k Ls 0 (1 :: Zt)⟩

theorem step_F_halts (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ)
    (hv : ValidSeg (.mF, k, Ls, Zs)) (h : stepF k Ls Zs = none) :
    ∃ cfg', ((evalCfg (.mF, k, Ls, Zs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, Zt, rfl⟩
  simp [stepF] at h

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mA => stepA s.2.1 s.2.2.1 s.2.2.2
  | .mF => stepF s.2.1 s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Zs⟩
  cases m with
  | mA => exact step_A_sound k Ls Zs s' hv h
  | mF => exact step_F_sound k Ls Zs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, k, Ls, Zs⟩
    cases m with
    | mA =>
      rcases step_A_halts k Ls Zs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mF =>
      rcases step_F_halts k Ls Zs hv hsm with ⟨cfg', hp, hn⟩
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
    ⟨[.mA, .mF], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RD_1LC0RD_0LE1RD_1RA0RB_HHH1LF_1RA0LF
