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
# Busy Beaver Machine `1RB3LA3LB0RB0LA_2LA4RB1LB1RA---` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB3LA3LB0RB0LA_2LA4RB1LB1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3LA3LB0RB0LA_2LA4RB1LB1RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB3LA3LB0RB0LA_2LA4RB1LB1RA---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 0, 3 => some (some 1, Stmt.write 0 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 4 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 1 Dir.left)
  | 1, 3 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#23 (1RB3LA3LB0RB0LA_2LA4RB1LB1RA---,
  m_1rb3la3lb0rb0la_2la4rb1lb1rahhh)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{0, 1, 4}` (`2` and `3` never appear on `L`). -/
inductive LTok where
  | s0
  | s1
  | s4
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{0, 1, 2, 3}` (`4` never appears on `R`). -/
inductive RTok where
  | s0
  | s1
  | s2
  | s3
deriving DecidableEq, Repr

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, zDh5]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      ListBlank.cons_zero_default, zDh5, zDt5])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

def lTokSym : LTok → Fin 5
  | .s0 => 0
  | .s1 => 1
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3

def lTokWord (t : LTok) : List (Fin 5) := [lTokSym t]

def rTokWord (t : RTok) : List (Fin 5) := [rTokSym t]

def prependThrees : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (3 : Fin 5) >> prependThrees k t

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokSym t >> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokSym t >> encR ts

def pushThreesR : ℕ → List RTok → List RTok
  | 0, R => R
  | k + 1, R => .s3 :: pushThreesR k R

theorem encR_pushThreesR : ∀ (k : ℕ) (R : List RTok),
    encR (pushThreesR k R) = prependThrees k (encR R)
  | 0, _ => rfl
  | k + 1, R => congrArg ((3 : Fin 5) >> ·) (encR_pushThreesR k R)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Structural validity predicate excluding immediate halting `(lB, _, .s4 :: _, _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ lTail : List LTok, ¬ (s.1 = .lB ∧ s.2.2.1 = .s4 :: lTail)

/-- Left half-tape `{0, 1, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.1.map lTokWord)]

/-- Two-region right half-tape: leading `3^k` register `.reg [3] k` + `{0, 1, 2, 3}` `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [3] s.2.1, .finWord (s.2.2.2.map rTokWord)]

theorem threes_pow_append (n : ℕ) (t : zB) :
    (([3] : List (Fin 5)) ^ n) +> t = prependThrees n t := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg ((3 : Fin 5) >> ·) ih

theorem evalSegmentedHalf_lTok :
    ∀ L : List LTok, evalSegmentedHalf [.finWord (L.map lTokWord)] = encL L
  | [] => by simp [encL, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_lTok rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion, lTokWord]
    simp only [evalSegmentedHalf] at ih
    rw [WordRunStack.append_assoc_blank, ih]
    rfl

theorem evalSegmentedHalf_rTok :
    ∀ R : List RTok, evalSegmentedHalf [.finWord (R.map rTokWord)] = encR R
  | [] => by simp [encR, evalSegmentedHalf, evalSegRegion]
  | t :: rest => by
    have ih := evalSegmentedHalf_rTok rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion, rTokWord]
    simp only [evalSegmentedHalf] at ih
    rw [WordRunStack.append_assoc_blank, ih]
    rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.2.1 := by
  rcases s with ⟨_, _, L, _⟩
  exact evalSegmentedHalf_lTok L

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependThrees s.2.1 (encR s.2.2.2) := by
  rcases s with ⟨_, k, _, R⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([3] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (R.map rTokWord)] = _
  rw [evalSegmentedHalf_rTok, threes_pow_append]

theorem noFactor_2_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([2] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [2] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_2_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [2] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [2]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_2_encL s.2.2.1)

theorem noFactor_4_prependThrees (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([4] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([4] : List (Fin 5)) (prependThrees k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [4] 3 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_4_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([4] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [4] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_4_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [4] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [4]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_4_prependThrees s.2.1 _ (noFactor_4_encR s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := encL s.2.2.1
  let Rb := prependThrees s.2.1 (encR s.2.2.2)
  match s.1 with
  | .lA => Lb <{{(0 : Fin 2)}} Rb
  | .lB => Lb <{{(1 : Fin 2)}} Rb
  | .rA => Lb {{(0 : Fin 2)}}> Rb
  | .rB => Lb {{(1 : Fin 2)}}> Rb

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 2) (vL vR : HalfTapeView (Fin 5)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 5),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | lA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | lB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | rA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | rB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := by
  rintro lTail ⟨h, _⟩
  cases h

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependThrees, encL, encR, lTokSym]
  execute

/-- Full-list leftward `A`-sweep over `{1, 4}^*` prefixes of `L` down to the `0` turnaround. -/
def sweepLA : ℕ → List LTok → List RTok → SegState
  | k, [], R => (.rB, k, [.s1], R)
  | k, .s0 :: ls, R => (.rB, k, .s1 :: ls, R)
  | k, .s1 :: ls, R => sweepLA (k + 1) ls R
  | k, .s4 :: ls, R => sweepLA 0 ls (.s0 :: pushThreesR k R)

theorem valid_sweepLA : ∀ (L : List LTok) (k : ℕ) (R : List RTok),
    ValidSeg (sweepLA k L R) := by
  intro L
  induction L with
  | nil =>
    intro k R lTail ⟨h, _⟩
    cases h
  | cons t ls ih =>
    intro k R
    cases t with
    | s0 =>
      rintro lTail ⟨h, _⟩
      cases h
    | s1 => exact ih (k + 1) R
    | s4 => exact ih 0 (.s0 :: pushThreesR k R)

theorem reach_sweepLA (L : List LTok) : ∀ (k : ℕ) (R : List RTok),
    (evalCfg (.lA, k, L, R)) [target_tm]⊢⁺ evalCfg (sweepLA k L R) := by
  induction L with
  | nil =>
    intro k R
    dsimp only [sweepLA, evalCfg, encL, lTokSym]
    execute
  | cons t ls ih =>
    intro k R
    cases t with
    | s0 =>
      dsimp only [sweepLA, evalCfg, encL, lTokSym]
      execute
    | s1 =>
      have h1 : (evalCfg (.lA, k, .s1 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lA, k + 1, ls, R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym]
        execute
      exact stepPlus_trans h1 (ih (k + 1) R)
    | s4 =>
      have h1 : (evalCfg (.lA, k, .s4 :: ls, R)) [target_tm]⊢⁺
          evalCfg (.lA, 0, ls, .s0 :: pushThreesR k R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        rw [encR_pushThreesR]
        execute
      exact stepPlus_trans h1 (ih 0 (.s0 :: pushThreesR k R))

def notHeadS4 : List LTok → Bool
  | .s4 :: _ => false
  | _ => true

theorem valid_lB_of_notHeadS4 (k : ℕ) (L : List LTok) (R : List RTok)
    (h : notHeadS4 L = true) : ValidSeg (.lB, k, L, R) := by
  rintro lTail ⟨_, hl⟩
  dsimp only at hl
  subst hl
  simp [notHeadS4] at h

def stepMacro : SegState → Option SegState
  | (.lA, k, L, R) => some (sweepLA k L R)
  | (.lB, k, [], R) => some (.lA, 0, [], .s2 :: pushThreesR k R)
  | (.lB, k, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: pushThreesR k R)
  | (.lB, k, .s1 :: ls, R) => some (.rB, k, .s4 :: ls, R)
  | (.lB, _, .s4 :: _, _) => none
  | (.rA, k + 1, L, R) => some (.rB, k, .s0 :: L, R)
  | (.rA, 0, L, []) => some (.rB, 0, .s1 :: L, [])
  | (.rA, 0, L, .s0 :: rs) => some (.rB, 0, .s1 :: L, rs)
  | (.rA, 0, L, .s1 :: rs) => some (.lA, 1, L, rs)
  | (.rA, 0, L, .s2 :: rs) =>
      if notHeadS4 L then some (.lB, 1, L, rs) else none
  | (.rA, 0, L, .s3 :: rs) => some (.rB, 0, .s0 :: L, rs)
  | (.rB, k + 1, L, R) => some (.rA, k, .s1 :: L, R)
  | (.rB, 0, L, []) => some (.lA, 0, L, [.s2])
  | (.rB, 0, L, .s0 :: rs) => some (.lA, 0, L, .s2 :: rs)
  | (.rB, 0, L, .s1 :: rs) => some (.rB, 0, .s4 :: L, rs)
  | (.rB, 0, L, .s2 :: rs) =>
      if notHeadS4 L then some (.lB, 0, L, .s1 :: rs) else none
  | (.rB, 0, L, .s3 :: rs) => some (.rA, 0, .s1 :: L, rs)

theorem valid_non_lB {m : SegMode} (hm : m ≠ .lB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro lTail ⟨h, _⟩
  exact hm h

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepLA L k R, reach_sweepLA L k R⟩
  | lB =>
    cases L with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, encR, rTokSym]
      rw [encR_pushThreesR]
      execute
    | cons t ls =>
      cases t with
      | s0 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        rw [encR_pushThreesR]
        execute
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encL, lTokSym]
        execute
      | s4 =>
        exfalso
        exact hv ls ⟨rfl, rfl⟩
  | rA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, lTokSym]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR]
        execute
      | cons r rs =>
        cases r with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro] at h
          cases hL : notHeadS4 L
          · rw [hL] at h; simp at h
          · rw [hL] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_lB_of_notHeadS4 1 L rs hL, ?_⟩
            dsimp only [evalCfg, prependThrees, encR, rTokSym]
            execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
  | rB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, lTokSym]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encR, rTokSym]
        execute
      | cons r rs =>
        cases r with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encR, rTokSym]
          execute
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro] at h
          cases hL : notHeadS4 L
          · rw [hL] at h; simp at h
          · rw [hL] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_lB_of_notHeadS4 0 L (.s1 :: rs) hL, ?_⟩
            dsimp only [evalCfg, prependThrees, encR, rTokSym]
            execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA => simp [stepMacro] at h
  | lB =>
    cases L with
    | nil => simp [stepMacro] at h
    | cons t ls =>
      cases t with
      | s0 => simp [stepMacro] at h
      | s1 => simp [stepMacro] at h
      | s4 => exact absurd ⟨rfl, rfl⟩ (hv ls)
  | rA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r with
        | s0 => simp [stepMacro] at h
        | s1 => simp [stepMacro] at h
        | s3 => simp [stepMacro] at h
        | s2 =>
          cases L with
          | nil => simp [stepMacro, notHeadS4] at h
          | cons t ls =>
            cases t with
            | s0 => simp [stepMacro, notHeadS4] at h
            | s1 => simp [stepMacro, notHeadS4] at h
            | s4 =>
              refine ⟨evalCfg (.lB, 1, .s4 :: ls, rs), ?_, by simp [step, evalCfg, encL, lTokSym,
                target_tm]⟩
              dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
              execute
  | rB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r with
        | s0 => simp [stepMacro] at h
        | s1 => simp [stepMacro] at h
        | s3 => simp [stepMacro] at h
        | s2 =>
          cases L with
          | nil => simp [stepMacro, notHeadS4] at h
          | cons t ls =>
            cases t with
            | s0 => simp [stepMacro, notHeadS4] at h
            | s1 => simp [stepMacro, notHeadS4] at h
            | s4 =>
              refine ⟨evalCfg (.lB, 0, .s4 :: ls, .s1 :: rs), ?_, by simp [step, evalCfg, encL,
                lTokSym, target_tm]⟩
              dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
              execute

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases step_none_halts s hv hsm with ⟨cfg', hp, hn⟩
    exact ⟨cfg', hp, Or.inr hn⟩

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState SegMode ValidSeg modeOf segsL segsR
    evalCfg
    ⟨[.lA, .lB, .rA, .rB], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB3LA3LB0RB0LA_2LA4RB1LB1RAHHH
