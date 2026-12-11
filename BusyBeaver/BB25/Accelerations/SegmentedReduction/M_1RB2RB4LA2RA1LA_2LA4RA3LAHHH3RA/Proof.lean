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
# Busy Beaver Machine `1RB2RB4LA2RA1LA_2LA4RA3LA---3RA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2RB4LA2RA1LA_2LA4RA3LA---3RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2RB4LA2RA1LA_2LA4RA3LAHHH3RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2RB4LA2RA1LA_2LA4RA3LA---3RA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 2 Dir.right)
  | 0, 2 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 2 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 4 Dir.right)
  | 1, 2 => some (some 0, Stmt.write 3 Dir.left)
  | 1, 3 => none
  | 1, 4 => some (some 0, Stmt.write 3 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Three reachable head/direction modes of `BB(2,5):#26 (1RB2RB4LA2RA1LA_2LA4RA3LA---3RA,
  m_1rb2rb4la2ra1la_2la4ra3lahhh3ra)` (`lB` is structurally absent). -/
inductive SegMode where
  | lA
  | rA
  | rB
deriving DecidableEq, Repr

/-- Non-blank left half-tape alphabet `{1, 2, 3, 4}` (`0` is never written to `L`, omitting factor
  `[0, 1]`). -/
inductive LTok where
  | s1
  | s2
  | s3
  | s4
deriving DecidableEq, Repr

/-- Non-blank right half-tape alphabet `{1, 2, 3, 4}` (`0` is never written to `R`, omitting factor
  `[0, 1]`). -/
inductive RTok where
  | s1
  | s2
  | s3
  | s4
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
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4

def lTokWord (t : LTok) : List (Fin 5) := [lTokSym t]

def rTokWord (t : RTok) : List (Fin 5) := [rTokSym t]

def prependFours : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (4 : Fin 5) >> prependFours k t

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokSym t >> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokSym t >> encR ts

def pushFoursR : ℕ → List RTok → List RTok
  | 0, R => R
  | k + 1, R => .s4 :: pushFoursR k R

theorem encR_pushFoursR : ∀ (k : ℕ) (R : List RTok),
    encR (pushFoursR k R) = prependFours k (encR R)
  | 0, _ => rfl
  | k + 1, R => congrArg ((4 : Fin 5) >> ·) (encR_pushFoursR k R)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Structural validity predicate excluding immediate halting `(rB, 0, _, .s3 :: _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ rTail : List RTok, ¬ (s.1 = .rB ∧ s.2.1 = 0 ∧ s.2.2.2 = .s3 :: rTail)

/-- Left half-tape `{1, 2, 3, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.1.map lTokWord)]

/-- Two-region right half-tape: leading `4^k` register `.reg [4] k` + `{1, 2, 3, 4}` `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [4] s.2.1, .finWord (s.2.2.2.map rTokWord)]

theorem fours_pow_append (n : ℕ) (t : zB) :
    (([4] : List (Fin 5)) ^ n) +> t = prependFours n t := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg ((4 : Fin 5) >> ·) ih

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
    evalSegmentedHalf (segsR s) = prependFours s.2.1 (encR s.2.2.2) := by
  rcases s with ⟨_, k, _, R⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([4] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (R.map rTokWord)] = _
  rw [evalSegmentedHalf_rTok, fours_pow_append]

theorem noFactor_01_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [0, 1] 1 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_01_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_01_encL s.2.2.1)

theorem noFactor_01_prependFours (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (prependFours k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1] 4 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_01_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [0, 1] 1 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_01_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 1] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_01_prependFours s.2.1 _ (noFactor_01_encR s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := encL s.2.2.1
  let Rb := prependFours s.2.1 (encR s.2.2.2)
  match s.1 with
  | .lA => Lb <{{(0 : Fin 2)}} Rb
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

def s₀ : SegState := (.lA, 0, [.s1], [.s2])

theorem valid_s₀ : ValidSeg s₀ := by
  rintro rTail ⟨h, _⟩
  cases h

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependFours, encL, encR, lTokSym, rTokSym]
  execute

def notHeadS3 : List RTok → Bool
  | .s3 :: _ => false
  | _ => true

def safeRB : ℕ → List RTok → Bool
  | 0, R => notHeadS3 R
  | _ + 1, _ => true

theorem valid_rB_of_safe (k : ℕ) (L : List LTok) (R : List RTok)
    (h : safeRB k R = true) : ValidSeg (.rB, k, L, R) := by
  rintro rTail ⟨_, hk, hr⟩
  dsimp only at hk hr
  subst hk hr
  simp [safeRB, notHeadS3] at h

theorem valid_non_rB {m : SegMode} (hm : m ≠ .rB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro rTail ⟨h, _⟩
  exact hm h

/-- Full-list leftward `A`-sweep over `{2, 4}^*` prefixes of `L`. -/
def sweepLA : ℕ → List LTok → List RTok → SegState
  | k, [], R => (.rB, k, [.s1], R)
  | k, .s1 :: ls, R => (.rB, k, .s2 :: ls, R)
  | k, .s2 :: ls, R => sweepLA (k + 1) ls R
  | k, .s3 :: ls, R => (.rA, k, .s2 :: ls, R)
  | k, .s4 :: ls, R => sweepLA 0 ls (.s1 :: pushFoursR k R)

theorem valid_sweepLA (L : List LTok) : ∀ (k : ℕ) (R : List RTok),
    safeRB k R = true → ValidSeg (sweepLA k L R) := by
  induction L with
  | nil =>
    intro k R hs
    exact valid_rB_of_safe k [.s1] R hs
  | cons t ls ih =>
    intro k R hs
    cases t with
    | s1 => exact valid_rB_of_safe k (.s2 :: ls) R hs
    | s2 => exact ih (k + 1) R rfl
    | s3 => exact valid_non_rB (by decide) k (.s2 :: ls) R
    | s4 => exact ih 0 (.s1 :: pushFoursR k R) rfl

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
    | s1 =>
      dsimp only [sweepLA, evalCfg, encL, lTokSym]
      execute
    | s2 =>
      have h1 : (evalCfg (.lA, k, .s2 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lA, k + 1, ls, R) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym]
        execute
      exact stepPlus_trans h1 (ih (k + 1) R)
    | s3 =>
      dsimp only [sweepLA, evalCfg, encL, lTokSym]
      execute
    | s4 =>
      have h1 : (evalCfg (.lA, k, .s4 :: ls, R)) [target_tm]⊢⁺
          evalCfg (.lA, 0, ls, .s1 :: pushFoursR k R) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        rw [encR_pushFoursR]
        execute
      exact stepPlus_trans h1 (ih 0 (.s1 :: pushFoursR k R))

def stepMacro : SegState → Option SegState
  | (.lA, k, L, R) =>
      if safeRB k R then some (sweepLA k L R)
      else match L with
        | [] => none
        | .s1 :: _ => none
        | .s2 :: ls => some (.lA, k + 1, ls, R)
        | .s3 :: ls => some (.rA, k, .s2 :: ls, R)
        | .s4 :: ls => some (.lA, 0, ls, .s1 :: pushFoursR k R)
  | (.rA, k + 1, L, R) => some (.lA, 0, L, .s1 :: pushFoursR k R)
  | (.rA, 0, L, []) => some (.rB, 0, .s1 :: L, [])
  | (.rA, 0, L, .s1 :: rs) =>
      if notHeadS3 rs then some (.rB, 0, .s2 :: L, rs) else none
  | (.rA, 0, L, .s2 :: rs) => some (.lA, 1, L, rs)
  | (.rA, 0, L, .s3 :: rs) => some (.rA, 0, .s2 :: L, rs)
  | (.rA, 0, L, .s4 :: rs) => some (.lA, 0, L, .s1 :: rs)
  | (.rB, k + 1, L, R) => some (.rA, k, .s3 :: L, R)
  | (.rB, 0, L, []) => some (.lA, 0, L, [.s2])
  | (.rB, 0, L, .s1 :: rs) => some (.rA, 0, .s4 :: L, rs)
  | (.rB, 0, L, .s2 :: rs) => some (.lA, 0, L, .s3 :: rs)
  | (.rB, 0, _, .s3 :: _) => none
  | (.rB, 0, L, .s4 :: rs) => some (.rA, 0, .s3 :: L, rs)

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA =>
    simp only [stepMacro] at h
    cases hs : safeRB k R
    · rw [hs] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases L with
      | nil => simp at h
      | cons t ls =>
        cases t with
        | s1 => simp at h
        | s2 =>
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s3 =>
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s4 =>
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          rw [encR_pushFoursR]
          execute
    · rw [hs] at h
      simp only [ite_true, Option.some.injEq] at h
      subst h
      exact ⟨valid_sweepLA L k R hs, reach_sweepLA L k R⟩
  | rA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encR, rTokSym]
      rw [encR_pushFoursR]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_rB_of_safe 0 (.s1 :: L) [] rfl, ?_⟩
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR]
        execute
      | cons r rs =>
        cases r with
        | s1 =>
          simp only [stepMacro] at h
          cases hrs : notHeadS3 rs
          · rw [hrs] at h; simp at h
          · rw [hrs] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_rB_of_safe 0 (.s2 :: L) rs hrs, ?_⟩
            dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
            execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encR, rTokSym]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encR, rTokSym]
          execute
  | rB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encL, lTokSym]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encR, rTokSym]
        execute
      | cons r rs =>
        cases r with
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encR, rTokSym]
          execute
        | s3 =>
          exfalso
          exact hv rs ⟨rfl, rfl, rfl⟩
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA =>
    simp only [stepMacro] at h
    cases hs : safeRB k R
    · rw [hs] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases k with
      | succ _ => simp [safeRB] at hs
      | zero =>
        cases R with
        | nil => simp [safeRB, notHeadS3] at hs
        | cons r rs =>
          cases r with
          | s1 | s2 | s4 => simp [safeRB, notHeadS3] at hs
          | s3 =>
            cases L with
            | nil =>
              refine ⟨evalCfg (.rB, 0, [.s1], .s3 :: rs), ?_, by simp [step, evalCfg, prependFours,
                encR, rTokSym, target_tm]⟩
              dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
              execute
            | cons t ls =>
              cases t with
              | s2 | s3 | s4 => simp at h
              | s1 =>
                refine ⟨evalCfg (.rB, 0, .s2 :: ls, .s3 :: rs), ?_, by simp [step, evalCfg,
                  prependFours, encR, rTokSym, target_tm]⟩
                dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
                execute
    · rw [hs] at h; simp at h
  | rA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r with
        | s2 | s3 | s4 => simp [stepMacro] at h
        | s1 =>
          cases rs with
          | nil => simp [stepMacro, notHeadS3] at h
          | cons r2 rs2 =>
            cases r2 with
            | s1 | s2 | s4 => simp [stepMacro, notHeadS3] at h
            | s3 =>
              refine ⟨evalCfg (.rB, 0, .s2 :: L, .s3 :: rs2), ?_, by simp [step, evalCfg,
                prependFours, encR, rTokSym, target_tm]⟩
              dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
              execute
  | rB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r with
        | s1 | s2 | s4 => simp [stepMacro] at h
        | s3 => exact absurd ⟨rfl, rfl, rfl⟩ (hv rs)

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
    ⟨[.lA, .rA, .rB], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB2RB4LA2RA1LA_2LA4RA3LAHHH3RA
