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
# Busy Beaver Machine `1RB2RA3LA---2LB_2LA4RA4RB0RB0LA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2RA3LA---2LB_2LA4RA4RB0RB0LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2RA3LAHHH2LB_2LA4RA4RB0RB0LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2RA3LA---2LB_2LA4RA4RB0RB0LA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 0, 2 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 3 => none
  | 0, 4 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 4 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 4 Dir.right)
  | 1, 3 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#19 (1RB2RA3LA---2LB_2LA4RA4RB0RB0LA,
  m_1rb2ra3lahhh2lb_2la4ra4rb0rb0la)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{0, 1, 2, 4}` (`3` never appears on `L`). -/
inductive LTok where
  | s0
  | s1
  | s2
  | s4
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{0, 2, 3}` (`1` and `4` never appear on `R`). -/
inductive RTok where
  | s0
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
  | .s2 => 2
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s0 => 0
  | .s2 => 2
  | .s3 => 3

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

def pushFoursL : ℕ → List LTok → List LTok
  | 0, L => L
  | k + 1, L => .s4 :: pushFoursL k L

theorem encL_pushFoursL : ∀ (k : ℕ) (L : List LTok),
    encL (pushFoursL k L) = prependFours k (encL L)
  | 0, _ => rfl
  | k + 1, L => congrArg ((4 : Fin 5) >> ·) (encL_pushFoursL k L)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Structural validity predicate excluding immediate halting `(rA, _, _, .s3 :: _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ rTail : List RTok, ¬ (s.1 = .rA ∧ s.2.2.2 = .s3 :: rTail)

/-- Two-region left half-tape: leading `4^k` register `.reg [4] k` + `{0, 1, 2, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [4] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{0, 2, 3}` `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.2.map rTokWord)]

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
    evalSegmentedHalf (segsL s) = prependFours s.2.1 (encL s.2.2.1) := by
  rcases s with ⟨_, k, L, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([4] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (L.map lTokWord)] = _
  rw [evalSegmentedHalf_lTok, fours_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rcases s with ⟨_, _, _, R⟩
  exact evalSegmentedHalf_rTok R

theorem noFactor_3_prependFours (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([3] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([3] : List (Fin 5)) (prependFours k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [3] 4 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_3_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([3] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [3] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_3_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [3] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [3]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_3_prependFours s.2.1 _ (noFactor_3_encL s.2.2.1))

theorem noFactor_1_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([1] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [1] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_1_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [1] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := prependFours s.2.1 (encL s.2.2.1)
  let Rb := encR s.2.2.2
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
  rintro rTail ⟨h, _⟩
  cases h

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependFours, encL, encR, lTokSym]
  execute

/-- Full-list rightward `B`-sweep over `{2, 3}^*` prefixes of `R` down to the `0` turnaround. -/
def sweepRB : ℕ → List LTok → List RTok → SegState
  | k, L, [] => (.lA, k, L, [.s2])
  | k, L, .s0 :: rs => (.lA, k, L, .s2 :: rs)
  | k, L, .s2 :: rs => sweepRB (k + 1) L rs
  | k, L, .s3 :: rs => sweepRB 0 (.s0 :: pushFoursL k L) rs

theorem valid_sweepRB : ∀ (R : List RTok) (k : ℕ) (L : List LTok),
    ValidSeg (sweepRB k L R) := by
  intro R
  induction R with
  | nil =>
    intro k L rTail ⟨h, _⟩
    cases h
  | cons r rs ih =>
    intro k L
    cases r with
    | s0 =>
      rintro rTail ⟨h, _⟩
      cases h
    | s2 => exact ih (k + 1) L
    | s3 => exact ih 0 (.s0 :: pushFoursL k L)

theorem reach_sweepRB (R : List RTok) : ∀ (k : ℕ) (L : List LTok),
    (evalCfg (.rB, k, L, R)) [target_tm]⊢⁺ evalCfg (sweepRB k L R) := by
  induction R with
  | nil =>
    intro k L
    dsimp only [sweepRB, evalCfg, encR, rTokSym]
    execute
  | cons r rs ih =>
    intro k L
    cases r with
    | s0 =>
      dsimp only [sweepRB, evalCfg, encR, rTokSym]
      execute
    | s2 =>
      have h1 : (evalCfg (.rB, k, L, .s2 :: rs)) [target_tm]⊢⁺ evalCfg (.rB, k + 1, L, rs) := by
        dsimp only [evalCfg, prependFours, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (k + 1) L)
    | s3 =>
      have h1 : (evalCfg (.rB, k, L, .s3 :: rs)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s0 :: pushFoursL k L, rs) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        rw [encL_pushFoursL]
        execute
      exact stepPlus_trans h1 (ih 0 (.s0 :: pushFoursL k L))

def notHeadS3 : List RTok → Bool
  | .s3 :: _ => false
  | _ => true

theorem valid_rA_of_notHeadS3 (k : ℕ) (L : List LTok) (R : List RTok)
    (h : notHeadS3 R = true) : ValidSeg (.rA, k, L, R) := by
  rintro rTail ⟨_, hr⟩
  dsimp only at hr
  subst hr
  simp [notHeadS3] at h

def stepMacro : SegState → Option SegState
  | (.rB, k, L, R) => some (sweepRB k L R)
  | (.rA, k, L, []) => some (.rB, 0, .s1 :: pushFoursL k L, [])
  | (.rA, k, L, .s0 :: rs) => some (.rB, 0, .s1 :: pushFoursL k L, rs)
  | (.rA, k, L, .s2 :: rs) => some (.lA, k, L, .s3 :: rs)
  | (.rA, _, _, .s3 :: _) => none
  | (.lA, k + 1, L, R) => some (.lB, k, L, .s2 :: R)
  | (.lA, 0, [], R) => some (.rB, 0, [.s1], R)
  | (.lA, 0, .s0 :: ls, R) => some (.rB, 0, .s1 :: ls, R)
  | (.lA, 0, .s1 :: ls, R) =>
      if notHeadS3 R then some (.rA, 0, .s2 :: ls, R) else none
  | (.lA, 0, .s2 :: ls, R) => some (.lA, 0, ls, .s3 :: R)
  | (.lA, 0, .s4 :: ls, R) => some (.lB, 0, ls, .s2 :: R)
  | (.lB, k + 1, L, R) => some (.lA, k, L, .s0 :: R)
  | (.lB, 0, [], R) => some (.lA, 0, [], .s2 :: R)
  | (.lB, 0, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s1 :: ls, R) =>
      if notHeadS3 R then some (.rA, 1, ls, R) else none
  | (.lB, 0, .s2 :: ls, R) => some (.rB, 1, ls, R)
  | (.lB, 0, .s4 :: ls, R) => some (.lA, 0, ls, .s0 :: R)

theorem valid_non_rA {m : SegMode} (hm : m ≠ .rA) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro rTail ⟨h, _⟩
  exact hm h

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepRB R k L, reach_sweepRB R k L⟩
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encL, lTokSym, encR]
      rw [encL_pushFoursL]
      execute
    | cons r rs =>
      cases r with
      | s0 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        rw [encL_pushFoursL]
        execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
      | s3 =>
        exfalso
        exact hv rs ⟨rfl, rfl⟩
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encR, rTokSym]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encL, lTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s1 =>
          simp only [stepMacro] at h
          cases hR : notHeadS3 R
          · rw [hR] at h; simp at h
          · rw [hR] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_rA_of_notHeadS3 0 (.s2 :: ls) R hR, ?_⟩
            dsimp only [evalCfg, prependFours, encL, lTokSym]
            execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encR, rTokSym]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encL, encR, rTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
        | s1 =>
          simp only [stepMacro] at h
          cases hR : notHeadS3 R
          · rw [hR] at h; simp at h
          · rw [hR] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_rA_of_notHeadS3 1 ls R hR, ?_⟩
            dsimp only [evalCfg, prependFours, encL, lTokSym]
            execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB => simp [stepMacro] at h
  | rA =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r rs =>
      cases r with
      | s0 => simp [stepMacro] at h
      | s2 => simp [stepMacro] at h
      | s3 => exact absurd ⟨rfl, rfl⟩ (hv rs)
  | lA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t with
        | s0 => simp [stepMacro] at h
        | s2 => simp [stepMacro] at h
        | s4 => simp [stepMacro] at h
        | s1 =>
          cases R with
          | nil => simp [stepMacro, notHeadS3] at h
          | cons r rs =>
            cases r with
            | s0 => simp [stepMacro, notHeadS3] at h
            | s2 => simp [stepMacro, notHeadS3] at h
            | s3 =>
              refine ⟨evalCfg (.rA, 0, .s2 :: ls, .s3 :: rs), ?_, by simp [step, evalCfg, encR,
                rTokSym, target_tm]⟩
              dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
              execute
  | lB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t with
        | s0 => simp [stepMacro] at h
        | s2 => simp [stepMacro] at h
        | s4 => simp [stepMacro] at h
        | s1 =>
          cases R with
          | nil => simp [stepMacro, notHeadS3] at h
          | cons r rs =>
            cases r with
            | s0 => simp [stepMacro, notHeadS3] at h
            | s2 => simp [stepMacro, notHeadS3] at h
            | s3 =>
              refine ⟨evalCfg (.rA, 1, ls, .s3 :: rs), ?_, by simp [step, evalCfg, encR, rTokSym,
                target_tm]⟩
              dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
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

end BusyBeaver.M_1RB2RA3LAHHH2LB_2LA4RA4RB0RB0LA
