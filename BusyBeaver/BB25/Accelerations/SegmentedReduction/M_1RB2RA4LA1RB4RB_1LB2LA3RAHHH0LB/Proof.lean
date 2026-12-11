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
# Busy Beaver Machine `1RB2RA4LA1RB4RB_1LB2LA3RA---0LB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2RA4LA1RB4RB_1LB2LA3RA---0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2RA4LA1RB4RB_1LB2LA3RAHHH0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2RA4LA1RB4RB_1LB2LA3RA---0LB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 0, 2 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 3 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 4 => some (some 1, Stmt.write 4 Dir.right)
  | 1, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 2 => some (some 0, Stmt.write 3 Dir.right)
  | 1, 3 => none
  | 1, 4 => some (some 1, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#14 (1RB2RA4LA1RB4RB_1LB2LA3RA---0LB,
  m_1rb2ra4la1rb4rb_1lb2la3rahhh0lb)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{1, 2, 3, 4}` (`0` never appears inside `L`). -/
inductive LTok where
  | s1
  | s2
  | s3
  | s4
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{0, 1, 2, 4}` (`3` never appears on `R`). -/
inductive RTok where
  | s0
  | s1
  | s2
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
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s4 => 4

def lTokWord (t : LTok) : List (Fin 5) := [lTokSym t]

def rTokWord (t : RTok) : List (Fin 5) := [rTokSym t]

def prependTwos : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (2 : Fin 5) >> prependTwos k t

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokSym t >> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokSym t >> encR ts

def pushTwosL : ℕ → List LTok → List LTok
  | 0, L => L
  | k + 1, L => .s2 :: pushTwosL k L

theorem encL_pushTwosL : ∀ (k : ℕ) (L : List LTok),
    encL (pushTwosL k L) = prependTwos k (encL L)
  | 0, _ => rfl
  | k + 1, L => congrArg ((2 : Fin 5) >> ·) (encL_pushTwosL k L)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def notHeadS3L : List LTok → Bool
  | .s3 :: _ => false
  | _ => true

def notHeadThreeL : ℕ → List LTok → Bool
  | 0, L => notHeadS3L L
  | _ + 1, _ => true

/-- Structural validity predicate excluding immediate halting `(.lB, 0, .s3 :: _, _)`. -/
def ValidSeg (s : SegState) : Prop :=
  s.1 = .lB → notHeadThreeL s.2.1 s.2.2.1 = true

/-- Two-region left half-tape: leading `2^k` register `.reg [2] k` + `{1, 2, 3, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [2] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{0, 1, 2, 4}` `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.2.map rTokWord)]

theorem twos_pow_append (n : ℕ) (t : zB) :
    (([2] : List (Fin 5)) ^ n) +> t = prependTwos n t := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg ((2 : Fin 5) >> ·) ih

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
    evalSegmentedHalf (segsL s) = prependTwos s.2.1 (encL s.2.2.1) := by
  rcases s with ⟨_, k, L, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([2] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (L.map lTokWord)] = _
  rw [evalSegmentedHalf_lTok, twos_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rcases s with ⟨_, _, _, R⟩
  exact evalSegmentedHalf_rTok R

theorem noFactor_01_prependTwos (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (prependTwos k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne ([0, 1] : List (Fin 5)) (2 : Fin 5) _ ih 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_01_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default ([0, 1] : List (Fin 5)) 1 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_01_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne ([0, 1] : List (Fin 5)) _ _ ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL ([0, 1] : List (Fin 5))
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_01_prependTwos s.2.1 _ (noFactor_01_encL s.2.2.1))

theorem noFactor_3_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([3] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default ([3] : List (Fin 5)) 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_3_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne ([3] : List (Fin 5)) _ _ ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR ([3] : List (Fin 5))
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_3_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := prependTwos s.2.1 (encL s.2.2.1)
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

theorem valid_non_lB {m : SegMode} (hm : m ≠ .lB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) :=
  fun h => absurd h hm

theorem valid_lB_of_notHeadThreeL (k : ℕ) (L : List LTok) (R : List RTok)
    (h : notHeadThreeL k L = true) : ValidSeg (.lB, k, L, R) :=
  fun _ => h

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := valid_non_lB (by decide) 0 [.s1] []

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependTwos, encL, encR, lTokSym]
  execute

/-- Full-list rightward `A`-sweep over `1^*` prefixes of `R`. -/
def sweepRA : ℕ → List LTok → List RTok → SegState
  | k, L, [] => (.rB, 0, .s1 :: pushTwosL k L, [])
  | k, L, .s0 :: rs => (.rB, 0, .s1 :: pushTwosL k L, rs)
  | k, L, .s1 :: rs => sweepRA (k + 1) L rs
  | k, L, .s2 :: rs => (.lA, k, L, .s4 :: rs)
  | k, L, .s4 :: rs => (.rB, 0, .s4 :: pushTwosL k L, rs)

theorem valid_sweepRA : ∀ (R : List RTok) (k : ℕ) (L : List LTok),
    ValidSeg (sweepRA k L R) := by
  intro R
  induction R with
  | nil => intro k L; exact valid_non_lB (by decide) _ _ _
  | cons r rs ih =>
    intro k L
    cases r with
    | s0 => exact valid_non_lB (by decide) _ _ _
    | s1 => exact ih (k + 1) L
    | s2 => exact valid_non_lB (by decide) _ _ _
    | s4 => exact valid_non_lB (by decide) _ _ _

theorem reach_sweepRA (R : List RTok) : ∀ (k : ℕ) (L : List LTok),
    (evalCfg (.rA, k, L, R)) [target_tm]⊢⁺ evalCfg (sweepRA k L R) := by
  induction R with
  | nil =>
    intro k L
    dsimp only [sweepRA, evalCfg, prependTwos, encL, lTokSym, encR]
    rw [encL_pushTwosL]
    execute
  | cons r rs ih =>
    intro k L
    cases r with
    | s0 =>
      dsimp only [sweepRA, evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
      rw [encL_pushTwosL]
      execute
    | s1 =>
      have h1 : (evalCfg (.rA, k, L, .s1 :: rs)) [target_tm]⊢⁺ evalCfg (.rA, k + 1, L, rs) := by
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (k + 1) L)
    | s2 =>
      dsimp only [sweepRA, evalCfg, encR, rTokSym]
      execute
    | s4 =>
      dsimp only [sweepRA, evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
      rw [encL_pushTwosL]
      execute

/-- Full-list leftward `A`-sweep over `2^*` prefixes of `L`. -/
def sweepLA : List LTok → List RTok → SegState
  | [], R => (.rB, 0, [.s1], R)
  | .s1 :: ls, R => (.rA, 1, ls, R)
  | .s2 :: ls, R => sweepLA ls (.s4 :: R)
  | .s3 :: ls, R => (.rB, 0, .s1 :: ls, R)
  | .s4 :: ls, R => (.rB, 0, .s4 :: ls, R)

theorem valid_sweepLA : ∀ (L : List LTok) (R : List RTok),
    ValidSeg (sweepLA L R) := by
  intro L
  induction L with
  | nil => intro R; exact valid_non_lB (by decide) _ _ _
  | cons t ls ih =>
    intro R
    cases t with
    | s1 => exact valid_non_lB (by decide) _ _ _
    | s2 => exact ih (.s4 :: R)
    | s3 => exact valid_non_lB (by decide) _ _ _
    | s4 => exact valid_non_lB (by decide) _ _ _

theorem reach_sweepLA (L : List LTok) : ∀ (R : List RTok),
    (evalCfg (.lA, 0, L, R)) [target_tm]⊢⁺ evalCfg (sweepLA L R) := by
  induction L with
  | nil =>
    intro R
    dsimp only [sweepLA, evalCfg, prependTwos, encL, lTokSym]
    execute
  | cons t ls ih =>
    intro R
    cases t with
    | s1 =>
      dsimp only [sweepLA, evalCfg, prependTwos, encL, lTokSym]
      execute
    | s2 =>
      have h1 : (evalCfg (.lA, 0, .s2 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lA, 0, ls, .s4 :: R) := by
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (.s4 :: R))
    | s3 =>
      dsimp only [sweepLA, evalCfg, prependTwos, encL, lTokSym]
      execute
    | s4 =>
      dsimp only [sweepLA, evalCfg, prependTwos, encL, lTokSym]
      execute

def stepMacro : SegState → Option SegState
  | (.rA, k, L, R) => some (sweepRA k L R)
  | (.lA, k + 1, L, R) => some (.lA, k, L, .s4 :: R)
  | (.lA, 0, L, R) => some (sweepLA L R)
  | (.rB, k, L, []) =>
      if notHeadThreeL k L then some (.lB, k, L, [.s1]) else none
  | (.rB, k, L, .s0 :: rs) =>
      if notHeadThreeL k L then some (.lB, k, L, .s1 :: rs) else none
  | (.rB, k, L, .s1 :: rs) => some (.lA, k, L, .s2 :: rs)
  | (.rB, k, L, .s2 :: rs) => some (.rA, 0, .s3 :: pushTwosL k L, rs)
  | (.rB, k, L, .s4 :: rs) =>
      if notHeadThreeL k L then some (.lB, k, L, .s0 :: rs) else none
  | (.lB, k + 1, L, R) => some (.rA, 0, .s3 :: pushTwosL k L, R)
  | (.lB, 0, [], R) => some (.lB, 0, [], .s1 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s2 :: ls, R) => some (.rA, 0, .s3 :: ls, R)
  | (.lB, 0, .s3 :: _, _) => none
  | (.lB, 0, .s4 :: ls, R) =>
      if notHeadS3L ls then some (.lB, 0, ls, .s0 :: R) else none

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rA =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepRA R k L, reach_sweepRA R k L⟩
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependTwos, encR, rTokSym]
      execute
    | zero =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      exact ⟨valid_sweepLA L R, reach_sweepLA L R⟩
  | rB =>
    cases R with
    | nil =>
      simp only [stepMacro] at h
      cases hL : notHeadThreeL k L
      · rw [hL] at h; simp at h
      · rw [hL] at h
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨valid_lB_of_notHeadThreeL k L [.s1] hL, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
    | cons r rs =>
      cases r with
      | s0 =>
        simp only [stepMacro] at h
        cases hL : notHeadThreeL k L
        · rw [hL] at h; simp at h
        · rw [hL] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_lB_of_notHeadThreeL k L (.s1 :: rs) hL, ?_⟩
          dsimp only [evalCfg, encR, rTokSym]
          execute
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        rw [encL_pushTwosL]
        execute
      | s4 =>
        simp only [stepMacro] at h
        cases hL : notHeadThreeL k L
        · rw [hL] at h; simp at h
        · rw [hL] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_lB_of_notHeadThreeL k L (.s0 :: rs) hL, ?_⟩
          dsimp only [evalCfg, encR, rTokSym]
          execute
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependTwos, encL, lTokSym]
      rw [encL_pushTwosL]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_lB_of_notHeadThreeL 0 [] (.s1 :: R) rfl, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, encR, rTokSym]
        execute
      | cons t ls =>
        cases t with
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym]
          execute
        | s3 => simp [stepMacro] at h
        | s4 =>
          simp only [stepMacro] at h
          cases hLs : notHeadS3L ls
          · rw [hLs] at h; simp at h
          · rw [hLs] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_lB_of_notHeadThreeL 0 ls (.s0 :: R) hLs, ?_⟩
            dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
            execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rA => simp [stepMacro] at h
  | lA =>
    cases k <;> simp [stepMacro] at h
  | rB =>
    cases R with
    | nil =>
      cases k with
      | succ _ => simp [stepMacro, notHeadThreeL] at h
      | zero =>
        cases L with
        | nil => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
        | cons t ls =>
          cases t with
          | s1 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
          | s2 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
          | s4 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
          | s3 =>
            refine ⟨evalCfg (.lB, 0, .s3 :: ls, [.s1]), ?_,
              by simp [step, evalCfg, prependTwos, encL, lTokSym, target_tm]⟩
            dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
            execute
    | cons r rs =>
      cases r with
      | s1 => simp [stepMacro] at h
      | s2 => simp [stepMacro] at h
      | s0 =>
        cases k with
        | succ _ => simp [stepMacro, notHeadThreeL] at h
        | zero =>
          cases L with
          | nil => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
          | cons t ls =>
            cases t with
            | s1 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
            | s2 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
            | s4 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
            | s3 =>
              refine ⟨evalCfg (.lB, 0, .s3 :: ls, .s1 :: rs), ?_,
                by simp [step, evalCfg, prependTwos, encL, lTokSym, target_tm]⟩
              dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
              execute
      | s4 =>
        cases k with
        | succ _ => simp [stepMacro, notHeadThreeL] at h
        | zero =>
          cases L with
          | nil => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
          | cons t ls =>
            cases t with
            | s1 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
            | s2 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
            | s4 => simp [stepMacro, notHeadThreeL, notHeadS3L] at h
            | s3 =>
              refine ⟨evalCfg (.lB, 0, .s3 :: ls, .s0 :: rs), ?_,
                by simp [step, evalCfg, prependTwos, encL, lTokSym, target_tm]⟩
              dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
              execute
  | lB =>
    have hv' := hv rfl
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t with
        | s1 => simp [stepMacro] at h
        | s2 => simp [stepMacro] at h
        | s3 => simp [notHeadThreeL, notHeadS3L] at hv'
        | s4 =>
          cases ls with
          | nil => simp [stepMacro, notHeadS3L] at h
          | cons t2 ls2 =>
            cases t2 with
            | s1 => simp [stepMacro, notHeadS3L] at h
            | s2 => simp [stepMacro, notHeadS3L] at h
            | s4 => simp [stepMacro, notHeadS3L] at h
            | s3 =>
              refine ⟨evalCfg (.lB, 0, .s3 :: ls2, .s0 :: R), ?_,
                by simp [step, evalCfg, prependTwos, encL, lTokSym, target_tm]⟩
              dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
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

end BusyBeaver.M_1RB2RA4LA1RB4RB_1LB2LA3RAHHH0LB
