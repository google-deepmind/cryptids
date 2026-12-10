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
# Busy Beaver Machine `1RB4RB4RA1LA3LA_1LB2LA3RB2RB---` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB4RB4RA1LA3LA_1LB2LA3RB2RB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB4RB4RA1LA3LA_1LB2LA3RB2RBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB4RB4RA1LA3LA_1LB2LA3RB2RB---`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 4 Dir.right)
  | 0, 2 => some (some 0, Stmt.write 4 Dir.right)
  | 0, 3 => some (some 0, Stmt.write 1 Dir.left)
  | 0, 4 => some (some 0, Stmt.write 3 Dir.left)
  | 1, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 3 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 4 => none

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#12 (1RB4RB4RA1LA3LA_1LB2LA3RB2RB---,
  m_1rb4rb4ra1la3la_1lb2la3rb2rbhhh)`. -/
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

/-- Right half-tape alphabet `{1, 2, 3}` (`0` and `4` never appear inside `R`). -/
inductive RTok where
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
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s1 => 1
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

def notHeadFourL : ℕ → List LTok → Bool
  | _ + 1, _ => false
  | 0, .s4 :: _ => false
  | 0, _ => true

/-- Structural validity predicate excluding immediate halting `(.lB, k, L, R)` with head `4` on
  `Lb`. -/
def ValidSeg (s : SegState) : Prop :=
  s.1 = .lB → notHeadFourL s.2.1 s.2.2.1 = true

/-- Two-region left half-tape: leading `4^k` register `.reg [4] k` + `{1, 2, 3, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [4] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{1, 2, 3}` `.finWord`. -/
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

theorem noFactor_01_prependFours (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (prependFours k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne ([0, 1] : List (Fin 5)) (4 : Fin 5) _ ih 0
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
      exact noFactor_01_prependFours s.2.1 _ (noFactor_01_encL s.2.2.1))

theorem noFactor_4_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([4] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default ([4] : List (Fin 5)) 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_4_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne ([4] : List (Fin 5)) _ _ ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR ([4] : List (Fin 5))
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_4_encR s.2.2.2)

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

theorem valid_non_lB {m : SegMode} (hm : m ≠ .lB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) :=
  fun h => absurd h hm

theorem valid_lB_of_notHeadFourL (k : ℕ) (L : List LTok) (R : List RTok)
    (h : notHeadFourL k L = true) : ValidSeg (.lB, k, L, R) :=
  fun _ => h

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := valid_non_lB (by decide) 0 [.s1] []

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependFours, encL, encR, lTokSym]
  execute

/-- Full-list rightward `B`-sweep over `{2, 3}^*` suffixes of `R` after pushing `topL ∈ {.s2, .s3}`
  onto `L`. -/
def sweepRBTail : LTok → List LTok → List RTok → SegState
  | topL, restL, [] => (.lB, 0, topL :: restL, [.s1])
  | topL, restL, .s1 :: rs => (.lA, 0, topL :: restL, .s2 :: rs)
  | topL, restL, .s2 :: rs => sweepRBTail .s3 (topL :: restL) rs
  | topL, restL, .s3 :: rs => sweepRBTail .s2 (topL :: restL) rs

theorem valid_sweepRBTail : ∀ (rs : List RTok) (topL : LTok) (restL : List LTok),
    topL ≠ .s4 → ValidSeg (sweepRBTail topL restL rs) := by
  intro rs
  induction rs with
  | nil =>
    intro topL restL hne _
    cases topL <;> first | rfl | exact absurd rfl hne
  | cons r tail ih =>
    intro topL restL _
    cases r with
    | s1 => exact valid_non_lB (by decide) _ _ _
    | s2 => exact ih .s3 (topL :: restL) (by decide)
    | s3 => exact ih .s2 (topL :: restL) (by decide)

theorem reach_sweepRBTail (rs : List RTok) : ∀ (topL : LTok) (restL : List LTok),
    (evalCfg (.rB, 0, topL :: restL, rs)) [target_tm]⊢⁺ evalCfg (sweepRBTail topL restL rs) := by
  induction rs with
  | nil =>
    intro topL restL
    dsimp only [sweepRBTail, evalCfg, prependFours, encR, rTokSym]
    execute
  | cons r tail ih =>
    intro topL restL
    cases r with
    | s1 =>
      dsimp only [sweepRBTail, evalCfg, prependFours, encR, rTokSym]
      execute
    | s2 =>
      have h1 : (evalCfg (.rB, 0, topL :: restL, .s2 :: tail)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s3 :: topL :: restL, tail) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih .s3 (topL :: restL))
    | s3 =>
      have h1 : (evalCfg (.rB, 0, topL :: restL, .s3 :: tail)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s2 :: topL :: restL, tail) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih .s2 (topL :: restL))

def stepMacro : SegState → Option SegState
  | (.rB, k, L, []) =>
      if notHeadFourL k L then some (.lB, k, L, [.s1]) else none
  | (.rB, k, L, .s1 :: rs) => some (.lA, k, L, .s2 :: rs)
  | (.rB, k, L, .s2 :: rs) => some (sweepRBTail .s3 (pushFoursL k L) rs)
  | (.rB, k, L, .s3 :: rs) => some (sweepRBTail .s2 (pushFoursL k L) rs)
  | (.rA, k, L, []) => some (.rB, 0, .s1 :: pushFoursL k L, [])
  | (.rA, k, L, .s1 :: rs) => some (.rB, k + 1, L, rs)
  | (.rA, k, L, .s2 :: rs) => some (.rA, k + 1, L, rs)
  | (.rA, k, L, .s3 :: rs) => some (.lA, k, L, .s1 :: rs)
  | (.lA, k + 1, L, R) => some (.lA, k, L, .s3 :: R)
  | (.lA, 0, [], R) => some (.rB, 0, [.s1], R)
  | (.lA, 0, .s1 :: ls, R) => some (.rB, 1, ls, R)
  | (.lA, 0, .s2 :: ls, R) => some (.rA, 1, ls, R)
  | (.lA, 0, .s3 :: ls, R) => some (.lA, 0, ls, .s1 :: R)
  | (.lA, 0, .s4 :: ls, R) => some (.lA, 0, ls, .s3 :: R)
  | (.lB, _ + 1, _, _) => none
  | (.lB, 0, [], R) => some (.lB, 0, [], .s1 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s2 :: ls, R) => some (.rB, 0, .s3 :: ls, R)
  | (.lB, 0, .s3 :: ls, R) => some (.rB, 0, .s2 :: ls, R)
  | (.lB, 0, .s4 :: _, _) => none

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    cases R with
    | nil =>
      simp only [stepMacro] at h
      cases hL : notHeadFourL k L
      · rw [hL] at h; simp at h
      · rw [hL] at h
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨valid_lB_of_notHeadFourL k L [.s1] hL, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        have h1 : (evalCfg (.rB, k, L, .s2 :: rs)) [target_tm]⊢⁺
            evalCfg (.rB, 0, .s3 :: pushFoursL k L, rs) := by
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          rw [encL_pushFoursL]
          execute
        exact ⟨valid_sweepRBTail rs .s3 (pushFoursL k L) (by decide),
          stepPlus_trans h1 (reach_sweepRBTail rs .s3 (pushFoursL k L))⟩
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        have h1 : (evalCfg (.rB, k, L, .s3 :: rs)) [target_tm]⊢⁺
            evalCfg (.rB, 0, .s2 :: pushFoursL k L, rs) := by
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          rw [encL_pushFoursL]
          execute
        exact ⟨valid_sweepRBTail rs .s2 (pushFoursL k L) (by decide),
          stepPlus_trans h1 (reach_sweepRBTail rs .s2 (pushFoursL k L))⟩
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encL, lTokSym, encR]
      rw [encL_pushFoursL]
      execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encR, rTokSym]
        execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encR, rTokSym]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encR, rTokSym]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encL, lTokSym]
        execute
      | cons t ls =>
        cases t with
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
  | lB =>
    cases k with
    | succ k' => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_lB_of_notHeadFourL 0 [] (.s1 :: R) rfl, ?_⟩
        dsimp only [evalCfg, prependFours, encL, encR, rTokSym]
        execute
      | cons t ls =>
        cases t with
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s4 => simp [stepMacro] at h

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    cases R with
    | cons r rs =>
      cases r <;> simp [stepMacro] at h
    | nil =>
      cases k with
      | succ k' =>
        refine ⟨evalCfg (.lB, k' + 1, L, [.s1]), ?_,
          by simp [step, evalCfg, prependFours, target_tm]⟩
        dsimp only [evalCfg, prependFours, encR, rTokSym]
        execute
      | zero =>
        cases L with
        | nil => simp [stepMacro, notHeadFourL] at h
        | cons t ls =>
          cases t with
          | s1 => simp [stepMacro, notHeadFourL] at h
          | s2 => simp [stepMacro, notHeadFourL] at h
          | s3 => simp [stepMacro, notHeadFourL] at h
          | s4 =>
            refine ⟨evalCfg (.lB, 0, .s4 :: ls, [.s1]), ?_,
              by simp [step, evalCfg, prependFours, encL, lTokSym, target_tm]⟩
            dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
            execute
  | rA =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r rs => cases r <;> simp [stepMacro] at h
  | lA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls => cases t <;> simp [stepMacro] at h
  | lB =>
    have hv' := hv rfl
    cases k with
    | succ _ => simp [notHeadFourL] at hv'
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t with
        | s1 => simp [stepMacro] at h
        | s2 => simp [stepMacro] at h
        | s3 => simp [stepMacro] at h
        | s4 => simp [notHeadFourL] at hv'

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

end BusyBeaver.M_1RB4RB4RA1LA3LA_1LB2LA3RB2RBHHH
