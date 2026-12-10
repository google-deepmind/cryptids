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
# Busy Beaver Machine `1RB2RA3LA4LA2RB_2LA3RB---0RA1LA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2RA3LA4LA2RB_2LA3RB---0RA1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RBHHH0RA1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2RA3LA4LA2RB_2LA3RB---0RA1LA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 0, 2 => some (some 0, Stmt.write 3 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 4 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 3 Dir.right)
  | 1, 2 => none
  | 1, 3 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Three reachable head/direction modes of `BB(2,5):#21 (1RB2RA3LA4LA2RB_2LA3RB---0RA1LA,
  m_1rb2ra3la4la2rb_2la3rbhhh0ra1la)` (`lB` never occurs). -/
inductive SegMode where
  | lA
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{0, 1, 2, 3}` (`4` never appears on `L`). -/
inductive LTok where
  | s0
  | s1
  | s2
  | s3
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{1, 2, 3, 4}` (`0` never appears before the blank tail on `R`). -/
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
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3

def rTokSym : RTok → Fin 5
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4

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

/-- Structural validity predicate excluding immediate halting `(rB, 0, _, .s2 :: _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ rTail : List RTok, ¬ (s.1 = .rB ∧ s.2.1 = 0 ∧ s.2.2.2 = .s2 :: rTail)

/-- Left half-tape `{0, 1, 2, 3}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.1.map lTokWord)]

/-- Two-region right half-tape: leading `3^k` register `.reg [3] k` + `{1, 2, 3, 4}` `.finWord`. -/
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

theorem noFactor_4_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([4] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [4] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_4_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [4] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [4]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_4_encL s.2.2.1)

theorem noFactor_01_prependThrees (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([0, 1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([0, 1] : List (Fin 5)) (prependThrees k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1] 3 _ ih 0 (by decide)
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
      exact noFactor_01_prependThrees s.2.1 _ (noFactor_01_encR s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := encL s.2.2.1
  let Rb := prependThrees s.2.1 (encR s.2.2.2)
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

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := by
  rintro rTail ⟨_, _, hr⟩
  cases hr

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependThrees, encL, encR, lTokSym]
  execute

def notHeadS2 : List RTok → Bool
  | .s2 :: _ => false
  | _ => true

def validTargetRB (k : ℕ) (R : List RTok) : Bool :=
  (k != 0) || notHeadS2 R

theorem valid_rB_of_validTargetRB (k : ℕ) (L : List LTok) (R : List RTok)
    (h : validTargetRB k R = true) : ValidSeg (.rB, k, L, R) := by
  rintro rTail ⟨_, hk, hr⟩
  dsimp only at hk hr
  subst hk hr
  simp [validTargetRB, notHeadS2] at h

theorem valid_non_rB {m : SegMode} (hm : m ≠ .rB) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro rTail ⟨h, _⟩
  exact hm h

/-- Full-list leftward `A`-sweep over `{2, 3}^*` prefixes of `L` down to `{0, 1}` or blank. -/
def sweepLA : ℕ → List LTok → List RTok → Option SegState
  | k, [], R =>
      if validTargetRB k R then some (.rB, k, [.s1], R) else none
  | k, .s0 :: ls, R =>
      if validTargetRB k R then some (.rB, k, .s1 :: ls, R) else none
  | k, .s1 :: ls, R => some (.rA, k, .s2 :: ls, R)
  | k, .s2 :: ls, R => sweepLA (k + 1) ls R
  | k, .s3 :: ls, R => sweepLA 0 ls (.s4 :: pushThreesR k R)

theorem reach_sweepLA_some (L : List LTok) : ∀ (k : ℕ) (R : List RTok) (s' : SegState),
    sweepLA k L R = some s' →
    ValidSeg s' ∧ ((evalCfg (.lA, k, L, R)) [target_tm]⊢⁺ evalCfg s') := by
  induction L with
  | nil =>
    intro k R s' h
    simp only [sweepLA] at h
    cases hv : validTargetRB k R
    · rw [hv] at h; simp at h
    · rw [hv] at h
      simp only [ite_true, Option.some.injEq] at h
      subst h
      refine ⟨valid_rB_of_validTargetRB k [.s1] R hv, ?_⟩
      dsimp only [evalCfg, encL, lTokSym]
      execute
  | cons t ls ih =>
    intro k R s' h
    cases t with
    | s0 =>
      simp only [sweepLA] at h
      cases hv : validTargetRB k R
      · rw [hv] at h; simp at h
      · rw [hv] at h
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨valid_rB_of_validTargetRB k (.s1 :: ls) R hv, ?_⟩
        dsimp only [evalCfg, encL, lTokSym]
        execute
    | s1 =>
      simp only [sweepLA, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, encL, lTokSym]
      execute
    | s2 =>
      simp only [sweepLA] at h
      rcases ih (k + 1) R s' h with ⟨hv, hrest⟩
      have h1 : (evalCfg (.lA, k, .s2 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lA, k + 1, ls, R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym]
        execute
      exact ⟨hv, stepPlus_trans h1 hrest⟩
    | s3 =>
      simp only [sweepLA] at h
      rcases ih 0 (.s4 :: pushThreesR k R) s' h with ⟨hv, hrest⟩
      have h1 : (evalCfg (.lA, k, .s3 :: ls, R)) [target_tm]⊢⁺
          evalCfg (.lA, 0, ls, .s4 :: pushThreesR k R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        rw [encR_pushThreesR]
        execute
      exact ⟨hv, stepPlus_trans h1 hrest⟩

theorem reach_sweepLA_none (L : List LTok) : ∀ (k : ℕ) (R : List RTok),
    sweepLA k L R = none →
    ∃ cfg', ((evalCfg (.lA, k, L, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  induction L with
  | nil =>
    intro k R h
    cases k with
    | succ _ => simp [sweepLA, validTargetRB] at h
    | zero =>
      cases R with
      | nil => simp [sweepLA, validTargetRB, notHeadS2] at h
      | cons r rs =>
        cases r with
        | s1 => simp [sweepLA, validTargetRB, notHeadS2] at h
        | s3 => simp [sweepLA, validTargetRB, notHeadS2] at h
        | s4 => simp [sweepLA, validTargetRB, notHeadS2] at h
        | s2 =>
          refine ⟨evalCfg (.rB, 0, [.s1], .s2 :: rs), ?_,
            by simp [step, evalCfg, prependThrees, encR, rTokSym, target_tm]⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
  | cons t ls ih =>
    intro k R h
    cases t with
    | s0 =>
      cases k with
      | succ _ => simp [sweepLA, validTargetRB] at h
      | zero =>
        cases R with
        | nil => simp [sweepLA, validTargetRB, notHeadS2] at h
        | cons r rs =>
          cases r with
          | s1 => simp [sweepLA, validTargetRB, notHeadS2] at h
          | s3 => simp [sweepLA, validTargetRB, notHeadS2] at h
          | s4 => simp [sweepLA, validTargetRB, notHeadS2] at h
          | s2 =>
            refine ⟨evalCfg (.rB, 0, .s1 :: ls, .s2 :: rs), ?_,
              by simp [step, evalCfg, prependThrees, encR, rTokSym, target_tm]⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
            execute
    | s1 => simp [sweepLA] at h
    | s2 =>
      simp only [sweepLA] at h
      rcases ih (k + 1) R h with ⟨cfg', hrest, hn⟩
      have h1 : (evalCfg (.lA, k, .s2 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lA, k + 1, ls, R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym]
        execute
      exact ⟨cfg', stepPlus_trans h1 hrest, hn⟩
    | s3 =>
      simp only [sweepLA] at h
      rcases ih 0 (.s4 :: pushThreesR k R) h with ⟨cfg', hrest, hn⟩
      have h1 : (evalCfg (.lA, k, .s3 :: ls, R)) [target_tm]⊢⁺
          evalCfg (.lA, 0, ls, .s4 :: pushThreesR k R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        rw [encR_pushThreesR]
        execute
      exact ⟨cfg', stepPlus_trans h1 hrest, hn⟩

def stepMacro : SegState → Option SegState
  | (.lA, k, L, R) => sweepLA k L R
  | (.rA, k + 1, L, R) => some (.lA, 0, L, .s4 :: pushThreesR k R)
  | (.rA, 0, L, []) => some (.rB, 0, .s1 :: L, [])
  | (.rA, 0, L, .s1 :: rs) => some (.rA, 0, .s2 :: L, rs)
  | (.rA, 0, L, .s2 :: rs) => some (.lA, 1, L, rs)
  | (.rA, 0, L, .s3 :: rs) => some (.lA, 0, L, .s4 :: rs)
  | (.rA, 0, L, .s4 :: rs) =>
      if notHeadS2 rs then some (.rB, 0, .s2 :: L, rs) else none
  | (.rB, k + 1, L, R) => some (.rA, k, .s0 :: L, R)
  | (.rB, 0, L, []) => some (.lA, 0, L, [.s2])
  | (.rB, 0, L, .s1 :: rs) =>
      if notHeadS2 rs then some (.rB, 0, .s3 :: L, rs) else none
  | (.rB, 0, _, .s2 :: _) => none
  | (.rB, 0, L, .s3 :: rs) => some (.rA, 0, .s0 :: L, rs)
  | (.rB, 0, L, .s4 :: rs) => some (.lA, 0, L, .s1 :: rs)

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA =>
    exact reach_sweepLA_some L k R s' h
  | rA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encR, rTokSym]
      rw [encR_pushThreesR]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨(by rintro rTail ⟨_, _, hr⟩; cases hr), ?_⟩
        dsimp only [evalCfg, prependThrees, encL, lTokSym, encR]
        execute
      | cons r rs =>
        cases r with
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encR, rTokSym]
          execute
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encR, rTokSym]
          execute
        | s4 =>
          simp only [stepMacro] at h
          cases h2 : notHeadS2 rs
          · rw [h2] at h; simp at h
          · rw [h2] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_rB_of_validTargetRB 0 (.s2 :: L) rs (by simp [validTargetRB, h2]), ?_⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
            execute
  | rB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, lTokSym]
      execute
    | zero =>
      cases R with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependThrees, encR, rTokSym]
        execute
      | cons r rs =>
        cases r with
        | s1 =>
          simp only [stepMacro] at h
          cases h2 : notHeadS2 rs
          · rw [h2] at h; simp at h
          · rw [h2] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_rB_of_validTargetRB 0 (.s3 :: L) rs (by simp [validTargetRB, h2]), ?_⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
            execute
        | s2 =>
          exfalso
          exact hv rs ⟨rfl, rfl, rfl⟩
        | s3 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rB (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependThrees, encR, rTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA =>
    exact reach_sweepLA_none L k R h
  | rA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases R with
      | nil => simp [stepMacro] at h
      | cons r rs =>
        cases r with
        | s1 => simp [stepMacro] at h
        | s2 => simp [stepMacro] at h
        | s3 => simp [stepMacro] at h
        | s4 =>
          cases rs with
          | nil => simp [stepMacro, notHeadS2] at h
          | cons r2 rs2 =>
            cases r2 with
            | s1 => simp [stepMacro, notHeadS2] at h
            | s3 => simp [stepMacro, notHeadS2] at h
            | s4 => simp [stepMacro, notHeadS2] at h
            | s2 =>
              refine ⟨evalCfg (.rB, 0, .s2 :: L, .s2 :: rs2), ?_,
                by simp [step, evalCfg, prependThrees, encR, rTokSym, target_tm]⟩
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
        | s2 => exact absurd ⟨rfl, rfl, rfl⟩ (hv rs)
        | s3 => simp [stepMacro] at h
        | s4 => simp [stepMacro] at h
        | s1 =>
          cases rs with
          | nil => simp [stepMacro, notHeadS2] at h
          | cons r2 rs2 =>
            cases r2 with
            | s1 => simp [stepMacro, notHeadS2] at h
            | s3 => simp [stepMacro, notHeadS2] at h
            | s4 => simp [stepMacro, notHeadS2] at h
            | s2 =>
              refine ⟨evalCfg (.rB, 0, .s3 :: L, .s2 :: rs2), ?_,
                by simp [step, evalCfg, prependThrees, encR, rTokSym, target_tm]⟩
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
    ⟨[.lA, .rA, .rB], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB2RA3LA4LA2RB_2LA3RBHHH0RA1LA
