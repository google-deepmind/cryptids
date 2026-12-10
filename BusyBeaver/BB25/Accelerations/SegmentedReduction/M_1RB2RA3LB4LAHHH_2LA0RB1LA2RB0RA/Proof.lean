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
# Busy Beaver Machine `1RB2RA3LB4LA---_2LA0RB1LA2RB0RA` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB2RA3LB4LA---_2LA0RB1LA2RB0RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB2RA3LB4LAHHH_2LA0RB1LA2RB0RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB2RA3LB4LA---_2LA0RB1LA2RB0RA`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 0, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 4 => none
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 1, 2 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 3 => some (some 1, Stmt.write 2 Dir.right)
  | 1, 4 => some (some 0, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#18 (1RB2RA3LB4LA---_2LA0RB1LA2RB0RA,
  m_1rb2ra3lb4lahhh_2la0rb1la2rb0ra)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{0, 1, 2}` (`3` and `4` never appear on `L`). -/
inductive LTok where
  | s0
  | s1
  | s2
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

def rTokSym : RTok → Fin 5
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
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

/-- Structural validity predicate excluding immediate halting `(rA, _, _, .s4 :: _)`. -/
def ValidSeg (s : SegState) : Prop :=
  ∀ rTail : List RTok, ¬ (s.1 = .rA ∧ s.2.2.2 = .s4 :: rTail)

/-- Two-region left half-tape: leading `2^k` register `.reg [2] k` + `{0, 1, 2}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [2] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{1, 2, 3, 4}` `.finWord`. -/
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

theorem noFactor_3_prependTwos (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([3] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([3] : List (Fin 5)) (prependTwos k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [3] 2 _ ih 0 (by decide)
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
      exact noFactor_3_prependTwos s.2.1 _ (noFactor_3_encL s.2.2.1))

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
      exact noFactor_01_encR s.2.2.2)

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

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := by
  rintro rTail ⟨h, _⟩
  cases h

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependTwos, encL, encR, lTokSym]
  execute

def notHeadS4 : List RTok → Bool
  | .s4 :: _ => false
  | _ => true

theorem valid_rA_of_notHeadS4 (k : ℕ) (L : List LTok) (R : List RTok)
    (h : notHeadS4 R = true) : ValidSeg (.rA, k, L, R) := by
  rintro rTail ⟨_, hr⟩
  dsimp only at hr
  subst hr
  simp [notHeadS4] at h

theorem valid_non_rA {m : SegMode} (hm : m ≠ .rA) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) := by
  rintro rTail ⟨h, _⟩
  exact hm h

/-- Full-list rightward `B`-sweep over `{1, 3}^*` prefixes of `R` down to a turnaround or `4`. -/
def sweepRB : ℕ → List LTok → List RTok → Option SegState
  | k, L, [] => some (.lA, k, L, [.s2])
  | k, L, .s1 :: rs => sweepRB 0 (.s0 :: pushTwosL k L) rs
  | k, L, .s2 :: rs => some (.lA, k, L, .s1 :: rs)
  | k, L, .s3 :: rs => sweepRB (k + 1) L rs
  | k, L, .s4 :: rs =>
      if notHeadS4 rs then some (.rA, 0, .s0 :: pushTwosL k L, rs) else none

theorem reach_sweepRB_some (R : List RTok) : ∀ (k : ℕ) (L : List LTok) (s' : SegState),
    sweepRB k L R = some s' →
    ValidSeg s' ∧ ((evalCfg (.rB, k, L, R)) [target_tm]⊢⁺ evalCfg s') := by
  induction R with
  | nil =>
    intro k L s' h
    simp only [sweepRB, Option.some.injEq] at h
    subst h
    refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
    dsimp only [evalCfg, encR, rTokSym]
    execute
  | cons r rs ih =>
    intro k L s' h
    cases r with
    | s1 =>
      simp only [sweepRB] at h
      rcases ih 0 (.s0 :: pushTwosL k L) s' h with ⟨hv, hrest⟩
      have h1 : (evalCfg (.rB, k, L, .s1 :: rs)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s0 :: pushTwosL k L, rs) := by
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        rw [encL_pushTwosL]
        execute
      exact ⟨hv, stepPlus_trans h1 hrest⟩
    | s2 =>
      simp only [sweepRB, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, encR, rTokSym]
      execute
    | s3 =>
      simp only [sweepRB] at h
      rcases ih (k + 1) L s' h with ⟨hv, hrest⟩
      have h1 : (evalCfg (.rB, k, L, .s3 :: rs)) [target_tm]⊢⁺ evalCfg (.rB, k + 1, L, rs) := by
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute
      exact ⟨hv, stepPlus_trans h1 hrest⟩
    | s4 =>
      simp only [sweepRB] at h
      cases h4 : notHeadS4 rs
      · rw [h4] at h; simp at h
      · rw [h4] at h
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨valid_rA_of_notHeadS4 0 (.s0 :: pushTwosL k L) rs h4, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        rw [encL_pushTwosL]
        execute

theorem reach_sweepRB_none (R : List RTok) : ∀ (k : ℕ) (L : List LTok),
    sweepRB k L R = none →
    ∃ cfg', ((evalCfg (.rB, k, L, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  induction R with
  | nil =>
    intro k L h
    simp [sweepRB] at h
  | cons r rs ih =>
    intro k L h
    cases r with
    | s1 =>
      simp only [sweepRB] at h
      rcases ih 0 (.s0 :: pushTwosL k L) h with ⟨cfg', hrest, hn⟩
      have h1 : (evalCfg (.rB, k, L, .s1 :: rs)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s0 :: pushTwosL k L, rs) := by
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        rw [encL_pushTwosL]
        execute
      exact ⟨cfg', stepPlus_trans h1 hrest, hn⟩
    | s2 =>
      simp [sweepRB] at h
    | s3 =>
      simp only [sweepRB] at h
      rcases ih (k + 1) L h with ⟨cfg', hrest, hn⟩
      have h1 : (evalCfg (.rB, k, L, .s3 :: rs)) [target_tm]⊢⁺ evalCfg (.rB, k + 1, L, rs) := by
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute
      exact ⟨cfg', stepPlus_trans h1 hrest, hn⟩
    | s4 =>
      cases rs with
      | nil => simp [sweepRB, notHeadS4] at h
      | cons r2 rs2 =>
        cases r2 with
        | s1 => simp [sweepRB, notHeadS4] at h
        | s2 => simp [sweepRB, notHeadS4] at h
        | s3 => simp [sweepRB, notHeadS4] at h
        | s4 =>
          refine ⟨evalCfg (.rA, 0, .s0 :: pushTwosL k L, .s4 :: rs2), ?_,
            by simp [step, evalCfg, encR, rTokSym, target_tm]⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
          rw [encL_pushTwosL]
          execute

def stepMacro : SegState → Option SegState
  | (.rB, k, L, R) => sweepRB k L R
  | (.rA, k, L, []) => some (.rB, 0, .s1 :: pushTwosL k L, [])
  | (.rA, k, L, .s1 :: rs) =>
      if notHeadS4 rs then some (.rA, k + 1, L, rs) else none
  | (.rA, k, L, .s2 :: rs) => some (.lB, k, L, .s3 :: rs)
  | (.rA, k, L, .s3 :: rs) => some (.lA, k, L, .s4 :: rs)
  | (.rA, _, _, .s4 :: _) => none
  | (.lA, k + 1, L, R) => some (.lB, k, L, .s3 :: R)
  | (.lA, 0, [], R) => some (.rB, 0, [.s1], R)
  | (.lA, 0, .s0 :: ls, R) => some (.rB, 0, .s1 :: ls, R)
  | (.lA, 0, .s1 :: ls, R) =>
      if notHeadS4 R then some (.rA, 1, ls, R) else none
  | (.lA, 0, .s2 :: ls, R) => some (.lB, 0, ls, .s3 :: R)
  | (.lB, k + 1, L, R) => some (.lA, k, L, .s1 :: R)
  | (.lB, 0, [], R) => some (.lA, 0, [], .s2 :: R)
  | (.lB, 0, .s0 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.rB, 0, .s0 :: ls, R)
  | (.lB, 0, .s2 :: ls, R) => some (.lA, 0, ls, .s1 :: R)

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    exact reach_sweepRB_some R k L s' h
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependTwos, encL, lTokSym, encR]
      rw [encL_pushTwosL]
      execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro] at h
        cases h4 : notHeadS4 rs
        · rw [h4] at h; simp at h
        · rw [h4] at h
          simp only [ite_true, Option.some.injEq] at h
          subst h
          refine ⟨valid_rA_of_notHeadS4 (k + 1) L rs h4, ?_⟩
          dsimp only [evalCfg, prependTwos, encR, rTokSym]
          execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, encR, rTokSym]
        execute
      | s4 =>
        exfalso
        exact hv rs ⟨rfl, rfl⟩
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependTwos, encR, rTokSym]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, lTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym]
          execute
        | s1 =>
          simp only [stepMacro] at h
          cases hR : notHeadS4 R
          · rw [hR] at h; simp at h
          · rw [hR] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_rA_of_notHeadS4 1 ls R hR, ?_⟩
            dsimp only [evalCfg, prependTwos, encL, lTokSym]
            execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
          execute
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependTwos, encR, rTokSym]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, encR, rTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
          execute
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym]
          execute
        | s2 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_rA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    exact reach_sweepRB_none R k L h
  | rA =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r rs =>
      cases r with
      | s2 => simp [stepMacro] at h
      | s3 => simp [stepMacro] at h
      | s4 => exact absurd ⟨rfl, rfl⟩ (hv rs)
      | s1 =>
        cases rs with
        | nil => simp [stepMacro, notHeadS4] at h
        | cons r2 rs2 =>
          cases r2 with
          | s1 => simp [stepMacro, notHeadS4] at h
          | s2 => simp [stepMacro, notHeadS4] at h
          | s3 => simp [stepMacro, notHeadS4] at h
          | s4 =>
            refine ⟨evalCfg (.rA, k + 1, L, .s4 :: rs2), ?_,
              by simp [step, evalCfg, encR, rTokSym, target_tm]⟩
            dsimp only [evalCfg, prependTwos, encR, rTokSym]
            execute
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
        | s1 =>
          cases R with
          | nil => simp [stepMacro, notHeadS4] at h
          | cons r rs =>
            cases r with
            | s1 => simp [stepMacro, notHeadS4] at h
            | s2 => simp [stepMacro, notHeadS4] at h
            | s3 => simp [stepMacro, notHeadS4] at h
            | s4 =>
              refine ⟨evalCfg (.rA, 1, ls, .s4 :: rs), ?_,
                by simp [step, evalCfg, encR, rTokSym, target_tm]⟩
              dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
              execute
  | lB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t _ =>
        cases t <;> simp [stepMacro] at h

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

end BusyBeaver.M_1RB2RA3LB4LAHHH_2LA0RB1LA2RB0RA
