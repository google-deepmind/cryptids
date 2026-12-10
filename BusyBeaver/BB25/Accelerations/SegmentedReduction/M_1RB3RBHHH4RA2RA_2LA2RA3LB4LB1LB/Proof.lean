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
# Busy Beaver Machine `1RB3RB---4RA2RA_2LA2RA3LB4LB1LB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB3RB---4RA2RA_2LA2RA3LB4LB1LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3RBHHH4RA2RA_2LA2RA3LB4LB1LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB3RB---4RA2RA_2LA2RA3LB4LB1LB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 3 Dir.right)
  | 0, 2 => none
  | 0, 3 => some (some 0, Stmt.write 4 Dir.right)
  | 0, 4 => some (some 0, Stmt.write 2 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.right)
  | 1, 2 => some (some 1, Stmt.write 3 Dir.left)
  | 1, 3 => some (some 1, Stmt.write 4 Dir.left)
  | 1, 4 => some (some 1, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Three head/direction modes of `BB(2,5):#31 (1RB3RB---4RA2RA_2LA2RA3LB4LB1LB,
  m_1rb3rbhhh4ra2ra_2la2ra3lb4lb1lb)` (`lA` boundary bounces macro-eliminated). -/
inductive SegMode where
  | rA
  | rB
  | lB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{2, 3, 4}` (`1` never appears on `L`). -/
inductive LTok where
  | s2
  | s3
  | s4
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{1, 3, 4}` (`2` never appears on `R`). -/
inductive RTok where
  | s1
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
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s1 => 1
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

/-- Every state in `SegState` is valid (`True`) because `2 ∉ RTok` and `B` has no undefined
  transitions. -/
def ValidSeg (_ : SegState) : Prop := True

/-- Two-region left half-tape: leading `2^k` register `.reg [2] k` + `{2, 3, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [2] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{1, 3, 4}` `.finWord`. -/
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

theorem noFactor_1_prependTwos (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([1] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([1] : List (Fin 5)) (prependTwos k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [1] 2 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_1_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([1] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default [1] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_1_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [1] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_1_prependTwos s.2.1 _ (noFactor_1_encL s.2.2.1))

theorem noFactor_2_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([2] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [2] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_2_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [2] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [2]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_2_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := prependTwos s.2.1 (encL s.2.2.1)
  let Rb := encR s.2.2.2
  match s.1 with
  | .rA => Lb {{(0 : Fin 2)}}> Rb
  | .rB => Lb {{(1 : Fin 2)}}> Rb
  | .lB => Lb <{{(1 : Fin 2)}} Rb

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
  | lB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.lB, 0, [.s3], [.s3])

theorem valid_s₀ : ValidSeg s₀ := trivial

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependTwos, encL, encR, lTokSym, rTokSym]
  execute

/-- Full-list leftward `B`-sweep over `{2, 3, 4}^*` down to `default` plus 4-step left-boundary
  bounce. -/
def sweepLB : List LTok → List RTok → SegState
  | [], R => (.rA, 1, [], .s3 :: R)
  | .s2 :: ls, R => sweepLB ls (.s3 :: R)
  | .s3 :: ls, R => sweepLB ls (.s4 :: R)
  | .s4 :: ls, R => sweepLB ls (.s1 :: R)

theorem reach_sweepLB (L : List LTok) : ∀ (R : List RTok),
    (evalCfg (.lB, 0, L, R)) [target_tm]⊢⁺ evalCfg (sweepLB L R) := by
  induction L with
  | nil =>
    intro R
    dsimp only [sweepLB, evalCfg, prependTwos, encL, encR, rTokSym]
    execute
  | cons t ls ih =>
    intro R
    cases t with
    | s2 =>
      have h1 : (evalCfg (.lB, 0, .s2 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lB, 0, ls, .s3 :: R) := by
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (.s3 :: R))
    | s3 =>
      have h1 : (evalCfg (.lB, 0, .s3 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lB, 0, ls, .s4 :: R) := by
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (.s4 :: R))
    | s4 =>
      have h1 : (evalCfg (.lB, 0, .s4 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lB, 0, ls, .s1 :: R) := by
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih (.s1 :: R))

def stepMacro : SegState → Option SegState
  | (.lB, k + 1, L, R) => some (.lB, k, L, .s3 :: R)
  | (.lB, 0, L, R) => some (sweepLB L R)
  | (.rA, k, L, []) => some (.lB, 0, .s3 :: pushTwosL k L, [.s3])
  | (.rA, k, L, .s1 :: rs) => some (.rB, 0, .s3 :: pushTwosL k L, rs)
  | (.rA, k, L, .s3 :: rs) => some (.rA, 0, .s4 :: pushTwosL k L, rs)
  | (.rA, k, L, .s4 :: rs) => some (.rA, k + 1, L, rs)
  | (.rB, 0, [], []) => some (.rA, 1, [], [.s3])
  | (.rB, _ + 1, _, []) => none
  | (.rB, 0, _ :: _, []) => none
  | (.rB, k, L, .s1 :: rs) => some (.rA, k + 1, L, rs)
  | (.rB, k, L, .s3 :: rs) => some (.lB, k, L, .s4 :: rs)
  | (.rB, k, L, .s4 :: rs) => some (.lB, k, L, .s1 :: rs)

theorem segmented_step_sound (s s' : SegState) (_ : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨trivial, ?_⟩
      dsimp only [evalCfg, prependTwos, encR, rTokSym]
      execute
    | zero =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      exact ⟨trivial, reach_sweepLB L R⟩
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨trivial, ?_⟩
      dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
      rw [encL_pushTwosL]
      execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨trivial, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        rw [encL_pushTwosL]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨trivial, ?_⟩
        dsimp only [evalCfg, prependTwos, encL, lTokSym, encR, rTokSym]
        rw [encL_pushTwosL]
        execute
      | s4 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨trivial, ?_⟩
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute
  | rB =>
    cases R with
    | nil =>
      cases k with
      | succ _ => simp [stepMacro] at h
      | zero =>
        cases L with
        | cons _ _ => simp [stepMacro] at h
        | nil =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨trivial, ?_⟩
          dsimp only [evalCfg, prependTwos, encL, encR, rTokSym]
          execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨trivial, ?_⟩
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute
      | s3 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨trivial, ?_⟩
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute
      | s4 =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨trivial, ?_⟩
        dsimp only [evalCfg, prependTwos, encR, rTokSym]
        execute

theorem step_none_halts (s : SegState) (_ : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lB => cases k <;> simp [stepMacro] at h
  | rA =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r _ => cases r <;> simp [stepMacro] at h
  | rB =>
    cases R with
    | cons r _ => cases r <;> simp [stepMacro] at h
    | nil =>
      cases k with
      | succ k' =>
        refine ⟨((2 : Fin 5) >> prependTwos k' (encL L)) <{{(0 : Fin 2)}} ((2 : Fin 5) >>
          default), ?_,
          by simp [step, Turing.ListBlank.head_cons, target_tm]⟩
        dsimp only [evalCfg, prependTwos, encR]
        execute
      | zero =>
        cases L with
        | nil => simp [stepMacro] at h
        | cons t ls =>
          cases t with
          | s2 =>
            refine ⟨((2 : Fin 5) >> encL ls) <{{(0 : Fin 2)}} ((2 : Fin 5) >> default), ?_,
              by simp [step, Turing.ListBlank.head_cons, target_tm]⟩
            dsimp only [evalCfg, prependTwos, encL, lTokSym, encR]
            execute
          | s3 =>
            refine ⟨((4 : Fin 5) >> encL ls) {{(0 : Fin 2)}}> ((2 : Fin 5) >> default), ?_,
              by simp [step, Turing.ListBlank.head_cons, target_tm]⟩
            dsimp only [evalCfg, prependTwos, encL, lTokSym, encR]
            execute
          | s4 =>
            refine ⟨((2 : Fin 5) >> encL ls) {{(0 : Fin 2)}}> ((2 : Fin 5) >> default), ?_,
              by simp [step, Turing.ListBlank.head_cons, target_tm]⟩
            dsimp only [evalCfg, prependTwos, encL, lTokSym, encR]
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
    ⟨[.rA, .rB, .lB], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB3RBHHH4RA2RA_2LA2RA3LB4LB1LB
