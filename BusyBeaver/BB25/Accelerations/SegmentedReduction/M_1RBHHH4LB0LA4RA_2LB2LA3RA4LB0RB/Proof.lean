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
# Busy Beaver Machine `1RB---4LB0LA4RA_2LB2LA3RA4LB0RB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---4LB0LA4RA_2LB2LA3RA4LB0RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH4LB0LA4RA_2LB2LA3RA4LB0RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---4LB0LA4RA_2LB2LA3RA4LB0RB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 0, 2 => some (some 1, Stmt.write 4 Dir.left)
  | 0, 3 => some (some 0, Stmt.write 0 Dir.left)
  | 0, 4 => some (some 0, Stmt.write 4 Dir.right)
  | 1, 0 => some (some 1, Stmt.write 2 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 2 => some (some 0, Stmt.write 3 Dir.right)
  | 1, 3 => some (some 1, Stmt.write 4 Dir.left)
  | 1, 4 => some (some 1, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#02 (1RB---4LB0LA4RA_2LB2LA3RA4LB0RB,
  m_1rbhhh4lb0la4ra_2lb2la3ra4lb0rb)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Left half-tape alphabet `{0, 1, 3, 4}` (`2` never appears on `L`). -/
inductive LTok where
  | s0
  | s1
  | s3
  | s4
deriving DecidableEq, Repr

/-- Right half-tape alphabet `{0, 2, 4}` (`1` and `3` never appear on `R`). -/
inductive RTok where
  | s0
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
  | .s0 => 0
  | .s1 => 1
  | .s3 => 3
  | .s4 => 4

def rTokSym : RTok → Fin 5
  | .s0 => 0
  | .s2 => 2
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

def notHeadS1 : List LTok → Bool
  | .s1 :: _ => false
  | _ => true

/-- Structural validity predicate excluding immediate halting `(.lA, 0, .s1 :: _, _)`. -/
def ValidSeg (s : SegState) : Prop :=
  s.1 = .lA → s.2.1 = 0 → notHeadS1 s.2.2.1 = true

/-- Two-region left half-tape: leading `4^k` register `.reg [4] k` + `{0, 1, 3, 4}` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [4] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{0, 2, 4}` `.finWord`. -/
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

theorem noFactor_2_prependFours (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([2] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([2] : List (Fin 5)) (prependFours k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne ([2] : List (Fin 5)) (4 : Fin 5) _ ih 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_2_encL :
    ∀ L : List LTok, WordRunStack.NoFactor ([2] : List (Fin 5)) (encL L)
  | [] => WordRunStack.noFactor_default ([2] : List (Fin 5)) 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_2_encL rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne ([2] : List (Fin 5)) _ _ ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL ([2] : List (Fin 5))
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_2_prependFours s.2.1 _ (noFactor_2_encL s.2.2.1))

theorem noFactor_1_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([1] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default ([1] : List (Fin 5)) 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_1_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne ([1] : List (Fin 5)) _ _ ih 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR ([1] : List (Fin 5))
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

theorem valid_non_lA {m : SegMode} (hm : m ≠ .lA) (k : ℕ) (L : List LTok) (R : List RTok) :
    ValidSeg (m, k, L, R) :=
  fun h _ => absurd h hm

theorem valid_lA_of_notHeadS1 (L : List LTok) (R : List RTok) (h : notHeadS1 L = true) :
    ValidSeg (.lA, 0, L, R) :=
  fun _ _ => h

def s₀ : SegState := (.rB, 0, [.s1], [])

theorem valid_s₀ : ValidSeg s₀ := valid_non_lA (by decide) 0 [.s1] []

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependFours, encL, encR, lTokSym]
  execute

def rightMode : Bool → SegMode
  | true => .rB
  | false => .rA

/-- Full-list rightward sweep across `{0, 2, 4}^*` in `.rB` (`true`) and `.rA` (`false`)
    accumulating `4^k` into `.reg [4] k` until turnaround into `.lB`. -/
def sweepRight : Bool → ℕ → List LTok → List RTok → SegState
  | true,  k, L, []        => (.lB, k, L, [.s2])
  | false, k, L, []        => (.lB, 0, .s1 :: pushFoursL k L, [.s2])
  | true,  k, L, .s0 :: rs => (.lB, k, L, .s2 :: rs)
  | false, k, L, .s0 :: rs => sweepRight true 0 (.s1 :: pushFoursL k L) rs
  | true,  k, L, .s2 :: rs => sweepRight false 0 (.s3 :: pushFoursL k L) rs
  | false, k, L, .s2 :: rs => (.lB, k, L, .s4 :: rs)
  | true,  k, L, .s4 :: rs => sweepRight true 0 (.s0 :: pushFoursL k L) rs
  | false, k, L, .s4 :: rs => sweepRight false (k + 1) L rs

theorem valid_sweepRight : ∀ (R : List RTok) (isB : Bool) (k : ℕ) (L : List LTok),
    ValidSeg (sweepRight isB k L R) := by
  intro R
  induction R with
  | nil =>
    intro isB k L
    cases isB <;> exact valid_non_lA (by decide) _ _ _
  | cons r rs ih =>
    intro isB k L
    cases isB <;> cases r
    · exact ih true 0 (.s1 :: pushFoursL k L)
    · exact valid_non_lA (by decide) _ _ _
    · exact ih false (k + 1) L
    · exact valid_non_lA (by decide) _ _ _
    · exact ih false 0 (.s3 :: pushFoursL k L)
    · exact ih true 0 (.s0 :: pushFoursL k L)

theorem reach_sweepRight (R : List RTok) : ∀ (isB : Bool) (k : ℕ) (L : List LTok),
    (evalCfg (rightMode isB, k, L, R)) [target_tm]⊢⁺ evalCfg (sweepRight isB k L R) := by
  induction R with
  | nil =>
    intro isB k L
    cases isB
    · dsimp only [sweepRight, rightMode, evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
      rw [encL_pushFoursL]
      execute
    · dsimp only [sweepRight, rightMode, evalCfg, encR, rTokSym]
      execute
  | cons r rs ih =>
    intro isB k L
    cases isB <;> cases r
    · dsimp only [rightMode, sweepRight]
      have h1 : (evalCfg (.rA, k, L, .s0 :: rs)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s1 :: pushFoursL k L, rs) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        rw [encL_pushFoursL]
        execute
      exact stepPlus_trans h1 (ih true 0 (.s1 :: pushFoursL k L))
    · dsimp only [sweepRight, rightMode, evalCfg, encR, rTokSym]
      execute
    · dsimp only [rightMode, sweepRight]
      have h1 : (evalCfg (.rA, k, L, .s4 :: rs)) [target_tm]⊢⁺ evalCfg (.rA, k + 1, L, rs) := by
        dsimp only [evalCfg, prependFours, encR, rTokSym]
        execute
      exact stepPlus_trans h1 (ih false (k + 1) L)
    · dsimp only [sweepRight, rightMode, evalCfg, encR, rTokSym]
      execute
    · dsimp only [rightMode, sweepRight]
      have h1 : (evalCfg (.rB, k, L, .s2 :: rs)) [target_tm]⊢⁺
          evalCfg (.rA, 0, .s3 :: pushFoursL k L, rs) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        rw [encL_pushFoursL]
        execute
      exact stepPlus_trans h1 (ih false 0 (.s3 :: pushFoursL k L))
    · dsimp only [rightMode, sweepRight]
      have h1 : (evalCfg (.rB, k, L, .s4 :: rs)) [target_tm]⊢⁺
          evalCfg (.rB, 0, .s0 :: pushFoursL k L, rs) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        rw [encL_pushFoursL]
        execute
      exact stepPlus_trans h1 (ih true 0 (.s0 :: pushFoursL k L))

/-- Full-list leftward `.lB` sweep across `{0, 3}^*` runs. -/
def sweepLB : List LTok → List RTok → Option SegState
  | [], R => some (.lB, 0, [], .s2 :: R)
  | .s0 :: ls, R => sweepLB ls (.s2 :: R)
  | .s1 :: ls, R => if notHeadS1 ls then some (.lA, 0, ls, .s2 :: R) else none
  | .s3 :: ls, R => sweepLB ls (.s4 :: R)
  | .s4 :: ls, R => some (.rB, 0, .s0 :: ls, R)

theorem step_sweepLB (L : List LTok) : ∀ (R : List RTok),
    (∀ s', sweepLB L R = some s' →
      ValidSeg s' ∧ ((evalCfg (.lB, 0, L, R)) [target_tm]⊢⁺ evalCfg s')) ∧
    (sweepLB L R = none →
      ∃ cfg', ((evalCfg (.lB, 0, L, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) := by
  induction L with
  | nil =>
    intro R
    refine ⟨?_, fun h => by simp [sweepLB] at h⟩
    intro s' hs
    simp only [sweepLB, Option.some.injEq] at hs
    subst hs
    refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
    dsimp only [evalCfg, prependFours, encL, encR, rTokSym]
    execute
  | cons t ls ih =>
    intro R
    cases t with
    | s0 =>
      have h1 : (evalCfg (.lB, 0, .s0 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lB, 0, ls, .s2 :: R) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        execute
      exact ⟨fun s' hs => ⟨((ih (.s2 :: R)).1 s' hs).1, stepPlus_trans h1 ((ih (.s2 :: R)).1 s'
        hs).2⟩,
        fun hn => let ⟨c, hc, hh⟩ := (ih (.s2 :: R)).2 hn; ⟨c, stepPlus_trans h1 hc, hh⟩⟩
    | s1 =>
      cases hL : notHeadS1 ls
      · refine ⟨fun s' hs => by simp [sweepLB, hL] at hs, fun _ => ?_⟩
        cases ls with
        | nil => simp [notHeadS1] at hL
        | cons t2 ls2 =>
          cases t2 with
          | s0 => simp [notHeadS1] at hL
          | s3 => simp [notHeadS1] at hL
          | s4 => simp [notHeadS1] at hL
          | s1 =>
            refine ⟨evalCfg (.lA, 0, .s1 :: ls2, .s2 :: R), ?_,
              by simp [step, evalCfg, prependFours, encL, lTokSym, target_tm]⟩
            dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
            execute
      · refine ⟨?_, fun hn => by simp [sweepLB, hL] at hn⟩
        intro s' hs
        simp only [sweepLB, hL, ite_true, Option.some.injEq] at hs
        subst hs
        refine ⟨valid_lA_of_notHeadS1 ls (.s2 :: R) hL, ?_⟩
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        execute
    | s3 =>
      have h1 : (evalCfg (.lB, 0, .s3 :: ls, R)) [target_tm]⊢⁺ evalCfg (.lB, 0, ls, .s4 :: R) := by
        dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
        execute
      exact ⟨fun s' hs => ⟨((ih (.s4 :: R)).1 s' hs).1, stepPlus_trans h1 ((ih (.s4 :: R)).1 s'
        hs).2⟩,
        fun hn => let ⟨c, hc, hh⟩ := (ih (.s4 :: R)).2 hn; ⟨c, stepPlus_trans h1 hc, hh⟩⟩
    | s4 =>
      refine ⟨?_, fun h => by simp [sweepLB] at h⟩
      intro s' hs
      simp only [sweepLB, Option.some.injEq] at hs
      subst hs
      refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encL, lTokSym]
      execute

def stepMacro : SegState → Option SegState
  | (.rB, k, L, R) => some (sweepRight true k L R)
  | (.rA, k, L, R) => some (sweepRight false k L R)
  | (.lB, k + 1, L, R) => some (.rB, 0, .s0 :: pushFoursL k L, R)
  | (.lB, 0, L, R) => sweepLB L R
  | (.lA, k + 1, L, R) => some (.rA, k + 1, L, R)
  | (.lA, 0, [], R) => some (.rB, 0, [.s1], R)
  | (.lA, 0, .s0 :: ls, R) => some (.rB, 0, .s1 :: ls, R)
  | (.lA, 0, .s1 :: _, _) => none
  | (.lA, 0, .s3 :: ls, R) =>
      if notHeadS1 ls then some (.lA, 0, ls, .s0 :: R) else none
  | (.lA, 0, .s4 :: ls, R) => some (.rA, 1, ls, R)

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepRight R true k L, reach_sweepRight R true k L⟩
  | rA =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepRight R false k L, reach_sweepRight R false k L⟩
  | lB =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours, encL, lTokSym]
      rw [encL_pushFoursL]
      execute
    | zero =>
      exact (step_sweepLB L R).1 s' h
  | lA =>
    cases k with
    | succ k' =>
      simp only [stepMacro, Option.some.injEq] at h
      subst h
      refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
      dsimp only [evalCfg, prependFours]
      execute
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h
        subst h
        refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
        dsimp only [evalCfg, prependFours, encL, lTokSym]
        execute
      | cons t ls =>
        cases t with
        | s0 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute
        | s1 => simp [stepMacro] at h
        | s3 =>
          simp only [stepMacro] at h
          cases hL : notHeadS1 ls
          · rw [hL] at h; simp at h
          · rw [hL] at h
            simp only [ite_true, Option.some.injEq] at h
            subst h
            refine ⟨valid_lA_of_notHeadS1 ls (.s0 :: R) hL, ?_⟩
            dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
            execute
        | s4 =>
          simp only [stepMacro, Option.some.injEq] at h
          subst h
          refine ⟨valid_non_lA (by decide) _ _ _, ?_⟩
          dsimp only [evalCfg, prependFours, encL, lTokSym]
          execute

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | rB => simp [stepMacro] at h
  | rA => simp [stepMacro] at h
  | lB =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero => exact (step_sweepLB L R).2 h
  | lA =>
    cases k with
    | succ _ => simp [stepMacro] at h
    | zero =>
      have hv' := hv rfl rfl
      cases L with
      | nil => simp [stepMacro] at h
      | cons t ls =>
        cases t with
        | s0 => simp [stepMacro] at h
        | s1 => simp [notHeadS1] at hv'
        | s3 =>
          cases ls with
          | nil => simp [stepMacro, notHeadS1] at h
          | cons t2 ls2 =>
            cases t2 with
            | s0 => simp [stepMacro, notHeadS1] at h
            | s3 => simp [stepMacro, notHeadS1] at h
            | s4 => simp [stepMacro, notHeadS1] at h
            | s1 =>
              refine ⟨evalCfg (.lA, 0, .s1 :: ls2, .s0 :: R), ?_,
                by simp [step, evalCfg, prependFours, encL, lTokSym, target_tm]⟩
              dsimp only [evalCfg, prependFours, encL, lTokSym, encR, rTokSym]
              execute
        | s4 => simp [stepMacro] at h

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

end BusyBeaver.M_1RBHHH4LB0LA4RA_2LB2LA3RA4LB0RB
