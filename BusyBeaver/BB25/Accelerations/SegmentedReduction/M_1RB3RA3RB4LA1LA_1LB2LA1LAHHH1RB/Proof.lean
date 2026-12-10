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
# Busy Beaver Machine `1RB3RA3RB4LA1LA_1LB2LA1LA---1RB` — `has_segmented_reduction`
(`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB3RA3RB4LA1LA_1LB2LA1LA---1RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB3RA3RB4LA1LA_1LB2LA1LAHHH1RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB3RA3RB4LA1LA_1LB2LA1LA---1RB`. -/
def target_tm : Machine (Fin 5) (Fin 2)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 3 Dir.right)
  | 0, 2 => some (some 1, Stmt.write 3 Dir.right)
  | 0, 3 => some (some 0, Stmt.write 4 Dir.left)
  | 0, 4 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 2 Dir.left)
  | 1, 2 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 3 => none
  | 1, 4 => some (some 1, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

local notation "zB" => ListBlank (Fin 5)

private theorem zDh5 : (default : zB).head = 0 := rfl
private theorem zDt5 : (default : zB).tail = default := rfl

/-- Four head/direction modes of `BB(2,5):#13 (1RB3RA3RB4LA1LA_1LB2LA1LA---1RB,
  m_1rb3ra3rb4la1la_1lb2la1lahhh1rb)`. -/
inductive SegMode where
  | lA
  | lB
  | rA
  | rB
deriving DecidableEq, Repr

/-- Active non-blank left half-tape alphabet `{1, 3}` (`2` and `4` never appear on `L`). -/
inductive LTok where
  | s1
  | s3
deriving DecidableEq, Repr

/-- Active non-blank right half-tape alphabet `{1, 2, 4}` (`3` never appears on `R`). -/
inductive RTok where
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
  | .s3 => 3

def rTokSym : RTok → Fin 5
  | .s1 => 1
  | .s2 => 2
  | .s4 => 4

def lTokWord (t : LTok) : List (Fin 5) := [lTokSym t]

def rTokWord (t : RTok) : List (Fin 5) := [rTokSym t]

def prependThrees : ℕ → zB → zB
  | 0, t => t
  | k + 1, t => (3 : Fin 5) >> prependThrees k t

theorem prependThrees_cons_three : ∀ (k : ℕ) (t : zB),
    prependThrees k ((3 : Fin 5) >> t) = prependThrees (k + 1) t
  | 0, _ => rfl
  | k + 1, t => congrArg ((3 : Fin 5) >> ·) (prependThrees_cons_three k t)

def encL : List LTok → zB
  | [] => default
  | t :: ts => lTokSym t >> encL ts

def encR : List RTok → zB
  | [] => default
  | t :: ts => rTokSym t >> encR ts

def pushThreesL : ℕ → List LTok → List LTok
  | 0, L => L
  | k + 1, L => .s3 :: pushThreesL k L

theorem encL_pushThreesL : ∀ (k : ℕ) (L : List LTok),
    encL (pushThreesL k L) = prependThrees k (encL L)
  | 0, _ => rfl
  | k + 1, L => congrArg ((3 : Fin 5) >> ·) (encL_pushThreesL k L)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Immediate halting configuration detector (`q = 1` reading `3` on `L`). -/
def isHaltingLB : SegState → Bool
  | (.lB, _ + 1, _, _) => true
  | (.lB, 0, .s3 :: _, _) => true
  | _ => false

/-- Structural validity predicate excluding immediate halting `B3` configurations. -/
def ValidSeg (s : SegState) : Prop :=
  isHaltingLB s = false

/-- Two-region left half-tape: leading `3^k` register `.reg [3] k` + `{1, 3}^*` `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.reg [3] s.2.1, .finWord (s.2.2.1.map lTokWord)]

/-- Right half-tape `{1, 2, 4}^*` `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 5)) :=
  [.finWord (s.2.2.2.map rTokWord)]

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
    evalSegmentedHalf (segsL s) = prependThrees s.2.1 (encL s.2.2.1) := by
  rcases s with ⟨_, k, L, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([3] : List (Fin 5)) ^ k) +> evalSegmentedHalf [.finWord (L.map lTokWord)] = _
  rw [evalSegmentedHalf_lTok, threes_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rcases s with ⟨_, _, _, R⟩
  exact evalSegmentedHalf_rTok R

theorem noFactor_2_prependThrees (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor ([2] : List (Fin 5)) t) :
    WordRunStack.NoFactor ([2] : List (Fin 5)) (prependThrees k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [2] 3 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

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
      exact noFactor_2_prependThrees s.2.1 _ (noFactor_2_encL s.2.2.1))

theorem noFactor_3_encR :
    ∀ R : List RTok, WordRunStack.NoFactor ([3] : List (Fin 5)) (encR R)
  | [] => WordRunStack.noFactor_default [3] 0 (by decide) (by decide)
  | t :: rest => by
    have ih := noFactor_3_encR rest
    cases t <;>
      exact WordRunStack.noFactor_cons_of_nth_ne [3] _ _ ih 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [3]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_3_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

def evalCfg (s : SegState) : Cfg (Fin 5) (Fin 2) :=
  let Lb := prependThrees s.2.1 (encL s.2.2.1)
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

theorem valid_s₀ : ValidSeg s₀ := rfl

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 5) (Fin 2)) = ((default : zB) {{(0 : Fin 2)}}> (default : zB))
    := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependThrees, encL, encR, lTokSym]
  execute

/-- Drains `k` inner `3`s from `prependThrees` onto `R` as `.s4` tokens. -/
def drainThreesR : ℕ → List RTok → List RTok
  | 0, R => R
  | k + 1, R => drainThreesR k (.s4 :: R)

theorem reach_drainThreesR : ∀ (k m : ℕ) (L : List LTok) (R : List RTok),
    (evalCfg (.lA, k + m, L, R)) [target_tm]⊢* evalCfg (.lA, m, L, drainThreesR k R)
  | 0, m, L, R => by
    rw [Nat.zero_add]
    exact ⟨0, rfl⟩
  | k + 1, m, L, R => by
    have h1 : (evalCfg (.lA, (k + 1) + m, L, R)) [target_tm]⊢⁺
        evalCfg (.lA, k + m, L, .s4 :: R) := by
      rw [Nat.succ_add]
      dsimp only [evalCfg, prependThrees, encR, rTokSym]
      execute
    exact stepPlus_stepStar (ReachesPlus.trans_star h1 (reach_drainThreesR k m L (.s4 :: R)))

/-- Full-list leftward `A`-sweep transducing `[3, 3, 1]` crystal blocks into `[4, 1, 4]` on `R`. -/
def sweepLA : ℕ → List LTok → List RTok → SegState
  | k, [], R =>
    match k with
    | 0 => (.rB, 0, [.s1], R)
    | k' + 1 => (.rB, 0, [.s1], drainThreesR (k' + 1) R)
  | k, .s3 :: ls, R => sweepLA (k + 1) ls R
  | k, .s1 :: ls, R =>
    match k with
    | 0 => (.rA, 1, ls, R)
    | 1 => (.rA, 1, ls, .s4 :: R)
    | k' + 2 => sweepLA 0 ls (.s4 :: .s1 :: .s4 :: drainThreesR k' R)

theorem valid_sweepLA (L : List LTok) : ∀ (k : ℕ) (R : List RTok),
    ValidSeg (sweepLA k L R) := by
  induction L with
  | nil =>
    intro k R
    cases k <;> rfl
  | cons t ls ih =>
    intro k R
    cases t with
    | s3 => exact ih (k + 1) R
    | s1 =>
      rcases k with _ | _ | k'
      · rfl
      · rfl
      · exact ih 0 (.s4 :: .s1 :: .s4 :: drainThreesR k' R)

theorem reach_sweepLA (L : List LTok) : ∀ (k : ℕ) (R : List RTok),
    (evalCfg (.lA, k, L, R)) [target_tm]⊢⁺ evalCfg (sweepLA k L R) := by
  induction L with
  | nil =>
    intro k R
    cases k with
    | zero =>
      dsimp only [sweepLA, evalCfg, prependThrees, encL, lTokSym]
      execute
    | succ k' =>
      dsimp only [sweepLA]
      have hd : (evalCfg (.lA, (k' + 1) + 0, [], R)) [target_tm]⊢*
          evalCfg (.lA, 0, [], drainThreesR (k' + 1) R) :=
        reach_drainThreesR (k' + 1) 0 [] R
      rw [Nat.add_zero] at hd
      have h0 : (evalCfg (.lA, 0, [], drainThreesR (k' + 1) R)) [target_tm]⊢⁺
          evalCfg (.rB, 0, [.s1], drainThreesR (k' + 1) R) := by
        dsimp only [evalCfg, prependThrees, encL, lTokSym]
        execute
      exact ReachesStar.trans_plus hd h0
  | cons t ls ih =>
    intro k R
    cases t with
    | s3 =>
      dsimp only [sweepLA]
      have heq : evalCfg (.lA, k, .s3 :: ls, R) = evalCfg (.lA, k + 1, ls, R) := by
        simp only [evalCfg, encL, lTokSym, prependThrees_cons_three]
      rw [heq]
      exact ih (k + 1) R
    | s1 =>
      rcases k with _ | _ | k'
      · dsimp only [sweepLA, evalCfg, prependThrees, encL, lTokSym]
        execute
      · dsimp only [sweepLA, evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        execute
      · change (evalCfg (.lA, k' + 2, .s1 :: ls, R)) [target_tm]⊢⁺
            evalCfg (sweepLA 0 ls (.s4 :: .s1 :: .s4 :: drainThreesR k' R))
        have hd : (evalCfg (.lA, k' + 2, .s1 :: ls, R)) [target_tm]⊢*
            evalCfg (.lA, 2, .s1 :: ls, drainThreesR k' R) :=
          reach_drainThreesR k' 2 (.s1 :: ls) R
        have h5 : (evalCfg (.lA, 2, .s1 :: ls, drainThreesR k' R)) [target_tm]⊢⁺
            evalCfg (.lA, 0, ls, .s4 :: .s1 :: .s4 :: drainThreesR k' R) := by
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        exact stepPlus_trans (ReachesStar.trans_plus hd h5)
          (ih 0 (.s4 :: .s1 :: .s4 :: drainThreesR k' R))

/-- Full-list rightward `B`-sweep transducing `4^*` and `[1, 4, 4]`/`[4, 1, 4]` crystal blocks into
  `[1, 3, 3]` on `L`. -/
def sweepRB1 : Bool → List LTok → List RTok → SegState
  | false, L, [] => (.lA, 0, L, [.s2, .s1])
  | false, L, .s1 :: rs => sweepRB1 true L rs
  | false, L, .s2 :: rs => (.lA, 0, .s1 :: L, .s1 :: rs)
  | false, L, .s4 :: rs => sweepRB1 false (.s1 :: L) rs
  | true, L, [] => (.lA, 0, .s1 :: L, [.s2])
  | true, L, .s1 :: rs => (.lA, 0, .s1 :: L, .s2 :: .s1 :: rs)
  | true, L, .s2 :: rs => (.lA, 0, .s1 :: L, .s2 :: .s2 :: rs)
  | true, L, .s4 :: rs => sweepRB1 false (.s3 :: .s3 :: L) rs

theorem valid_sweepRB1 (R : List RTok) : ∀ (b : Bool) (L : List LTok),
    ValidSeg (sweepRB1 b L R) := by
  induction R with
  | nil =>
    intro b L
    cases b <;> rfl
  | cons r rs ih =>
    intro b L
    cases b <;> cases r <;> try rfl
    · exact ih true L
    · exact ih false (.s1 :: L)
    · exact ih false (.s3 :: .s3 :: L)

theorem reach_sweepRB1 (R : List RTok) :
    (∀ L : List LTok,
      (evalCfg (.rB, 0, .s1 :: L, R)) [target_tm]⊢⁺ evalCfg (sweepRB1 false L R)) ∧
    (∀ L : List LTok,
      (evalCfg (.lA, 0, .s1 :: L, .s2 :: R)) [target_tm]⊢* evalCfg (sweepRB1 true L R)) := by
  induction R with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro L
      dsimp only [sweepRB1, evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
      execute
    · intro L
      exact ⟨0, rfl⟩
  | cons r rs ih =>
    refine ⟨?_, ?_⟩
    · intro L
      cases r with
      | s1 =>
        dsimp only [sweepRB1]
        have h1 : (evalCfg (.rB, 0, .s1 :: L, .s1 :: rs)) [target_tm]⊢⁺
            evalCfg (.lA, 0, .s1 :: L, .s2 :: rs) := by
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        exact ReachesPlus.trans_star h1 (ih.2 L)
      | s2 =>
        dsimp only [sweepRB1, evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
        execute
      | s4 =>
        dsimp only [sweepRB1]
        have h1 : (evalCfg (.rB, 0, .s1 :: L, .s4 :: rs)) [target_tm]⊢⁺
            evalCfg (.rB, 0, .s1 :: .s1 :: L, rs) := by
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        exact stepPlus_trans h1 (ih.1 (.s1 :: L))
    · intro L
      cases r with
      | s1 => exact ⟨0, rfl⟩
      | s2 => exact ⟨0, rfl⟩
      | s4 =>
        dsimp only [sweepRB1]
        have h3 : (evalCfg (.lA, 0, .s1 :: L, .s2 :: .s4 :: rs)) [target_tm]⊢⁺
            evalCfg (.rB, 0, .s1 :: .s3 :: .s3 :: L, rs) := by
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]
          execute
        exact stepPlus_stepStar (stepPlus_trans h3 (ih.1 (.s3 :: .s3 :: L)))

def stepRB : List LTok → List RTok → Option SegState
  | .s1 :: ls, R => some (sweepRB1 false ls R)
  | [], [] => some (.lB, 0, [], [.s1])
  | [], .s1 :: rs => some (.lA, 0, [], .s2 :: rs)
  | [], .s2 :: rs => some (.lA, 0, [], .s1 :: rs)
  | [], .s4 :: rs => some (sweepRB1 false [] rs)
  | .s3 :: _, [] => none
  | .s3 :: ls, .s1 :: rs => some (.lA, 0, .s3 :: ls, .s2 :: rs)
  | .s3 :: ls, .s2 :: rs => some (.lA, 0, .s3 :: ls, .s1 :: rs)
  | .s3 :: ls, .s4 :: rs => some (sweepRB1 false (.s3 :: ls) rs)

def stepMacro : SegState → Option SegState
  | (.lA, k, L, R) => some (sweepLA k L R)
  | (.rB, k, L, R) => stepRB (pushThreesL k L) R
  | (.rA, k, L, []) => some (.rB, 0, .s1 :: pushThreesL k L, [])
  | (.rA, k, L, .s1 :: rs) => some (.rA, k + 1, L, rs)
  | (.rA, k, L, .s2 :: rs) => some (.rB, k + 1, L, rs)
  | (.rA, k, L, .s4 :: rs) => some (.lA, k, L, .s1 :: rs)
  | (.lB, 0, [], R) => some (.lB, 0, [], .s1 :: R)
  | (.lB, 0, .s1 :: ls, R) => some (.lA, 0, ls, .s2 :: R)
  | (.lB, _, _, _) => none

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact ⟨valid_sweepLA L k R, reach_sweepLA L k R⟩
  | rB =>
    dsimp only [stepMacro] at h
    have heq : evalCfg (.rB, k, L, R) = evalCfg (.rB, 0, pushThreesL k L, R) := by
      simp only [evalCfg, prependThrees, encL_pushThreesL]
    rw [heq]
    cases hL₀ : pushThreesL k L with
    | nil =>
      rw [hL₀] at h
      cases R with
      | nil =>
        simp only [stepRB, Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, encR, rTokSym]; execute
      | cons r rs =>
        cases r with
        | s1 =>
          simp only [stepRB, Option.some.injEq] at h; subst h
          refine ⟨rfl, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, encR, rTokSym]; execute
        | s2 =>
          simp only [stepRB, Option.some.injEq] at h; subst h
          refine ⟨rfl, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, encR, rTokSym]; execute
        | s4 =>
          simp only [stepRB, Option.some.injEq] at h; subst h
          refine ⟨valid_sweepRB1 rs false [], ?_⟩
          have h1 : (evalCfg (.rB, 0, [], .s4 :: rs)) [target_tm]⊢⁺
              evalCfg (.rB, 0, [.s1], rs) := by
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]; execute
          exact stepPlus_trans h1 ((reach_sweepRB1 rs).1 [])
    | cons t ls =>
      rw [hL₀] at h
      cases t with
      | s1 =>
        simp only [stepRB, Option.some.injEq] at h; subst h
        exact ⟨valid_sweepRB1 R false ls, (reach_sweepRB1 R).1 ls⟩
      | s3 =>
        cases R with
        | nil => simp [stepRB] at h
        | cons r rs =>
          cases r with
          | s1 =>
            simp only [stepRB, Option.some.injEq] at h; subst h
            refine ⟨rfl, ?_⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]; execute
          | s2 =>
            simp only [stepRB, Option.some.injEq] at h; subst h
            refine ⟨rfl, ?_⟩
            dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]; execute
          | s4 =>
            simp only [stepRB, Option.some.injEq] at h; subst h
            refine ⟨valid_sweepRB1 rs false (.s3 :: ls), ?_⟩
            have h1 : (evalCfg (.rB, 0, .s3 :: ls, .s4 :: rs)) [target_tm]⊢⁺
                evalCfg (.rB, 0, .s1 :: .s3 :: ls, rs) := by
              dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]; execute
            exact stepPlus_trans h1 ((reach_sweepRB1 rs).1 (.s3 :: ls))
  | rA =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at h; subst h
      refine ⟨rfl, ?_⟩
      dsimp only [evalCfg, prependThrees, encL, lTokSym, encR]
      rw [encL_pushThreesL]; execute
    | cons r rs =>
      cases r with
      | s1 =>
        simp only [stepMacro, Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_⟩
        dsimp only [evalCfg, prependThrees, encR, rTokSym]; execute
      | s2 =>
        simp only [stepMacro, Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_⟩
        dsimp only [evalCfg, prependThrees, encR, rTokSym]; execute
      | s4 =>
        simp only [stepMacro, Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_⟩
        dsimp only [evalCfg, prependThrees, encR, rTokSym]; execute
  | lB =>
    cases k with
    | succ _ => simp [ValidSeg, isHaltingLB] at hv
    | zero =>
      cases L with
      | nil =>
        simp only [stepMacro, Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_⟩
        dsimp only [evalCfg, prependThrees, encL, encR, rTokSym]; execute
      | cons t ls =>
        cases t with
        | s1 =>
          simp only [stepMacro, Option.some.injEq] at h; subst h
          refine ⟨rfl, ?_⟩
          dsimp only [evalCfg, prependThrees, encL, lTokSym, encR, rTokSym]; execute
        | s3 => simp [ValidSeg, isHaltingLB] at hv

theorem step_none_halts (s : SegState) (hv : ValidSeg s) (h : stepMacro s = none) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  rcases s with ⟨m, k, L, R⟩
  cases m with
  | lA => simp [stepMacro] at h
  | rA =>
    cases R with
    | nil => simp [stepMacro] at h
    | cons r _ => cases r <;> simp [stepMacro] at h
  | lB =>
    cases k with
    | succ _ => simp [ValidSeg, isHaltingLB] at hv
    | zero =>
      cases L with
      | nil => simp [stepMacro] at h
      | cons t _ =>
        cases t with
        | s1 => simp [stepMacro] at h
        | s3 => simp [ValidSeg, isHaltingLB] at hv
  | rB =>
    dsimp only [stepMacro] at h
    have heq : evalCfg (.rB, k, L, R) = evalCfg (.rB, 0, pushThreesL k L, R) := by
      simp only [evalCfg, prependThrees, encL_pushThreesL]
    rw [heq]
    cases hL₀ : pushThreesL k L with
    | nil =>
      rw [hL₀] at h
      cases R with
      | nil => simp [stepRB] at h
      | cons r _ => cases r <;> simp [stepRB] at h
    | cons t ls =>
      rw [hL₀] at h
      cases t with
      | s1 => simp [stepRB] at h
      | s3 =>
        cases R with
        | cons r _ => cases r <;> simp [stepRB] at h
        | nil =>
          refine ⟨evalCfg (.lB, 0, .s3 :: ls, [.s1]), ?_,
            by simp [step, evalCfg, prependThrees, encL, lTokSym, target_tm]⟩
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

end BusyBeaver.M_1RB3RA3RB4LA1LA_1LB2LA1LAHHH1RB
