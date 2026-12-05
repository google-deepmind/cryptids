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
# Busy Beaver Machine `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter
open BusyBeaver

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Four directed boundary modes of `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE`. -/
inductive SegMode where
  | mRA
  | mRAE
  | mLD1
  | mLD0
deriving DecidableEq, Repr

/-- Four right-tape zero-run tokens: `r0 = [1]`, `r1 = [0, 1]`, `r2 = [0, 0, 1]`, `r3 = [0, 0, 0, 1]`. -/
inductive RTok where
  | r0
  | r1
  | r2
  | r3
deriving DecidableEq, Repr

/-- Seven-state right-to-left parity DFA (+ rejecting `sBad`) certifying `NoFactor [0, 0, 0, 0, 1]` on `R`. -/
inductive RState where
  | sG
  | sS3
  | sA
  | sE
  | sA0
  | sA00
  | sA000
  | sBad
deriving DecidableEq, Repr

/-- Left codeword (`false ↦ [1]`, `true ↦ [0, 1]` outward from the head). -/
def lWord : Bool → List (Fin 2)
  | false => [1]
  | true => [0, 1]

/-- Right codeword (`r0 ↦ [1]`, `r1 ↦ [0, 1]`, `r2 ↦ [0, 0, 1]`, `r3 ↦ [0, 0, 0, 1]`). -/
def rWord : RTok → List (Fin 2)
  | .r0 => [1]
  | .r1 => [0, 1]
  | .r2 => [0, 0, 1]
  | .r3 => [0, 0, 0, 1]

/-- Prepends `k` leading `1` bits (`false` tokens) onto a left token stack. -/
def oneRuns : ℕ → List Bool → List Bool
  | 0, Ls => Ls
  | k + 1, Ls => false :: oneRuns k Ls

/-- Encodes a left token list onto `ListBlank (Fin 2)`. -/
def encL : List Bool → zB
  | [] => default
  | false :: rest => (1 : Fin 2) >> encL rest
  | true :: rest => (0 : Fin 2) >> (1 : Fin 2) >> encL rest

/-- Encodes a right token list onto `ListBlank (Fin 2)`. -/
def encR : List RTok → zB
  | [] => default
  | .r0 :: rest => (1 : Fin 2) >> encR rest
  | .r1 :: rest => (0 : Fin 2) >> (1 : Fin 2) >> encR rest
  | .r2 :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR rest
  | .r3 :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR rest

/-- Right-to-left DFA transition on a single right token. -/
def dfaStep : RTok → RState → RState
  | .r0, .sG => .sG
  | .r1, .sG => .sG
  | .r2, .sG => .sG
  | .r3, .sG => .sS3
  | .r1, .sS3 => .sA
  | .r0, .sA => .sA0
  | .r1, .sA => .sE
  | .r1, .sE => .sA
  | .r0, .sA0 => .sA00
  | .r1, .sA0 => .sE
  | .r0, .sA00 => .sA000
  | .r1, .sA00 => .sG
  | .r2, .sA00 => .sG
  | .r3, .sA00 => .sS3
  | .r1, .sA000 => .sA
  | _, _ => .sBad

/-- Evaluates the right-to-left parity DFA over `Rs : List RTok`. -/
def evalR : List RTok → RState
  | [] => .sG
  | r :: rest => dfaStep r (evalR rest)

/-- Structural left-stack invariant forbidding adjacent `true :: true` (no interior `010`). -/
def validL : List Bool → Bool
  | [] => true
  | [true] => true
  | true :: false :: rest => validL rest
  | true :: true :: _ => false
  | false :: rest => validL rest

/-- Boundary invariant for `L` in `.mRA` and `.mLD1`: empty, `[1]`, or starting with `1, 1`. -/
def isRAL : List Bool → Bool
  | [] => true
  | [false] => true
  | false :: false :: _ => true
  | _ => false

/-- Boundary invariant for `Ls` in `.mRAE` (with `k = 3`): either `[]` (`^111`) or `true :: _` (`L'' 10111`). -/
def isRAELS : List Bool → Bool
  | [] => true
  | true :: _ => true
  | false :: _ => false

/-- Checks whether `Rs` begins with `[r0, r0]` (`11`). -/
def startsWith00 : List RTok → Bool
  | .r0 :: .r0 :: _ => true
  | _ => false

/-- Checks whether `Rs` begins with `r1` (`01`). -/
def startsWith1 : List RTok → Bool
  | .r1 :: _ => true
  | _ => false

/-- Allowed right DFA states in `.mRA`: every accepting state except `.sE`. -/
def isRARState : RState → Bool
  | .sBad => false
  | .sE => false
  | _ => true

/-- Allowed right DFA states in `.mLD1`: `.sG` or `.sA00`. -/
def isLD1RState : RState → Bool
  | .sG => true
  | .sA00 => true
  | _ => false

abbrev SegState := SegMode × ℕ × List Bool × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Mode-specific validity invariant over `(m, k, Ls, Rs)`. -/
def validMode (m : SegMode) (k : ℕ) (Ls : List Bool) (Rs : List RTok) : Bool :=
  match m with
  | .mRA => isRAL (oneRuns k Ls) && isRARState (evalR Rs)
  | .mRAE => (k == 3) && isRAELS Ls && (evalR Rs == .sE)
  | .mLD1 => (k == 0) && isRAL Ls && startsWith00 Rs && isLD1RState (evalR Rs)
  | .mLD0 => (k == 0) && startsWith1 Rs && (evalR Rs == .sG)

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg (s : SegState) : Prop :=
  validL s.2.2.1 = true ∧ validMode s.1 s.2.1 s.2.2.1 s.2.2.2 = true

/-- Two-region left half-tape: leading `[1]^k` sweep run `.reg` plus `{[1], [0, 1]}` stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lWord)]

/-- Right half-tape `{[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]}` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map rWord)]

theorem one_pow_encL :
    ∀ (k : ℕ) (Ls : List Bool), (([1] : List (Fin 2)) ^ k) +> encL Ls = encL (oneRuns k Ls)
  | 0, Ls => by simp [oneRuns]
  | k + 1, Ls => by
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc, one_pow_encL k Ls]
    rfl

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List Bool, evalSegmentedHalf [.finWord (Ls.map lWord)] = encL Ls
  | [] => by simp [encL, evalSegmentedHalf, evalSegRegion]
  | b :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases b <;> rfl

theorem evalSegmentedHalf_rWord :
    ∀ Rs : List RTok, evalSegmentedHalf [.finWord (Rs.map rWord)] = encR Rs
  | [] => by simp [encR, evalSegmentedHalf, evalSegRegion]
  | r :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases r <;> rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL (oneRuns s.2.1 s.2.2.1) := by
  rcases s with ⟨_, k, Ls, _⟩
  have h1 := evalSegmentedHalf_lWord Ls
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, one_pow_encL]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR s.2.2.2 := by
  rcases s with ⟨_, _, _, Rs⟩
  exact evalSegmentedHalf_rWord Rs

theorem noFactor_001_encL :
    ∀ Ls : List Bool, WordRunStack.NoFactor [0, 0, 1] (encL Ls)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | false :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ (noFactor_001_encL rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | true :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> encL rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ (noFactor_001_encL rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_001_encL (oneRuns s.2.1 s.2.2.1))

theorem noFactor_00001_encR :
    ∀ Rs : List RTok, WordRunStack.NoFactor [0, 0, 0, 0, 1] (encR Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | .r0 :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encR rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .r1 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encR rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .r2 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encR rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h01 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h01 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .r3 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encR rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h01 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h001 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h001 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_00001_encR s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encL (oneRuns s.2.1 s.2.2.1)
  let Rb := encR s.2.2.2
  match s.1 with
  | .mRA => ((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb
  | .mRAE => ((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb
  | .mLD1 => Lb <{{(3 : Fin 6)}} Rb
  | .mLD0 => Lb <{{(3 : Fin 6)}} Rb

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mRA =>
    refine ⟨0, .id [1, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView, ListBlank.append]))
  | mRAE =>
    refine ⟨0, .id [1, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView, ListBlank.append]))
  | mLD1 =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mLD0 =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

/-- Initial segmented state reached at step `10` from the blank tape. -/
def s₀ : SegState := (.mRA, 1, [], [.r0, .r0])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨rfl, rfl⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, oneRuns, encL, encR]
  execute

/-- Prepends a `0` bit onto a left token list starting with `[]` or `false :: _`. -/
def pushZeroL : List Bool → List Bool
  | [] => []
  | false :: rest => true :: rest
  | true :: rest => true :: rest

theorem validL_oneRuns (k : ℕ) (Ls : List Bool) (hL : validL Ls = true) :
    validL (oneRuns k Ls) = true := by
  induction k with
  | zero => exact hL
  | succ _ ih => exact ih

theorem isRAL_oneRuns_succ (k : ℕ) (Ls : List Bool) (h : isRAL (oneRuns k Ls) = true) :
    isRAL (oneRuns (k + 1) Ls) = true := by
  rcases k with _ | k
  · rcases Ls with _ | ⟨_ | _, _⟩ <;> simp_all [oneRuns, isRAL]
  · simp [oneRuns, isRAL]

theorem isRAL_oneRuns_add2 (k : ℕ) (Ls : List Bool) :
    isRAL (oneRuns (k + 2) Ls) = true := by
  simp [oneRuns, isRAL]

theorem zero_cons_encL (Ls : List Bool) (h : isRAL Ls = true) :
    (0 : Fin 2) >> encL Ls = encL (pushZeroL Ls) := by
  rcases Ls with _ | ⟨_ | _, rest⟩
  · simp [encL, pushZeroL]
  · rfl
  · simp [isRAL] at h

theorem validL_pushZeroL (Ls : List Bool) (hL : validL Ls = true) (hRAL : isRAL Ls = true) :
    validL (pushZeroL Ls) = true := by
  rcases Ls with _ | ⟨_ | _, _ | ⟨_ | _, rest⟩⟩
  · rfl
  · rfl
  · exact hL
  · simp [isRAL] at hRAL
  · simp [isRAL] at hRAL
  · simp [isRAL] at hRAL
  · simp [isRAL] at hRAL

-- Atomic multi-step machine rules (independent of `Lb` / `Rb`!)

theorem raw_RA_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_RA_010 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_RA_0101 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}>
      ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  exact stepPlus_trans (raw_RA_010 Lb ((1 : Fin 2) >> Rb))
    (raw_RA_1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) Rb)

theorem raw_RA_00 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (Lb <{{(3 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_RA_011 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (Lb <{{(3 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) := by
  execute

theorem raw_D1_combined (Rb : zB) :
    (((1 : Fin 2) >> default) <{{(3 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_RAE_35_base (Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}>
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_RAE_35_ext (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}>
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_LD_empty (Rb : zB) :
    ((default : zB) <{{(3 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_LD_1_R0 (Rb : zB) :
    (((1 : Fin 2) >> default) <{{(3 : Fin 6)}} ((0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_LD_11 (Lb Rb : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(3 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_LD_110 (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(3 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) := by
  execute

theorem raw_LD_101_R0 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(3 : Fin 6)}} ((0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_LD_10_halt (Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> default) <{{(3 : Fin 6)}} Rb) [target_tm]⊢⁺
      ((default : zB) <{{(2 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

/-- Inductive rightward `RA`-sweep over `Rs : List RTok` (consuming leading `r0 = [1]` tokens into `k`). -/
def stepRALoop (k : ℕ) (Ls : List Bool) : List RTok → SegState
  | [] => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1])
  | .r0 :: Rs' => stepRALoop (k + 1) Ls Rs'
  | .r1 :: [] => (.mRA, 2, pushZeroL (oneRuns k Ls), [])
  | .r1 :: .r0 :: [] => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1])
  | .r1 :: .r0 :: .r0 :: Rs' => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1, .r1] ++ Rs')
  | .r1 :: .r0 :: .r1 :: Rs' => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1, .r2] ++ Rs')
  | .r1 :: .r0 :: .r2 :: Rs' => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1, .r3] ++ Rs')
  | .r1 :: .r0 :: .r3 :: Rs' => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1, .r3] ++ Rs')
  | .r1 :: .r1 :: Rs' => (.mRA, 3, pushZeroL (oneRuns k Ls), Rs')
  | .r1 :: .r2 :: Rs' => (.mRA, 2, pushZeroL (oneRuns k Ls), .r1 :: Rs')
  | .r1 :: .r3 :: Rs' => (.mRA, 2, pushZeroL (oneRuns k Ls), .r2 :: Rs')
  | .r2 :: Rs' => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1, .r0] ++ Rs')
  | .r3 :: Rs' => (.mLD1, 0, oneRuns k Ls, [.r0, .r0, .r1, .r1] ++ Rs')

theorem reach_RA_sweep (Rs : List RTok) (k : ℕ) (Ls : List Bool)
    (hL : validL Ls = true)
    (hRAL : isRAL (oneRuns k Ls) = true)
    (hR : isRARState (evalR Rs) = true) :
    ValidSeg (stepRALoop k Ls Rs) ∧
      ((evalCfg (.mRA, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepRALoop k Ls Rs)) := by
  induction Rs generalizing k with
  | nil =>
    refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
    · simp [stepRALoop, validMode, hRAL, startsWith00, isLD1RState, evalR, dfaStep]
    · dsimp only [stepRALoop, evalCfg, oneRuns, encR]
      have h0 := raw_RA_00 (encL (oneRuns k Ls)) default
      simpa only [zero_cons_default] using h0
  | cons r Rs' ih =>
    cases r with
    | r0 =>
      have hR' : isRARState (evalR Rs') = true := by
        simp only [evalR] at hR
        revert hR
        generalize evalR Rs' = st
        cases st <;> decide
      have hRAL' := isRAL_oneRuns_succ k Ls hRAL
      rcases ih (k + 1) hRAL' hR' with ⟨hv', hstep'⟩
      refine ⟨hv', stepPlus_trans ?_ hstep'⟩
      dsimp only [evalCfg, oneRuns, encL, encR]
      exact raw_RA_1 (encL (oneRuns k Ls)) (encR Rs')
    | r1 =>
      rcases Rs' with _ | ⟨t2, Rs2⟩
      · refine ⟨⟨validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL, ?_⟩, ?_⟩
        · simp [stepRALoop, validMode, isRAL_oneRuns_add2 0, isRARState, evalR]
        · dsimp only [stepRALoop, evalCfg, oneRuns, encL, encR]
          rw [← zero_cons_encL (oneRuns k Ls) hRAL]
          have h0 := raw_RA_010 (encL (oneRuns k Ls)) default
          simpa only [zero_cons_default] using h0
      · cases t2 with
        | r0 =>
          rcases Rs2 with _ | ⟨t3, Rs3⟩
          · refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
            · simp [stepRALoop, validMode, hRAL, startsWith00, isLD1RState, evalR, dfaStep]
            · dsimp only [stepRALoop, evalCfg, oneRuns, encR]
              have h0 := raw_RA_011 (encL (oneRuns k Ls)) default
              simpa only [zero_cons_default] using h0
          · cases t3 with
            | r0 =>
              refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
              · simp only [stepRALoop, validMode, beq_self_eq_true, Bool.true_and, hRAL,
                  startsWith00, List.cons_append, List.nil_append, evalR]
                simp only [evalR] at hR
                revert hR
                generalize evalR Rs3 = st
                cases st <;> decide
              · dsimp only [stepRALoop, evalCfg, oneRuns, List.cons_append, List.nil_append, encR]
                exact raw_RA_011 (encL (oneRuns k Ls)) ((1 : Fin 2) >> encR Rs3)
            | r1 =>
              refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
              · simp only [stepRALoop, validMode, beq_self_eq_true, Bool.true_and, hRAL,
                  startsWith00, List.cons_append, List.nil_append, evalR]
                simp only [evalR] at hR
                revert hR
                generalize evalR Rs3 = st
                cases st <;> decide
              · dsimp only [stepRALoop, evalCfg, oneRuns, List.cons_append, List.nil_append, encR]
                exact raw_RA_011 (encL (oneRuns k Ls)) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rs3)
            | r2 =>
              refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
              · simp only [stepRALoop, validMode, beq_self_eq_true, Bool.true_and, hRAL,
                  startsWith00, List.cons_append, List.nil_append, evalR]
                simp only [evalR] at hR
                revert hR
                generalize evalR Rs3 = st
                cases st <;> decide
              · dsimp only [stepRALoop, evalCfg, oneRuns, List.cons_append, List.nil_append, encR]
                exact raw_RA_011 (encL (oneRuns k Ls)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR Rs3)
            | r3 =>
              exfalso
              simp only [evalR] at hR
              revert hR
              generalize evalR Rs3 = st
              cases st <;> decide
        | r1 =>
          refine ⟨⟨validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL, ?_⟩, ?_⟩
          · simp only [stepRALoop, validMode, isRAL_oneRuns_add2 1, Bool.true_and]
            simp only [evalR] at hR
            revert hR
            generalize evalR Rs2 = st
            cases st <;> decide
          · dsimp only [stepRALoop, evalCfg, oneRuns, encL, encR]
            rw [← zero_cons_encL (oneRuns k Ls) hRAL]
            exact raw_RA_0101 (encL (oneRuns k Ls)) (encR Rs2)
        | r2 =>
          refine ⟨⟨validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL, ?_⟩, ?_⟩
          · simp only [stepRALoop, validMode, isRAL_oneRuns_add2 0, Bool.true_and, evalR]
            simp only [evalR] at hR
            revert hR
            generalize evalR Rs2 = st
            cases st <;> decide
          · dsimp only [stepRALoop, evalCfg, oneRuns, encL, encR]
            rw [← zero_cons_encL (oneRuns k Ls) hRAL]
            exact raw_RA_010 (encL (oneRuns k Ls)) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rs2)
        | r3 =>
          refine ⟨⟨validL_pushZeroL (oneRuns k Ls) (validL_oneRuns k Ls hL) hRAL, ?_⟩, ?_⟩
          · simp only [stepRALoop, validMode, isRAL_oneRuns_add2 0, Bool.true_and, evalR]
            simp only [evalR] at hR
            revert hR
            generalize evalR Rs2 = st
            cases st <;> decide
          · dsimp only [stepRALoop, evalCfg, oneRuns, encL, encR]
            rw [← zero_cons_encL (oneRuns k Ls) hRAL]
            exact raw_RA_010 (encL (oneRuns k Ls)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR Rs2)
    | r2 =>
      refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
      · simp only [stepRALoop, validMode, beq_self_eq_true, Bool.true_and, hRAL,
          startsWith00, List.cons_append, List.nil_append, evalR]
        simp only [evalR] at hR
        revert hR
        generalize evalR Rs' = st
        cases st <;> decide
      · dsimp only [stepRALoop, evalCfg, oneRuns, List.cons_append, List.nil_append, encR]
        exact raw_RA_00 (encL (oneRuns k Ls)) ((1 : Fin 2) >> encR Rs')
    | r3 =>
      refine ⟨⟨validL_oneRuns k Ls hL, ?_⟩, ?_⟩
      · simp only [stepRALoop, validMode, beq_self_eq_true, Bool.true_and, hRAL,
          startsWith00, List.cons_append, List.nil_append, evalR]
        simp only [evalR] at hR
        revert hR
        generalize evalR Rs' = st
        cases st <;> decide
      · dsimp only [stepRALoop, evalCfg, oneRuns, List.cons_append, List.nil_append, encR]
        exact raw_RA_00 (encL (oneRuns k Ls)) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rs')

theorem step_RA_sound (k : ℕ) (Ls : List Bool) (Rs : List RTok)
    (hv : ValidSeg (.mRA, k, Ls, Rs)) :
    ValidSeg (stepRALoop k Ls Rs) ∧
      ((evalCfg (.mRA, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepRALoop k Ls Rs)) := by
  rcases hv with ⟨hL, hM⟩
  simp only [validMode, Bool.and_eq_true] at hM
  exact reach_RA_sweep Rs k Ls hL hM.1 hM.2

/-- Macro-step from `.mRAE`. -/
def stepRAE (Ls : List Bool) (Rs : List RTok) : SegState :=
  match Rs with
  | .r1 :: .r1 :: Rs2 =>
    let dst := if evalR Rs2 == .sE then SegMode.mRAE else SegMode.mRA
    (dst, 3, true :: false :: false :: Ls, Rs2)
  | .r1 :: .r0 :: .r1 :: Rs3 =>
    match Ls with
    | [] => (.mRA, 2, [true, false, false, false], .r1 :: Rs3)
    | _ :: Ls'' => (.mRA, 2, true :: false :: false :: false :: false :: Ls'', .r1 :: Rs3)
  | _ => (.mRA, 2, [], [])

theorem step_RAE_sound (k : ℕ) (Ls : List Bool) (Rs : List RTok)
    (hv : ValidSeg (.mRAE, k, Ls, Rs)) :
    ValidSeg (stepRAE Ls Rs) ∧
      ((evalCfg (.mRAE, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepRAE Ls Rs)) := by
  rcases hv with ⟨hL, hM⟩
  simp only [validMode, Bool.and_eq_true, beq_iff_eq] at hM
  rcases hM with ⟨⟨rfl, hELS⟩, hRE⟩
  rcases Rs with _ | ⟨t0, Rs1⟩
  · simp [evalR] at hRE
  · cases t0 with
    | r0 =>
      exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs1 = st; cases st <;> decide
    | r2 =>
      exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs1 = st; cases st <;> decide
    | r3 =>
      exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs1 = st; cases st <;> decide
    | r1 =>
      rcases Rs1 with _ | ⟨t1, Rs2⟩
      · simp [evalR, dfaStep] at hRE
      · cases t1 with
        | r2 =>
          exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs2 = st; cases st <;> decide
        | r3 =>
          exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs2 = st; cases st <;> decide
        | r1 =>
          have hLnew : validL (true :: false :: false :: Ls) = true := hL
          have hstep :
              ((evalCfg (.mRAE, 3, Ls, .r1 :: .r1 :: Rs2)) [target_tm]⊢⁺
                evalCfg (if evalR Rs2 == .sE then SegMode.mRAE else SegMode.mRA,
                  3, true :: false :: false :: Ls, Rs2)) := by
            have h0 := raw_RA_0101 (encL (oneRuns 3 Ls)) (encR Rs2)
            split <;> exact h0
          refine ⟨⟨hLnew, ?_⟩, hstep⟩
          dsimp only [stepRAE]
          split
          · rename_i heq
            simp only [beq_iff_eq] at heq
            simp [validMode, isRAELS, heq]
          · rename_i hne
            simp only [beq_iff_eq] at hne
            simp only [validMode, isRAL_oneRuns_add2 1, Bool.true_and]
            simp only [evalR] at hRE
            revert hRE hne
            generalize evalR Rs2 = st
            cases st <;> decide
        | r0 =>
          rcases Rs2 with _ | ⟨t2, Rs3⟩
          · simp [evalR, dfaStep] at hRE
          · cases t2 with
            | r0 =>
              exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs3 = st; cases st <;> decide
            | r2 =>
              exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs3 = st; cases st <;> decide
            | r3 =>
              exfalso; simp only [evalR] at hRE; revert hRE; generalize evalR Rs3 = st; cases st <;> decide
            | r1 =>
              have hRnew : isRARState (evalR (.r1 :: Rs3)) = true := by
                simp only [evalR] at hRE ⊢
                revert hRE
                generalize evalR Rs3 = st
                cases st <;> decide
              rcases Ls with _ | ⟨b, Ls''⟩
              · refine ⟨⟨rfl, by simp [stepRAE, validMode, isRAL_oneRuns_add2 0, hRnew]⟩, ?_⟩
                dsimp only [stepRAE, evalCfg, oneRuns, encL, encR]
                exact raw_RAE_35_base (encR Rs3)
              · cases b with
                | false => simp [isRAELS] at hELS
                | true =>
                  have hL'' : validL Ls'' = true := by
                    rcases Ls'' with _ | ⟨_ | _, _⟩ <;> simp_all [validL]
                  refine ⟨⟨hL'', by simp [stepRAE, validMode, isRAL_oneRuns_add2 0, hRnew]⟩, ?_⟩
                  dsimp only [stepRAE, evalCfg, oneRuns, encL, encR]
                  exact raw_RAE_35_ext (encL Ls'') (encR Rs3)

/-- Macro-step from `.mLD1`. -/
def stepLD1 (Ls : List Bool) (Rs : List RTok) : SegState :=
  match Ls with
  | [] => (.mRA, 1, [], Rs)
  | [false] =>
    match Rs with
    | .r0 :: .r0 :: Rs' =>
      let dst := if evalR (.r1 :: Rs') == .sE then SegMode.mRAE else SegMode.mRA
      (dst, 3, [], .r1 :: Rs')
    | _ => (.mRA, 1, [], Rs)
  | false :: false :: Ls' => (.mLD0, 0, Ls', .r1 :: Rs)
  | _ => (.mRA, 1, [], Rs)

theorem step_LD1_sound (k : ℕ) (Ls : List Bool) (Rs : List RTok)
    (hv : ValidSeg (.mLD1, k, Ls, Rs)) :
    ValidSeg (stepLD1 Ls Rs) ∧
      ((evalCfg (.mLD1, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepLD1 Ls Rs)) := by
  rcases hv with ⟨hL, hM⟩
  simp only [validMode, Bool.and_eq_true, beq_iff_eq] at hM
  rcases hM with ⟨⟨⟨rfl, hRAL⟩, h00⟩, hR⟩
  rcases Ls with _ | ⟨b0, Ls1⟩
  · refine ⟨⟨rfl, ?_⟩, ?_⟩
    · simp only [stepLD1, validMode, oneRuns, isRAL, Bool.true_and]
      revert hR; generalize evalR Rs = st; cases st <;> decide
    · dsimp only [stepLD1, evalCfg, oneRuns, encL]
      exact raw_LD_empty (encR Rs)
  · cases b0 with
    | true => simp [isRAL] at hRAL
    | false =>
      rcases Ls1 with _ | ⟨b1, Ls2⟩
      · rcases Rs with _ | ⟨t0, _ | ⟨t1, Rs'⟩⟩
        · simp [startsWith00] at h00
        · simp [startsWith00] at h00
        · cases t0 with
          | r1 | r2 | r3 => simp [startsWith00] at h00
          | r0 =>
            cases t1 with
            | r1 | r2 | r3 => simp [startsWith00] at h00
            | r0 =>
              have hstep :
                  ((evalCfg (.mLD1, 0, [false], .r0 :: .r0 :: Rs')) [target_tm]⊢⁺
                    evalCfg (if evalR (.r1 :: Rs') == .sE then SegMode.mRAE else SegMode.mRA,
                      3, [], .r1 :: Rs')) := by
                have h0 := raw_D1_combined (encR Rs')
                split <;> exact h0
              refine ⟨⟨rfl, ?_⟩, hstep⟩
              dsimp only [stepLD1]
              split
              · rename_i heq
                simp only [beq_iff_eq] at heq
                simp [validMode, isRAELS, heq]
              · rename_i hne
                simp only [beq_iff_eq] at hne
                simp only [validMode, isRAL_oneRuns_add2 1, Bool.true_and]
                simp only [evalR] at hR hne ⊢
                revert hR hne
                generalize evalR Rs' = st
                cases st <;> decide
      · cases b1 with
        | true => simp [isRAL] at hRAL
        | false =>
          refine ⟨⟨hL, ?_⟩, ?_⟩
          · simp only [stepLD1, validMode, beq_self_eq_true, Bool.true_and, startsWith1, evalR]
            revert hR; generalize evalR Rs = st; cases st <;> decide
          · dsimp only [stepLD1, evalCfg, oneRuns, encL, encR]
            exact raw_LD_11 (encL Ls2) (encR Rs)

/-- Macro-step from `.mLD0` (`none` iff `Ls = [true]`, reaching the halt at `C0`). -/
def stepLD0 (Ls : List Bool) (Rs : List RTok) : Option SegState :=
  match Ls, Rs with
  | [], _ => some (.mRA, 1, [], Rs)
  | [false], .r1 :: Rs' => some (.mRA, 1, [], .r0 :: Rs')
  | [true], _ => none
  | false :: false :: Ls', _ => some (.mLD0, 0, Ls', .r1 :: Rs)
  | true :: false :: Ls', .r1 :: Rs' => some (.mLD0, 0, Ls', .r1 :: .r2 :: Rs')
  | false :: true :: Ls', .r1 :: Rs' => some (.mRA, 2, Ls', .r0 :: Rs')
  | _, _ => none

theorem step_LD0_sound (k : ℕ) (Ls : List Bool) (Rs : List RTok) (s' : SegState)
    (hv : ValidSeg (.mLD0, k, Ls, Rs)) (h : stepLD0 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mLD0, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hL, hM⟩
  simp only [validMode, Bool.and_eq_true, beq_iff_eq] at hM
  rcases hM with ⟨⟨rfl, h1⟩, hRG⟩
  rcases Rs with _ | ⟨t0, Rs'⟩
  · simp [startsWith1] at h1
  · cases t0 with
    | r0 | r2 | r3 => simp [startsWith1] at h1
    | r1 =>
      rcases Ls with _ | ⟨b0, Ls1⟩
      · simp only [stepLD0, Option.some.injEq] at h; subst h
        refine ⟨⟨rfl, by simp [validMode, oneRuns, isRAL, isRARState, hRG]⟩, ?_⟩
        dsimp only [evalCfg, oneRuns, encL]
        exact raw_LD_empty (encR (.r1 :: Rs'))
      · cases b0 with
        | false =>
          rcases Ls1 with _ | ⟨b1, Ls2⟩
          · simp only [stepLD0, Option.some.injEq] at h; subst h
            refine ⟨⟨rfl, ?_⟩, ?_⟩
            · simp only [validMode, oneRuns, isRAL, Bool.true_and, evalR]
              simp only [evalR] at hRG
              revert hRG; generalize evalR Rs' = st; cases st <;> decide
            · dsimp only [evalCfg, oneRuns, encL, encR]
              exact raw_LD_1_R0 ((1 : Fin 2) >> encR Rs')
          · cases b1 with
            | false =>
              simp only [stepLD0, Option.some.injEq] at h; subst h
              refine ⟨⟨hL, ?_⟩, ?_⟩
              · dsimp only [validMode, startsWith1]
                rw [evalR, hRG]
                rfl
              · dsimp only [evalCfg, oneRuns, encL, encR]
                exact raw_LD_11 (encL Ls2) (encR (.r1 :: Rs'))
            | true =>
              simp only [stepLD0, Option.some.injEq] at h; subst h
              have hL2 : validL Ls2 = true := by
                rcases Ls2 with _ | ⟨_ | _, _⟩ <;> simp_all [validL]
              refine ⟨⟨hL2, ?_⟩, ?_⟩
              · simp only [validMode, isRAL_oneRuns_add2 0, Bool.true_and, evalR]
                simp only [evalR] at hRG
                revert hRG; generalize evalR Rs' = st; cases st <;> decide
              · dsimp only [evalCfg, oneRuns, encL, encR]
                exact raw_LD_101_R0 (encL Ls2) ((1 : Fin 2) >> encR Rs')
        | true =>
          rcases Ls1 with _ | ⟨b1, Ls2⟩
          · simp [stepLD0] at h
          · cases b1 with
            | true => simp [validL] at hL
            | false =>
              simp only [stepLD0, Option.some.injEq] at h; subst h
              refine ⟨⟨hL, ?_⟩, ?_⟩
              · simp only [validMode, beq_self_eq_true, Bool.true_and, startsWith1, evalR]
                simp only [evalR] at hRG
                revert hRG; generalize evalR Rs' = st; cases st <;> decide
              · dsimp only [evalCfg, oneRuns, encL, encR]
                exact raw_LD_110 (encL Ls2) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rs')

theorem step_LD0_halts (k : ℕ) (Ls : List Bool) (Rs : List RTok)
    (hv : ValidSeg (.mLD0, k, Ls, Rs)) (h : stepLD0 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mLD0, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨hL, hM⟩
  simp only [validMode, Bool.and_eq_true, beq_iff_eq] at hM
  rcases hM with ⟨⟨rfl, h1⟩, _⟩
  rcases Rs with _ | ⟨t0, Rs'⟩
  · simp [startsWith1] at h1
  · cases t0 with
    | r0 | r2 | r3 => simp [startsWith1] at h1
    | r1 =>
      rcases Ls with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩
      · simp [stepLD0] at h
      · simp [stepLD0] at h
      · simp [stepLD0] at h
      · simp [stepLD0] at h
      · refine ⟨(default : zB) <{{(2 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR (.r1 :: Rs')),
          raw_LD_10_halt (encR (.r1 :: Rs')), ?_⟩
        simp [step, target_tm, default_head]
      · simp [stepLD0] at h
      · simp [validL] at hL

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mRA => some (stepRALoop s.2.1 s.2.2.1 s.2.2.2)
  | .mRAE => some (stepRAE s.2.2.1 s.2.2.2)
  | .mLD1 => some (stepLD1 s.2.2.1 s.2.2.2)
  | .mLD0 => stepLD0 s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mRA =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_RA_sound k Ls Rs hv
  | mRAE =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_RAE_sound k Ls Rs hv
  | mLD1 =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_LD1_sound k Ls Rs hv
  | mLD0 => exact step_LD0_sound k Ls Rs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, k, Ls, Rs⟩
    cases m with
    | mRA => simp [stepMacro] at hsm
    | mRAE => simp [stepMacro] at hsm
    | mLD1 => simp [stepMacro] at hsm
    | mLD0 =>
      rcases step_LD0_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem is_segmented_cryptid_tm : IsSegmentedCryptid target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mRA, .mRAE, .mLD1, .mLD0], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE
