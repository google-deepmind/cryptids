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
# Busy Beaver Machine `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LCHHH_1LD0LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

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

/-- Two directed boundary modes of `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`: `A>` and `<C`. -/
inductive SegMode where
  | mA
  | mC
deriving DecidableEq, Repr

/-- Minimized 59-state head-to-tail left-tape PDA `Post*` DFA (with dead state `q11`). -/
inductive Q59 where
  | q0
  | q1
  | q2
  | q3
  | q4
  | q5
  | q6
  | q7
  | q8
  | q9
  | q10
  | q11
  | q12
  | q13
  | q14
  | q15
  | q16
  | q17
  | q18
  | q19
  | q20
  | q21
  | q22
  | q23
  | q24
  | q25
  | q26
  | q27
  | q28
  | q29
  | q30
  | q31
  | q32
  | q33
  | q34
  | q35
  | q36
  | q37
  | q38
  | q39
  | q40
  | q41
  | q42
  | q43
  | q44
  | q45
  | q46
  | q47
  | q48
  | q49
  | q50
  | q51
  | q52
  | q53
  | q54
  | q55
  | q56
  | q57
  | q58
deriving DecidableEq, Repr

/-- Left bit codeword (`false ↦ [0]`, `true ↦ [1]` outward from the head). -/
def lWord : Bool → List (Fin 2)
  | false => [0]
  | true => [1]

/-- Right token codeword (`false ↦ [1]`, `true ↦ [0, 1]` outward from the head). -/
def rWord : Bool → List (Fin 2)
  | false => [1]
  | true => [0, 1]

/-- Prepends `k` leading `1` tokens (`false`) onto a right token list. -/
def oneRuns : ℕ → List Bool → List Bool
  | 0, Rs => Rs
  | k + 1, Rs => false :: oneRuns k Rs

/-- Prepends `k` leading `0` bits (`false`) onto a left bit list. -/
def zeroRuns : ℕ → List Bool → List Bool
  | 0, Ls => Ls
  | k + 1, Ls => zeroRuns k (false :: Ls)

/-- Encodes a left bit list onto `ListBlank (Fin 2)`. -/
def encL : List Bool → zB
  | [] => default
  | false :: rest => (0 : Fin 2) >> encL rest
  | true :: rest => (1 : Fin 2) >> encL rest

/-- Encodes a right `{[1], [0, 1]}` token list onto `ListBlank (Fin 2)`. -/
def encR : List Bool → zB
  | [] => default
  | false :: rest => (1 : Fin 2) >> encR rest
  | true :: rest => (0 : Fin 2) >> (1 : Fin 2) >> encR rest

/-- `Q59` transition on left bit `0` (`false`). -/
def dfaStep0 : Q59 → Q59
  | .q0 => .q10
  | .q1 => .q12
  | .q2 => .q13
  | .q3 => .q14
  | .q4 => .q15
  | .q5 => .q16
  | .q6 => .q17
  | .q7 => .q19
  | .q8 => .q21
  | .q9 => .q23
  | .q10 => .q24
  | .q11 => .q11
  | .q12 => .q14
  | .q13 => .q15
  | .q14 => .q16
  | .q15 => .q15
  | .q16 => .q15
  | .q17 => .q27
  | .q18 => .q29
  | .q19 => .q16
  | .q20 => .q31
  | .q21 => .q27
  | .q22 => .q33
  | .q23 => .q34
  | .q24 => .q35
  | .q25 => .q36
  | .q26 => .q37
  | .q27 => .q38
  | .q28 => .q39
  | .q29 => .q41
  | .q30 => .q42
  | .q31 => .q43
  | .q32 => .q8
  | .q33 => .q44
  | .q34 => .q45
  | .q35 => .q35
  | .q36 => .q46
  | .q37 => .q47
  | .q38 => .q35
  | .q39 => .q21
  | .q40 => .q48
  | .q41 => .q49
  | .q42 => .q50
  | .q43 => .q11
  | .q44 => .q43
  | .q45 => .q52
  | .q46 => .q41
  | .q47 => .q44
  | .q48 => .q34
  | .q49 => .q15
  | .q50 => .q27
  | .q51 => .q54
  | .q52 => .q15
  | .q53 => .q55
  | .q54 => .q56
  | .q55 => .q57
  | .q56 => .q16
  | .q57 => .q16
  | .q58 => .q42

/-- `Q59` transition on left bit `1` (`true`). -/
def dfaStep1 : Q59 → Q59
  | .q0 => .q11
  | .q1 => .q11
  | .q2 => .q11
  | .q3 => .q11
  | .q4 => .q11
  | .q5 => .q11
  | .q6 => .q18
  | .q7 => .q20
  | .q8 => .q22
  | .q9 => .q20
  | .q10 => .q20
  | .q11 => .q11
  | .q12 => .q20
  | .q13 => .q20
  | .q14 => .q25
  | .q15 => .q22
  | .q16 => .q26
  | .q17 => .q28
  | .q18 => .q11
  | .q19 => .q30
  | .q20 => .q11
  | .q21 => .q32
  | .q22 => .q11
  | .q23 => .q25
  | .q24 => .q20
  | .q25 => .q11
  | .q26 => .q11
  | .q27 => .q32
  | .q28 => .q40
  | .q29 => .q20
  | .q30 => .q22
  | .q31 => .q11
  | .q32 => .q40
  | .q33 => .q11
  | .q34 => .q32
  | .q35 => .q22
  | .q36 => .q11
  | .q37 => .q11
  | .q38 => .q40
  | .q39 => .q18
  | .q40 => .q11
  | .q41 => .q32
  | .q42 => .q22
  | .q43 => .q51
  | .q44 => .q51
  | .q45 => .q40
  | .q46 => .q53
  | .q47 => .q51
  | .q48 => .q20
  | .q49 => .q40
  | .q50 => .q18
  | .q51 => .q11
  | .q52 => .q18
  | .q53 => .q11
  | .q54 => .q20
  | .q55 => .q20
  | .q56 => .q58
  | .q57 => .q32
  | .q58 => .q40

/-- Accepting states of the 59-state left-tape DFA. -/
def dfaAcc : Q59 → Bool
  | .q0 | .q6 | .q8 | .q10 | .q17 | .q21 | .q24 | .q27 | .q28 => true
  | .q30 | .q32 | .q35 | .q38 | .q39 | .q42 | .q50 | .q58 => true
  | _ => false

/-- Runs the left-tape DFA head-to-tail over a bit list. -/
def dfaRun : Q59 → List Bool → Q59
  | q, [] => q
  | q, false :: rest => dfaRun (dfaStep0 q) rest
  | q, true :: rest => dfaRun (dfaStep1 q) rest

/-- Minimal step-closed non-diagonal language-inclusion adjacency lists (`154` pairs total). -/
def dfaSubList : Q59 → List Q59
  | .q0 => []
  | .q1 => [.q51, .q53]
  | .q2 => [.q10]
  | .q3 => [.q12]
  | .q4 => [.q13, .q15, .q16]
  | .q5 => [.q14]
  | .q6 => []
  | .q7 => []
  | .q8 => [.q6, .q39]
  | .q9 => []
  | .q10 => []
  | .q11 => []
  | .q12 => [.q6, .q7, .q8, .q9, .q54, .q55]
  | .q13 => [.q24]
  | .q14 => [.q17, .q19, .q21, .q23, .q56, .q57]
  | .q15 => [.q21, .q27, .q28, .q35, .q38, .q39, .q45, .q52]
  | .q16 => [.q27, .q34, .q45, .q49]
  | .q17 => []
  | .q18 => [.q28, .q32, .q36, .q40]
  | .q19 => []
  | .q20 => [.q18, .q22, .q25, .q33, .q53]
  | .q21 => [.q17]
  | .q22 => [.q9, .q18, .q32, .q37, .q40]
  | .q23 => []
  | .q24 => []
  | .q25 => [.q28, .q30, .q32, .q58]
  | .q26 => [.q32, .q40]
  | .q27 => []
  | .q28 => []
  | .q29 => [.q8, .q39, .q46, .q48]
  | .q30 => []
  | .q31 => [.q6, .q8, .q29, .q33, .q36, .q44, .q55]
  | .q32 => [.q28]
  | .q33 => [.q8, .q23, .q29, .q47, .q48]
  | .q34 => [.q21]
  | .q35 => [.q8, .q21, .q27, .q30, .q38, .q39, .q42, .q50]
  | .q36 => [.q6, .q8, .q39, .q42]
  | .q37 => [.q8, .q48]
  | .q38 => [.q28, .q32, .q58]
  | .q39 => [.q6]
  | .q40 => [.q9, .q32]
  | .q41 => [.q21, .q27, .q34]
  | .q42 => [.q6, .q8]
  | .q43 => [.q17, .q21, .q27, .q38, .q41, .q44, .q45, .q46, .q49, .q52, .q57]
  | .q44 => [.q21, .q27, .q34, .q41, .q45]
  | .q45 => [.q27, .q28]
  | .q46 => [.q17, .q21, .q50]
  | .q47 => [.q21, .q34]
  | .q48 => [.q8, .q23]
  | .q49 => [.q27, .q38, .q45]
  | .q50 => [.q17, .q21]
  | .q51 => [.q18, .q28, .q32, .q40, .q53]
  | .q52 => [.q38, .q39]
  | .q53 => [.q18, .q28, .q32]
  | .q54 => [.q8, .q29, .q39, .q48, .q55]
  | .q55 => [.q8, .q29, .q39]
  | .q56 => [.q21, .q34, .q41, .q57]
  | .q57 => [.q21, .q41]
  | .q58 => [.q32]

/-- Sound language-inclusion certificate `L(u) ⊆ L(v)` on `Q59`. -/
def dfaSubBool (u v : Q59) : Bool :=
  (u == v) || (u == .q11) || (dfaSubList u).contains v

theorem dfaSubList_all_ok :
    ∀ u : Q59, (dfaSubList u).all (fun v =>
      (!dfaAcc u || dfaAcc v) &&
      dfaSubBool (dfaStep0 u) (dfaStep0 v) &&
      dfaSubBool (dfaStep1 u) (dfaStep1 v)) = true := by
  intro u
  cases u <;> rfl

theorem dfaSub_props (u v : Q59) (h : dfaSubBool u v = true) :
    (dfaAcc u = true → dfaAcc v = true) ∧
      dfaSubBool (dfaStep0 u) (dfaStep0 v) = true ∧
      dfaSubBool (dfaStep1 u) (dfaStep1 v) = true := by
  simp only [dfaSubBool, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | hm
  · exact ⟨id, by simp [dfaSubBool], by simp [dfaSubBool]⟩
  · exact ⟨fun ha => by simp [dfaAcc] at ha,
      by simp [dfaStep0, dfaSubBool], by simp [dfaStep1, dfaSubBool]⟩
  · have hmem : v ∈ dfaSubList u := List.contains_iff_mem.mp hm
    have hall := List.all_eq_true.mp (dfaSubList_all_ok u) v hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
    refine ⟨fun ha => ?_, hall.1.2, hall.2⟩
    rcases hall.1.1 with hf | ht
    · rw [ha] at hf; cases hf
    · exact ht

theorem dfaAcc_of_sub (u v : Q59) (Ls : List Bool)
    (hsub : dfaSubBool u v = true) (ha : dfaAcc (dfaRun u Ls) = true) :
    dfaAcc (dfaRun v Ls) = true := by
  induction Ls generalizing u v with
  | nil => exact (dfaSub_props u v hsub).1 ha
  | cons b rest ih =>
    cases b with
    | false => exact ih (dfaStep0 u) (dfaStep0 v) (dfaSub_props u v hsub).2.1 ha
    | true => exact ih (dfaStep1 u) (dfaStep1 v) (dfaSub_props u v hsub).2.2 ha

theorem dfaAcc_step0 : ∀ q : Q59, dfaAcc q = true → dfaAcc (dfaStep0 q) = true := by
  intro q
  cases q <;> decide

theorem dfaRun_q11 : ∀ Ls : List Bool, dfaRun .q11 Ls = .q11
  | [] => rfl
  | false :: rest => dfaRun_q11 rest
  | true :: rest => dfaRun_q11 rest

theorem dfa_no_111 : ∀ q : Q59, dfaStep1 (dfaStep1 (dfaStep1 q)) = .q11 := by
  intro q
  cases q <;> rfl

/-- Right-prefix start-state selector for Mode `A`. -/
def rClassA : List Bool → Q59
  | [] => .q0
  | true :: _ => .q1
  | [false] => .q2
  | false :: true :: _ => .q3
  | false :: false :: true :: _ => .q5
  | false :: false :: _ => .q4

/-- Right-prefix start-state selector for Mode `C` (`none` outside valid `C` shapes). -/
def rClassC : List Bool → Option Q59
  | [true] => some .q0
  | true :: false :: true :: _ => some .q6
  | [true, false, false] => some .q7
  | true :: false :: false :: true :: _ => some .q8
  | true :: false :: false :: false :: _ => some .q9
  | _ => none

abbrev SegState := SegMode × ℕ × List Bool × List Bool

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Closed bilateral segmented validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mA, k, Ls, Rs) => dfaAcc (dfaRun (rClassA (oneRuns k Rs)) Ls) = true
  | (.mC, k, Ls, Rs) => k = 0 ∧ ∃ qs, rClassC Rs = some qs ∧ dfaAcc (dfaRun qs Ls) = true

/-- Left half-tape: single `.finWord` bit stack (avoiding `[1, 1, 1]` under `ValidSeg`). -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map lWord)]

/-- Two-region right half-tape: leading `[1]^k` sweep run `.reg` plus `{[1], [0, 1]}` stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.2.map rWord)]

theorem one_pow_encR :
    ∀ (k : ℕ) (Rs : List Bool), (([1] : List (Fin 2)) ^ k) +> encR Rs = encR (oneRuns k Rs)
  | 0, Rs => by simp [oneRuns]
  | k + 1, Rs => by
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc, one_pow_encR k Rs]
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
    ∀ Rs : List Bool, evalSegmentedHalf [.finWord (Rs.map rWord)] = encR Rs
  | [] => by simp [encR, evalSegmentedHalf, evalSegRegion]
  | r :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases r <;> rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encL s.2.2.1 := by
  rcases s with ⟨_, _, Ls, _⟩
  exact evalSegmentedHalf_lWord Ls

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encR (oneRuns s.2.1 s.2.2.2) := by
  rcases s with ⟨_, k, _, Rs⟩
  have h1 := evalSegmentedHalf_rWord Rs
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, one_pow_encR]

theorem noFactor_111_of_dfaAcc (Ls : List Bool) (q : Q59)
    (h : dfaAcc (dfaRun q Ls) = true) :
    WordRunStack.NoFactor [1, 1, 1] (encL Ls) := by
  induction Ls generalizing q with
  | nil => exact WordRunStack.noFactor_default [1, 1, 1] 0 (by decide) (by decide)
  | cons b0 rest ih =>
    cases b0 with
    | false =>
      exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 0 _ (ih (dfaStep0 q) h) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | true =>
      have htail := ih (dfaStep1 q) h
      rcases rest with _ | ⟨b1, rest1⟩
      · exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ htail 1 (by decide)
          (by rw [WordRunStack.nth_cons_one]; simp [encL])
      · cases b1 with
        | false =>
          exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ htail 1 (by decide)
            (by rw [WordRunStack.nth_cons_one]; simp [encL, WordRunStack.nth_cons_zero])
        | true =>
          rcases rest1 with _ | ⟨b2, rest2⟩
          · exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ htail 2 (by decide)
              (by
                rw [WordRunStack.nth_cons_succ]
                simp only [encL]
                rw [WordRunStack.nth_cons_one]
                decide)
          · cases b2 with
            | false =>
              exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 _ htail 2 (by decide)
                (by
                  rw [WordRunStack.nth_cons_succ]
                  simp only [encL]
                  rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
                  decide)
            | true =>
              exfalso
              simp only [dfaRun, dfa_no_111, dfaRun_q11] at h
              cases h

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1]
    (fun s hv => by
      rw [evalSegmentedHalf_segsL]
      rcases s with ⟨m, k, Ls, Rs⟩
      cases m with
      | mA => exact noFactor_111_of_dfaAcc Ls (rClassA (oneRuns k Rs)) hv
      | mC =>
        rcases hv with ⟨_, qs, _, ha⟩
        exact noFactor_111_of_dfaAcc Ls qs ha)

theorem noFactor_001_encR :
    ∀ Rs : List Bool, WordRunStack.NoFactor [0, 0, 1] (encR Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | false :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ (noFactor_001_encR rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | true :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> encR rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 1 _ (noFactor_001_encR rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_001_encR (oneRuns s.2.1 s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encL s.2.2.1
  let Rb := encR (oneRuns s.2.1 s.2.2.2)
  match s.1 with
  | .mA => Lb {{(0 : Fin 6)}}> Rb
  | .mC => Lb <{{(2 : Fin 6)}} Rb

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
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mC =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

/-- Initial segmented state reached at step `5` from the blank tape. -/
def s₀ : SegState := (.mC, 0, [], [true])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨rfl, .q0, rfl, rfl⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, oneRuns, encL, encR]
  execute

-- Atomic multi-step machine rules (independent of `Lb` / `Rb`!)

theorem raw_A_1 (Lb Rb : zB) :
    (Lb {{(0 : Fin 6)}}> ((1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_A_empty (Lb : zB) :
    (Lb {{(0 : Fin 6)}}> (default : zB)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> default)) := by
  execute

theorem raw_A_01_end (Lb : zB) :
    (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> default)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)) := by
  execute

theorem raw_A_0101 (Lb Rb : zB) :
    (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_A_011_end (Lb : zB) :
    (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default)) := by
  execute

theorem raw_A_01101 (Lb Rb : zB) :
    (Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_A_0111 (Lb Rb : zB) :
    (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_C_0010 (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_0011_halt (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) <{{(4 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_010 (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_011 (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_000_01 (Lb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> default)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)) := by
  execute

theorem raw_C_000_01101 (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}}
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_C_000_0111 (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}}
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(2 : Fin 6)}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

-- Structural DFA-closure helper lemmas

theorem rClassA_false_sub (Rs : List Bool) :
    dfaSubBool (rClassA (false :: Rs)) (dfaStep0 (rClassA Rs)) = true := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl

theorem rClassA_01101_sub (Rs : List Bool) :
    dfaSubBool .q1 (dfaRun (rClassA Rs) [false, true, false, false, true]) = true := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl

theorem rClassC_000_101_sub (Rs : List Bool) :
    dfaSubBool (dfaRun .q6 [false, false, false])
      (dfaRun (rClassA Rs) [false, true, false, false, true, false, false, true]) = true := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl

theorem popZeroA (q : Q59) (Ls : List Bool)
    (h1 : dfaStep1 q = .q11) (h : dfaAcc (dfaRun q Ls) = true) :
    dfaAcc (dfaRun (dfaStep0 q) Ls.tail) = true ∧ encL Ls = (0 : Fin 2) >> encL Ls.tail := by
  rcases Ls with _ | ⟨b, rest⟩
  · exact ⟨dfaAcc_step0 q h, by simp [encL]⟩
  · cases b with
    | false => exact ⟨h, rfl⟩
    | true =>
      simp only [dfaRun, h1, dfaRun_q11] at h
      cases h

theorem c_0010_valid (Rs : List Bool) (qs : Q59) (h : rClassC Rs = some qs) :
    rClassC (true :: false :: false :: Rs) = some .q8 ∧
      dfaSubBool (dfaRun qs [false, false, true, false]) .q8 = true := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
    simp only [rClassC, Option.some.injEq] at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem c_010_valid (Rs : List Bool) (qs : Q59) (h : rClassC Rs = some qs) :
    rClassC (true :: false :: Rs) = some .q6 ∧
      dfaSubBool (dfaRun qs [false, true, false]) .q6 = true := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
    simp only [rClassC, Option.some.injEq] at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem c_011_valid (Rs : List Bool) (qs : Q59) (h : rClassC Rs = some qs) :
    ∃ r, Rs = true :: r ∧ rClassC (true :: false :: false :: false :: r) = some .q9 ∧
      dfaSubBool (dfaRun qs [false, true, true]) .q9 = true := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
    simp only [rClassC, Option.some.injEq] at h <;> cases h <;> exact ⟨_, rfl, rfl, rfl⟩

theorem reach_A_ones (k : ℕ) (Ls Rs : List Bool)
    (h : dfaAcc (dfaRun (rClassA (oneRuns k Rs)) Ls) = true) :
    dfaAcc (dfaRun (rClassA Rs) (zeroRuns k Ls)) = true ∧
      ((evalCfg (.mA, k, Ls, Rs)) [target_tm]⊢* evalCfg (.mA, 0, zeroRuns k Ls, Rs)) := by
  induction k generalizing Ls with
  | zero => exact ⟨h, stepStar_refl target_tm _⟩
  | succ k ih =>
    have hnext : dfaAcc (dfaRun (rClassA (oneRuns k Rs)) (false :: Ls)) = true :=
      dfaAcc_of_sub _ _ Ls (rClassA_false_sub (oneRuns k Rs)) h
    rcases ih (false :: Ls) hnext with ⟨hacc', hstar⟩
    refine ⟨hacc', stepStar_trans (stepPlus_stepStar ?_) hstar⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_A_1 (encL Ls) (encR (oneRuns k Rs))

/-- Inductive rightward `A`-sweep over `Rs : List Bool` (consuming leading `false = [1]` tokens onto `L`). -/
def stepALoop (Ls : List Bool) : List Bool → SegState
  | [] => (.mC, 0, Ls, [true])
  | false :: Rs' => stepALoop (false :: Ls) Rs'
  | [true] => (.mC, 0, Ls.tail, [true, false, false])
  | true :: true :: Rs' => (.mC, 0, Ls.tail, true :: false :: false :: false :: Rs')
  | [true, false] => (.mC, 0, Ls.tail, [true, false, false, true, false, true])
  | true :: false :: true :: Rs' => (.mA, 0, false :: true :: false :: false :: true :: Ls, Rs')
  | true :: false :: false :: Rs' => (.mC, 0, Ls.tail, true :: false :: true :: Rs')

theorem reach_A_sweep (Rs : List Bool) (Ls : List Bool)
    (h : dfaAcc (dfaRun (rClassA Rs) Ls) = true) :
    ValidSeg (stepALoop Ls Rs) ∧
      ((evalCfg (.mA, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop Ls Rs)) := by
  induction Rs generalizing Ls with
  | nil =>
    refine ⟨⟨rfl, .q0, rfl, dfaAcc_of_sub .q0 .q0 Ls rfl h⟩, ?_⟩
    dsimp only [stepALoop, evalCfg, oneRuns, encR]
    exact raw_A_empty (encL Ls)
  | cons t0 Rs1 ih =>
    cases t0 with
    | false =>
      have hnext : dfaAcc (dfaRun (rClassA Rs1) (false :: Ls)) = true :=
        dfaAcc_of_sub _ _ Ls (rClassA_false_sub Rs1) h
      rcases ih (false :: Ls) hnext with ⟨hv', hstep'⟩
      refine ⟨hv', stepPlus_trans ?_ hstep'⟩
      dsimp only [evalCfg, oneRuns, encL, encR]
      exact raw_A_1 (encL Ls) (encR Rs1)
    | true =>
      rcases Rs1 with _ | ⟨t1, Rs2⟩
      · rcases popZeroA .q1 Ls rfl h with ⟨hacc, henc⟩
        refine ⟨⟨rfl, .q7, rfl, dfaAcc_of_sub (dfaStep0 .q1) .q7 Ls.tail rfl hacc⟩, ?_⟩
        dsimp only [stepALoop, evalCfg, oneRuns, encR]
        rw [henc]
        exact raw_A_01_end (encL Ls.tail)
      · cases t1 with
        | true =>
          rcases popZeroA .q1 Ls rfl h with ⟨hacc, henc⟩
          refine ⟨⟨rfl, .q9, rfl, dfaAcc_of_sub (dfaStep0 .q1) .q9 Ls.tail rfl hacc⟩, ?_⟩
          dsimp only [stepALoop, evalCfg, oneRuns, encR]
          rw [henc]
          exact raw_A_0101 (encL Ls.tail) (encR Rs2)
        | false =>
          rcases Rs2 with _ | ⟨t2, Rs3⟩
          · rcases popZeroA .q1 Ls rfl h with ⟨hacc, henc⟩
            refine ⟨⟨rfl, .q8, rfl, dfaAcc_of_sub (dfaStep0 .q1) .q8 Ls.tail rfl hacc⟩, ?_⟩
            dsimp only [stepALoop, evalCfg, oneRuns, encR]
            rw [henc]
            exact raw_A_011_end (encL Ls.tail)
          · cases t2 with
            | true =>
              refine ⟨dfaAcc_of_sub .q1 (dfaRun (rClassA Rs3) [false, true, false, false, true]) Ls
                (rClassA_01101_sub Rs3) h, ?_⟩
              dsimp only [stepALoop, evalCfg, oneRuns, encL, encR]
              exact raw_A_01101 (encL Ls) (encR Rs3)
            | false =>
              rcases popZeroA .q1 Ls rfl h with ⟨hacc, henc⟩
              refine ⟨⟨rfl, .q6, rfl, dfaAcc_of_sub (dfaStep0 .q1) .q6 Ls.tail rfl hacc⟩, ?_⟩
              dsimp only [stepALoop, evalCfg, oneRuns, encR]
              rw [henc]
              exact raw_A_0111 (encL Ls.tail) (encR Rs3)

theorem step_A_sound (k : ℕ) (Ls Rs : List Bool) (hv : ValidSeg (.mA, k, Ls, Rs)) :
    ValidSeg (stepALoop (zeroRuns k Ls) Rs) ∧
      ((evalCfg (.mA, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop (zeroRuns k Ls) Rs)) := by
  rcases reach_A_ones k Ls Rs hv with ⟨hacc, hstar⟩
  rcases reach_A_sweep Rs (zeroRuns k Ls) hacc with ⟨hv', hplus⟩
  exact ⟨hv', stepStar_stepPlus_stepPlus hstar hplus⟩

/-- Tail-absorbing turnaround helper for Mode `C` reading `1 :: l` (populates `.reg [1] k` on `R`). -/
def turnC1 (l Rs : List Bool) : Option SegState :=
  match Rs with
  | [true] => some (.mA, 0, false :: true :: false :: l, [])
  | true :: false :: true :: Rt => some (.mA, 1, false :: true :: false :: l, true :: Rt)
  | [true, false, false] => some (.mA, 2, false :: true :: false :: l, [])
  | true :: false :: false :: true :: Rt => some (.mA, 2, false :: true :: false :: l, true :: Rt)
  | true :: false :: false :: false :: Rt => some (.mA, 3, false :: true :: false :: l, Rt)
  | _ => none

/-- Turnaround helper for Mode `C` reading `000` (with tail `l`). -/
def stepC000 (l Rs : List Bool) : Option SegState :=
  match Rs with
  | [true] => some (.mC, 0, false :: true :: l, [true, false, false])
  | true :: false :: true :: Rt =>
    some (.mA, 0, false :: true :: false :: false :: true :: false :: false :: true :: l, Rt)
  | true :: false :: false :: Rt => some (.mC, 0, false :: true :: l, true :: false :: true :: Rt)
  | _ => none

/-- Macro-step from Mode `C` (`none` iff `Ls` starts with `[0, 0, 1, 1]`, halting in 3+1 raw steps). -/
def stepC (Ls Rs : List Bool) : Option SegState :=
  match Ls with
  | true :: l => turnC1 l Rs
  | [] | [false] | [false, false] => stepC000 [] Rs
  | false :: false :: false :: l => stepC000 l Rs
  | [false, false, true] => some (.mC, 0, [], true :: false :: false :: Rs)
  | false :: false :: true :: false :: l => some (.mC, 0, l, true :: false :: false :: Rs)
  | false :: false :: true :: true :: _ => none
  | [false, true] => some (.mC, 0, [], true :: false :: Rs)
  | false :: true :: false :: l => some (.mC, 0, l, true :: false :: Rs)
  | false :: true :: true :: l =>
    match Rs with
    | true :: r => some (.mC, 0, l, true :: false :: false :: false :: r)
    | _ => none

theorem stepC000_sound (l Rs : List Bool) (qs : Q59) (s' : SegState)
    (hrc : rClassC Rs = some qs)
    (ha : dfaAcc (dfaRun (dfaRun qs [false, false, false]) l) = true)
    (h : stepC000 l Rs = some s') :
    ValidSeg s' ∧
      ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encL l) <{{(2 : Fin 6)}} encR Rs) [target_tm]⊢⁺
        evalCfg s') := by
  rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, Rt⟩⟩⟩⟩ <;>
    simp only [rClassC, Option.some.injEq] at hrc <;> cases hrc
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨⟨rfl, .q7, rfl, dfaAcc_of_sub _ (dfaRun .q7 [false, true]) l rfl ha⟩, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_01 (encL l)
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨⟨rfl, .q6, rfl, dfaAcc_of_sub _ (dfaRun .q6 [false, true]) l rfl ha⟩, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_0111 (encL l) default
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨⟨rfl, .q6, rfl, dfaAcc_of_sub _ (dfaRun .q6 [false, true]) l rfl ha⟩, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_0111 (encL l) ((1 : Fin 2) >> encR Rt)
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨⟨rfl, .q6, rfl, dfaAcc_of_sub _ (dfaRun .q6 [false, true]) l rfl ha⟩, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_0111 (encL l) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rt)
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨dfaAcc_of_sub _ _ l (rClassC_000_101_sub []) ha, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_01101 (encL l) default
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨dfaAcc_of_sub _ _ l (rClassC_000_101_sub (false :: Rt)) ha, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_01101 (encL l) ((1 : Fin 2) >> encR Rt)
  · simp only [stepC000, Option.some.injEq] at h; subst h
    refine ⟨dfaAcc_of_sub _ _ l (rClassC_000_101_sub (true :: Rt)) ha, ?_⟩
    dsimp only [evalCfg, oneRuns, encL, encR]
    exact raw_C_000_01101 (encL l) ((0 : Fin 2) >> (1 : Fin 2) >> encR Rt)

theorem step_C_sound (k : ℕ) (Ls Rs : List Bool) (s' : SegState)
    (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨rfl, qs, hrc, ha⟩
  rcases Ls with _ | ⟨b0, Ls1⟩
  · have ha3 : dfaAcc (dfaRun (dfaRun qs [false, false, false]) []) = true :=
      dfaAcc_step0 _ (dfaAcc_step0 _ (dfaAcc_step0 _ ha))
    rcases stepC000_sound [] Rs qs s' hrc ha3 h with ⟨hv', hstep⟩
    refine ⟨hv', ?_⟩
    dsimp only [evalCfg, oneRuns, encL] at hstep ⊢
    simpa only [zero_cons_default] using hstep
  · cases b0 with
    | true =>
      rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
        simp only [rClassC, Option.some.injEq] at hrc <;> cases hrc <;>
        simp only [stepC, turnC1, Option.some.injEq] at h <;> subst h
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q0) (dfaRun .q0 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) default
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q7) (dfaRun .q4 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) ((1 : Fin 2) >> (1 : Fin 2) >> default)
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q9) (dfaRun .q4 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encR _)
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q8) (dfaRun .q5 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR _)
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q6) (dfaRun .q3 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default)
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q6) (dfaRun .q3 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encR _)
      · refine ⟨dfaAcc_of_sub (dfaStep1 .q6) (dfaRun .q3 [false, true, false]) Ls1 rfl ha, ?_⟩
        dsimp only [evalCfg, oneRuns, encL, encR]; exact raw_C_1 (encL Ls1) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encR _)
    | false =>
      rcases Ls1 with _ | ⟨b1, Ls2⟩
      · have ha3 : dfaAcc (dfaRun (dfaRun qs [false, false, false]) []) = true :=
          dfaAcc_step0 _ (dfaAcc_step0 _ ha)
        rcases stepC000_sound [] Rs qs s' hrc ha3 h with ⟨hv', hstep⟩
        refine ⟨hv', ?_⟩
        dsimp only [evalCfg, oneRuns, encL] at hstep ⊢
        simpa only [zero_cons_default] using hstep
      · cases b1 with
        | false =>
          rcases Ls2 with _ | ⟨b2, Ls3⟩
          · have ha3 : dfaAcc (dfaRun (dfaRun qs [false, false, false]) []) = true :=
              dfaAcc_step0 _ ha
            rcases stepC000_sound [] Rs qs s' hrc ha3 h with ⟨hv', hstep⟩
            refine ⟨hv', ?_⟩
            dsimp only [evalCfg, oneRuns, encL] at hstep ⊢
            simpa only [zero_cons_default] using hstep
          · cases b2 with
            | false =>
              exact stepC000_sound Ls3 Rs qs s' hrc ha h
            | true =>
              rcases Ls3 with _ | ⟨b3, Ls4⟩
              · simp only [stepC, Option.some.injEq] at h; subst h
                rcases c_0010_valid Rs qs hrc with ⟨hrc', hsub⟩
                have ha4 : dfaAcc (dfaRun qs [false, false, true, false]) = true := dfaAcc_step0 _ ha
                refine ⟨⟨rfl, .q8, hrc', dfaAcc_of_sub _ .q8 [] hsub ha4⟩, ?_⟩
                dsimp only [evalCfg, oneRuns, encL, encR]
                have h0 := raw_C_0010 default (encR Rs)
                simpa only [zero_cons_default] using h0
              · cases b3 with
                | false =>
                  simp only [stepC, Option.some.injEq] at h; subst h
                  rcases c_0010_valid Rs qs hrc with ⟨hrc', hsub⟩
                  refine ⟨⟨rfl, .q8, hrc', dfaAcc_of_sub _ .q8 Ls4 hsub ha⟩, ?_⟩
                  dsimp only [evalCfg, oneRuns, encL, encR]
                  exact raw_C_0010 (encL Ls4) (encR Rs)
                | true =>
                  simp [stepC] at h
        | true =>
          rcases Ls2 with _ | ⟨b2, Ls3⟩
          · simp only [stepC, Option.some.injEq] at h; subst h
            rcases c_010_valid Rs qs hrc with ⟨hrc', hsub⟩
            have ha3 : dfaAcc (dfaRun qs [false, true, false]) = true := dfaAcc_step0 _ ha
            refine ⟨⟨rfl, .q6, hrc', dfaAcc_of_sub _ .q6 [] hsub ha3⟩, ?_⟩
            dsimp only [evalCfg, oneRuns, encL, encR]
            have h0 := raw_C_010 default (encR Rs)
            simpa only [zero_cons_default] using h0
          · cases b2 with
            | false =>
              simp only [stepC, Option.some.injEq] at h; subst h
              rcases c_010_valid Rs qs hrc with ⟨hrc', hsub⟩
              refine ⟨⟨rfl, .q6, hrc', dfaAcc_of_sub _ .q6 Ls3 hsub ha⟩, ?_⟩
              dsimp only [evalCfg, oneRuns, encL, encR]
              exact raw_C_010 (encL Ls3) (encR Rs)
            | true =>
              rcases c_011_valid Rs qs hrc with ⟨r, rfl, hrc', hsub⟩
              simp only [stepC, Option.some.injEq] at h; subst h
              refine ⟨⟨rfl, .q9, hrc', dfaAcc_of_sub _ .q9 Ls3 hsub ha⟩, ?_⟩
              dsimp only [evalCfg, oneRuns, encL, encR]
              exact raw_C_011 (encL Ls3) (encR r)

theorem step_C_halts (k : ℕ) (Ls Rs : List Bool)
    (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨rfl, qs, hrc, _⟩
  rcases Ls with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, Ls4⟩⟩⟩⟩
  all_goals try (simp [stepC] at h)
  all_goals try (
    rcases Rs with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;>
      simp only [rClassC] at hrc <;> try cases hrc
    all_goals simp [stepC, turnC1, stepC000] at h)
  refine ⟨(((1 : Fin 2) >> encL Ls4) <{{(4 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encR Rs)),
    ?_, ?_⟩
  · dsimp only [evalCfg, oneRuns, encL]
    exact raw_C_0011_halt (encL Ls4) (encR Rs)
  · simp [step, target_tm]

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mA => some (stepALoop (zeroRuns s.2.1 s.2.2.1) s.2.2.2)
  | .mC => stepC s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mA =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_A_sound k Ls Rs hv
  | mC => exact step_C_sound k Ls Rs s' hv h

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
    | mA => simp [stepMacro] at hsm
    | mC =>
      rcases step_C_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mA, .mC], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LCHHH_1LD0LA
