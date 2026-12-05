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
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Two head modes of Holdout `#13` (`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`). -/
inductive SegMode where
  | mE
  | mC
deriving DecidableEq, Repr

/-- Left half-tape parameterized one-run word `1^(m + 1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

/-- Left half-tape token word: `[0]` for `0`, `1^m` for `m ≥ 1`. -/
@[simp]
def lWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => oWord m

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | n :: L => lWord n +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- 8-state regular DFA over the left half-tape (reading far-to-near from blank state `0`,
    with absorbing dead state `7`). -/
def dfaStep : Fin 8 → Fin 2 → Fin 8
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 2 | 1, 1 => 3
  | 2, 0 => 4 | 2, 1 => 5
  | 3, 0 => 4 | 3, 1 => 3
  | 4, 0 => 6 | 4, 1 => 3
  | 5, 0 => 7 | 5, 1 => 2
  | 6, 0 => 4 | 6, 1 => 1
  | 7, _ => 7

@[simp]
def dfaWord : List (Fin 2) → Fin 8 → Fin 8
  | [], q => q
  | b :: bs, q => dfaStep (dfaWord bs q) b

@[simp]
def dfaL : List ℕ → Fin 8
  | [] => 0
  | n :: L => dfaWord (lWord n) (dfaL L)

/-- Closed regular-language acceptance table for `(m, dfaL L)`:
    `.mC` accepts `{2, 3, 6}`, `.mE` accepts `{0, 1, 2, 3, 4, 5, 6}`, and `7` is rejected. -/
def validState : SegMode → Fin 8 → Bool
  | .mC, 2 | .mC, 3 | .mC, 6 => true
  | .mC, _ => false
  | .mE, 7 => false
  | .mE, _ => true

/-- Structural invariant of the segmented system: `encLeft L` stays in the closed 8-state
    regular language accepted by `validState` (avoiding the synchronizing factor `01010011`). -/
def ValidSeg (s : SegState) : Prop :=
  validState s.1 (dfaL s.2.1) = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons n rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord n) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_zWord R

/-- Synchronizing forbidden factor mapping every state `q : Fin 8` of `dfaStep` to dead state `7`. -/
def badPat : List (Fin 2) := [0, 1, 0, 1, 0, 0, 1, 1]

def tailN : ℕ → zB → zB
  | 0, t => t
  | i + 1, t => tailN i t.tail

def dfaRun : ℕ → zB → Fin 8 → Fin 8
  | 0, _, q => q
  | k + 1, t, q => dfaStep (dfaRun k t.tail q) t.head

def encLen : List ℕ → ℕ
  | [] => 0
  | n :: L => (lWord n).length + encLen L

theorem tailN_nth : ∀ (i j : ℕ) (t : zB), (tailN i t).nth j = t.nth (i + j)
  | 0, j, t => by simp [tailN]
  | i + 1, j, t => by
    rw [tailN, tailN_nth i j t.tail, ← ListBlank.nth_succ, Nat.succ_add]

theorem dfaRun_default : ∀ k : ℕ, dfaRun k (default : zB) 0 = 0
  | 0 => rfl
  | k + 1 => by
    rw [dfaRun, default_head, default_tail, dfaRun_default k]
    rfl

theorem dfaRun_append : ∀ (w : List (Fin 2)) (k : ℕ) (t : zB) (q : Fin 8),
    dfaRun (w.length + k) (w +> t) q = dfaWord w (dfaRun k t q)
  | [], k, t, q => by simp [dfaWord]
  | b :: bs, k, t, q => by
    rw [List.length_cons, Nat.succ_add, ListBlank.append, dfaRun,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, dfaRun_append bs k t q, dfaWord]

theorem dfaRun_encLeft : ∀ (L : List ℕ) (k : ℕ),
    dfaRun (encLen L + k) (encLeft L) 0 = dfaL L
  | [], k => by simpa [encLen, encLeft, dfaL] using dfaRun_default k
  | n :: L, k => by
    rw [encLen, Nat.add_assoc, encLeft, dfaRun_append, dfaRun_encLeft L k, dfaL]

theorem dfaRun_add : ∀ (a b : ℕ) (t : zB) (q : Fin 8),
    dfaRun (a + b) t q = dfaRun a t (dfaRun b (tailN a t) q)
  | 0, b, t, q => by simp [dfaRun, tailN]
  | a + 1, b, t, q => by
    rw [Nat.succ_add, dfaRun, dfaRun_add a b t.tail q]
    rfl

theorem dfaRun_seven : ∀ (a : ℕ) (t : zB), dfaRun a t 7 = 7
  | 0, _ => rfl
  | a + 1, t => by
    rw [dfaRun, dfaRun_seven a t.tail]
    rfl

theorem dfaWord_badPat : ∀ q : Fin 8, dfaWord badPat q = 7 := by
  decide

theorem dfaRun_badPat (u : zB) (q : Fin 8)
    (hu : ∀ j : ℕ, j < badPat.length → u.nth j = badPat.getD j default) :
    dfaRun 8 u q = 7 := by
  have h0 : u.head = 0 := by rw [← ListBlank.nth_zero]; exact hu 0 (by decide)
  have h1 : u.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ]; exact hu 1 (by decide)
  have h2 : u.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 2 (by decide)
  have h3 : u.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ]
    exact hu 3 (by decide)
  have h4 : u.tail.tail.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 4 (by decide)
  have h5 : u.tail.tail.tail.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 5 (by decide)
  have h6 : u.tail.tail.tail.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ]
    exact hu 6 (by decide)
  have h7 : u.tail.tail.tail.tail.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 7 (by decide)
  dsimp only [dfaRun]
  rw [h7, h6, h5, h4, h3, h2, h1, h0]
  exact dfaWord_badPat q

theorem validState_ne_seven (m : SegMode) : ∀ q : Fin 8, validState m q = true → q ≠ 7 := by
  cases m <;> decide

theorem noFactor_badPat_encLeft (L : List ℕ) (hL : dfaL L ≠ 7) :
    WordRunStack.NoFactor badPat (encLeft L) := by
  intro i hi
  have h1 : dfaRun (encLen L + (i + 8)) (encLeft L) 0 = dfaL L :=
    dfaRun_encLeft L (i + 8)
  have h2 : encLen L + (i + 8) = i + (8 + encLen L) := by omega
  rw [h2, dfaRun_add, dfaRun_add] at h1
  have hbad : dfaRun 8 (tailN i (encLeft L))
      (dfaRun (encLen L) (tailN 8 (tailN i (encLeft L))) 0) = 7 := by
    apply dfaRun_badPat
    intro j hj
    rw [tailN_nth]
    exact hi j hj
  rw [hbad, dfaRun_seven] at h1
  exact hL h1.symm

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL badPat
    (fun ⟨m, L, _⟩ hs => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_badPat_encLeft L (validState_ne_seven m (dfaL L) hs))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mE, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mC, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mE =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mC =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mE => exact ⟨4, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mC => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mE, [], R => some (.mC, [2], R)
  | .mE, (m + 1) :: L, [] => some (.mE, L, [])
  | .mE, (m + 1) :: L, k :: R => some (.mE, L, (m + k + 1) :: R)
  | .mE, [0], R => some (.mC, [2], R)
  | .mE, 0 :: 0 :: L, R => some (.mC, 2 :: L, R)
  | .mE, 0 :: 1 :: L, R => some (.mE, L, 0 :: 0 :: R)
  | .mE, 0 :: (m + 2) :: L, R => some (.mE, (m + 1) :: L, 0 :: 0 :: R)
  | .mC, L, [] => some (.mE, 0 :: L, [0, 0])
  | .mC, L, [0] => some (.mC, 0 :: 0 :: L, [])
  | .mC, L, 0 :: 0 :: R => some (.mC, 1 :: 0 :: L, R)
  | .mC, L, 0 :: (r + 1) :: R => some (.mC, 0 :: 0 :: L, r :: R)
  | .mC, _, [1] => none
  | .mC, L, [1, 0] => some (.mC, 0 :: 1 :: 0 :: 0 :: L, [])
  | .mC, L, 1 :: 0 :: 0 :: R => some (.mC, 2 :: 0 :: 0 :: L, R)
  | .mC, L, 1 :: 0 :: (r + 1) :: R => some (.mC, 0 :: 1 :: 0 :: 0 :: L, r :: R)
  | .mC, _, 1 :: (_ + 1) :: _ => none
  | .mC, L, [2] => some (.mE, 0 :: L, [])
  | .mC, L, 2 :: k :: R => some (.mE, 0 :: L, (k + 2) :: R)
  | .mC, L, (k + 3) :: R => some (.mE, 0 :: L, 0 :: 0 :: k :: R)

def s₀ : SegState := (.mC, [0, 1], [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  simp only [init, Tape.mk₁, s₀, evalCfg, evalSegCfg, applyView, encLeft, encRight,
    lWord, oWord, ListBlank.append, zero_cons_default]
  execute

theorem step_mE_nil (R : List ℕ) :
    (evalSegCfg .mE [] R) [target_tm]⊢⁺ evalSegCfg .mC [2] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mE_ones_nil (m : ℕ) (L : List ℕ) :
    (evalSegCfg .mE ((m + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mE L [] := by
  induction m with
  | zero =>
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | succ m ih =>
    have h1 : (evalSegCfg .mE ((m + 2) :: L) []) [target_tm]⊢⁺
        evalSegCfg .mE ((m + 1) :: L) [] := by
      simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    exact stepPlus_trans h1 ih

theorem step_mE_ones_cons (m k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mE ((m + 1) :: L) (k :: R)) [target_tm]⊢⁺
      evalSegCfg .mE L ((m + k + 1) :: R) := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.zero_add, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | succ m ih =>
    have h1 : (evalSegCfg .mE ((m + 2) :: L) (k :: R)) [target_tm]⊢⁺
        evalSegCfg .mE ((m + 1) :: L) ((k + 1) :: R) := by
      simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    have h2 := ih (k + 1)
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega] at h2
    exact stepPlus_trans h1 h2

theorem step_mE_0_nil (R : List ℕ) :
    (evalSegCfg .mE [0] R) [target_tm]⊢⁺ evalSegCfg .mC [2] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mE_0_0 (L R : List ℕ) :
    (evalSegCfg .mE (0 :: 0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mC (2 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mE_0_1 (L R : List ℕ) :
    (evalSegCfg .mE (0 :: 1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mE L (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mE_0_succ2 (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mE (0 :: (m + 2) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mE ((m + 1) :: L) (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_nil (L : List ℕ) :
    (evalSegCfg .mC L []) [target_tm]⊢⁺ evalSegCfg .mE (0 :: L) [0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_0_nil (L : List ℕ) :
    (evalSegCfg .mC L [0]) [target_tm]⊢⁺ evalSegCfg .mC (0 :: 0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_0_0 (L R : List ℕ) :
    (evalSegCfg .mC L (0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mC (1 :: 0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_0_succ (r : ℕ) (L R : List ℕ) :
    (evalSegCfg .mC L (0 :: (r + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mC (0 :: 0 :: L) (r :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_1_0_nil (L : List ℕ) :
    (evalSegCfg .mC L [1, 0]) [target_tm]⊢⁺ evalSegCfg .mC (0 :: 1 :: 0 :: 0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_1_0_0 (L R : List ℕ) :
    (evalSegCfg .mC L (1 :: 0 :: 0 :: R)) [target_tm]⊢⁺
      evalSegCfg .mC (2 :: 0 :: 0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_1_0_succ (r : ℕ) (L R : List ℕ) :
    (evalSegCfg .mC L (1 :: 0 :: (r + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mC (0 :: 1 :: 0 :: 0 :: L) (r :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_2_nil (L : List ℕ) :
    (evalSegCfg .mC L [2]) [target_tm]⊢⁺ evalSegCfg .mE (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_2_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mC L (2 :: k :: R)) [target_tm]⊢⁺
      evalSegCfg .mE (0 :: L) ((k + 2) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_succ3 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mC L ((k + 3) :: R)) [target_tm]⊢⁺
      evalSegCfg .mE (0 :: L) (0 :: 0 :: k :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mC_1_nil_halts (L : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mC L [1]) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mC L [1]) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (encLeft L))) {{5}}> default) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem step_mC_1_succ_halts (r : ℕ) (L R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mC L (1 :: (r + 1) :: R)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mC L (1 :: (r + 1) :: R)) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (encLeft L))) {{5}}>
        (ListBlank.cons (0 : Fin 2) (zWord r +> encRight R))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔
      (m = .mC ∧ R = [1]) ∨ (∃ r R', m = .mC ∧ R = 1 :: (r + 1) :: R') := by
  constructor
  · intro h
    cases m with
    | mE =>
      rcases L with _ | ⟨_ | mL, _ | ⟨_ | _ | mL2, L2⟩⟩ <;> rcases R with _ | ⟨kR, R1⟩ <;>
        simp [stepMacro] at h
    | mC =>
      rcases R with _ | ⟨_ | _ | _ | kR, R1⟩
      · simp [stepMacro] at h
      · rcases R1 with _ | ⟨_ | r, R2⟩ <;> simp [stepMacro] at h
      · rcases R1 with _ | ⟨_ | r, R2⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases R2 with _ | ⟨_ | r2, R3⟩ <;> simp [stepMacro] at h
        · exact Or.inr ⟨r, R2, rfl, rfl⟩
      · rcases R1 with _ | ⟨kR2, R2⟩ <;> simp [stepMacro] at h
      · simp [stepMacro] at h
  · rintro (⟨rfl, rfl⟩ | ⟨r, R', rfl, rfl⟩) <;> rfl

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mE =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_nil R
    · rcases L1 with _ | ⟨_ | _ | mL2, L2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_0_nil R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_0_0 L2 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_0_1 L2 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_0_succ2 mL2 L2 R
    · rcases R with _ | ⟨kR, R1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_ones_nil mL L1
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mE_ones_cons mL kR L1 R1
  | mC =>
    rcases R with _ | ⟨_ | _ | _ | kR, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_nil L
    · rcases R1 with _ | ⟨_ | r, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_0_nil L
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_0_0 L R2
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_0_succ r L R2
    · rcases R1 with _ | ⟨_ | r, R2⟩
      · simp [stepMacro] at h
      · rcases R2 with _ | ⟨_ | r2, R3⟩
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_1_0_nil L
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_1_0_0 L R3
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_1_0_succ r2 L R3
      · simp [stepMacro] at h
    · rcases R1 with _ | ⟨kR2, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_2_nil L
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_2_cons kR2 L R2
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mC_succ3 kR L R1

@[simp]
def dfaOnes : ℕ → Fin 8 → Fin 8
  | 0, q => dfaStep q 1
  | m + 1, q => dfaStep (dfaOnes m q) 1

theorem dfaWord_oWord (m : ℕ) (q : Fin 8) : dfaWord (oWord m) q = dfaOnes m q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [oWord, dfaWord, ih, dfaOnes]

theorem validE_step_one : ∀ q : Fin 8, validState .mE (dfaStep q 1) = true → validState .mE q = true := by
  decide

theorem validE_of_dfaOnes : ∀ (m : ℕ) (q : Fin 8),
    validState .mE (dfaOnes m q) = true → validState .mE q = true
  | 0, q, h => validE_step_one q h
  | m + 1, q, h => validE_of_dfaOnes m q (validE_step_one (dfaOnes m q) h)

theorem stepMacro_valid (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ)
    (hv : ValidSeg (m, L, R)) (h : stepMacro m L R = some (m', L', R')) :
    ValidSeg (m', L', R') := by
  cases m with
  | mE =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · rcases L1 with _ | ⟨_ | _ | mL2, L2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
        generalize dfaL L2 = q at hv ⊢
        revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
        generalize dfaL L2 = q at hv ⊢
        revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
        generalize dfaWord (oWord mL2) (dfaL L2) = q at hv ⊢
        revert q hv; decide
    · rcases R with _ | ⟨kR, R1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord] at hv ⊢
        rw [dfaWord_oWord] at hv
        exact validE_of_dfaOnes mL (dfaL L1) hv
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord] at hv ⊢
        rw [dfaWord_oWord] at hv
        exact validE_of_dfaOnes mL (dfaL L1) hv
  | mC =>
    dsimp [ValidSeg] at hv
    rcases R with _ | ⟨_ | _ | _ | kR, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, dfaWord]; generalize dfaL L = q at hv ⊢; revert q hv; decide
    · rcases R1 with _ | ⟨_ | r, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, dfaWord]; generalize dfaL L = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord]
        generalize dfaL L = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, dfaWord]; generalize dfaL L = q at hv ⊢; revert q hv; decide
    · rcases R1 with _ | ⟨_ | r, R2⟩
      · simp [stepMacro] at h
      · rcases R2 with _ | ⟨_ | r2, R3⟩
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord]
          generalize dfaL L = q at hv ⊢; revert q hv; decide
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord]
          generalize dfaL L = q at hv ⊢; revert q hv; decide
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord]
          generalize dfaL L = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h
    · rcases R1 with _ | ⟨kR2, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, dfaWord]; generalize dfaL L = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, lWord, dfaWord]; generalize dfaL L = q at hv ⊢; revert q hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, dfaWord]; generalize dfaL L = q at hv ⊢; revert q hv; decide

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mE_drain (L R : List ℕ) (hs : ValidSeg (.mE, L, R)) :
    ∃ cfg', ((evalSegCfg .mE L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing R with
  | nil =>
    cases hsm : stepMacro .mE [] R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound .mE [] R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacro_valid .mE [] R m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff .mE [] R).mp hsm with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
  | cons d Lt ih =>
    rcases d with _ | mL
    · cases hsm : stepMacro .mE (0 :: Lt) R with
      | some s' =>
        rcases s' with ⟨m', L', R'⟩
        exact ⟨evalCfg (m', L', R'), segmented_step_sound .mE (0 :: Lt) R m' L' R' hsm,
          Or.inl ⟨(m', L', R'), stepMacro_valid .mE (0 :: Lt) R m' L' R' hs hsm, rfl⟩⟩
      | none =>
        rcases (stepMacro_none_iff .mE (0 :: Lt) R).mp hsm with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    · rcases R with _ | ⟨kR, R1⟩
      · exact stepOut_trans
          (segmented_step_sound .mE ((mL + 1) :: Lt) [] .mE Lt [] rfl)
          (ih [] (stepMacro_valid .mE ((mL + 1) :: Lt) [] .mE Lt [] hs rfl))
      · exact stepOut_trans
          (segmented_step_sound .mE ((mL + 1) :: Lt) (kR :: R1) .mE Lt ((mL + kR + 1) :: R1) rfl)
          (ih ((mL + kR + 1) :: R1)
            (stepMacro_valid .mE ((mL + 1) :: Lt) (kR :: R1) .mE Lt ((mL + kR + 1) :: R1) hs rfl))

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mE => exact step_mE_drain L R hs
  | mC =>
    cases hsm : stepMacro .mC L R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound .mC L R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacro_valid .mC L R m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff .mC L R).mp hsm with
        ⟨_, rfl⟩ | ⟨r, R', _, rfl⟩
      · rcases step_mC_1_nil_halts L with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · rcases step_mC_1_succ_halts r L R' with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩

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
    ⟨[.mE, .mC], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, rfl, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_HHH1RB
