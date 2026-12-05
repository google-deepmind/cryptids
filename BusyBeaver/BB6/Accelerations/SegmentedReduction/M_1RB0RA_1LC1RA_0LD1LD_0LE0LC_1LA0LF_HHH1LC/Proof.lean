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
# Busy Beaver Machine `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 1 Dir.left)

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

/-- Two head modes of Holdout `#709` (`1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`). -/
inductive SegMode where
  | mA
  | mD
deriving DecidableEq, Repr

/-- Right half-tape parameterized one-run word `1^(m + 1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

/-- Right half-tape token word: `[0]` for `0`, `1^m` for `m ≥ 1`. -/
@[simp]
def rWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => oWord m

/-- Left half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | k :: L => zWord k +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | n :: R => rWord n +> encRight R

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- 8-state regular DFA over the right half-tape (reading far-to-near from blank state `0`,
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
def dfaR : List ℕ → Fin 8
  | [] => 0
  | n :: R => dfaWord (rWord n) (dfaR R)

/-- Closed regular-language acceptance table for `(m, dfaR R)`:
    `.mD` accepts `{2, 3, 6}`, `.mA` accepts `{0, 1, 2, 3, 4, 5, 6}`, and `7` is rejected. -/
def validState : SegMode → Fin 8 → Bool
  | .mD, 2 | .mD, 3 | .mD, 6 => true
  | .mD, _ => false
  | .mA, 7 => false
  | .mA, _ => true

/-- Structural invariant of the segmented system: `encRight R` stays in the closed 8-state
    regular language accepted by `validState` (avoiding the synchronizing factor `01010011`). -/
def ValidSeg (s : SegState) : Prop :=
  validState s.1 (dfaR s.2.2) = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map zWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_zWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map zWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons n rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord n) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_zWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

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
  | n :: R => (rWord n).length + encLen R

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

theorem dfaRun_encRight : ∀ (R : List ℕ) (k : ℕ),
    dfaRun (encLen R + k) (encRight R) 0 = dfaR R
  | [], k => by simpa [encLen, encRight, dfaR] using dfaRun_default k
  | n :: R, k => by
    rw [encLen, Nat.add_assoc, encRight, dfaRun_append, dfaRun_encRight R k, dfaR]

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

theorem noFactor_badPat_encRight (R : List ℕ) (hR : dfaR R ≠ 7) :
    WordRunStack.NoFactor badPat (encRight R) := by
  intro i hi
  have h1 : dfaRun (encLen R + (i + 8)) (encRight R) 0 = dfaR R :=
    dfaRun_encRight R (i + 8)
  have h2 : encLen R + (i + 8) = i + (8 + encLen R) := by omega
  rw [h2, dfaRun_add, dfaRun_add] at h1
  have hbad : dfaRun 8 (tailN i (encRight R))
      (dfaRun (encLen R) (tailN 8 (tailN i (encRight R))) 0) = 7 := by
    apply dfaRun_badPat
    intro j hj
    rw [tailN_nth]
    exact hi j hj
  rw [hbad, dfaRun_seven] at h1
  exact hR h1.symm

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR badPat
    (fun ⟨m, _, R⟩ hs => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_badPat_encRight R (validState_ne_seven m (dfaR R) hs))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mA, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mD, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))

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
  | mA =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mD =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsL_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vR,
      (evalCfg s = ⟨some q, ⟨0, evalSegmentedHalf (segsL s), vR⟩⟩) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) <{{q}} vR) ∨
      (evalCfg s = (evalSegmentedHalf (segsL s)) {{q}}> vR) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsL]
  cases m with
  | mA => exact ⟨0, applyView (.id []) (encRight R), Or.inr (Or.inr rfl)⟩
  | mD => exact ⟨3, applyView (.id []) (encRight R), Or.inr (Or.inl rfl)⟩

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mA, L, [] => some (.mD, L, [2])
  | .mA, [], (m + 1) :: R => some (.mA, [], R)
  | .mA, k :: L, (m + 1) :: R => some (.mA, (m + k + 1) :: L, R)
  | .mA, L, [0] => some (.mD, L, [2])
  | .mA, L, 0 :: 0 :: R => some (.mD, L, 2 :: R)
  | .mA, L, 0 :: 1 :: R => some (.mA, 0 :: 0 :: L, R)
  | .mA, L, 0 :: (m + 2) :: R => some (.mA, 0 :: 0 :: L, (m + 1) :: R)
  | .mD, [], R => some (.mA, [0, 0], 0 :: R)
  | .mD, [0], R => some (.mD, [], 0 :: 0 :: R)
  | .mD, 0 :: 0 :: L, R => some (.mD, L, 1 :: 0 :: R)
  | .mD, 0 :: (r + 1) :: L, R => some (.mD, r :: L, 0 :: 0 :: R)
  | .mD, [1], _ => none
  | .mD, [1, 0], R => some (.mD, [], 0 :: 1 :: 0 :: 0 :: R)
  | .mD, 1 :: 0 :: 0 :: L, R => some (.mD, L, 2 :: 0 :: 0 :: R)
  | .mD, 1 :: 0 :: (r + 1) :: L, R => some (.mD, r :: L, 0 :: 1 :: 0 :: 0 :: R)
  | .mD, 1 :: (_ + 1) :: _, _ => none
  | .mD, [2], R => some (.mA, [], 0 :: R)
  | .mD, 2 :: k :: L, R => some (.mA, (k + 2) :: L, 0 :: R)
  | .mD, (k + 3) :: L, R => some (.mA, 0 :: 0 :: k :: L, 0 :: R)

def s₀ : SegState := (.mD, [], [2])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  simp only [init, Tape.mk₁, s₀, evalCfg, evalSegCfg, applyView, encLeft, encRight,
    rWord, oWord, ListBlank.append, zero_cons_default]
  execute

theorem step_mA_nil (L : List ℕ) :
    (evalSegCfg .mA L []) [target_tm]⊢⁺ evalSegCfg .mD L [2] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_ones_nil (m : ℕ) (R : List ℕ) :
    (evalSegCfg .mA [] ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mA [] R := by
  induction m with
  | zero =>
    simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | succ m ih =>
    have h1 : (evalSegCfg .mA [] ((m + 2) :: R)) [target_tm]⊢⁺
        evalSegCfg .mA [] ((m + 1) :: R) := by
      simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    exact stepPlus_trans h1 ih

theorem step_mA_ones_cons (m k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mA (k :: L) ((m + 1) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA ((m + k + 1) :: L) R := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.zero_add, evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | succ m ih =>
    have h1 : (evalSegCfg .mA (k :: L) ((m + 2) :: R)) [target_tm]⊢⁺
        evalSegCfg .mA ((k + 1) :: L) ((m + 1) :: R) := by
      simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    have h2 := ih (k + 1)
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega] at h2
    exact stepPlus_trans h1 h2

theorem step_mA_0_nil (L : List ℕ) :
    (evalSegCfg .mA L [0]) [target_tm]⊢⁺ evalSegCfg .mD L [2] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_0_0 (L R : List ℕ) :
    (evalSegCfg .mA L (0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD L (2 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_0_1 (L R : List ℕ) :
    (evalSegCfg .mA L (0 :: 1 :: R)) [target_tm]⊢⁺ evalSegCfg .mA (0 :: 0 :: L) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mA_0_succ2 (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mA L (0 :: (m + 2) :: R)) [target_tm]⊢⁺
      evalSegCfg .mA (0 :: 0 :: L) ((m + 1) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_nil (R : List ℕ) :
    (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mA [0, 0] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0_nil (R : List ℕ) :
    (evalSegCfg .mD [0] R) [target_tm]⊢⁺ evalSegCfg .mD [] (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0_0 (L R : List ℕ) :
    (evalSegCfg .mD (0 :: 0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (1 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_0_succ (r : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD (0 :: (r + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mD (r :: L) (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_nil (R : List ℕ) :
    (evalSegCfg .mD [1, 0] R) [target_tm]⊢⁺ evalSegCfg .mD [] (0 :: 1 :: 0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_0 (L R : List ℕ) :
    (evalSegCfg .mD (1 :: 0 :: 0 :: L) R) [target_tm]⊢⁺
      evalSegCfg .mD L (2 :: 0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_0_succ (r : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD (1 :: 0 :: (r + 1) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mD (r :: L) (0 :: 1 :: 0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_2_nil (R : List ℕ) :
    (evalSegCfg .mD [2] R) [target_tm]⊢⁺ evalSegCfg .mA [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_2_cons (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD (2 :: k :: L) R) [target_tm]⊢⁺
      evalSegCfg .mA ((k + 2) :: L) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_succ3 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mD ((k + 3) :: L) R) [target_tm]⊢⁺
      evalSegCfg .mA (0 :: 0 :: k :: L) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mD_1_nil_halts (R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD [1] R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD [1] R) [target_tm]⊢⁺
      (default <{{5}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (encRight R)))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem step_mD_1_succ_halts (r : ℕ) (L R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mD (1 :: (r + 1) :: L) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mD (1 :: (r + 1) :: L) R) [target_tm]⊢⁺
      ((ListBlank.cons (0 : Fin 2) (zWord r +> encLeft L)) <{{5}}
        (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (encRight R)))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, rWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔
      (m = .mD ∧ L = [1]) ∨ (∃ r L', m = .mD ∧ L = 1 :: (r + 1) :: L') := by
  constructor
  · intro h
    cases m with
    | mA =>
      rcases R with _ | ⟨_ | mR, _ | ⟨_ | _ | mR2, R2⟩⟩ <;> rcases L with _ | ⟨kL, L1⟩ <;>
        simp [stepMacro] at h
    | mD =>
      rcases L with _ | ⟨_ | _ | _ | kL, L1⟩
      · simp [stepMacro] at h
      · rcases L1 with _ | ⟨_ | r, L2⟩ <;> simp [stepMacro] at h
      · rcases L1 with _ | ⟨_ | r, L2⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases L2 with _ | ⟨_ | r2, L3⟩ <;> simp [stepMacro] at h
        · exact Or.inr ⟨r, L2, rfl, rfl⟩
      · rcases L1 with _ | ⟨kL2, L2⟩ <;> simp [stepMacro] at h
      · simp [stepMacro] at h
  · rintro (⟨rfl, rfl⟩ | ⟨r, L', rfl, rfl⟩) <;> rfl

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mA =>
    rcases R with _ | ⟨_ | mR, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_nil L
    · rcases R1 with _ | ⟨_ | _ | mR2, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_0_nil L
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_0_0 L R2
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_0_1 L R2
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_0_succ2 mR2 L R2
    · rcases L with _ | ⟨kL, L1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_ones_nil mR R1
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mA_ones_cons mR kL L1 R1
  | mD =>
    rcases L with _ | ⟨_ | _ | _ | kL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil R
    · rcases L1 with _ | ⟨_ | r, L2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0_nil R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0_0 L2 R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_0_succ r L2 R
    · rcases L1 with _ | ⟨_ | r, L2⟩
      · simp [stepMacro] at h
      · rcases L2 with _ | ⟨_ | r2, L3⟩
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_0_nil R
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_0_0 L3 R
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_1_0_succ r2 L3 R
      · simp [stepMacro] at h
    · rcases L1 with _ | ⟨kL2, L2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_2_nil R
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_2_cons kL2 L2 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_succ3 kL L1 R

@[simp]
def dfaOnes : ℕ → Fin 8 → Fin 8
  | 0, q => dfaStep q 1
  | m + 1, q => dfaStep (dfaOnes m q) 1

theorem dfaWord_oWord (m : ℕ) (q : Fin 8) : dfaWord (oWord m) q = dfaOnes m q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [oWord, dfaWord, ih, dfaOnes]

theorem validA_step_one : ∀ q : Fin 8, validState .mA (dfaStep q 1) = true → validState .mA q = true := by
  decide

theorem validA_of_dfaOnes : ∀ (m : ℕ) (q : Fin 8),
    validState .mA (dfaOnes m q) = true → validState .mA q = true
  | 0, q, h => validA_step_one q h
  | m + 1, q, h => validA_of_dfaOnes m q (validA_step_one (dfaOnes m q) h)

theorem stepMacro_valid (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ)
    (hv : ValidSeg (m, L, R)) (h : stepMacro m L R = some (m', L', R')) :
    ValidSeg (m', L', R') := by
  cases m with
  | mA =>
    rcases R with _ | ⟨_ | mR, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · rcases R1 with _ | ⟨_ | _ | mR2, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord] at hv ⊢
        generalize dfaR R2 = q at hv ⊢
        revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord] at hv ⊢
        generalize dfaR R2 = q at hv ⊢
        revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord] at hv ⊢
        generalize dfaWord (oWord mR2) (dfaR R2) = q at hv ⊢
        revert q hv; decide
    · rcases L with _ | ⟨kL, L1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord] at hv ⊢
        rw [dfaWord_oWord] at hv
        exact validA_of_dfaOnes mR (dfaR R1) hv
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord] at hv ⊢
        rw [dfaWord_oWord] at hv
        exact validA_of_dfaOnes mR (dfaR R1) hv
  | mD =>
    dsimp [ValidSeg] at hv
    rcases L with _ | ⟨_ | _ | _ | kL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaR, rWord, dfaWord]; generalize dfaR R = q at hv ⊢; revert q hv; decide
    · rcases L1 with _ | ⟨_ | r, L2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, dfaWord]; generalize dfaR R = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord]
        generalize dfaR R = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, dfaWord]; generalize dfaR R = q at hv ⊢; revert q hv; decide
    · rcases L1 with _ | ⟨_ | r, L2⟩
      · simp [stepMacro] at h
      · rcases L2 with _ | ⟨_ | r2, L3⟩
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord]
          generalize dfaR R = q at hv ⊢; revert q hv; decide
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord]
          generalize dfaR R = q at hv ⊢; revert q hv; decide
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
          dsimp [ValidSeg, dfaR, rWord, oWord, dfaWord]
          generalize dfaR R = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h
    · rcases L1 with _ | ⟨kL2, L2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, dfaWord]; generalize dfaR R = q at hv ⊢; revert q hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaR, rWord, dfaWord]; generalize dfaR R = q at hv ⊢; revert q hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaR, rWord, dfaWord]; generalize dfaR R = q at hv ⊢; revert q hv; decide

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mA_drain (L R : List ℕ) (hs : ValidSeg (.mA, L, R)) :
    ∃ cfg', ((evalSegCfg .mA L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    cases hsm : stepMacro .mA L [] with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound .mA L [] m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacro_valid .mA L [] m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff .mA L []).mp hsm with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
  | cons d Rt ih =>
    rcases d with _ | mR
    · cases hsm : stepMacro .mA L (0 :: Rt) with
      | some s' =>
        rcases s' with ⟨m', L', R'⟩
        exact ⟨evalCfg (m', L', R'), segmented_step_sound .mA L (0 :: Rt) m' L' R' hsm,
          Or.inl ⟨(m', L', R'), stepMacro_valid .mA L (0 :: Rt) m' L' R' hs hsm, rfl⟩⟩
      | none =>
        rcases (stepMacro_none_iff .mA L (0 :: Rt)).mp hsm with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
    · rcases L with _ | ⟨kL, L1⟩
      · exact stepOut_trans
          (segmented_step_sound .mA [] ((mR + 1) :: Rt) .mA [] Rt rfl)
          (ih [] (stepMacro_valid .mA [] ((mR + 1) :: Rt) .mA [] Rt hs rfl))
      · exact stepOut_trans
          (segmented_step_sound .mA (kL :: L1) ((mR + 1) :: Rt) .mA ((mR + kL + 1) :: L1) Rt rfl)
          (ih ((mR + kL + 1) :: L1)
            (stepMacro_valid .mA (kL :: L1) ((mR + 1) :: Rt) .mA ((mR + kL + 1) :: L1) Rt hs rfl))

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mA => exact step_mA_drain L R hs
  | mD =>
    cases hsm : stepMacro .mD L R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound .mD L R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacro_valid .mD L R m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff .mD L R).mp hsm with
        ⟨_, rfl⟩ | ⟨r, L', _, rfl⟩
      · rcases step_mD_1_nil_halts R with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · rcases step_mD_1_succ_halts r L' R with ⟨cfg_h, hplus, hhalt⟩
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
    ⟨[.mA, .mD], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inr segsL_boundary_aligned)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, rfl, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC
