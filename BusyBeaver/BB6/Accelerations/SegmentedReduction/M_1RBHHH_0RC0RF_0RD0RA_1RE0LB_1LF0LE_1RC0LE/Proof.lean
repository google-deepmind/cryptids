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
# Busy Beaver Machine `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` (1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE, 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE)
-- E1 mirror twin of 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE (mirror = true,
-- sigma sibling->anchor: A->D, B->E, C->C, D->F, E->A, F->B; 1-step entry to (.mEmptyE, [], [.r1])).

def anchor_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus
      (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl)
      ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, Tape.write, zero_cons_default, default_head,
      default_tail])
local macro "step1" : tactic =>
  `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

-- ============================================================================
-- 1. Segmented State Space, Half-Tape Encodings, and Bilateral Nowhere-Density
-- ============================================================================

/-- Three outer checkpoint modes at left-empty bounces and active B-sweeps. -/
inductive SegMode where
  | mEmptyC
  | mEmptyE
  | mSweepB
deriving DecidableEq, Repr

/-- Left half-tape sweep tokens `[1, 0]` and `[1, 0, 0]`, avoiding `[1, 1]`. -/
inductive LBodyTok where
  | u10
  | u100
deriving DecidableEq, Repr

/-- Right half-tape tokens `[0]`, `[1, 0]`, `[1, 1, 0]`, avoiding `[1, 1, 1]`. -/
inductive RTok where
  | r0
  | r1
  | r2
deriving DecidableEq, Repr

@[simp]
def lbWord : LBodyTok → List (Fin 2)
  | .u10 => [1, 0]
  | .u100 => [1, 0, 0]

@[simp]
def rWord : RTok → List (Fin 2)
  | .r0 => [0]
  | .r1 => [1, 0]
  | .r2 => [1, 1, 0]

@[simp]
def encLB : List LBodyTok → zB
  | [] => default
  | tok :: L => lbWord tok +> encLB L

@[simp]
def encR : List RTok → zB
  | [] => default
  | r :: R => rWord r +> encR R

/-- Canonical right-stack invariant: no trailing `.r0` and no `.r0 :: .r2` adjacency. -/
@[simp]
def ValidR : List RTok → Prop
  | [] => True
  | [.r0] => False
  | .r0 :: .r2 :: _ => False
  | .r0 :: t :: Rt => ValidR (t :: Rt)
  | .r1 :: Rt => ValidR Rt
  | .r2 :: Rt => ValidR Rt

@[simp]
def HeadNot2 : List RTok → Prop
  | .r2 :: _ => False
  | _ => True

abbrev SegState := SegMode × List LBodyTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg : SegState → Prop
  | (.mEmptyC, L, R) => L = [] ∧ ValidR R ∧ HeadNot2 R
  | (.mEmptyE, L, R) => L = [] ∧ ValidR R ∧ HeadNot2 R
  | (.mSweepB, [], _) => False
  | (.mSweepB, _ :: _, R) => ValidR R

@[simp]
def topLB : List LBodyTok → List (Fin 2)
  | [] => []
  | tok :: _ => lbWord tok

@[simp]
def tailLB : List LBodyTok → List (List (Fin 2))
  | [] => []
  | _ :: L => L.map lbWord

@[simp]
def anchor_segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topLB s.2.1), .finWord (tailLB s.2.1)]

@[simp]
def anchor_segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem evalSegRegion_lbWord (L : List LBodyTok) :
    evalSegRegion (.finWord (L.map lbWord)) +> (default : zB) = encLB L := by
  induction L with
  | nil => simp [evalSegRegion, encLB, listblank_append_nil]
  | cons tok rest ih =>
    simp only [List.map_cons, evalSegRegion, encLB, ← ih]
    exact listblank_append_right_assoc (lbWord tok)
      (evalSegRegion (.finWord (rest.map lbWord))) default

theorem evalSegRegion_rWord (R : List RTok) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encR R := by
  induction R with
  | nil => simp [evalSegRegion, encR, listblank_append_nil]
  | cons r rest ih =>
    simp only [List.map_cons, evalSegRegion, encR, ← ih]
    exact listblank_append_right_assoc (rWord r)
      (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List LBodyTok) (R : List RTok) :
    evalSegmentedHalf (anchor_segsL (m, L, R)) = encLB L := by
  cases L with
  | nil =>
    simp [anchor_segsL, topLB, tailLB, evalSegmentedHalf, evalSegRegion, encLB,
      listblank_append_nil]
  | cons tok rest =>
    simp only [anchor_segsL, topLB, tailLB, evalSegmentedHalf, evalSegRegion, encLB,
      evalSegRegion_lbWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List LBodyTok) (R : List RTok) :
    evalSegmentedHalf (anchor_segsR (m, L, R)) = encR R :=
  evalSegRegion_rWord R

theorem noFactor_11_zero_cons (u : zB) (hu : WordRunStack.NoFactor [1, 1] u) :
    WordRunStack.NoFactor [1, 1] ((0 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1] (0 : Fin 2) u hu 0
    (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_11_lbWord (tok : LBodyTok) (u : zB)
    (hu : WordRunStack.NoFactor [1, 1] u) :
    WordRunStack.NoFactor [1, 1] (lbWord tok +> u) := by
  cases tok with
  | u10 =>
    have h0 := noFactor_11_zero_cons u hu
    simp only [lbWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1] (1 : Fin 2) _ h0 1
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | u100 =>
    have h0 := noFactor_11_zero_cons ((0 : Fin 2) >> u) (noFactor_11_zero_cons u hu)
    simp only [lbWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1] (1 : Fin 2) _ h0 1
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_11_encLB :
    ∀ L : List LBodyTok, WordRunStack.NoFactor [1, 1] (encLB L)
  | [] => WordRunStack.noFactor_default [1, 1] 0 (by decide) (by decide)
  | tok :: L => noFactor_11_lbWord tok (encLB L) (noFactor_11_encLB L)

theorem noFactor_111_zero_cons (u : zB) (hu : WordRunStack.NoFactor [1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1] ((0 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (0 : Fin 2) u hu 0
    (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_111_rWord (r : RTok) (u : zB)
    (hu : WordRunStack.NoFactor [1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1] (rWord r +> u) := by
  have h0 := noFactor_111_zero_cons u hu
  have h10 : WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (1 : Fin 2) _ h0 1
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  cases r with
  | r0 => simpa [rWord, ListBlank.append] using h0
  | r1 => simpa [rWord, ListBlank.append] using h10
  | r2 =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] (1 : Fin 2) _ h10 2
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_zero]; decide)

theorem noFactor_111_encR :
    ∀ R : List RTok, WordRunStack.NoFactor [1, 1, 1] (encR R)
  | [] => WordRunStack.noFactor_default [1, 1, 1] 0 (by decide) (by decide)
  | r :: R => noFactor_111_rWord r (encR R) (noFactor_111_encR R)

theorem anchor_segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg anchor_segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg anchor_segsL [1, 1]
    (fun ⟨_, L, _⟩ _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_11_encLB L)

theorem anchor_segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg anchor_segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg anchor_segsR [1, 1, 1]
    (fun ⟨_, _, R⟩ _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_111_encR R)

theorem anchor_segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (anchor_segsL s).length ≤ 3 ∧ (anchor_segsR s).length ≤ 3 := by
  simp [anchor_segsL, anchor_segsR]

@[simp]
def evalSegCfg : SegMode → List LBodyTok → List RTok → Cfg (Fin 2) (Fin 6)
  | .mEmptyC, L, R => (applyView (.id []) (encLB L)) <{{2}} (applyView (.id []) (encR R))
  | .mEmptyE, L, R => (applyView (.id []) (encLB L)) <{{4}} (applyView (.id []) (encR R))
  | .mSweepB, L, R => (applyView (.id []) (encLB L)) {{1}}> (applyView (.id []) (encR R))

@[simp]
def anchor_evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem anchor_valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (anchor_evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (anchor_segsL s)),
          applyView vR (evalSegmentedHalf (anchor_segsR s))⟩⟩) ∨
        (anchor_evalCfg s = (applyView vL (evalSegmentedHalf (anchor_segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (anchor_segsR s)))) ∨
        (anchor_evalCfg s = (applyView vL (evalSegmentedHalf (anchor_segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (anchor_segsR s)))) := by
  intro m
  cases m with
  | mEmptyC =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEmptyE =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mSweepB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)


-- ============================================================================
-- 2. Right-Stack Operations and Affine Operator Potential `evalR`
-- ============================================================================

@[simp]
def push0R : List RTok → List RTok
  | [] => []
  | t :: Rt => .r0 :: t :: Rt

@[simp]
def push1R : List RTok → List RTok
  | [] => [.r1]
  | .r0 :: Rt => .r1 :: Rt
  | .r1 :: Rt => .r2 :: Rt
  | .r2 :: Rt => .r2 :: Rt

theorem zero_cons_encR (R : List RTok) :
    (0 : Fin 2) >> encR R = encR (push0R R) := by
  cases R <;> simp [push0R, encR, rWord, ListBlank.append, zero_cons_default]

theorem one_cons_encR {R : List RTok} (hn2 : HeadNot2 R) :
    (1 : Fin 2) >> encR R = encR (push1R R) := by
  rcases R with _ | ⟨r, Rt⟩
  · simp [push1R, encR, rWord, ListBlank.append, zero_cons_default]
  · cases r with
    | r0 => simp [push1R, encR, rWord, ListBlank.append]
    | r1 => simp [push1R, encR, rWord, ListBlank.append]
    | r2 => nomatch hn2

theorem validR_0_inv {Rt : List RTok} (hv : ValidR (.r0 :: Rt)) :
    ValidR Rt ∧ HeadNot2 Rt := by
  rcases Rt with _ | ⟨r, Rtt⟩
  · nomatch hv
  · cases r with
    | r0 => exact ⟨hv, trivial⟩
    | r1 => exact ⟨hv, trivial⟩
    | r2 => nomatch hv

theorem validR_push0R {R : List RTok} (hv : ValidR R) (hn2 : HeadNot2 R) :
    ValidR (push0R R) ∧ HeadNot2 (push0R R) := by
  rcases R with _ | ⟨r, Rt⟩
  · exact ⟨trivial, trivial⟩
  · cases r with
    | r0 => exact ⟨hv, trivial⟩
    | r1 => exact ⟨hv, trivial⟩
    | r2 => nomatch hn2

theorem validR_push1R {R : List RTok} (hv : ValidR R) (hn2 : HeadNot2 R) :
    ValidR (push1R R) := by
  rcases R with _ | ⟨r, Rt⟩
  · exact trivial
  · cases r with
    | r0 => exact (validR_0_inv hv).1
    | r1 => exact hv
    | r2 => nomatch hn2

theorem encR_1_push0R (rt : List RTok) :
    (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encR rt =
      encR (.r1 :: push0R rt) := by
  rw [zero_cons_encR]
  rfl

@[simp]
def stepR : RTok → ℕ → ℕ
  | .r0, x => 2 * x + 1
  | .r1, x => x + 1
  | .r2, x => 2 * x + 3

@[simp]
def evalR : List RTok → ℕ → ℕ
  | [], x => x
  | r :: Rt, x => evalR Rt (stepR r x)

theorem stepR_mono (r : RTok) {x y : ℕ} (h : x ≤ y) : stepR r x ≤ stepR r y := by
  cases r <;> simp only [stepR] <;> omega

theorem stepR_strictMono (r : RTok) {x y : ℕ} (h : x < y) : stepR r x < stepR r y := by
  cases r <;> simp only [stepR] <;> omega

theorem evalR_mono : ∀ (R : List RTok) {x y : ℕ}, x ≤ y → evalR R x ≤ evalR R y
  | [], _, _, h => h
  | r :: Rt, _, _, h => evalR_mono Rt (stepR_mono r h)

theorem evalR_strictMono : ∀ (R : List RTok) {x y : ℕ}, x < y → evalR R x < evalR R y
  | [], _, _, h => h
  | r :: Rt, _, _, h => evalR_strictMono Rt (stepR_strictMono r h)

theorem evalR_ge_self : ∀ (R : List RTok) (x : ℕ), x ≤ evalR R x
  | [], x => le_rfl
  | r :: Rt, x => by
    have h1 : x ≤ stepR r x := by cases r <;> simp only [stepR] <;> omega
    exact le_trans h1 (evalR_ge_self Rt (stepR r x))

theorem evalR_add_le : ∀ (R : List RTok) (x d : ℕ), evalR R x + d ≤ evalR R (x + d)
  | [], x, d => le_rfl
  | r :: Rt, x, d => by
    have h1 : stepR r x + d ≤ stepR r (x + d) := by
      cases r <;> simp only [stepR] <;> omega
    exact le_trans (evalR_add_le Rt (stepR r x) d) (evalR_mono Rt h1)

theorem evalR_push1R_le (rt : List RTok) (hn2 : HeadNot2 rt) (x : ℕ) :
    evalR (push1R rt) x ≤ evalR rt (2 * x + 2) := by
  rcases rt with _ | ⟨r, s⟩
  · simp [push1R, evalR, stepR]; omega
  · cases r with
    | r0 =>
      simp only [push1R, evalR, stepR]
      exact evalR_mono s (by omega)
    | r1 =>
      simp only [push1R, evalR, stepR]
      exact evalR_mono s (by omega)
    | r2 => nomatch hn2

theorem evalR_push1R_push0R_le (rt : List RTok) (hn2 : HeadNot2 rt) (x : ℕ) :
    evalR (push1R (push0R rt)) x ≤ evalR (push1R rt) (2 * x + 2) := by
  rcases rt with _ | ⟨r, s⟩
  · simp [push0R, push1R, evalR, stepR]; omega
  · cases r with
    | r0 =>
      simp only [push0R, push1R, evalR, stepR]
      exact evalR_mono s (by omega)
    | r1 =>
      simp only [push0R, push1R, evalR, stepR]
      exact evalR_mono s (by omega)
    | r2 => nomatch hn2

-- ============================================================================
-- 3. Right-Excursion Return Descriptors & Micro-Step Lemmas
-- ============================================================================

inductive RetOut where
  | d0_10 (rt : List RTok)
  | d0_hi (u : List RTok)
  | d1 (rt : List RTok)
  | d2 (rt : List RTok)
  | d2_hi (rtt : List RTok)
  | d3 (rt : List RTok)
  | d4 (rt : List RTok)
  | d5 (rt : List RTok)

@[simp]
def RetCfg (W : zB) : RetOut → Cfg (Fin 2) (Fin 6)
  | .d0_10 rt => W <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encR rt)
  | .d0_hi u => W <{{0}} encR (.r1 :: .r1 :: u)
  | .d1 rt => W <{{1}} ((0 : Fin 2) >> encR rt)
  | .d2 rt => W <{{2}} encR rt
  | .d2_hi rtt => W <{{2}} encR (.r2 :: rtt)
  | .d3 rt => W <{{3}} ((0 : Fin 2) >> encR rt)
  | .d4 rt => W <{{4}} encR (.r1 :: rt)
  | .d5 rt => W <{{5}} ((0 : Fin 2) >> encR rt)

@[simp]
def RetValid (allow2Hi : Bool) : RetOut → Prop
  | .d0_10 rt => ValidR rt ∧ HeadNot2 rt
  | .d0_hi u => ValidR u
  | .d1 rt => ValidR rt ∧ HeadNot2 rt
  | .d2 rt => ValidR rt ∧ HeadNot2 rt
  | .d2_hi rtt => allow2Hi = true ∧ ValidR rtt
  | .d3 rt => ValidR rt
  | .d4 rt => ValidR rt
  | .d5 rt => ValidR rt ∧ HeadNot2 rt

@[simp]
def RetBound (Re : List RTok) : RetOut → Prop
  | .d0_10 rt => ∀ x, 4 ≤ x → evalR (push1R rt) x ≤ evalR Re x
  | .d0_hi u => ∀ x, 4 ≤ x → evalR (.r1 :: .r1 :: u) (4 * x + 3) ≤ evalR Re x
  | .d1 rt => ∀ x, 4 ≤ x → evalR (.r0 :: rt) x ≤ evalR Re x
  | .d2 rt => ∀ x, 4 ≤ x → evalR rt x ≤ evalR Re (x + 1)
  | .d2_hi rtt => ∀ x, 4 ≤ x → evalR (.r2 :: rtt) x ≤ evalR Re (x + 1)
  | .d3 rt => ∀ x, 4 ≤ x → evalR rt x ≤ evalR Re (x + 1)
  | .d4 rt => ∀ x, 4 ≤ x → evalR (.r1 :: rt) x ≤ evalR Re (x + 1)
  | .d5 rt => ∀ x, 4 ≤ x → evalR (push1R rt) x ≤ evalR Re (x + 1)

theorem retBound_mono {Re1 Re2 : List RTok} {d : RetOut}
    (hRe : ∀ z, 4 ≤ z → evalR Re1 z ≤ evalR Re2 z)
    (hb : RetBound Re1 d) : RetBound Re2 d := by
  cases d with
  | d0_10 rt => intro x hx; exact le_trans (hb x hx) (hRe x hx)
  | d0_hi u => intro x hx; exact le_trans (hb x hx) (hRe x hx)
  | d1 rt => intro x hx; exact le_trans (hb x hx) (hRe x hx)
  | d2 rt => intro x hx; exact le_trans (hb x hx) (hRe (x + 1) (by omega))
  | d2_hi rtt => intro x hx; exact le_trans (hb x hx) (hRe (x + 1) (by omega))
  | d3 rt => intro x hx; exact le_trans (hb x hx) (hRe (x + 1) (by omega))
  | d4 rt => intro x hx; exact le_trans (hb x hx) (hRe (x + 1) (by omega))
  | d5 rt => intro x hx; exact le_trans (hb x hx) (hRe (x + 1) (by omega))

inductive ExPhase where
  | phB
  | ph1
  | ph10

@[simp]
def phAllow2Hi : ExPhase → Bool
  | .phB => true
  | _ => false

@[simp]
def phRe : ExPhase → List RTok → List RTok
  | .phB, R => R
  | .ph1, Rt => .r2 :: Rt
  | .ph10, Rt => .r1 :: Rt

@[simp]
def phMu (ph : ExPhase) (R : List RTok) : ℕ :=
  2 * evalR (phRe ph R) 4 + (match ph with | .phB => 1 | _ => 0)

@[simp]
def phCfg : ExPhase → List RTok → zB → Cfg (Fin 2) (Fin 6)
  | .phB, R, W => W {{1}}> encR R
  | .ph1, Rt, W => ((1 : Fin 2) >> W) {{1}}> encR (.r1 :: Rt)
  | .ph10, Rt, W => ((1 : Fin 2) >> (0 : Fin 2) >> W) {{1}}> encR Rt

@[simp]
def cfgHalt (W : zB) (rt : List RTok) : Cfg (Fin 2) (Fin 6) :=
  RetCfg ((1 : Fin 2) >> W) (.d3 rt)

theorem step_cfgHalt_isNone (W : zB) (rt : List RTok) :
    (step anchor_tm (cfgHalt W rt)).isNone := by
  simp [cfgHalt, RetCfg, Turing.ListBlank.head_cons, step, anchor_tm]

-- Micro-steps for `phB`:
theorem step_phB_nil (W : zB) :
    (phCfg .phB [] W) [anchor_tm]⊢⁺ RetCfg W (.d2 [.r1]) := by
  simp only [phCfg, RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_phB_0_0 (Rtt : List RTok) (W : zB) :
    (phCfg .phB (.r0 :: .r0 :: Rtt) W) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r1 :: Rtt)) := by
  simp only [phCfg, RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_phB_0_1 (Rtt : List RTok) (W : zB) :
    (phCfg .phB (.r0 :: .r1 :: Rtt) W) [anchor_tm]⊢⁺ RetCfg W (.d2_hi Rtt) := by
  simp only [phCfg, RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_phB_1 (Rt : List RTok) (W : zB) :
    (phCfg .phB (.r1 :: Rt) W) [anchor_tm]⊢⁺ phCfg .ph10 Rt W := by
  rcases Rt with _ | ⟨r, Rtt⟩
  · simp only [phCfg, encR, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases r <;>
      (simp only [phCfg, encR, rWord, ListBlank.append,
         Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
       execute)

theorem step_phB_2 (Rt : List RTok) (W : zB) :
    (phCfg .phB (.r2 :: Rt) W) [anchor_tm]⊢⁺ phCfg .ph10 Rt ((0 : Fin 2) >> W) := by
  rcases Rt with _ | ⟨r, Rtt⟩
  · simp only [phCfg, encR, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases r <;>
      (simp only [phCfg, encR, rWord, ListBlank.append,
         Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
       execute)

-- Micro-steps for `(0 >> W)` (`pop0`):
theorem step_pop0_d0_10 (W : zB) (rt : List RTok) (hn2 : HeadNot2 rt) :
    (RetCfg ((0 : Fin 2) >> W) (.d0_10 rt)) [anchor_tm]⊢⁺
      RetCfg W (.d1 (.r1 :: push1R rt)) := by
  simp only [RetCfg, ← one_cons_encR hn2, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d0_hi (W : zB) (u : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d0_hi u)) [anchor_tm]⊢⁺ phCfg .ph1 (.r1 :: u) W := by
  simp only [RetCfg, phCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d1 (W : zB) (rt : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d1 rt)) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r1 :: rt)) := by
  simp only [RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d2 (W : zB) (rt : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d2 rt)) [anchor_tm]⊢⁺ RetCfg W (.d5 rt) := by
  simp only [RetCfg, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d3 (W : zB) (rt : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d3 rt)) [anchor_tm]⊢⁺ RetCfg W (.d4 rt) := by
  simp only [RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d4 (W : zB) (rt : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d4 rt)) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r0 :: .r1 :: rt)) := by
  simp only [RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d5_nil (W : zB) :
    (RetCfg ((0 : Fin 2) >> W) (.d5 [])) [anchor_tm]⊢⁺ RetCfg W (.d0_10 []) := by
  simp only [RetCfg, encR, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default]
  execute

theorem step_pop0_d5_0 (W : zB) (rtt : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d5 (.r0 :: rtt))) [anchor_tm]⊢⁺ RetCfg W (.d0_10 rtt) := by
  simp only [RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop0_d5_1 (W : zB) (rtt : List RTok) :
    (RetCfg ((0 : Fin 2) >> W) (.d5 (.r1 :: rtt))) [anchor_tm]⊢⁺ RetCfg W (.d0_hi rtt) := by
  simp only [RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Micro-steps for `(1 >> W)` (`pop1` / `ph1` / `ph10`):
theorem step_pop1_d0_10 (W : zB) (rt : List RTok) (hn2 : HeadNot2 rt) :
    (RetCfg ((1 : Fin 2) >> W) (.d0_10 rt)) [anchor_tm]⊢⁺
      RetCfg W (.d2 (.r0 :: .r1 :: push1R rt)) := by
  simp only [RetCfg, ← one_cons_encR hn2, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop1_d0_hi (W : zB) (u : List RTok) :
    (RetCfg ((1 : Fin 2) >> W) (.d0_hi u)) [anchor_tm]⊢⁺
      phCfg .ph10 (.r1 :: u) ((0 : Fin 2) >> W) := by
  rcases u with _ | ⟨r, ut⟩
  · simp only [RetCfg, phCfg, encR, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases r <;>
      (simp only [RetCfg, phCfg, encR, rWord, ListBlank.append,
         Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
       execute)

theorem step_pop1_d1 (W : zB) (rt : List RTok) :
    (RetCfg ((1 : Fin 2) >> W) (.d1 rt)) [anchor_tm]⊢⁺ phCfg .ph10 rt W := by
  rcases rt with _ | ⟨r, rtt⟩
  · simp only [RetCfg, phCfg, encR, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute
  · cases r <;>
      (simp only [RetCfg, phCfg, encR, rWord, ListBlank.append,
         Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
       execute)

theorem step_pop1_d2 (W : zB) (rt : List RTok) :
    (RetCfg ((1 : Fin 2) >> W) (.d2 rt)) [anchor_tm]⊢⁺ RetCfg W (.d3 rt) := by
  simp only [RetCfg, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop1_d2_hi (W : zB) (rtt : List RTok) :
    (RetCfg ((1 : Fin 2) >> W) (.d2_hi rtt)) [anchor_tm]⊢⁺ RetCfg W (.d3 (.r2 :: rtt)) := by
  simp only [RetCfg, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop1_d4 (W : zB) (rt : List RTok) :
    (RetCfg ((1 : Fin 2) >> W) (.d4 rt)) [anchor_tm]⊢⁺ RetCfg W (.d1 (.r1 :: rt)) := by
  simp only [RetCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_pop1_d5 (W : zB) (rt : List RTok) :
    (RetCfg ((1 : Fin 2) >> W) (.d5 rt)) [anchor_tm]⊢⁺ RetCfg W (.d5 (push0R rt)) := by
  simp only [RetCfg, ← zero_cons_encR, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons]
  execute

theorem step_pop00_d0_hi (W : zB) (u : List RTok) :
    (RetCfg ((0 : Fin 2) >> (0 : Fin 2) >> W) (.d0_hi u)) [anchor_tm]⊢⁺
      phCfg .ph10 (.r1 :: .r1 :: u) W := by
  simp only [RetCfg, phCfg, encR, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- ============================================================================
-- 4. Strong-Induction Right-Excursion Theorem `excur_main`
-- ============================================================================

def ExcurResult (allow2Hi : Bool) (Re : List RTok) (W : zB) (c₀ : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((c₀) [anchor_tm]⊢* cfg') ∧
    ((∃ d, RetValid allow2Hi d ∧ RetBound Re d ∧ cfg' = RetCfg W d) ∨
      (step anchor_tm cfg').isNone)

def ExcurResultPlus (allow2Hi : Bool) (Re : List RTok) (W : zB) (c₀ : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', ((c₀) [anchor_tm]⊢⁺ cfg') ∧
    ((∃ d, RetValid allow2Hi d ∧ RetBound Re d ∧ cfg' = RetCfg W d) ∨
      (step anchor_tm cfg').isNone)

theorem excurPlus_of_stepPlus_star {allow2Hi : Bool} {Re : List RTok} {W : zB}
    {c₀ c₁ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₀ [anchor_tm]⊢⁺ c₁)
    (h2 : ExcurResult allow2Hi Re W c₁) :
    ExcurResultPlus allow2Hi Re W c₀ := by
  rcases h2 with ⟨cfg', hs, post⟩
  exact ⟨cfg', stepPlus_stepStar_stepPlus h1 hs, post⟩

theorem excurStar_of_plus {allow2Hi : Bool} {Re : List RTok} {W : zB}
    {c₀ : Cfg (Fin 2) (Fin 6)}
    (h : ExcurResultPlus allow2Hi Re W c₀) :
    ExcurResult allow2Hi Re W c₀ := by
  rcases h with ⟨cfg', hp, post⟩
  exact ⟨cfg', stepPlus_stepStar hp, post⟩

theorem excurPlus_mono {allow2Hi : Bool} {Re1 Re2 : List RTok} {W : zB}
    {c₀ : Cfg (Fin 2) (Fin 6)}
    (hRe : ∀ z, 4 ≤ z → evalR Re1 z ≤ evalR Re2 z)
    (h : ExcurResultPlus allow2Hi Re1 W c₀) :
    ExcurResultPlus allow2Hi Re2 W c₀ := by
  rcases h with ⟨cfg', hp, post⟩
  refine ⟨cfg', hp, ?_⟩
  rcases post with ⟨d, hv, hb, rfl⟩ | hh
  · exact Or.inl ⟨d, hv, retBound_mono hRe hb, rfl⟩
  · exact Or.inr hh

/-- Pops one `0` cell above `W` using the outer strong-induction hypothesis `ih`. -/
theorem pop0_step (M : ℕ)
    (ih : ∀ m < M, ∀ ph R W, phMu ph R = m → ValidR R →
      ExcurResultPlus (phAllow2Hi ph) (phRe ph R) W (phCfg ph R W))
    (Re_mid Re_out : List RTok) (W : zB) (d : RetOut)
    (hv : RetValid false d) (hb : RetBound Re_mid d)
    (hH : ∀ x, 4 ≤ x → evalR Re_mid (2 * x + 2) ≤ evalR Re_out x)
    (hM : 2 * evalR Re_mid 4 < M) :
    ExcurResultPlus false Re_out W (RetCfg ((0 : Fin 2) >> W) d) := by
  cases d with
  | d0_10 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    refine ⟨RetCfg W (.d1 (.r1 :: push1R rt)), step_pop0_d0_10 W rt hn2,
      Or.inl ⟨.d1 (.r1 :: push1R rt), ⟨validR_push1R hvrt hn2, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, evalR, stepR]
    exact le_trans (hb (2 * x + 1 + 1) (by omega)) (le_trans (evalR_mono Re_mid (by omega)) (hH x hx))
  | d0_hi u =>
    have h1 := step_pop0_d0_hi W u
    have hmu : phMu .ph1 (.r1 :: u) < M := by
      dsimp only [phMu, phRe, evalR, stepR]
      have hb4 := hb 4 (by omega)
      dsimp only [RetBound, evalR, stepR] at hb4
      have hm1 : evalR u (2 * 4 + 3 + 1) ≤ evalR u (4 * 4 + 3 + 1 + 1) := evalR_mono u (by omega)
      omega
    have hsub := ih (phMu .ph1 (.r1 :: u)) hmu .ph1 (.r1 :: u) W rfl hv
    refine excurPlus_of_stepPlus_star h1 (excurStar_of_plus (excurPlus_mono ?_ hsub))
    intro x hx
    dsimp only [phRe, evalR, stepR]
    have hbx := hb x hx
    dsimp only [RetBound, evalR, stepR] at hbx
    have hm1 : evalR u (2 * x + 3 + 1) ≤ evalR u (4 * x + 3 + 1 + 1) := evalR_mono u (by omega)
    have hm2 : evalR Re_mid x ≤ evalR Re_mid (2 * x + 2) := evalR_mono Re_mid (by omega)
    exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH x hx)))
  | d1 rt =>
    rcases hv with ⟨hvrt, _⟩
    refine ⟨RetCfg W (.d2 (.r1 :: rt)), step_pop0_d1 W rt,
      Or.inl ⟨.d2 (.r1 :: rt), ⟨hvrt, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, evalR, stepR]
    have hbx := hb x hx
    dsimp only [RetBound, evalR, stepR] at hbx
    have hm1 : evalR rt (x + 1) ≤ evalR rt (2 * x + 1) := evalR_mono rt (by omega)
    have hm2 : evalR Re_mid x ≤ evalR Re_mid (2 * (x + 1) + 2) := evalR_mono Re_mid (by omega)
    exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH (x + 1) (by omega))))
  | d2 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    refine ⟨RetCfg W (.d5 rt), step_pop0_d2 W rt, Or.inl ⟨.d5 rt, ⟨hvrt, hn2⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound] at *
    have hp := evalR_push1R_le rt hn2 x
    have hbx := hb (2 * x + 2) (by omega)
    have hm2 : evalR Re_mid (2 * x + 2 + 1) ≤ evalR Re_mid (2 * (x + 1) + 2) :=
      evalR_mono Re_mid (by omega)
    exact le_trans hp (le_trans hbx (le_trans hm2 (hH (x + 1) (by omega))))
  | d2_hi rtt => nomatch hv.1
  | d3 rt =>
    refine ⟨RetCfg W (.d4 rt), step_pop0_d3 W rt, Or.inl ⟨.d4 rt, hv, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, evalR, stepR] at *
    have hbx := hb (x + 1) (by omega)
    have hm2 : evalR Re_mid (x + 1 + 1) ≤ evalR Re_mid (2 * (x + 1) + 2) :=
      evalR_mono Re_mid (by omega)
    exact le_trans hbx (le_trans hm2 (hH (x + 1) (by omega)))
  | d4 rt =>
    refine ⟨RetCfg W (.d2 (.r0 :: .r1 :: rt)), step_pop0_d4 W rt,
      Or.inl ⟨.d2 (.r0 :: .r1 :: rt), ⟨hv, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, evalR, stepR] at *
    have hbx := hb (2 * x + 1) (by omega)
    have hm2 : evalR Re_mid (2 * x + 1 + 1) ≤ evalR Re_mid (2 * (x + 1) + 2) :=
      evalR_mono Re_mid (by omega)
    exact le_trans hbx (le_trans hm2 (hH (x + 1) (by omega)))
  | d5 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    rcases rt with _ | ⟨r, rtt⟩
    · refine ⟨RetCfg W (.d0_10 []), step_pop0_d5_nil W,
        Or.inl ⟨.d0_10 [], ⟨trivial, trivial⟩, ?_, rfl⟩⟩
      intro x hx
      dsimp only [RetBound, push1R, evalR, stepR]
      have hge := evalR_ge_self Re_mid (2 * x + 2)
      exact le_trans (by omega) (le_trans hge (hH x hx))
    · cases r with
      | r0 =>
        rcases validR_0_inv hvrt with ⟨hvrtt, hn2rtt⟩
        refine ⟨RetCfg W (.d0_10 rtt), step_pop0_d5_0 W rtt,
          Or.inl ⟨.d0_10 rtt, ⟨hvrtt, hn2rtt⟩, ?_, rfl⟩⟩
        intro x hx
        have hp := evalR_push1R_le rtt hn2rtt x
        have hbx := hb (2 * x + 1) (by omega)
        dsimp only [RetBound, push1R, evalR, stepR] at hbx
        exact le_trans hp (le_trans (le_trans (evalR_mono rtt (by omega)) hbx)
          (le_trans (evalR_mono Re_mid (by omega)) (hH x hx)))
      | r1 =>
        refine ⟨RetCfg W (.d0_hi rtt), step_pop0_d5_1 W rtt, Or.inl ⟨.d0_hi rtt, hvrt, ?_, rfl⟩⟩
        intro x hx
        dsimp only [RetBound, evalR, stepR]
        have hbx := hb (2 * x + 1) (by omega)
        dsimp only [RetBound, push1R, evalR, stepR] at hbx
        exact le_trans (evalR_mono rtt (by omega))
          (le_trans hbx (le_trans (evalR_mono Re_mid (by omega)) (hH x hx)))
      | r2 => nomatch hn2

/-- Pops two `0` cells above `W` using the outer strong-induction hypothesis `ih`. -/
theorem pop00_step (M : ℕ)
    (ih : ∀ m < M, ∀ ph R W, phMu ph R = m → ValidR R →
      ExcurResultPlus (phAllow2Hi ph) (phRe ph R) W (phCfg ph R W))
    (Re_mid Re_out : List RTok) (W : zB) (d : RetOut)
    (hv : RetValid false d) (hb : RetBound Re_mid d)
    (hH : ∀ x, 4 ≤ x → evalR Re_mid (4 * x + 6) ≤ evalR Re_out x)
    (hM : 2 * evalR Re_mid 10 < M) :
    ExcurResultPlus false Re_out W (RetCfg ((0 : Fin 2) >> (0 : Fin 2) >> W) d) := by
  cases d with
  | d0_10 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    have hstep := stepPlus_trans (step_pop0_d0_10 ((0 : Fin 2) >> W) rt hn2)
      (step_pop0_d1 W (.r1 :: push1R rt))
    refine ⟨RetCfg W (.d2 (.r1 :: .r1 :: push1R rt)), hstep,
      Or.inl ⟨.d2 (.r1 :: .r1 :: push1R rt), ⟨validR_push1R hvrt hn2, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, evalR, stepR]
    have hbx := hb (x + 1 + 1) (by omega)
    have hm2 : evalR Re_mid (x + 1 + 1) ≤ evalR Re_mid (4 * (x + 1) + 6) :=
      evalR_mono Re_mid (by omega)
    exact le_trans hbx (le_trans hm2 (hH (x + 1) (by omega)))
  | d0_hi u =>
    have h1 := step_pop00_d0_hi W u
    have hmu : phMu .ph10 (.r1 :: .r1 :: u) < M := by
      dsimp only [phMu, phRe, evalR, stepR]
      have hb4 := hb 4 (by omega)
      dsimp only [RetBound, evalR, stepR] at hb4
      have hm1 : evalR u (4 + 1 + 1 + 1) ≤ evalR u (4 * 4 + 3 + 1 + 1) := evalR_mono u (by omega)
      have hm2 : evalR Re_mid 4 ≤ evalR Re_mid 10 := evalR_mono Re_mid (by omega)
      omega
    have hsub := ih (phMu .ph10 (.r1 :: .r1 :: u)) hmu .ph10 (.r1 :: .r1 :: u) W rfl hv
    refine excurPlus_of_stepPlus_star h1 (excurStar_of_plus (excurPlus_mono ?_ hsub))
    intro x hx
    dsimp only [phRe, evalR, stepR]
    have hbx := hb x hx
    dsimp only [RetBound, evalR, stepR] at hbx
    have hm1 : evalR u (x + 1 + 1 + 1) ≤ evalR u (4 * x + 3 + 1 + 1) := evalR_mono u (by omega)
    have hm2 : evalR Re_mid x ≤ evalR Re_mid (4 * x + 6) := evalR_mono Re_mid (by omega)
    exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH x hx)))
  | d1 rt =>
    rcases hv with ⟨hvrt, _⟩
    have hstep := stepPlus_trans (step_pop0_d1 ((0 : Fin 2) >> W) rt)
      (step_pop0_d2 W (.r1 :: rt))
    refine ⟨RetCfg W (.d5 (.r1 :: rt)), hstep, Or.inl ⟨.d5 (.r1 :: rt), ⟨hvrt, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, push1R, evalR, stepR]
    have hbx := hb (x + 1) (by omega)
    dsimp only [RetBound, evalR, stepR] at hbx
    have hm1 : evalR rt (2 * x + 3) ≤ evalR rt (2 * (x + 1) + 1) := evalR_mono rt (by omega)
    have hm2 : evalR Re_mid (x + 1) ≤ evalR Re_mid (4 * (x + 1) + 6) := evalR_mono Re_mid (by omega)
    exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH (x + 1) (by omega))))
  | d2 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    have h1 := step_pop0_d2 ((0 : Fin 2) >> W) rt
    rcases rt with _ | ⟨r, rtt⟩
    · have h2 := step_pop0_d5_nil W
      refine ⟨RetCfg W (.d0_10 []), stepPlus_trans h1 h2,
        Or.inl ⟨.d0_10 [], ⟨trivial, trivial⟩, ?_, rfl⟩⟩
      intro x hx
      dsimp only [RetBound, push1R, evalR, stepR]
      have hge := evalR_ge_self Re_mid (4 * x + 6)
      exact le_trans (by omega) (le_trans hge (hH x hx))
    · cases r with
      | r0 =>
        rcases validR_0_inv hvrt with ⟨hvrtt, hn2rtt⟩
        have h2 := step_pop0_d5_0 W rtt
        refine ⟨RetCfg W (.d0_10 rtt), stepPlus_trans h1 h2,
          Or.inl ⟨.d0_10 rtt, ⟨hvrtt, hn2rtt⟩, ?_, rfl⟩⟩
        intro x hx
        have hp := evalR_push1R_le rtt hn2rtt x
        have hbx := hb (x + 1) (by omega)
        dsimp only [RetBound, evalR, stepR] at hbx
        have hm1 : evalR rtt (2 * x + 2) ≤ evalR rtt (2 * (x + 1) + 1) := evalR_mono rtt (by omega)
        have hm2 : evalR Re_mid (x + 1 + 1) ≤ evalR Re_mid (4 * x + 6) :=
          evalR_mono Re_mid (by omega)
        exact le_trans hp (le_trans hm1 (le_trans hbx (le_trans hm2 (hH x hx))))
      | r1 =>
        have h2 := step_pop0_d5_1 W rtt
        refine ⟨RetCfg W (.d0_hi rtt), stepPlus_trans h1 h2, Or.inl ⟨.d0_hi rtt, hvrt, ?_, rfl⟩⟩
        intro x hx
        dsimp only [RetBound, evalR, stepR]
        have hbx := hb (4 * x + 4) (by omega)
        dsimp only [RetBound, evalR, stepR] at hbx
        have hm1 : evalR rtt (4 * x + 3 + 1 + 1) ≤ evalR rtt (4 * x + 4 + 1) :=
          evalR_mono rtt (by omega)
        have hm2 : evalR Re_mid (4 * x + 4 + 1) ≤ evalR Re_mid (4 * x + 6) :=
          evalR_mono Re_mid (by omega)
        exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH x hx)))
      | r2 => nomatch hn2
  | d2_hi rtt => nomatch hv.1
  | d3 rt =>
    have hstep := stepPlus_trans (step_pop0_d3 ((0 : Fin 2) >> W) rt)
      (step_pop0_d4 W rt)
    refine ⟨RetCfg W (.d2 (.r0 :: .r1 :: rt)), hstep,
      Or.inl ⟨.d2 (.r0 :: .r1 :: rt), ⟨hv, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, evalR, stepR] at *
    have hbx := hb (2 * x + 1 + 1) (by omega)
    have hm2 : evalR Re_mid (2 * x + 1 + 1 + 1) ≤ evalR Re_mid (4 * (x + 1) + 6) :=
      evalR_mono Re_mid (by omega)
    exact le_trans hbx (le_trans hm2 (hH (x + 1) (by omega)))
  | d4 rt =>
    have hstep := stepPlus_trans (step_pop0_d4 ((0 : Fin 2) >> W) rt)
      (step_pop0_d2 W (.r0 :: .r1 :: rt))
    refine ⟨RetCfg W (.d5 (.r0 :: .r1 :: rt)), hstep,
      Or.inl ⟨.d5 (.r0 :: .r1 :: rt), ⟨hv, trivial⟩, ?_, rfl⟩⟩
    intro x hx
    dsimp only [RetBound, push1R, evalR, stepR] at *
    have hbx := hb (x + 1) (by omega)
    have hm1 : evalR rt (x + 1 + 1) ≤ evalR rt (x + 1 + 1) := le_rfl
    have hm2 : evalR Re_mid (x + 1 + 1) ≤ evalR Re_mid (4 * (x + 1) + 6) :=
      evalR_mono Re_mid (by omega)
    exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH (x + 1) (by omega))))
  | d5 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    rcases rt with _ | ⟨r, rtt⟩
    · have hstep := stepPlus_trans (step_pop0_d5_nil ((0 : Fin 2) >> W))
        (step_pop0_d0_10 W [] trivial)
      refine ⟨RetCfg W (.d1 [.r1, .r1]), hstep,
        Or.inl ⟨.d1 [.r1, .r1], ⟨trivial, trivial⟩, ?_, rfl⟩⟩
      intro x hx
      dsimp only [RetBound, evalR, stepR]
      have hge := evalR_ge_self Re_mid (4 * x + 6)
      exact le_trans (by omega) (le_trans hge (hH x hx))
    · cases r with
      | r0 =>
        rcases validR_0_inv hvrt with ⟨hvrtt, hn2rtt⟩
        have hstep := stepPlus_trans (step_pop0_d5_0 ((0 : Fin 2) >> W) rtt)
          (step_pop0_d0_10 W rtt hn2rtt)
        refine ⟨RetCfg W (.d1 (.r1 :: push1R rtt)), hstep,
          Or.inl ⟨.d1 (.r1 :: push1R rtt), ⟨validR_push1R hvrtt hn2rtt, trivial⟩, ?_, rfl⟩⟩
        intro x hx
        dsimp only [RetBound, evalR, stepR]
        have hp := evalR_push1R_le rtt hn2rtt (2 * x + 1 + 1)
        have hbx := hb (4 * x + 5) (by omega)
        dsimp only [RetBound, push1R, evalR, stepR] at hbx
        have hm1 : evalR rtt (2 * (2 * x + 1 + 1) + 2) ≤ evalR rtt (4 * x + 5 + 1) :=
          evalR_mono rtt (by omega)
        have hm2 : evalR Re_mid (4 * x + 5 + 1) ≤ evalR Re_mid (4 * x + 6) :=
          evalR_mono Re_mid (by omega)
        exact le_trans hp (le_trans hm1 (le_trans hbx (le_trans hm2 (hH x hx))))
      | r1 =>
        have hstep := stepPlus_trans (step_pop0_d5_1 ((0 : Fin 2) >> W) rtt)
          (step_pop0_d0_hi W rtt)
        have hmu : phMu .ph1 (.r1 :: rtt) < M := by
          dsimp only [phMu, phRe, evalR, stepR]
          have hb5 := hb 5 (by omega)
          dsimp only [RetBound, push1R, evalR, stepR] at hb5
          have hm1 : evalR rtt (2 * 4 + 3 + 1) ≤ evalR rtt (2 * 5 + 3) := evalR_mono rtt (by omega)
          have hm2 : evalR Re_mid (5 + 1) ≤ evalR Re_mid 10 := evalR_mono Re_mid (by omega)
          omega
        have hsub := ih (phMu .ph1 (.r1 :: rtt)) hmu .ph1 (.r1 :: rtt) W rfl hvrt
        refine excurPlus_of_stepPlus_star hstep (excurStar_of_plus (excurPlus_mono ?_ hsub))
        intro x hx
        dsimp only [phRe, evalR, stepR]
        have hbx := hb (x + 1) (by omega)
        dsimp only [RetBound, push1R, evalR, stepR] at hbx
        have hm1 : evalR rtt (2 * x + 3 + 1) ≤ evalR rtt (2 * (x + 1) + 3) :=
          evalR_mono rtt (by omega)
        have hm2 : evalR Re_mid (x + 1 + 1) ≤ evalR Re_mid (4 * x + 6) :=
          evalR_mono Re_mid (by omega)
        exact le_trans hm1 (le_trans hbx (le_trans hm2 (hH x hx)))
      | r2 => nomatch hn2

/-- Master right-excursion termination and soundness theorem over arbitrary `W : zB`. -/
theorem excur_main :
    ∀ (M : ℕ) (ph : ExPhase) (R : List RTok) (W : zB),
      phMu ph R = M →
      ValidR R →
      ExcurResultPlus (phAllow2Hi ph) (phRe ph R) W (phCfg ph R W) := by
  intro M
  refine Nat.strongRecOn M (fun M ih ph R W hM hvR => ?_)
  have ih' : ∀ m < M, ∀ ph' R' W', phMu ph' R' = m → ValidR R' →
      ExcurResultPlus (phAllow2Hi ph') (phRe ph' R') W' (phCfg ph' R' W') :=
    fun m hm ph' R' W' hm' hv' => ih m hm ph' R' W' hm' hv'
  cases ph with
  | phB =>
    rcases R with _ | ⟨r, Rt⟩
    · refine ⟨RetCfg W (.d2 [.r1]), step_phB_nil W,
        Or.inl ⟨.d2 [.r1], ⟨trivial, trivial⟩, ?_, rfl⟩⟩
      intro x _; simp [RetBound, evalR, stepR]
    · cases r with
      | r0 =>
        rcases validR_0_inv hvR with ⟨hvRt, hn2Rt⟩
        rcases Rt with _ | ⟨rtok2, Rtt⟩
        · nomatch hvR
        · cases rtok2 with
          | r0 =>
            refine ⟨RetCfg W (.d2 (.r1 :: Rtt)), step_phB_0_0 Rtt W,
              Or.inl ⟨.d2 (.r1 :: Rtt), ⟨(validR_0_inv hvRt).1, trivial⟩, ?_, rfl⟩⟩
            intro x _
            dsimp only [phRe, RetBound, evalR, stepR]
            exact evalR_mono Rtt (by omega)
          | r1 =>
            refine ⟨RetCfg W (.d2_hi Rtt), step_phB_0_1 Rtt W,
              Or.inl ⟨.d2_hi Rtt, ⟨rfl, hvRt⟩, ?_, rfl⟩⟩
            intro x _
            dsimp only [phRe, RetBound, evalR, stepR]
            exact evalR_mono Rtt (by omega)
          | r2 => nomatch hn2Rt
      | r1 =>
        have hmu : phMu .ph10 Rt < M := by
          rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]; omega
        rcases ih' _ hmu .ph10 Rt W rfl hvR with ⟨cfg', hs, post⟩
        refine ⟨cfg', stepPlus_trans (step_phB_1 Rt W) hs, ?_⟩
        rcases post with ⟨d, hvd, hbd, rfl⟩ | hh
        · refine Or.inl ⟨d, ?_, hbd, rfl⟩
          cases d <;> simp_all [RetValid, phAllow2Hi]
        · exact Or.inr hh
      | r2 =>
        have hmu : phMu .ph10 Rt < M := by
          rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
          have := evalR_strictMono Rt (show 4 + 1 < 2 * 4 + 3 by omega)
          omega
        rcases ih' _ hmu .ph10 Rt ((0 : Fin 2) >> W) rfl hvR with ⟨cfg1, hs1, post1⟩
        have hpre := stepPlus_trans (step_phB_2 Rt W) hs1
        rcases post1 with ⟨d1, hvd1, hbd1, rfl⟩ | hh
        · have hM10 : 2 * evalR (.r1 :: Rt) 4 < M := by
            rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
            have := evalR_mono Rt (show 4 + 1 ≤ 2 * 4 + 3 by omega)
            omega
          have hpop := pop0_step M ih' (.r1 :: Rt) (.r2 :: Rt) W d1 hvd1 hbd1
            (fun x _ => by dsimp only [evalR, stepR]; exact evalR_mono Rt (by omega)) hM10
          rcases excurPlus_of_stepPlus_star hpre (excurStar_of_plus hpop) with ⟨cfg', hs', post'⟩
          refine ⟨cfg', hs', ?_⟩
          rcases post' with ⟨d, hvd, hbd, rfl⟩ | hh
          · refine Or.inl ⟨d, ?_, hbd, rfl⟩
            cases d <;> simp_all [RetValid, phAllow2Hi]
          · exact Or.inr hh
        · exact ⟨cfg1, hpre, Or.inr hh⟩
  | ph1 =>
    have h1 : (phCfg .ph1 R W) [anchor_tm]⊢⁺ phCfg .ph10 R ((1 : Fin 2) >> W) :=
      step_phB_1 R ((1 : Fin 2) >> W)
    have hmu1 : phMu .ph10 R < M := by
      rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
      have := evalR_strictMono R (show 4 + 1 < 2 * 4 + 3 by omega)
      omega
    rcases ih' _ hmu1 .ph10 R ((1 : Fin 2) >> W) rfl hvR with ⟨cfg1, hs1, post1⟩
    have hpre := stepPlus_trans h1 hs1
    rcases post1 with ⟨d1, hvd1, hbd1, rfl⟩ | hh
    · cases d1 with
      | d0_10 rt =>
        rcases hvd1 with ⟨hvrt, hn2⟩
        refine ⟨RetCfg W (.d2 (.r0 :: .r1 :: push1R rt)),
          stepPlus_trans hpre (step_pop1_d0_10 W rt hn2),
          Or.inl ⟨.d2 (.r0 :: .r1 :: push1R rt), ⟨validR_push1R hvrt hn2, trivial⟩, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        have hbx := hbd1 (2 * x + 1 + 1) (by omega)
        dsimp only [phRe, RetBound, evalR, stepR] at hbx
        exact le_trans hbx (evalR_mono R (by omega))
      | d0_hi u =>
        have h2 := step_pop1_d0_hi W u
        have hmu2 : phMu .ph10 (.r1 :: u) < M := by
          rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
          have hb4 := hbd1 4 (by omega)
          dsimp only [phRe, RetBound, evalR, stepR] at hb4
          have hm1 : evalR u (4 + 1 + 1) ≤ evalR u (4 * 4 + 3 + 1 + 1) := evalR_mono u (by omega)
          have hm2 : evalR R (4 + 1) < evalR R (2 * 4 + 3) := evalR_strictMono R (by omega)
          omega
        rcases ih' _ hmu2 .ph10 (.r1 :: u) ((0 : Fin 2) >> W) rfl hvd1 with ⟨cfg2, hs2, post2⟩
        have hpre2 := stepPlus_trans hpre (stepPlus_trans h2 hs2)
        rcases post2 with ⟨d2, hvd2, hbd2, rfl⟩ | hh2
        · have hM10 : 2 * evalR (.r1 :: .r1 :: u) 4 < M := by
            rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
            have hb4 := hbd1 4 (by omega)
            dsimp only [phRe, RetBound, evalR, stepR] at hb4
            have hm1 : evalR u (4 + 1 + 1) ≤ evalR u (4 * 4 + 3 + 1 + 1) := evalR_mono u (by omega)
            have hm2 : evalR R (4 + 1) < evalR R (2 * 4 + 3) := evalR_strictMono R (by omega)
            omega
          have hpop := pop0_step M ih' (.r1 :: .r1 :: u) (.r2 :: R) W d2 hvd2 hbd2
            (fun x hx => by
              dsimp only [evalR, stepR]
              have hbx := hbd1 x hx
              dsimp only [phRe, RetBound, evalR, stepR] at hbx
              have hm1 : evalR u (2 * x + 2 + 1 + 1) ≤ evalR u (4 * x + 3 + 1 + 1) :=
                evalR_mono u (by omega)
              have hm2 : evalR R (x + 1) ≤ evalR R (2 * x + 3) := evalR_mono R (by omega)
              exact le_trans hm1 (le_trans hbx hm2)) hM10
          exact excurPlus_of_stepPlus_star hpre2 (excurStar_of_plus hpop)
        · exact ⟨cfg2, hpre2, Or.inr hh2⟩
      | d1 rt =>
        rcases hvd1 with ⟨hvrt, _⟩
        have h2 := step_pop1_d1 W rt
        have hmu2 : phMu .ph10 rt < M := by
          rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
          have hb4 := hbd1 4 (by omega)
          dsimp only [phRe, RetBound, evalR, stepR] at hb4
          have hm1 : evalR rt (4 + 1) ≤ evalR rt (2 * 4 + 1) := evalR_mono rt (by omega)
          have hm2 : evalR R (4 + 1) < evalR R (2 * 4 + 3) := evalR_strictMono R (by omega)
          omega
        have hsub := ih' _ hmu2 .ph10 rt W rfl hvrt
        refine excurPlus_of_stepPlus_star (stepPlus_trans hpre h2)
          (excurStar_of_plus (excurPlus_mono ?_ hsub))
        intro x hx
        dsimp only [phRe, evalR, stepR]
        have hbx := hbd1 x hx
        dsimp only [phRe, RetBound, evalR, stepR] at hbx
        have hm1 : evalR rt (x + 1) ≤ evalR rt (2 * x + 1) := evalR_mono rt (by omega)
        have hm2 : evalR R (x + 1) ≤ evalR R (2 * x + 3) := evalR_mono R (by omega)
        exact le_trans hm1 (le_trans hbx hm2)
      | d2 rt =>
        refine ⟨RetCfg W (.d3 rt), stepPlus_trans hpre (step_pop1_d2 W rt),
          Or.inl ⟨.d3 rt, hvd1.1, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        have hbx := hbd1 x hx
        dsimp only [phRe, RetBound, evalR, stepR] at hbx
        exact le_trans hbx (evalR_mono R (by omega))
      | d2_hi rtt => nomatch hvd1.1
      | d3 rt =>
        exact ⟨cfgHalt W rt, hpre, Or.inr (step_cfgHalt_isNone W rt)⟩
      | d4 rt =>
        refine ⟨RetCfg W (.d1 (.r1 :: rt)), stepPlus_trans hpre (step_pop1_d4 W rt),
          Or.inl ⟨.d1 (.r1 :: rt), ⟨hvd1, trivial⟩, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        have hbx := hbd1 (2 * x + 1) (by omega)
        dsimp only [phRe, RetBound, evalR, stepR] at hbx
        exact le_trans hbx (evalR_mono R (by omega))
      | d5 rt =>
        rcases hvd1 with ⟨hvrt, hn2⟩
        refine ⟨RetCfg W (.d5 (push0R rt)), stepPlus_trans hpre (step_pop1_d5 W rt),
          Or.inl ⟨.d5 (push0R rt), validR_push0R hvrt hn2, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        have hp := evalR_push1R_push0R_le rt hn2 x
        have hbx := hbd1 (2 * x + 2) (by omega)
        dsimp only [phRe, RetBound, evalR, stepR] at hbx
        exact le_trans hp (le_trans hbx (evalR_mono R (by omega)))
    · exact ⟨cfg1, hpre, Or.inr hh⟩
  | ph10 =>
    have hmu1 : phMu .phB R < M := by
      rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
      have had := evalR_add_le R 4 1
      omega
    rcases ih' _ hmu1 .phB R ((1 : Fin 2) >> (0 : Fin 2) >> W) rfl hvR with ⟨cfg1, hs1, post1⟩
    rcases post1 with ⟨d1, hvd1, hbd1, rfl⟩ | hh
    · cases d1 with
      | d0_10 rt =>
        rcases hvd1 with ⟨hvrt, hn2⟩
        have h2 := stepPlus_trans (step_pop1_d0_10 ((0 : Fin 2) >> W) rt hn2)
          (step_pop0_d2 W (.r0 :: .r1 :: push1R rt))
        refine ⟨RetCfg W (.d5 (.r0 :: .r1 :: push1R rt)), stepPlus_trans hs1 h2,
          Or.inl ⟨.d5 (.r0 :: .r1 :: push1R rt), ⟨validR_push1R hvrt hn2, trivial⟩, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, push1R, evalR, stepR]
        exact le_trans (hbd1 (x + 1 + 1) (by omega)) (evalR_mono R (by omega))
      | d0_hi u =>
        have h2 := step_pop1_d0_hi ((0 : Fin 2) >> W) u
        have hmu2 : phMu .ph10 (.r1 :: u) < M := by
          rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
          have hb4 := hbd1 4 (by omega)
          dsimp only [phRe, RetBound, evalR, stepR] at hb4
          have hm1 : evalR u (4 + 1 + 1) ≤ evalR u (4 * 4 + 3 + 1 + 1) := evalR_mono u (by omega)
          have hm2 : evalR R 4 < evalR R (4 + 1) := evalR_strictMono R (by omega)
          omega
        rcases ih' _ hmu2 .ph10 (.r1 :: u) ((0 : Fin 2) >> (0 : Fin 2) >> W) rfl hvd1 with
          ⟨cfg2, hs2, post2⟩
        have hpre2 := stepPlus_trans hs1 (stepPlus_trans h2 hs2)
        rcases post2 with ⟨d2, hvd2, hbd2, rfl⟩ | hh2
        · have hM10 : 2 * evalR (.r1 :: .r1 :: u) 10 < M := by
            rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
            have hb4 := hbd1 4 (by omega)
            dsimp only [phRe, RetBound, evalR, stepR] at hb4
            have hm1 : evalR u (10 + 1 + 1) ≤ evalR u (4 * 4 + 3 + 1 + 1) := evalR_mono u (by omega)
            have hm2 : evalR R 4 < evalR R (4 + 1) := evalR_strictMono R (by omega)
            omega
          have hpop := pop00_step M ih' (.r1 :: .r1 :: u) (.r1 :: R) W d2 hvd2 hbd2
            (fun x hx => by
              dsimp only [evalR, stepR]
              have hbx := hbd1 (x + 1) (by omega)
              dsimp only [phRe, RetBound, evalR, stepR] at hbx
              have hm1 : evalR u (4 * x + 6 + 1 + 1) ≤ evalR u (4 * (x + 1) + 3 + 1 + 1) :=
                evalR_mono u (by omega)
              exact le_trans hm1 hbx) hM10
          exact excurPlus_of_stepPlus_star hpre2 (excurStar_of_plus hpop)
        · exact ⟨cfg2, hpre2, Or.inr hh2⟩
      | d1 rt =>
        rcases hvd1 with ⟨hvrt, _⟩
        have h2 := step_pop1_d1 ((0 : Fin 2) >> W) rt
        have hmu2 : phMu .ph10 rt < M := by
          rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
          have hb4 := hbd1 4 (by omega)
          dsimp only [phRe, RetBound, evalR, stepR] at hb4
          have hm1 : evalR rt (4 + 1) ≤ evalR rt (2 * 4 + 1) := evalR_mono rt (by omega)
          have hm2 : evalR R 4 < evalR R (4 + 1) := evalR_strictMono R (by omega)
          omega
        rcases ih' _ hmu2 .ph10 rt ((0 : Fin 2) >> W) rfl hvrt with ⟨cfg2, hs2, post2⟩
        have hpre2 := stepPlus_trans hs1 (stepPlus_trans h2 hs2)
        rcases post2 with ⟨d2, hvd2, hbd2, rfl⟩ | hh2
        · have hM10 : 2 * evalR (.r1 :: rt) 4 < M := by
            rw [← hM]; dsimp only [phMu, phRe, evalR, stepR]
            have hb4 := hbd1 4 (by omega)
            dsimp only [phRe, RetBound, evalR, stepR] at hb4
            have hm1 : evalR rt (4 + 1) ≤ evalR rt (2 * 4 + 1) := evalR_mono rt (by omega)
            have hm2 : evalR R 4 < evalR R (4 + 1) := evalR_strictMono R (by omega)
            omega
          have hpop := pop0_step M ih' (.r1 :: rt) (.r1 :: R) W d2 hvd2 hbd2
            (fun x hx => by
              dsimp only [evalR, stepR]
              have hbx := hbd1 (x + 1) (by omega)
              dsimp only [phRe, RetBound, evalR, stepR] at hbx
              exact le_trans (evalR_mono rt (by omega)) hbx) hM10
          exact excurPlus_of_stepPlus_star hpre2 (excurStar_of_plus hpop)
        · exact ⟨cfg2, hpre2, Or.inr hh2⟩
      | d2 rt =>
        have h2 := stepPlus_trans (step_pop1_d2 ((0 : Fin 2) >> W) rt)
          (step_pop0_d3 W rt)
        refine ⟨RetCfg W (.d4 rt), stepPlus_trans hs1 h2, Or.inl ⟨.d4 rt, hvd1.1, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        exact hbd1 (x + 1) (by omega)
      | d2_hi rtt =>
        have h2 := stepPlus_trans (step_pop1_d2_hi ((0 : Fin 2) >> W) rtt)
          (step_pop0_d3 W (.r2 :: rtt))
        refine ⟨RetCfg W (.d4 (.r2 :: rtt)), stepPlus_trans hs1 h2,
          Or.inl ⟨.d4 (.r2 :: rtt), hvd1.2, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        exact hbd1 (x + 1) (by omega)
      | d3 rt =>
        exact ⟨cfgHalt ((0 : Fin 2) >> W) rt, hs1,
          Or.inr (step_cfgHalt_isNone ((0 : Fin 2) >> W) rt)⟩
      | d4 rt =>
        have h2 := stepPlus_trans (step_pop1_d4 ((0 : Fin 2) >> W) rt)
          (step_pop0_d1 W (.r1 :: rt))
        refine ⟨RetCfg W (.d2 (.r1 :: .r1 :: rt)), stepPlus_trans hs1 h2,
          Or.inl ⟨.d2 (.r1 :: .r1 :: rt), ⟨hvd1, trivial⟩, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        exact hbd1 (x + 1) (by omega)
      | d5 rt =>
        rcases hvd1 with ⟨hvrt, hn2⟩
        have hstep1 := step_pop1_d5 ((0 : Fin 2) >> W) rt
        have hstep2 : (RetCfg ((0 : Fin 2) >> W) (.d5 (push0R rt))) [anchor_tm]⊢⁺
            RetCfg W (.d0_10 rt) := by
          rcases rt with _ | ⟨r, rtt⟩
          · exact step_pop0_d5_nil W
          · exact step_pop0_d5_0 W (r :: rtt)
        refine ⟨RetCfg W (.d0_10 rt), stepPlus_trans hs1 (stepPlus_trans hstep1 hstep2),
          Or.inl ⟨.d0_10 rt, ⟨hvrt, hn2⟩, ?_, rfl⟩⟩
        intro x hx
        dsimp only [phRe, RetBound, evalR, stepR]
        exact le_trans (hbd1 x hx) (evalR_mono R (by omega))
    · exact ⟨cfg1, hs1, Or.inr hh⟩

-- ============================================================================
-- 5. Outer `List`-Inductive `step_mSweepB_drain` and `drain_L` Closure
-- ============================================================================

theorem pop0_valid (W : zB) (d : RetOut) (hv : RetValid false d) :
    ∃ cfg', ((RetCfg ((0 : Fin 2) >> W) d) [anchor_tm]⊢⁺ cfg') ∧
      ((∃ d', RetValid false d' ∧ cfg' = RetCfg W d') ∨ (step anchor_tm cfg').isNone) := by
  cases d with
  | d0_10 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    exact ⟨RetCfg W (.d1 (.r1 :: push1R rt)), step_pop0_d0_10 W rt hn2,
      Or.inl ⟨.d1 (.r1 :: push1R rt), ⟨validR_push1R hvrt hn2, trivial⟩, rfl⟩⟩
  | d0_hi u =>
    have h1 := step_pop0_d0_hi W u
    rcases excur_main (phMu .ph1 (.r1 :: u)) .ph1 (.r1 :: u) W rfl hv with ⟨cfg', hs, post⟩
    refine ⟨cfg', stepPlus_trans h1 hs, ?_⟩
    rcases post with ⟨d', hvd', _, rfl⟩ | hh
    · exact Or.inl ⟨d', hvd', rfl⟩
    · exact Or.inr hh
  | d1 rt =>
    exact ⟨RetCfg W (.d2 (.r1 :: rt)), step_pop0_d1 W rt,
      Or.inl ⟨.d2 (.r1 :: rt), ⟨hv.1, trivial⟩, rfl⟩⟩
  | d2 rt =>
    exact ⟨RetCfg W (.d5 rt), step_pop0_d2 W rt, Or.inl ⟨.d5 rt, hv, rfl⟩⟩
  | d2_hi rtt => nomatch hv.1
  | d3 rt =>
    exact ⟨RetCfg W (.d4 rt), step_pop0_d3 W rt, Or.inl ⟨.d4 rt, hv, rfl⟩⟩
  | d4 rt =>
    exact ⟨RetCfg W (.d2 (.r0 :: .r1 :: rt)), step_pop0_d4 W rt,
      Or.inl ⟨.d2 (.r0 :: .r1 :: rt), ⟨hv, trivial⟩, rfl⟩⟩
  | d5 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    rcases rt with _ | ⟨r, rtt⟩
    · exact ⟨RetCfg W (.d0_10 []), step_pop0_d5_nil W,
        Or.inl ⟨.d0_10 [], ⟨trivial, trivial⟩, rfl⟩⟩
    · cases r with
      | r0 =>
        rcases validR_0_inv hvrt with ⟨hvrtt, hn2rtt⟩
        exact ⟨RetCfg W (.d0_10 rtt), step_pop0_d5_0 W rtt,
          Or.inl ⟨.d0_10 rtt, ⟨hvrtt, hn2rtt⟩, rfl⟩⟩
      | r1 =>
        exact ⟨RetCfg W (.d0_hi rtt), step_pop0_d5_1 W rtt,
          Or.inl ⟨.d0_hi rtt, hvrt, rfl⟩⟩
      | r2 => nomatch hn2

theorem pop1_valid (W : zB) (d : RetOut) (hv : RetValid false d) :
    ∃ cfg', ((RetCfg ((1 : Fin 2) >> W) d) [anchor_tm]⊢* cfg') ∧
      ((∃ d', RetValid false d' ∧ cfg' = RetCfg W d') ∨ (step anchor_tm cfg').isNone) := by
  cases d with
  | d0_10 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    exact ⟨RetCfg W (.d2 (.r0 :: .r1 :: push1R rt)),
      stepPlus_stepStar (step_pop1_d0_10 W rt hn2),
      Or.inl ⟨.d2 (.r0 :: .r1 :: push1R rt), ⟨validR_push1R hvrt hn2, trivial⟩, rfl⟩⟩
  | d0_hi u =>
    have h1 := step_pop1_d0_hi W u
    rcases excur_main (phMu .ph10 (.r1 :: u)) .ph10 (.r1 :: u) ((0 : Fin 2) >> W) rfl hv with
      ⟨cfg1, hs1, post1⟩
    have hpre := stepPlus_stepStar (stepPlus_trans h1 hs1)
    rcases post1 with ⟨d1, hvd1, _, rfl⟩ | hh
    · rcases pop0_valid W d1 hvd1 with ⟨cfg2, hs2, post2⟩
      exact ⟨cfg2, stepStar_trans hpre (stepPlus_stepStar hs2), post2⟩
    · exact ⟨cfg1, hpre, Or.inr hh⟩
  | d1 rt =>
    have h1 := step_pop1_d1 W rt
    rcases excur_main (phMu .ph10 rt) .ph10 rt W rfl hv.1 with ⟨cfg1, hs1, post1⟩
    refine ⟨cfg1, stepPlus_stepStar (stepPlus_trans h1 hs1), ?_⟩
    rcases post1 with ⟨d1, hvd1, _, rfl⟩ | hh
    · exact Or.inl ⟨d1, hvd1, rfl⟩
    · exact Or.inr hh
  | d2 rt =>
    exact ⟨RetCfg W (.d3 rt), stepPlus_stepStar (step_pop1_d2 W rt), Or.inl ⟨.d3 rt, hv.1, rfl⟩⟩
  | d2_hi rtt => nomatch hv.1
  | d3 rt =>
    exact ⟨cfgHalt W rt, stepStar_refl anchor_tm _, Or.inr (step_cfgHalt_isNone W rt)⟩
  | d4 rt =>
    exact ⟨RetCfg W (.d1 (.r1 :: rt)), stepPlus_stepStar (step_pop1_d4 W rt),
      Or.inl ⟨.d1 (.r1 :: rt), ⟨hv, trivial⟩, rfl⟩⟩
  | d5 rt =>
    exact ⟨RetCfg W (.d5 (push0R rt)), stepPlus_stepStar (step_pop1_d5 W rt),
      Or.inl ⟨.d5 (push0R rt), validR_push0R hv.1 hv.2, rfl⟩⟩

theorem drain_tok_valid (tok : LBodyTok) (W : zB) (d : RetOut) (hv : RetValid false d) :
    ∃ cfg', ((RetCfg (lbWord tok +> W) d) [anchor_tm]⊢* cfg') ∧
      ((∃ d', RetValid false d' ∧ cfg' = RetCfg W d') ∨ (step anchor_tm cfg').isNone) := by
  cases tok with
  | u10 =>
    simp only [lbWord, ListBlank.append]
    rcases pop1_valid ((0 : Fin 2) >> W) d hv with ⟨c1, hs1, post1⟩
    rcases post1 with ⟨d1, hvd1, rfl⟩ | hh
    · rcases pop0_valid W d1 hvd1 with ⟨c2, hs2, post2⟩
      exact ⟨c2, stepStar_trans hs1 (stepPlus_stepStar hs2), post2⟩
    · exact ⟨c1, hs1, Or.inr hh⟩
  | u100 =>
    simp only [lbWord, ListBlank.append]
    rcases pop1_valid ((0 : Fin 2) >> (0 : Fin 2) >> W) d hv with ⟨c1, hs1, post1⟩
    rcases post1 with ⟨d1, hvd1, rfl⟩ | hh
    · rcases pop0_valid ((0 : Fin 2) >> W) d1 hvd1 with ⟨c2, hs2, post2⟩
      have hs12 := stepStar_trans hs1 (stepPlus_stepStar hs2)
      rcases post2 with ⟨d2, hvd2, rfl⟩ | hh2
      · rcases pop0_valid W d2 hvd2 with ⟨c3, hs3, post3⟩
        exact ⟨c3, stepStar_trans hs12 (stepPlus_stepStar hs3), post3⟩
      · exact ⟨c2, hs12, Or.inr hh2⟩
    · exact ⟨c1, hs1, Or.inr hh⟩

theorem drain_L_star :
    ∀ (L : List LBodyTok) (d : RetOut),
      RetValid false d →
      ∃ cfg', ((RetCfg (encLB L) d) [anchor_tm]⊢* cfg') ∧
        ((∃ d', RetValid false d' ∧ cfg' = RetCfg default d') ∨
          (step anchor_tm cfg').isNone)
  | [], d, hv => ⟨RetCfg default d, stepStar_refl anchor_tm _, Or.inl ⟨d, hv, rfl⟩⟩
  | tok :: Lt, d, hv => by
    simp only [encLB]
    rcases drain_tok_valid tok (encLB Lt) d hv with ⟨c1, hs1, post1⟩
    rcases post1 with ⟨d1, hvd1, rfl⟩ | hh
    · rcases drain_L_star Lt d1 hvd1 with ⟨c2, hs2, post2⟩
      exact ⟨c2, stepStar_trans hs1 hs2, post2⟩
    · exact ⟨c1, hs1, Or.inr hh⟩

theorem finish_drain_nil (d : RetOut) (hv : RetValid false d) :
    ∃ s', ValidSeg s' ∧ ((RetCfg default d) [anchor_tm]⊢* anchor_evalCfg s') := by
  cases d with
  | d0_10 rt =>
    rcases hv with ⟨hvrt, hn2⟩
    refine ⟨(.mSweepB, [.u10], .r1 :: push0R rt), (validR_push0R hvrt hn2).1, ?_⟩
    refine stepPlus_stepStar ?_
    dsimp only [RetCfg]
    rw [encR_1_push0R]
    simp only [anchor_evalCfg, evalSegCfg, applyView, encLB, encR, lbWord, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | d0_hi u =>
    refine ⟨(.mSweepB, [.u10], .r1 :: .r1 :: u), hv, ?_⟩
    refine stepPlus_stepStar ?_
    simp only [RetCfg, anchor_evalCfg, evalSegCfg, applyView, encLB, encR, lbWord, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | d1 rt =>
    rcases hv with ⟨hvrt, _⟩
    refine ⟨(.mEmptyC, [], .r1 :: rt), ⟨rfl, hvrt, trivial⟩, ?_⟩
    refine stepPlus_stepStar ?_
    simp only [RetCfg, anchor_evalCfg, evalSegCfg, applyView, encLB, encR, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | d2 rt =>
    exact ⟨(.mEmptyC, [], rt), ⟨rfl, hv.1, hv.2⟩, stepStar_refl anchor_tm _⟩
  | d2_hi rtt => nomatch hv.1
  | d3 rt =>
    refine ⟨(.mEmptyE, [], .r1 :: rt), ⟨rfl, hv, trivial⟩, ?_⟩
    refine stepPlus_stepStar ?_
    simp only [RetCfg, anchor_evalCfg, evalSegCfg, applyView, encLB, encR, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  | d4 rt =>
    exact ⟨(.mEmptyE, [], .r1 :: rt), ⟨rfl, hv, trivial⟩, stepStar_refl anchor_tm _⟩
  | d5 rt =>
    rcases hv with ⟨hvrt, _⟩
    refine ⟨(.mSweepB, [.u10], .r1 :: rt), hvrt, ?_⟩
    refine stepPlus_stepStar ?_
    simp only [RetCfg, anchor_evalCfg, evalSegCfg, applyView, encLB, encR, lbWord, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute

-- SweepB `List`-inductive drain across `R : List RTok`:
theorem step_sweepB_nil (t : LBodyTok) (Lt : List LBodyTok) :
    ((encLB (t :: Lt)) {{1}}> encR []) [anchor_tm]⊢⁺
      ((encLB (t :: Lt)) <{{2}} encR [.r1]) := by
  cases t <;>
    (simp only [encLB, encR, lbWord, rWord, ListBlank.append,
       Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
       zero_cons_default, default_head, default_tail]
     execute)

theorem step_sweepB_r0 (t : LBodyTok) (Lt : List LBodyTok) (Rt : List RTok)
    (hn2 : HeadNot2 Rt) :
    ((encLB (t :: Lt)) {{1}}> encR (.r0 :: Rt)) [anchor_tm]⊢⁺
      ((encLB (t :: Lt)) <{{2}} encR (push1R Rt)) := by
  cases t <;>
    (simp only [encLB, encR, lbWord, rWord, ← one_cons_encR hn2, ListBlank.append,
       Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

theorem step_sweepB_r1 (t : LBodyTok) (Lt : List LBodyTok) (Rt : List RTok) :
    ((encLB (t :: Lt)) {{1}}> encR (.r1 :: Rt)) [anchor_tm]⊢⁺
      ((encLB (.u10 :: t :: Lt)) {{1}}> encR Rt) := by
  rcases Rt with _ | ⟨r, Rtt⟩
  · simp only [encLB, encR, lbWord, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases r <;>
      (simp only [encLB, encR, lbWord, rWord, ListBlank.append,
         Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
       execute)

theorem step_sweepB_r2 (t : LBodyTok) (Lt : List LBodyTok) (Rt : List RTok) :
    ((encLB (t :: Lt)) {{1}}> encR (.r2 :: Rt)) [anchor_tm]⊢⁺
      ((encLB (.u100 :: t :: Lt)) {{1}}> encR Rt) := by
  rcases Rt with _ | ⟨r, Rtt⟩
  · simp only [encLB, encR, lbWord, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases r <;>
      (simp only [encLB, encR, lbWord, rWord, ListBlank.append,
         Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
       execute)

/-- Dynamic `List`-inductive stack-sweep theorem in `.mSweepB`: sweeps all leading `.r1`
    and `.r2` frames from `R` onto `L` until bouncing on `.r0` or blank tape. -/
theorem step_mSweepB_drain :
    ∀ (R : List RTok) (t : LBodyTok) (Lt : List LBodyTok),
      ValidR R →
      ∃ (t' : LBodyTok) (Lt' : List LBodyTok) (Rb : List RTok),
        ValidR Rb ∧
        (((encLB (t :: Lt)) {{1}}> encR R) [anchor_tm]⊢⁺
          ((encLB (t' :: Lt')) <{{2}} encR Rb))
  | [], t, Lt, _ => ⟨t, Lt, [.r1], trivial, step_sweepB_nil t Lt⟩
  | .r0 :: Rt, t, Lt, hv => by
    rcases validR_0_inv hv with ⟨hvRt, hn2⟩
    exact ⟨t, Lt, push1R Rt, validR_push1R hvRt hn2, step_sweepB_r0 t Lt Rt hn2⟩
  | .r1 :: Rt, t, Lt, hv => by
    rcases step_mSweepB_drain Rt .u10 (t :: Lt) hv with ⟨t', Lt', Rb, hvRb, hs⟩
    exact ⟨t', Lt', Rb, hvRb, stepPlus_trans (step_sweepB_r1 t Lt Rt) hs⟩
  | .r2 :: Rt, t, Lt, hv => by
    rcases step_mSweepB_drain Rt .u100 (t :: Lt) hv with ⟨t', Lt', Rb, hvRb, hs⟩
    exact ⟨t', Lt', Rb, hvRb, stepPlus_trans (step_sweepB_r2 t Lt Rt) hs⟩

theorem step_bounce_first (t' : LBodyTok) (Lt' : List LBodyTok) (Rb : List RTok)
    (hvRb : ValidR Rb) :
    ∃ d0, RetValid false d0 ∧
      (((encLB (t' :: Lt')) <{{2}} encR Rb) [anchor_tm]⊢⁺ RetCfg (encLB Lt') d0) := by
  cases t' with
  | u10 =>
    refine ⟨.d4 Rb, hvRb, ?_⟩
    simp only [RetCfg, encLB, encR, lbWord, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  | u100 =>
    refine ⟨.d2 (.r0 :: .r1 :: Rb), ⟨hvRb, trivial⟩, ?_⟩
    simp only [RetCfg, encLB, encR, lbWord, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute

-- Outer Empty-L steps:
theorem step_mEmptyE_sound (R : List RTok) (hv : ValidR R) (hn2 : HeadNot2 R) :
    ((anchor_evalCfg (.mEmptyE, [], R)) [anchor_tm]⊢⁺ anchor_evalCfg (.mEmptyC, [], push0R R)) ∧
      ValidSeg (.mEmptyC, [], push0R R) := by
  refine ⟨?_, ⟨rfl, validR_push0R hv hn2⟩⟩
  simp only [anchor_evalCfg, evalSegCfg, applyView, ← zero_cons_encR, encLB,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mEmptyC_sound (R : List RTok) (hv : ValidR R) :
    ((anchor_evalCfg (.mEmptyC, [], R)) [anchor_tm]⊢⁺ anchor_evalCfg (.mSweepB, [.u10], .r1 :: R)) ∧
      ValidSeg (.mSweepB, [.u10], .r1 :: R) := by
  refine ⟨?_, hv⟩
  simp only [anchor_evalCfg, evalSegCfg, applyView, encLB, encR, lbWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem anchor_segmented_step_sound (m : SegMode) (L : List LBodyTok) (R : List RTok)
    (hv : ValidSeg (m, L, R)) :
    ∃ cfg', ((anchor_evalCfg (m, L, R)) [anchor_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨
        (step anchor_tm cfg').isNone) := by
  cases m with
  | mEmptyE =>
    rcases hv with ⟨rfl, hvR, hn2⟩
    rcases step_mEmptyE_sound R hvR hn2 with ⟨hs, hv'⟩
    exact ⟨anchor_evalCfg (.mEmptyC, [], push0R R), hs, Or.inl ⟨(.mEmptyC, [], push0R R), hv', rfl⟩⟩
  | mEmptyC =>
    rcases hv with ⟨rfl, hvR, _⟩
    rcases step_mEmptyC_sound R hvR with ⟨hs, hv'⟩
    exact ⟨anchor_evalCfg (.mSweepB, [.u10], .r1 :: R), hs,
      Or.inl ⟨(.mSweepB, [.u10], .r1 :: R), hv', rfl⟩⟩
  | mSweepB =>
    rcases L with _ | ⟨t, Lt⟩
    · nomatch hv
    · have h_eq : anchor_evalCfg (.mSweepB, t :: Lt, R) = ((encLB (t :: Lt)) {{1}}> encR R) := rfl
      rw [h_eq]
      rcases step_mSweepB_drain R t Lt hv with ⟨t', Lt', Rb, hvRb, hs1⟩
      rcases step_bounce_first t' Lt' Rb hvRb with ⟨d0, hvd0, hs2⟩
      have hs12 := stepPlus_trans hs1 hs2
      rcases drain_L_star Lt' d0 hvd0 with ⟨cfg_end, hs3, post3⟩
      have hs123 := stepPlus_stepStar_stepPlus hs12 hs3
      rcases post3 with ⟨d_end, hvd_end, rfl⟩ | hh
      · rcases finish_drain_nil d_end hvd_end with ⟨s', hvs', hs4⟩
        exact ⟨anchor_evalCfg s', stepPlus_stepStar_stepPlus hs123 hs4, Or.inl ⟨s', hvs', rfl⟩⟩
      · exact ⟨cfg_end, hs123, Or.inr hh⟩

theorem anchor_segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((anchor_evalCfg s) [anchor_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨
        (step anchor_tm cfg').isNone) :=
  anchor_segmented_step_sound s.1 s.2.1 s.2.2 hv

-- ===========================================================================
-- E1 Conjugation from `anchor_tm` (`1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`) to `target_tm`
-- ===========================================================================


@[simp] def σ_e1 : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 5
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 3

def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

def conjStmt (f : Bool) : Stmt (Fin 2) → Stmt (Fin 2)
  | ⟨w, d⟩ => ⟨w, if f then flipDir d else d⟩

def conjOut (σ : Fin 6 → Fin 6) (f : Bool) :
    Option (Fin 6) × Stmt (Fin 2) → Option (Fin 6) × Stmt (Fin 2)
  | (q', st) => (q'.map σ, conjStmt f st)

def mirrorTape (f : Bool) (T : Tape (Fin 2)) : Tape (Fin 2) :=
  if f then ⟨T.head, T.right, T.left⟩ else T

def conjCfg (σ : Fin 6 → Fin 6) (f : Bool) (c : Cfg (Fin 2) (Fin 6)) :
    Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map σ, mirrorTape f c.tape⟩

def TableIso (M' M : Machine (Fin 2) (Fin 6)) (σ : Fin 6 → Fin 6) (f : Bool) : Prop :=
  Function.Injective σ ∧ ∀ q a, M' (σ q) a = (M q a).map (conjOut σ f)

theorem tableIso_e1 : TableIso target_tm anchor_tm σ_e1 true := by
  refine ⟨?_, ?_⟩
  · intro a b h; revert a b h; decide
  · intro q a
    rcases q with ⟨_ | _ | _ | _ | _ | _ | q, hq⟩ <;>
      rcases a with ⟨_ | _ | a, ha⟩ <;> first | rfl | omega

theorem head_mirrorTape (f : Bool) (T : Tape (Fin 2)) :
    (mirrorTape f T).head = T.head := by
  cases f <;> rfl

theorem mirrorTape_write (f : Bool) (s : Fin 2) (T : Tape (Fin 2)) :
    mirrorTape f (T.write s) = (mirrorTape f T).write s := by
  cases f <;> rfl

theorem mirrorTape_move (f : Bool) (d : Dir) (T : Tape (Fin 2)) :
    mirrorTape f (T.move d) = (mirrorTape f T).move (if f then flipDir d else d) := by
  cases f <;> cases d <;> rfl

theorem step_conj_eq {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool}
    (h : TableIso M' M σ f) (c : Cfg (Fin 2) (Fin 6)) :
    step M' (conjCfg σ f c) = (step M c).map (conjCfg σ f) := by
  rcases c with ⟨_ | q, T⟩
  · rfl
  · simp only [conjCfg, step, Option.map_some, head_mirrorTape, h.2 q T.head, Option.map_map]
    congr 1
    funext ⟨q', w, d⟩
    simp only [Function.comp_apply, conjOut, conjStmt, conjCfg, mirrorTape_write, mirrorTape_move]

theorem enc_multiStep_conj_eq {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool}
    (h : TableIso M' M σ f) (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) :
    multiStep M' (conjCfg σ f c) n = (multiStep M c n).map (conjCfg σ f) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [multiStep_succ, multiStep_succ, step_conj_eq h]
    cases step M c with
    | none => rfl
    | some W => simp [ih]

@[simp] def segsL (s : SegState) : List (SegRegionKind (Fin 2)) := anchor_segsR s
@[simp] def segsR (s : SegState) : List (SegRegionKind (Fin 2)) := anchor_segsL s
@[simp] def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  conjCfg σ_e1 true (anchor_evalCfg s)

theorem segs_len_le_three (s : SegState) (hs : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 :=
  And.symm (anchor_segs_len_le_three s hs)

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
  obtain ⟨q, vL, vR, hvL, hvR, h⟩ := anchor_valid_seg_modes m
  refine ⟨σ_e1 q, vR, vL, hvR, hvL, fun s hs hm => ?_⟩
  rcases h s hs hm with h0 | hL | hR
  · left; exact congrArg (conjCfg σ_e1 true) h0
  · right; right; exact congrArg (conjCfg σ_e1 true) hL
  · right; left; exact congrArg (conjCfg σ_e1 true) hR

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  anchor_segsL_nowhere_dense

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  anchor_segsR_nowhere_dense

@[simp] def s₀ : SegState := (.mEmptyE, [], [.r1])

theorem valid_s₀ : ValidSeg s₀ := by
  simp [s₀, ValidSeg, ValidR, HeadNot2]

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, anchor_evalCfg, evalSegCfg, s₀, conjCfg, mirrorTape, σ_e1, Option.map,
    applyView, encLB, encR, lbWord, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg_a, ⟨n, hn, hstep⟩, h_next⟩ := anchor_segmented_system_closed s hs
  refine ⟨conjCfg σ_e1 true cfg_a, ⟨n, hn, ?_⟩, ?_⟩
  · change multiStep target_tm (conjCfg σ_e1 true (anchor_evalCfg s)) n =
      some (conjCfg σ_e1 true cfg_a)
    rw [enc_multiStep_conj_eq tableIso_e1 n (anchor_evalCfg s), hstep]
    rfl
  · rcases h_next with ⟨s', hs', rfl⟩ | h_halt
    · exact Or.inl ⟨s', hs', rfl⟩
    · right
      rw [step_conj_eq tableIso_e1 cfg_a]
      cases h : step anchor_tm cfg_a with
      | none => rfl
      | some c => rw [h] at h_halt; cases h_halt

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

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
    ⟨[.mEmptyC, .mEmptyE, .mSweepB], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE
