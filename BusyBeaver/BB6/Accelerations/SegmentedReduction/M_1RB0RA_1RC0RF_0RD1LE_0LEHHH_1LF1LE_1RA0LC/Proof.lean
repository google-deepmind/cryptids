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
# Busy Beaver Machine `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- BB(6) `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` (1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC)
-- derived_from: suspects/partial/accelerated/m_1rb0ra_1rc0rf_0rd1le_0lehhh_1lf1le_1ra0lc/has_queried_acceleration.lean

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

/-- Two outer checkpoint modes of BB(6) `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` (1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC)
    (`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`). -/
inductive SegMode where
  | mE0
  | mF
deriving DecidableEq, Repr

/-- Bounded left half-tape one-run tokens `1^c ++ [0]` (`0 ≤ c ≤ 4`). -/
inductive LTok5 where
  | l0
  | l1
  | l2
  | l3
  | l4
deriving DecidableEq, Repr

/-- Bounded right half-tape tokens `[1]` and `[0, 1]`. -/
inductive RTok2 where
  | r0
  | r1
deriving DecidableEq, Repr

@[simp]
def lWord : LTok5 → List (Fin 2)
  | .l0 => [0]
  | .l1 => [1, 0]
  | .l2 => [1, 1, 0]
  | .l3 => [1, 1, 1, 0]
  | .l4 => [1, 1, 1, 1, 0]

@[simp]
def r2Word : RTok2 → List (Fin 2)
  | .r0 => [1]
  | .r1 => [0, 1]

@[simp]
def encL : List LTok5 → zB
  | [] => default
  | tok :: Ct => lWord tok +> encL Ct

@[simp]
def encR_on : List RTok2 → zB → zB
  | [], W => W
  | .r0 :: Rt, W => (1 : Fin 2) >> encR_on Rt W
  | .r1 :: Rt, W => (0 : Fin 2) >> (1 : Fin 2) >> encR_on Rt W

@[simp]
def encR (R : List RTok2) : zB :=
  encR_on R default

@[simp]
def HeadPos : List LTok5 → Prop
  | [] => False
  | .l0 :: _ => False
  | _ :: _ => True

@[simp]
def Not02 : List LTok5 → Prop
  | .l0 :: .l2 :: _ => False
  | _ => True

@[simp]
def Not02Or002 : List LTok5 → Prop
  | .l0 :: .l2 :: _ => False
  | .l0 :: .l0 :: .l2 :: _ => False
  | _ => True

theorem not02_of_not02Or002_l0 (Mt : List LTok5)
    (h : Not02Or002 (.l0 :: Mt)) : Not02 Mt := by
  rcases Mt with _ | ⟨t1, _ | ⟨t2, _⟩⟩
  · trivial
  · simp [Not02]
  · cases t1 <;> cases t2 <;> simp_all [Not02Or002, Not02]

theorem not02Or002_l0_l0 (Mt : List LTok5)
    (h : Not02Or002 (.l0 :: Mt)) : Not02Or002 (.l0 :: .l0 :: Mt) := by
  rcases Mt with _ | ⟨t1, _⟩ <;> try trivial
  cases t1 <;> simp_all [Not02Or002]

/-- Syntactic left-stack invariant tracking separator presence `zPos` and big-run allowance `canBig`. -/
@[simp]
def ValidC : Bool → Bool → List LTok5 → Prop
  | _, _, [] => True
  | _, canBig, .l0 :: rest => ValidC true canBig rest
  | zPos, _, .l1 :: rest => ValidC false (!zPos) rest
  | _, _, .l2 :: rest => ValidC false false rest
  | _, true, .l3 :: rest => ValidC false false rest
  | _, false, .l3 :: _ => False
  | false, true, .l4 :: rest => ValidC false false rest
  | true, _, .l4 :: _ => False
  | _, false, .l4 :: _ => False

/-- Eight-branch syntactic head-boundary invariant across states `q ∈ {0, 1, 2, 3, 5}`. -/
@[simp]
def ValidAny8 : Fin 6 → List LTok5 → Prop
  | 0, [] => True
  | 0, .l0 :: Ct => Not02Or002 (.l0 :: Ct) ∧ ValidC false false (.l0 :: Ct)
  | 0, .l1 :: Ct => HeadPos Ct ∧ ValidC false false Ct
  | 1, .l1 :: Ct => Not02 Ct ∧ ValidC false false Ct
  | 1, .l2 :: Ct => HeadPos Ct ∧ ValidC false false Ct
  | 2, .l2 :: Ct => Not02 Ct ∧ ValidC false false Ct
  | 2, .l3 :: Ct => HeadPos Ct ∧ ValidC false false Ct
  | 3, .l0 :: .l2 :: Ct2 => Not02 Ct2 ∧ ValidC false false Ct2
  | 3, .l0 :: .l3 :: Ct2 => HeadPos Ct2 ∧ ValidC false false Ct2
  | 5, .l0 :: .l1 :: Ct2 => ValidC false true Ct2
  | 5, .l0 :: .l2 :: Ct2 => HeadPos Ct2 ∧ ValidC false false Ct2
  | _, _ => False

abbrev SegState := SegMode × List LTok5 × List RTok2

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg : SegState → Prop
  | (.mE0, C, _) => HeadPos C ∧ ValidC false true C
  | (.mF, C, _) => ValidAny8 5 C

@[simp]
def topL : List LTok5 → List (Fin 2)
  | [] => []
  | tok :: _ => lWord tok

@[simp]
def tailL : List LTok5 → List (List (Fin 2))
  | [] => []
  | _ :: Ct => Ct.map lWord

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topL s.2.1), .finWord (tailL s.2.1)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map r2Word)]

@[simp]
def evalCfg : SegState → Cfg (Fin 2) (Fin 6)
  | (.mE0, C, R) => ((0 : Fin 2) >> encL C) <{{4}} (encR R)
  | (.mF, C, R) => (encL C) {{5}}> (encR R)

theorem evalSegRegion_lWord (C : List LTok5) :
    evalSegRegion (.finWord (C.map lWord)) +> (default : zB) = encL C := by
  induction C with
  | nil => simp [evalSegRegion, encL, listblank_append_nil]
  | cons tok rest ih =>
    simp only [List.map_cons, evalSegRegion, encL, ← ih]
    exact listblank_append_right_assoc (lWord tok)
      (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_r2Word (R : List RTok2) :
    evalSegRegion (.finWord (R.map r2Word)) +> (default : zB) = encR R := by
  induction R with
  | nil => simp [evalSegRegion, encR, encR_on, listblank_append_nil]
  | cons tok rest ih =>
    cases tok with
    | r0 =>
      simp only [List.map_cons, evalSegRegion, encR, encR_on] at ih ⊢
      rw [← ih]
      exact listblank_append_right_assoc [1]
        (evalSegRegion (.finWord (rest.map r2Word))) default
    | r1 =>
      simp only [List.map_cons, evalSegRegion, encR, encR_on] at ih ⊢
      rw [← ih]
      exact listblank_append_right_assoc [0, 1]
        (evalSegRegion (.finWord (rest.map r2Word))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (C : List LTok5) (R : List RTok2) :
    evalSegmentedHalf (segsL (m, C, R)) = encL C := by
  cases C with
  | nil =>
    simp [segsL, topL, tailL, evalSegmentedHalf, evalSegRegion, encL,
      listblank_append_nil]
  | cons tok rest =>
    simp only [segsL, topL, tailL, evalSegmentedHalf, evalSegRegion, encL,
      evalSegRegion_lWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (C : List LTok5) (R : List RTok2) :
    evalSegmentedHalf (segsR (m, C, R)) = encR R :=
  evalSegRegion_r2Word R

theorem noFactor_11111_lWord (tok : LTok5) (t : zB)
    (ht : WordRunStack.NoFactor [1, 1, 1, 1, 1] t) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1] (lWord tok +> t) := by
  have h0 : WordRunStack.NoFactor [1, 1, 1, 1, 1] ((0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1] (0 : Fin 2) t ht 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  have h10 : WordRunStack.NoFactor [1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1] (1 : Fin 2) _ h0 1
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h110 : WordRunStack.NoFactor [1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1] (1 : Fin 2) _ h10 2
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_zero]; decide)
  have h1110 : WordRunStack.NoFactor [1, 1, 1, 1, 1]
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1] (1 : Fin 2) _ h110 3
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  cases tok with
  | l0 => simpa [lWord, ListBlank.append] using h0
  | l1 => simpa [lWord, ListBlank.append] using h10
  | l2 => simpa [lWord, ListBlank.append] using h110
  | l3 => simpa [lWord, ListBlank.append] using h1110
  | l4 =>
    simp only [lWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1] (1 : Fin 2) _
      h1110 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
            WordRunStack.nth_cons_zero]; decide)

theorem noFactor_11111_encL :
    ∀ C : List LTok5, WordRunStack.NoFactor [1, 1, 1, 1, 1] (encL C)
  | [] =>
    WordRunStack.noFactor_default [1, 1, 1, 1, 1] 0 (by decide) (by decide)
  | tok :: Ct =>
    noFactor_11111_lWord tok (encL Ct) (noFactor_11111_encL Ct)

theorem noFactor_001_encR :
    ∀ R : List RTok2, WordRunStack.NoFactor [0, 0, 1] (encR R)
  | [] =>
    WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | .r0 :: Rt =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) (encR Rt)
      (noFactor_001_encR Rt) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .r1 :: Rt => by
    have ih := noFactor_001_encR Rt
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> encR Rt) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) (encR Rt)
        ih 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2)
      ((1 : Fin 2) >> encR Rt) h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1, 1, 1]
    (fun ⟨_, C, _⟩ _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_11111_encL C)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_001_encR R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mE0 =>
    refine ⟨4, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', C, R⟩ _ hm
    cases hm
    right; left
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    simp [evalCfg, applyView, ListBlank.append]
  | mF =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨m', C, R⟩ _ hm
    cases hm
    right; right
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    simp [evalCfg, applyView, ListBlank.append]

theorem validC_weaken :
    ∀ (z1 z2 b1 b2 : Bool) (C : List LTok5),
      (z2 = true → z1 = true) →
      (b1 = true → b2 = true) →
      ValidC z1 b1 C → ValidC z2 b2 C
  | _, _, _, _, [], _, _, _ => trivial
  | _, _, b1, b2, .l0 :: rest, _, hb, hv =>
    validC_weaken true true b1 b2 rest (fun _ => rfl) hb hv
  | z1, z2, _, _, .l1 :: rest, hz, _, hv =>
    validC_weaken false false (!z1) (!z2) rest ((by intro h; cases h))
      (by cases z1 <;> cases z2 <;> simp_all) hv
  | _, _, _, _, .l2 :: rest, _, _, hv => hv
  | _, _, true, b2, .l3 :: rest, _, hb, hv => by
    have hb2 : b2 = true := hb rfl
    subst hb2; exact hv
  | _, _, false, _, .l3 :: _, _, _, hv => nomatch hv
  | false, z2, true, b2, .l4 :: rest, hz, hb, hv => by
    have hb2 : b2 = true := hb rfl
    subst hb2
    cases z2 with
    | false => exact hv
    | true => cases hz rfl
  | true, _, _, _, .l4 :: _, _, _, hv => nomatch hv
  | false, _, false, _, .l4 :: _, _, _, hv => nomatch hv

@[simp]
def bump1 : List LTok5 → List LTok5
  | [] => [.l1]
  | .l0 :: v => .l1 :: v
  | .l1 :: v => .l2 :: v
  | .l2 :: v => .l3 :: v
  | .l3 :: v => .l4 :: v
  | .l4 :: v => .l4 :: v

theorem one_cons_encL (u : List LTok5) {cb : Bool} (hu : ValidC true cb u) :
    ((1 : Fin 2) >> encL u) = encL (bump1 u) := by
  cases u with
  | nil =>
    simp only [bump1, encL, lWord, ListBlank.append, zero_cons_default]
  | cons tok v =>
    cases tok with
    | l0 => rfl
    | l1 => rfl
    | l2 => rfl
    | l3 => rfl
    | l4 => nomatch hu

/-- Exact base-2 multiplicative excursion rank (`rkAux after0 C`). -/
@[simp]
def rkAux : Bool → List LTok5 → ℕ
  | _, [] => 1
  | _, .l0 :: rest => rkAux true rest
  | false, .l1 :: rest => rkAux false rest
  | true, .l1 :: rest => 2 * rkAux false rest + 1
  | false, .l2 :: rest => 2 * rkAux false rest + 1
  | true, .l2 :: rest => 4 * rkAux false rest + 3
  | false, .l3 :: rest => 4 * rkAux false rest + 3
  | true, .l3 :: rest => 8 * rkAux false rest + 7
  | _, .l4 :: rest => 8 * rkAux false rest + 7

@[simp]
def rk (C : List LTok5) : ℕ :=
  rkAux false C

theorem rkAux_pos : ∀ (a : Bool) (C : List LTok5), 1 ≤ rkAux a C
  | _, [] => le_refl 1
  | _, .l0 :: rest => rkAux_pos true rest
  | false, .l1 :: rest => rkAux_pos false rest
  | true, .l1 :: rest => by have := rkAux_pos false rest; simp only [rkAux]; omega
  | false, .l2 :: rest => by have := rkAux_pos false rest; simp only [rkAux]; omega
  | true, .l2 :: rest => by have := rkAux_pos false rest; simp only [rkAux]; omega
  | false, .l3 :: rest => by have := rkAux_pos false rest; simp only [rkAux]; omega
  | true, .l3 :: rest => by have := rkAux_pos false rest; simp only [rkAux]; omega
  | _, .l4 :: rest => by have := rkAux_pos false rest; simp only [rkAux]; omega

theorem rk_le_rkAux_true : ∀ C : List LTok5, rk C ≤ rkAux true C
  | [] => le_refl 1
  | .l0 :: _ => le_refl _
  | .l1 :: rest => by simp only [rk, rkAux]; omega
  | .l2 :: rest => by simp only [rk, rkAux]; omega
  | .l3 :: rest => by simp only [rk, rkAux]; omega
  | .l4 :: rest => le_refl _

@[simp]
def wtE : Fin 6 → List LTok5 → ℕ
  | 0, [] => 1
  | 0, .l0 :: Mt => rk Mt
  | 0, .l1 :: Mt => 2 * rk Mt + 1
  | 1, .l1 :: Mt => 2 * rk Mt + 1
  | 1, .l2 :: Mt => 4 * rk Mt + 3
  | 2, M => rk M
  | 3, .l0 :: M1 => 2 * rk M1 + 1
  | 5, .l0 :: Mt => rk Mt
  | _, M => rk M

@[simp]
def wtA1 : Fin 6 → List LTok5 → ℕ
  | 0, [] => 1
  | 0, .l0 :: Mt => rk (.l0 :: Mt)
  | 0, .l1 :: Mt => 2 * rk Mt + 1
  | 1, .l1 :: Mt => 2 * rk Mt + 1
  | 1, .l2 :: Mt => 4 * rk Mt + 3
  | 2, M => rk M
  | 3, .l0 :: M1 => 2 * rk M1 + 1
  | 5, M => rk M
  | _, M => rk M

theorem fin6_eq (q : Fin 6) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
  rcases q with ⟨_ | _ | _ | _ | _ | _ | _, hlt⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

theorem wtE_le_wtA1 (q : Fin 6) (M : List LTok5) (hv : ValidAny8 q M) :
    wtE q M ≤ wtA1 q M := by
  rcases fin6_eq q with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases M with _ | ⟨tok, Mt⟩
    · exact le_refl 1
    · cases tok with
      | l0 => simpa [wtE, wtA1, rk, rkAux] using rk_le_rkAux_true Mt
      | l1 => exact le_refl _
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv
  · rcases M with _ | ⟨tok, Mt⟩
    · nomatch hv
    · cases tok with
      | l0 => nomatch hv
      | l1 => exact le_refl _
      | l2 => exact le_refl _
      | l3 => nomatch hv
      | l4 => nomatch hv
  · exact le_refl _
  · rcases M with _ | ⟨tok, M1⟩
    · nomatch hv
    · cases tok with
      | l0 => exact le_refl _
      | l1 => nomatch hv
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv
  · nomatch hv
  · rcases M with _ | ⟨tok, Mt⟩
    · nomatch hv
    · cases tok with
      | l0 => simpa [wtE, wtA1, rk, rkAux] using rk_le_rkAux_true Mt
      | l1 => nomatch hv
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv

theorem wtA1_le_two_wtE (q : Fin 6) (M : List LTok5) (hv : ValidAny8 q M) :
    wtA1 q M ≤ 2 * wtE q M + 1 := by
  rcases fin6_eq q with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases M with _ | ⟨tok, Mt⟩
    · simp [wtA1, wtE]
    · cases tok with
      | l0 =>
        rcases hv with ⟨hno, hvc⟩
        simp only [wtA1, wtE, rk, rkAux]
        rcases Mt with _ | ⟨t2, Mt2⟩
        · simp [rkAux]
        · cases t2 with
          | l0 =>
            have := rk_le_rkAux_true Mt2
            simp only [rk] at this
            simp only [rkAux]; omega
          | l1 => simp only [rkAux]; omega
          | l2 => simp [Not02Or002] at hno
          | l3 => simp [ValidC] at hvc
          | l4 => simp [ValidC] at hvc
      | l1 => simp [wtA1, wtE]; omega
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv
  · rcases M with _ | ⟨tok, Mt⟩
    · nomatch hv
    · cases tok with
      | l0 => nomatch hv
      | l1 => simp [wtA1, wtE]; omega
      | l2 => simp [wtA1, wtE]; omega
      | l3 => nomatch hv
      | l4 => nomatch hv
  · simp [wtA1, wtE]; omega
  · rcases M with _ | ⟨tok, M1⟩
    · nomatch hv
    · cases tok with
      | l0 => simp [wtA1, wtE]; omega
      | l1 => nomatch hv
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv
  · nomatch hv
  · rcases M with _ | ⟨tok, Mt⟩
    · nomatch hv
    · cases tok with
      | l0 =>
        rcases Mt with _ | ⟨t2, Mt2⟩
        · nomatch hv
        · cases t2 with
          | l0 => nomatch hv
          | l1 => simp [wtA1, wtE, rk, rkAux]
          | l2 => simp [wtA1, wtE, rk, rkAux]; omega
          | l3 => nomatch hv
          | l4 => nomatch hv
      | l1 => nomatch hv
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv

def HaltsPlus (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ c, (cfg [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone

def HaltsFrom (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (step target_tm cfg).isNone ∨ HaltsPlus cfg

theorem haltsPlus_of_stepPlus_haltsFrom {c0 c1 : Cfg (Fin 2) (Fin 6)}
    (h01 : c0 [target_tm]⊢⁺ c1) (hh : HaltsFrom c1) : HaltsPlus c0 := by
  rcases hh with hnone | ⟨c2, h12, hnone⟩
  · exact ⟨c1, h01, hnone⟩
  · exact ⟨c2, stepPlus_trans h01 h12, hnone⟩

theorem haltsPlus_of_stepPlus_haltsPlus {c0 c1 : Cfg (Fin 2) (Fin 6)}
    (h01 : c0 [target_tm]⊢⁺ c1) (hh : HaltsPlus c1) : HaltsPlus c0 :=
  haltsPlus_of_stepPlus_haltsFrom h01 (Or.inr hh)

def OutP0 (U : ℕ) (cfg : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  HaltsFrom cfg ∨
    ∃ q' M', ValidAny8 q' M' ∧ wtA1 q' M' ≤ U ∧
      (q' = 2 → 2 * wtA1 q' M' + 1 ≤ U) ∧
      (cfg [target_tm]⊢⁺ ((encL M') {{q'}}> W))

def OutA1From (U : ℕ) (cfg : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  HaltsFrom cfg ∨
    ∃ q' M', ValidAny8 q' M' ∧ wtA1 q' M' ≤ U ∧
      (cfg [target_tm]⊢⁺ ((encL M') {{q'}}> W))

def OutEFrom (U : ℕ) (cfg : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  HaltsFrom cfg ∨
    ∃ q' M', ValidAny8 q' M' ∧ wtE q' M' ≤ U ∧
      (cfg [target_tm]⊢⁺ ((encL M') {{q'}}> W))

def OutEPlus (U : ℕ) (cfg : Cfg (Fin 2) (Fin 6)) (W : zB) : Prop :=
  HaltsPlus cfg ∨
    ∃ q' M', ValidAny8 q' M' ∧ wtE q' M' ≤ U ∧
      (cfg [target_tm]⊢⁺ ((encL M') {{q'}}> W))

def Step1P0 (R : ℕ) : Prop :=
  ∀ q M W, ValidAny8 q M → wtE q M ≤ R →
    OutP0 (2 * R + 1) ((encL M) {{q}}> ((0 : Fin 2) >> W)) W

def Step2R0Non2 (R : ℕ) : Prop :=
  ∀ q M W, ValidAny8 q M → q ≠ 2 → wtA1 q M ≤ R →
    OutP0 R ((encL M) {{q}}> ((1 : Fin 2) >> W)) W

def Step3R0All (R : ℕ) : Prop :=
  ∀ q M W, ValidAny8 q M → wtA1 q M ≤ R →
    OutA1From R ((encL M) {{q}}> ((1 : Fin 2) >> W)) W

def Step4R1 (R : ℕ) : Prop :=
  ∀ q M W, ValidAny8 q M → wtE q M ≤ R →
    OutEFrom R ((encL M) {{q}}> ((0 : Fin 2) >> (1 : Fin 2) >> W)) W

def Step5Eval (R : ℕ) : Prop :=
  ∀ C W, HeadPos C → ValidC false true C → rk C ≤ R →
    OutEPlus R (((0 : Fin 2) >> encL C) <{{4}} W) W

def BundleAt (R : ℕ) : Prop :=
  Step1P0 R ∧ Step2R0Non2 R ∧ Step3R0All R ∧ Step4R1 R ∧ Step5Eval R

/-- Base micro-step for `eval_E (c :: Ct)` when `¬ HeadPos Ct` (`Ct = []` or `.l0 :: u`). -/
theorem eval_base_not_headPos (c : LTok5) (Ct : List LTok5) (W : zB)
    (hc : HeadPos (c :: Ct)) (hvc : ValidC false true (c :: Ct))
    (hnh : ¬ HeadPos Ct) :
    ∃ M', ValidAny8 5 M' ∧ wtE 5 M' ≤ rk (c :: Ct) ∧
      ((((0 : Fin 2) >> encL (c :: Ct)) <{{4}} W) [target_tm]⊢⁺
        ((encL M') {{5}}> W)) := by
  have hCt_cases : Ct = [] ∨ ∃ u, Ct = .l0 :: u := by
    rcases Ct with _ | ⟨d, u⟩
    · exact Or.inl rfl
    · cases d with
      | l0 => exact Or.inr ⟨u, rfl⟩
      | l1 => simp [HeadPos] at hnh
      | l2 => simp [HeadPos] at hnh
      | l3 => simp [HeadPos] at hnh
      | l4 => simp [HeadPos] at hnh
  cases c with
  | l0 => simp [HeadPos] at hc
  | l1 =>
    rcases hCt_cases with rfl | ⟨u, rfl⟩
    · refine ⟨[.l0, .l1, .l1], trivial, (by simp [wtE, rk, rkAux]), ?_⟩
      simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute; execute
    · have hu : ValidC true true u := hvc
      refine ⟨.l0 :: .l1 :: bump1 u, ?_, ?_, ?_⟩
      · simp only [ValidAny8]
        cases u with
        | nil => trivial
        | cons t v =>
          cases t with
          | l0 => exact validC_weaken true false true true v (fun _ => rfl) (fun _ => rfl) hu
          | l1 => exact hu
          | l2 => exact hu
          | l3 => exact hu
          | l4 => nomatch hu
      · simp only [wtE, rk, rkAux]
        cases u with
        | nil => simp [bump1, rkAux]
        | cons t v =>
          cases t with
          | l0 => simpa [bump1, rkAux] using rk_le_rkAux_true v
          | l1 => simp [bump1, rkAux]
          | l2 => simp [bump1, rkAux]
          | l3 => simp [bump1, rkAux]
          | l4 => nomatch hu
      · have h1u := one_cons_encL u hu
        simp only [encL, lWord, ListBlank.append]
        rw [← h1u]
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute; execute
  | l2 =>
    rcases hCt_cases with rfl | ⟨u, rfl⟩
    · refine ⟨[.l0, .l1, .l0, .l1], trivial, (by simp [wtE, rk, rkAux]), ?_⟩
      simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute; execute
    · have hu : ValidC true false u := hvc
      refine ⟨.l0 :: .l1 :: .l0 :: bump1 u, ?_, ?_, ?_⟩
      · simp only [ValidAny8, ValidC]
        cases u with
        | nil => trivial
        | cons t v =>
          cases t with
          | l0 => exact validC_weaken true false false false v (fun _ => rfl) (fun h => h) hu
          | l1 => exact hu
          | l2 => exact hu
          | l3 => nomatch hu
          | l4 => nomatch hu
      · simp only [wtE, rk, rkAux]
        cases u with
        | nil => simp [bump1, rkAux]
        | cons t v =>
          cases t with
          | l0 =>
            have := rk_le_rkAux_true v
            simp only [rk] at this
            simp only [bump1, rkAux]; omega
          | l1 => simp [bump1, rkAux]; omega
          | l2 => simp [bump1, rkAux]; omega
          | l3 => nomatch hu
          | l4 => nomatch hu
      · have h1u := one_cons_encL u hu
        simp only [encL, lWord, ListBlank.append]
        rw [← h1u]
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute; execute
  | l3 =>
    rcases hCt_cases with rfl | ⟨u, rfl⟩
    · refine ⟨[.l0, .l1, .l0, .l0, .l1], trivial, (by simp [wtE, rk, rkAux]), ?_⟩
      simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute; execute
    · have hu : ValidC true false u := hvc
      refine ⟨.l0 :: .l1 :: .l0 :: .l0 :: bump1 u, ?_, ?_, ?_⟩
      · simp only [ValidAny8, ValidC]
        cases u with
        | nil => trivial
        | cons t v =>
          cases t with
          | l0 => exact validC_weaken true false false false v (fun _ => rfl) (fun h => h) hu
          | l1 => exact hu
          | l2 => exact hu
          | l3 => nomatch hu
          | l4 => nomatch hu
      · simp only [wtE, rk, rkAux]
        cases u with
        | nil => simp [bump1, rkAux]
        | cons t v =>
          cases t with
          | l0 =>
            have := rk_le_rkAux_true v
            simp only [rk] at this
            simp only [bump1, rkAux]; omega
          | l1 => simp [bump1, rkAux]; omega
          | l2 => simp [bump1, rkAux]; omega
          | l3 => nomatch hu
          | l4 => nomatch hu
      · have h1u := one_cons_encL u hu
        simp only [encL, lWord, ListBlank.append]
        rw [← h1u]
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute; execute
  | l4 =>
    rcases hCt_cases with rfl | ⟨u, rfl⟩
    · refine ⟨[.l0, .l1, .l0, .l0, .l0, .l1], trivial, (by simp [wtE, rk, rkAux]), ?_⟩
      simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute; execute
    · have hu : ValidC true false u := hvc
      refine ⟨.l0 :: .l1 :: .l0 :: .l0 :: .l0 :: bump1 u, ?_, ?_, ?_⟩
      · simp only [ValidAny8, ValidC]
        cases u with
        | nil => trivial
        | cons t v =>
          cases t with
          | l0 => exact validC_weaken true false false false v (fun _ => rfl) (fun h => h) hu
          | l1 => exact hu
          | l2 => exact hu
          | l3 => nomatch hu
          | l4 => nomatch hu
      · simp only [wtE, rk, rkAux]
        cases u with
        | nil => simp [bump1, rkAux]
        | cons t v =>
          cases t with
          | l0 =>
            have := rk_le_rkAux_true v
            simp only [rk] at this
            simp only [bump1, rkAux]; omega
          | l1 => simp [bump1, rkAux]; omega
          | l2 => simp [bump1, rkAux]; omega
          | l3 => nomatch hu
          | l4 => nomatch hu
      · have h1u := one_cons_encL u hu
        simp only [encL, lWord, ListBlank.append]
        rw [← h1u]
        simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute; execute

/-- Base micro-step for `q = 2, M = .l2 :: Mt` on `(1 : Fin 2) >> W` when `¬ HeadPos Mt`. -/
theorem peel2_base_not_headPos (Mt : List LTok5) (W : zB)
    (hno : Not02 Mt) (hvc : ValidC false false Mt) (hnh : ¬ HeadPos Mt) :
    ∃ M', ValidAny8 0 M' ∧ wtA1 0 M' ≤ rk (.l2 :: Mt) ∧
      ((((encL (.l2 :: Mt)) {{2}}> ((1 : Fin 2) >> W))) [target_tm]⊢⁺
        ((encL M') {{0}}> W)) := by
  have hMt_cases : Mt = [] ∨ ∃ u, Mt = .l0 :: u := by
    rcases Mt with _ | ⟨d, u⟩
    · exact Or.inl rfl
    · cases d with
      | l0 => exact Or.inr ⟨u, rfl⟩
      | l1 => simp [HeadPos] at hnh
      | l2 => simp [HeadPos] at hnh
      | l3 => simp [HeadPos] at hnh
      | l4 => simp [HeadPos] at hnh
  rcases hMt_cases with rfl | ⟨u, rfl⟩
  · refine ⟨[.l0, .l0, .l0, .l0, .l1], ⟨trivial, trivial⟩, (by simp [wtA1, rk, rkAux]), ?_⟩
    simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
    execute; execute
  · have hu : ValidC true false u := hvc
    refine ⟨.l0 :: .l0 :: .l0 :: .l0 :: bump1 u, ?_, ?_, ?_⟩
    · refine ⟨trivial, ?_⟩
      simp only [ValidC]
      cases u with
      | nil => trivial
      | cons t v =>
        cases t with
        | l0 => exact validC_weaken true false false false v (fun _ => rfl) (fun h => h) hu
        | l1 => exact hu
        | l2 => simp [Not02] at hno
        | l3 => nomatch hu
        | l4 => nomatch hu
    · simp only [wtA1, rk, rkAux]
      cases u with
      | nil => simp [bump1, rkAux]
      | cons t v =>
        cases t with
        | l0 =>
          have := rk_le_rkAux_true v
          simp only [rk] at this
          simp only [bump1, rkAux]; omega
        | l1 => simp [bump1, rkAux]; omega
        | l2 => simp [Not02] at hno
        | l3 => nomatch hu
        | l4 => nomatch hu
    · have h1u := one_cons_encL u hu
      simp only [encL, lWord, ListBlank.append]
      rw [← h1u]
      simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute; execute

theorem bundle_all : ∀ R : ℕ, BundleAt R := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    have h1 : Step1P0 R := by
      intro q M W hv hw
      rcases fin6_eq q with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases M with _ | ⟨tok, Mt⟩
        · right
          refine ⟨1, [.l1], ⟨trivial, trivial⟩,
            (by simp only [wtE] at hw; simp only [wtA1, rk, rkAux]; omega),
            (by intro h; cases h), ?_⟩
          simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · cases tok with
          | l0 =>
            rcases hv with ⟨hno, hvc⟩
            have hno' : Not02 Mt := not02_of_not02Or002_l0 Mt hno
            have hvc' : ValidC false false Mt :=
              validC_weaken true false false false Mt (fun _ => rfl) (fun h => h) hvc
            right
            refine ⟨1, .l1 :: Mt, ⟨hno', hvc'⟩,
              (by simp only [wtA1, wtE] at hw ⊢; omega),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l1 =>
            right
            refine ⟨1, .l2 :: Mt, hv,
              (by simp only [wtA1, wtE] at hw ⊢; omega),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv
      · rcases M with _ | ⟨tok, Mt⟩
        · nomatch hv
        · cases tok with
          | l0 => nomatch hv
          | l1 =>
            right
            refine ⟨2, .l2 :: Mt, hv,
              (by simp only [wtA1, wtE, rk, rkAux] at hw ⊢; omega),
              (fun _ => by simp only [wtA1, wtE, rk, rkAux] at hw ⊢; omega), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l2 =>
            right
            refine ⟨2, .l3 :: Mt, hv,
              (by simp only [wtA1, wtE, rk, rkAux] at hw ⊢; omega),
              (fun _ => by simp only [wtA1, wtE, rk, rkAux] at hw ⊢; omega), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l3 => nomatch hv
          | l4 => nomatch hv
      · rcases M with _ | ⟨tok, Mt⟩
        · nomatch hv
        · cases tok with
          | l0 => nomatch hv
          | l1 => nomatch hv
          | l2 =>
            right
            refine ⟨3, .l0 :: .l2 :: Mt, hv,
              (by simp only [wtA1, wtE] at hw ⊢; omega),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l3 =>
            right
            refine ⟨3, .l0 :: .l3 :: Mt, hv,
              (by simp only [wtA1, wtE] at hw ⊢; omega),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l4 => nomatch hv
      · rcases M with _ | ⟨t0, M1⟩
        · nomatch hv
        · cases t0 with
          | l0 =>
            have hM1_valid : HeadPos M1 ∧ ValidC false true M1 := by
              rcases M1 with _ | ⟨t1, Mt2⟩
              · nomatch hv
              · cases t1 with
                | l0 => nomatch hv
                | l1 => nomatch hv
                | l2 =>
                  exact ⟨trivial, validC_weaken false false false true (.l2 :: Mt2)
                    (fun h => h) (fun _ => rfl) hv.2⟩
                | l3 => exact ⟨trivial, hv.2⟩
                | l4 => nomatch hv
            have hv_pos : 1 ≤ rk M1 := rkAux_pos false M1
            have hv_lt : rk M1 < R := by
              simp only [wtE] at hw; omega
            have hst0 : (((encL (.l0 :: M1)) {{3}}> ((0 : Fin 2) >> W))) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL M1) <{{4}} ((0 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk M1) hv_lt).2.2.2.2 M1 ((0 : Fin 2) >> W)
              hM1_valid.1 hM1_valid.2 (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsPlus hst0 hh))
            · rcases (ih (rk M1) hv_lt).1 q0 M0 W hv0 hw0 with hh2 | ⟨q', M', hv', hw', h2', hst2⟩
              · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                  (stepPlus_trans hst0 hst1) hh2))
              · have hU : 2 * rk M1 + 1 ≤ 2 * R + 1 := by omega
                exact Or.inr ⟨q', M', hv', le_trans hw' hU,
                  fun hq => le_trans (h2' hq) hU,
                  stepPlus_trans (stepPlus_trans hst0 hst1) hst2⟩
          | l1 => nomatch hv
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv
      · nomatch hv
      · rcases M with _ | ⟨t0, M1⟩
        · nomatch hv
        · cases t0 with
          | l0 =>
            rcases M1 with _ | ⟨t1, Mt2⟩
            · nomatch hv
            · cases t1 with
              | l0 => nomatch hv
              | l1 =>
                right
                refine ⟨0, .l1 :: .l1 :: Mt2, ⟨trivial, hv⟩,
                  (by simp only [wtA1, wtE, rk, rkAux] at hw ⊢; omega),
                  (by intro h; cases h), ?_⟩
                simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                  Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
                execute
              | l2 =>
                right
                refine ⟨0, .l1 :: .l2 :: Mt2, ⟨trivial, hv.2⟩,
                  (by simp only [wtA1, wtE, rk, rkAux] at hw ⊢; omega),
                  (by intro h; cases h), ?_⟩
                simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                  Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
                execute
              | l3 => nomatch hv
              | l4 => nomatch hv
          | l1 => nomatch hv
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv

    have h2 : Step2R0Non2 R := by
      intro q M W hv hne2 hw
      rcases fin6_eq q with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases M with _ | ⟨tok, Mt⟩
        · right
          refine ⟨0, [], trivial, hw, (by intro h; cases h), ?_⟩
          simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · cases tok with
          | l0 =>
            rcases hv with ⟨hno, hvc⟩
            have hno2 : Not02Or002 (.l0 :: .l0 :: Mt) := not02Or002_l0_l0 Mt hno
            right
            refine ⟨0, .l0 :: .l0 :: Mt, ⟨hno2, hvc⟩,
              (by simpa [wtA1, rk, rkAux] using hw),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l1 =>
            right
            refine ⟨0, .l0 :: .l1 :: Mt,
              ⟨trivial, validC_weaken false false false false Mt (fun h => h) (fun h => h) hv.2⟩,
              (by simpa [wtA1, rk, rkAux] using hw),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv
      · rcases M with _ | ⟨tok, Mt⟩
        · nomatch hv
        · cases tok with
          | l0 => nomatch hv
          | l1 =>
            right
            refine ⟨5, .l0 :: .l1 :: Mt,
              validC_weaken false false false true Mt (fun h => h) (fun _ => rfl) hv.2,
              (by simpa [wtA1, rk, rkAux] using hw),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l2 =>
            right
            refine ⟨5, .l0 :: .l2 :: Mt, hv,
              (by simpa [wtA1, rk, rkAux] using hw),
              (by intro h; cases h), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l3 => nomatch hv
          | l4 => nomatch hv
      · exact absurd rfl hne2
      · left; left
        simp [step, target_tm]
      · nomatch hv
      · rcases M with _ | ⟨t0, C1⟩
        · nomatch hv
        · cases t0 with
          | l0 =>
            have hC1_info : HeadPos C1 ∧ ValidC false true C1 ∧
                2 * rk C1 + 1 ≤ R := by
              rcases C1 with _ | ⟨t1, Ct2⟩
              · nomatch hv
              · cases t1 with
                | l0 => nomatch hv
                | l1 =>
                  refine ⟨trivial, hv, ?_⟩
                  simpa [wtA1, rk, rkAux] using hw
                | l2 =>
                  refine ⟨trivial,
                    validC_weaken false false false true (.l2 :: Ct2) (fun h => h) (fun _ => rfl) hv.2, ?_⟩
                  simp only [wtA1, rk, rkAux] at hw ⊢; omega
                | l3 => nomatch hv
                | l4 => nomatch hv
            have hv1_pos : 1 ≤ rk C1 := rkAux_pos false C1
            have hv1_lt : rk C1 < R := by omega
            have hst0 : (((encL (.l0 :: C1)) {{5}}> ((1 : Fin 2) >> W))) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL C1) <{{4}} ((0 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk C1) hv1_lt).2.2.2.2 C1 ((0 : Fin 2) >> W)
              hC1_info.1 hC1_info.2.1 (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsPlus hst0 hh))
            · rcases (ih (rk C1) hv1_lt).1 q0 M0 W hv0 hw0 with hh2 | ⟨q', M', hv', hw', h2', hst2⟩
              · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                  (stepPlus_trans hst0 hst1) hh2))
              · exact Or.inr ⟨q', M', hv', le_trans hw' hC1_info.2.2,
                  fun hq => le_trans (h2' hq) hC1_info.2.2,
                  stepPlus_trans (stepPlus_trans hst0 hst1) hst2⟩
          | l1 => nomatch hv
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv

    have h_peel_one_p0 : ∀ (q_c : Fin 6) (M_c : List LTok5) (W_c : zB),
        ValidAny8 q_c M_c → wtA1 q_c M_c ≤ R →
        (q_c = 2 → 2 * wtA1 q_c M_c + 1 ≤ R) →
        OutP0 R ((encL M_c) {{q_c}}> ((1 : Fin 2) >> W_c)) W_c := by
      intro q_c M_c W_c hvc hwc h2c
      by_cases hq2 : q_c = 2
      · subst hq2
        have hw_pos : 1 ≤ wtA1 2 M_c := by
          simpa [wtA1, rk] using rkAux_pos false M_c
        have hw_lt : wtA1 2 M_c < R := by
          have := h2c rfl; omega
        rcases (ih (wtA1 2 M_c) hw_lt).2.2.1 2 M_c W_c hvc (le_refl _) with
          hh | ⟨q', M', hv', hw', hst'⟩
        · exact Or.inl hh
        · have h2R := h2c rfl
          exact Or.inr ⟨q', M', hv', le_trans hw' (by omega),
            (fun _ => by omega), hst'⟩
      · exact h2 q_c M_c W_c hvc hq2 hwc

    have h3 : Step3R0All R := by
      intro q M W hv hw
      by_cases hq2 : q = 2
      · subst hq2
        rcases M with _ | ⟨c23, Mt⟩
        · nomatch hv
        · cases c23 with
          | l0 => nomatch hv
          | l1 => nomatch hv
          | l2 =>
            by_cases hhp : HeadPos Mt
            · have hv0_pos : 1 ≤ rk Mt := rkAux_pos false Mt
              have h2v0 : 2 * rk Mt + 1 ≤ R := by
                simpa [wtA1, rk, rkAux] using hw
              have hv0_lt : rk Mt < R := by omega
              have hMt_vc : ValidC false true Mt :=
                validC_weaken false false false true Mt (fun h => h) (fun _ => rfl) hv.2
              have hst0 : (((encL (.l2 :: Mt)) {{2}}> ((1 : Fin 2) >> W))) [target_tm]⊢⁺
                  (((0 : Fin 2) >> encL Mt) <{{4}}
                    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)) := by
                simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                  Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
                execute
              rcases (ih (rk Mt) hv0_lt).2.2.2.2 Mt
                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)
                hhp hMt_vc (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
              · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsPlus hst0 hh))
              · have hw0_a1 : wtA1 q0 M0 ≤ R :=
                  le_trans (wtA1_le_two_wtE q0 M0 hv0) (by omega)
                have h2_0 : q0 = 2 → 2 * wtA1 q0 M0 + 1 ≤ R := by
                  intro hq0; subst hq0
                  simp only [wtA1, wtE] at hw0 ⊢; omega
                rcases h_peel_one_p0 q0 M0 ((1 : Fin 2) >> (1 : Fin 2) >> W) hv0 hw0_a1 h2_0 with
                  hh1 | ⟨q1, M1, hv1, hw1, h2_1, hst2⟩
                · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                    (stepPlus_trans hst0 hst1) hh1))
                · rcases h_peel_one_p0 q1 M1 ((1 : Fin 2) >> W) hv1 hw1 h2_1 with
                    hh2 | ⟨q2, M2, hv2, hw2, h2_2, hst3⟩
                  · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                      (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hh2))
                  · rcases h_peel_one_p0 q2 M2 W hv2 hw2 h2_2 with
                      hh3 | ⟨q3, M3, hv3, hw3, _, hst4⟩
                    · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                        (stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hst3) hh3))
                    · exact Or.inr ⟨q3, M3, hv3, hw3,
                        stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2)
                          (stepPlus_trans hst3 hst4)⟩
            · rcases peel2_base_not_headPos Mt W hv.1 hv.2 hhp with ⟨M', hv', hw', hst'⟩
              exact Or.inr ⟨0, M', hv', le_trans hw' hw, hst'⟩
          | l3 =>
            have hv0_pos : 1 ≤ rk Mt := rkAux_pos false Mt
            have h4v0 : 4 * rk Mt + 3 ≤ R := by
              simpa [wtA1, rk, rkAux] using hw
            have hv0_lt : rk Mt < R := by omega
            have hMt_vc : ValidC false true Mt :=
              validC_weaken false false false true Mt (fun h => h) (fun _ => rfl) hv.2
            have hst0 : (((encL (.l3 :: Mt)) {{2}}> ((1 : Fin 2) >> W))) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL Mt) <{{4}}
                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk Mt) hv0_lt).2.2.2.2 Mt
              ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)
              hv.1 hMt_vc (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsPlus hst0 hh))
            · have hw0_a1 : wtA1 q0 M0 ≤ R :=
                le_trans (wtA1_le_two_wtE q0 M0 hv0) (by omega)
              have h2_0 : q0 = 2 → 2 * wtA1 q0 M0 + 1 ≤ R := by
                intro hq0; subst hq0
                simp only [wtA1, wtE] at hw0 ⊢; omega
              rcases h_peel_one_p0 q0 M0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> W)
                hv0 hw0_a1 h2_0 with hh1 | ⟨q1, M1, hv1, hw1, h2_1, hst2⟩
              · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                  (stepPlus_trans hst0 hst1) hh1))
              · rcases h_peel_one_p0 q1 M1 ((1 : Fin 2) >> (1 : Fin 2) >> W)
                  hv1 hw1 h2_1 with hh2 | ⟨q2, M2, hv2, hw2, h2_2, hst3⟩
                · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                    (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hh2))
                · rcases h_peel_one_p0 q2 M2 ((1 : Fin 2) >> W)
                    hv2 hw2 h2_2 with hh3 | ⟨q3, M3, hv3, hw3, h2_3, hst4⟩
                  · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                      (stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hst3) hh3))
                  · rcases h_peel_one_p0 q3 M3 W hv3 hw3 h2_3 with
                      hh4 | ⟨q4, M4, hv4, hw4, _, hst5⟩
                    · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                        (stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2)
                          (stepPlus_trans hst3 hst4)) hh4))
                    · exact Or.inr ⟨q4, M4, hv4, hw4,
                        stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2)
                          (stepPlus_trans (stepPlus_trans hst3 hst4) hst5)⟩
          | l4 => nomatch hv
      · rcases h2 q M W hv hq2 hw with hh | ⟨q', M', hv', hw', _, hst'⟩
        · exact Or.inl hh
        · exact Or.inr ⟨q', M', hv', hw', hst'⟩

    have h4 : Step4R1 R := by
      intro q M W hv hw
      rcases fin6_eq q with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases M with _ | ⟨tok, Mt⟩
        · right
          refine ⟨5, [.l0, .l1], trivial, (by simpa [wtE, rk, rkAux] using hw), ?_⟩
          simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
            Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
          execute
        · cases tok with
          | l0 =>
            have hvc' : ValidC false true Mt :=
              validC_weaken true false false true Mt (fun _ => rfl) (fun _ => rfl) hv.2
            right
            refine ⟨5, .l0 :: .l1 :: Mt, hvc', (by simpa [wtE, rk, rkAux] using hw), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l1 =>
            right
            refine ⟨5, .l0 :: .l2 :: Mt, hv, (by simpa [wtE, rk, rkAux] using hw), ?_⟩
            simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
              Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
            execute
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv
      · rcases M with _ | ⟨tok, Mt⟩
        · nomatch hv
        · cases tok with
          | l0 => nomatch hv
          | l1 =>
            have hst0 : (((encL (.l1 :: Mt)) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> W))) [target_tm]⊢⁺
                ((encL (.l2 :: Mt)) {{2}}> ((1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            have hw2 : wtA1 2 (.l2 :: Mt) ≤ R := by simpa [wtA1, wtE, rk, rkAux] using hw
            rcases h3 2 (.l2 :: Mt) W hv hw2 with hh | ⟨q', M', hv', hw', hst1⟩
            · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom hst0 hh))
            · exact Or.inr ⟨q', M', hv', le_trans (wtE_le_wtA1 q' M' hv') hw',
                stepPlus_trans hst0 hst1⟩
          | l2 =>
            have hst0 : (((encL (.l2 :: Mt)) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> W))) [target_tm]⊢⁺
                ((encL (.l3 :: Mt)) {{2}}> ((1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            have hw2 : wtA1 2 (.l3 :: Mt) ≤ R := by simpa [wtA1, wtE, rk, rkAux] using hw
            rcases h3 2 (.l3 :: Mt) W hv hw2 with hh | ⟨q', M', hv', hw', hst1⟩
            · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom hst0 hh))
            · exact Or.inr ⟨q', M', hv', le_trans (wtE_le_wtA1 q' M' hv') hw',
                stepPlus_trans hst0 hst1⟩
          | l3 => nomatch hv
          | l4 => nomatch hv
      · left; right
        refine ⟨(encL (.l0 :: M)) {{3}}> ((1 : Fin 2) >> W), ?_, (by simp [step, target_tm])⟩
        simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
          Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · rcases M with _ | ⟨t0, M1⟩
        · nomatch hv
        · cases t0 with
          | l0 =>
            have hM1_valid : HeadPos M1 ∧ ValidC false true M1 := by
              rcases M1 with _ | ⟨t1, Mt2⟩
              · nomatch hv
              · cases t1 with
                | l0 => nomatch hv
                | l1 => nomatch hv
                | l2 =>
                  exact ⟨trivial, validC_weaken false false false true (.l2 :: Mt2)
                    (fun h => h) (fun _ => rfl) hv.2⟩
                | l3 => exact ⟨trivial, hv.2⟩
                | l4 => nomatch hv
            have hv_pos : 1 ≤ rk M1 := rkAux_pos false M1
            have hv_lt : rk M1 < R := by simp only [wtE] at hw; omega
            have hst0 : (((encL (.l0 :: M1)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> W))) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL M1) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk M1) hv_lt).2.2.2.2 M1 ((0 : Fin 2) >> (1 : Fin 2) >> W)
              hM1_valid.1 hM1_valid.2 (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsPlus hst0 hh))
            · rcases (ih (rk M1) hv_lt).2.2.2.1 q0 M0 W hv0 hw0 with
                hh2 | ⟨q', M', hv', hw', hst2⟩
              · exact Or.inl (Or.inr (haltsPlus_of_stepPlus_haltsFrom
                  (stepPlus_trans hst0 hst1) hh2))
              · exact Or.inr ⟨q', M', hv', le_trans hw' (by omega),
                  stepPlus_trans (stepPlus_trans hst0 hst1) hst2⟩
          | l1 => nomatch hv
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv
      · nomatch hv
      · rcases M with _ | ⟨t0, M1⟩
        · nomatch hv
        · cases t0 with
          | l0 =>
            rcases M1 with _ | ⟨t1, Mt2⟩
            · nomatch hv
            · cases t1 with
              | l0 => nomatch hv
              | l1 =>
                right
                refine ⟨0, .l0 :: .l1 :: .l1 :: Mt2, ⟨trivial, hv⟩,
                  (by simpa [wtE, rk, rkAux] using hw), ?_⟩
                simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                  Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
                execute
              | l2 =>
                right
                refine ⟨0, .l0 :: .l1 :: .l2 :: Mt2, ⟨trivial, hv.2⟩,
                  (by simpa [wtE, rk, rkAux] using hw), ?_⟩
                simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                  Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
                execute
              | l3 => nomatch hv
              | l4 => nomatch hv
          | l1 => nomatch hv
          | l2 => nomatch hv
          | l3 => nomatch hv
          | l4 => nomatch hv

    have h5 : Step5Eval R := by
      intro C
      induction C with
      | nil => intro _ hp; nomatch hp
      | cons c Ct ihC =>
        intro W hp hvc hrk
        by_cases hhp : HeadPos Ct
        · cases c with
          | l0 => nomatch hp
          | l1 =>
            have hst0 : ((((0 : Fin 2) >> encL (.l1 :: Ct)) <{{4}} W)) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL Ct) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases ihC ((0 : Fin 2) >> (1 : Fin 2) >> W) hhp hvc
              (by simpa [rk, rkAux] using hrk) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (haltsPlus_of_stepPlus_haltsPlus hst0 hh)
            · rcases h4 q0 M0 W hv0 hw0 with hh2 | ⟨q', M', hv', hw', hst2⟩
              · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom (stepPlus_trans hst0 hst1) hh2)
              · exact Or.inr ⟨q', M', hv', hw', stepPlus_trans (stepPlus_trans hst0 hst1) hst2⟩
          | l2 =>
            have hv0_pos : 1 ≤ rk Ct := rkAux_pos false Ct
            have h2v0 : 2 * rk Ct + 1 ≤ R := by simpa [rk, rkAux] using hrk
            have hv0_lt : rk Ct < R := by omega
            have hCt_vc : ValidC false true Ct :=
              validC_weaken false false false true Ct (fun h => h) (fun _ => rfl) hvc
            have hst0 : ((((0 : Fin 2) >> encL (.l2 :: Ct)) <{{4}} W)) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL Ct) <{{4}}
                  ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk Ct) hv0_lt).2.2.2.2 Ct
              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W)
              hhp hCt_vc (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (haltsPlus_of_stepPlus_haltsPlus hst0 hh)
            · have hw0_a1 : wtA1 q0 M0 ≤ R :=
                le_trans (wtA1_le_two_wtE q0 M0 hv0) (by omega)
              rcases h3 q0 M0 ((0 : Fin 2) >> (1 : Fin 2) >> W) hv0 hw0_a1 with
                hh1 | ⟨q1, M1, hv1, hw1, hst2⟩
              · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom (stepPlus_trans hst0 hst1) hh1)
              · rcases h4 q1 M1 W hv1 (le_trans (wtE_le_wtA1 q1 M1 hv1) hw1) with
                  hh2 | ⟨q2, M2, hv2, hw2, hst3⟩
                · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom
                    (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hh2)
                · exact Or.inr ⟨q2, M2, hv2, hw2,
                    stepPlus_trans (stepPlus_trans hst0 hst1) (stepPlus_trans hst2 hst3)⟩
          | l3 =>
            have hv0_pos : 1 ≤ rk Ct := rkAux_pos false Ct
            have h4v0 : 4 * rk Ct + 3 ≤ R := by simpa [rk, rkAux] using hrk
            have hv0_lt : rk Ct < R := by omega
            have hCt_vc : ValidC false true Ct :=
              validC_weaken false false false true Ct (fun h => h) (fun _ => rfl) hvc
            have hst0 : ((((0 : Fin 2) >> encL (.l3 :: Ct)) <{{4}} W)) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL Ct) <{{4}}
                  ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk Ct) hv0_lt).2.2.2.2 Ct
              ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W)
              hhp hCt_vc (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (haltsPlus_of_stepPlus_haltsPlus hst0 hh)
            · have hw0_a1 : wtA1 q0 M0 ≤ R :=
                le_trans (wtA1_le_two_wtE q0 M0 hv0) (by omega)
              rcases h3 q0 M0 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) hv0 hw0_a1 with
                hh1 | ⟨q1, M1, hv1, hw1, hst2⟩
              · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom (stepPlus_trans hst0 hst1) hh1)
              · rcases h3 q1 M1 ((0 : Fin 2) >> (1 : Fin 2) >> W) hv1 hw1 with
                  hh2 | ⟨q2, M2, hv2, hw2, hst3⟩
                · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom
                    (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hh2)
                · rcases h4 q2 M2 W hv2 (le_trans (wtE_le_wtA1 q2 M2 hv2) hw2) with
                    hh3 | ⟨q3, M3, hv3, hw3, hst4⟩
                  · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom
                      (stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hst3) hh3)
                  · exact Or.inr ⟨q3, M3, hv3, hw3,
                      stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2)
                        (stepPlus_trans hst3 hst4)⟩
          | l4 =>
            have hv0_pos : 1 ≤ rk Ct := rkAux_pos false Ct
            have h8v0 : 8 * rk Ct + 7 ≤ R := by simpa [rk, rkAux] using hrk
            have hv0_lt : rk Ct < R := by omega
            have hCt_vc : ValidC false true Ct :=
              validC_weaken false false false true Ct (fun h => h) (fun _ => rfl) hvc
            have hst0 : ((((0 : Fin 2) >> encL (.l4 :: Ct)) <{{4}} W)) [target_tm]⊢⁺
                (((0 : Fin 2) >> encL Ct) <{{4}}
                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    (0 : Fin 2) >> (1 : Fin 2) >> W)) := by
              simp only [encL, lWord, ListBlank.append, Turing.ListBlank.head_cons,
                Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
              execute
            rcases (ih (rk Ct) hv0_lt).2.2.2.2 Ct
              ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                (0 : Fin 2) >> (1 : Fin 2) >> W)
              hhp hCt_vc (le_refl _) with hh | ⟨q0, M0, hv0, hw0, hst1⟩
            · exact Or.inl (haltsPlus_of_stepPlus_haltsPlus hst0 hh)
            · have hw0_a1 : wtA1 q0 M0 ≤ R :=
                le_trans (wtA1_le_two_wtE q0 M0 hv0) (by omega)
              rcases h3 q0 M0
                ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) hv0 hw0_a1 with
                hh1 | ⟨q1, M1, hv1, hw1, hst2⟩
              · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom (stepPlus_trans hst0 hst1) hh1)
              · rcases h3 q1 M1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> W) hv1 hw1 with
                  hh2 | ⟨q2, M2, hv2, hw2, hst3⟩
                · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom
                    (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hh2)
                · rcases h3 q2 M2 ((0 : Fin 2) >> (1 : Fin 2) >> W) hv2 hw2 with
                    hh3 | ⟨q3, M3, hv3, hw3, hst4⟩
                  · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom
                      (stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2) hst3) hh3)
                  · rcases h4 q3 M3 W hv3 (le_trans (wtE_le_wtA1 q3 M3 hv3) hw3) with
                      hh4 | ⟨q4, M4, hv4, hw4, hst5⟩
                    · exact Or.inl (haltsPlus_of_stepPlus_haltsFrom
                        (stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2)
                          (stepPlus_trans hst3 hst4)) hh4)
                    · exact Or.inr ⟨q4, M4, hv4, hw4,
                        stepPlus_trans (stepPlus_trans (stepPlus_trans hst0 hst1) hst2)
                          (stepPlus_trans (stepPlus_trans hst3 hst4) hst5)⟩
        · rcases eval_base_not_headPos c Ct W hp hvc hhp with ⟨M', hv', hw', hst'⟩
          exact Or.inr ⟨5, M', hv', le_trans hw' hrk, hst'⟩

    exact ⟨h1, h2, h3, h4, h5⟩

theorem bounce_default (q : Fin 6) (C : List LTok5) (hv : ValidAny8 q C) :
    ∃ C_next, HeadPos C_next ∧ ValidC false true C_next ∧
      ((((encL C) {{q}}> (default : zB))) [target_tm]⊢⁺ evalCfg (.mE0, C_next, [])) := by
  rcases fin6_eq q with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases C with _ | ⟨tok, Ct⟩
    · refine ⟨[.l2], trivial, trivial, ?_⟩
      simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
        Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]
      execute
    · cases tok with
      | l0 =>
        refine ⟨.l2 :: Ct, trivial,
          validC_weaken true false false false Ct (fun _ => rfl) (fun h => h) hv.2, ?_⟩
        simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute
      | l1 =>
        refine ⟨.l3 :: Ct, trivial, hv.2, ?_⟩
        simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv
  · rcases C with _ | ⟨tok, Ct⟩
    · nomatch hv
    · cases tok with
      | l0 => nomatch hv
      | l1 =>
        refine ⟨.l2 :: Ct, trivial, hv.2, ?_⟩
        simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute
      | l2 =>
        refine ⟨.l3 :: Ct, trivial, hv.2, ?_⟩
        simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute
      | l3 => nomatch hv
      | l4 => nomatch hv
  · rcases C with _ | ⟨tok, Ct⟩
    · nomatch hv
    · cases tok with
      | l0 => nomatch hv
      | l1 => nomatch hv
      | l2 =>
        refine ⟨.l2 :: Ct, trivial, hv.2, ?_⟩
        simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute
      | l3 =>
        refine ⟨.l3 :: Ct, trivial, hv.2, ?_⟩
        simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
          Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
          zero_cons_default, default_head, default_tail]
        execute
      | l4 => nomatch hv
  · rcases C with _ | ⟨t0, M1⟩
    · nomatch hv
    · cases t0 with
      | l0 =>
        rcases M1 with _ | ⟨t1, Ct2⟩
        · nomatch hv
        · cases t1 with
          | l0 => nomatch hv
          | l1 => nomatch hv
          | l2 =>
            refine ⟨.l2 :: Ct2, trivial, hv.2, ?_⟩
            simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
              Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
              zero_cons_default, default_head, default_tail]
            execute
          | l3 =>
            refine ⟨.l3 :: Ct2, trivial, hv.2, ?_⟩
            simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
              Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
              zero_cons_default, default_head, default_tail]
            execute
          | l4 => nomatch hv
      | l1 => nomatch hv
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv
  · nomatch hv
  · rcases C with _ | ⟨t0, M1⟩
    · nomatch hv
    · cases t0 with
      | l0 =>
        rcases M1 with _ | ⟨t1, Ct2⟩
        · nomatch hv
        · cases t1 with
          | l0 => nomatch hv
          | l1 =>
            refine ⟨.l3 :: .l1 :: Ct2, trivial, hv, ?_⟩
            simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
              Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
              zero_cons_default, default_head, default_tail]
            execute
          | l2 =>
            refine ⟨.l3 :: .l2 :: Ct2, trivial, hv.2, ?_⟩
            simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
              Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
              zero_cons_default, default_head, default_tail]
            execute
          | l3 => nomatch hv
          | l4 => nomatch hv
      | l1 => nomatch hv
      | l2 => nomatch hv
      | l3 => nomatch hv
      | l4 => nomatch hv

/-- Full right-stack sweep inducting structurally over `R : List RTok2`. -/
theorem peel_rtoks_bounce (R : List RTok2) (q : Fin 6) (C : List LTok5)
    (hv : ValidAny8 q C) :
    (step target_tm ((encL C) {{q}}> (encR R))).isNone ∨
      ∃ cfg', ((((encL C) {{q}}> (encR R))) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨
          (step target_tm cfg').isNone) := by
  induction R generalizing q C with
  | nil =>
    rcases bounce_default q C hv with ⟨C_next, hhp, hvc, hst⟩
    exact Or.inr ⟨evalCfg (.mE0, C_next, []), hst,
      Or.inl ⟨(.mE0, C_next, []), ⟨hhp, hvc⟩, rfl⟩⟩
  | cons rt Rt ihR =>
    cases rt with
    | r0 =>
      rcases (bundle_all (wtA1 q C)).2.2.1 q C (encR Rt) hv (le_refl _) with
        hh | ⟨q', C', hv', _, hst1⟩
      · rcases hh with hnone | ⟨ch, hsth, hnone⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨ch, hsth, Or.inr hnone⟩
      · rcases ihR q' C' hv' with hnone2 | ⟨cfg', hst2, hend⟩
        · exact Or.inr ⟨(encL C') {{q'}}> (encR Rt), hst1, Or.inr hnone2⟩
        · exact Or.inr ⟨cfg', stepPlus_trans hst1 hst2, hend⟩
    | r1 =>
      rcases (bundle_all (wtE q C)).2.2.2.1 q C (encR Rt) hv (le_refl _) with
        hh | ⟨q', C', hv', _, hst1⟩
      · rcases hh with hnone | ⟨ch, hsth, hnone⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨ch, hsth, Or.inr hnone⟩
      · rcases ihR q' C' hv' with hnone2 | ⟨cfg', hst2, hend⟩
        · exact Or.inr ⟨(encL C') {{q'}}> (encR Rt), hst1, Or.inr hnone2⟩
        · exact Or.inr ⟨cfg', stepPlus_trans hst1 hst2, hend⟩

@[simp]
def s₀ : SegState := (.mE0, [.l2], [])

theorem valid_s₀ : ValidSeg s₀ := ⟨trivial, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
      ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default,
    default_head, default_tail]
  execute

theorem segmented_step_sound (m : SegMode) (C : List LTok5) (R : List RTok2)
    (hv : ValidSeg (m, C, R)) :
    ∃ cfg', ((evalCfg (m, C, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨
        (step target_tm cfg').isNone) := by
  cases m with
  | mE0 =>
    rcases hv with ⟨hhp, hvc⟩
    rcases C with _ | ⟨c, Ct⟩
    · nomatch hhp
    · by_cases hhp_t : HeadPos Ct
      · cases c with
        | l0 => nomatch hhp
        | l1 =>
          refine ⟨evalCfg (.mE0, Ct, .r1 :: R), ?_,
            Or.inl ⟨(.mE0, Ct, .r1 :: R), ⟨hhp_t, hvc⟩, rfl⟩⟩
          simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        | l2 =>
          refine ⟨evalCfg (.mE0, Ct, .r0 :: .r1 :: R), ?_,
            Or.inl ⟨(.mE0, Ct, .r0 :: .r1 :: R),
              ⟨hhp_t, validC_weaken false false false true Ct (fun h => h) (fun _ => rfl) hvc⟩, rfl⟩⟩
          simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        | l3 =>
          refine ⟨evalCfg (.mE0, Ct, .r0 :: .r0 :: .r1 :: R), ?_,
            Or.inl ⟨(.mE0, Ct, .r0 :: .r0 :: .r1 :: R),
              ⟨hhp_t, validC_weaken false false false true Ct (fun h => h) (fun _ => rfl) hvc⟩, rfl⟩⟩
          simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
        | l4 =>
          refine ⟨evalCfg (.mE0, Ct, .r0 :: .r0 :: .r0 :: .r1 :: R), ?_,
            Or.inl ⟨(.mE0, Ct, .r0 :: .r0 :: .r0 :: .r1 :: R),
              ⟨hhp_t, validC_weaken false false false true Ct (fun h => h) (fun _ => rfl) hvc⟩, rfl⟩⟩
          simp only [evalCfg, encR, encR_on, encL, lWord, ListBlank.append,
            Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
            zero_cons_default, default_head, default_tail]
          execute
      · rcases eval_base_not_headPos c Ct (encR R) hhp hvc hhp_t with
          ⟨M', hv', _, hst'⟩
        exact ⟨evalCfg (.mF, M', R), hst',
          Or.inl ⟨(.mF, M', R), hv', rfl⟩⟩
  | mF =>
    rcases peel_rtoks_bounce R 5 C hv with hnone | ⟨cfg', hst, hend⟩
    · exfalso
      revert hnone
      rcases R with _ | ⟨_ | _, _⟩ <;> simp [encR, encR_on, step, target_tm, Turing.ListBlank.head_cons, default_head]
    · exact ⟨cfg', hst, hend⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨
        (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hv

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
    ⟨[.mE0, .mF], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC
