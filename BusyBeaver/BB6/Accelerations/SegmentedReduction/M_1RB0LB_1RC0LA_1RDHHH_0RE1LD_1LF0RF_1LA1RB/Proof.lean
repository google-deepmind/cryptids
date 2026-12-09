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
import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_1RC0LA_1RDHHH_0RE1LD_1LF0RF_1LA1RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => none
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

/-- Four head modes of Holdout `#21` (`1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`). -/
inductive SegMode where
  | mAL
  | mBR
  | mDR11
  | mDL
deriving DecidableEq, Repr

/-- Left half-tape bounded-zero token (`l0 ↦ [1]`, `l1 ↦ [0, 1]`, `l2 ↦ [0, 0, 1]`). -/
inductive LTok where
  | l0
  | l1
  | l2
deriving DecidableEq, Repr

@[simp]
def lWord : LTok → List (Fin 2)
  | .l0 => [1]
  | .l1 => [0, 1]
  | .l2 => [0, 0, 1]

@[simp]
def encLeft : List LTok → zB
  | [] => default
  | w :: L => lWord w +> encLeft L

/-- Right half-tape parameterized zero-run word `0^z ++ [1]`. -/
@[simp]
def rWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: rWord z

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | z :: R => rWord z +> encRight R

abbrev SegState := SegMode × List LTok × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- No two adjacent nonzero zero-run lengths. -/
def NoAdj : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (a = 0 ∨ b = 0) ∧ NoAdj (b :: t)

/-- `NoAdj`, except that a leading run of length exactly `1` may precede a nonzero run. -/
def RBase : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (a = 0 ∨ b = 0 ∨ a = 1) ∧ NoAdj (b :: t)

/-- Right half-tape invariant: `RBase` on the run list closed by a sentinel `1`
    (so the last finite run is `0` unless the list is a singleton `[1]`). -/
def RV (R : List ℕ) : Prop := RBase (R ++ [1])

/-- Mode-dependent side conditions linking the left top tokens and the right runs. -/
def ModeOK : SegMode → List LTok → List ℕ → Prop
  | .mAL, L, R =>
    (∀ Lt, L = .l0 :: .l0 :: Lt → (R ++ [1]).getD 1 0 = 0) ∧
    (∀ Lt, L = .l1 :: Lt → (R ++ [1]).getD 0 0 = 0 → (R ++ [1]).getD 2 0 = 0)
  | .mBR, L, R =>
    ∀ Lt, L = .l0 :: .l0 :: Lt → (R ++ [1]).getD 0 0 = 0 → (R ++ [1]).getD 2 0 = 0
  | .mDR11, _, _ => True
  | .mDL, _, R => ∃ Rt, R = 0 :: 0 :: 0 :: Rt

def ValidSeg (s : SegState) : Prop := RV s.2.2 ∧ ModeOK s.1 s.2.1 s.2.2

@[simp] theorem noAdj_single (a : ℕ) : NoAdj [a] := trivial

theorem noAdj_tail {a : ℕ} {t : List ℕ} (h : NoAdj (a :: t)) : NoAdj t := by
  cases t with
  | nil => simp [NoAdj]
  | cons b t => obtain ⟨-, h2⟩ := h; exact h2

theorem rbase_tail {a : ℕ} {t : List ℕ} (h : RBase (a :: t)) : NoAdj t := by
  cases t with
  | nil => simp [NoAdj]
  | cons b t => obtain ⟨-, h2⟩ := h; exact h2

theorem noAdj_zero {t : List ℕ} (h : NoAdj t) : NoAdj (0 :: t) := by
  cases t with
  | nil => simp [NoAdj]
  | cons b t => exact And.intro (Or.inl rfl) h

theorem rbase_zero {t : List ℕ} (h : NoAdj t) : RBase (0 :: t) := by
  cases t with
  | nil => simp [RBase]
  | cons b t => exact And.intro (Or.inl rfl) h

theorem rbase_of_noAdj {t : List ℕ} (h : NoAdj t) : RBase t := by
  rcases t with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [RBase]
  · simp [RBase]
  · obtain ⟨h1, h2⟩ := h
    exact And.intro (by omega) h2

theorem noAdj_swap_of_succ {z w : ℕ} {u : List ℕ} (h : NoAdj ((z + 1) :: u)) :
    NoAdj (w :: u) := by
  cases u with
  | nil => simp [NoAdj]
  | cons b u =>
    obtain ⟨h1, h2⟩ := h
    exact And.intro (Or.inr (by omega)) h2

theorem noAdj_swap_of_rbase_succ2 {z w : ℕ} {u : List ℕ} (h : RBase ((z + 2) :: u)) :
    NoAdj (w :: u) := by
  cases u with
  | nil => simp [NoAdj]
  | cons b u =>
    obtain ⟨h1, h2⟩ := h
    exact And.intro (Or.inr (by omega)) h2

theorem rbase_succ_of_noAdj {z : ℕ} {u : List ℕ} (h : NoAdj (z :: u)) : RBase ((z + 1) :: u) := by
  cases u with
  | nil => simp [RBase]
  | cons b u =>
    obtain ⟨h1, h2⟩ := h
    exact And.intro (by omega) h2

@[simp]
def topL : List LTok → List (Fin 2)
  | [] => []
  | w :: _ => lWord w

@[simp]
def tailL : List LTok → List (List (Fin 2))
  | [] => []
  | _ :: L => L.map lWord

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topL s.2.1), .finWord (tailL s.2.1)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List LTok) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord p) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_rWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List LTok) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L := by
  cases L with
  | nil => simp [segsL, topL, tailL, evalSegmentedHalf, evalSegRegion, encLeft, listblank_append_nil]
  | cons w rest =>
    simp only [segsL, topL, tailL, evalSegmentedHalf, evalSegRegion, encLeft, evalSegRegion_lWord]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List LTok) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem noFactor_0001_lWord (w : LTok) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (lWord w +> t) := by
  have h1 : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) t ht 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  have h01 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h1 1
      (by decide) (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h001 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h01 2
      (by decide) (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
        decide)
  cases w with
  | l0 => exact h1
  | l1 => exact h01
  | l2 => exact h001

theorem noFactor_enc : ∀ L : List LTok, WordRunStack.NoFactor [0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | w :: L => noFactor_0001_lWord w (encLeft L) (noFactor_enc L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_enc L)

/-- Forbidden right factor `1010`: a run of length exactly `1` followed by a nonzero run. -/
abbrev patR : List (Fin 2) := [1, 0, 1, 0]

theorem noFactor_one_encRight : ∀ R : List ℕ, NoAdj (R ++ [1]) →
    WordRunStack.NoFactor patR (encRight R) →
    WordRunStack.NoFactor patR ((1 : Fin 2) >> encRight R)
  | [], _, h =>
    WordRunStack.noFactor_cons_of_nth_ne patR (1 : Fin 2) _ h 2 (by decide) (by
      show ((1 : Fin 2) >> (default : zB)).nth 2 ≠ _
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_default]; decide)
  | 0 :: R, _, h =>
    WordRunStack.noFactor_cons_of_nth_ne patR (1 : Fin 2) _ h 1 (by decide) (by
      show ((1 : Fin 2) >> (1 : Fin 2) >> encRight R).nth 1 ≠ _
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | [1], hN, _ => by
    obtain ⟨h1, -⟩ := hN
    omega
  | 1 :: 0 :: R, _, h =>
    WordRunStack.noFactor_cons_of_nth_ne patR (1 : Fin 2) _ h 3 (by decide) (by
      show ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R).nth 3 ≠ _
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_zero]; decide)
  | 1 :: (w + 1) :: R, hN, _ => by
    obtain ⟨h1, -⟩ := hN
    omega
  | (w + 2) :: R, _, h =>
    WordRunStack.noFactor_cons_of_nth_ne patR (1 : Fin 2) _ h 2 (by decide) (by
      show ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (rWord w +> encRight R)).nth 2 ≠ _
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
      decide)

theorem noFactor_rWord (z : ℕ) (t : zB) (h1 : WordRunStack.NoFactor patR ((1 : Fin 2) >> t)) :
    WordRunStack.NoFactor patR (rWord z +> t) := by
  induction z with
  | zero => exact h1
  | succ z ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne patR (0 : Fin 2) (rWord z +> t) ih 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_encRight : ∀ R : List ℕ, NoAdj (R ++ [1]) →
    WordRunStack.NoFactor patR (encRight R)
  | [], _ => WordRunStack.noFactor_default patR 0 (by decide) (by decide)
  | z :: R, h =>
    have hN : NoAdj (R ++ [1]) := noAdj_tail (a := z) (t := R ++ [1]) h
    noFactor_rWord z _ (noFactor_one_encRight R hN (noFactor_encRight R hN))

theorem noFactor_encRight_rv : ∀ R : List ℕ, RV R → WordRunStack.NoFactor patR (encRight R)
  | [], _ => WordRunStack.noFactor_default patR 0 (by decide) (by decide)
  | z :: R, h =>
    have hN : NoAdj (R ++ [1]) := rbase_tail (a := z) (t := R ++ [1]) h
    noFactor_rWord z _ (noFactor_one_encRight R hN (noFactor_encRight R hN))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR patR
    (fun ⟨_, _, R⟩ hv => by
      obtain ⟨hR, -⟩ := hv
      rw [evalSegmentedHalf_segsR]; exact noFactor_encRight_rv R hR)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List LTok → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mDR11, L, R => (applyView (.id [1, 1]) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mDL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id []) (encRight R))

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
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDR11 =>
    refine ⟨3, .id [1, 1], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: R => (z + 1) :: R

@[simp]
theorem cons_zero_encRight (R : List ℕ) :
    (0 : Fin 2) >> encRight R = encRight (push0R R) := by
  cases R with
  | nil => simp [push0R, encRight, zero_cons_default]
  | cons z R => rfl

theorem rv_push0R {R : List ℕ} (h : NoAdj (R ++ [1])) : RV (push0R R) := by
  cases R with
  | nil => simp [RV, RBase, push0R]
  | cons z R =>
    simp only [RV, push0R, List.cons_append] at h ⊢
    exact rbase_succ_of_noAdj h

theorem v_AL_nil (R : List ℕ) (h : ValidSeg (.mAL, [], R)) : ValidSeg (.mBR, [.l0], R) := by
  obtain ⟨hR, -⟩ := h
  exact And.intro hR (by simp [ModeOK])

theorem v_AL_0_0 (Ltt : List LTok) (R : List ℕ) (h : ValidSeg (.mAL, .l0 :: .l0 :: Ltt, R)) :
    ValidSeg (.mAL, Ltt, push0R (push0R R)) := by
  obtain ⟨hR, hM⟩ := h
  simp only [ModeOK] at hM
  have h1 := hM.1 Ltt rfl
  rcases R with _ | ⟨z, _ | ⟨b, R⟩⟩
  · exact And.intro (by simp [RV, RBase]) (by simp [ModeOK])
  · simp at h1
  · simp at h1
    subst h1
    obtain ⟨-, hN⟩ := hR
    exact And.intro (And.intro (Or.inr (Or.inl rfl)) hN) (by simp [ModeOK])

theorem v_AL_1 (Lt : List LTok) (R : List ℕ) (h : ValidSeg (.mAL, .l1 :: Lt, R)) :
    ValidSeg (.mBR, .l0 :: .l0 :: Lt, R) := by
  obtain ⟨hR, hM⟩ := h
  simp only [ModeOK] at hM
  refine And.intro hR ?_
  simp only [ModeOK]
  intro Lt' _
  exact hM.2 Lt rfl

theorem v_AL_2 (Lt : List LTok) (R : List ℕ) (h : ValidSeg (.mAL, .l2 :: Lt, R)) :
    ValidSeg (.mBR, .l0 :: .l1 :: Lt, R) := by
  obtain ⟨hR, -⟩ := h
  exact And.intro hR (by simp [ModeOK])

theorem v_toDR (m : SegMode) (L L' : List LTok) (R : List ℕ) (h : ValidSeg (m, L, R)) :
    ValidSeg (.mDR11, L', R) := by
  obtain ⟨hR, -⟩ := h
  exact And.intro hR trivial

theorem v_BR_nil (L : List LTok) : ValidSeg (.mDR11, L, []) :=
  And.intro (by simp [RV, RBase]) trivial

theorem v_BR_zero (L : List LTok) (Rt : List ℕ) (h : ValidSeg (.mBR, L, 0 :: Rt)) :
    ValidSeg (.mAL, L, push0R Rt) := by
  obtain ⟨hR, hM⟩ := h
  have hN : NoAdj (Rt ++ [1]) := rbase_tail (a := 0) (t := Rt ++ [1]) hR
  refine And.intro (rv_push0R hN) ?_
  simp only [ModeOK] at hM ⊢
  refine And.intro (fun Lt hL => ?_) (fun Lt hL h0 => ?_)
  · have h2 := hM Lt hL (by simp)
    rcases Rt with _ | ⟨z, Rt⟩
    · simp
    · simpa using h2
  · rcases Rt with _ | ⟨z, Rt⟩ <;> simp at h0

theorem v_BR_succ2 (L : List LTok) (z : ℕ) (Rt : List ℕ) (h : ValidSeg (.mBR, L, (z + 2) :: Rt)) :
    ValidSeg (.mDR11, L, z :: Rt) := by
  simp only [ValidSeg, RV, List.cons_append] at h ⊢
  obtain ⟨hR, -⟩ := h
  exact And.intro (rbase_of_noAdj (noAdj_swap_of_rbase_succ2 (w := z) hR)) trivial

theorem v_DR_nil (L : List LTok) : ValidSeg (.mAL, .l0 :: .l0 :: L, [0, 0]) :=
  And.intro (by simp only [RV, List.cons_append, List.nil_append]; exact rbase_zero (noAdj_zero (noAdj_single 1)))
    (by simp [ModeOK])

theorem v_DR_zero (L : List LTok) (Rt : List ℕ) (h : ValidSeg (.mDR11, L, 0 :: Rt)) :
    ValidSeg (.mDL, L, 0 :: 0 :: 0 :: Rt) := by
  simp only [ValidSeg, RV, List.cons_append] at h ⊢
  obtain ⟨hR, -⟩ := h
  exact And.intro (rbase_zero (noAdj_zero (noAdj_zero (rbase_tail hR)))) (Exists.intro Rt rfl)

theorem v_DR_one_nil (L : List LTok) : ValidSeg (.mAL, .l2 :: .l0 :: L, [0]) :=
  And.intro (by simp only [RV, List.cons_append, List.nil_append]; exact rbase_zero (noAdj_single 1))
    (by simp [ModeOK])

theorem v_DR_one_zero (L : List LTok) (Rtt : List ℕ) (h : ValidSeg (.mDR11, L, 1 :: 0 :: Rtt)) :
    ValidSeg (.mBR, .l0 :: .l2 :: .l0 :: L, Rtt) := by
  simp only [ValidSeg, RV, List.cons_append] at h ⊢
  obtain ⟨hR, -⟩ := h
  exact And.intro (rbase_of_noAdj (noAdj_tail (rbase_tail hR))) (by simp [ModeOK])

theorem v_DR_one_succ (L : List LTok) (z : ℕ) (Rtt : List ℕ)
    (h : ValidSeg (.mDR11, L, 1 :: (z + 1) :: Rtt)) :
    ValidSeg (.mAL, .l2 :: .l0 :: L, 0 :: z :: Rtt) := by
  simp only [ValidSeg, RV, List.cons_append] at h ⊢
  obtain ⟨hR, -⟩ := h
  exact And.intro (rbase_zero (noAdj_swap_of_succ (w := z) (rbase_tail hR))) (by simp [ModeOK])

theorem v_DR_succ2 (L : List LTok) (z : ℕ) (Rt : List ℕ) (h : ValidSeg (.mDR11, L, (z + 2) :: Rt)) :
    ValidSeg (.mAL, .l0 :: .l0 :: L, 0 :: 0 :: z :: Rt) := by
  simp only [ValidSeg, RV, List.cons_append] at h ⊢
  obtain ⟨hR, -⟩ := h
  exact And.intro (rbase_zero (noAdj_zero (noAdj_swap_of_rbase_succ2 (w := z) hR)))
    (by simp [ModeOK])

theorem v_DL_noAdj (L : List LTok) (Rt : List ℕ) (h : ValidSeg (.mDL, L, 0 :: 0 :: 0 :: Rt)) :
    NoAdj (Rt ++ [1]) := by
  simp only [ValidSeg, RV, List.cons_append] at h
  obtain ⟨hR, -⟩ := h
  exact noAdj_tail (noAdj_tail (rbase_tail hR))

def s₀ : SegState := (.mBR, [.l0], [])

theorem v_s₀ : ValidSeg s₀ :=
  And.intro (by simp [s₀, RV, RBase]) (by simp [s₀, ModeOK])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, encLeft, encRight,
    lWord, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAL_nil (R : List ℕ) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mBR [.l0] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_nil (R : List ℕ) :
    (evalSegCfg .mAL [.l0] R) [target_tm]⊢⁺ evalSegCfg .mDR11 [] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_0 (Ltt : List LTok) (R : List ℕ) :
    (evalSegCfg .mAL (.l0 :: .l0 :: Ltt) R) [target_tm]⊢⁺ evalSegCfg .mAL Ltt (push0R (push0R R)) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ← cons_zero_encRight, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_1 (Ltt : List LTok) (R : List ℕ) :
    (evalSegCfg .mAL (.l0 :: .l1 :: Ltt) R) [target_tm]⊢⁺ evalSegCfg .mDR11 (.l0 :: Ltt) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_0_2 (Ltt : List LTok) (R : List ℕ) :
    (evalSegCfg .mAL (.l0 :: .l2 :: Ltt) R) [target_tm]⊢⁺ evalSegCfg .mDR11 (.l1 :: Ltt) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_1 (Lt : List LTok) (R : List ℕ) :
    (evalSegCfg .mAL (.l1 :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l0 :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_2 (Lt : List LTok) (R : List ℕ) :
    (evalSegCfg .mAL (.l2 :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l1 :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil (L : List LTok) :
    (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mDR11 L [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_zero (L : List LTok) (Rt : List ℕ) :
    (evalSegCfg .mBR L (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL L (push0R Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ← cons_zero_encRight, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_one_halt (L : List LTok) (Rt : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mBR L (1 :: Rt)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  refine ⟨((1 : Fin 2) >> encLeft L) {{2}}> ((1 : Fin 2) >> encRight Rt), ?_, ?_⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  · simp [step, target_tm, Turing.ListBlank.head_cons]

theorem step_mBR_succ2 (L : List LTok) (z : ℕ) (Rt : List ℕ) :
    (evalSegCfg .mBR L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR11 L (z :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR11_nil (L : List LTok) :
    (evalSegCfg .mDR11 L []) [target_tm]⊢⁺ evalSegCfg .mAL (.l0 :: .l0 :: L) [0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR11_zero (L : List LTok) (Rt : List ℕ) :
    (evalSegCfg .mDR11 L (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL L (0 :: 0 :: 0 :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR11_one_nil (L : List LTok) :
    (evalSegCfg .mDR11 L [1]) [target_tm]⊢⁺ evalSegCfg .mAL (.l2 :: .l0 :: L) [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR11_one_zero (L : List LTok) (Rtt : List ℕ) :
    (evalSegCfg .mDR11 L (1 :: 0 :: Rtt)) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l2 :: .l0 :: L) Rtt := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR11_one_succ (L : List LTok) (z : ℕ) (Rtt : List ℕ) :
    (evalSegCfg .mDR11 L (1 :: (z + 1) :: Rtt)) [target_tm]⊢⁺ evalSegCfg .mAL (.l2 :: .l0 :: L) (0 :: z :: Rtt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR11_succ2 (L : List LTok) (z : ℕ) (Rt : List ℕ) :
    (evalSegCfg .mDR11 L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL (.l0 :: .l0 :: L) (0 :: 0 :: z :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_nil (R : List ℕ) :
    (evalSegCfg .mDL [] (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [.l0] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_0 (Lt : List LTok) (R : List ℕ) :
    (evalSegCfg .mDL (.l0 :: Lt) (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mDL Lt (0 :: 0 :: 0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_1 (Lt : List LTok) (R : List ℕ) :
    (evalSegCfg .mDL (.l1 :: Lt) (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l2 :: Lt) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_2 (Lt : List LTok) (R : List ℕ) :
    (evalSegCfg .mDL (.l2 :: Lt) (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mDR11 (.l2 :: Lt) (push0R R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, rWord,
    ← cons_zero_encRight, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem stepOut_trans {c1 c2 : Cfg (Fin 2) (Fin 6)}
    (h1 : c1 [target_tm]⊢⁺ c2)
    (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases h2 with ⟨cfg', h2p, hend⟩
  exact ⟨cfg', stepPlus_trans h1 h2p, hend⟩

theorem step_mDL_drain (L : List LTok) (Rt : List ℕ) (hN : NoAdj (Rt ++ [1])) :
    ∃ cfg', ((evalCfg (.mDL, L, 0 :: 0 :: 0 :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction L generalizing Rt with
  | nil =>
    exact ⟨evalCfg (.mBR, [.l0], 0 :: Rt), step_mDL_nil Rt,
      Or.inl ⟨(.mBR, [.l0], 0 :: Rt), And.intro (rbase_zero hN) (by simp [ModeOK]), rfl⟩⟩
  | cons w Lt ih =>
    cases w with
    | l0 => exact stepOut_trans (step_mDL_0 Lt Rt) (ih (0 :: Rt) (noAdj_zero hN))
    | l1 =>
      exact ⟨evalCfg (.mBR, .l0 :: .l2 :: Lt, 0 :: Rt), step_mDL_1 Lt Rt,
        Or.inl ⟨(.mBR, .l0 :: .l2 :: Lt, 0 :: Rt),
          And.intro (rbase_zero hN) (by simp [ModeOK]), rfl⟩⟩
    | l2 =>
      exact ⟨evalCfg (.mDR11, .l2 :: Lt, push0R Rt), step_mDL_2 Lt Rt,
        Or.inl ⟨(.mDR11, .l2 :: Lt, push0R Rt), And.intro (rv_push0R hN) trivial, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List LTok) (R : List ℕ) (hvalid : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mAL =>
    rcases L with _ | ⟨_ | _ | _, Lt⟩
    · exact ⟨evalCfg (.mBR, [.l0], R), step_mAL_nil R, Or.inl ⟨(.mBR, [.l0], R), v_AL_nil R hvalid, rfl⟩⟩
    · rcases Lt with _ | ⟨_ | _ | _, Ltt⟩
      · exact ⟨evalCfg (.mDR11, [], R), step_mAL_0_nil R,
          Or.inl ⟨(.mDR11, [], R), v_toDR _ _ _ R hvalid, rfl⟩⟩
      · exact ⟨evalCfg (.mAL, Ltt, push0R (push0R R)), step_mAL_0_0 Ltt R,
          Or.inl ⟨(.mAL, Ltt, push0R (push0R R)), v_AL_0_0 Ltt R hvalid, rfl⟩⟩
      · exact ⟨evalCfg (.mDR11, .l0 :: Ltt, R), step_mAL_0_1 Ltt R,
          Or.inl ⟨(.mDR11, .l0 :: Ltt, R), v_toDR _ _ _ R hvalid, rfl⟩⟩
      · exact ⟨evalCfg (.mDR11, .l1 :: Ltt, R), step_mAL_0_2 Ltt R,
          Or.inl ⟨(.mDR11, .l1 :: Ltt, R), v_toDR _ _ _ R hvalid, rfl⟩⟩
    · exact ⟨evalCfg (.mBR, .l0 :: .l0 :: Lt, R), step_mAL_1 Lt R,
        Or.inl ⟨(.mBR, .l0 :: .l0 :: Lt, R), v_AL_1 Lt R hvalid, rfl⟩⟩
    · exact ⟨evalCfg (.mBR, .l0 :: .l1 :: Lt, R), step_mAL_2 Lt R,
        Or.inl ⟨(.mBR, .l0 :: .l1 :: Lt, R), v_AL_2 Lt R hvalid, rfl⟩⟩
  | mBR =>
    rcases R with _ | ⟨_ | _ | z, Rt⟩
    · exact ⟨evalCfg (.mDR11, L, []), step_mBR_nil L, Or.inl ⟨(.mDR11, L, []), v_BR_nil L, rfl⟩⟩
    · exact ⟨evalCfg (.mAL, L, push0R Rt), step_mBR_zero L Rt,
        Or.inl ⟨(.mAL, L, push0R Rt), v_BR_zero L Rt hvalid, rfl⟩⟩
    · rcases step_mBR_one_halt L Rt with ⟨cfg_h, hp, hh⟩
      exact ⟨cfg_h, hp, Or.inr hh⟩
    · exact ⟨evalCfg (.mDR11, L, z :: Rt), step_mBR_succ2 L z Rt,
        Or.inl ⟨(.mDR11, L, z :: Rt), v_BR_succ2 L z Rt hvalid, rfl⟩⟩
  | mDR11 =>
    rcases R with _ | ⟨_ | _ | z, Rt⟩
    · exact ⟨evalCfg (.mAL, .l0 :: .l0 :: L, [0, 0]), step_mDR11_nil L,
        Or.inl ⟨(.mAL, .l0 :: .l0 :: L, [0, 0]), v_DR_nil L, rfl⟩⟩
    · exact ⟨evalCfg (.mDL, L, 0 :: 0 :: 0 :: Rt), step_mDR11_zero L Rt,
        Or.inl ⟨(.mDL, L, 0 :: 0 :: 0 :: Rt), v_DR_zero L Rt hvalid, rfl⟩⟩
    · rcases Rt with _ | ⟨_ | z2, Rtt⟩
      · exact ⟨evalCfg (.mAL, .l2 :: .l0 :: L, [0]), step_mDR11_one_nil L,
          Or.inl ⟨(.mAL, .l2 :: .l0 :: L, [0]), v_DR_one_nil L, rfl⟩⟩
      · exact ⟨evalCfg (.mBR, .l0 :: .l2 :: .l0 :: L, Rtt), step_mDR11_one_zero L Rtt,
          Or.inl ⟨(.mBR, .l0 :: .l2 :: .l0 :: L, Rtt), v_DR_one_zero L Rtt hvalid, rfl⟩⟩
      · exact ⟨evalCfg (.mAL, .l2 :: .l0 :: L, 0 :: z2 :: Rtt), step_mDR11_one_succ L z2 Rtt,
          Or.inl ⟨(.mAL, .l2 :: .l0 :: L, 0 :: z2 :: Rtt), v_DR_one_succ L z2 Rtt hvalid, rfl⟩⟩
    · exact ⟨evalCfg (.mAL, .l0 :: .l0 :: L, 0 :: 0 :: z :: Rt), step_mDR11_succ2 L z Rt,
        Or.inl ⟨(.mAL, .l0 :: .l0 :: L, 0 :: 0 :: z :: Rt), v_DR_succ2 L z Rt hvalid, rfl⟩⟩
  | mDL =>
    have hN0 := hvalid
    obtain ⟨-, Rt, rfl⟩ := hvalid
    exact step_mDL_drain L Rt (v_DL_noAdj L Rt hN0)

theorem segmented_system_closed (s : SegState) (hvalid : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hvalid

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
    ⟨[.mAL, .mBR, .mDR11, .mDL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, v_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LB_1RC0LA_1RDHHH_0RE1LD_1LF0RF_1LA1RB
