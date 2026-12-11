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
# Busy Beaver Machine `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` (1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC, 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC)
-- derived_from: suspects/partial/m_1rb1rf_0rc1rd_1lc1la_0le1re_1ra0rb_hhh0lc/potential_proof.lean, suspects/partial/accelerated/m_1rb1rf_0rc1rd_1lc1la_0le1re_1ra0rb_hhh0lc/has_queried_acceleration.lean (cl/1018138277), from `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` (suspects/official/m_1rb0la_1rchhh_0ld1rd_0rb0re_0rf0ld_1lf0la/has_segmented_reduction.lean)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Three right-boundary-aligned head modes of `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`. -/
inductive SegMode where
  | mBR
  | mBR0
  | mCL
deriving DecidableEq, Repr

@[simp]
def uTail : Bool → List (Fin 2)
  | false => [0]
  | true => [0, 0]

/-- Left half-tape run word `1^{d+1} ++ ([0] | [0, 0])`, forbidding `[0, 0, 0, 1]`. -/
@[simp]
def wWord : ℕ → Bool → List (Fin 2)
  | 0, b => 1 :: uTail b
  | d + 1, b => 1 :: wWord d b

@[simp]
def wPair (p : ℕ × Bool) : List (Fin 2) := wWord p.1 p.2

/-- Right half-tape parameterized zero-run word `0^z ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

@[simp]
def encLeft : List (ℕ × Bool) → zB
  | [] => default
  | p :: W => wPair p +> encLeft W

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | z :: Z => zWord z +> encRight Z

/-- Full left stack reconstructed from active upper frames `Ws` and permanent bottom accumulator `d_bot`. -/
def fullW (Ws : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) :=
  Ws ++ [(d_bot, false)]

@[simp]
theorem fullW_cons (p : ℕ × Bool) (Ws : List (ℕ × Bool)) (d_bot : ℕ) :
    fullW (p :: Ws) d_bot = p :: fullW Ws d_bot := rfl

abbrev SegState := SegMode × List (ℕ × Bool) × ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def headPos : List (ℕ × Bool) → Prop
  | [] => False
  | (0, _) :: _ => False
  | (_ + 1, _) :: _ => True

@[simp]
def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .mBR => True
  | .mBR0 => headPos (fullW s.2.1 s.2.2.1)
  | .mCL => True

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map wPair), .reg [1] s.2.2.1, .gadget [1, 0]]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem reg_gadget_eq_encLeft_bot (d_bot : ℕ) :
    (([1] : List (Fin 2)) ^ d_bot) +> ([1, 0] +> (default : zB)) = encLeft [(d_bot, false)] := by
  induction d_bot with
  | zero => rfl
  | succ d ih =>
    rw [Counter.pow_succ_list, append_assoc_blank]
    change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> ([1, 0] +> (default : zB))) =
      (1 : Fin 2) >> encLeft [(d, false)]
    rw [ih]

theorem evalSegRegion_wPair_tail (Ws : List (ℕ × Bool)) (d_bot : ℕ) :
    evalSegRegion (.finWord (Ws.map wPair)) +> encLeft [(d_bot, false)] =
      encLeft (fullW Ws d_bot) := by
  induction Ws with
  | nil => simp [evalSegRegion, fullW, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, fullW_cons]
    change (wPair p ++ evalSegRegion (.finWord (rest.map wPair))) +> encLeft [(d_bot, false)] =
      wPair p +> encLeft (fullW rest d_bot)
    rw [← ih]
    exact append_assoc_blank (wPair p) (evalSegRegion (.finWord (rest.map wPair))) _

theorem evalSegRegion_zWord (Z : List ℕ) :
    evalSegRegion (.finWord (Z.map zWord)) +> (default : zB) = encRight Z := by
  induction Z with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons z rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord z) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Z : List ℕ) :
    evalSegmentedHalf (segsL (m, Ws, d_bot, Z)) = encLeft (fullW Ws d_bot) := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, listblank_append_nil,
    reg_gadget_eq_encLeft_bot]
  exact evalSegRegion_wPair_tail Ws d_bot

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Z : List ℕ) :
    evalSegmentedHalf (segsR (m, Ws, d_bot, Z)) = encRight Z :=
  evalSegRegion_zWord Z

-- 1. Left Nowhere-Dense Proof (`NoFactor [0, 0, 0, 1]`)

theorem wWord_nth_zero (d : ℕ) (b : Bool) (t : zB) : (wWord d b +> t).nth 0 = 1 := by
  cases d <;> simp only [wWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_0001_wWord (d : ℕ) (b : Bool) (Ws : List (ℕ × Bool))
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] (encLeft Ws)) :
    WordRunStack.NoFactor [0, 0, 0, 1] (wWord d b +> encLeft Ws) := by
  induction d with
  | zero =>
    cases Ws with
    | nil =>
      cases b <;>
        (simp only [wWord, uTail, encLeft, ListBlank.append, zero_cons_default]
         exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) default ht 0
           (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
    | cons p Wss =>
      rcases p with ⟨c, b'⟩
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> encLeft ((c, b') :: Wss)) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2)
          (encLeft ((c, b') :: Wss)) ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, encLeft, wPair, wWord_nth_zero]; decide)
      cases b with
      | false =>
        simp only [wWord, uTail, ListBlank.append]
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      | true =>
        simp only [wWord, uTail, ListBlank.append]
        have h00 : WordRunStack.NoFactor [0, 0, 0, 1]
            ((0 : Fin 2) >> (0 : Fin 2) >> encLeft ((c, b') :: Wss)) :=
          WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
            (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
                    encLeft, wPair, wWord_nth_zero]; decide)
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [wWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_encLeft :
    ∀ W : List (ℕ × Bool), WordRunStack.NoFactor [0, 0, 0, 1] (encLeft W)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | (d, b) :: Ws => noFactor_0001_wWord d b Ws (noFactor_0001_encLeft Ws)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, Ws, d_bot, _⟩ _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_encLeft (fullW Ws d_bot))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

-- 2. Half-Tape Views & Boundary Alignment

@[simp]
def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mBR, W, Z => (applyView (.id []) (encLeft W)) {{1}}> (applyView (.id []) (encRight Z))
  | .mBR0, W, Z => (applyView (.id [0]) (encLeft W)) {{1}}> (applyView (.id []) (encRight Z))
  | .mCL, W, Z => (applyView (.id []) (encLeft W)) <{{2}} (applyView (.id []) (encRight Z))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 (fullW s.2.1 s.2.2.1) s.2.2.2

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
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ws, d_bot, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR0 =>
    refine ⟨1, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ws, d_bot, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ws, d_bot, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, Ws, d_bot, Z⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mBR => exact ⟨1, applyView (.id []) (encLeft (fullW Ws d_bot)), Or.inr (Or.inr rfl)⟩
  | mBR0 => exact ⟨1, applyView (.id [0]) (encLeft (fullW Ws d_bot)), Or.inr (Or.inr rfl)⟩
  | mCL => exact ⟨2, applyView (.id []) (encLeft (fullW Ws d_bot)), Or.inr (Or.inl rfl)⟩

-- 3. Stack Manipulation Helpers

@[simp]
def incW : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (d, b) :: Ws => (d + 1, b) :: Ws

@[simp]
def incSplit : List (ℕ × Bool) → ℕ → List (ℕ × Bool) × ℕ
  | [], d_bot => ([], d_bot + 1)
  | (d, b) :: Ws, d_bot => ((d + 1, b) :: Ws, d_bot)

theorem fullW_incSplit (Ws : List (ℕ × Bool)) (d_bot : ℕ) :
    fullW (incSplit Ws d_bot).1 (incSplit Ws d_bot).2 = incW (fullW Ws d_bot) := by
  rcases Ws with _ | ⟨⟨d, b⟩, Wrest⟩ <;> rfl

@[simp]
def incSplit2 (Ws : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) × ℕ :=
  let p := incSplit Ws d_bot
  incSplit p.1 p.2

theorem fullW_incSplit2 (Ws : List (ℕ × Bool)) (d_bot : ℕ) :
    fullW (incSplit2 Ws d_bot).1 (incSplit2 Ws d_bot).2 = incW (incW (fullW Ws d_bot)) := by
  simp only [incSplit2]
  rw [fullW_incSplit, fullW_incSplit]

@[simp]
def incSplit4 (Ws : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) × ℕ :=
  let p := incSplit2 Ws d_bot
  incSplit2 p.1 p.2

theorem fullW_incSplit4 (Ws : List (ℕ × Bool)) (d_bot : ℕ) :
    fullW (incSplit4 Ws d_bot).1 (incSplit4 Ws d_bot).2 =
      incW (incW (incW (incW (fullW Ws d_bot)))) := by
  simp only [incSplit4]
  rw [fullW_incSplit2, fullW_incSplit2]

@[simp]
def finishW : Bool → List (ℕ × Bool) → List (ℕ × Bool)
  | false, Wt => incW Wt
  | true, Wt => (0, false) :: Wt

@[simp]
def finishSplit : Bool → List (ℕ × Bool) → ℕ → List (ℕ × Bool) × ℕ
  | false, Wt, d_bot => incSplit Wt d_bot
  | true, Wt, d_bot => ((0, false) :: Wt, d_bot)

theorem fullW_finishSplit (b : Bool) (Wt : List (ℕ × Bool)) (d_bot : ℕ) :
    fullW (finishSplit b Wt d_bot).1 (finishSplit b Wt d_bot).2 =
      finishW b (fullW Wt d_bot) := by
  cases b
  · exact fullW_incSplit Wt d_bot
  · rfl

@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: Z => (z + 1) :: Z

@[simp]
def push0Iter : ℕ → List ℕ → List ℕ
  | 0, Z => Z
  | d + 1, Z => push0Iter d (push0R Z)

theorem fullW_eq_of_headPos (Ws : List (ℕ × Bool)) (d_bot : ℕ)
    (hpos : headPos (fullW Ws d_bot)) :
    ∃ c b Wrest, fullW Ws d_bot = (c + 1, b) :: Wrest := by
  rcases Ws with _ | ⟨⟨_ | c, b⟩, Wrest⟩
  · cases d_bot with
    | zero => simp [fullW, headPos] at hpos
    | succ c => exact ⟨c, false, [], rfl⟩
  · simp [fullW, headPos] at hpos
  · exact ⟨c, b, fullW Wrest d_bot, rfl⟩

theorem headPos_incW_incW (W : List (ℕ × Bool)) : headPos (incW (incW W)) := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩ <;> simp [incW, headPos]

theorem one_cons_encLeft (W : List (ℕ × Bool)) :
    (1 : Fin 2) >> encLeft W = encLeft (incW W) := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩ <;>
    simp [incW, encLeft, wPair, wWord, uTail, ListBlank.append, zero_cons_default]

theorem zero_cons_encRight (Z : List ℕ) :
    (0 : Fin 2) >> encRight Z = encRight (push0R Z) := by
  cases Z <;> simp [push0R, encRight, zWord, ListBlank.append, zero_cons_default]

@[simp]
def cfgHalt (W : List (ℕ × Bool)) (Zt : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft W) {{5}}> ((0 : Fin 2) >> encRight Zt)

@[simp]
def s₀ : SegState := (.mBR, [], 0, [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, fullW, List.nil_append, evalSegCfg, applyView, encLeft, encRight,
    wPair, wWord, uTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_cfgHalt_isNone (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (step target_tm (cfgHalt W Zt)).isNone := by
  simp [cfgHalt, Turing.ListBlank.head_cons, step, target_tm]

-- 4. Inductive C-mode (<2) Drain Across `wWord d b`

theorem step_mCL_base (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    (evalSegCfg .mCL ((0, b) :: Wt) Z) [target_tm]⊢⁺
      evalSegCfg .mBR (finishW b Wt) (0 :: Z) := by
  cases b <;>
    (simp only [evalSegCfg, applyView, finishW, ← one_cons_encLeft, encLeft, encRight,
       wPair, wWord, uTail, zWord, ListBlank.append,
       Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
       zero_cons_default, default_head, default_tail]
     execute)

theorem step_mCL_step (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    (evalSegCfg .mCL ((d + 1, b) :: Wt) Z) [target_tm]⊢⁺
      evalSegCfg .mCL ((d, b) :: Wt) (push0R Z) := by
  cases d <;>
    (simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, wPair, wWord,
       ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
     execute)

theorem step_mCL_drain (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    (evalSegCfg .mCL ((d, b) :: Wt) Z) [target_tm]⊢⁺
      evalSegCfg .mBR (finishW b Wt) (0 :: push0Iter d Z) := by
  induction d generalizing Z with
  | zero =>
    simp only [push0Iter]
    exact step_mCL_base b Wt Z
  | succ d ih =>
    simp only [push0Iter]
    exact stepPlus_trans (step_mCL_step d b Wt Z) (ih (push0R Z))

-- 5. Mode mBR (1>) Transitions

theorem step_mBR_nil (W : List (ℕ × Bool)) :
    (evalSegCfg .mBR W []) [target_tm]⊢⁺ evalSegCfg .mCL W [0, 0] := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute

theorem step_mBR_0_nil (W : List (ℕ × Bool)) :
    (evalSegCfg .mBR W [0]) [target_tm]⊢⁺ evalSegCfg .mCL W [0, 0, 0] := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute

theorem step_mBR_0_0_nil (W : List (ℕ × Bool)) :
    (evalSegCfg .mBR W [0, 0]) [target_tm]⊢⁺
      evalSegCfg .mBR (incW (incW (incW (incW W)))) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_0_0_0 (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR0 (incW (incW W)) Zt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_0_1_nil_halt (W : List (ℕ × Bool)) :
    (evalSegCfg .mBR W [0, 0, 1]) [target_tm]⊢⁺ cfgHalt (incW (incW (incW (incW W)))) [] := by
  simp only [evalSegCfg, cfgHalt, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_0_0_1_0 (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (0 :: 0 :: 1 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mCL (incW (incW (incW (incW W)))) (push0R Zt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encRight, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_0_1_succ_halt (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (0 :: 0 :: 1 :: (z + 1) :: Zt)) [target_tm]⊢⁺
      cfgHalt (incW (incW (incW (incW W)))) (z :: Zt) := by
  simp only [evalSegCfg, cfgHalt, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_0_succ2 (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (0 :: 0 :: (z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR (incW (incW (incW (incW W)))) (z :: Zt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_1 (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (0 :: 1 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, false) :: W) (0 :: Zt) := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute

theorem step_mBR_0_succ2 (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (0 :: (z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mCL W (0 :: 0 :: 0 :: z :: Zt) := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute

theorem step_mBR_1 (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR (incW W) (0 :: Zt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_succ2 (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W ((z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL W (0 :: 0 :: z :: Zt) := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute

-- 6. Mode mBR0 (`(0 >> encLeft W) {{1}}> encRight Z`) & `List`-Inductive Triple Sweep

theorem step_mBR0_nil (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) []) [target_tm]⊢⁺
      evalSegCfg .mCL ((c + 1, b) :: Ws) [0, 0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR0_0_nil (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) [0]) [target_tm]⊢⁺
      evalSegCfg .mCL ((c + 1, b) :: Ws) [0, 0, 0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR0_0_0_nil (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) [0, 0]) [target_tm]⊢⁺
      evalSegCfg .mBR ((3, false) :: (c + 1, b) :: Ws) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR0_0_0_0 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR0 ((1, false) :: (c + 1, b) :: Ws) Zt := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

/-- `List`-recursive multi-frame compaction peeling all leading `0 :: 0 :: 0` triples (`[1, 1, 1]`)
    from `Z` in mode `.mBR0`. -/
@[simp]
def peelZeroTriples : List ℕ → List (ℕ × Bool) → List (ℕ × Bool) × List ℕ
  | 0 :: 0 :: 0 :: Zt, Ws => peelZeroTriples Zt ((1, false) :: Ws)
  | Z, Ws => (Ws, Z)

theorem peelZeroTriples_headPos :
    ∀ (Z : List ℕ) (Ws : List (ℕ × Bool)) (d_bot : ℕ),
      headPos (fullW Ws d_bot) → headPos (fullW (peelZeroTriples Z Ws).1 d_bot)
  | 0 :: 0 :: 0 :: Zt, Ws, d_bot, _ =>
      peelZeroTriples_headPos Zt ((1, false) :: Ws) d_bot (by simp [fullW, headPos])
  | [], _, _, h => h
  | [0], _, _, h => h
  | [0, 0], _, _, h => h
  | 0 :: 0 :: (_ + 1) :: _, _, _, h => h
  | 0 :: (_ + 1) :: _, _, _, h => h
  | (_ + 1) :: _, _, _, h => h

theorem step_mBR0_0_0_0_fullW (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Zt : List ℕ)
    (hpos : headPos (fullW Ws d_bot)) :
    (evalSegCfg .mBR0 (fullW Ws d_bot) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR0 (fullW ((1, false) :: Ws) d_bot) Zt := by
  rcases fullW_eq_of_headPos Ws d_bot hpos with ⟨c, b, Wrest, hW⟩
  rw [fullW_cons, hW]
  exact step_mBR0_0_0_0 c b Wrest Zt

/-- Full `List`-inductive stack-sweep theorem in mode `.mBR0`: compacts any prefix of `0 :: 0 :: 0`
    frames on `Z` into `(1, false)` frames on `Ws` in `[target_tm]⊢⁺`. -/
theorem sweep_mBR0_triples :
    ∀ (Z : List ℕ) (Ws : List (ℕ × Bool)) (d_bot : ℕ),
      headPos (fullW Ws d_bot) →
      (evalSegCfg .mBR0 (fullW Ws d_bot) (0 :: 0 :: 0 :: Z)) [target_tm]⊢⁺
        evalSegCfg .mBR0
          (fullW (peelZeroTriples Z ((1, false) :: Ws)).1 d_bot)
          (peelZeroTriples Z ((1, false) :: Ws)).2
  | 0 :: 0 :: 0 :: Zt, Ws, d_bot, hpos => by
      have h1 := step_mBR0_0_0_0_fullW Ws d_bot (0 :: 0 :: 0 :: Zt) hpos
      have h2 := sweep_mBR0_triples Zt ((1, false) :: Ws) d_bot (by simp [fullW, headPos])
      simpa [peelZeroTriples] using stepPlus_trans h1 h2
  | [], Ws, d_bot, hpos => step_mBR0_0_0_0_fullW Ws d_bot [] hpos
  | [0], Ws, d_bot, hpos => step_mBR0_0_0_0_fullW Ws d_bot [0] hpos
  | [0, 0], Ws, d_bot, hpos => step_mBR0_0_0_0_fullW Ws d_bot [0, 0] hpos
  | 0 :: 0 :: (z + 1) :: Zt, Ws, d_bot, hpos =>
      step_mBR0_0_0_0_fullW Ws d_bot (0 :: 0 :: (z + 1) :: Zt) hpos
  | 0 :: (z + 1) :: Zt, Ws, d_bot, hpos =>
      step_mBR0_0_0_0_fullW Ws d_bot (0 :: (z + 1) :: Zt) hpos
  | (z + 1) :: Zt, Ws, d_bot, hpos =>
      step_mBR0_0_0_0_fullW Ws d_bot ((z + 1) :: Zt) hpos

theorem step_mBR0_0_0_1_nil_halt (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) [0, 0, 1]) [target_tm]⊢⁺
      cfgHalt ((3, false) :: (c + 1, b) :: Ws) [] := by
  simp only [evalSegCfg, cfgHalt, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR0_0_0_1_0 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: 1 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((3, false) :: (c + 1, b) :: Ws) (push0R Zt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR0_0_0_1_succ_halt (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: 1 :: (z + 1) :: Zt)) [target_tm]⊢⁺
      cfgHalt ((3, false) :: (c + 1, b) :: Ws) (z :: Zt) := by
  simp only [evalSegCfg, cfgHalt, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR0_0_0_succ2 (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: (z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((3, false) :: (c + 1, b) :: Ws) (z :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR0_0_1 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 1 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, true) :: (c + 1, b) :: Ws) (0 :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR0_0_succ2 (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: (z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: 0 :: z :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR0_1 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (1 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, false) :: (c + 1, b) :: Ws) (0 :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR0_succ2 (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR0 ((c + 1, b) :: Ws) ((z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mCL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: z :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- 7. Exhaustive Multi-Region Closure

theorem segmented_step_sound (m : SegMode) (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Z : List ℕ)
    (hv : ValidSeg (m, Ws, d_bot, Z)) :
    ∃ cfg', ((evalCfg (m, Ws, d_bot, Z)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBR =>
    let W := fullW Ws d_bot
    let W1 := incSplit Ws d_bot
    let W2 := incSplit2 Ws d_bot
    let W4 := incSplit4 Ws d_bot
    have hW1 : fullW W1.1 W1.2 = incW W := fullW_incSplit Ws d_bot
    have hW2 : fullW W2.1 W2.2 = incW (incW W) := fullW_incSplit2 Ws d_bot
    have hW4 : fullW W4.1 W4.2 = incW (incW (incW (incW W))) := fullW_incSplit4 Ws d_bot
    rcases Z with _ | ⟨_ | _ | z, Zt⟩
    · exact ⟨evalCfg (.mCL, Ws, d_bot, [0, 0]), step_mBR_nil W,
        Or.inl ⟨(.mCL, Ws, d_bot, [0, 0]), trivial, rfl⟩⟩
    · rcases Zt with _ | ⟨_ | _ | z1, Zt1⟩
      · exact ⟨evalCfg (.mCL, Ws, d_bot, [0, 0, 0]), step_mBR_0_nil W,
          Or.inl ⟨(.mCL, Ws, d_bot, [0, 0, 0]), trivial, rfl⟩⟩
      · rcases Zt1 with _ | ⟨_ | _ | z2, Zt2⟩
        · refine ⟨evalCfg (.mBR, W4.1, W4.2, []), ?_,
            Or.inl ⟨(.mBR, W4.1, W4.2, []), trivial, rfl⟩⟩
          simp only [evalCfg]; rw [hW4]; exact step_mBR_0_0_nil W
        · refine ⟨evalCfg (.mBR0, W2.1, W2.2, Zt2), ?_,
            Or.inl ⟨(.mBR0, W2.1, W2.2, Zt2), ?_, rfl⟩⟩
          · simp only [evalCfg]; rw [hW2]; exact step_mBR_0_0_0 W Zt2
          · simp only [ValidSeg]; rw [hW2]; exact headPos_incW_incW W
        · rcases Zt2 with _ | ⟨_ | z3, Zt3⟩
          · exact ⟨cfgHalt (incW (incW (incW (incW W)))) [], step_mBR_0_0_1_nil_halt W,
              Or.inr (step_cfgHalt_isNone (incW (incW (incW (incW W)))) [])⟩
          · refine ⟨evalCfg (.mCL, W4.1, W4.2, push0R Zt3), ?_,
              Or.inl ⟨(.mCL, W4.1, W4.2, push0R Zt3), trivial, rfl⟩⟩
            simp only [evalCfg]; rw [hW4]; exact step_mBR_0_0_1_0 W Zt3
          · exact ⟨cfgHalt (incW (incW (incW (incW W)))) (z3 :: Zt3),
              step_mBR_0_0_1_succ_halt z3 W Zt3,
              Or.inr (step_cfgHalt_isNone (incW (incW (incW (incW W)))) (z3 :: Zt3))⟩
        · refine ⟨evalCfg (.mBR, W4.1, W4.2, z2 :: Zt2), ?_,
            Or.inl ⟨(.mBR, W4.1, W4.2, z2 :: Zt2), trivial, rfl⟩⟩
          simp only [evalCfg]; rw [hW4]; exact step_mBR_0_0_succ2 z2 W Zt2
      · exact ⟨evalCfg (.mBR, (0, false) :: Ws, d_bot, 0 :: Zt1), step_mBR_0_1 W Zt1,
          Or.inl ⟨(.mBR, (0, false) :: Ws, d_bot, 0 :: Zt1), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, Ws, d_bot, 0 :: 0 :: 0 :: z1 :: Zt1), step_mBR_0_succ2 z1 W Zt1,
          Or.inl ⟨(.mCL, Ws, d_bot, 0 :: 0 :: 0 :: z1 :: Zt1), trivial, rfl⟩⟩
    · refine ⟨evalCfg (.mBR, W1.1, W1.2, 0 :: Zt), ?_,
        Or.inl ⟨(.mBR, W1.1, W1.2, 0 :: Zt), trivial, rfl⟩⟩
      simp only [evalCfg]; rw [hW1]; exact step_mBR_1 W Zt
    · exact ⟨evalCfg (.mCL, Ws, d_bot, 0 :: 0 :: z :: Zt), step_mBR_succ2 z W Zt,
        Or.inl ⟨(.mCL, Ws, d_bot, 0 :: 0 :: z :: Zt), trivial, rfl⟩⟩
  | mBR0 =>
    have hpos : headPos (fullW Ws d_bot) := hv
    obtain ⟨c, b, Wrest, hW⟩ := fullW_eq_of_headPos Ws d_bot hpos
    rcases Z with _ | ⟨_ | _ | z, Zt⟩
    · exact ⟨evalCfg (.mCL, Ws, d_bot, [0, 0, 0]),
        by simp only [evalCfg]; rw [hW]; exact step_mBR0_nil c b Wrest,
        Or.inl ⟨(.mCL, Ws, d_bot, [0, 0, 0]), trivial, rfl⟩⟩
    · rcases Zt with _ | ⟨_ | _ | z1, Zt1⟩
      · exact ⟨evalCfg (.mCL, Ws, d_bot, [0, 0, 0, 0]),
          by simp only [evalCfg]; rw [hW]; exact step_mBR0_0_nil c b Wrest,
          Or.inl ⟨(.mCL, Ws, d_bot, [0, 0, 0, 0]), trivial, rfl⟩⟩
      · rcases Zt1 with _ | ⟨_ | _ | z2, Zt2⟩
        · exact ⟨evalCfg (.mBR, (3, false) :: Ws, d_bot, []),
            by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mBR0_0_0_nil c b Wrest,
            Or.inl ⟨(.mBR, (3, false) :: Ws, d_bot, []), trivial, rfl⟩⟩
        · exact ⟨evalCfg (.mBR0,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).1, d_bot,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).2),
            sweep_mBR0_triples Zt2 Ws d_bot hpos,
            Or.inl ⟨(.mBR0,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).1, d_bot,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).2),
              peelZeroTriples_headPos Zt2 ((1, false) :: Ws) d_bot (by simp [fullW, headPos]),
              rfl⟩⟩
        · rcases Zt2 with _ | ⟨_ | z3, Zt3⟩
          · exact ⟨cfgHalt ((3, false) :: (c + 1, b) :: Wrest) [],
              by simp only [evalCfg]; rw [hW]; exact step_mBR0_0_0_1_nil_halt c b Wrest,
              Or.inr (step_cfgHalt_isNone ((3, false) :: (c + 1, b) :: Wrest) [])⟩
          · exact ⟨evalCfg (.mCL, (3, false) :: Ws, d_bot, push0R Zt3),
              by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mBR0_0_0_1_0 c b Wrest Zt3,
              Or.inl ⟨(.mCL, (3, false) :: Ws, d_bot, push0R Zt3), trivial, rfl⟩⟩
          · exact ⟨cfgHalt ((3, false) :: (c + 1, b) :: Wrest) (z3 :: Zt3),
              by simp only [evalCfg]; rw [hW]; exact step_mBR0_0_0_1_succ_halt c z3 b Wrest Zt3,
              Or.inr (step_cfgHalt_isNone ((3, false) :: (c + 1, b) :: Wrest) (z3 :: Zt3))⟩
        · exact ⟨evalCfg (.mBR, (3, false) :: Ws, d_bot, z2 :: Zt2),
            by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mBR0_0_0_succ2 c z2 b Wrest Zt2,
            Or.inl ⟨(.mBR, (3, false) :: Ws, d_bot, z2 :: Zt2), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mBR, (0, true) :: Ws, d_bot, 0 :: Zt1),
          by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mBR0_0_1 c b Wrest Zt1,
          Or.inl ⟨(.mBR, (0, true) :: Ws, d_bot, 0 :: Zt1), trivial, rfl⟩⟩
      · exact ⟨evalCfg (.mCL, Ws, d_bot, 0 :: 0 :: 0 :: 0 :: z1 :: Zt1),
          by simp only [evalCfg]; rw [hW]; exact step_mBR0_0_succ2 c z1 b Wrest Zt1,
          Or.inl ⟨(.mCL, Ws, d_bot, 0 :: 0 :: 0 :: 0 :: z1 :: Zt1), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mBR, (0, false) :: Ws, d_bot, 0 :: Zt),
        by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mBR0_1 c b Wrest Zt,
        Or.inl ⟨(.mBR, (0, false) :: Ws, d_bot, 0 :: Zt), trivial, rfl⟩⟩
    · exact ⟨evalCfg (.mCL, Ws, d_bot, 0 :: 0 :: 0 :: z :: Zt),
        by simp only [evalCfg]; rw [hW]; exact step_mBR0_succ2 c z b Wrest Zt,
        Or.inl ⟨(.mCL, Ws, d_bot, 0 :: 0 :: 0 :: z :: Zt), trivial, rfl⟩⟩
  | mCL =>
    rcases Ws with _ | ⟨⟨d, b⟩, Wt⟩
    · exact ⟨evalCfg (.mBR, [], 0, 0 :: push0Iter d_bot Z),
        step_mCL_drain d_bot false [] Z,
        Or.inl ⟨(.mBR, [], 0, 0 :: push0Iter d_bot Z), trivial, rfl⟩⟩
    · let W' := finishSplit b Wt d_bot
      have hW' : fullW W'.1 W'.2 = finishW b (fullW Wt d_bot) := fullW_finishSplit b Wt d_bot
      refine ⟨evalCfg (.mBR, W'.1, W'.2, 0 :: push0Iter d Z), ?_,
        Or.inl ⟨(.mBR, W'.1, W'.2, 0 :: push0Iter d Z), trivial, rfl⟩⟩
      simp only [evalCfg, fullW_cons]; rw [hW']
      exact step_mCL_drain d b (fullW Wt d_bot) Z

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2 hv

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
    ⟨[.mBR, .mBR0, .mCL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, trivial, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC
