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
# Busy Beaver Machine `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RB0RE_0RF0LD_1LF0LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Three boundary-aligned head modes of Holdout `#745` (`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`). -/
inductive SegMode where
  | mBR
  | mDR
  | mFL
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
def zHeadNonZero : List ℕ → Prop
  | 0 :: _ => False
  | _ => True

/-- Every positive zero-run `z + 1` in `Z` is followed by at least two `0` frames (`[1, 1]`). -/
@[simp]
def zTail2 : List ℕ → Prop
  | [] => True
  | 0 :: Z => zTail2 Z
  | (_ + 1) :: 0 :: 0 :: Z => zTail2 Z
  | (_ + 1) :: _ => False

/-- Every positive zero-run `z + 1` in `Z` is followed by at least one `0` frame (`[1]`),
    guaranteeing `NoFactor [0, 1, 0]` on `encRight Z`. -/
@[simp]
def zSafe010 : List ℕ → Prop
  | [] => True
  | 0 :: Z => zSafe010 Z
  | (_ + 1) :: 0 :: Z => zSafe010 Z
  | (_ + 1) :: _ => False

@[simp]
def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .mBR =>
      (∃ Zt, s.2.2.2 = 1 :: 0 :: Zt ∧ zTail2 Zt) ∨
      (zHeadNonZero s.2.2.2 ∧ s.2.2.2 ≠ [] ∧ zTail2 s.2.2.2)
  | .mDR => headPos (fullW s.2.1 s.2.2.1) ∧ zTail2 s.2.2.2
  | .mFL => ∃ Zt, s.2.2.2 = 0 :: 0 :: 0 :: Zt ∧ zTail2 Zt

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
    (fun ⟨m, Ws, d_bot, Z⟩ _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_0001_encLeft (fullW Ws d_bot))

-- 2. Right Nowhere-Dense Proof (`NoFactor [0, 1, 0]`)

theorem zTail2_imp_zSafe010 : ∀ Z : List ℕ, zTail2 Z → zSafe010 Z
  | [], _ => trivial
  | 0 :: Z, h => zTail2_imp_zSafe010 Z h
  | (_ + 1) :: 0 :: 0 :: Z, h => zTail2_imp_zSafe010 Z h
  | (_ + 1) :: [], h => False.elim h
  | (_ + 1) :: [0], h => False.elim h
  | (_ + 1) :: (_ + 1) :: _, h => False.elim h
  | (_ + 1) :: 0 :: (_ + 1) :: _, h => False.elim h

theorem validSeg_zSafe010 (s : SegState) (hv : ValidSeg s) : zSafe010 s.2.2.2 := by
  rcases s with ⟨m, Ws, d_bot, Z⟩
  cases m with
  | mBR =>
    rcases hv with ⟨Zt, rfl, hZt⟩ | ⟨_, _, hZ⟩
    · exact zTail2_imp_zSafe010 Zt hZt
    · exact zTail2_imp_zSafe010 Z hZ
  | mDR => exact zTail2_imp_zSafe010 Z hv.2
  | mFL =>
    rcases hv with ⟨Zt, rfl, hZt⟩
    exact zTail2_imp_zSafe010 Zt hZt

theorem noFactor_010_one_cons {t : zB} (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 0] ((1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_zWord_succ_one : ∀ (z : ℕ) {t : zB},
    WordRunStack.NoFactor [0, 1, 0] t →
      WordRunStack.NoFactor [0, 1, 0] (zWord (z + 1) +> ((1 : Fin 2) >> t))
  | 0, t, ht => by
    simp only [zWord, ListBlank.append]
    have h1 := noFactor_010_one_cons ht
    have h11 := noFactor_010_one_cons h1
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) _ h11 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
          decide)
  | z + 1, t, ht => by
    have ih := noFactor_010_zWord_succ_one z ht
    simp only [zWord, ListBlank.append] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_010_encRight :
    ∀ Z : List ℕ, zSafe010 Z → WordRunStack.NoFactor [0, 1, 0] (encRight Z)
  | [], _ => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | 0 :: Z, h => by
    simp only [encRight, zWord, ListBlank.append]
    exact noFactor_010_one_cons (noFactor_010_encRight Z h)
  | (z + 1) :: 0 :: Z, h => by
    simp only [encRight]
    have htail := noFactor_010_encRight Z h
    simpa only [zWord, ListBlank.append] using noFactor_010_zWord_succ_one z htail
  | (_ + 1) :: [], h => False.elim h
  | (_ + 1) :: (_ + 1) :: _, h => False.elim h

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1, 0]
    (fun s hv => by
      rcases s with ⟨m, Ws, d_bot, Z⟩
      rw [evalSegmentedHalf_segsR]
      exact noFactor_010_encRight Z (validSeg_zSafe010 (m, Ws, d_bot, Z) hv))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mBR, W, Z => (applyView (.id []) (encLeft W)) {{1}}> (applyView (.id []) (encRight Z))
  | .mDR, W, Z => (applyView (.id []) (encLeft W)) {{3}}> (applyView (.id []) (encRight Z))
  | .mFL, W, Z => (applyView (.id []) (encLeft W)) <{{5}} (applyView (.id []) (encRight Z))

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
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ws, d_bot, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFL =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, Ws, d_bot, Z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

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

theorem push0Iter_cons (d z : ℕ) (Zt : List ℕ) :
    push0Iter d (z :: Zt) = (z + d) :: Zt := by
  induction d generalizing z with
  | zero => simp [push0Iter]
  | succ d ih =>
    simp only [push0Iter, push0R]
    rw [ih (z + 1), Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]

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
  (((0 : Fin 2) >> encLeft W) {{1}}> encRight (0 :: Zt))

@[simp]
def s₀ : SegState := (.mFL, [], 0, [0, 0, 0])

-- 4. Transition Lemmas

theorem step_mBR_nil (W : List (ℕ × Bool)) :
    (evalSegCfg .mBR W []) [target_tm]⊢⁺ evalSegCfg .mFL W [0, 0, 0] := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  have h1 : (init []) [target_tm]⊢⁺ evalSegCfg .mBR [(0, false)] [] := by
    rw [h_init]
    simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  exact stepPlus_trans h1 (step_mBR_nil [(0, false)])

-- Inductive A-mode (<0) sweep across `wWord d b`
theorem step_A_base (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    ((wWord 0 b +> encLeft Wt) <{{0}} encRight Z) [target_tm]⊢⁺
      evalSegCfg .mBR (finishW b Wt) (push0R Z) := by
  cases b <;>
    (simp only [evalSegCfg, applyView, finishW, ← one_cons_encLeft, ← zero_cons_encRight,
       encLeft, wPair, wWord, uTail, ListBlank.append,
       Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
       zero_cons_default, default_head, default_tail]
     execute)

theorem step_A_step (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    ((wWord (d + 1) b +> encLeft Wt) <{{0}} encRight Z) [target_tm]⊢⁺
      ((wWord d b +> encLeft Wt) <{{0}} encRight (push0R Z)) := by
  simp only [← zero_cons_encRight, wWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_A_sweep (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    ((wWord d b +> encLeft Wt) <{{0}} encRight Z) [target_tm]⊢⁺
      evalSegCfg .mBR (finishW b Wt) (push0Iter d (push0R Z)) := by
  induction d generalizing Z with
  | zero =>
    simp only [push0Iter]
    exact step_A_base b Wt Z
  | succ d ih =>
    simp only [push0Iter]
    exact stepPlus_trans (step_A_step d b Wt Z) (ih (push0R Z))

-- Mode mBR (1>) transitions
theorem step_mBR_1 (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mDR (incW (incW W)) Zt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_2 (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W (2 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: W) (push0R Zt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_succ3 (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mBR W ((z + 3) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mFL W (0 :: 0 :: 0 :: z :: Zt) := by
  rcases W with _ | ⟨⟨d, b⟩, Ws⟩
  · simp only [evalSegCfg, applyView, encLeft, encRight, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute

-- Mode mDR (3>) transitions
theorem step_mDR_nil (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) []) [target_tm]⊢⁺
      evalSegCfg .mFL ((c + 1, b) :: Ws) [0, 0, 0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_0_nil (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) [0]) [target_tm]⊢⁺
      evalSegCfg .mFL ((c + 1, b) :: Ws) [0, 0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_0_0_nil (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) [0, 0]) [target_tm]⊢⁺
      evalSegCfg .mFL ((c + 1, b) :: Ws) [0, 0, 0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_0_0_0 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mDR ((1, false) :: (c + 1, b) :: Ws) Zt := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

/-- `List`-recursive multi-frame compaction peeling all leading `0 :: 0 :: 0` triples (`[1, 1, 1]`)
    from `Z` in mode `.mDR`. -/
@[simp]
def peelZeroTriples : List ℕ → List (ℕ × Bool) → List (ℕ × Bool) × List ℕ
  | 0 :: 0 :: 0 :: Zt, Ws => peelZeroTriples Zt ((1, false) :: Ws)
  | Z, Ws => (Ws, Z)

theorem peelZeroTriples_zTail2 :
    ∀ (Z : List ℕ) (Ws : List (ℕ × Bool)), zTail2 Z → zTail2 (peelZeroTriples Z Ws).2
  | 0 :: 0 :: 0 :: Zt, Ws, h => peelZeroTriples_zTail2 Zt ((1, false) :: Ws) h
  | [], _, _ => trivial
  | [0], _, _ => trivial
  | [0, 0], _, _ => trivial
  | 0 :: 0 :: (_ + 1) :: _, _, h => h
  | 0 :: (_ + 1) :: _, _, h => h
  | (_ + 1) :: _, _, h => h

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

theorem step_mDR_0_0_0_fullW (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Zt : List ℕ)
    (hpos : headPos (fullW Ws d_bot)) :
    (evalSegCfg .mDR (fullW Ws d_bot) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mDR (fullW ((1, false) :: Ws) d_bot) Zt := by
  rcases fullW_eq_of_headPos Ws d_bot hpos with ⟨c, b, Wrest, hW⟩
  rw [fullW_cons, hW]
  exact step_mDR_0_0_0 c b Wrest Zt

/-- Full `List`-inductive stack-sweep theorem in mode `.mDR`: compacts any prefix of `0 :: 0 :: 0`
    frames on `Z` into `(1, false)` frames on `Ws` in `[target_tm]⊢⁺`. -/
theorem sweep_mDR_triples :
    ∀ (Z : List ℕ) (Ws : List (ℕ × Bool)) (d_bot : ℕ),
      headPos (fullW Ws d_bot) →
      (evalSegCfg .mDR (fullW Ws d_bot) (0 :: 0 :: 0 :: Z)) [target_tm]⊢⁺
        evalSegCfg .mDR
          (fullW (peelZeroTriples Z ((1, false) :: Ws)).1 d_bot)
          (peelZeroTriples Z ((1, false) :: Ws)).2
  | 0 :: 0 :: 0 :: Zt, Ws, d_bot, hpos => by
      have h1 := step_mDR_0_0_0_fullW Ws d_bot (0 :: 0 :: 0 :: Zt) hpos
      have h2 := sweep_mDR_triples Zt ((1, false) :: Ws) d_bot (by simp [fullW, headPos])
      simpa [peelZeroTriples] using stepPlus_trans h1 h2
  | [], Ws, d_bot, hpos => step_mDR_0_0_0_fullW Ws d_bot [] hpos
  | [0], Ws, d_bot, hpos => step_mDR_0_0_0_fullW Ws d_bot [0] hpos
  | [0, 0], Ws, d_bot, hpos => step_mDR_0_0_0_fullW Ws d_bot [0, 0] hpos
  | 0 :: 0 :: (z + 1) :: Zt, Ws, d_bot, hpos =>
      step_mDR_0_0_0_fullW Ws d_bot (0 :: 0 :: (z + 1) :: Zt) hpos
  | 0 :: (z + 1) :: Zt, Ws, d_bot, hpos =>
      step_mDR_0_0_0_fullW Ws d_bot (0 :: (z + 1) :: Zt) hpos
  | (z + 1) :: Zt, Ws, d_bot, hpos =>
      step_mDR_0_0_0_fullW Ws d_bot ((z + 1) :: Zt) hpos

theorem step_mDR_0_0_1 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 0 :: 1 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, true) :: (c + 1, b) :: Ws) (push0R Zt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_0_0_succ2 (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 0 :: (z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mFL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: 0 :: z :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_0_1 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 1 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, false) :: (c + 1, b) :: Ws) (push0R Zt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_0_succ2 (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: (z + 2) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mFL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: z :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_1_halt (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (1 :: Zt)) [target_tm]⊢⁺
      cfgHalt ((c + 1, b) :: Ws) Zt := by
  simp only [evalSegCfg, cfgHalt, applyView, encRight, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_cfgHalt_isNone (W : List (ℕ × Bool)) (Zt : List ℕ) :
    (step target_tm (cfgHalt W Zt)).isNone := by
  simp [cfgHalt, encRight, zWord, ListBlank.append, Turing.ListBlank.head_cons, step, target_tm]

theorem step_mDR_2 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (2 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mDR ((1, false) :: (c + 1, b) :: Ws) Zt := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_3 (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) (3 :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, true) :: (c + 1, b) :: Ws) (push0R Zt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_succ4 (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) :
    (evalSegCfg .mDR ((c + 1, b) :: Ws) ((z + 4) :: Zt)) [target_tm]⊢⁺
      evalSegCfg .mFL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: 0 :: z :: Zt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mFL (<5) transitions
theorem step_mFL_zero (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    (evalSegCfg .mFL ((0, b) :: Wt) Z) [target_tm]⊢⁺
      evalSegCfg .mBR (finishW b Wt) (push0R Z) := by
  cases b <;>
    (simp only [evalSegCfg, applyView, finishW, ← one_cons_encLeft, ← zero_cons_encRight,
       encLeft, wPair, wWord, uTail, ListBlank.append,
       Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
       zero_cons_default, default_head, default_tail]
     execute)

theorem step_mFL_succ (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) :
    (evalSegCfg .mFL ((d + 1, b) :: Wt) Z) [target_tm]⊢⁺
      evalSegCfg .mBR (finishW b Wt) (push0Iter d (push0R (push0R Z))) := by
  have h1 : (evalSegCfg .mFL ((d + 1, b) :: Wt) Z) [target_tm]⊢⁺
      ((wWord d b +> encLeft Wt) <{{0}} encRight (push0R Z)) := by
    simp only [evalSegCfg, applyView, ← zero_cons_encRight, encLeft, wPair, wWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  exact stepPlus_trans h1 (step_A_sweep d b Wt (push0R Z))

theorem zTail2_cons_maybe (z : ℕ) (Zt : List ℕ) (hZt : zTail2 Zt) :
    zTail2 (z :: 0 :: 0 :: Zt) := by
  cases z <;> exact hZt

theorem segmented_step_sound (m : SegMode) (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Z : List ℕ)
    (hv : ValidSeg (m, Ws, d_bot, Z)) :
    ∃ cfg', ((evalCfg (m, Ws, d_bot, Z)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBR =>
    let W1 := incSplit Ws d_bot
    let W2 := incSplit W1.1 W1.2
    have hW2 : fullW W2.1 W2.2 = incW (incW (fullW Ws d_bot)) := by
      rw [fullW_incSplit, fullW_incSplit]
    rcases hv with ⟨Zt, rfl, hZt⟩ | ⟨hnz, hne, hZ⟩
    · refine ⟨evalCfg (.mDR, W2.1, W2.2, 0 :: Zt), ?_,
        Or.inl ⟨(.mDR, W2.1, W2.2, 0 :: Zt), ?_, rfl⟩⟩
      · simp only [evalCfg]; rw [hW2]; exact step_mBR_1 (fullW Ws d_bot) (0 :: Zt)
      · exact ⟨by rw [hW2]; exact headPos_incW_incW _, hZt⟩
    · rcases Z with _ | ⟨_ | _ | _ | z, Zt⟩
      · exact False.elim (hne rfl)
      · exact False.elim hnz
      · refine ⟨evalCfg (.mDR, W2.1, W2.2, Zt), ?_,
          Or.inl ⟨(.mDR, W2.1, W2.2, Zt), ?_, rfl⟩⟩
        · simp only [evalCfg]; rw [hW2]; exact step_mBR_1 (fullW Ws d_bot) Zt
        · rcases Zt with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
          exact ⟨by rw [hW2]; exact headPos_incW_incW _, hZ⟩
      · rcases Zt with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
        exact ⟨evalCfg (.mBR, (0, false) :: Ws, d_bot, 1 :: 0 :: Zt2),
          step_mBR_2 (fullW Ws d_bot) (0 :: 0 :: Zt2),
          Or.inl ⟨(.mBR, (0, false) :: Ws, d_bot, 1 :: 0 :: Zt2),
            Or.inl ⟨Zt2, rfl, hZ⟩, rfl⟩⟩
      · rcases Zt with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
        exact ⟨evalCfg (.mFL, Ws, d_bot, 0 :: 0 :: 0 :: z :: 0 :: 0 :: Zt2),
          step_mBR_succ3 z (fullW Ws d_bot) (0 :: 0 :: Zt2),
          Or.inl ⟨(.mFL, Ws, d_bot, 0 :: 0 :: 0 :: z :: 0 :: 0 :: Zt2),
            ⟨z :: 0 :: 0 :: Zt2, rfl, zTail2_cons_maybe z Zt2 hZ⟩, rfl⟩⟩
  | mDR =>
    rcases hv with ⟨hpos, hZ⟩
    obtain ⟨c, b, Wrest, hW⟩ := fullW_eq_of_headPos Ws d_bot hpos
    rcases Z with _ | ⟨_ | _ | _ | _ | z, Zt⟩
    · exact ⟨evalCfg (.mFL, Ws, d_bot, [0, 0, 0, 0]),
        by simp only [evalCfg]; rw [hW]; exact step_mDR_nil c b Wrest,
        Or.inl ⟨(.mFL, Ws, d_bot, [0, 0, 0, 0]), ⟨[0], rfl, trivial⟩, rfl⟩⟩
    · rcases Zt with _ | ⟨_ | _ | z1, Zt1⟩
      · exact ⟨evalCfg (.mFL, Ws, d_bot, [0, 0, 0]),
          by simp only [evalCfg]; rw [hW]; exact step_mDR_0_nil c b Wrest,
          Or.inl ⟨(.mFL, Ws, d_bot, [0, 0, 0]), ⟨[], rfl, trivial⟩, rfl⟩⟩
      · rcases Zt1 with _ | ⟨_ | _ | z2, Zt2⟩
        · exact ⟨evalCfg (.mFL, Ws, d_bot, [0, 0, 0, 0]),
            by simp only [evalCfg]; rw [hW]; exact step_mDR_0_0_nil c b Wrest,
            Or.inl ⟨(.mFL, Ws, d_bot, [0, 0, 0, 0]), ⟨[0], rfl, trivial⟩, rfl⟩⟩
        · exact ⟨evalCfg (.mDR,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).1, d_bot,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).2),
            sweep_mDR_triples Zt2 Ws d_bot hpos,
            Or.inl ⟨(.mDR,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).1, d_bot,
              (peelZeroTriples Zt2 ((1, false) :: Ws)).2),
              ⟨peelZeroTriples_headPos Zt2 ((1, false) :: Ws) d_bot (by simp [fullW, headPos]),
               peelZeroTriples_zTail2 Zt2 ((1, false) :: Ws) hZ⟩, rfl⟩⟩
        · rcases Zt2 with _ | ⟨_ | _, _ | ⟨_ | _, Zt3⟩⟩ <;> try exact False.elim hZ
          exact ⟨evalCfg (.mBR, (0, true) :: Ws, d_bot, 1 :: 0 :: Zt3),
            by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mDR_0_0_1 c b Wrest (0 :: 0 :: Zt3),
            Or.inl ⟨(.mBR, (0, true) :: Ws, d_bot, 1 :: 0 :: Zt3),
              Or.inl ⟨Zt3, rfl, hZ⟩, rfl⟩⟩
        · rcases Zt2 with _ | ⟨_ | _, _ | ⟨_ | _, Zt3⟩⟩ <;> try exact False.elim hZ
          exact ⟨evalCfg (.mFL, Ws, d_bot, 0 :: 0 :: 0 :: 0 :: z2 :: 0 :: 0 :: Zt3),
            by simp only [evalCfg]; rw [hW]; exact step_mDR_0_0_succ2 c z2 b Wrest (0 :: 0 :: Zt3),
            Or.inl ⟨(.mFL, Ws, d_bot, 0 :: 0 :: 0 :: 0 :: z2 :: 0 :: 0 :: Zt3),
              ⟨0 :: z2 :: 0 :: 0 :: Zt3, rfl, zTail2_cons_maybe z2 Zt3 hZ⟩, rfl⟩⟩
      · rcases Zt1 with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
        exact ⟨evalCfg (.mBR, (0, false) :: Ws, d_bot, 1 :: 0 :: Zt2),
          by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mDR_0_1 c b Wrest (0 :: 0 :: Zt2),
          Or.inl ⟨(.mBR, (0, false) :: Ws, d_bot, 1 :: 0 :: Zt2),
            Or.inl ⟨Zt2, rfl, hZ⟩, rfl⟩⟩
      · rcases Zt1 with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
        exact ⟨evalCfg (.mFL, Ws, d_bot, 0 :: 0 :: 0 :: z1 :: 0 :: 0 :: Zt2),
          by simp only [evalCfg]; rw [hW]; exact step_mDR_0_succ2 c z1 b Wrest (0 :: 0 :: Zt2),
          Or.inl ⟨(.mFL, Ws, d_bot, 0 :: 0 :: 0 :: z1 :: 0 :: 0 :: Zt2),
            ⟨z1 :: 0 :: 0 :: Zt2, rfl, zTail2_cons_maybe z1 Zt2 hZ⟩, rfl⟩⟩
    · exact ⟨cfgHalt ((c + 1, b) :: Wrest) Zt,
        by simp only [evalCfg]; rw [hW]; exact step_mDR_1_halt c b Wrest Zt,
        Or.inr (step_cfgHalt_isNone ((c + 1, b) :: Wrest) Zt)⟩
    · rcases Zt with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
      exact ⟨evalCfg (.mDR, (1, false) :: Ws, d_bot, 0 :: 0 :: Zt2),
        by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mDR_2 c b Wrest (0 :: 0 :: Zt2),
        Or.inl ⟨(.mDR, (1, false) :: Ws, d_bot, 0 :: 0 :: Zt2),
          ⟨by simp [fullW_cons, headPos], hZ⟩, rfl⟩⟩
    · rcases Zt with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
      exact ⟨evalCfg (.mBR, (0, true) :: Ws, d_bot, 1 :: 0 :: Zt2),
        by simp only [evalCfg, fullW_cons]; rw [hW]; exact step_mDR_3 c b Wrest (0 :: 0 :: Zt2),
        Or.inl ⟨(.mBR, (0, true) :: Ws, d_bot, 1 :: 0 :: Zt2),
          Or.inl ⟨Zt2, rfl, hZ⟩, rfl⟩⟩
    · rcases Zt with _ | ⟨_ | _, _ | ⟨_ | _, Zt2⟩⟩ <;> try exact False.elim hZ
      exact ⟨evalCfg (.mFL, Ws, d_bot, 0 :: 0 :: 0 :: 0 :: z :: 0 :: 0 :: Zt2),
        by simp only [evalCfg]; rw [hW]; exact step_mDR_succ4 c z b Wrest (0 :: 0 :: Zt2),
        Or.inl ⟨(.mFL, Ws, d_bot, 0 :: 0 :: 0 :: 0 :: z :: 0 :: 0 :: Zt2),
          ⟨0 :: z :: 0 :: 0 :: Zt2, rfl, zTail2_cons_maybe z Zt2 hZ⟩, rfl⟩⟩
  | mFL =>
    rcases hv with ⟨Zt, rfl, hZt⟩
    rcases Ws with _ | ⟨⟨_ | d, b⟩, Wt⟩
    · cases d_bot with
      | zero =>
        exact ⟨evalCfg (.mBR, [], 0, 1 :: 0 :: 0 :: Zt),
          step_mFL_zero false [] (0 :: 0 :: 0 :: Zt),
          Or.inl ⟨(.mBR, [], 0, 1 :: 0 :: 0 :: Zt),
            Or.inl ⟨0 :: Zt, rfl, hZt⟩, rfl⟩⟩
      | succ d =>
        refine ⟨evalCfg (.mBR, [], 0, (d + 2) :: 0 :: 0 :: Zt), ?_,
          Or.inl ⟨(.mBR, [], 0, (d + 2) :: 0 :: 0 :: Zt),
            Or.inr ⟨trivial, by simp, hZt⟩, rfl⟩⟩
        have hstep := step_mFL_succ d false [] (0 :: 0 :: 0 :: Zt)
        rw [push0R, push0R, push0Iter_cons, Nat.add_comm 2 d] at hstep
        exact hstep
    · let W' := finishSplit b Wt d_bot
      have hW' := fullW_finishSplit b Wt d_bot
      refine ⟨evalCfg (.mBR, W'.1, W'.2, 1 :: 0 :: 0 :: Zt), ?_,
        Or.inl ⟨(.mBR, W'.1, W'.2, 1 :: 0 :: 0 :: Zt),
          Or.inl ⟨0 :: Zt, rfl, hZt⟩, rfl⟩⟩
      simp only [evalCfg, fullW_cons]; rw [hW']
      exact step_mFL_zero b (fullW Wt d_bot) (0 :: 0 :: 0 :: Zt)
    · let W' := finishSplit b Wt d_bot
      have hW' := fullW_finishSplit b Wt d_bot
      refine ⟨evalCfg (.mBR, W'.1, W'.2, (d + 2) :: 0 :: 0 :: Zt), ?_,
        Or.inl ⟨(.mBR, W'.1, W'.2, (d + 2) :: 0 :: 0 :: Zt),
          Or.inr ⟨trivial, by simp, hZt⟩, rfl⟩⟩
      have hstep := step_mFL_succ d b (fullW Wt d_bot) (0 :: 0 :: 0 :: Zt)
      rw [push0R, push0R, push0Iter_cons, Nat.add_comm 2 d] at hstep
      simp only [evalCfg, fullW_cons]; rw [hW']
      exact hstep

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2 hv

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
    ⟨[.mBR, .mDR, .mFL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, ⟨[], rfl, trivial⟩, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LA_1RCHHH_0LD1RD_0RB0RE_0RF0LD_1LF0LA
