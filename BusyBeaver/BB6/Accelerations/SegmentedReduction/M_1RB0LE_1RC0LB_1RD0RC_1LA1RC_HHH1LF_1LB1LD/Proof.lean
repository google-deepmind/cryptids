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
# Busy Beaver Machine `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.left)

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

/-- Six head modes of Holdout `#771` (`1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD`). -/
inductive SegMode where
  | mCR
  | mDR
  | mAL
  | mEL
  | mFL
  | mBL
deriving DecidableEq, Repr

@[simp]
def uTail : Bool → List (Fin 2)
  | false => [0]
  | true => [0, 0]

/-- Left half-tape paired-unary word `1^(d+1) ++ ([0] | [0, 0])`, forbidding `[0, 0, 0, 1]`. -/
@[simp]
def wWord : ℕ → Bool → List (Fin 2)
  | 0, sep => 1 :: uTail sep
  | d + 1, sep => 1 :: wWord d sep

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
  | p :: L => wPair p +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | z :: R => zWord z +> encRight R

@[simp]
def incL : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (d, sep) :: L => (d + 1, sep) :: L

@[simp]
def push0R : List ℕ → List ℕ
  | [] => []
  | z :: R => (z + 1) :: R

abbrev SegState := SegMode × List (ℕ × Bool) × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Closed right-tape automaton invariant tracking consecutive `0` runs in `R : List ℕ`. -/
@[simp]
def okR : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, 0 :: _ => false
  | 0, 1 :: Rt => okR 2 Rt
  | 0, (_ + 2) :: Rt => okR 3 Rt
  | 1, 0 :: Rt => okR 0 Rt
  | 1, 1 :: Rt => okR 2 Rt
  | 1, (_ + 2) :: Rt => okR 3 Rt
  | 2, 0 :: Rt => okR 1 Rt
  | 2, (_ + 1) :: Rt => okR 3 Rt
  | _ + 3, 0 :: Rt => okR 0 Rt
  | _ + 3, 1 :: _ => false
  | _ + 3, (_ + 2) :: Rt => okR 3 Rt

@[simp]
def okBL : List ℕ → Bool
  | [] => true
  | _ :: Rt => okR 3 Rt

@[simp]
def validL : SegMode → List (ℕ × Bool) → Bool
  | .mEL, [] => false
  | _, _ => true

@[simp]
def validR : SegMode → List ℕ → Bool
  | .mEL, R => okR 0 R
  | .mFL, R => okR 3 R
  | .mBL, R => okBL R
  | .mCR, R => okR 2 R
  | .mAL, 0 :: Rt => okBL Rt
  | .mAL, _ => false
  | .mDR, [] => true
  | .mDR, 0 :: Rt => okR 2 Rt
  | .mDR, (_ + 1) :: Rt => okR 3 Rt

@[simp]
def ValidSeg (s : SegState) : Prop :=
  validL s.1 s.2.1 = true ∧ validR s.1 s.2.2 = true

theorem okR_zero_imp_one (R : List ℕ) (h : okR 0 R = true) : okR 1 R = true := by
  rcases R with _ | ⟨_ | _ | z, Rt⟩
  · rfl
  · nomatch h
  · exact h
  · exact h

theorem okR_three_imp_one (R : List ℕ) (h : okR 3 R = true) : okR 1 R = true := by
  rcases R with _ | ⟨_ | _ | z, Rt⟩
  · rfl
  · exact h
  · nomatch h
  · exact h

theorem okR_three_imp_two (R : List ℕ) (h : okR 3 R = true) : okR 2 R = true := by
  rcases R with _ | ⟨_ | _ | z, Rt⟩
  · rfl
  · exact okR_zero_imp_one Rt h
  · nomatch h
  · exact h

theorem okBL_push0R (R : List ℕ) (h : okBL R = true) : okBL (push0R R) = true := by
  cases R <;> exact h

theorem okBL_imp_okR_two (R : List ℕ) (h : okBL R = true) : okR 2 R = true := by
  rcases R with _ | ⟨_ | z, Rt⟩
  · rfl
  · exact okR_three_imp_one Rt h
  · simpa only [okBL, okR] using h

@[simp]
def segsL : SegState → List (SegRegionKind (Fin 2))
  | (_, [], _) => []
  | (_, (d, sep) :: Lt, _) =>
    [.reg [1] (d + 1), .gadget (uTail sep), .finWord (Lt.map wPair)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_wPair (L : List (ℕ × Bool)) :
    evalSegRegion (.finWord (L.map wPair)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (wPair p) (evalSegRegion (.finWord (rest.map wPair))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons z rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord z) (evalSegRegion (.finWord (rest.map zWord))) default

theorem reg_ones_wWord (d : ℕ) (sep : Bool) (t : zB) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> (uTail sep +> t) = wWord d sep +> t := by
  induction d with
  | zero =>
    rw [Counter.pow_succ_list]
    rfl
  | succ d ih =>
    rw [Counter.pow_succ_list, append_assoc_blank]
    change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> (uTail sep +> t)) =
      (1 : Fin 2) >> (wWord d sep +> t)
    rw [ih]

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L := by
  rcases L with _ | ⟨⟨d, sep⟩, Lt⟩
  · rfl
  · simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_wPair, encLeft, wPair]
    exact reg_ones_wWord d sep (encLeft Lt)

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_zWord R

theorem wWord_nth_zero (d : ℕ) (sep : Bool) (t : zB) :
    (wWord d sep +> t).nth 0 = 1 := by
  cases d <;> simp only [wWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_0001_wWord (d : ℕ) (sep : Bool) (Ls : List (ℕ × Bool))
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] (encLeft Ls)) :
    WordRunStack.NoFactor [0, 0, 0, 1] (wWord d sep +> encLeft Ls) := by
  induction d with
  | zero =>
    cases Ls with
    | nil =>
      cases sep <;>
        (simp only [wWord, uTail, encLeft, ListBlank.append, zero_cons_default]
         exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) default ht 0
           (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
    | cons p Lss =>
      rcases p with ⟨c, sep'⟩
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> encLeft ((c, sep') :: Lss)) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2)
          (encLeft ((c, sep') :: Lss)) ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, encLeft, wPair, wWord_nth_zero]; decide)
      cases sep with
      | false =>
        simp only [wWord, uTail, ListBlank.append]
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
          (by rw [WordRunStack.nth_cons_zero]; decide)
      | true =>
        simp only [wWord, uTail, ListBlank.append]
        have h00 : WordRunStack.NoFactor [0, 0, 0, 1]
            ((0 : Fin 2) >> (0 : Fin 2) >> encLeft ((c, sep') :: Lss)) :=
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
    ∀ L : List (ℕ × Bool), WordRunStack.NoFactor [0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | (d, sep) :: Ls => noFactor_0001_wWord d sep Ls (noFactor_0001_encLeft Ls)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_0001_encLeft L)

@[simp]
def okZero : ℕ → List ℕ → Prop
  | _, [] => True
  | 0, 0 :: _ => False
  | c + 1, 0 :: Rt => okZero c Rt
  | _, (_ + 1) :: Rt => okZero 2 Rt

theorem okZero_mono {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂) : ∀ R : List ℕ, okZero c₁ R → okZero c₂ R
  | [], _ => trivial
  | 0 :: Rt, h => by
    cases c₁ with
    | zero => exact False.elim h
    | succ c₁' =>
      cases c₂ with
      | zero => omega
      | succ c₂' => exact okZero_mono (by omega) Rt h
  | (_ + 1) :: _, h => h

theorem okR_imp_okZero :
    ∀ R : List ℕ,
      (okR 0 R = true → okZero 0 R) ∧
      (okR 1 R = true → okZero 1 R) ∧
      (okR 2 R = true → okZero 2 R) ∧
      (∀ m : ℕ, okR (m + 3) R = true → okZero 1 R)
  | [] => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  | 0 :: Rt =>
    let ih := okR_imp_okZero Rt
    ⟨fun h => (by cases h),
     fun h => ih.1 h,
     fun h => ih.2.1 h,
     fun _ h => ih.1 h⟩
  | 1 :: Rt =>
    let ih := okR_imp_okZero Rt
    ⟨fun h => ih.2.2.1 h,
     fun h => ih.2.2.1 h,
     fun h => okZero_mono (by decide) Rt (ih.2.2.2 0 h),
     fun _ h => (by cases h)⟩
  | (_ + 2) :: Rt =>
    let ih := okR_imp_okZero Rt
    ⟨fun h => okZero_mono (by decide) Rt (ih.2.2.2 0 h),
     fun h => okZero_mono (by decide) Rt (ih.2.2.2 0 h),
     fun h => okZero_mono (by decide) Rt (ih.2.2.2 0 h),
     fun _ h => okZero_mono (by decide) Rt (ih.2.2.2 0 h)⟩

theorem okBL_imp_okZero (R : List ℕ) (h : okBL R = true) : okZero 2 R := by
  rcases R with _ | ⟨_ | z, Rt⟩
  · trivial
  · exact (okR_imp_okZero Rt).2.2.2 0 h
  · exact okZero_mono (by decide) Rt ((okR_imp_okZero Rt).2.2.2 0 h)

theorem validR_imp_okZero (m : SegMode) (R : List ℕ) (h : validR m R = true) : okZero 3 R := by
  cases m with
  | mEL => exact okZero_mono (by decide) R ((okR_imp_okZero R).1 h)
  | mFL => exact okZero_mono (by decide) R ((okR_imp_okZero R).2.2.2 0 h)
  | mBL => exact okZero_mono (by decide) R (okBL_imp_okZero R h)
  | mCR => exact okZero_mono (by decide) R ((okR_imp_okZero R).2.2.1 h)
  | mAL =>
    rcases R with _ | ⟨_ | z, Rt⟩
    · nomatch h
    · exact okBL_imp_okZero Rt h
    · nomatch h
  | mDR =>
    rcases R with _ | ⟨_ | z, Rt⟩
    · trivial
    · exact (okR_imp_okZero Rt).2.2.1 h
    · exact okZero_mono (by decide) Rt ((okR_imp_okZero Rt).2.2.2 0 h)

def badOnes : List (Fin 2) := [1, 1, 1, 1]

theorem noFactor_badOnes_zero_cons {t : zB} (ht : WordRunStack.NoFactor badOnes t) :
    WordRunStack.NoFactor badOnes ((0 : Fin 2) >> t) := by
  refine WordRunStack.noFactor_cons_of_nth_ne badOnes 0 t ht 0 (by decide) ?_
  rw [WordRunStack.nth_cons_zero]
  decide

theorem noFactor_badOnes_one_cons_0 {t : zB} (ht : WordRunStack.NoFactor badOnes t)
    (hz : t.nth 0 = 0) : WordRunStack.NoFactor badOnes ((1 : Fin 2) >> t) := by
  refine WordRunStack.noFactor_cons_of_nth_ne badOnes 1 t ht 1 (by decide) ?_
  rw [WordRunStack.nth_cons_succ, hz]
  decide

theorem noFactor_badOnes_one_cons_1 {t : zB} (ht : WordRunStack.NoFactor badOnes t)
    (hz : t.nth 1 = 0) : WordRunStack.NoFactor badOnes ((1 : Fin 2) >> t) := by
  refine WordRunStack.noFactor_cons_of_nth_ne badOnes 1 t ht 2 (by decide) ?_
  rw [WordRunStack.nth_cons_succ, hz]
  decide

theorem noFactor_badOnes_one_cons_2 {t : zB} (ht : WordRunStack.NoFactor badOnes t)
    (hz : t.nth 2 = 0) : WordRunStack.NoFactor badOnes ((1 : Fin 2) >> t) := by
  refine WordRunStack.noFactor_cons_of_nth_ne badOnes 1 t ht 3 (by decide) ?_
  rw [WordRunStack.nth_cons_succ, hz]
  decide

theorem noFactor_badOnes_zWord_succ (z : ℕ) {t : zB} (ht : WordRunStack.NoFactor badOnes t)
    (hz : t.nth 0 = 0 ∨ t.nth 1 = 0 ∨ t.nth 2 = 0) :
    WordRunStack.NoFactor badOnes (zWord (z + 1) +> t) ∧
      (zWord (z + 1) +> t).nth 0 = 0 := by
  induction z with
  | zero =>
    dsimp only [zWord, ListBlank.append]
    have h1 : WordRunStack.NoFactor badOnes ((1 : Fin 2) >> t) := by
      rcases hz with h0 | h1 | h2
      · exact noFactor_badOnes_one_cons_0 ht h0
      · exact noFactor_badOnes_one_cons_1 ht h1
      · exact noFactor_badOnes_one_cons_2 ht h2
    exact ⟨noFactor_badOnes_zero_cons h1, by rw [WordRunStack.nth_cons_zero]⟩
  | succ z ih =>
    dsimp only [zWord, ListBlank.append]
    exact ⟨noFactor_badOnes_zero_cons ih.1, by rw [WordRunStack.nth_cons_zero]⟩

theorem okZero_imp_noFactor :
    ∀ R : List ℕ,
      (okZero 0 R → WordRunStack.NoFactor badOnes (encRight R) ∧ (encRight R).nth 0 = 0) ∧
      (okZero 1 R → WordRunStack.NoFactor badOnes (encRight R) ∧
        ((encRight R).nth 0 = 0 ∨ (encRight R).nth 1 = 0)) ∧
      (okZero 2 R → WordRunStack.NoFactor badOnes (encRight R) ∧
        ((encRight R).nth 0 = 0 ∨ (encRight R).nth 1 = 0 ∨ (encRight R).nth 2 = 0)) ∧
      (okZero 3 R → WordRunStack.NoFactor badOnes (encRight R)) := by
  intro R
  induction R with
  | nil =>
    have hdef : WordRunStack.NoFactor badOnes default :=
      WordRunStack.noFactor_default badOnes 0 (by decide) (by decide)
    have h0 : (default : zB).nth 0 = 0 := by
      rw [← zero_cons_default, WordRunStack.nth_cons_zero]
    exact ⟨fun _ => ⟨hdef, h0⟩,
           fun _ => ⟨hdef, Or.inl h0⟩,
           fun _ => ⟨hdef, Or.inl h0⟩,
           fun _ => hdef⟩
  | cons x Rt ih =>
    rcases x with _ | z
    · dsimp only [okZero, encRight, zWord, ListBlank.append]
      refine ⟨fun h => False.elim h, ?_, ?_, ?_⟩
      · intro h
        rcases ih.1 h with ⟨ht, hz0⟩
        exact ⟨noFactor_badOnes_one_cons_0 ht hz0,
          Or.inr (by rw [WordRunStack.nth_cons_succ, hz0])⟩
      · intro h
        rcases ih.2.1 h with ⟨ht, hz0 | hz1⟩
        · exact ⟨noFactor_badOnes_one_cons_0 ht hz0,
            Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, hz0]))⟩
        · exact ⟨noFactor_badOnes_one_cons_1 ht hz1,
            Or.inr (Or.inr (by rw [WordRunStack.nth_cons_succ, hz1]))⟩
      · intro h
        rcases ih.2.2.1 h with ⟨ht, hz0 | hz1 | hz2⟩
        · exact noFactor_badOnes_one_cons_0 ht hz0
        · exact noFactor_badOnes_one_cons_1 ht hz1
        · exact noFactor_badOnes_one_cons_2 ht hz2
    · dsimp only [okZero, encRight]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        exact noFactor_badOnes_zWord_succ z (ih.2.2.1 h).1 (ih.2.2.1 h).2
      · intro h
        have hp := noFactor_badOnes_zWord_succ z (ih.2.2.1 h).1 (ih.2.2.1 h).2
        exact ⟨hp.1, Or.inl hp.2⟩
      · intro h
        have hp := noFactor_badOnes_zWord_succ z (ih.2.2.1 h).1 (ih.2.2.1 h).2
        exact ⟨hp.1, Or.inl hp.2⟩
      · intro h
        exact (noFactor_badOnes_zWord_succ z (ih.2.2.1 h).1 (ih.2.2.1 h).2).1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR badOnes
    (fun ⟨m, L, R⟩ hv => by
      rw [evalSegmentedHalf_segsR]
      exact (okZero_imp_noFactor R).2.2.2 (validR_imp_okZero m R hv.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, _ | ⟨⟨d, sep⟩, Lt⟩, R⟩ <;> simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mDR, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mFL, L, R => (applyView (.id []) (encLeft L)) <{{5}} (applyView (.id []) (encRight R))
  | .mBL, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id []) (encRight R))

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
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mFL =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

/-- Target state after sweeping `<{{1}}` (`B`) left across `wWord d sep`. -/
@[simp]
def sweepTarget : Bool → ℕ → List (ℕ × Bool) → List ℕ → SegState
  | false, 0, Lt, R => (.mCR, incL Lt, push0R R)
  | true, 0, Lt, R => (.mCR, (0, false) :: Lt, push0R R)
  | sep, d + 1, Lt, R => sweepTarget sep d Lt (push0R R)

theorem sweepTarget_valid (sep : Bool) (d : ℕ) (Lt : List (ℕ × Bool)) :
    ∀ (R : List ℕ), okBL R = true → ValidSeg (sweepTarget sep d Lt R) := by
  induction d with
  | zero =>
    intro R hR
    cases sep <;> exact ⟨rfl, okBL_imp_okR_two (push0R R) (okBL_push0R R hR)⟩
  | succ d ih =>
    intro R hR
    simp only [sweepTarget]
    exact ih (push0R R) (okBL_push0R R hR)

@[simp]
def drain01Aux : Bool → List (ℕ × Bool) → List ℕ → List (ℕ × Bool) × List ℕ
  | false, L, [] => (L, [])
  | false, L, 0 :: Rt => drain01Aux true L Rt
  | false, L, (z + 1) :: Rt => (L, (z + 1) :: Rt)
  | true, L, [] => (L, [0])
  | true, L, 0 :: Rt => (L, 0 :: 0 :: Rt)
  | true, L, 1 :: Rt => drain01Aux false ((1, false) :: L) Rt
  | true, L, (z + 2) :: Rt => (L, 0 :: (z + 2) :: Rt)

theorem drain01Aux_okR (Rt : List ℕ) :
    (∀ L : List (ℕ × Bool), okR 2 Rt = true → okR 2 (drain01Aux false L Rt).2 = true) ∧
    (∀ L : List (ℕ × Bool), okR 1 Rt = true → okR 2 (drain01Aux true L Rt).2 = true) := by
  induction Rt with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons x Rt ih =>
    have htrue : ∀ L : List (ℕ × Bool),
        okR 1 (x :: Rt) = true → okR 2 (drain01Aux true L (x :: Rt)).2 = true := by
      intro L h
      rcases x with _ | _ | z
      · exact h
      · exact ih.1 ((1, false) :: L) h
      · exact h
    refine ⟨?_, htrue⟩
    intro L h
    rcases x with _ | z
    · exact ih.2 L h
    · exact h

@[simp]
def stepMacro : SegMode → List (ℕ × Bool) → List ℕ → Option SegState
  | .mCR, L, [] => some (.mDR, incL L, [])
  | .mCR, L, (z + 1) :: Rt => some (.mDR, incL L, z :: Rt)
  | .mCR, L, 0 :: [] => some (.mDR, (0, false) :: L, [])
  | .mCR, L, 0 :: 1 :: Rt =>
      let p := drain01Aux false ((1, false) :: L) Rt
      some (.mCR, p.1, p.2)
  | .mCR, L, 0 :: (z + 2) :: Rt => some (.mDR, (0, false) :: L, (z + 1) :: Rt)
  | .mCR, L, 0 :: 0 :: [] => some (.mDR, (0, true) :: L, [])
  | .mCR, L, 0 :: 0 :: (z + 1) :: Rt => some (.mDR, (0, true) :: L, z :: Rt)
  | .mCR, _, 0 :: 0 :: 0 :: _ => none
  | .mDR, L, [] => some (.mAL, L, [0])
  | .mDR, L, 0 :: Rt => some (.mCR, incL L, Rt)
  | .mDR, L, (z + 1) :: Rt => some (.mAL, L, 0 :: z :: Rt)
  | .mAL, [], 0 :: Rt => some (.mBL, [(0, false)], push0R Rt)
  | .mAL, (0, _) :: _, 0 :: _ => none
  | .mAL, (d + 1, sep) :: Lt, 0 :: Rt => some (.mEL, (d, sep) :: Lt, 1 :: Rt)
  | .mAL, _, _ => none
  | .mEL, [], _ => none
  | .mEL, (0, false) :: Lt, R => some (.mBL, Lt, 0 :: 0 :: R)
  | .mEL, (0, true) :: Lt, R => some (.mCR, incL Lt, 0 :: 0 :: R)
  | .mEL, (d + 1, sep) :: Lt, R => some (.mFL, (d, sep) :: Lt, 0 :: R)
  | .mFL, [], R => some (.mBL, [], 0 :: R)
  | .mFL, (0, false) :: Lt, R => some (.mAL, Lt, 0 :: 0 :: R)
  | .mFL, (0, true) :: Lt, R => some (.mBL, incL Lt, 1 :: R)
  | .mFL, (d + 1, sep) :: Lt, R => some (.mCR, (d, sep) :: Lt, 0 :: R)
  | .mBL, [], R => some (.mCR, [(0, false)], R)
  | .mBL, (d, sep) :: Lt, R => some (sweepTarget sep d Lt R)

@[simp]
def s₀ : SegState := (.mCR, [(1, false)], [])

theorem s0_valid : ValidSeg s₀ := ⟨rfl, rfl⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalSegCfg .mCR [(1, false)] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCR_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDR (incL L) [] := by
  rcases L with _ | ⟨⟨d, sep⟩, Lt⟩ <;> (
    simp only [evalSegCfg, applyView, incL, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_succ (L : List (ℕ × Bool)) (z : ℕ) (Rt : List ℕ) :
    (evalSegCfg .mCR L ((z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (incL L) (z :: Rt) := by
  rcases L with _ | ⟨⟨d, sep⟩, Lt⟩ <;> (
    simp only [evalSegCfg, applyView, incL, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_0_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L [0]) [target_tm]⊢⁺ evalSegCfg .mDR ((0, false) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_succ (L : List (ℕ × Bool)) (z : ℕ) (Rt : List ℕ) :
    (evalSegCfg .mCR L (0 :: (z + 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, false) :: L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_0_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mCR L [0, 0]) [target_tm]⊢⁺ evalSegCfg .mDR ((0, true) :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_0_0_succ (L : List (ℕ × Bool)) (z : ℕ) (Rt : List ℕ) :
    (evalSegCfg .mCR L (0 :: 0 :: (z + 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR ((0, true) :: L) (z :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_nil (L : List (ℕ × Bool)) :
    (evalSegCfg .mDR L []) [target_tm]⊢⁺ evalSegCfg .mAL L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_0 (L : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mDR L (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCR (incL L) Rt := by
  rcases L with _ | ⟨⟨d, sep⟩, Lt⟩ <;> (
    simp only [evalSegCfg, applyView, incL, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mCR_0_1 (L : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mCR L (0 :: 1 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCR ((1, false) :: L) Rt :=
  stepPlus_trans (step_mCR_0_succ L 0 Rt) (step_mDR_0 ((0, false) :: L) Rt)

theorem sweep_mCR_01 (Rt : List ℕ) :
    (∀ L : List (ℕ × Bool),
      (evalSegCfg .mCR L (0 :: 1 :: Rt)) [target_tm]⊢⁺
        evalSegCfg .mCR (drain01Aux false ((1, false) :: L) Rt).1
          (drain01Aux false ((1, false) :: L) Rt).2) ∧
    (∀ L : List (ℕ × Bool),
      drain01Aux true L Rt = (L, 0 :: Rt) ∨
      ((evalSegCfg .mCR L (0 :: Rt)) [target_tm]⊢⁺
        evalSegCfg .mCR (drain01Aux true L Rt).1 (drain01Aux true L Rt).2)) := by
  induction Rt with
  | nil =>
    refine ⟨fun L => step_mCR_0_1 L [], fun L => Or.inl rfl⟩
  | cons x Rt ih =>
    have htrue : ∀ L : List (ℕ × Bool),
        drain01Aux true L (x :: Rt) = (L, 0 :: x :: Rt) ∨
        ((evalSegCfg .mCR L (0 :: x :: Rt)) [target_tm]⊢⁺
          evalSegCfg .mCR (drain01Aux true L (x :: Rt)).1
            (drain01Aux true L (x :: Rt)).2) := by
      intro L
      rcases x with _ | _ | z
      · exact Or.inl rfl
      · exact Or.inr (ih.1 L)
      · exact Or.inl rfl
    refine ⟨?_, htrue⟩
    intro L
    rcases x with _ | z
    · dsimp only [drain01Aux]
      rcases ih.2 ((1, false) :: L) with heq | hmore
      · rw [heq]
        exact step_mCR_0_1 L (0 :: Rt)
      · exact stepPlus_trans (step_mCR_0_1 L (0 :: Rt)) hmore
    · exact step_mCR_0_1 L ((z + 1) :: Rt)

theorem step_mDR_succ (L : List (ℕ × Bool)) (z : ℕ) (Rt : List ℕ) :
    (evalSegCfg .mDR L ((z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL L (0 :: z :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (Rt : List ℕ) :
    (evalSegCfg .mAL [] (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBL [(0, false)] (push0R Rt) := by
  cases Rt <;> (
    simp only [evalSegCfg, applyView, push0R, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAL_0_halts (sep : Bool) (Lt : List (ℕ × Bool)) (Rt : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mAL ((0, sep) :: Lt) (0 :: Rt)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mAL ((0, sep) :: Lt) (0 :: Rt)) [target_tm]⊢⁺
      ((uTail sep +> encLeft Lt) <{{4}}
        (ListBlank.cons (0 : Fin 2) (encRight (0 :: Rt)))) := by
    simp only [evalSegCfg, applyView, encLeft, wPair, wWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  refine ⟨_, h1, ?_⟩
  cases sep <;> simp [uTail, step, target_tm, ListBlank.append, Turing.ListBlank.head_cons]

theorem step_mAL_succ (d : ℕ) (sep : Bool) (Lt : List (ℕ × Bool)) (Rt : List ℕ) :
    (evalSegCfg .mAL ((d + 1, sep) :: Lt) (0 :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL ((d, sep) :: Lt) (1 :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_0_false (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL ((0, false) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL Lt (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mEL_0_true (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL ((0, true) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mCR (incL Lt) (0 :: 0 :: R) := by
  rcases Lt with _ | ⟨⟨d, sep⟩, Lt2⟩ <;> (
    simp only [evalSegCfg, applyView, incL, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mEL_succ (d : ℕ) (sep : Bool) (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mEL ((d + 1, sep) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mFL ((d, sep) :: Lt) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_nil (R : List ℕ) :
    (evalSegCfg .mFL [] R) [target_tm]⊢⁺ evalSegCfg .mBL [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_0_false (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mFL ((0, false) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mAL Lt (0 :: 0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_0_true (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mFL ((0, true) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL (incL Lt) (1 :: R) := by
  rcases Lt with _ | ⟨⟨d, sep⟩, Lt2⟩ <;> (
    simp only [evalSegCfg, applyView, incL, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFL_succ (d : ℕ) (sep : Bool) (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mFL ((d + 1, sep) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((d, sep) :: Lt) (0 :: R) := by
  cases d <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBL_nil (R : List ℕ) :
    (evalSegCfg .mBL [] R) [target_tm]⊢⁺ evalSegCfg .mCR [(0, false)] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, wPair, wWord, uTail, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBL_0_false (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, false) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mCR (incL Lt) (push0R R) := by
  rcases Lt with _ | ⟨⟨d, sep⟩, Lt2⟩ <;> cases R <;> (
    simp only [evalSegCfg, applyView, incL, push0R, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBL_0_true (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mBL ((0, true) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mCR ((0, false) :: Lt) (push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, push0R, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBL_succ (d : ℕ) (sep : Bool) (Lt : List (ℕ × Bool)) (R : List ℕ) :
    (evalSegCfg .mBL ((d + 1, sep) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((d, sep) :: Lt) (push0R R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, push0R, encLeft, encRight, wPair, wWord, uTail, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

/-- Dynamic inductive sweep contraction across `wWord d sep` on the left stack. -/
theorem step_B_sweep (d : ℕ) :
    ∀ (sep : Bool) (Lt : List (ℕ × Bool)) (R : List ℕ),
      (evalSegCfg .mBL ((d, sep) :: Lt) R) [target_tm]⊢⁺
        evalCfg (sweepTarget sep d Lt R) := by
  induction d with
  | zero =>
    intro sep Lt R
    cases sep
    · exact step_mBL_0_false Lt R
    · exact step_mBL_0_true Lt R
  | succ d ih =>
    intro sep Lt R
    simp only [sweepTarget]
    exact stepPlus_trans (step_mBL_succ d sep Lt R) (ih sep Lt (push0R R))

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ)
    (m' : SegMode) (L' : List (ℕ × Bool)) (R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mCR =>
    rcases R with _ | ⟨_ | z, Rt⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil L
    · rcases Rt with _ | ⟨_ | z2, Rt2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_nil L
      · rcases Rt2 with _ | ⟨_ | z3, Rt3⟩
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_0_nil L
        · simp [stepMacro] at h
        · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_0_0_succ L z3 Rt3
      · rcases z2 with _ | z2
        · simp only [stepMacro, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2, h3⟩
          subst h1; subst h2; subst h3
          exact (sweep_mCR_01 Rt2).1 L
        · simp [stepMacro] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact step_mCR_0_succ L (z2 + 1) Rt2
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ L z Rt
  | mDR =>
    rcases R with _ | ⟨_ | z, Rt⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_0 L Rt
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_succ L z Rt
  | mAL =>
    rcases L with _ | ⟨⟨_ | d, sep⟩, Lt⟩ <;> rcases R with _ | ⟨_ | z, Rt⟩ <;>
      simp [stepMacro] at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil Rt
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_succ d sep Lt Rt
  | mEL =>
    rcases L with _ | ⟨⟨_ | d, false | true⟩, Lt⟩ <;> simp [stepMacro] at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL_0_false Lt R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL_0_true Lt R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL_succ d false Lt R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mEL_succ d true Lt R
  | mFL =>
    rcases L with _ | ⟨⟨_ | d, false | true⟩, Lt⟩ <;> simp [stepMacro] at h
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_nil R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_0_false Lt R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_0_true Lt R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_succ d false Lt R
    · rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_succ d true Lt R
  | mBL =>
    rcases L with _ | ⟨⟨d, sep⟩, Lt⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBL_nil R
    · simp only [stepMacro, Option.some.injEq] at h
      have hs := step_B_sweep d sep Lt R
      simpa only [h, evalCfg] using hs

theorem stepMacro_valid (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ)
    (s' : SegState) (hv : ValidSeg (m, L, R)) (h : stepMacro m L R = some s') :
    ValidSeg s' := by
  rcases hv with ⟨hL, hR⟩
  cases m with
  | mCR =>
    rcases R with _ | ⟨_ | z, Rt⟩
    · simp [stepMacro] at h; subst h; exact ⟨rfl, rfl⟩
    · rcases Rt with _ | ⟨_ | z2, Rt2⟩
      · simp [stepMacro] at h; subst h; exact ⟨rfl, rfl⟩
      · rcases Rt2 with _ | ⟨_ | z3, Rt3⟩
        · simp [stepMacro] at h; subst h; exact ⟨rfl, rfl⟩
        · simp [stepMacro] at h
        · simp [stepMacro] at h; subst h
          rcases z3 with _ | z3 <;> exact ⟨rfl, hR⟩
      · rcases z2 with _ | z2
        · simp [stepMacro] at h
          subst h
          exact ⟨rfl, (drain01Aux_okR Rt2).1 ((1, false) :: L) hR⟩
        · simp [stepMacro] at h
          subst h
          exact ⟨rfl, hR⟩
    · simp [stepMacro] at h; subst h
      rcases z with _ | z
      · exact ⟨rfl, okR_three_imp_two Rt hR⟩
      · exact ⟨rfl, hR⟩
  | mDR =>
    rcases R with _ | ⟨_ | z, Rt⟩ <;> (simp [stepMacro] at h; subst h; exact ⟨rfl, hR⟩)
  | mAL =>
    rcases L with _ | ⟨⟨_ | d, sep⟩, Lt⟩ <;> rcases R with _ | ⟨_ | z, Rt⟩ <;>
      simp [stepMacro] at h
    · subst h; exact ⟨rfl, okBL_push0R Rt hR⟩
    · subst h; exact ⟨rfl, okBL_imp_okR_two Rt hR⟩
  | mEL =>
    rcases L with _ | ⟨⟨_ | d, false | true⟩, Lt⟩ <;>
      (simp [stepMacro] at h; try (subst h; exact ⟨rfl, hR⟩))
  | mFL =>
    rcases L with _ | ⟨⟨_ | d, false | true⟩, Lt⟩ <;> simp [stepMacro] at h
    · subst h; exact ⟨rfl, hR⟩
    · subst h; exact ⟨rfl, hR⟩
    · subst h; exact ⟨rfl, hR⟩
    · subst h; exact ⟨rfl, okR_three_imp_one R hR⟩
    · subst h; exact ⟨rfl, okR_three_imp_one R hR⟩
  | mBL =>
    rcases L with _ | ⟨⟨d, sep⟩, Lt⟩
    · simp [stepMacro] at h; subst h; exact ⟨rfl, okBL_imp_okR_two R hR⟩
    · simp only [stepMacro, Option.some.injEq] at h
      subst h
      exact sweepTarget_valid sep d Lt R hR

theorem stepMacro_none_valid (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ)
    (hv : ValidSeg (m, L, R)) (h : stepMacro m L R = none) :
    ∃ sep Lt Rt, m = .mAL ∧ L = (0, sep) :: Lt ∧ R = 0 :: Rt := by
  rcases hv with ⟨hL, hR⟩
  cases m with
  | mCR =>
    rcases R with _ | ⟨_ | z, _ | ⟨_ | _ | z2, _ | ⟨_ | z3, Rt3⟩⟩⟩ <;>
      simp [stepMacro] at h
    nomatch hR
  | mDR =>
    rcases R with _ | ⟨_ | z, Rt⟩ <;> simp [stepMacro] at h
  | mAL =>
    rcases R with _ | ⟨_ | z, Rt⟩
    · nomatch hR
    · rcases L with _ | ⟨⟨_ | d, sep⟩, Lt⟩ <;> simp [stepMacro] at h
      exact ⟨sep, Lt, Rt, rfl, rfl, rfl⟩
    · nomatch hR
  | mEL =>
    rcases L with _ | ⟨⟨_ | d, false | true⟩, Lt⟩ <;> simp [stepMacro] at h
    nomatch hL
  | mFL =>
    rcases L with _ | ⟨⟨_ | d, false | true⟩, Lt⟩ <;> simp [stepMacro] at h
  | mBL =>
    rcases L with _ | ⟨⟨d, sep⟩, Lt⟩ <;> simp [stepMacro] at h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hsm : stepMacro m L R with
  | some s' =>
    rcases s' with ⟨m', L', R'⟩
    exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
      Or.inl ⟨(m', L', R'), stepMacro_valid m L R (m', L', R') hv hsm, rfl⟩⟩
  | none =>
    rcases stepMacro_none_valid m L R hv hsm with ⟨sep, Lt, Rt, rfl, rfl, rfl⟩
    rcases step_mAL_0_halts sep Lt Rt with ⟨cfg_h, hplus, hhalt⟩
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
    ⟨[.mCR, .mDR, .mAL, .mEL, .mFL, .mBL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, s0_valid, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LE_1RC0LB_1RD0RC_1LA1RC_HHH1LF_1LB1LD
