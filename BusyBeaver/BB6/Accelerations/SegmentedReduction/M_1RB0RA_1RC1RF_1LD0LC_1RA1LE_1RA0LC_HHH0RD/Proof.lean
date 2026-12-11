/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_HHH0RD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` (1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD, 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD)
-- derived_from: suspects/partial/accelerated/m_1rb0ra_1rc1rf_1ld0lc_1ra1le_1ra0lc_hhh0rd/has_queried_acceleration.lean (cl/1021910754), from `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` (cl/1025478249)


open WordRunStack

abbrev stA : Fin 6 := 4
abbrev stB : Fin 6 := 0
abbrev stD : Fin 6 := 2
abbrev stF : Fin 6 := 5

private def of91 : Fin 6 → Fin 6
  | 0 => stA
  | 1 => stB
  | 2 => 1
  | 3 => stD
  | 4 => 3
  | 5 => stF

/-- Three outer checkpoint modes of BB(6) Holdout 797:`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` (608:`1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---`)
    (`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`). -/
inductive SegMode where
  | D0
  | B0
  | D1
  deriving DecidableEq

/-- Positive-count word-run token kinds (`[0]`, `[1]`, `[1, 1, 0]`, `[0, 1, 1]`). -/
inductive TokKind where
  | z
  | o
  | w110
  | w011
  deriving DecidableEq

abbrev Tok := TokKind × ℕ

/-- Segmented system state `(mode, b, initL, R)`, where `b : ℕ` is the bottom unary `1^b`
    register on the left half-tape, `initL : List Tok` is the upper left word-run stack,
    and `R : List Tok` is the right word-run stack. -/
abbrev SegState := SegMode × ℕ × List Tok × List Tok

def repWord (w : List (Fin 2)) : ℕ → List (Fin 2) → List (Fin 2)
  | 0, rest => rest
  | k + 1, rest => w ++ repWord w k rest

def tokWord : TokKind → List (Fin 2)
  | .z => [0]
  | .o => [1]
  | .w110 => [1, 1, 0]
  | .w011 => [0, 1, 1]

def expand : List Tok → List (Fin 2)
  | [] => []
  | (k, c) :: xs => repWord (tokWord k) (c + 1) (expand xs)

def tokRunPair (tc : Tok) : List (Fin 2) × ℕ :=
  (tokWord tc.1, tc.2 + 1)

def restoreL (b : ℕ) (initL : List Tok) : List Tok :=
  match b with
  | 0 => initL
  | b' + 1 => initL ++ [(.o, b')]

def splitBotOnes : List Tok → ℕ × List Tok
  | [] => (0, [])
  | [(.o, c)] => (c + 1, [])
  | [x] => (0, [x])
  | x :: y :: xs =>
      let res := splitBotOnes (y :: xs)
      (res.1, x :: res.2)

def mkSegState (m : SegMode) (L R : List Tok) : SegState :=
  let sp := splitBotOnes L
  (m, sp.1, sp.2, R)

def modeOf (s : SegState) : SegMode := s.1

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.1.map tokRunPair), .reg [1] s.2.1]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.2.map tokRunPair)]

def encSegL (s : SegState) : ListBlank (Fin 2) :=
  ListBlank.append (expand (restoreL s.2.1 s.2.2.1)) default

def encSegR (s : SegState) : ListBlank (Fin 2) :=
  ListBlank.append (expand s.2.2.2) default

def modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .D0 => { q := stD, dir := .mid, vL := .id [], vR := .id [] }
  | .B0 => { q := stB, dir := .mid, vL := .id [], vR := .id [] }
  | .D1 => { q := stD, dir := .right, vL := .id [], vR := .id [1] }

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg modeSpec modeOf encSegL encSegR s

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

-- ============================================================================
-- 1. Half-Tape Languages (`stepL`, `isR011Word`) & Bilateral `NoFactor` Proofs
-- ============================================================================

/-- 9-state right-to-left KMP DFA on `L` certifying `NoFactor [0, 0, 0, 1, 1, 0]`:
    `0`: blank `0^*`
    `1`: `1 :: 0...`
    `2`: `1 :: 1 :: 0...`
    `3`: `1 :: 1 :: 1...`
    `4`: `0 :: 1 :: 0...`
    `5`: `0 :: 1 :: 1 :: 0...`
    `6`: `0 :: 1 :: 1 :: 1...`
    `7`: `0 :: 0...` with `¬(nth 2 = 1 ∧ nth 3 = 1 ∧ nth 4 = 0)`
    `8`: `0 :: 0 :: 1 :: 1 :: 0...` (rejects `0`). -/
def stepL (b : Fin 2) (q : Fin 9) : Option (Fin 9) :=
  if b = 0 then
    match q.val with
    | 0 => some 0
    | 1 => some 4
    | 2 => some 5
    | 3 => some 6
    | 4 => some 7
    | 5 => some 8
    | 6 => some 7
    | 7 => some 7
    | _ => none
  else
    match q.val with
    | 0 => some 1
    | 1 => some 2
    | 2 => some 3
    | 3 => some 3
    | _ => some 1

def runDFA : List (Fin 2) → Option (Fin 9)
  | [] => some 0
  | b :: xs => (runDFA xs).bind (stepL b)

def pop : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: xs => (b, xs)

/-- Hub modes for the interior macro stepper. -/
inductive HubMode where
  | mD0
  | mD1
  | mB0
  | mB1
  deriving DecidableEq

def validQ : HubMode → Fin 2 → Fin 9 → Bool
  | .mD0, 0, q => q != 8
  | .mD0, _, q => q == 2 || q == 3
  | .mD1, 0, _ => true
  | .mD1, _, q => q == 2 || q == 3
  | .mB0, _, q => q == 1 || q == 4 || q == 5 || q == 6 || q == 7 || q == 8
  | .mB1, _, q => q == 1 || q == 4 || q == 6 || q == 7

def InvL (m : HubMode) (hr : Fin 2) (l : List (Fin 2)) : Prop :=
  ∃ q : Fin 9, runDFA l = some q ∧ validQ m hr q = true

/-- Recognizer for `([0, 1, 1])^*` on the right half-tape. -/
def isR011Word : List (Fin 2) → Bool
  | [] => true
  | [_] => false
  | [_, _] => false
  | b1 :: b2 :: b3 :: xs =>
      match b1.val, b2.val, b3.val with
      | 0, 1, 1 => isR011Word xs
      | _, _, _ => false

def ValidD0 (l r : List (Fin 2)) : Prop :=
  InvL .mD0 0 l ∧ r = []

def ValidB0 (l r : List (Fin 2)) : Prop :=
  InvL .mB0 (pop r).1 l ∧ (r = [] ∨ ∃ rt, r = 1 :: 1 :: rt ∧ isR011Word rt = true)

def ValidD1 (l r : List (Fin 2)) : Prop :=
  InvL .mD1 0 l ∧ isR011Word r = true ∧ r ≠ []

def ValidSeg (s : SegState) : Prop :=
  let l := expand (restoreL s.2.1 s.2.2.1)
  let r := expand s.2.2.2
  match s.1 with
  | .D0 => ValidD0 l r
  | .B0 => ValidB0 l r
  | .D1 => ValidD1 l r

def s₀ : SegState := (.D0, 2, [], [])

private theorem nth_cons_five {α : Type*} [Inhabited α] (x : α) (t : ListBlank α) :
    (x >> t).nth 5 = t.nth 4 :=
  nth_cons_succ x t 4

private abbrev patL : List (Fin 2) := [0, 0, 0, 1, 1, 0]

private theorem noFactor_patL_default : NoFactor patL default :=
  noFactor_default patL 3 (by decide) (by decide)

private theorem noFactor_patL_one_cons {t : ListBlank (Fin 2)} (ht : NoFactor patL t) :
    NoFactor patL ((1 : Fin 2) >> t) :=
  noFactor_cons_of_nth_ne patL 1 t ht 0 (by decide) (by rw [nth_cons_zero]; decide)

private def StatePropL (q : Fin 9) (t : ListBlank (Fin 2)) : Prop :=
  match q.val with
  | 0 => t = default
  | 1 => t.nth 0 = 1 ∧ t.nth 1 = 0
  | 2 => t.nth 0 = 1 ∧ t.nth 1 = 1 ∧ t.nth 2 = 0
  | 3 => t.nth 0 = 1 ∧ t.nth 1 = 1 ∧ t.nth 2 = 1
  | 4 => t.nth 0 = 0 ∧ t.nth 1 = 1 ∧ t.nth 2 = 0
  | 5 => t.nth 0 = 0 ∧ t.nth 1 = 1 ∧ t.nth 2 = 1 ∧ t.nth 3 = 0
  | 6 => t.nth 0 = 0 ∧ t.nth 1 = 1 ∧ t.nth 2 = 1 ∧ t.nth 3 = 1
  | 7 => t.nth 0 = 0 ∧ t.nth 1 = 0 ∧ (t.nth 2 = 0 ∨ t.nth 3 = 0 ∨ t.nth 4 = 1)
  | _ => t.nth 0 = 0 ∧ t.nth 1 = 0 ∧ t.nth 2 = 1 ∧ t.nth 3 = 1 ∧ t.nth 4 = 0

private theorem stateSpecL_aux : ∀ (l : List (Fin 2)) (q : Fin 9),
    runDFA l = some q →
    NoFactor patL (ListBlank.append l default) ∧ StatePropL q (ListBlank.append l default)
  | [], q, h => by
      simp only [runDFA, Option.some.injEq] at h
      subst h
      exact ⟨noFactor_patL_default, rfl⟩
  | b :: xs, q, h => by
      simp only [runDFA] at h
      rcases hxs : runDFA xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        obtain ⟨hnf, hpos⟩ := stateSpecL_aux xs q0 hxs
        have hb : b = 0 ∨ b = 1 := by omega
        rcases q0 with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | n9, hlt9⟩
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            simp only [StatePropL, ListBlank.append] at hpos ⊢
            rw [hpos, Counter.zero_cons_default]
            exact ⟨noFactor_patL_default, rfl⟩
          · injection h with hq; subst hq
            simp only [StatePropL] at hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append, nth_cons_one, hpos, nth_default]
            rfl
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1⟩ := hpos
            simp only [ListBlank.append]
            refine ⟨noFactor_cons_of_nth_ne patL 0 _ hnf 1 (by decide)
              (by rw [nth_cons_one, h0]; decide), ?_⟩
            exact ⟨nth_cons_zero 0 _, by rw [nth_cons_one, h0], by rw [nth_cons_two, h1]⟩
          · injection h with hq; subst hq
            obtain ⟨h0, h1⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact ⟨by rw [nth_cons_one, h0], by rw [nth_cons_two, h1]⟩
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1, h2⟩ := hpos
            simp only [ListBlank.append]
            refine ⟨noFactor_cons_of_nth_ne patL 0 _ hnf 1 (by decide)
              (by rw [nth_cons_one, h0]; decide), ?_⟩
            exact ⟨nth_cons_zero 0 _, by rw [nth_cons_one, h0],
              by rw [nth_cons_two, h1], by rw [nth_cons_three, h2]⟩
          · injection h with hq; subst hq
            obtain ⟨h0, h1, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact ⟨by rw [nth_cons_one, h0], by rw [nth_cons_two, h1]⟩
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1, h2⟩ := hpos
            simp only [ListBlank.append]
            refine ⟨noFactor_cons_of_nth_ne patL 0 _ hnf 1 (by decide)
              (by rw [nth_cons_one, h0]; decide), ?_⟩
            exact ⟨nth_cons_zero 0 _, by rw [nth_cons_one, h0],
              by rw [nth_cons_two, h1], by rw [nth_cons_three, h2]⟩
          · injection h with hq; subst hq
            obtain ⟨h0, h1, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact ⟨by rw [nth_cons_one, h0], by rw [nth_cons_two, h1]⟩
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1, h2⟩ := hpos
            simp only [ListBlank.append]
            refine ⟨noFactor_cons_of_nth_ne patL 0 _ hnf 2 (by decide)
              (by rw [nth_cons_two, h1]; decide), ?_⟩
            exact ⟨nth_cons_zero 0 _, by rw [nth_cons_one, h0],
              Or.inr (Or.inl (by rw [nth_cons_three, h2]))⟩
          · injection h with hq; subst hq
            obtain ⟨h0, _, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact by rw [nth_cons_one, h0]
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1, h2, h3⟩ := hpos
            simp only [ListBlank.append]
            refine ⟨noFactor_cons_of_nth_ne patL 0 _ hnf 2 (by decide)
              (by rw [nth_cons_two, h1]; decide), ?_⟩
            exact ⟨nth_cons_zero 0 _, by rw [nth_cons_one, h0], by rw [nth_cons_two, h1],
              by rw [nth_cons_three, h2], by rw [nth_cons_four, h3]⟩
          · injection h with hq; subst hq
            obtain ⟨h0, _, _, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact by rw [nth_cons_one, h0]
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1, _, h3⟩ := hpos
            simp only [ListBlank.append]
            refine ⟨noFactor_cons_of_nth_ne patL 0 _ hnf 2 (by decide)
              (by rw [nth_cons_two, h1]; decide), ?_⟩
            exact ⟨nth_cons_zero 0 _, by rw [nth_cons_one, h0],
              Or.inr (Or.inr (by rw [nth_cons_four, h3]))⟩
          · injection h with hq; subst hq
            obtain ⟨h0, _, _, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact by rw [nth_cons_one, h0]
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            obtain ⟨h0, h1, hrest⟩ := hpos
            simp only [ListBlank.append]
            have hnf' : NoFactor patL ((0 : Fin 2) >> (xs +> default)) := by
              rcases hrest with h2 | h3 | h4
              · exact noFactor_cons_of_nth_ne patL 0 _ hnf 3 (by decide)
                  (by rw [nth_cons_three, h2]; decide)
              · exact noFactor_cons_of_nth_ne patL 0 _ hnf 4 (by decide)
                  (by rw [nth_cons_four, h3]; decide)
              · exact noFactor_cons_of_nth_ne patL 0 _ hnf 5 (by decide)
                  (by rw [nth_cons_five, h4]; decide)
            exact ⟨hnf', nth_cons_zero 0 _, by rw [nth_cons_one, h0],
              Or.inl (by rw [nth_cons_two, h1])⟩
          · injection h with hq; subst hq
            obtain ⟨h0, _, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact by rw [nth_cons_one, h0]
        · rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · nomatch h
          · injection h with hq; subst hq
            obtain ⟨h0, _, _, _, _⟩ := hpos
            refine ⟨noFactor_patL_one_cons hnf, nth_cons_zero 1 _, ?_⟩
            simp only [ListBlank.append]
            exact by rw [nth_cons_one, h0]
        · exact absurd hlt9 (by omega)

private theorem isR011Word_spec : ∀ (r : List (Fin 2)),
    isR011Word r = true →
    NoFactor ([0, 0, 1] : List (Fin 2)) (ListBlank.append r default)
  | [], _ => noFactor_001_default
  | [_], h => by nomatch h
  | [_, _], h => by nomatch h
  | b1 :: b2 :: b3 :: xs, h => by
      have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      have hb2 : b2 = 0 ∨ b2 = 1 := by omega
      have hb3 : b3 = 0 ∨ b3 = 1 := by omega
      rcases hb1 with rfl | rfl
      · rcases hb2 with rfl | rfl
        · nomatch h
        · rcases hb3 with rfl | rfl
          · nomatch h
          · have hxs := isR011Word_spec xs h
            have h1 := noFactor_001_one_cons (noFactor_001_one_cons hxs)
            simp only [ListBlank.append]
            exact noFactor_cons_of_nth_ne [0, 0, 1] 0 _ h1 1 (by decide)
              (by rw [nth_cons_one, nth_cons_zero]; decide)
      · nomatch h

private theorem pow_append_eq_repWord (w : List (Fin 2)) :
    ∀ (m : ℕ) (rest : List (Fin 2)), (w ^ m) ++ rest = repWord w m rest
  | 0, rest => rfl
  | m + 1, rest => by
      rw [Counter.pow_succ_list, List.append_assoc, pow_append_eq_repWord w m rest]
      rfl

private theorem evalSegRegion_wordRun_eq :
    ∀ xs : List Tok, evalSegRegion (.wordRun (xs.map tokRunPair)) = expand xs
  | [] => by simp [evalSegRegion, expand]
  | (k, c) :: xs => by
      simp only [List.map_cons, tokRunPair, evalSegRegion, expand]
      rw [evalSegRegion_wordRun_eq xs, pow_append_eq_repWord]

private theorem repWord_one_eq_pow :
    ∀ b : ℕ, repWord [1] b [] = ([1] : List (Fin 2)) ^ b
  | 0 => rfl
  | b + 1 => by
      simp only [repWord, Counter.pow_succ_list, repWord_one_eq_pow b]

private theorem expand_append_o :
    ∀ (xs : List Tok) (c : ℕ), expand (xs ++ [(.o, c)]) = expand xs ++ ([1] : List (Fin 2)) ^ (c + 1)
  | [], c => by
      simp only [List.nil_append, expand, tokWord, List.nil_append]
      exact repWord_one_eq_pow (c + 1)
  | (k, m) :: xs, c => by
      have h_app : ∀ (w : List (Fin 2)) (n : ℕ) (u v : List (Fin 2)),
          repWord w n (u ++ v) = repWord w n u ++ v := by
        intro w n u v
        induction n with
        | zero => rfl
        | succ n ih => simp only [repWord, ih, List.append_assoc]
      simp only [List.cons_append, expand, expand_append_o xs c, h_app]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encSegL s := by
  rcases s with ⟨m, b, initL, R⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_wordRun_eq, encSegL, restoreL]
  cases b with
  | zero =>
      change expand initL +> ([] +> default) = expand initL +> default
      rfl
  | succ b' =>
      rw [expand_append_o initL b', append_assoc_blank]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encSegR s := by
  rcases s with ⟨m, b, initL, R⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion_wordRun_eq, encSegR]

theorem expand_restoreL_splitBotOnes :
    ∀ L : List Tok, expand (restoreL (splitBotOnes L).1 (splitBotOnes L).2) = expand L
  | [] => rfl
  | [(.z, c)] => rfl
  | [(.o, c)] => rfl
  | [(.w110, c)] => rfl
  | [(.w011, c)] => rfl
  | x :: y :: xs => by
      have ih := expand_restoreL_splitBotOnes (y :: xs)
      simp only [splitBotOnes]
      cases hb : (splitBotOnes (y :: xs)).1 with
      | zero =>
          rw [hb] at ih
          simp only [restoreL] at ih ⊢
          simp only [expand, ih]
      | succ b' =>
          rw [hb] at ih
          simp only [restoreL, List.cons_append] at ih ⊢
          simp only [expand, ih]

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsL
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegL patL ?_)
  rintro ⟨m, b, initL, R⟩ hs
  cases m with
  | D0 =>
      obtain ⟨⟨qL, hL, _⟩, _⟩ := hs
      exact (stateSpecL_aux _ qL hL).1
  | B0 =>
      obtain ⟨⟨qL, hL, _⟩, _⟩ := hs
      exact (stateSpecL_aux _ qL hL).1
  | D1 =>
      obtain ⟨⟨qL, hL, _⟩, _, _⟩ := hs
      exact (stateSpecL_aux _ qL hL).1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsR
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegR [0, 0, 1] ?_)
  rintro ⟨m, b, initL, R⟩ hs
  cases m with
  | D0 =>
      obtain ⟨_, hr0⟩ := hs
      change NoFactor [0, 0, 1] (ListBlank.append (expand R) default)
      rw [hr0]
      exact noFactor_001_default
  | B0 =>
      obtain ⟨_, hr⟩ := hs
      change NoFactor [0, 0, 1] (ListBlank.append (expand R) default)
      rcases hr with hr0 | ⟨rt, hrt_eq, hrt⟩
      · rw [hr0]
        exact noFactor_001_default
      · rw [hrt_eq]
        exact noFactor_001_one_cons (noFactor_001_one_cons (isR011Word_spec rt hrt))
  | D1 =>
      obtain ⟨_, hr, _⟩ := hs
      exact isR011Word_spec _ hr

-- ============================================================================
-- 2. Word-Run Coalescing, `sweepD0Go` (`List.rec`), & `ReachesIn` Primitives
-- ============================================================================

def pushMerge (k : TokKind) (c : ℕ) : List Tok → List Tok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
      if k = k0 then (k0, c + 1 + c0) :: xs
      else (k, c) :: (k0, c0) :: xs

def pushBitL (b : Fin 2) : List Tok → List Tok
  | (.o, 0) :: (.z, 0) :: xs =>
      if b = 1 then pushMerge .w110 0 xs
      else pushMerge .z 0 ((.o, 0) :: (.z, 0) :: xs)
  | xs => pushMerge (if b = 1 then .o else .z) 0 xs

def toToks : List (Fin 2) → List Tok
  | [] => []
  | b :: xs => pushBitL b (toToks xs)

def sweepD0Go : List Tok → ℕ → List Tok → ℕ × List Tok × List Tok
  | [], acc, R => (acc, [], R)
  | (.w110, c) :: Lt, acc, R =>
      sweepD0Go Lt (acc + 3 * (c + 1)) (pushMerge .w011 c R)
  | (k, c) :: Lt, acc, R => (acc, (k, c) :: Lt, R)

def pushTrim (b : Fin 2) : List (Fin 2) → List (Fin 2)
  | [] => if b = 0 then [] else [b]
  | y :: ys => b :: y :: ys

def trim : List (Fin 2) → List (Fin 2)
  | [] => []
  | b :: xs => pushTrim b (trim xs)

private theorem fin2_eq_one_of_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  omega

private theorem reachesIn_trans_eq {n m k : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : ReachesIn target_tm n c₁ c₂) (h₂ : ReachesIn target_tm m c₂ c₃)
    (hk : n + m = k) : ReachesIn target_tm k c₁ c₃ :=
  hk ▸ ReachesIn.trans h₁ h₂

private theorem append_eq_cons_pop (xs : List (Fin 2)) :
    ListBlank.append xs default =
      ListBlank.cons (pop xs).1 (ListBlank.append (pop xs).2 default) := by
  cases xs with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons a rest => rfl

private theorem append_pushTrim (b : Fin 2) (xs : List (Fin 2)) :
    ListBlank.append (pushTrim b xs) default =
      ListBlank.cons b (ListBlank.append xs default) := by
  cases xs with
  | nil =>
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> simp [pushTrim, ListBlank.append, Counter.zero_cons_default]
  | cons y ys => rfl

private theorem append_trim : ∀ xs : List (Fin 2),
    ListBlank.append (trim xs) default = ListBlank.append xs default
  | [] => rfl
  | b :: xs => by
      simp only [trim, append_pushTrim, append_trim xs, ListBlank.append]

private theorem mkCfg_trim (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) :
    mkCfg q h (trim l) (trim r) = mkCfg q h l r := by
  simp only [mkCfg, append_trim]

private theorem runDFA_pushTrim (b : Fin 2) (xs : List (Fin 2)) :
    runDFA (pushTrim b xs) = (runDFA xs).bind (stepL b) := by
  cases xs with
  | nil =>
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> rfl
  | cons y ys => rfl

private theorem runDFA_trim : ∀ xs : List (Fin 2), runDFA (trim xs) = runDFA xs
  | [] => rfl
  | b :: xs => by
      simp only [trim, runDFA_pushTrim, runDFA_trim xs, runDFA]

private theorem step_mkCfg_right {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop r).1 (b :: l) (pop r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_left {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop l).1 (pop l).2 (b :: r)) := by
  unfold mkCfg
  rw [append_eq_cons_pop l]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_none {q : Fin 6} {h : Fin 2}
    (hM : target_tm q h = none) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = none := by
  simp [mkCfg, step, hM]

private theorem repWord_add (w : List (Fin 2)) : ∀ (a b : ℕ) (rest : List (Fin 2)),
    repWord w (a + b) rest = repWord w a (repWord w b rest)
  | 0, _, _ => by simp [repWord]
  | a + 1, b, rest => by
      simp only [Nat.succ_add, repWord, List.append_assoc, repWord_add w a b rest]

private theorem repWord_snoc (w : List (Fin 2)) (k : ℕ) (rest : List (Fin 2)) :
    repWord w k (w ++ rest) = repWord w (k + 1) rest := by
  simpa [repWord] using (repWord_add w k 1 rest).symm

@[simp]
private theorem expand_pushMerge (k : TokKind) (c : ℕ) (xs : List Tok) :
    expand (pushMerge k c xs) = repWord (tokWord k) (c + 1) (expand xs) := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · rfl
  · simp only [pushMerge]
    split_ifs with h
    · subst h
      simp only [expand]
      rw [show c + 1 + c0 + 1 = (c + 1) + (c0 + 1) by omega, repWord_add]
    · rfl

private theorem expand_pushBitL (b : Fin 2) (xs : List Tok) :
    expand (pushBitL b xs) = b :: expand xs := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases xs with _ | ⟨⟨k0, c0⟩, xs1⟩
  · rcases hb with rfl | rfl <;> rfl
  · cases k0 <;> rcases c0 with _ | c0'
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
    · rcases xs1 with _ | ⟨⟨k1, c1⟩, xs2⟩
      · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
      · cases k1 <;> rcases c1 with _ | c1' <;>
          (rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord])
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]
    · rcases hb with rfl | rfl <;> simp [pushBitL, expand_pushMerge, expand, tokWord, repWord]

@[simp]
private theorem expand_toToks : ∀ l : List (Fin 2), expand (toToks l) = l
  | [] => rfl
  | b :: xs => by
      simp only [toToks, expand_pushBitL, expand_toToks xs]

private theorem evalCfg_mkSegState (m : SegMode) (L R : List Tok) :
    evalCfg (mkSegState m L R) =
      mkCfg (match m with | .B0 => stB | _ => stD)
        (match m with | .D1 => 1 | _ => 0) (expand L) (expand R) := by
  cases m <;>
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, mkSegState,
      encSegL, encSegR, expand_restoreL_splitBotOnes, applyView, mkCfg]

private theorem evalCfg_eq_mkCfg (s : SegState) :
    evalCfg s =
      mkCfg (match s.1 with | .B0 => stB | _ => stD)
        (match s.1 with | .D1 => 1 | _ => 0)
        (expand (restoreL s.2.1 s.2.2.1)) (expand s.2.2.2) := by
  rcases s with ⟨_ | _ | _, b, initL, R⟩ <;>
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, encSegL, encSegR, applyView, mkCfg]

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h0 : (init [] : Cfg (Fin 2) (Fin 6)) = mkCfg 0 0 [] [] := rfl
  have h1 : evalCfg s₀ = mkCfg stD 0 [1, 1] [] := rfl
  rw [h0, h1]
  refine ReachesIn.to_plus (n := 2) (by omega) ?_
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  simp only [pop]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_D1_step (l r : List (Fin 2)) :
    ReachesIn target_tm 1 (mkCfg stD 1 l r) (mkCfg stD (pop l).1 (pop l).2 (0 :: r)) := by
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_D0_0 (l r : List (Fin 2)) (hl1 : (pop l).1 = 0) :
    ReachesIn target_tm 3 (mkCfg stD 0 l r)
      (mkCfg stB (pop r).1 (0 :: 1 :: (pop l).2) (pop r).2) := by
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  simp only [pop]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_D0_10 (l r : List (Fin 2))
    (hl1 : (pop l).1 = 1) (hl2 : (pop (pop l).2).1 = 0) :
    ReachesIn target_tm 5 (mkCfg stD 0 l r)
      (mkCfg stB (pop r).1 (0 :: 0 :: 1 :: (pop (pop l).2).2) (pop r).2) := by
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl1]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl2]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  simp only [pop]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  simp only [pop]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_D0_11 (l r : List (Fin 2))
    (hl1 : (pop l).1 = 1) (hl2 : (pop (pop l).2).1 = 1) :
    let l3 := pop (pop (pop l).2).2
    ReachesIn target_tm 3 (mkCfg stD 0 l r)
      (mkCfg stD l3.1 l3.2 (0 :: 1 :: 1 :: r)) := by
  intro l3
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl1]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl2]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_D0_110_one (l r : List (Fin 2)) :
    ReachesIn target_tm 3 (mkCfg stD 0 (1 :: 1 :: 0 :: l) r)
      (mkCfg stD 0 l (0 :: 1 :: 1 :: r)) :=
  reach_D0_11 (1 :: 1 :: 0 :: l) r rfl rfl

private theorem reach_D0_110_rep : ∀ (n : ℕ) (l r : List (Fin 2)),
    ReachesIn target_tm (3 * n)
      (mkCfg stD 0 (repWord [1, 1, 0] n l) r)
      (mkCfg stD 0 l (repWord [0, 1, 1] n r))
  | 0, _, _ => ReachesIn.zero target_tm _
  | n + 1, l, r => by
      simp only [repWord, List.cons_append, List.nil_append]
      have h1 := reach_D0_110_one (repWord [1, 1, 0] n l) r
      have hih := reach_D0_110_rep n l (0 :: 1 :: 1 :: r)
      have hsn : repWord [0, 1, 1] n (0 :: 1 :: 1 :: r) =
          0 :: 1 :: 1 :: repWord [0, 1, 1] n r := by
        simpa [repWord] using repWord_snoc [0, 1, 1] n r
      rw [hsn] at hih
      exact reachesIn_trans_eq h1 hih (by omega)

private theorem reach_B1_step (l r : List (Fin 2)) :
    ReachesIn target_tm 1 (mkCfg stB 1 l r) (mkCfg stB (pop r).1 (0 :: l) (pop r).2) := by
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_B0_0 (l r : List (Fin 2)) (hr1 : (pop r).1 = 0) :
    let r2 := pop (pop r).2
    ReachesIn target_tm 2 (mkCfg stB 0 l r) (mkCfg stD r2.1 (1 :: 1 :: l) r2.2) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem halt_B0_10 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 0) :
    ∃ cfg', ((mkCfg stB 0 l r) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨mkCfg stF 0 (1 :: 1 :: l) (pop (pop r).2).2, ?_, ?_⟩
  · refine ReachesIn.to_plus (n := 2) (by omega) ?_
    refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
    rw [hr1]
    refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
    rw [hr2]
    exact ReachesIn.zero target_tm _
  · rw [step_mkCfg_none rfl]
    rfl

private theorem reach_B0_110 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 1)
    (hr3 : (pop (pop (pop r).2).2).1 = 0) :
    let r4 := pop (pop (pop (pop r).2).2).2
    ReachesIn target_tm 4 (mkCfg stB 0 l r)
      (mkCfg stB r4.1 (1 :: 0 :: 1 :: 1 :: l) r4.2) := by
  intro r4
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr2]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr3]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_B0_111 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 1)
    (hr3 : (pop (pop (pop r).2).2).1 = 1) :
    let r4 := pop (pop (pop (pop r).2).2).2
    ReachesIn target_tm 6 (mkCfg stB 0 l r)
      (mkCfg stB r4.1 (0 :: 1 :: 1 :: 1 :: l) r4.2) := by
  intro r4
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr2]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr3]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  simp only [pop]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  simp only [pop]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero target_tm _

private theorem reach_sweepD0Go (L : List Tok) :
    ∀ (acc : ℕ) (R : List Tok) (c0 : Cfg (Fin 2) (Fin 6)),
      ReachesIn target_tm acc c0 (mkCfg stD 0 (expand L) (expand R)) →
      acc ≤ (sweepD0Go L acc R).1 ∧
        ReachesIn target_tm (sweepD0Go L acc R).1 c0
          (mkCfg stD 0 (expand (sweepD0Go L acc R).2.1) (expand (sweepD0Go L acc R).2.2)) := by
  induction L with
  | nil =>
      intro acc R c0 hacc
      exact ⟨Nat.le_refl acc, hacc⟩
  | cons tc Lt ih =>
      intro acc R c0 hacc
      rcases tc with ⟨k, c⟩
      cases k with
      | z => exact ⟨Nat.le_refl acc, hacc⟩
      | o => exact ⟨Nat.le_refl acc, hacc⟩
      | w011 => exact ⟨Nat.le_refl acc, hacc⟩
      | w110 =>
          simp only [sweepD0Go]
          have hs := reach_D0_110_rep (c + 1) (expand Lt) (expand R)
          have h1 : ReachesIn target_tm (acc + 3 * (c + 1)) c0
              (mkCfg stD 0 (expand Lt) (expand (pushMerge .w011 c R))) := by
            simpa [expand, tokWord, expand_pushMerge] using reachesIn_trans_eq hacc hs rfl
          obtain ⟨hle, hr⟩ := ih (acc + 3 * (c + 1)) (pushMerge .w011 c R) c0 h1
          exact ⟨by omega, hr⟩

-- ============================================================================
-- 3. `InvL` & `isR011Word` Preservation Across `sweepD0Go` and Hub Steps
-- ============================================================================

private theorem isR011Word_rep : ∀ (n : ℕ) {r : List (Fin 2)},
    isR011Word r = true → isR011Word (repWord [0, 1, 1] n r) = true
  | 0, _, h => h
  | n + 1, _, h => isR011Word_rep n h

private theorem runDFA_pop (l : List (Fin 2)) {q : Fin 9} (h : runDFA l = some q) :
    ∃ q0 : Fin 9, runDFA (pop l).2 = some q0 ∧ stepL (pop l).1 q0 = some q := by
  cases l with
  | nil =>
      simp only [runDFA, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, rfl⟩
  | cons b xs =>
      simp only [runDFA, pop] at h ⊢
      rcases hxs : runDFA xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        exact ⟨q0, rfl, h⟩

private theorem dfa_D0_110 : ∀ (q q0 : Fin 9),
    (((stepL 0 q0).bind (stepL 1)).bind (stepL 1)) = some q →
    validQ .mD0 0 q = true → validQ .mD0 0 q0 = true := by
  decide

private theorem invL_D0_110 : ∀ (n : ℕ) {l : List (Fin 2)},
    InvL .mD0 0 (repWord [1, 1, 0] n l) → InvL .mD0 0 l
  | 0, _, h => h
  | n + 1, l, ⟨q, hq, hv⟩ => by
      simp only [repWord, List.cons_append, List.nil_append, runDFA] at hq
      rcases hrest : runDFA (repWord [1, 1, 0] n l) with _ | q0
      · simp [hrest] at hq
      · simp only [hrest, Option.bind_some] at hq
        exact invL_D0_110 n ⟨q0, hrest, dfa_D0_110 q q0 hq hv⟩

private theorem sweepD0Go_valid (L : List Tok) :
    ∀ (acc : ℕ) (R : List Tok),
      InvL .mD0 0 (expand L) →
      isR011Word (expand R) = true →
      InvL .mD0 0 (expand (sweepD0Go L acc R).2.1) ∧
        isR011Word (expand (sweepD0Go L acc R).2.2) = true := by
  induction L with
  | nil =>
      intro acc R hL hR
      exact ⟨hL, hR⟩
  | cons tc Lt ih =>
      intro acc R hL hR
      rcases tc with ⟨k, c⟩
      cases k with
      | z => exact ⟨hL, hR⟩
      | o => exact ⟨hL, hR⟩
      | w011 => exact ⟨hL, hR⟩
      | w110 =>
          simp only [sweepD0Go]
          have hL' : InvL .mD0 0 (expand Lt) := invL_D0_110 (c + 1) hL
          have hR' : isR011Word (expand (pushMerge .w011 c R)) = true := by
            rw [expand_pushMerge]
            exact isR011Word_rep (c + 1) hR
          exact ih (acc + 3 * (c + 1)) (pushMerge .w011 c R) hL' hR'

def hubOfBitD (b : Fin 2) : HubMode := if b = 0 then .mD0 else .mD1
def hubOfBitB (b : Fin 2) : HubMode := if b = 0 then .mB0 else .mB1

private theorem dfa_step_D1 : ∀ (b hr : Fin 2) (q q0 : Fin 9),
    stepL b q0 = some q → validQ .mD1 hr q = true → validQ (hubOfBitD b) 0 q0 = true := by
  decide

private theorem invL_step_D1 {l : List (Fin 2)} {hr : Fin 2}
    (hL : InvL .mD1 hr l) :
    InvL (hubOfBitD (pop l).1) 0 (pop l).2 := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q0, hq0, hst⟩ := runDFA_pop l hq
  exact ⟨q0, hq0, dfa_step_D1 (pop l).1 hr q q0 hst hv⟩

private theorem dfa_step_D0_0 : ∀ (hr nr : Fin 2) (q q1 : Fin 9),
    stepL 0 q1 = some q → validQ .mD0 hr q = true →
    ∃ q', ((some q1).bind (stepL 1)).bind (stepL 0) = some q' ∧
      validQ (hubOfBitB hr) nr q' = true := by
  decide

private theorem invL_step_D0_0 {l : List (Fin 2)} {hr nr : Fin 2}
    (hL : InvL .mD0 hr l) (hl1 : (pop l).1 = 0) :
    InvL (hubOfBitB hr) nr (0 :: 1 :: (pop l).2) := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q1, hq1, hst1⟩ := runDFA_pop l hq
  rw [hl1] at hst1
  obtain ⟨q', hq', hv'⟩ := dfa_step_D0_0 hr nr q q1 hst1 hv
  exact ⟨q', by simpa [runDFA, hq1] using hq', hv'⟩

private theorem dfa_step_D0_10 : ∀ (hr nr : Fin 2) (q q1 q2 : Fin 9),
    stepL 1 q1 = some q → stepL 0 q2 = some q1 → validQ .mD0 hr q = true →
    ∃ q', (((some q2).bind (stepL 1)).bind (stepL 0)).bind (stepL 0) = some q' ∧
      validQ (hubOfBitB hr) nr q' = true := by
  decide

private theorem invL_step_D0_10 {l : List (Fin 2)} {hr nr : Fin 2}
    (hL : InvL .mD0 hr l) (hl1 : (pop l).1 = 1) (hl2 : (pop (pop l).2).1 = 0) :
    InvL (hubOfBitB hr) nr (0 :: 0 :: 1 :: (pop (pop l).2).2) := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q1, hq1, hst1⟩ := runDFA_pop l hq
  obtain ⟨q2, hq2, hst2⟩ := runDFA_pop (pop l).2 hq1
  rw [hl1] at hst1
  rw [hl2] at hst2
  obtain ⟨q', hq', hv'⟩ := dfa_step_D0_10 hr nr q q1 q2 hst1 hst2 hv
  exact ⟨q', by simpa [runDFA, hq2] using hq', hv'⟩

private theorem dfa_step_D0_11 : ∀ (hr b3 : Fin 2) (q q1 q2 q3 : Fin 9),
    stepL 1 q1 = some q → stepL 1 q2 = some q1 → stepL b3 q3 = some q2 →
    validQ .mD0 hr q = true → validQ (hubOfBitD b3) 0 q3 = true := by
  decide

private theorem invL_step_D0_11 {l : List (Fin 2)} {hr : Fin 2}
    (hL : InvL .mD0 hr l) (hl1 : (pop l).1 = 1) (hl2 : (pop (pop l).2).1 = 1) :
    let l3 := pop (pop (pop l).2).2
    InvL (hubOfBitD l3.1) 0 l3.2 := by
  intro l3
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q1, hq1, hst1⟩ := runDFA_pop l hq
  obtain ⟨q2, hq2, hst2⟩ := runDFA_pop (pop l).2 hq1
  obtain ⟨q3, hq3, hst3⟩ := runDFA_pop (pop (pop l).2).2 hq2
  rw [hl1] at hst1
  rw [hl2] at hst2
  exact ⟨q3, hq3, dfa_step_D0_11 hr l3.1 q q1 q2 q3 hst1 hst2 hst3 hv⟩

private theorem dfa_step_B1 : ∀ (hr nr : Fin 2) (q : Fin 9),
    validQ .mB1 hr q = true →
    ∃ q', (some q).bind (stepL 0) = some q' ∧ validQ (hubOfBitB hr) nr q' = true := by
  decide

private theorem invL_step_B1 {l : List (Fin 2)} {hr nr : Fin 2}
    (hL : InvL .mB1 hr l) :
    InvL (hubOfBitB hr) nr (0 :: l) := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q', hq', hv'⟩ := dfa_step_B1 hr nr q hv
  exact ⟨q', by simpa [runDFA, hq] using hq', hv'⟩

private theorem dfa_step_B0_0 : ∀ (b2 nr : Fin 2) (q : Fin 9),
    validQ .mB0 0 q = true →
    ∃ q', ((some q).bind (stepL 1)).bind (stepL 1) = some q' ∧
      validQ (hubOfBitD b2) nr q' = true := by
  decide

private theorem invL_step_B0_0 {l : List (Fin 2)} {b2 nr : Fin 2}
    (hL : InvL .mB0 0 l) :
    InvL (hubOfBitD b2) nr (1 :: 1 :: l) := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q', hq', hv'⟩ := dfa_step_B0_0 b2 nr q hv
  exact ⟨q', by simpa [runDFA, hq] using hq', hv'⟩

private theorem dfa_step_B0_110 : ∀ (b4 nr : Fin 2) (q : Fin 9),
    validQ .mB0 1 q = true →
    ∃ q', ((((some q).bind (stepL 1)).bind (stepL 1)).bind (stepL 0)).bind (stepL 1) =
        some q' ∧ validQ (hubOfBitB b4) nr q' = true := by
  decide

private theorem invL_step_B0_110 {l : List (Fin 2)} {b4 nr : Fin 2}
    (hL : InvL .mB0 1 l) :
    InvL (hubOfBitB b4) nr (1 :: 0 :: 1 :: 1 :: l) := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q', hq', hv'⟩ := dfa_step_B0_110 b4 nr q hv
  exact ⟨q', by simpa [runDFA, hq] using hq', hv'⟩

private theorem dfa_step_B0_111 : ∀ (b4 nr : Fin 2) (q : Fin 9),
    validQ .mB0 1 q = true →
    ∃ q', ((((some q).bind (stepL 1)).bind (stepL 1)).bind (stepL 1)).bind (stepL 0) =
        some q' ∧ validQ (hubOfBitB b4) nr q' = true := by
  decide

private theorem invL_step_B0_111 {l : List (Fin 2)} {b4 nr : Fin 2}
    (hL : InvL .mB0 1 l) :
    InvL (hubOfBitB b4) nr (0 :: 1 :: 1 :: 1 :: l) := by
  obtain ⟨q, hq, hv⟩ := hL
  obtain ⟨q', hq', hv'⟩ := dfa_step_B0_111 b4 nr q hv
  exact ⟨q', by simpa [runDFA, hq] using hq', hv'⟩

-- ============================================================================
-- 4. Interior Hub Stepper (`stepHub`) & Soundness (`stepHub_sound`)
-- ============================================================================

inductive HubOut where
  | halt
  | step (m : HubMode) (l r : List (Fin 2))

def evalHubCfg (m : HubMode) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  match m with
  | .mD0 => mkCfg stD 0 l r
  | .mD1 => mkCfg stD 1 l r
  | .mB0 => mkCfg stB 0 l r
  | .mB1 => mkCfg stB 1 l r

def stepHub (m : HubMode) (l r : List (Fin 2)) : HubOut :=
  match m with
  | .mD1 =>
      let p := pop l
      .step (hubOfBitD p.1) (trim p.2) (trim (0 :: r))
  | .mD0 =>
      let p1 := pop l
      if p1.1 = 0 then
        let pr := pop r
        .step (hubOfBitB pr.1) (trim (0 :: 1 :: p1.2)) (trim pr.2)
      else
        let p2 := pop p1.2
        if p2.1 = 0 then
          let pr := pop r
          .step (hubOfBitB pr.1) (trim (0 :: 0 :: 1 :: p2.2)) (trim pr.2)
        else
          let p3 := pop p2.2
          .step (hubOfBitD p3.1) (trim p3.2) (trim (0 :: 1 :: 1 :: r))
  | .mB1 =>
      let pr := pop r
      .step (hubOfBitB pr.1) (trim (0 :: l)) (trim pr.2)
  | .mB0 =>
      let pr1 := pop r
      let pr2 := pop pr1.2
      if pr1.1 = 0 then
        .step (hubOfBitD pr2.1) (trim (1 :: 1 :: l)) (trim pr2.2)
      else if pr2.1 = 0 then
        .halt
      else
        let pr3 := pop pr2.2
        let pr4 := pop pr3.2
        if pr3.1 = 0 then
          .step (hubOfBitB pr4.1) (trim (1 :: 0 :: 1 :: 1 :: l)) (trim pr4.2)
        else
          .step (hubOfBitB pr4.1) (trim (0 :: 1 :: 1 :: 1 :: l)) (trim pr4.2)

private theorem pop_fst_trim (xs : List (Fin 2)) : (pop (trim xs)).1 = (pop xs).1 := by
  have h := congrArg ListBlank.head (append_trim xs)
  rw [append_eq_cons_pop (trim xs), append_eq_cons_pop xs] at h
  simpa only [Turing.ListBlank.head_cons] using h

private theorem invL_trim {m : HubMode} {hr : Fin 2} {l : List (Fin 2)}
    (h : InvL m hr l) : InvL m hr (trim l) := by
  obtain ⟨q, hq, hv⟩ := h
  exact ⟨q, by rwa [runDFA_trim], hv⟩

private theorem evalHubCfg_hubOfBitD (b : Fin 2) (l r : List (Fin 2)) :
    evalHubCfg (hubOfBitD b) l r = mkCfg stD b l r := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

private theorem evalHubCfg_hubOfBitB (b : Fin 2) (l r : List (Fin 2)) :
    evalHubCfg (hubOfBitB b) l r = mkCfg stB b l r := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

private theorem stepHub_sound (m : HubMode) (l r : List (Fin 2))
    (hL : InvL m (pop r).1 l) :
    match stepHub m l r with
    | .halt => ∃ cfg', ((evalHubCfg m l r) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
    | .step m' l' r' =>
        ((evalHubCfg m l r) [target_tm]⊢⁺ evalHubCfg m' l' r') ∧
          InvL m' (pop r').1 l' := by
  cases m with
  | mD1 =>
      dsimp only [stepHub]
      refine ⟨?_, ?_⟩
      · rw [evalHubCfg_hubOfBitD, mkCfg_trim]
        exact ReachesIn.to_plus (by omega) (reach_D1_step l r)
      · rw [pop_fst_trim]
        exact invL_trim (invL_step_D1 hL)
  | mD0 =>
      dsimp only [stepHub]
      by_cases hl1 : (pop l).1 = 0
      · rw [if_pos hl1]
        refine ⟨?_, ?_⟩
        · rw [evalHubCfg_hubOfBitB, mkCfg_trim]
          exact ReachesIn.to_plus (by omega) (reach_D0_0 l r hl1)
        · exact invL_trim (invL_step_D0_0 hL hl1)
      · rw [if_neg hl1]
        have hl11 : (pop l).1 = 1 := fin2_eq_one_of_ne_zero hl1
        by_cases hl2 : (pop (pop l).2).1 = 0
        · rw [if_pos hl2]
          refine ⟨?_, ?_⟩
          · rw [evalHubCfg_hubOfBitB, mkCfg_trim]
            exact ReachesIn.to_plus (by omega) (reach_D0_10 l r hl11 hl2)
          · exact invL_trim (invL_step_D0_10 hL hl11 hl2)
        · rw [if_neg hl2]
          have hl21 : (pop (pop l).2).1 = 1 := fin2_eq_one_of_ne_zero hl2
          refine ⟨?_, ?_⟩
          · rw [evalHubCfg_hubOfBitD, mkCfg_trim]
            exact ReachesIn.to_plus (by omega) (reach_D0_11 l r hl11 hl21)
          · rw [pop_fst_trim]
            exact invL_trim (invL_step_D0_11 hL hl11 hl21)
  | mB1 =>
      dsimp only [stepHub]
      refine ⟨?_, ?_⟩
      · rw [evalHubCfg_hubOfBitB, mkCfg_trim]
        exact ReachesIn.to_plus (by omega) (reach_B1_step l r)
      · exact invL_trim (invL_step_B1 hL)
  | mB0 =>
      dsimp only [stepHub]
      by_cases hr1 : (pop r).1 = 0
      · rw [if_pos hr1]
        rw [hr1] at hL
        refine ⟨?_, ?_⟩
        · rw [evalHubCfg_hubOfBitD, mkCfg_trim]
          exact ReachesIn.to_plus (by omega) (reach_B0_0 l r hr1)
        · exact invL_trim (invL_step_B0_0 hL)
      · rw [if_neg hr1]
        have hr11 : (pop r).1 = 1 := fin2_eq_one_of_ne_zero hr1
        rw [hr11] at hL
        by_cases hr2 : (pop (pop r).2).1 = 0
        · rw [if_pos hr2]
          exact halt_B0_10 l r hr11 hr2
        · rw [if_neg hr2]
          have hr21 : (pop (pop r).2).1 = 1 := fin2_eq_one_of_ne_zero hr2
          by_cases hr3 : (pop (pop (pop r).2).2).1 = 0
          · rw [if_pos hr3]
            refine ⟨?_, ?_⟩
            · rw [evalHubCfg_hubOfBitB, mkCfg_trim]
              exact ReachesIn.to_plus (by omega) (reach_B0_110 l r hr11 hr21 hr3)
            · exact invL_trim (invL_step_B0_110 hL)
          · rw [if_neg hr3]
            have hr31 : (pop (pop (pop r).2).2).1 = 1 := fin2_eq_one_of_ne_zero hr3
            refine ⟨?_, ?_⟩
            · rw [evalHubCfg_hubOfBitB, mkCfg_trim]
              exact ReachesIn.to_plus (by omega) (reach_B0_111 l r hr11 hr21 hr31)
            · exact invL_trim (invL_step_B0_111 hL)

-- ============================================================================
-- 5. Era-Return Contraction (`era_return_aux`)
-- ============================================================================

private theorem close_at_r_nil (m : HubMode) (l : List (Fin 2))
    (hL : InvL m 0 l) (hneD1 : m ≠ .mD1) :
    ∃ cfg', ((evalHubCfg m l []) [target_tm]⊢* cfg') ∧
      ∃ s', ValidSeg s' ∧ cfg' = evalCfg s' := by
  cases m with
  | mD0 =>
      have heq : evalCfg (mkSegState .D0 (toToks l) []) = evalHubCfg .mD0 l [] := by
        simp [evalCfg_mkSegState, expand_toToks, expand, evalHubCfg]
      refine ⟨evalHubCfg .mD0 l [], ReachesStar.refl target_tm _,
        mkSegState .D0 (toToks l) [], ?_, heq.symm⟩
      simp only [ValidSeg, ValidD0, mkSegState, expand_restoreL_splitBotOnes,
        expand_toToks, expand]
      exact ⟨hL, trivial⟩
  | mD1 => exact absurd rfl hneD1
  | mB0 =>
      have heq : evalCfg (mkSegState .B0 (toToks l) []) = evalHubCfg .mB0 l [] := by
        simp [evalCfg_mkSegState, expand_toToks, expand, evalHubCfg]
      refine ⟨evalHubCfg .mB0 l [], ReachesStar.refl target_tm _,
        mkSegState .B0 (toToks l) [], ?_, heq.symm⟩
      simp only [ValidSeg, ValidB0, mkSegState, expand_restoreL_splitBotOnes,
        expand_toToks, expand, pop]
      exact ⟨hL, Or.inl trivial⟩
  | mB1 =>
      have h1 := reach_B1_step l []
      have hL' : InvL .mB0 0 (0 :: l) := invL_step_B1 hL
      have heq : evalCfg (mkSegState .B0 (toToks (0 :: l)) []) = mkCfg stB 0 (0 :: l) [] := by
        simp [evalCfg_mkSegState, expand_toToks, expand]
      refine ⟨mkCfg stB 0 (0 :: l) [], h1.to_star,
        mkSegState .B0 (toToks (0 :: l)) [], ?_, heq.symm⟩
      simp only [ValidSeg, ValidB0, mkSegState, expand_restoreL_splitBotOnes,
        expand_toToks, expand, pop]
      exact ⟨hL', Or.inl trivial⟩

private theorem stepPlus_stepStar_trans {c1 c2 c3 : Cfg (Fin 2) (Fin 6)}
    (h1 : c1 [target_tm]⊢⁺ c2) (h2 : c2 [target_tm]⊢* c3) :
    c1 [target_tm]⊢⁺ c3 := by
  rcases h1 with ⟨n1, hn1, hr1⟩
  rcases h2 with ⟨n2, hr2⟩
  exact ⟨n1 + n2, by omega, Counter.multiStep_trans target_tm c1 c2 c3 n1 n2 hr1 hr2⟩

private theorem pushTrim_length_le (b : Fin 2) (xs : List (Fin 2)) :
    (pushTrim b xs).length ≤ xs.length + 1 := by
  cases xs with
  | nil =>
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> simp [pushTrim]
  | cons _ _ => simp [pushTrim]

private theorem trim_length_le : ∀ xs : List (Fin 2), (trim xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | b :: xs =>
      Nat.le_trans (pushTrim_length_le b (trim xs)) (Nat.succ_le_succ (trim_length_le xs))

private theorem pushTrim_idem (b : Fin 2) (xs : List (Fin 2)) (h : trim xs = xs) :
    trim (pushTrim b xs) = pushTrim b xs := by
  cases xs with
  | nil =>
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;> rfl
  | cons y ys =>
      change pushTrim b (trim (y :: ys)) = b :: y :: ys
      rw [h]
      rfl

private theorem trim_idem : ∀ xs : List (Fin 2), trim (trim xs) = trim xs
  | [] => rfl
  | b :: xs => by
      simp only [trim]
      exact pushTrim_idem b (trim xs) (trim_idem xs)

private theorem evalHubCfg_trim_r (m : HubMode) (l r : List (Fin 2)) :
    evalHubCfg m l (trim r) = evalHubCfg m l r := by
  cases m <;> simp [evalHubCfg, mkCfg, append_trim]

private theorem trim_zero_cons_ne_nil {r : List (Fin 2)} (hr : trim r ≠ []) :
    trim (0 :: r) ≠ [] := by
  simp only [trim]
  rcases htr : trim r with _ | ⟨y, ys⟩
  · exact absurd htr hr
  · simp [pushTrim]

private theorem trim_011_cons_ne_nil (r : List (Fin 2)) :
    trim (0 :: 1 :: 1 :: r) ≠ [] := by
  simp only [trim]
  rcases trim r with _ | ⟨y, ys⟩ <;> simp [pushTrim]

private theorem hubOfBitB_ne_mD1 (b : Fin 2) : hubOfBitB b ≠ .mD1 := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> decide

private theorem finish_b_step {c0 : Cfg (Fin 2) (Fin 6)} (b : Fin 2) (l' r' : List (Fin 2))
    (hplus : c0 [target_tm]⊢⁺ evalHubCfg (hubOfBitB b) l' (trim r'))
    (hL' : InvL (hubOfBitB b) (pop (trim r')).1 l')
    (hcont : trim r' ≠ [] →
      SegStepOut target_tm ValidSeg evalCfg (evalHubCfg (hubOfBitB b) l' (trim r'))) :
    SegStepOut target_tm ValidSeg evalCfg c0 := by
  by_cases hr' : trim r' = []
  · rw [hr'] at hplus hL'
    obtain ⟨cfg', hstar, hs'⟩ :=
      close_at_r_nil (hubOfBitB b) l' (by simpa [pop] using hL') (hubOfBitB_ne_mD1 b)
    exact ⟨cfg', stepPlus_stepStar_trans hplus hstar, Or.inl hs'⟩
  · exact SegStepOut.trans hplus (hcont hr')

private theorem passD_return
    (hB : ∀ (b : Fin 2) (l r : List (Fin 2)),
      trim r ≠ [] → InvL (hubOfBitB b) (pop r).1 l →
      SegStepOut target_tm ValidSeg evalCfg (evalHubCfg (hubOfBitB b) l r)) :
    ∀ (N : ℕ) (isD1 : Bool) (l r : List (Fin 2)),
      2 * l.length + (if isD1 then 1 else 0) = N →
      trim r ≠ [] →
      InvL (if isD1 then .mD1 else .mD0) (pop r).1 l →
      SegStepOut target_tm ValidSeg evalCfg (evalHubCfg (if isD1 then .mD1 else .mD0) l r) := by
  intro N
  refine Nat.strongRecOn N (fun N ih isD1 l r hN hr hL => ?_)
  cases isD1 with
  | true =>
      have hsnd := stepHub_sound .mD1 l r hL
      dsimp only [stepHub] at hsnd
      obtain ⟨hplus, hL'⟩ := hsnd
      cases l with
      | nil =>
          dsimp only [pop, hubOfBitD, ↓reduceIte, trim] at hplus hL'
          have hlt : 2 * ([] : List (Fin 2)).length + (if false = true then 1 else 0) < N := by
            simp only [List.length_nil, ↓reduceIte, Bool.false_eq_true] at hN ⊢; omega
          exact SegStepOut.trans hplus
            (ih _ hlt false [] (trim (0 :: r)) rfl
              (by rw [trim_idem]; exact trim_zero_cons_ne_nil hr) hL')
      | cons b0 ls =>
          dsimp only [pop] at hplus hL'
          have hle := trim_length_le ls
          have hb0 : b0 = 0 ∨ b0 = 1 := by omega
          rcases hb0 with rfl | rfl
          · dsimp only [hubOfBitD, ↓reduceIte] at hplus hL'
            have hlt : 2 * (trim ls).length + (if false = true then 1 else 0) < N := by
              simp only [List.length_cons, ↓reduceIte, Bool.false_eq_true] at hN ⊢; omega
            exact SegStepOut.trans hplus
              (ih _ hlt false (trim ls) (trim (0 :: r)) rfl
                (by rw [trim_idem]; exact trim_zero_cons_ne_nil hr) hL')
          · have hd : hubOfBitD 1 = .mD1 := rfl
            rw [hd] at hplus hL'
            have hlt : 2 * (trim ls).length + (if true = true then 1 else 0) < N := by
              simp only [List.length_cons, ↓reduceIte] at hN ⊢; omega
            exact SegStepOut.trans hplus
              (ih _ hlt true (trim ls) (trim (0 :: r)) rfl
                (by rw [trim_idem]; exact trim_zero_cons_ne_nil hr) hL')
  | false =>
      have hsnd := stepHub_sound .mD0 l r hL
      dsimp only [stepHub] at hsnd
      by_cases hl1 : (pop l).1 = 0
      · rw [if_pos hl1] at hsnd
        obtain ⟨hplus, hL'⟩ := hsnd
        exact finish_b_step (pop r).1 (trim (0 :: 1 :: (pop l).2)) (pop r).2 hplus hL'
          (fun hr' => hB (pop r).1 _ (trim (pop r).2) (by rwa [trim_idem]) hL')
      · rw [if_neg hl1] at hsnd
        by_cases hl2 : (pop (pop l).2).1 = 0
        · rw [if_pos hl2] at hsnd
          obtain ⟨hplus, hL'⟩ := hsnd
          exact finish_b_step (pop r).1 (trim (0 :: 0 :: 1 :: (pop (pop l).2).2)) (pop r).2
            hplus hL' (fun hr' => hB (pop r).1 _ (trim (pop r).2) (by rwa [trim_idem]) hL')
        · rw [if_neg hl2] at hsnd
          obtain ⟨hplus, hL'⟩ := hsnd
          rcases l with _ | ⟨b1, _ | ⟨b2, ls2⟩⟩
          · exact absurd rfl hl1
          · exact absurd rfl hl2
          · set p3 := pop ls2
            change (_ [target_tm]⊢⁺ evalHubCfg (hubOfBitD p3.1) (trim p3.2) _) at hplus
            change InvL (hubOfBitD p3.1) _ (trim p3.2) at hL'
            have hle3 : p3.2.length ≤ ls2.length := by
              cases ls2 <;> simp [p3, pop]
            have hle_tr : (trim p3.2).length ≤ ls2.length :=
              Nat.le_trans (trim_length_le p3.2) hle3
            have hp3 : p3.1 = 0 ∨ p3.1 = 1 := by omega
            rcases hp3 with hp30 | hp31
            · rw [hp30] at hplus hL'
              have hd0 : hubOfBitD 0 = .mD0 := rfl
              rw [hd0] at hplus hL'
              have hlt : 2 * (trim p3.2).length + (if false = true then 1 else 0) < N := by
                simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] at hN ⊢; omega
              exact SegStepOut.trans hplus
                (ih _ hlt false (trim p3.2) (trim (0 :: 1 :: 1 :: r)) rfl
                  (by rw [trim_idem]; exact trim_011_cons_ne_nil r) hL')
            · rw [hp31] at hplus hL'
              have hd : hubOfBitD 1 = .mD1 := rfl
              rw [hd] at hplus hL'
              have hlt : 2 * (trim p3.2).length + (if true = true then 1 else 0) < N := by
                simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] at hN ⊢; omega
              exact SegStepOut.trans hplus
                (ih _ hlt true (trim p3.2) (trim (0 :: 1 :: 1 :: r)) rfl
                  (by rw [trim_idem]; exact trim_011_cons_ne_nil r) hL')

private theorem passB_return
    (hB0Zero : ∀ (b2 : Fin 2) (l r2 : List (Fin 2)),
      trim (0 :: b2 :: r2) ≠ [] →
      InvL .mB0 0 l →
      SegStepOut target_tm ValidSeg evalCfg
        (evalHubCfg (hubOfBitD b2) (trim (1 :: 1 :: l)) (trim r2))) :
    ∀ (N : ℕ) (b : Fin 2) (l rt : List (Fin 2)),
      rt.length = N →
      trim rt = rt →
      rt ≠ [] →
      InvL (hubOfBitB b) (pop rt).1 l →
      SegStepOut target_tm ValidSeg evalCfg (evalHubCfg (hubOfBitB b) l rt) := by
  intro N
  refine Nat.strongRecOn N (fun N ih b l rt hN htr hne hL => ?_)
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · change InvL .mB0 (pop rt).1 l at hL
    change SegStepOut target_tm ValidSeg evalCfg (evalHubCfg .mB0 l rt)
    rcases rt with _ | ⟨b1, rs1⟩
    · exact absurd rfl hne
    · have hsnd := stepHub_sound .mB0 l (b1 :: rs1) hL
      dsimp only [stepHub] at hsnd
      by_cases hr1 : (pop (b1 :: rs1)).1 = 0
      · rw [if_pos hr1] at hsnd
        obtain ⟨hplus, _⟩ := hsnd
        have hb1 : b1 = 0 := hr1
        subst hb1
        rcases rs1 with _ | ⟨b2, r2⟩
        · simp [trim, pushTrim] at htr
        · dsimp only [pop] at hplus
          have hne0 : trim (0 :: b2 :: r2) ≠ [] := by
            rw [htr]; simp
          have hL0 : InvL .mB0 0 l := by simpa [pop] using hL
          exact SegStepOut.trans hplus (hB0Zero b2 l r2 hne0 hL0)
      · rw [if_neg hr1] at hsnd
        by_cases hr2 : (pop (pop (b1 :: rs1)).2).1 = 0
        · rw [if_pos hr2] at hsnd
          obtain ⟨cfg', hplus, hnone⟩ := hsnd
          exact SegStepOut.halt hplus hnone
        · rw [if_neg hr2] at hsnd
          rcases rs1 with _ | ⟨b2, rs2⟩
          · exact absurd rfl hr2
          · set r4 := pop (pop rs2).2
            have hr4_le : r4.2.length ≤ rs2.length := by
              rcases rs2 with _ | ⟨_, _ | ⟨_, _⟩⟩
              · simp [r4, pop]
              · simp [r4, pop]
              · simp [r4, pop]; omega
            have htr4_lt : (trim r4.2).length < N := by
              have h1 := Nat.le_trans (trim_length_le r4.2) hr4_le
              simp only [List.length_cons] at hN
              omega
            by_cases hr3 : (pop (pop (pop (b1 :: b2 :: rs2)).2).2).1 = 0
            · rw [if_pos hr3] at hsnd
              obtain ⟨hplus, hL'⟩ := hsnd
              change (_ [target_tm]⊢⁺ evalHubCfg (hubOfBitB r4.1) _ (trim r4.2)) at hplus
              change InvL (hubOfBitB r4.1) (pop (trim r4.2)).1 _ at hL'
              exact finish_b_step r4.1 (trim (1 :: 0 :: 1 :: 1 :: l)) r4.2 hplus hL'
                (fun hne4 => ih _ htr4_lt r4.1 _ (trim r4.2) rfl (trim_idem r4.2) hne4 hL')
            · rw [if_neg hr3] at hsnd
              obtain ⟨hplus, hL'⟩ := hsnd
              change (_ [target_tm]⊢⁺ evalHubCfg (hubOfBitB r4.1) _ (trim r4.2)) at hplus
              change InvL (hubOfBitB r4.1) (pop (trim r4.2)).1 _ at hL'
              exact finish_b_step r4.1 (trim (0 :: 1 :: 1 :: 1 :: l)) r4.2 hplus hL'
                (fun hne4 => ih _ htr4_lt r4.1 _ (trim r4.2) rfl (trim_idem r4.2) hne4 hL')
  · change InvL .mB1 (pop rt).1 l at hL
    change SegStepOut target_tm ValidSeg evalCfg (evalHubCfg .mB1 l rt)
    rcases rt with _ | ⟨b1, rs1⟩
    · exact absurd rfl hne
    · have hsnd := stepHub_sound .mB1 l (b1 :: rs1) hL
      dsimp only [stepHub, pop] at hsnd
      obtain ⟨hplus, hL'⟩ := hsnd
      have htr1_lt : (trim rs1).length < N := by
        have h1 := trim_length_le rs1
        simp only [List.length_cons] at hN
        omega
      exact finish_b_step b1 (trim (0 :: l)) rs1 hplus hL'
        (fun hne1 => ih _ htr1_lt b1 _ (trim rs1) rfl (trim_idem rs1) hne1 hL')

-- ============================================================================
-- 5b. Finite-Box Termination (`stepBox`, `runB`, `iterRB_pow4`, `stepFrontier`)
-- ============================================================================

private theorem evalHubCfg_trim_l (m : HubMode) (l r : List (Fin 2)) :
    evalHubCfg m (trim l) r = evalHubCfg m l r := by
  cases m <;> simp [evalHubCfg, mkCfg, append_trim]

private theorem hubOfBitD_zero : hubOfBitD 0 = .mD0 := rfl
private theorem hubOfBitD_one : hubOfBitD 1 = .mD1 := rfl

private theorem d1_at_r_nil : ∀ (N : ℕ) (l : List (Fin 2)),
    l.length = N → trim l = l → InvL .mD1 0 l →
    SegStepOut target_tm ValidSeg evalCfg (evalHubCfg .mD1 l []) := by
  intro N
  refine Nat.strongRecOn N (fun N ih l hN htr hL => ?_)
  have hsnd := stepHub_sound .mD1 l [] (by simpa [pop] using hL)
  dsimp only [stepHub] at hsnd
  obtain ⟨hplus, hL'⟩ := hsnd
  have htr0 : trim [0] = [] := rfl
  rw [htr0] at hplus hL'
  rcases l with _ | ⟨b, ls⟩
  · dsimp only [pop] at hplus hL'
    rw [hubOfBitD_zero] at hplus hL'
    obtain ⟨cfg', hstar, hs'⟩ :=
      close_at_r_nil .mD0 (trim []) (by simpa [pop] using hL') (by decide)
    exact ⟨cfg', stepPlus_stepStar_trans hplus hstar, Or.inl hs'⟩
  · dsimp only [pop] at hplus hL'
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · rw [hubOfBitD_zero] at hplus hL'
      obtain ⟨cfg', hstar, hs'⟩ :=
        close_at_r_nil .mD0 (trim ls) (by simpa [pop] using hL') (by decide)
      exact ⟨cfg', stepPlus_stepStar_trans hplus hstar, Or.inl hs'⟩
    · rw [hubOfBitD_one] at hplus hL'
      have hlt : (trim ls).length < N := by
        have hle := trim_length_le ls
        simp only [List.length_cons] at hN
        omega
      exact SegStepOut.trans hplus
        (ih _ hlt (trim ls) rfl (trim_idem ls) (by simpa [pop] using hL'))

private def stOfHub : HubMode → Fin 6
  | .mD0 | .mD1 => stD
  | .mB0 | .mB1 => stB

private def headOfHub : HubMode → Fin 2
  | .mD0 | .mB0 => 0
  | .mD1 | .mB1 => 1

@[simp]
private theorem stOfHub_hubOfBitD (b : Fin 2) : stOfHub (hubOfBitD b) = stD := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

@[simp]
private theorem headOfHub_hubOfBitD (b : Fin 2) : headOfHub (hubOfBitD b) = b := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

@[simp]
private theorem stOfHub_hubOfBitB (b : Fin 2) : stOfHub (hubOfBitB b) = stB := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

@[simp]
private theorem headOfHub_hubOfBitB (b : Fin 2) : headOfHub (hubOfBitB b) = b := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

private def stepBox (q : Fin 6) (l : ListBlank (Fin 2)) :
    List (Fin 2) → Option (Fin 6 × ListBlank (Fin 2) × List (Fin 2))
  | [] => none
  | h :: rs =>
    match target_tm q h with
    | some (some nq, Stmt.write w Dir.left) =>
        some (nq, l.tail, l.head :: w :: rs)
    | some (some nq, Stmt.write w Dir.right) =>
        match rs with
        | [] => none
        | h' :: rs' => some (nq, ListBlank.cons w l, h' :: rs')
    | _ => none

private def stepBoxN : ℕ → Fin 6 → ListBlank (Fin 2) → List (Fin 2) →
    Option (Fin 6 × ListBlank (Fin 2) × List (Fin 2))
  | 0, q, l, rBox => some (q, l, rBox)
  | n + 1, q, l, rBox =>
    match stepBox q l rBox with
    | none => none
    | some (q', l', rBox') => stepBoxN n q' l' rBox'

private theorem stepBoxN_add : ∀ (a b : ℕ) (q : Fin 6) (l : ListBlank (Fin 2)) (rBox : List (Fin 2)),
    stepBoxN (a + b) q l rBox =
      match stepBoxN a q l rBox with
      | none => none
      | some (q', l', rBox') => stepBoxN b q' l' rBox'
  | 0, b, q, l, rBox => by simp [stepBoxN]
  | a + 1, b, q, l, rBox => by
    rw [Nat.succ_add]
    simp only [stepBoxN]
    rcases stepBox q l rBox with _ | ⟨q1, l1, r1⟩
    · rfl
    · exact stepBoxN_add a b q1 l1 r1

private theorem trim_cons_ne_nil {b : Fin 2} {xs : List (Fin 2)} (h : trim xs ≠ []) :
    trim (b :: xs) ≠ [] := by
  simp only [trim]
  rcases hx : trim xs with _ | ⟨y, ys⟩
  · exact absurd hx h
  · simp [pushTrim]

private theorem trim_tail_of_ne_nil {b : Fin 2} {rs : List (Fin 2)}
    (htr : trim (b :: rs) = b :: rs) (hne : trim rs ≠ []) : trim rs = rs := by
  simp only [trim] at htr
  rcases h : trim rs with _ | ⟨y, ys⟩
  · exact absurd h hne
  · rw [h] at htr
    simp only [pushTrim, List.cons.injEq] at htr
    exact htr.2

private theorem lb_head_append (xs : List (Fin 2)) :
    (ListBlank.append xs default).head = (pop xs).1 := by
  rw [append_eq_cons_pop xs, ListBlank.head_cons]

private theorem lb_tail_append (xs : List (Fin 2)) :
    (ListBlank.append xs default).tail = ListBlank.append (pop xs).2 default := by
  rw [append_eq_cons_pop xs, ListBlank.tail_cons]

private theorem stepHub_stepBox (m m' : HubMode) (l rt l' rt' : List (Fin 2))
    (htr : trim rt = rt) (hne : rt ≠ []) (hne' : rt' ≠ [])
    (hstep : stepHub m l rt = .step m' l' rt') :
    ∃ c : ℕ, 1 ≤ c ∧
      stepBoxN c (stOfHub m) (ListBlank.append l default) (headOfHub m :: rt) =
        some (stOfHub m', ListBlank.append l' default, headOfHub m' :: rt') := by
  cases m with
  | mD1 =>
      simp only [stepHub, HubOut.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      refine ⟨1, by omega, ?_⟩
      have htr0 : trim (0 :: rt) = 0 :: rt := by
        simp only [trim]
        rw [htr]
        rcases rt with _ | ⟨y, ys⟩
        · exact absurd rfl hne
        · rfl
      rw [stOfHub_hubOfBitD, headOfHub_hubOfBitD, append_trim, htr0]
      change stepBoxN 1 stD (ListBlank.append l default) (1 :: rt) = _
      simp only [stepBoxN, stepBox, target_tm, lb_head_append, lb_tail_append]
  | mD0 =>
      dsimp only [stepHub] at hstep
      by_cases hl1 : (pop l).1 = 0
      · rw [if_pos hl1] at hstep
        simp only [HubOut.step.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        rcases rt with _ | ⟨b1, rs1⟩
        · exact absurd rfl hne
        · dsimp only [pop] at hne'
          have hrs1_tr : trim rs1 = rs1 := trim_tail_of_ne_nil htr hne'
          rcases rs1 with _ | ⟨b2, rs2⟩
          · exact absurd rfl hne'
          · refine ⟨3, by omega, ?_⟩
            dsimp only [pop]
            rw [stOfHub_hubOfBitB, headOfHub_hubOfBitB, append_trim, hrs1_tr]
            change stepBoxN 3 stD (ListBlank.append l default) (0 :: b1 :: b2 :: rs2) = _
            simp only [stepBoxN, stepBox, target_tm,
              lb_head_append, lb_tail_append, hl1,
              ListBlank.head_cons, ListBlank.tail_cons, ListBlank.append]
            rfl
      · rw [if_neg hl1] at hstep
        have hl11 : (pop l).1 = 1 := fin2_eq_one_of_ne_zero hl1
        by_cases hl2 : (pop (pop l).2).1 = 0
        · rw [if_pos hl2] at hstep
          simp only [HubOut.step.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          rcases rt with _ | ⟨b1, rs1⟩
          · exact absurd rfl hne
          · dsimp only [pop] at hne'
            have hrs1_tr : trim rs1 = rs1 := trim_tail_of_ne_nil htr hne'
            rcases rs1 with _ | ⟨b2, rs2⟩
            · exact absurd rfl hne'
            · refine ⟨5, by omega, ?_⟩
              dsimp only [pop]
              rw [stOfHub_hubOfBitB, headOfHub_hubOfBitB, append_trim, hrs1_tr]
              change stepBoxN 5 stD (ListBlank.append l default) (0 :: b1 :: b2 :: rs2) = _
              simp only [stepBoxN, stepBox, target_tm,
                lb_head_append, lb_tail_append, hl11, hl2,
                ListBlank.head_cons, ListBlank.tail_cons, ListBlank.append]
              rfl
        · rw [if_neg hl2] at hstep
          have hl21 : (pop (pop l).2).1 = 1 := fin2_eq_one_of_ne_zero hl2
          simp only [HubOut.step.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          have htr3 : trim (0 :: 1 :: 1 :: rt) = 0 :: 1 :: 1 :: rt := by
            rcases rt with _ | ⟨y, ys⟩
            · exact absurd rfl hne
            · change pushTrim 0 (pushTrim 1 (pushTrim 1 (trim (y :: ys)))) = _
              rw [htr]
              rfl
          refine ⟨3, by omega, ?_⟩
          rw [stOfHub_hubOfBitD, headOfHub_hubOfBitD, append_trim, htr3]
          change stepBoxN 3 stD (ListBlank.append l default) (0 :: rt) = _
          simp only [stepBoxN, stepBox, target_tm,
            lb_head_append, lb_tail_append, hl11, hl21]
  | mB1 =>
      simp only [stepHub, HubOut.step.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rcases rt with _ | ⟨b1, rs1⟩
      · exact absurd rfl hne
      · dsimp only [pop] at hne' ⊢
        have hrs1_tr : trim rs1 = rs1 := trim_tail_of_ne_nil htr hne'
        rcases rs1 with _ | ⟨b2, rs2⟩
        · exact absurd rfl hne'
        · refine ⟨1, by omega, ?_⟩
          rw [stOfHub_hubOfBitB, headOfHub_hubOfBitB, append_trim, hrs1_tr]
          change stepBoxN 1 stB (ListBlank.append l default) (1 :: b1 :: b2 :: rs2) = _
          simp only [stepBoxN, stepBox, target_tm, ListBlank.append]
  | mB0 =>
      dsimp only [stepHub] at hstep
      by_cases hr1 : (pop rt).1 = 0
      · rw [if_pos hr1] at hstep
        simp only [HubOut.step.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        rcases rt with _ | ⟨b1, _ | ⟨b2, r2⟩⟩
        · exact absurd rfl hne
        · dsimp only [pop] at hr1; subst hr1; simp [trim, pushTrim] at htr
        · dsimp only [pop] at hr1 hne' ⊢
          subst hr1
          have hne_b2 : trim (b2 :: r2) ≠ [] := trim_cons_ne_nil hne'
          have htr_b2 : trim (b2 :: r2) = b2 :: r2 := trim_tail_of_ne_nil htr hne_b2
          have htr_r2 : trim r2 = r2 := trim_tail_of_ne_nil htr_b2 hne'
          rcases r2 with _ | ⟨b3, r3⟩
          · exact absurd rfl hne'
          · refine ⟨2, by omega, ?_⟩
            rw [stOfHub_hubOfBitD, headOfHub_hubOfBitD, append_trim, htr_r2]
            change stepBoxN 2 stB (ListBlank.append l default) (0 :: 0 :: b2 :: b3 :: r3) = _
            simp only [stepBoxN, stepBox, target_tm, ListBlank.append]
      · rw [if_neg hr1] at hstep
        by_cases hr2 : (pop (pop rt).2).1 = 0
        · rw [if_pos hr2] at hstep; nomatch hstep
        · rw [if_neg hr2] at hstep
          rcases rt with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rs4⟩⟩⟩⟩
          · exact absurd rfl hne
          · exact absurd rfl hr2
          · split_ifs at hstep <;>
              simp only [HubOut.step.injEq] at hstep <;>
              rcases hstep with ⟨_, _, rfl⟩ <;> exact absurd rfl hne'
          · split_ifs at hstep <;>
              simp only [HubOut.step.injEq] at hstep <;>
              rcases hstep with ⟨_, _, rfl⟩ <;> exact absurd rfl hne'
          · dsimp only [pop] at hr1 hr2
            have hb1 : b1 = 1 := fin2_eq_one_of_ne_zero hr1
            have hb2 : b2 = 1 := fin2_eq_one_of_ne_zero hr2
            subst hb1; subst hb2
            change (if b3 = 0 then
                HubOut.step (hubOfBitB b4) (trim (1 :: 0 :: 1 :: 1 :: l)) (trim rs4)
              else
                HubOut.step (hubOfBitB b4) (trim (0 :: 1 :: 1 :: 1 :: l)) (trim rs4)) =
              HubOut.step m' l' rt' at hstep
            have hb3_or : b3 = 0 ∨ b3 = 1 := by omega
            rcases hb3_or with rfl | rfl
            · rw [if_pos rfl] at hstep
              simp only [HubOut.step.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              have hc4 : trim (b4 :: rs4) ≠ [] := trim_cons_ne_nil hne'
              have hc3 : trim (0 :: b4 :: rs4) ≠ [] := trim_cons_ne_nil hc4
              have hc2 : trim (1 :: 0 :: b4 :: rs4) ≠ [] := trim_cons_ne_nil hc3
              have ht2 := trim_tail_of_ne_nil htr hc2
              have ht3 := trim_tail_of_ne_nil ht2 hc3
              have ht4 := trim_tail_of_ne_nil ht3 hc4
              have htrs4 := trim_tail_of_ne_nil ht4 hne'
              rcases rs4 with _ | ⟨b5, rs5⟩
              · exact absurd rfl hne'
              · refine ⟨4, by omega, ?_⟩
                rw [stOfHub_hubOfBitB, headOfHub_hubOfBitB, append_trim, htrs4]
                change stepBoxN 4 stB (ListBlank.append l default) (0 :: 1 :: 1 :: 0 :: b4 :: b5 :: rs5) = _
                simp only [stepBoxN, stepBox, target_tm, ListBlank.append]
            · rw [if_neg (by decide)] at hstep
              simp only [HubOut.step.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              have hc4 : trim (b4 :: rs4) ≠ [] := trim_cons_ne_nil hne'
              have hc3 : trim (1 :: b4 :: rs4) ≠ [] := trim_cons_ne_nil hc4
              have hc2 : trim (1 :: 1 :: b4 :: rs4) ≠ [] := trim_cons_ne_nil hc3
              have ht2 := trim_tail_of_ne_nil htr hc2
              have ht3 := trim_tail_of_ne_nil ht2 hc3
              have ht4 := trim_tail_of_ne_nil ht3 hc4
              have htrs4 := trim_tail_of_ne_nil ht4 hne'
              rcases rs4 with _ | ⟨b5, rs5⟩
              · exact absurd rfl hne'
              · refine ⟨6, by omega, ?_⟩
                rw [stOfHub_hubOfBitB, headOfHub_hubOfBitB, append_trim, htrs4]
                change stepBoxN 6 stB (ListBlank.append l default) (0 :: 1 :: 1 :: 1 :: b4 :: b5 :: rs5) = _
                simp only [stepBoxN, stepBox, target_tm,
                  ListBlank.head_cons, ListBlank.tail_cons, ListBlank.append]

private theorem stepHub_trim_r_idem (m m' : HubMode) (l r l' r' : List (Fin 2))
    (h : stepHub m l r = .step m' l' r') : trim r' = r' := by
  cases m with
  | mD1 => simp only [stepHub, HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
  | mB1 => simp only [stepHub, HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
  | mD0 =>
      dsimp only [stepHub] at h
      by_cases h1 : (pop l).1 = 0
      · rw [if_pos h1] at h; simp only [HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
      · rw [if_neg h1] at h
        by_cases h2 : (pop (pop l).2).1 = 0
        · rw [if_pos h2] at h; simp only [HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
        · rw [if_neg h2] at h; simp only [HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
  | mB0 =>
      dsimp only [stepHub] at h
      by_cases h1 : (pop r).1 = 0
      · rw [if_pos h1] at h; simp only [HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
      · rw [if_neg h1] at h
        by_cases h2 : (pop (pop r).2).1 = 0
        · rw [if_pos h2] at h; nomatch h
        · rw [if_neg h2] at h
          by_cases h3 : (pop (pop (pop r).2).2).1 = 0
          · rw [if_pos h3] at h; simp only [HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _
          · rw [if_neg h3] at h; simp only [HubOut.step.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact trim_idem _

private theorem hub_return_of_stepBox_none :
    ∀ (K : ℕ) (m : HubMode) (l rt : List (Fin 2)),
      trim rt = rt →
      rt ≠ [] →
      InvL m (pop rt).1 l →
      stepBoxN K (stOfHub m) (ListBlank.append l default) (headOfHub m :: rt) = none →
      SegStepOut target_tm ValidSeg evalCfg (evalHubCfg m l rt) := by
  intro K
  refine Nat.strongRecOn K (fun K ih m l rt htr hne hL hbox => ?_)
  have hsnd := stepHub_sound m l rt hL
  rcases hsh : stepHub m l rt with _ | ⟨m', l', rt'⟩
  · rw [hsh] at hsnd
    obtain ⟨cfg', hplus, hnone⟩ := hsnd
    exact SegStepOut.halt hplus hnone
  · rw [hsh] at hsnd
    obtain ⟨hplus, hL'⟩ := hsnd
    by_cases hrt' : rt' = []
    · subst hrt'
      have hL0 : InvL m' 0 l' := by simpa [pop] using hL'
      by_cases hmD1 : m' = .mD1
      · subst hmD1
        rw [← evalHubCfg_trim_l .mD1 l' []] at hplus
        exact SegStepOut.trans hplus
          (d1_at_r_nil (trim l').length (trim l') rfl (trim_idem l') (invL_trim hL0))
      · obtain ⟨cfg', hstar, hs'⟩ := close_at_r_nil m' l' hL0 hmD1
        exact ⟨cfg', stepPlus_stepStar_trans hplus hstar, Or.inl hs'⟩
    · obtain ⟨c, hc1, hcbox⟩ := stepHub_stepBox m m' l rt l' rt' htr hne hrt' hsh
      have hKge : c ≤ K := by
        by_contra hlt
        have hKle : K < c := by omega
        obtain ⟨d, rfl⟩ : ∃ d, c = K + (d + 1) := ⟨c - K - 1, by omega⟩
        rw [stepBoxN_add, hbox] at hcbox
        nomatch hcbox
      obtain ⟨K', rfl⟩ : ∃ K', K = c + K' := ⟨K - c, by omega⟩
      rw [stepBoxN_add, hcbox] at hbox
      have htr' := stepHub_trim_r_idem m m' l rt l' rt' hsh
      exact SegStepOut.trans hplus (ih K' (by omega) m' l' rt' htr' hrt' hL' hbox)

private def getK : List (Fin 2) → ℕ
  | [] => 3
  | b :: xs =>
    if b = 0 then 0
    else
      match getK xs with
      | 0 => 1
      | 1 => 2
      | 2 => 0
      | _ => 3

private theorem getK_lt_four : ∀ d : List (Fin 2), getK d < 4
  | [] => by decide
  | b :: xs => by
    have ih := getK_lt_four xs
    simp only [getK]
    split_ifs with hb
    · omega
    · rcases hk : getK xs with _ | _ | _ | _ | n4
      · decide
      · decide
      · decide
      · decide
      · omega

private theorem getK_111 (xs : List (Fin 2)) : getK (1 :: 1 :: 1 :: xs) = getK xs := by
  have hlt := getK_lt_four xs
  simp only [getK, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
  rcases hk : getK xs with _ | _ | _ | _ | n4
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

private def runBFuel : ℕ → List (Fin 2) → Option (Fin 6 × List (Fin 2))
  | 0, _ => none
  | _ + 1, [] => none
  | B + 1, b0 :: rest =>
    if b0 = 1 then
      match runBFuel B rest with
      | none => none
      | some (q1, d1) =>
        if q1 = 3 then some (4, 1 :: d1)
        else
          match runBFuel B d1 with
          | none => none
          | some (q2, d2) =>
            if q2 = 0 ∨ q2 = 3 then some (3, 0 :: d2)
            else some (0, 1 :: d2)
    else
      match rest with
      | [] => none
      | [_] => none
      | [b1, b2] =>
        if b1 = 0 then
          if b2 = 0 then some (3, [0, 1, 1])
          else some (3, [0, 0, 0])
        else none
      | b1 :: b2 :: b3 :: tail =>
        if b1 = 0 then
          if b2 = 0 then some (3, 0 :: 1 :: 1 :: b3 :: tail)
          else some (3, 0 :: 0 :: 0 :: b3 :: tail)
        else if b2 = 0 then none
        else if b3 = 0 then
          match runBFuel B tail with
          | none => none
          | some (q1, t1) =>
            if q1 = 0 ∨ q1 = 3 then some (3, 0 :: 1 :: 1 :: 0 :: t1)
            else
              match runBFuel B t1 with
              | none => none
              | some (q2, t2) =>
                if q2 = 3 then some (3, 0 :: 0 :: 1 :: 1 :: t2)
                else
                  match runBFuel B t2 with
                  | none => none
                  | some (q3, t3) =>
                    if q3 = 0 ∨ q3 = 3 then some (3, 0 :: 0 :: 0 :: 0 :: t3)
                    else some (3, 0 :: 0 :: 0 :: 1 :: t3)
        else
          match runBFuel B tail with
          | none => none
          | some (q1, t1) =>
            if q1 = 3 then some (3, 0 :: 0 :: 1 :: 1 :: t1)
            else
              match runBFuel B t1 with
              | none => none
              | some (q2, t2) =>
                if q2 = 0 ∨ q2 = 3 then some (3, 0 :: 0 :: 0 :: 0 :: t2)
                else some (3, 0 :: 0 :: 0 :: 1 :: t2)

private def runB (d : List (Fin 2)) : Option (Fin 6 × List (Fin 2)) :=
  runBFuel d.length d

private theorem runBFuel_stable :
    ∀ (n B : ℕ) (d : List (Fin 2)),
      d.length = n → n ≤ B →
      runBFuel B d = runBFuel n d ∧
        (∀ q d', runBFuel n d = some (q, d') →
          (q = 0 ∨ q = 3 ∨ q = 4) ∧ d'.length = n) := by
  intro n
  refine Nat.strongRecOn n (fun n ih B d hn hle => ?_)
  rcases d with _ | ⟨b0, rest⟩
  · subst hn
    cases B <;> simp [runBFuel]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨rest.length, by simp at hn; omega⟩
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have hrest_len : rest.length = m := by simp at hn; exact hn
    have hb0_or : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0_or with hb00 | rfl
    rotate_left
    · have ⟨heq1, hsp1⟩ := ih m (by omega) B' rest hrest_len (by omega)
      refine ⟨?_, ?_⟩
      · simp only [runBFuel, ↓reduceIte, heq1]
        rcases hr1 : runBFuel m rest with _ | ⟨q1, d1⟩
        · rfl
        · dsimp only
          split_ifs with hq1
          · rfl
          · obtain ⟨_, hd1_len⟩ := hsp1 q1 d1 hr1
            have ⟨heq2, _⟩ := ih m (by omega) B' d1 hd1_len (by omega)
            rw [heq2]
      · intro q d' h
        simp only [runBFuel, ↓reduceIte] at h
        rcases hr1 : runBFuel m rest with _ | ⟨q1, d1⟩
        · rw [hr1] at h; nomatch h
        · rw [hr1] at h; dsimp only at h
          obtain ⟨_, hd1_len⟩ := hsp1 q1 d1 hr1
          split_ifs at h with hq1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨by decide, by simp [hd1_len]⟩
          · have ⟨_, hsp2⟩ := ih m (by omega) m d1 hd1_len (Nat.le_refl m)
            rcases hr2 : runBFuel m d1 with _ | ⟨q2, d2⟩
            · rw [hr2] at h; nomatch h
            · rw [hr2] at h; dsimp only at h
              obtain ⟨_, hd2_len⟩ := hsp2 q2 d2 hr2
              split_ifs at h with hq2 <;>
                simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                rcases h with ⟨rfl, rfl⟩ <;>
                exact ⟨by decide, by simp [hd2_len]⟩
    · subst hb00
      rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩
      · simp at hrest_len; subst hrest_len
        simp [runBFuel]
      · simp at hrest_len; subst hrest_len
        simp [runBFuel]
      · simp at hrest_len; subst hrest_len
        refine ⟨rfl, ?_⟩
        intro q d' h
        simp only [runBFuel, show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte] at h
        split_ifs at h <;>
          simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
          rcases h with ⟨rfl, rfl⟩ <;>
          exact ⟨by decide, rfl⟩
      · have htail_lt : tail.length < m + 1 := by simp at hrest_len; omega
        have htail_B : tail.length ≤ B' := by simp at hrest_len; omega
        have htail_m : tail.length ≤ m := by simp at hrest_len; omega
        have ⟨heqB1, hspT1⟩ := ih tail.length htail_lt B' tail rfl htail_B
        have ⟨heqm1, _⟩ := ih tail.length htail_lt m tail rfl htail_m
        refine ⟨?_, ?_⟩
        · simp only [runBFuel, show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte]
          split_ifs with hb1 hb2 hb3
          · rfl
          · rfl
          · rfl
          · rw [heqB1, heqm1]
            rcases hrt1 : runBFuel tail.length tail with _ | ⟨q1, t1⟩
            · rfl
            · dsimp only
              obtain ⟨_, ht1_len⟩ := hspT1 q1 t1 hrt1
              split_ifs with hq1
              · rfl
              · have ⟨heqB2, hspT2⟩ := ih tail.length htail_lt B' t1 ht1_len htail_B
                have ⟨heqm2, _⟩ := ih tail.length htail_lt m t1 ht1_len htail_m
                rw [heqB2, heqm2]
                rcases hrt2 : runBFuel tail.length t1 with _ | ⟨q2, t2⟩
                · rfl
                · dsimp only
                  obtain ⟨_, ht2_len⟩ := hspT2 q2 t2 hrt2
                  split_ifs with hq2
                  · rfl
                  · have ⟨heqB3, _⟩ := ih tail.length htail_lt B' t2 ht2_len htail_B
                    have ⟨heqm3, _⟩ := ih tail.length htail_lt m t2 ht2_len htail_m
                    rw [heqB3, heqm3]
          · rw [heqB1, heqm1]
            rcases hrt1 : runBFuel tail.length tail with _ | ⟨q1, t1⟩
            · rfl
            · dsimp only
              obtain ⟨_, ht1_len⟩ := hspT1 q1 t1 hrt1
              split_ifs with hq1
              · rfl
              · have ⟨heqB2, _⟩ := ih tail.length htail_lt B' t1 ht1_len htail_B
                have ⟨heqm2, _⟩ := ih tail.length htail_lt m t1 ht1_len htail_m
                rw [heqB2, heqm2]
        · intro q d' h
          simp only [runBFuel, show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte] at h
          split_ifs at h with hb1 hb2 hb3
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ⟨by decide, by simp [← hrest_len]⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ⟨by decide, by simp [← hrest_len]⟩
          · rw [heqm1] at h
            rcases hrt1 : runBFuel tail.length tail with _ | ⟨q1, t1⟩
            · rw [hrt1] at h; nomatch h
            · rw [hrt1] at h; dsimp only at h
              obtain ⟨_, ht1_len⟩ := hspT1 q1 t1 hrt1
              split_ifs at h with hq1
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; exact ⟨by decide, by simp [← hrest_len, ht1_len]⟩
              · have ⟨heqm2, hspT2⟩ := ih tail.length htail_lt m t1 ht1_len htail_m
                rw [heqm2] at h
                rcases hrt2 : runBFuel tail.length t1 with _ | ⟨q2, t2⟩
                · rw [hrt2] at h; nomatch h
                · rw [hrt2] at h; dsimp only at h
                  obtain ⟨_, ht2_len⟩ := hspT2 q2 t2 hrt2
                  split_ifs at h with hq2
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩; exact ⟨by decide, by simp [← hrest_len, ht2_len]⟩
                  · have ⟨heqm3, hspT3⟩ := ih tail.length htail_lt m t2 ht2_len htail_m
                    rw [heqm3] at h
                    rcases hrt3 : runBFuel tail.length t2 with _ | ⟨q3, t3⟩
                    · rw [hrt3] at h; nomatch h
                    · rw [hrt3] at h; dsimp only at h
                      obtain ⟨_, ht3_len⟩ := hspT3 q3 t3 hrt3
                      split_ifs at h <;>
                        simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                        rcases h with ⟨rfl, rfl⟩ <;>
                        exact ⟨by decide, by simp [← hrest_len, ht3_len]⟩
          · rw [heqm1] at h
            rcases hrt1 : runBFuel tail.length tail with _ | ⟨q1, t1⟩
            · rw [hrt1] at h; nomatch h
            · rw [hrt1] at h; dsimp only at h
              obtain ⟨_, ht1_len⟩ := hspT1 q1 t1 hrt1
              split_ifs at h with hq1
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; exact ⟨by decide, by simp [← hrest_len, ht1_len]⟩
              · have ⟨heqm2, hspT2⟩ := ih tail.length htail_lt m t1 ht1_len htail_m
                rw [heqm2] at h
                rcases hrt2 : runBFuel tail.length t1 with _ | ⟨q2, t2⟩
                · rw [hrt2] at h; nomatch h
                · rw [hrt2] at h; dsimp only at h
                  obtain ⟨_, ht2_len⟩ := hspT2 q2 t2 hrt2
                  split_ifs at h <;>
                    simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                    rcases h with ⟨rfl, rfl⟩ <;>
                    exact ⟨by decide, by simp [← hrest_len, ht2_len]⟩

private theorem runB_spec (d : List (Fin 2)) {q : Fin 6} {d' : List (Fin 2)}
    (h : runB d = some (q, d')) :
    (q = 0 ∨ q = 3 ∨ q = 4) ∧ d'.length = d.length :=
  (runBFuel_stable d.length d.length d rfl (Nat.le_refl _)).2 q d' h

private theorem runB_one (rest : List (Fin 2)) :
    runB (1 :: rest) =
      match runB rest with
      | none => none
      | some (q1, d1) =>
        if q1 = 3 then some (4, 1 :: d1)
        else
          match runB d1 with
          | none => none
          | some (q2, d2) =>
            if q2 = 0 ∨ q2 = 3 then some (3, 0 :: d2)
            else some (0, 1 :: d2) := by
  unfold runB
  simp only [List.length_cons, runBFuel, ↓reduceIte]
  rcases hr1 : runBFuel rest.length rest with _ | ⟨q1, d1⟩
  · rfl
  · dsimp only
    split_ifs with hq1
    · rfl
    · have hd1_len : d1.length = rest.length := (runB_spec rest hr1).2
      rw [hd1_len]

private theorem runB_zero4 (b1 b2 b3 : Fin 2) (tail : List (Fin 2)) :
    runB (0 :: b1 :: b2 :: b3 :: tail) =
      (if b1 = 0 then
        if b2 = 0 then some ((3 : Fin 6), 0 :: 1 :: 1 :: b3 :: tail)
        else some ((3 : Fin 6), 0 :: 0 :: 0 :: b3 :: tail)
      else if b2 = 0 then none
      else if b3 = 0 then
        match runB tail with
        | none => none
        | some (q1, t1) =>
          if q1 = 0 ∨ q1 = 3 then some (3, 0 :: 1 :: 1 :: 0 :: t1)
          else
            match runB t1 with
            | none => none
            | some (q2, t2) =>
              if q2 = 3 then some (3, 0 :: 0 :: 1 :: 1 :: t2)
              else
                match runB t2 with
                | none => none
                | some (q3, t3) =>
                  if q3 = 0 ∨ q3 = 3 then some (3, 0 :: 0 :: 0 :: 0 :: t3)
                  else some (3, 0 :: 0 :: 0 :: 1 :: t3)
      else
        match runB tail with
        | none => none
        | some (q1, t1) =>
          if q1 = 3 then some (3, 0 :: 0 :: 1 :: 1 :: t1)
          else
            match runB t1 with
            | none => none
            | some (q2, t2) =>
              if q2 = 0 ∨ q2 = 3 then some (3, 0 :: 0 :: 0 :: 0 :: t2)
              else some (3, 0 :: 0 :: 0 :: 1 :: t2)) := by
  conv_lhs =>
    unfold runB
    simp only [List.length_cons, runBFuel, show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte]
  split_ifs with hb1 hb2 hb3
  · rfl
  · rfl
  · rfl
  · have heq1 : runBFuel (tail.length + 1 + 1 + 1) tail = runB tail :=
      (runBFuel_stable tail.length (tail.length + 1 + 1 + 1) tail rfl (by omega)).1
    rw [heq1]
    rcases hrt1 : runB tail with _ | ⟨q1, t1⟩
    · rfl
    · dsimp only
      have ht1_len := (runB_spec tail hrt1).2
      split_ifs with hq1
      · rfl
      · have heq2 : runBFuel (tail.length + 1 + 1 + 1) t1 = runB t1 :=
          (runBFuel_stable t1.length (tail.length + 1 + 1 + 1) t1 rfl (by omega)).1
        rw [heq2]
        rcases hrt2 : runB t1 with _ | ⟨q2, t2⟩
        · rfl
        · dsimp only
          have ht2_len := (runB_spec t1 hrt2).2
          split_ifs with hq2
          · rfl
          · have heq3 : runBFuel (tail.length + 1 + 1 + 1) t2 = runB t2 :=
              (runBFuel_stable t2.length (tail.length + 1 + 1 + 1) t2 rfl (by omega)).1
            rw [heq3]
  · have heq1 : runBFuel (tail.length + 1 + 1 + 1) tail = runB tail :=
      (runBFuel_stable tail.length (tail.length + 1 + 1 + 1) tail rfl (by omega)).1
    rw [heq1]
    rcases hrt1 : runB tail with _ | ⟨q1, t1⟩
    · rfl
    · dsimp only
      have ht1_len := (runB_spec tail hrt1).2
      split_ifs with hq1
      · rfl
      · have heq2 : runBFuel (tail.length + 1 + 1 + 1) t1 = runB t1 :=
          (runBFuel_stable t1.length (tail.length + 1 + 1 + 1) t1 rfl (by omega)).1
        rw [heq2]

private theorem runB_zero_head (w : List (Fin 2)) {q : Fin 6} {d' : List (Fin 2)}
    (h : runB (0 :: w) = some (q, d')) :
    q = 3 ∧ ∃ w', d' = 0 :: w' ∧ w'.length = w.length := by
  have hlen := (runB_spec (0 :: w) h).2
  rcases w with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩
  · nomatch h
  · nomatch h
  · simp only [runB, List.length_cons, List.length_nil, runBFuel,
      show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte] at h
    split_ifs at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;>
      exact ⟨rfl, _, rfl, rfl⟩
  · rw [runB_zero4] at h
    split_ifs at h with hb1 hb2 hb3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, _, rfl, rfl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, _, rfl, rfl⟩
    · rcases hr1 : runB tail with _ | ⟨q1, t1⟩
      · rw [hr1] at h; nomatch h
      · rw [hr1] at h; dsimp only at h
        split_ifs at h with hq1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, _, rfl, by simp at hlen; simp [hlen]⟩
        · rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
          · rw [hr2] at h; nomatch h
          · rw [hr2] at h; dsimp only at h
            split_ifs at h with hq2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, _, rfl, by simp at hlen; simp [hlen]⟩
            · rcases hr3 : runB t2 with _ | ⟨q3, t3⟩
              · rw [hr3] at h; nomatch h
              · rw [hr3] at h; dsimp only at h
                split_ifs at h <;>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                  rcases h with ⟨rfl, rfl⟩ <;>
                  exact ⟨rfl, _, rfl, by simp at hlen; simp [hlen]⟩
    · rcases hr1 : runB tail with _ | ⟨q1, t1⟩
      · rw [hr1] at h; nomatch h
      · rw [hr1] at h; dsimp only at h
        split_ifs at h with hq1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, _, rfl, by simp at hlen; simp [hlen]⟩
        · rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
          · rw [hr2] at h; nomatch h
          · rw [hr2] at h; dsimp only at h
            split_ifs at h <;>
              simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
              rcases h with ⟨rfl, rfl⟩ <;>
              exact ⟨rfl, _, rfl, by simp at hlen; simp [hlen]⟩

private theorem runB_getK :
    ∀ (n : ℕ) (d : List (Fin 2)),
      d.length = n →
      ∀ q d', runB d = some (q, d') →
        getK d < 3 ∧ getK d' = getK d ∧
          q = (if getK d = 0 then 3 else if getK d = 1 then 4 else 0) := by
  intro n
  refine Nat.strongRecOn n (fun n ih d hn q d' h => ?_)
  rcases d with _ | ⟨b0, rest⟩
  · nomatch h
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · obtain ⟨rfl, w', rfl, _⟩ := runB_zero_head rest h
      simp [getK]
    · rw [runB_one] at h
      rcases hr1 : runB rest with _ | ⟨q1, d1⟩
      · rw [hr1] at h; nomatch h
      · rw [hr1] at h; dsimp only at h
        have hm : rest.length < n := by simp at hn; omega
        obtain ⟨hk_lt, hk1, hq1_eq⟩ := ih rest.length hm rest rfl q1 d1 hr1
        have hd1_len : d1.length = rest.length := (runB_spec rest hr1).2
        have hcases : getK rest = 0 ∨ getK rest = 1 ∨ getK rest = 2 := by omega
        rcases hcases with hk0 | hk0 | hk0
        · rw [hk0] at hq1_eq hk1
          simp only [↓reduceIte] at hq1_eq
          subst hq1_eq
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk0, hk1]
        · rw [hk0] at hq1_eq hk1
          have hq1_4 : q1 = 4 := by simpa using hq1_eq
          subst hq1_4
          rw [if_neg (by decide)] at h
          rcases hr2 : runB d1 with _ | ⟨q2, d2⟩
          · rw [hr2] at h; nomatch h
          · rw [hr2] at h; dsimp only at h
            obtain ⟨_, hk2, hq2_eq⟩ := ih d1.length (by omega) d1 rfl q2 d2 hr2
            rw [hk1] at hk2 hq2_eq
            have hq2_4 : q2 = 4 := by simpa using hq2_eq
            subst hq2_4
            rw [if_neg (by decide)] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk0, hk2]
        · rw [hk0] at hq1_eq hk1
          have hq1_0 : q1 = 0 := by simpa using hq1_eq
          subst hq1_0
          rw [if_neg (by decide)] at h
          rcases hr2 : runB d1 with _ | ⟨q2, d2⟩
          · rw [hr2] at h; nomatch h
          · rw [hr2] at h; dsimp only at h
            obtain ⟨_, hk2, hq2_eq⟩ := ih d1.length (by omega) d1 rfl q2 d2 hr2
            rw [hk1] at hk2 hq2_eq
            have hq2_0 : q2 = 0 := by simpa using hq2_eq
            subst hq2_0
            rw [if_pos (by decide)] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk0]

private theorem stepBox_some_trans {k1 k2 : ℕ} {q1 q2 : Fin 6} {l1 l2 : ListBlank (Fin 2)}
    {r1 r2 : List (Fin 2)} {res : Option (Fin 6 × ListBlank (Fin 2) × List (Fin 2))}
    (h1 : stepBoxN k1 q1 l1 r1 = some (q2, l2, r2))
    (h2 : stepBoxN k2 q2 l2 r2 = res) :
    stepBoxN (k1 + k2) q1 l1 r1 = res := by
  rw [stepBoxN_add, h1]
  exact h2

private def BoxMatchesRunB (d : List (Fin 2)) : Prop :=
  ∀ l : ListBlank (Fin 2),
    match runB d with
    | none => ∃ K, stepBoxN K stB l d = none
    | some (q, d') => ∃ K, stepBoxN K stB l d = some (of91 q, l.tail, l.head :: d')

private theorem runB_sound_aux :
    ∀ (n : ℕ) (d : List (Fin 2)), d.length = n → d ≠ [] → BoxMatchesRunB d := by
  intro n
  refine Nat.strongRecOn n (fun n ih d hn hne l => ?_)
  rcases d with _ | ⟨b0, rest⟩
  · exact absurd rfl hne
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩
      · exact ⟨1, rfl⟩
      · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
        rcases hb1 with rfl | rfl <;> exact ⟨2, rfl⟩
      · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
        have hb2 : b2 = 0 ∨ b2 = 1 := by omega
        rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · exact ⟨5, by simp [of91, runB, runBFuel, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
        · exact ⟨5, by simp [of91, runB, runBFuel, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
        · exact ⟨3, by simp [of91, runB, runBFuel, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
        · exact ⟨3, by simp [of91, runB, runBFuel, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
      · rw [runB_zero4]
        have hb1 : b1 = 0 ∨ b1 = 1 := by omega
        have hb2 : b2 = 0 ∨ b2 = 1 := by omega
        have hb3 : b3 = 0 ∨ b3 = 1 := by omega
        rcases hb1 with rfl | rfl
        · rcases hb2 with rfl | rfl <;>
            exact ⟨5, by simp [of91, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
        · rcases hb2 with rfl | rfl
          · exact ⟨3, by simp [stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
          · simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
            rcases tail with _ | ⟨tb, ts⟩
            · rcases hb3 with rfl | rfl
              · exact ⟨4, by simp [runB, runBFuel, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
              · exact ⟨6, by simp [runB, runBFuel, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]⟩
            · set tail := tb :: ts
              have htail_lt : tail.length < n := by simp [tail] at hn ⊢; omega
              have htail_ne : tail ≠ [] := by simp [tail]
              rcases hb3 with rfl | rfl
              · simp only [↓reduceIte]
                let l1 := ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 l)))
                have h_in : stepBoxN 4 stB l (0 :: 1 :: 1 :: 0 :: tail) = some (stB, l1, tail) := by
                  simp [l1, tail, stepBoxN, stepBox, target_tm]
                have ih1 := ih tail.length htail_lt tail rfl htail_ne l1
                rcases hr1 : runB tail with _ | ⟨q1, t1⟩
                · rw [hr1] at ih1; dsimp only at ih1 ⊢
                  obtain ⟨K1, hK1⟩ := ih1
                  exact ⟨4 + K1, stepBox_some_trans h_in hK1⟩
                · rw [hr1] at ih1; dsimp only at ih1 ⊢
                  obtain ⟨K1, hK1⟩ := ih1
                  obtain ⟨hq1_sp, ht1_len⟩ := runB_spec tail hr1
                  have ht1_ne : t1 ≠ [] := by intro he; simp [he, tail] at ht1_len
                  by_cases hq1 : q1 = 0 ∨ q1 = 3
                  · rw [if_pos hq1]
                    have h_out : stepBoxN 4 (of91 q1) l1.tail (l1.head :: t1) =
                        some (of91 3, l.tail, l.head :: 0 :: 1 :: 1 :: 0 :: t1) := by
                      rcases hq1 with rfl | rfl <;>
                        simp [of91, l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                    exact ⟨4 + (K1 + 4), stepBox_some_trans h_in (stepBox_some_trans hK1 h_out)⟩
                  · rw [if_neg hq1]
                    have hq1_4 : q1 = 4 := by omega
                    subst hq1_4
                    let l2 := ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 l)))
                    have h_mid1 : stepBoxN 3 (of91 4) l1.tail (l1.head :: t1) = some (stB, l2, t1) := by
                      rcases t1 with _ | ⟨_, _⟩
                      · exact absurd rfl ht1_ne
                      · simp [of91, l1, l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                    have ih2 := ih t1.length (by omega) t1 rfl ht1_ne l2
                    rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
                    · rw [hr2] at ih2; dsimp only at ih2 ⊢
                      obtain ⟨K2, hK2⟩ := ih2
                      exact ⟨4 + (K1 + (3 + K2)),
                        stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans h_mid1 hK2))⟩
                    · rw [hr2] at ih2; dsimp only at ih2 ⊢
                      obtain ⟨K2, hK2⟩ := ih2
                      obtain ⟨hq2_sp, ht2_len⟩ := runB_spec t1 hr2
                      have ht2_ne : t2 ≠ [] := by
                        intro he; simp [he] at ht2_len; exact ht1_ne (List.eq_nil_of_length_eq_zero ht2_len.symm)
                      by_cases hq2 : q2 = 3
                      · rw [if_pos hq2]; subst hq2
                        have h_out2 : stepBoxN 4 (of91 3) l2.tail (l2.head :: t2) =
                            some (of91 3, l.tail, l.head :: 0 :: 0 :: 1 :: 1 :: t2) := by
                          simp [of91, l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                        exact ⟨4 + (K1 + (3 + (K2 + 4))),
                          stepBox_some_trans h_in (stepBox_some_trans hK1
                            (stepBox_some_trans h_mid1 (stepBox_some_trans hK2 h_out2)))⟩
                      · rw [if_neg hq2]
                        have hq2_04 : q2 = 0 ∨ q2 = 4 := by omega
                        let l3 := ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 l)))
                        have h_mid2 : stepBoxN 1 (of91 q2) l2.tail (l2.head :: t2) = some (stB, l3, t2) := by
                          rcases t2 with _ | ⟨_, _⟩
                          · exact absurd rfl ht2_ne
                          · rcases hq2_04 with rfl | rfl <;>
                              simp [of91, l2, l3, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                        have ih3 := ih t2.length (by omega) t2 rfl ht2_ne l3
                        rcases hr3 : runB t2 with _ | ⟨q3, t3⟩
                        · rw [hr3] at ih3; dsimp only at ih3 ⊢
                          obtain ⟨K3, hK3⟩ := ih3
                          exact ⟨4 + (K1 + (3 + (K2 + (1 + K3)))),
                            stepBox_some_trans h_in (stepBox_some_trans hK1
                              (stepBox_some_trans h_mid1 (stepBox_some_trans hK2 (stepBox_some_trans h_mid2 hK3))))⟩
                        · rw [hr3] at ih3; dsimp only at ih3 ⊢
                          obtain ⟨K3, hK3⟩ := ih3
                          obtain ⟨hq3_sp, _⟩ := runB_spec t2 hr3
                          by_cases hq3 : q3 = 0 ∨ q3 = 3
                          · rw [if_pos hq3]
                            have h_out3 : stepBoxN 4 (of91 q3) l3.tail (l3.head :: t3) =
                                some (of91 3, l.tail, l.head :: 0 :: 0 :: 0 :: 0 :: t3) := by
                              rcases hq3 with rfl | rfl <;>
                                simp [of91, l3, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                            exact ⟨4 + (K1 + (3 + (K2 + (1 + (K3 + 4))))),
                              stepBox_some_trans h_in (stepBox_some_trans hK1
                                (stepBox_some_trans h_mid1 (stepBox_some_trans hK2
                                  (stepBox_some_trans h_mid2 (stepBox_some_trans hK3 h_out3)))))⟩
                          · rw [if_neg hq3]
                            have hq3_4 : q3 = 4 := by omega
                            subst hq3_4
                            have h_out3 : stepBoxN 4 (of91 4) l3.tail (l3.head :: t3) =
                                some (of91 3, l.tail, l.head :: 0 :: 0 :: 0 :: 1 :: t3) := by
                              simp [of91, l3, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                            exact ⟨4 + (K1 + (3 + (K2 + (1 + (K3 + 4))))),
                              stepBox_some_trans h_in (stepBox_some_trans hK1
                                (stepBox_some_trans h_mid1 (stepBox_some_trans hK2
                                  (stepBox_some_trans h_mid2 (stepBox_some_trans hK3 h_out3)))))⟩
              · simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
                let l2 := ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 l)))
                have h_in : stepBoxN 6 stB l (0 :: 1 :: 1 :: 1 :: tail) = some (stB, l2, tail) := by
                  simp [l2, tail, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                have ih1 := ih tail.length htail_lt tail rfl htail_ne l2
                rcases hr1 : runB tail with _ | ⟨q1, t1⟩
                · rw [hr1] at ih1; dsimp only at ih1 ⊢
                  obtain ⟨K1, hK1⟩ := ih1
                  exact ⟨6 + K1, stepBox_some_trans h_in hK1⟩
                · rw [hr1] at ih1; dsimp only at ih1 ⊢
                  obtain ⟨K1, hK1⟩ := ih1
                  obtain ⟨hq1_sp, ht1_len⟩ := runB_spec tail hr1
                  have ht1_ne : t1 ≠ [] := by intro he; simp [he, tail] at ht1_len
                  by_cases hq1 : q1 = 3
                  · rw [if_pos hq1]; subst hq1
                    have h_out1 : stepBoxN 4 (of91 3) l2.tail (l2.head :: t1) =
                        some (of91 3, l.tail, l.head :: 0 :: 0 :: 1 :: 1 :: t1) := by
                      simp [of91, l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                    exact ⟨6 + (K1 + 4), stepBox_some_trans h_in (stepBox_some_trans hK1 h_out1)⟩
                  · rw [if_neg hq1]
                    have hq1_04 : q1 = 0 ∨ q1 = 4 := by omega
                    let l3 := ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 l)))
                    have h_mid : stepBoxN 1 (of91 q1) l2.tail (l2.head :: t1) = some (stB, l3, t1) := by
                      rcases t1 with _ | ⟨_, _⟩
                      · exact absurd rfl ht1_ne
                      · rcases hq1_04 with rfl | rfl <;>
                          simp [of91, l2, l3, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                    have ih2 := ih t1.length (by omega) t1 rfl ht1_ne l3
                    rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
                    · rw [hr2] at ih2; dsimp only at ih2 ⊢
                      obtain ⟨K2, hK2⟩ := ih2
                      exact ⟨6 + (K1 + (1 + K2)),
                        stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans h_mid hK2))⟩
                    · rw [hr2] at ih2; dsimp only at ih2 ⊢
                      obtain ⟨K2, hK2⟩ := ih2
                      obtain ⟨hq2_sp, _⟩ := runB_spec t1 hr2
                      by_cases hq2 : q2 = 0 ∨ q2 = 3
                      · rw [if_pos hq2]
                        have h_out2 : stepBoxN 4 (of91 q2) l3.tail (l3.head :: t2) =
                            some (of91 3, l.tail, l.head :: 0 :: 0 :: 0 :: 0 :: t2) := by
                          rcases hq2 with rfl | rfl <;>
                            simp [of91, l3, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                        exact ⟨6 + (K1 + (1 + (K2 + 4))),
                          stepBox_some_trans h_in (stepBox_some_trans hK1
                            (stepBox_some_trans h_mid (stepBox_some_trans hK2 h_out2)))⟩
                      · rw [if_neg hq2]
                        have hq2_4 : q2 = 4 := by omega
                        subst hq2_4
                        have h_out2 : stepBoxN 4 (of91 4) l3.tail (l3.head :: t2) =
                            some (of91 3, l.tail, l.head :: 0 :: 0 :: 0 :: 1 :: t2) := by
                          simp [of91, l3, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                        exact ⟨6 + (K1 + (1 + (K2 + 4))),
                          stepBox_some_trans h_in (stepBox_some_trans hK1
                            (stepBox_some_trans h_mid (stepBox_some_trans hK2 h_out2)))⟩
    · rcases rest with _ | ⟨rb, rs⟩
      · exact ⟨1, rfl⟩
      · set rest := rb :: rs
        rw [runB_one]
        have hrest_lt : rest.length < n := by simp [rest] at hn ⊢; omega
        have hrest_ne : rest ≠ [] := by simp [rest]
        let l1 := ListBlank.cons 0 l
        have h_in : stepBoxN 1 stB l (1 :: rest) = some (stB, l1, rest) := rfl
        have ih1 := ih rest.length hrest_lt rest rfl hrest_ne l1
        rcases hr1 : runB rest with _ | ⟨q1, d1⟩
        · rw [hr1] at ih1; dsimp only at ih1 ⊢
          obtain ⟨K1, hK1⟩ := ih1
          exact ⟨1 + K1, stepBox_some_trans h_in hK1⟩
        · rw [hr1] at ih1; dsimp only at ih1 ⊢
          obtain ⟨K1, hK1⟩ := ih1
          obtain ⟨hq1_sp, hd1_len⟩ := runB_spec rest hr1
          have hd1_ne : d1 ≠ [] := by intro he; simp [he, rest] at hd1_len
          by_cases hq1 : q1 = 3
          · rw [if_pos hq1]; subst hq1
            have h_out : stepBoxN 1 (of91 3) l1.tail (l1.head :: d1) =
                some (of91 4, l.tail, l.head :: 1 :: d1) := by
              simp [of91, l1, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
            exact ⟨1 + (K1 + 1), stepBox_some_trans h_in (stepBox_some_trans hK1 h_out)⟩
          · rw [if_neg hq1]
            have hq1_04 : q1 = 0 ∨ q1 = 4 := by omega
            let l2 := ListBlank.cons 1 l
            have h_mid : stepBoxN 1 (of91 q1) l1.tail (l1.head :: d1) = some (stB, l2, d1) := by
              rcases d1 with _ | ⟨_, _⟩
              · exact absurd rfl hd1_ne
              · rcases hq1_04 with rfl | rfl <;>
                  simp [of91, l1, l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
            have ih2 := ih d1.length (by omega) d1 rfl hd1_ne l2
            rcases hr2 : runB d1 with _ | ⟨q2, d2⟩
            · rw [hr2] at ih2; dsimp only at ih2 ⊢
              obtain ⟨K2, hK2⟩ := ih2
              exact ⟨1 + (K1 + (1 + K2)),
                stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans h_mid hK2))⟩
            · rw [hr2] at ih2; dsimp only at ih2 ⊢
              obtain ⟨K2, hK2⟩ := ih2
              obtain ⟨hq2_sp, _⟩ := runB_spec d1 hr2
              by_cases hq2 : q2 = 0 ∨ q2 = 3
              · rw [if_pos hq2]
                have h_out : stepBoxN 1 (of91 q2) l2.tail (l2.head :: d2) =
                    some (of91 3, l.tail, l.head :: 0 :: d2) := by
                  rcases hq2 with rfl | rfl <;>
                    simp [of91, l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                exact ⟨1 + (K1 + (1 + (K2 + 1))),
                  stepBox_some_trans h_in (stepBox_some_trans hK1
                    (stepBox_some_trans h_mid (stepBox_some_trans hK2 h_out)))⟩
              · rw [if_neg hq2]
                have hq2_4 : q2 = 4 := by omega
                subst hq2_4
                have h_out : stepBoxN 1 (of91 4) l2.tail (l2.head :: d2) =
                    some (of91 0, l.tail, l.head :: 1 :: d2) := by
                  simp [of91, l2, stepBoxN, stepBox, target_tm, ListBlank.head_cons, ListBlank.tail_cons]
                exact ⟨1 + (K1 + (1 + (K2 + 1))),
                  stepBox_some_trans h_in (stepBox_some_trans hK1
                    (stepBox_some_trans h_mid (stepBox_some_trans hK2 h_out)))⟩

private def iterRB : ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, d => some d
  | c + 1, d =>
    match runB d with
    | none => none
    | some (_, d') => iterRB c d'

private theorem iterRB_add : ∀ (a b : ℕ) (d : List (Fin 2)),
    iterRB (a + b) d = (iterRB a d).bind (iterRB b)
  | 0, b, d => by simp [iterRB]
  | a + 1, b, d => by
    rw [Nat.succ_add]
    simp only [iterRB]
    rcases runB d with _ | ⟨_, d'⟩
    · rfl
    · exact iterRB_add a b d'

private theorem iterRB_mono {a b : ℕ} {d : List (Fin 2)}
    (hle : a ≤ b) (h : iterRB a d = none) : iterRB b d = none := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rw [iterRB_add, h]
  rfl

private theorem iterRB_step_none {c : ℕ} {d d' : List (Fin 2)} {q : Fin 6}
    (h : iterRB (c + 1) d = none) (hr : runB d = some (q, d')) : iterRB c d' = none := by
  simpa [iterRB, hr] using h

private theorem iterRB_mono_one {c : ℕ} {d d' : List (Fin 2)} {q : Fin 6}
    (h : iterRB c d = none) (hr : runB d = some (q, d')) : iterRB c d' = none := by
  cases c with
  | zero => nomatch h
  | succ c' => exact iterRB_mono (by omega) (iterRB_step_none h hr)

private theorem iterRB_spec : ∀ (c : ℕ) {d d' : List (Fin 2)},
    iterRB c d = some d' → d'.length = d.length ∧ getK d' = getK d
  | 0, _, _, h => by simp [iterRB] at h; subst h; exact ⟨rfl, rfl⟩
  | c + 1, d, d', h => by
    simp only [iterRB] at h
    rcases hr : runB d with _ | ⟨q1, d1⟩
    · rw [hr] at h; nomatch h
    · rw [hr] at h
      have hlen1 := (runB_spec d hr).2
      have hk1 := (runB_getK d.length d rfl q1 d1 hr).2.1
      obtain ⟨hlen2, hk2⟩ := iterRB_spec c h
      exact ⟨by omega, by omega⟩

private theorem iterRB_zero11 {c : ℕ} {tail : List (Fin 2)}
    (h : iterRB (c + 1) tail = none)
    (ih : ∀ tx, iterRB c tx = none → ∀ a1 a2 a3, iterRB (3 * c + 3) (0 :: a1 :: a2 :: a3 :: tx) = none)
    (b3 : Fin 2) :
    iterRB (3 * c + 4) (0 :: 1 :: 1 :: b3 :: tail) = none := by
  rw [show 3 * c + 4 = (3 * c + 3) + 1 by omega]
  change (match runB (0 :: 1 :: 1 :: b3 :: tail) with
    | none => none
    | some (_, d') => iterRB (3 * c + 3) d') = none
  rw [runB_zero4]
  simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
  have hb3 : b3 = 0 ∨ b3 = 1 := by omega
  rcases hb3 with rfl | rfl
  · simp only [↓reduceIte]
    rcases hr1 : runB tail with _ | ⟨q1, t1⟩
    · rfl
    · dsimp only
      have ht1 := iterRB_step_none h hr1
      split_ifs with hq1
      · exact ih t1 ht1 1 1 0
      · rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
        · rfl
        · dsimp only
          have ht2 := iterRB_mono_one ht1 hr2
          split_ifs with hq2
          · exact ih t2 ht2 0 1 1
          · rcases hr3 : runB t2 with _ | ⟨q3, t3⟩
            · rfl
            · dsimp only
              have ht3 := iterRB_mono_one ht2 hr3
              split_ifs <;> exact ih t3 ht3 _ _ _
  · simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
    rcases hr1 : runB tail with _ | ⟨q1, t1⟩
    · rfl
    · dsimp only
      have ht1 := iterRB_step_none h hr1
      split_ifs with hq1
      · exact ih t1 ht1 0 1 1
      · rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
        · rfl
        · dsimp only
          have ht2 := iterRB_mono_one ht1 hr2
          split_ifs <;> exact ih t2 ht2 _ _ _

private theorem iterRB_zero4 : ∀ (c : ℕ) (tail : List (Fin 2)),
    iterRB c tail = none → ∀ b1 b2 b3, iterRB (3 * c + 3) (0 :: b1 :: b2 :: b3 :: tail) = none
  | 0, _, h, _, _, _ => nomatch h
  | c + 1, tail, h, b1, b2, b3 => by
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    have hb2 : b2 = 0 ∨ b2 = 1 := by omega
    rcases hb1 with rfl | rfl
    · rcases hb2 with rfl | rfl
      · have h1 : iterRB (3 * c + 5) (0 :: 0 :: 0 :: b3 :: tail) = none := by
          rw [show 3 * c + 5 = (3 * c + 4) + 1 by omega]
          change (match runB (0 :: 0 :: 0 :: b3 :: tail) with
            | none => none
            | some (_, d') => iterRB (3 * c + 4) d') = none
          rw [runB_zero4]
          simp only [↓reduceIte]
          exact iterRB_zero11 h (iterRB_zero4 c) b3
        exact iterRB_mono (by omega) h1
      · have h1 : iterRB (3 * c + 5) (0 :: 0 :: 0 :: b3 :: tail) = none := by
          rw [show 3 * c + 5 = (3 * c + 4) + 1 by omega]
          change (match runB (0 :: 0 :: 0 :: b3 :: tail) with
            | none => none
            | some (_, d') => iterRB (3 * c + 4) d') = none
          rw [runB_zero4]
          simp only [↓reduceIte]
          exact iterRB_zero11 h (iterRB_zero4 c) b3
        rw [show 3 * (c + 1) + 3 = (3 * c + 5) + 1 by omega]
        change (match runB (0 :: 0 :: 1 :: b3 :: tail) with
          | none => none
          | some (_, d') => iterRB (3 * c + 5) d') = none
        rw [runB_zero4]
        simp only [↓reduceIte, show ¬((1 : Fin 2) = 0) by decide]
        exact h1
    · rcases hb2 with rfl | rfl
      · have h1 : iterRB 1 (0 :: 1 :: 0 :: b3 :: tail) = none := by
          simp only [iterRB, runB_zero4, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
        exact iterRB_mono (by omega) h1
      · exact iterRB_mono (by omega) (iterRB_zero11 h (iterRB_zero4 c) b3)

private theorem iterRB_one : ∀ (c M : ℕ) (rest : List (Fin 2)),
    iterRB c rest = none →
    (∀ w, w.length = rest.length → iterRB M (0 :: w) = none) →
    iterRB (c + M) (1 :: rest) = none
  | 0, _, _, h, _ => nomatch h
  | c + 1, M, rest, h, h0 => by
    rw [Nat.succ_add]
    change (match runB (1 :: rest) with
      | none => none
      | some (_, d') => iterRB (c + M) d') = none
    rw [runB_one]
    rcases hr1 : runB rest with _ | ⟨q1, d1⟩
    · rfl
    · dsimp only
      have hd1_none := iterRB_step_none h hr1
      have hd1_len := (runB_spec rest hr1).2
      split_ifs with hq1
      · exact iterRB_one c M d1 hd1_none (fun w hw => h0 w (by omega))
      · rcases hr2 : runB d1 with _ | ⟨q2, d2⟩
        · rfl
        · dsimp only
          have hd2_none := iterRB_mono_one hd1_none hr2
          have hd2_len := (runB_spec d1 hr2).2
          split_ifs with hq2
          · exact iterRB_mono (by omega) (h0 d2 (by omega))
          · exact iterRB_one c M d2 hd2_none (fun w hw => h0 w (by omega))

private theorem iterRB_pow4 : ∀ (n : ℕ) (d : List (Fin 2)),
    d.length = n → iterRB (4 ^ n) d = none := by
  intro n
  refine Nat.strongRecOn n (fun n ih d hn => ?_)
  rcases d with _ | ⟨b0, rest⟩
  · subst hn; rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨rest.length, by simp at hn; omega⟩
    have hrest_len : rest.length = m := by simp at hn; exact hn
    have h0 : ∀ w : List (Fin 2), w.length = m → iterRB (3 * 4 ^ m) (0 :: w) = none := by
      intro w hw
      rcases w with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩
      · have hm0 : m = 0 := by simp at hw; omega
        subst hm0; rfl
      · have hm1 : m = 1 := by simp at hw; omega
        subst hm1
        have h1 : iterRB 1 [0, b1] = none := rfl
        exact iterRB_mono (by decide) h1
      · have hm2 : m = 2 := by simp at hw; omega
        subst hm2
        have hb1 : b1 = 0 ∨ b1 = 1 := by omega
        have hb2 : b2 = 0 ∨ b2 = 1 := by omega
        have h3 : iterRB 3 [0, b1, b2] = none := by
          rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> rfl
        exact iterRB_mono (by decide) h3
      · have htail_lt : tail.length < m + 1 := by simp at hw; omega
        have htail_none := ih tail.length htail_lt tail rfl
        have hz := iterRB_zero4 (4 ^ tail.length) tail htail_none b1 b2 b3
        have hp1 : 1 ≤ 4 ^ tail.length := Nat.one_le_pow _ _ (by decide)
        have hle : 3 * 4 ^ tail.length + 3 ≤ 3 * 4 ^ m := by
          have hm_eq : m = tail.length + 3 := by simp at hw; omega
          rw [hm_eq]
          simp [Nat.pow_succ]
          omega
        exact iterRB_mono hle hz
    have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl
    · exact iterRB_mono (by simp [Nat.pow_succ]; omega) (h0 rest hrest_len)
    · have hrest_none := ih m (by omega) rest hrest_len
      have hone := iterRB_one (4 ^ m) (3 * 4 ^ m) rest hrest_none
        (fun w hw => h0 w (by omega))
      rwa [show 4 ^ m + 3 * 4 ^ m = 4 ^ (m + 1) by simp [Nat.pow_succ]; omega] at hone

private def enterD (w : List (Fin 2)) : Option (List (Fin 2)) :=
  match runB (0 :: w) with
  | some (_, _ :: w') => some w'
  | _ => none

private theorem runB_zero_eq_enterD (w : List (Fin 2)) :
    runB (0 :: w) = (enterD w).map (fun w' => (3, 0 :: w')) := by
  unfold enterD
  rcases h : runB (0 :: w) with _ | ⟨q, d'⟩
  · rfl
  · obtain ⟨rfl, w', rfl, _⟩ := runB_zero_head w h
    rfl

private def iterED : ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, w => some w
  | c + 1, w =>
    match enterD w with
    | none => none
    | some w' => iterED c w'

private theorem iterED_add : ∀ (a b : ℕ) (w : List (Fin 2)),
    iterED (a + b) w = (iterED a w).bind (iterED b)
  | 0, b, w => by simp [iterED]
  | a + 1, b, w => by
    rw [Nat.succ_add]
    simp only [iterED]
    rcases enterD w with _ | w'
    · rfl
    · exact iterED_add a b w'

private theorem iterRB_zero_eq_iterED : ∀ (c : ℕ) (w : List (Fin 2)),
    iterRB c (0 :: w) = (iterED c w).map (fun w' => 0 :: w')
  | 0, _ => rfl
  | c + 1, w => by
    simp only [iterRB, iterED, runB_zero_eq_enterD]
    rcases enterD w with _ | w'
    · rfl
    · exact iterRB_zero_eq_iterED c w'

private theorem iterED_pow4_le {c : ℕ} (w : List (Fin 2))
    (hle : 4 ^ (w.length + 1) ≤ c) : iterED c w = none := by
  have hrb := iterRB_mono hle (iterRB_pow4 (w.length + 1) (0 :: w) (by simp))
  rw [iterRB_zero_eq_iterED] at hrb
  rcases he : iterED c w with _ | w'
  · rfl
  · rw [he] at hrb; simp at hrb

private theorem enterD_len {w w' : List (Fin 2)} (h : enterD w = some w') :
    w'.length = w.length := by
  have h0 : runB (0 :: w) = some (3, 0 :: w') := by
    rw [runB_zero_eq_enterD, h]
    rfl
  have hlen := (runB_spec (0 :: w) h0).2
  simp at hlen
  exact hlen

private theorem iterED_len : ∀ (c : ℕ) {w w' : List (Fin 2)},
    iterED c w = some w' → w'.length = w.length
  | 0, _, _, h => by simp [iterED] at h; subst h; rfl
  | c + 1, w, w', h => by
    simp only [iterED] at h
    rcases he : enterD w with _ | w1
    · rw [he] at h; nomatch h
    · rw [he] at h
      exact (iterED_len c h).trans (enterD_len he)

private theorem runB_10 (w : List (Fin 2)) :
    runB (1 :: 0 :: w) = (enterD w).map (fun w' => (4, 1 :: 0 :: w')) := by
  rw [runB_one, runB_zero_eq_enterD]
  rcases enterD w with _ | w' <;> rfl

private theorem runB_110 (w : List (Fin 2)) :
    runB (1 :: 1 :: 0 :: w) = (iterED 2 w).map (fun w' => (0, 1 :: 1 :: 0 :: w')) := by
  rw [runB_one, runB_10]
  rcases he1 : enterD w with _ | w1
  · simp [iterED, he1]
  · simp only [Option.map_some, show ¬((4 : Fin 6) = 3) by decide, ↓reduceIte, runB_10, iterED, he1]
    rcases enterD w1 with _ | w2 <;> rfl

private theorem enterD_F1 (u : List (Fin 2)) :
    enterD (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u) =
      (iterED 2 u).map (fun u' => 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u') := by
  unfold enterD
  rw [runB_zero4, runB_110]
  rcases iterED 2 u with _ | u' <;> rfl

private theorem iterED_F1 : ∀ (c : ℕ) (u : List (Fin 2)),
    iterED c (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u) =
      (iterED (2 * c) u).map (fun u' => 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u')
  | 0, _ => rfl
  | c + 1, u => by
    rw [show 2 * (c + 1) = 2 + 2 * c by omega, iterED_add 2 (2 * c) u]
    change (match enterD (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u) with
      | none => none
      | some w' => iterED c w') = _
    rw [enterD_F1]
    rcases iterED 2 u with _ | u2
    · rfl
    · exact iterED_F1 c u2

private theorem iterED_two_G5 (u : List (Fin 2)) :
    iterED 2 (1 :: 1 :: 1 :: 1 :: 0 :: u) =
      (iterED 2 u).map (fun u' => 1 :: 1 :: 1 :: 1 :: 0 :: u') := by
  have hed1 : enterD (1 :: 1 :: 1 :: 1 :: 0 :: u) =
      (iterED 2 u).map (fun u2 => 0 :: 0 :: 1 :: 1 :: 0 :: u2) := by
    unfold enterD
    rw [runB_zero4]
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runB_10]
    rcases he1 : enterD u with _ | u1
    · simp [iterED, he1]
    · simp only [Option.map_some, show ¬((4 : Fin 6) = 3) by decide, ↓reduceIte, runB_10, iterED, he1]
      rcases enterD u1 with _ | u2 <;> rfl
  conv_lhs => unfold iterED
  rw [hed1]
  rcases iterED 2 u with _ | u2
  · rfl
  · simp [iterED, enterD, runB_zero4]

private theorem iterED_even_G5 : ∀ (m : ℕ) (u : List (Fin 2)),
    iterED (2 * m) (1 :: 1 :: 1 :: 1 :: 0 :: u) =
      (iterED (2 * m) u).map (fun u' => 1 :: 1 :: 1 :: 1 :: 0 :: u')
  | 0, _ => rfl
  | m + 1, u => by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega,
      iterED_add 2 (2 * m) (1 :: 1 :: 1 :: 1 :: 0 :: u),
      iterED_add 2 (2 * m) u, iterED_two_G5]
    rcases iterED 2 u with _ | u2
    · rfl
    · exact iterED_even_G5 m u2

private theorem runB_G5 (v : List (Fin 2)) :
    runB (1 :: 1 :: 1 :: 1 :: 0 :: v) =
      (iterED 4 v).map (fun v4 => (4, 1 :: 0 :: 1 :: 1 :: 0 :: v4)) := by
  have h1110 : runB (1 :: 1 :: 1 :: 0 :: v) =
      (iterED 4 v).map (fun v4 => (3, 0 :: 1 :: 1 :: 0 :: v4)) := by
    have h4 : iterED 4 v = (iterED 2 v).bind (iterED 2) := iterED_add 2 2 v
    rw [h4, runB_one, runB_110]
    rcases iterED 2 v with _ | v2
    · rfl
    · simp only [Option.map_some, Option.bind_some, show ¬((0 : Fin 6) = 3) by decide, ↓reduceIte, runB_110]
      rcases iterED 2 v2 with _ | v4 <;> rfl
  rw [runB_one, h1110]
  rcases iterED 4 v with _ | v4 <;> rfl

private theorem iterED_two_110_G5 (v : List (Fin 2)) :
    iterED 2 (1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: v) =
      ((iterED 4 v).bind (fun v4 => iterED 2 (1 :: 1 :: 0 :: v4))).map
        (fun w => 1 :: 1 :: 1 :: 1 :: 0 :: w) := by
  have hed1 : enterD (1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: v) =
      ((iterED 4 v).bind (fun v4 => iterED 2 (1 :: 1 :: 0 :: v4))).map
        (fun w => 0 :: 0 :: 1 :: 1 :: 0 :: w) := by
    unfold enterD
    rw [runB_zero4]
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, runB_G5]
    rcases iterED 4 v with _ | v4
    · rfl
    · simp only [Option.map_some, Option.bind_some,
        show ¬((4 : Fin 6) = 0 ∨ (4 : Fin 6) = 3) by decide, ↓reduceIte, runB_10]
      rcases he1 : enterD (1 :: 1 :: 0 :: v4) with _ | w1
      · simp [iterED, he1]
      · simp only [Option.map_some, show ¬((4 : Fin 6) = 3) by decide, ↓reduceIte,
          runB_10, iterED, he1]
        rcases enterD w1 with _ | w2 <;> rfl
  conv_lhs => unfold iterED
  rw [hed1]
  rcases (iterED 4 v).bind (fun v4 => iterED 2 (1 :: 1 :: 0 :: v4)) with _ | w
  · rfl
  · simp [iterED, enterD, runB_zero4]

private theorem enterD_110_good {w : List (Fin 2)} (hk : getK w ≠ 1) :
    enterD (1 :: 1 :: 0 :: w) = (runB w).map (fun x => 1 :: 1 :: 0 :: x.2) := by
  unfold enterD
  rw [runB_zero4]
  simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
  rcases hr : runB w with _ | ⟨q1, w1⟩
  · rfl
  · obtain ⟨hk_lt, _, hq1⟩ := runB_getK w.length w rfl q1 w1 hr
    have hq03 : q1 = 0 ∨ q1 = 3 := by
      have h02 : getK w = 0 ∨ getK w = 2 := by omega
      rcases h02 with h0 | h2
      · simp [h0] at hq1; omega
      · simp [h2] at hq1; omega
    dsimp only
    rw [if_pos hq03]
    rfl

private theorem iterED_110_good : ∀ (c : ℕ) {w : List (Fin 2)},
    getK w ≠ 1 → iterED c (1 :: 1 :: 0 :: w) = (iterRB c w).map (fun w' => 1 :: 1 :: 0 :: w')
  | 0, _, _ => rfl
  | c + 1, w, hk => by
    simp only [iterED, iterRB, enterD_110_good hk]
    rcases hr : runB w with _ | ⟨q1, w1⟩
    · rfl
    · have hk1 : getK w1 ≠ 1 := by
        have hkeq := (runB_getK w.length w rfl q1 w1 hr).2.1
        omega
      exact iterED_110_good c hk1

private theorem runB_getK_one_shape {z z' : List (Fin 2)} {q : Fin 6}
    (hk : getK z = 1) (hr : runB z = some (q, z')) :
    q = 4 ∧ getK z' = 1 ∧ ∃ v, z' = 1 :: 0 :: v ∧ v.length + 2 = z.length := by
  obtain ⟨_, hk', hq⟩ := runB_getK z.length z rfl q z' hr
  have hq4 : q = 4 := by simpa [hk] using hq
  have hz_len := (runB_spec z hr).2
  rcases z with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, sub⟩⟩⟩
  · simp [getK] at hk
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    rcases hb0 with rfl | rfl <;> simp [getK] at hk
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    rcases hb0 with rfl | rfl
    · simp [getK] at hk
    · rcases hb1 with rfl | rfl
      · nomatch hr
      · simp [getK] at hk
  · have hb0 : b0 = 0 ∨ b0 = 1 := by omega
    have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    have hb2 : b2 = 0 ∨ b2 = 1 := by omega
    rcases hb0 with rfl | rfl
    · simp [getK] at hk
    · rcases hb1 with rfl | rfl
      · rw [runB_10] at hr
        rcases he : enterD (b2 :: sub) with _ | w'
        · rw [he] at hr; nomatch hr
        · rw [he] at hr
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
          rcases hr with ⟨_, rfl⟩
          exact ⟨hq4, by omega, w', rfl, by simp [enterD_len he]⟩
      · rcases hb2 with rfl | rfl
        · simp [getK] at hk
        · have hk_sub : getK sub = 1 := by rwa [getK_111] at hk
          have hk_11sub : getK (1 :: 1 :: sub) = 0 := by
            simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk_sub]
          rw [runB_one] at hr
          rcases hr1 : runB (1 :: 1 :: sub) with _ | ⟨q1, d1⟩
          · rw [hr1] at hr; nomatch hr
          · rw [hr1] at hr; dsimp only at hr
            have hq1_eq := (runB_getK (1 :: 1 :: sub).length (1 :: 1 :: sub) rfl q1 d1 hr1).2.2
            have hq1_3 : q1 = 3 := by simpa [hk_11sub] using hq1_eq
            subst hq1_3
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
            rcases hr with ⟨_, rfl⟩
            have hd1_len := (runB_spec (1 :: 1 :: sub) hr1).2
            have hd1_0 : ∃ v, d1 = 0 :: v := by
              rw [runB_one] at hr1
              rcases hr_a : runB (1 :: sub) with _ | ⟨qa, da⟩
              · rw [hr_a] at hr1; nomatch hr1
              · rw [hr_a] at hr1; dsimp only at hr1
                have hk_1sub : getK (1 :: sub) = 2 := by
                  simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk_sub]
                have hqa_0 : qa = 0 := by
                  simpa [hk_1sub] using (runB_getK (1 :: sub).length (1 :: sub) rfl qa da hr_a).2.2
                subst hqa_0
                rw [if_neg (by decide)] at hr1
                rcases hr_b : runB da with _ | ⟨qb, db⟩
                · rw [hr_b] at hr1; nomatch hr1
                · rw [hr_b] at hr1; dsimp only at hr1
                  have hk_da : getK da = 2 := by
                    simpa [hk_1sub] using (runB_getK (1 :: sub).length (1 :: sub) rfl 0 da hr_a).2.1
                  have hqb_0 : qb = 0 := by
                    simpa [hk_da] using (runB_getK da.length da rfl qb db hr_b).2.2
                  subst hqb_0
                  simp only [↓reduceIte, true_or, Option.some.injEq, Prod.mk.injEq] at hr1
                  exact ⟨db, hr1.2.symm⟩
            obtain ⟨v, rfl⟩ := hd1_0
            exact ⟨hq4, by omega, v, rfl, by simp at hd1_len; omega⟩

private theorem iterED_two_110_getK_one {z1 y : List (Fin 2)}
    (hk : getK z1 = 1) (hy : iterED 2 (1 :: 1 :: 0 :: z1) = some y) :
    ∃ v, y = 1 :: 1 :: 1 :: 1 :: 0 :: v ∧ v.length + 2 = z1.length := by
  simp only [iterED] at hy
  rcases he1 : enterD (1 :: 1 :: 0 :: z1) with _ | w1
  · rw [he1] at hy; nomatch hy
  · rw [he1] at hy
    unfold enterD at he1
    rw [runB_zero4] at he1
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte] at he1
    rcases hr1 : runB z1 with _ | ⟨q1, t1⟩
    · rw [hr1] at he1; nomatch he1
    · rw [hr1] at he1; dsimp only at he1
      obtain ⟨rfl, hkt1, _⟩ := runB_getK_one_shape hk hr1
      rw [if_neg (by decide)] at he1
      rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
      · rw [hr2] at he1; nomatch he1
      · rw [hr2] at he1; dsimp only at he1
        obtain ⟨rfl, hkt2, _⟩ := runB_getK_one_shape hkt1 hr2
        rw [if_neg (by decide)] at he1
        rcases hr3 : runB t2 with _ | ⟨q3, t3⟩
        · rw [hr3] at he1; nomatch he1
        · rw [hr3] at he1; dsimp only at he1
          obtain ⟨rfl, _, v, rfl, hv_len⟩ := runB_getK_one_shape hkt2 hr3
          rw [if_neg (by decide)] at he1
          simp only [Option.some.injEq] at he1
          subst he1
          have ht2_len := (runB_spec t1 hr2).2
          have ht1_len := (runB_spec z1 hr1).2
          simp only [enterD, runB_zero4, ↓reduceIte, Option.some.injEq] at hy
          exact ⟨v, hy.symm, by omega⟩

private def genStep (p q : ℕ) (z : List (Fin 2)) : Option (List (Fin 2)) :=
  (iterED (2 * p) z).bind (fun z1 => iterED (2 * q) (1 :: 1 :: 0 :: z1))

private def iterGen : ℕ → ℕ → ℕ → List (Fin 2) → Option (List (Fin 2))
  | 0, _, _, z => some z
  | M + 1, p, q, z =>
    match genStep p q z with
    | none => none
    | some z' => iterGen M p q z'

private theorem iterGen_add : ∀ (a b p q : ℕ) (z : List (Fin 2)),
    iterGen (a + b) p q z = (iterGen a p q z).bind (iterGen b p q)
  | 0, b, p, q, z => by simp [iterGen]
  | a + 1, b, p, q, z => by
    rw [Nat.succ_add]
    simp only [iterGen]
    rcases genStep p q z with _ | z'
    · rfl
    · exact iterGen_add a b p q z'

private theorem genStep_F1 (p q : ℕ) (u : List (Fin 2)) :
    genStep p q (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u) =
      (genStep (2 * p) (2 * q) u).map (fun u' => 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u') := by
  unfold genStep
  rw [iterED_F1 (2 * p) u]
  rcases iterED (2 * (2 * p)) u with _ | u1
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    change iterED (2 * q) (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u1) = _
    rw [iterED_F1 (2 * q) (1 :: 1 :: 0 :: u1)]

private theorem iterGen_F1 : ∀ (M p q : ℕ) (u : List (Fin 2)),
    iterGen M p q (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u) =
      (iterGen M (2 * p) (2 * q) u).map (fun u' => 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u')
  | 0, _, _, _ => rfl
  | M + 1, p, q, u => by
    simp only [iterGen, genStep_F1]
    rcases genStep (2 * p) (2 * q) u with _ | u'
    · rfl
    · exact iterGen_F1 M p q u'

private theorem genStep_G5 (p q' : ℕ) (u : List (Fin 2)) :
    genStep p (q' + 1) (1 :: 1 :: 1 :: 1 :: 0 :: u) =
      (genStep (p + 2) (q' + 1) u).map (fun u' => 1 :: 1 :: 1 :: 1 :: 0 :: u') := by
  unfold genStep
  rw [iterED_even_G5 p u, show 2 * (p + 2) = 2 * p + 4 by omega, iterED_add (2 * p) 4 u]
  rcases iterED (2 * p) u with _ | v
  · rfl
  · simp only [Option.map_some, Option.bind_some]
    rw [show 2 * (q' + 1) = 2 + 2 * q' by omega,
      iterED_add 2 (2 * q') (1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: v), iterED_two_110_G5]
    rcases iterED 4 v with _ | v4
    · rfl
    · simp only [Option.bind_some, iterED_add 2 (2 * q') (1 :: 1 :: 0 :: v4)]
      rcases iterED 2 (1 :: 1 :: 0 :: v4) with _ | w
      · rfl
      · simp only [Option.map_some, Option.bind_some, iterED_even_G5 q' w]

private theorem iterGen_G5 : ∀ (M p q' : ℕ) (u : List (Fin 2)),
    iterGen M p (q' + 1) (1 :: 1 :: 1 :: 1 :: 0 :: u) =
      (iterGen M (p + 2) (q' + 1) u).map (fun u' => 1 :: 1 :: 1 :: 1 :: 0 :: u')
  | 0, _, _, _ => rfl
  | M + 1, p, q', u => by
    simp only [iterGen, genStep_G5]
    rcases genStep (p + 2) (q' + 1) u with _ | u'
    · rfl
    · exact iterGen_G5 M p q' u'

private theorem genStep_entry (p q' : ℕ) (z : List (Fin 2)) :
    genStep p (q' + 1) z = none ∨
    (∃ v, genStep p (q' + 1) z = some (1 :: 1 :: 1 :: 1 :: 0 :: v) ∧ v.length ≤ z.length) ∨
    iterGen 2 p (q' + 1) z = none ∨
    (∃ u, iterGen 2 p (q' + 1) z = some (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: u) ∧ u.length = z.length) := by
  rcases hz1 : iterED (2 * p) z with _ | z1
  · exact Or.inl (by simp [genStep, hz1])
  · have hz1_len := iterED_len (2 * p) hz1
    by_cases hk : getK z1 = 1
    · have hsplit : iterED (2 * (q' + 1)) (1 :: 1 :: 0 :: z1) =
          (iterED 2 (1 :: 1 :: 0 :: z1)).bind (iterED (2 * q')) := by
        rw [show 2 * (q' + 1) = 2 + 2 * q' by omega, iterED_add]
      rcases hy : iterED 2 (1 :: 1 :: 0 :: z1) with _ | y
      · refine Or.inl ?_
        simp [genStep, hz1, hsplit, hy]
      · obtain ⟨v0, rfl, hv0_len⟩ := iterED_two_110_getK_one hk hy
        have hrem := iterED_even_G5 q' v0
        rcases hv : iterED (2 * q') v0 with _ | v
        · refine Or.inl ?_
          simp [genStep, hz1, hsplit, hy, hrem, hv]
        · refine Or.inr (Or.inl ⟨v, ?_, ?_⟩)
          · simp [genStep, hz1, hsplit, hy, hrem, hv]
          · have hv_len := iterED_len (2 * q') hv
            omega
    · have hed_good := iterED_110_good (2 * (q' + 1)) hk
      rcases hrb1 : iterRB (2 * (q' + 1)) z1 with _ | z2
      · refine Or.inl ?_
        simp [genStep, hz1, hed_good, hrb1]
      · obtain ⟨hz2_len, hz2_k⟩ := iterRB_spec (2 * (q' + 1)) hrb1
        have hstep1 : genStep p (q' + 1) z = some (1 :: 1 :: 0 :: z2) := by
          simp [genStep, hz1, hed_good, hrb1]
        have hinter2 : ∀ g, genStep p (q' + 1) (1 :: 1 :: 0 :: z2) = g →
            iterGen 2 p (q' + 1) z = g := by
          intro g hg
          simp only [iterGen, hstep1, hg]
          rcases g with _ | _ <;> rfl
        have hk2 : getK z2 ≠ 1 := by omega
        have hed2 := iterED_110_good (2 * p) hk2
        rcases hrb2 : iterRB (2 * p) z2 with _ | z3
        · refine Or.inr (Or.inr (Or.inl (hinter2 none ?_)))
          simp [genStep, hed2, hrb2]
        · obtain ⟨hz3_len, _⟩ := iterRB_spec (2 * p) hrb2
          have hf1 := iterED_F1 (2 * (q' + 1)) z3
          rcases hed3 : iterED (2 * (2 * (q' + 1))) z3 with _ | u
          · refine Or.inr (Or.inr (Or.inl (hinter2 none ?_)))
            simp [genStep, hed2, hrb2, hf1, hed3]
          · refine Or.inr (Or.inr (Or.inr ⟨u, hinter2 _ ?_, ?_⟩))
            · simp [genStep, hed2, hrb2, hf1, hed3]
            · have hu_len := iterED_len (2 * (2 * (q' + 1))) hed3
              omega

private theorem genStep_terminates_aux :
    ∀ (rem n p q' : ℕ) (z : List (Fin 2)),
      4 ^ (n + 1) - p = rem →
      2 ≤ p →
      z.length ≤ n →
      ∃ M : ℕ, iterGen M p (q' + 1) z = none := by
  intro rem
  refine Nat.strongRecOn rem (fun rem ih n p q' z hrem hp hz => ?_)
  by_cases hbig : 4 ^ (n + 1) ≤ 2 * p
  · refine ⟨1, ?_⟩
    have hpow : 4 ^ (z.length + 1) ≤ 2 * p :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hbig
    simp [iterGen, genStep, iterED_pow4_le z hpow]
  · rcases genStep_entry p q' z with h0 | ⟨v, hv, hv_len⟩ | h2 | ⟨u, hu, hu_len⟩
    · exact ⟨1, by simp [iterGen, h0]⟩
    · have hp_lt : 4 ^ (n + 1) - (p + 2) < rem := by omega
      obtain ⟨M, hM⟩ := ih (4 ^ (n + 1) - (p + 2)) hp_lt n (p + 2) q' v rfl (by omega) (by omega)
      refine ⟨1 + M, ?_⟩
      rw [iterGen_add, show iterGen 1 p (q' + 1) z = some (1 :: 1 :: 1 :: 1 :: 0 :: v) by
        simp [iterGen, hv]]
      simp [iterGen_G5, hM]
    · exact ⟨2, h2⟩
    · have hp_lt : 4 ^ (n + 1) - 2 * p < rem := by omega
      obtain ⟨M, hM⟩ :=
        ih (4 ^ (n + 1) - 2 * p) hp_lt n (2 * p) (2 * q' + 1) u rfl (by omega) (by omega)
      refine ⟨2 + M, ?_⟩
      rw [iterGen_add, hu]
      simp only [Option.bind_some, iterGen_F1, show 2 * (q' + 1) = 2 * q' + 1 + 1 by omega, hM,
        Option.map_none]

private def stepFrontier (ql : Fin 6) (d : List (Fin 2)) : Option (Fin 6 × List (Fin 2)) :=
  if ql = 0 ∨ ql = 4 then
    match runB d with
    | none => none
    | some (q1, d1) =>
      if q1 = 0 ∨ q1 = 3 then some (3, 0 :: d1)
      else some (0, 1 :: d1)
  else
    match runB d with
    | none => none
    | some (q1, d1) =>
      if q1 = 3 then some (0, 1 :: 1 :: d1)
      else
        match runB d1 with
        | none => none
        | some (q2, d2) =>
          if q2 = 0 ∨ q2 = 3 then some (3, 0 :: 0 :: d2)
          else some (3, 0 :: 1 :: d2)

private def iterFrontier : ℕ → Fin 6 → List (Fin 2) → Option (Fin 6 × List (Fin 2))
  | 0, ql, d => some (ql, d)
  | M + 1, ql, d =>
    match stepFrontier ql d with
    | none => none
    | some (ql', d') => iterFrontier M ql' d'

private theorem iterFrontier_add : ∀ (a b : ℕ) (ql : Fin 6) (d : List (Fin 2)),
    iterFrontier (a + b) ql d =
      match iterFrontier a ql d with
      | none => none
      | some (ql', d') => iterFrontier b ql' d'
  | 0, b, ql, d => by simp [iterFrontier]
  | a + 1, b, ql, d => by
    rw [Nat.succ_add]
    simp only [iterFrontier]
    rcases stepFrontier ql d with _ | ⟨ql1, d1⟩
    · rfl
    · exact iterFrontier_add a b ql1 d1

private theorem stepFrontier_W9 (z : List (Fin 2)) :
    iterFrontier 2 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z) =
      (genStep 2 1 z).map (fun z' => (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z')) := by
  have hs1 : stepFrontier 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z) =
      (iterED 4 z).map (fun z1 => (3, 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z1)) := by
    unfold stepFrontier
    rw [if_pos (Or.inl rfl), runB_110, iterED_F1 2 z]
    rcases iterED 4 z with _ | z1 <;> rfl
  simp only [iterFrontier, hs1, genStep, show 2 * 2 = 4 by rfl, show 2 * 1 = 2 by rfl]
  rcases iterED 4 z with _ | z1
  · rfl
  · simp only [Option.map_some, Option.bind_some, stepFrontier,
      show ¬((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 4) by decide, ↓reduceIte,
      runB_zero_eq_enterD, enterD_F1]
    rcases iterED 2 (1 :: 1 :: 0 :: z1) with _ | z' <;> rfl

private theorem iterFrontier_W9 : ∀ (M : ℕ) (z : List (Fin 2)),
    iterFrontier (2 * M) 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z) =
      (iterGen M 2 1 z).map (fun z' => (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z'))
  | 0, _ => rfl
  | M + 1, z => by
    rw [show 2 * (M + 1) = 2 + 2 * M by omega,
      iterFrontier_add 2 (2 * M) 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z),
      stepFrontier_W9]
    simp only [iterGen]
    rcases hgs : genStep 2 1 z with _ | z'
    · rfl
    · exact iterFrontier_W9 M z'

private theorem frontier_from_F1_good {w3 : List (Fin 2)} (hk3 : getK w3 ≠ 1) :
    iterFrontier 2 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: w3) = none ∨
    ∃ z, iterFrontier 2 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: w3) =
      some (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z) := by
  have hs1 : stepFrontier 0 (1 :: 1 :: 0 :: 1 :: 1 :: 0 :: w3) =
      (iterRB 2 w3).map (fun w4 => (3, 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: w4)) := by
    unfold stepFrontier
    rw [if_pos (Or.inl rfl), runB_110, iterED_110_good 2 hk3]
    rcases iterRB 2 w3 with _ | w4 <;> rfl
  rcases hrb : iterRB 2 w3 with _ | w4
  · exact Or.inl (by simp [iterFrontier, hs1, hrb])
  · rw [hrb] at hs1
    simp only [Option.map_some] at hs1
    have hs2 : stepFrontier 3 (0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: w4) =
        (iterED 2 w4).map (fun z => (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z)) := by
      unfold stepFrontier
      rw [if_neg (by decide), runB_zero_eq_enterD, enterD_F1]
      rcases iterED 2 w4 with _ | z <;> rfl
    rcases hed : iterED 2 w4 with _ | z
    · exact Or.inl (by simp [iterFrontier, hs1, hs2, hed])
    · exact Or.inr ⟨z, by simp [iterFrontier, hs1, hs2, hed]⟩

private theorem frontier_from_zero3 (w : List (Fin 2)) :
    ∃ K : ℕ,
      iterFrontier K 3 (0 :: w) = none ∨
      ∃ z, iterFrontier K 3 (0 :: w) =
        some (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: z) := by
  have hs1 : stepFrontier 3 (0 :: w) = (enterD w).map (fun w1 => (0, 1 :: 1 :: 0 :: w1)) := by
    unfold stepFrontier
    rw [if_neg (by decide), runB_zero_eq_enterD]
    rcases enterD w with _ | w1 <;> rfl
  rcases hw1 : enterD w with _ | w1
  · exact ⟨1, Or.inl (by simp [iterFrontier, hs1, hw1])⟩
  · have hs2 : stepFrontier 0 (1 :: 1 :: 0 :: w1) =
        (iterED 2 w1).map (fun w2 => (3, 0 :: 1 :: 1 :: 0 :: w2)) := by
      unfold stepFrontier
      rw [if_pos (Or.inl rfl), runB_110]
      rcases iterED 2 w1 with _ | w2 <;> rfl
    rcases hw2 : iterED 2 w1 with _ | w2
    · exact ⟨2, Or.inl (by simp [iterFrontier, hs1, hw1, hs2, hw2])⟩
    · have h2 : iterFrontier 2 3 (0 :: w) = some (3, 0 :: 1 :: 1 :: 0 :: w2) := by
        simp [iterFrontier, hs1, hw1, hs2, hw2]
      by_cases hk2 : getK w2 = 1
      · have hs34 : iterFrontier 2 3 (0 :: 1 :: 1 :: 0 :: w2) = none ∨
            ∃ t5, iterFrontier 2 3 (0 :: 1 :: 1 :: 0 :: w2) =
              some (3, 0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t5) := by
          have hed1 : enterD (1 :: 1 :: 0 :: w2) = none ∨
              ∃ t3, enterD (1 :: 1 :: 0 :: w2) = some (0 :: 0 :: 1 :: t3) ∧ getK t3 = 1 := by
            unfold enterD
            rw [runB_zero4]
            simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
            rcases hr1 : runB w2 with _ | ⟨q1, t1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, hkt1, _⟩ := runB_getK_one_shape hk2 hr1
              dsimp only
              rw [if_neg (by decide)]
              rcases hr2 : runB t1 with _ | ⟨q2, t2⟩
              · exact Or.inl rfl
              · obtain ⟨rfl, hkt2, _⟩ := runB_getK_one_shape hkt1 hr2
                dsimp only
                rw [if_neg (by decide)]
                rcases hr3 : runB t2 with _ | ⟨q3, t3⟩
                · exact Or.inl rfl
                · obtain ⟨rfl, hkt3, _⟩ := runB_getK_one_shape hkt2 hr3
                  dsimp only
                  rw [if_neg (by decide)]
                  exact Or.inr ⟨t3, rfl, hkt3⟩
          rcases hed1 with hnone | ⟨t3, ht3, hkt3⟩
          · refine Or.inl ?_
            have hstep3 : stepFrontier 3 (0 :: 1 :: 1 :: 0 :: w2) = none := by
              unfold stepFrontier
              rw [if_neg (by decide), runB_zero_eq_enterD, hnone]
              rfl
            simp [iterFrontier, hstep3]
          · have hstep3 : stepFrontier 3 (0 :: 1 :: 1 :: 0 :: w2) =
                some (0, 1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t3) := by
              unfold stepFrontier
              rw [if_neg (by decide), runB_zero_eq_enterD, ht3]
              rfl
            have hed2 : iterED 2 (0 :: 0 :: 1 :: t3) = none ∨
                ∃ t5, iterED 2 (0 :: 0 :: 1 :: t3) = some (0 :: 0 :: 1 :: t5) := by
              have ha : enterD (0 :: 0 :: 1 :: t3) = some (1 :: 1 :: 1 :: t3) := by
                unfold enterD
                rw [runB_zero4]
                simp
              have hb : iterED 2 (0 :: 0 :: 1 :: t3) = enterD (1 :: 1 :: 1 :: t3) := by
                simp only [iterED, ha]
                rcases enterD (1 :: 1 :: 1 :: t3) with _ | _ <;> rfl
              rw [hb]
              unfold enterD
              rw [runB_zero4]
              simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
              rcases hr4 : runB t3 with _ | ⟨q4, t4⟩
              · exact Or.inl rfl
              · obtain ⟨rfl, hkt4, _⟩ := runB_getK_one_shape hkt3 hr4
                dsimp only
                rw [if_neg (by decide)]
                rcases hr5 : runB t4 with _ | ⟨q5, t5⟩
                · exact Or.inl rfl
                · obtain ⟨rfl, _, _⟩ := runB_getK_one_shape hkt4 hr5
                  dsimp only
                  rw [if_neg (by decide)]
                  exact Or.inr ⟨t5, rfl⟩
            rcases hed2 with hnone2 | ⟨t5, ht5⟩
            · refine Or.inl ?_
              have hstep4 : stepFrontier 0 (1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t3) = none := by
                unfold stepFrontier
                rw [if_pos (Or.inl rfl), runB_110, hnone2]
                rfl
              simp [iterFrontier, hstep3, hstep4]
            · refine Or.inr ⟨t5, ?_⟩
              have hstep4 : stepFrontier 0 (1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t3) =
                  some (3, 0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t5) := by
                unfold stepFrontier
                rw [if_pos (Or.inl rfl), runB_110, ht5]
                rfl
              simp [iterFrontier, hstep3, hstep4]
        rcases hs34 with hnone34 | ⟨t5, ht5⟩
        · refine ⟨4, Or.inl ?_⟩
          rw [iterFrontier_add 2 2 3 (0 :: w), h2]
          exact hnone34
        · have hs5 : stepFrontier 3 (0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t5) =
              some (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 0 :: t5) := by
            have hed5 : enterD (1 :: 1 :: 0 :: 0 :: 0 :: 1 :: t5) =
                some (1 :: 1 :: 0 :: 0 :: 0 :: 0 :: t5) := by
              rw [enterD_110_good (by simp [getK])]
              rcases t5 with _ | ⟨_, _⟩
              · rfl
              · rw [runB_zero4]; simp
            unfold stepFrontier
            rw [if_neg (by decide), runB_zero_eq_enterD, hed5]
            rfl
          refine ⟨7, ?_⟩
          have hpre5 : iterFrontier 5 3 (0 :: w) =
              some (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 0 :: t5) := by
            rw [iterFrontier_add 2 3 3 (0 :: w), h2]
            dsimp only
            rw [iterFrontier_add 2 1 3 (0 :: 1 :: 1 :: 0 :: w2), ht5]
            simp [iterFrontier, hs5]
          rw [iterFrontier_add 5 2 3 (0 :: w), hpre5]
          exact frontier_from_F1_good (by simp [getK])
      · have hs3 : stepFrontier 3 (0 :: 1 :: 1 :: 0 :: w2) =
            (runB w2).map (fun x => (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: x.2)) := by
          unfold stepFrontier
          rw [if_neg (by decide), runB_zero_eq_enterD, enterD_110_good hk2]
          rcases runB w2 with _ | ⟨_, _⟩ <;> rfl
        rcases hrw2 : runB w2 with _ | ⟨qw2, w3⟩
        · refine ⟨3, Or.inl ?_⟩
          rw [iterFrontier_add 2 1 3 (0 :: w), h2]
          simp [iterFrontier, hs3, hrw2]
        · have hk3 : getK w3 ≠ 1 := by
            have := (runB_getK w2.length w2 rfl qw2 w3 hrw2).2.1
            omega
          refine ⟨5, ?_⟩
          have hpre3 : iterFrontier 3 3 (0 :: w) =
              some (0, 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: w3) := by
            rw [iterFrontier_add 2 1 3 (0 :: w), h2]
            simp [iterFrontier, hs3, hrw2]
          rw [iterFrontier_add 3 2 3 (0 :: w), hpre3]
          exact frontier_from_F1_good hk3

private theorem frontier_to_zero3 (ql : Fin 6) (d : List (Fin 2))
    (hql : ql = 0 ∨ ql = 3 ∨ ql = 4) :
    ∃ K : ℕ,
      iterFrontier K ql d = none ∨
      ∃ w, iterFrontier K ql d = some (3, 0 :: w) := by
  by_cases h04 : ql = 0 ∨ ql = 4
  · rcases hr1 : runB d with _ | ⟨q1, d1⟩
    · exact ⟨1, Or.inl (by simp [iterFrontier, stepFrontier, h04, hr1])⟩
    · obtain ⟨hk_lt, hk1, hq1_eq⟩ := runB_getK d.length d rfl q1 d1 hr1
      by_cases hq1 : q1 = 0 ∨ q1 = 3
      · exact ⟨1, Or.inr ⟨d1, by simp [iterFrontier, stepFrontier, h04, hr1, hq1]⟩⟩
      · have hs1 : stepFrontier ql d = some (0, 1 :: d1) := by
          simp [stepFrontier, h04, hr1, hq1]
        have hk_d : getK d = 1 := by
          have hcases : getK d = 0 ∨ getK d = 1 ∨ getK d = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · simp [h0] at hq1_eq; omega
          · exact h1
          · simp [h2] at hq1_eq; omega
        have hk_1d1 : getK (1 :: d1) = 2 := by
          simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk1, hk_d]
        rcases hr2 : runB (1 :: d1) with _ | ⟨q2, d2⟩
        · have hs2 : stepFrontier 0 (1 :: d1) = none := by
            unfold stepFrontier
            rw [if_pos (Or.inl rfl), hr2]
          exact ⟨2, Or.inl (by simp [iterFrontier, hs1, hs2])⟩
        · have hq2_0 : q2 = 0 := by
            simpa [hk_1d1] using (runB_getK (1 :: d1).length (1 :: d1) rfl q2 d2 hr2).2.2
          subst hq2_0
          have hs2 : stepFrontier 0 (1 :: d1) = some (3, 0 :: d2) := by
            unfold stepFrontier
            rw [if_pos (Or.inl rfl), hr2]
            rfl
          exact ⟨2, Or.inr ⟨d2, by simp [iterFrontier, hs1, hs2]⟩⟩
  · have hql3 : ql = 3 := by omega
    subst hql3
    rcases hr1 : runB d with _ | ⟨q1, d1⟩
    · exact ⟨1, Or.inl (by simp [iterFrontier, stepFrontier, hr1])⟩
    · obtain ⟨hk_lt, hk1, hq1_eq⟩ := runB_getK d.length d rfl q1 d1 hr1
      by_cases hq1 : q1 = 3
      · subst hq1
        have hs1 : stepFrontier 3 d = some (0, 1 :: 1 :: d1) := by
          simp [stepFrontier, hr1]
        have hk_d : getK d = 0 := by
          have hcases : getK d = 0 ∨ getK d = 1 ∨ getK d = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact h0
          · simp [h1] at hq1_eq
          · simp [h2] at hq1_eq
        have hk_11d1 : getK (1 :: 1 :: d1) = 2 := by
          simp [getK, show ¬((1 : Fin 2) = 0) by decide, hk1, hk_d]
        rcases hr2 : runB (1 :: 1 :: d1) with _ | ⟨q2, d2⟩
        · have hs2 : stepFrontier 0 (1 :: 1 :: d1) = none := by
            unfold stepFrontier
            rw [if_pos (Or.inl rfl), hr2]
          exact ⟨2, Or.inl (by simp [iterFrontier, hs1, hs2])⟩
        · have hq2_0 : q2 = 0 := by
            simpa [hk_11d1] using (runB_getK (1 :: 1 :: d1).length (1 :: 1 :: d1) rfl q2 d2 hr2).2.2
          subst hq2_0
          have hs2 : stepFrontier 0 (1 :: 1 :: d1) = some (3, 0 :: d2) := by
            unfold stepFrontier
            rw [if_pos (Or.inl rfl), hr2]
            rfl
          exact ⟨2, Or.inr ⟨d2, by simp [iterFrontier, hs1, hs2]⟩⟩
      · rcases hr2 : runB d1 with _ | ⟨q2, d2⟩
        · exact ⟨1, Or.inl (by simp [iterFrontier, stepFrontier, hr1, hq1, hr2])⟩
        · by_cases hq2 : q2 = 0 ∨ q2 = 3
          · exact ⟨1, Or.inr ⟨0 :: d2, by simp [iterFrontier, stepFrontier, hr1, hq1, hr2, hq2]⟩⟩
          · exact ⟨1, Or.inr ⟨1 :: d2, by simp [iterFrontier, stepFrontier, hr1, hq1, hr2, hq2]⟩⟩

private theorem iterFrontier_terminates (ql : Fin 6) (d : List (Fin 2))
    (hql : ql = 0 ∨ ql = 3 ∨ ql = 4) :
    ∃ K : ℕ, iterFrontier K ql d = none := by
  obtain ⟨K1, h1 | ⟨w, hw⟩⟩ := frontier_to_zero3 ql d hql
  · exact ⟨K1, h1⟩
  · obtain ⟨K2, h2 | ⟨z, hz⟩⟩ := frontier_from_zero3 w
    · refine ⟨K1 + K2, ?_⟩
      rw [iterFrontier_add K1 K2, hw]
      exact h2
    · obtain ⟨M, hM⟩ := genStep_terminates_aux (4 ^ (z.length + 1) - 2) z.length 2 0 z
        rfl (by decide) (Nat.le_refl _)
      refine ⟨(K1 + K2) + 2 * M, ?_⟩
      rw [iterFrontier_add (K1 + K2) (2 * M), iterFrontier_add K1 K2, hw]
      dsimp only
      rw [hz]
      dsimp only
      rw [iterFrontier_W9, hM]
      rfl

private theorem stepFrontier_sound (ql : Fin 6) (d : List (Fin 2))
    (hql : ql = 0 ∨ ql = 3 ∨ ql = 4) (hne : d ≠ []) :
    match stepFrontier ql d with
    | none => ∃ K, stepBoxN K (of91 ql) default (0 :: d) = none
    | some (ql', d') =>
        (ql' = 0 ∨ ql' = 3 ∨ ql' = 4) ∧ d' ≠ [] ∧
          ∃ K, stepBoxN K (of91 ql) default (0 :: d) = some (of91 ql', default, 0 :: d') := by
  by_cases h04 : ql = 0 ∨ ql = 4
  · simp only [stepFrontier, h04, ↓reduceIte]
    let l1 : ListBlank (Fin 2) := ListBlank.cons 1 default
    have h_in : stepBoxN 1 (of91 ql) default (0 :: d) = some (stB, l1, d) := by
      rcases d with _ | ⟨_, _⟩
      · exact absurd rfl hne
      · rcases h04 with rfl | rfl <;> rfl
    have hrb : match runB d with
        | none => ∃ K, stepBoxN K stB l1 d = none
        | some (q, d') => ∃ K, stepBoxN K stB l1 d = some (of91 q, l1.tail, l1.head :: d') :=
      runB_sound_aux d.length d rfl hne l1
    rcases hr1 : runB d with _ | ⟨q1, d1⟩
    · rw [hr1] at hrb; dsimp only at hrb ⊢
      obtain ⟨K1, hK1⟩ := hrb
      exact ⟨1 + K1, stepBox_some_trans h_in hK1⟩
    · rw [hr1] at hrb; dsimp only at hrb ⊢
      obtain ⟨K1, hK1⟩ := hrb
      obtain ⟨hq1_sp, _⟩ := runB_spec d hr1
      by_cases hq1 : q1 = 0 ∨ q1 = 3
      · rw [if_pos hq1]
        have h_out : stepBoxN 1 (of91 q1) l1.tail (l1.head :: d1) = some (of91 3, default, 0 :: 0 :: d1) := by
          rcases hq1 with rfl | rfl <;>
            simp [of91, stepBoxN, stepBox, target_tm, l1, ListBlank.head_cons, ListBlank.tail_cons,
              ListBlank.head_default, ListBlank.tail_default]
        exact ⟨by decide, by simp, 1 + (K1 + 1), stepBox_some_trans h_in (stepBox_some_trans hK1 h_out)⟩
      · rw [if_neg hq1]
        have hq1_4 : q1 = 4 := by omega
        subst hq1_4
        have h_out : stepBoxN 1 (of91 4) l1.tail (l1.head :: d1) = some (of91 0, default, 0 :: 1 :: d1) := by
          simp [of91, stepBoxN, stepBox, target_tm, l1, ListBlank.head_cons, ListBlank.tail_cons,
            ListBlank.head_default, ListBlank.tail_default]
        exact ⟨by decide, by simp, 1 + (K1 + 1), stepBox_some_trans h_in (stepBox_some_trans hK1 h_out)⟩
  · have hql3 : ql = 3 := by omega
    subst hql3
    simp only [stepFrontier, h04, ↓reduceIte]
    let l1 : ListBlank (Fin 2) := ListBlank.cons 0 (ListBlank.cons 1 default)
    have h_in : stepBoxN 3 (of91 3) default (0 :: d) = some (stB, l1, d) := by
      rcases d with _ | ⟨_, _⟩
      · exact absurd rfl hne
      · simp [of91, stepBoxN, stepBox, target_tm, l1, ListBlank.head_cons, ListBlank.tail_cons,
          ListBlank.head_default, ListBlank.tail_default]
    have hrb1 : match runB d with
        | none => ∃ K, stepBoxN K stB l1 d = none
        | some (q, d') => ∃ K, stepBoxN K stB l1 d = some (of91 q, l1.tail, l1.head :: d') :=
      runB_sound_aux d.length d rfl hne l1
    rcases hr1 : runB d with _ | ⟨q1, d1⟩
    · rw [hr1] at hrb1; dsimp only at hrb1 ⊢
      obtain ⟨K1, hK1⟩ := hrb1
      exact ⟨3 + K1, stepBox_some_trans h_in hK1⟩
    · rw [hr1] at hrb1; dsimp only at hrb1 ⊢
      obtain ⟨K1, hK1⟩ := hrb1
      obtain ⟨hq1_sp, hd1_len⟩ := runB_spec d hr1
      have hd1_ne : d1 ≠ [] := by
        intro he; simp [he] at hd1_len; exact hne (List.eq_nil_of_length_eq_zero hd1_len.symm)
      by_cases hq1 : q1 = 3
      · rw [if_pos hq1]; subst hq1
        have h_out : stepBoxN 2 (of91 3) l1.tail (l1.head :: d1) = some (of91 0, default, 0 :: 1 :: 1 :: d1) := by
          simp [of91, stepBoxN, stepBox, target_tm, l1, ListBlank.head_cons, ListBlank.tail_cons,
            ListBlank.head_default, ListBlank.tail_default]
        exact ⟨by decide, by simp, 3 + (K1 + 2), stepBox_some_trans h_in (stepBox_some_trans hK1 h_out)⟩
      · rw [if_neg hq1]
        have hq1_04 : q1 = 0 ∨ q1 = 4 := by omega
        let l2 : ListBlank (Fin 2) := ListBlank.cons 1 (ListBlank.cons 1 default)
        have h_mid : stepBoxN 1 (of91 q1) l1.tail (l1.head :: d1) = some (stB, l2, d1) := by
          rcases d1 with _ | ⟨_, _⟩
          · exact absurd rfl hd1_ne
          · rcases hq1_04 with rfl | rfl <;>
              simp [of91, stepBoxN, stepBox, target_tm, l1, l2, ListBlank.head_cons, ListBlank.tail_cons]
        have hrb2 : match runB d1 with
            | none => ∃ K, stepBoxN K stB l2 d1 = none
            | some (q, d') => ∃ K, stepBoxN K stB l2 d1 = some (of91 q, l2.tail, l2.head :: d') :=
          runB_sound_aux d1.length d1 rfl hd1_ne l2
        rcases hr2 : runB d1 with _ | ⟨q2, d2⟩
        · rw [hr2] at hrb2; dsimp only at hrb2 ⊢
          obtain ⟨K2, hK2⟩ := hrb2
          exact ⟨3 + (K1 + (1 + K2)),
            stepBox_some_trans h_in (stepBox_some_trans hK1 (stepBox_some_trans h_mid hK2))⟩
        · rw [hr2] at hrb2; dsimp only at hrb2 ⊢
          obtain ⟨K2, hK2⟩ := hrb2
          obtain ⟨hq2_sp, _⟩ := runB_spec d1 hr2
          by_cases hq2 : q2 = 0 ∨ q2 = 3
          · rw [if_pos hq2]
            have h_out : stepBoxN 2 (of91 q2) l2.tail (l2.head :: d2) = some (of91 3, default, 0 :: 0 :: 0 :: d2) := by
              rcases hq2 with rfl | rfl <;>
                simp [of91, stepBoxN, stepBox, target_tm, l2, ListBlank.head_cons, ListBlank.tail_cons,
                  ListBlank.head_default, ListBlank.tail_default]
            exact ⟨by decide, by simp, 3 + (K1 + (1 + (K2 + 2))),
              stepBox_some_trans h_in (stepBox_some_trans hK1
                (stepBox_some_trans h_mid (stepBox_some_trans hK2 h_out)))⟩
          · rw [if_neg hq2]
            have hq2_4 : q2 = 4 := by omega
            subst hq2_4
            have h_out : stepBoxN 2 (of91 4) l2.tail (l2.head :: d2) = some (of91 3, default, 0 :: 0 :: 1 :: d2) := by
              simp [of91, stepBoxN, stepBox, target_tm, l2, ListBlank.head_cons, ListBlank.tail_cons,
                ListBlank.head_default, ListBlank.tail_default]
            exact ⟨by decide, by simp, 3 + (K1 + (1 + (K2 + 2))),
              stepBox_some_trans h_in (stepBox_some_trans hK1
                (stepBox_some_trans h_mid (stepBox_some_trans hK2 h_out)))⟩

private theorem frontier_box_none :
    ∀ (M : ℕ) (ql : Fin 6) (d : List (Fin 2)),
      (ql = 0 ∨ ql = 3 ∨ ql = 4) → d ≠ [] →
      iterFrontier M ql d = none →
      ∃ K : ℕ, stepBoxN K (of91 ql) default (0 :: d) = none
  | 0, _, _, _, _, h => nomatch h
  | M + 1, ql, d, hql, hne, h => by
    simp only [iterFrontier] at h
    have hs := stepFrontier_sound ql d hql hne
    rcases hsf : stepFrontier ql d with _ | ⟨ql', d'⟩
    · rw [hsf] at hs; exact hs
    · rw [hsf] at hs h
      obtain ⟨hql', hne', K1, hK1⟩ := hs
      obtain ⟨K2, hK2⟩ := frontier_box_none M ql' d' hql' hne' h
      exact ⟨K1 + K2, stepBox_some_trans hK1 hK2⟩

private theorem frontier_terminates (ql : Fin 6) (d : List (Fin 2))
    (hql : ql = 0 ∨ ql = 3 ∨ ql = 4) (hne : d ≠ []) :
    ∃ K : ℕ, stepBoxN K (of91 ql) default (0 :: d) = none := by
  obtain ⟨M, hM⟩ := iterFrontier_terminates ql d hql
  exact frontier_box_none M ql d hql hne hM

private theorem step_left_ade (q : Fin 6) (b0 : Fin 2) (l : ListBlank (Fin 2)) (r : List (Fin 2))
    (h : (q = 3) ∨ ((q = 0 ∨ q = 4) ∧ b0 = 1)) :
    ∃ q' w, (q' = 0 ∨ q' = 3 ∨ q' = 4) ∧
      stepBoxN 1 (of91 q) l (b0 :: r) = some (of91 q', l.tail, l.head :: w :: r) := by
  have hb0 : b0 = 0 ∨ b0 = 1 := by omega
  rcases h with rfl | ⟨hq04, rfl⟩
  · rcases hb0 with rfl | rfl
    · exact ⟨4, 1, by decide, rfl⟩
    · exact ⟨3, 0, by decide, rfl⟩
  · rcases hq04 with rfl | rfl
    · exact ⟨3, 0, by decide, rfl⟩
    · exact ⟨0, 1, by decide, rfl⟩

private theorem peel_l_to_frontier :
    ∀ (xs : List (Fin 2)) (q : Fin 6) (rBox : List (Fin 2)),
      (q = 0 ∨ q = 3 ∨ q = 4) → rBox ≠ [] →
      ∃ K : ℕ, stepBoxN K (of91 q) (ListBlank.append xs default) rBox = none
  | [], q, rBox, hq, hne => by
    simp only [ListBlank.append]
    rcases rBox with _ | ⟨b0, r⟩
    · exact absurd rfl hne
    · by_cases hleft : (q = 3) ∨ ((q = 0 ∨ q = 4) ∧ b0 = 1)
      · obtain ⟨q', w, hq', hs1⟩ := step_left_ade q b0 default r hleft
        simp only [ListBlank.head_default, ListBlank.tail_default] at hs1
        obtain ⟨K2, hK2⟩ := frontier_terminates q' (w :: r) hq' (by simp)
        exact ⟨1 + K2, stepBox_some_trans hs1 hK2⟩
      · have hq04 : q = 0 ∨ q = 4 := by omega
        have hb0 : b0 = 0 := by omega
        subst hb0
        rcases r with _ | ⟨rb, rs⟩
        · refine ⟨1, ?_⟩
          rcases hq04 with rfl | rfl <;> rfl
        · set r := rb :: rs
          have hr_ne : r ≠ [] := by simp [r]
          let l1 : ListBlank (Fin 2) := ListBlank.cons 1 default
          have hs1 : stepBoxN 1 (of91 q) default (0 :: r) = some (stB, l1, r) := by
            rcases hq04 with rfl | rfl <;> rfl
          have hrb := runB_sound_aux r.length r rfl hr_ne l1
          rcases hrr : runB r with _ | ⟨q2, r2⟩
          · rw [hrr] at hrb
            obtain ⟨K1, hK1⟩ := hrb
            exact ⟨1 + K1, stepBox_some_trans hs1 hK1⟩
          · rw [hrr] at hrb
            obtain ⟨K1, hK1⟩ := hrb
            simp only [l1, ListBlank.head_cons, ListBlank.tail_cons] at hK1
            obtain ⟨hq2_sp, _⟩ := runB_spec r hrr
            have hl2 : (q2 = 3) ∨ ((q2 = 0 ∨ q2 = 4) ∧ (1 : Fin 2) = 1) := by omega
            obtain ⟨q3, w, hq3, hs2⟩ := step_left_ade q2 1 default r2 hl2
            simp only [ListBlank.head_default, ListBlank.tail_default] at hs2
            obtain ⟨K3, hK3⟩ := frontier_terminates q3 (w :: r2) hq3 (by simp)
            exact ⟨1 + (K1 + (1 + K3)),
              stepBox_some_trans hs1 (stepBox_some_trans hK1 (stepBox_some_trans hs2 hK3))⟩
  | bx :: xs', q, rBox, hq, hne => by
    simp only [ListBlank.append]
    rcases rBox with _ | ⟨b0, r⟩
    · exact absurd rfl hne
    · by_cases hleft : (q = 3) ∨ ((q = 0 ∨ q = 4) ∧ b0 = 1)
      · obtain ⟨q', w, hq', hs1⟩ :=
          step_left_ade q b0 (ListBlank.cons bx (ListBlank.append xs' default)) r hleft
        simp only [ListBlank.head_cons, ListBlank.tail_cons] at hs1
        obtain ⟨K2, hK2⟩ := peel_l_to_frontier xs' q' (bx :: w :: r) hq' (by simp)
        exact ⟨1 + K2, stepBox_some_trans hs1 hK2⟩
      · have hq04 : q = 0 ∨ q = 4 := by omega
        have hb0 : b0 = 0 := by omega
        subst hb0
        rcases r with _ | ⟨rb, rs⟩
        · refine ⟨1, ?_⟩
          rcases hq04 with rfl | rfl <;> rfl
        · set r := rb :: rs
          have hr_ne : r ≠ [] := by simp [r]
          let l0 := ListBlank.cons bx (ListBlank.append xs' default)
          let l1 := ListBlank.cons 1 l0
          have hs1 : stepBoxN 1 (of91 q) l0 (0 :: r) = some (stB, l1, r) := by
            rcases hq04 with rfl | rfl <;> rfl
          have hrb := runB_sound_aux r.length r rfl hr_ne l1
          rcases hrr : runB r with _ | ⟨q2, r2⟩
          · rw [hrr] at hrb
            obtain ⟨K1, hK1⟩ := hrb
            exact ⟨1 + K1, stepBox_some_trans hs1 hK1⟩
          · rw [hrr] at hrb
            obtain ⟨K1, hK1⟩ := hrb
            simp only [l1, ListBlank.head_cons, ListBlank.tail_cons] at hK1
            obtain ⟨hq2_sp, _⟩ := runB_spec r hrr
            have hl2 : (q2 = 3) ∨ ((q2 = 0 ∨ q2 = 4) ∧ (1 : Fin 2) = 1) := by omega
            obtain ⟨q3, w, hq3, hs2⟩ := step_left_ade q2 1 l0 r2 hl2
            simp only [l0, ListBlank.head_cons, ListBlank.tail_cons] at hs2
            obtain ⟨K3, hK3⟩ := peel_l_to_frontier xs' q3 (bx :: w :: r2) hq3 (by simp)
            exact ⟨1 + (K1 + (1 + K3)),
              stepBox_some_trans hs1 (stepBox_some_trans hK1 (stepBox_some_trans hs2 hK3))⟩

private theorem b0_zero_return (b2 : Fin 2) (l r2 : List (Fin 2))
    (hne0 : trim (0 :: b2 :: r2) ≠ []) (hL0 : InvL .mB0 0 l) :
    SegStepOut target_tm ValidSeg evalCfg
      (evalHubCfg (hubOfBitD b2) (trim (1 :: 1 :: l)) (trim r2)) := by
  by_cases htr2 : trim r2 = []
  · rw [htr2]
    have hb2 : b2 = 1 := by
      have hb : b2 = 0 ∨ b2 = 1 := by omega
      rcases hb with rfl | rfl
      · exfalso
        apply hne0
        simp [trim, htr2, pushTrim]
      · rfl
    subst hb2
    have hL1 : InvL .mD1 0 (trim (1 :: 1 :: l)) :=
      invL_trim (invL_step_B0_0 (b2 := 1) (nr := 0) hL0)
    exact d1_at_r_nil _ _ rfl (trim_idem _) hL1
  · have hL_in : InvL (hubOfBitD b2) (pop (trim r2)).1 (trim (1 :: 1 :: l)) :=
      invL_trim (invL_step_B0_0 (b2 := b2) (nr := (pop (trim r2)).1) hL0)
    obtain ⟨K, hK⟩ :=
      peel_l_to_frontier (trim (1 :: 1 :: l)) 3 (b2 :: trim r2) (by decide) (by simp)
    have hK' : stepBoxN K (stOfHub (hubOfBitD b2))
        (ListBlank.append (trim (1 :: 1 :: l)) default)
        (headOfHub (hubOfBitD b2) :: trim r2) = none := by
      simpa [of91, stOfHub_hubOfBitD, headOfHub_hubOfBitD] using hK
    exact hub_return_of_stepBox_none K (hubOfBitD b2) (trim (1 :: 1 :: l)) (trim r2)
      (trim_idem r2) htr2 hL_in hK'

private theorem era_return_aux (m : HubMode) (l r : List (Fin 2))
    (hr : trim r ≠ []) (hL : InvL m (pop r).1 l) :
    SegStepOut target_tm ValidSeg evalCfg (evalHubCfg m l r) := by
  have hB : ∀ (b : Fin 2) (lb rb : List (Fin 2)),
      trim rb ≠ [] → InvL (hubOfBitB b) (pop rb).1 lb →
      SegStepOut target_tm ValidSeg evalCfg (evalHubCfg (hubOfBitB b) lb rb) := by
    intro b lb rb hrb hLb
    rw [← evalHubCfg_trim_r]
    exact passB_return b0_zero_return (trim rb).length b lb (trim rb) rfl
      (trim_idem rb) hrb (by rwa [pop_fst_trim])
  cases m with
  | mD0 => exact passD_return hB _ false l r rfl hr hL
  | mD1 => exact passD_return hB _ true l r rfl hr hL
  | mB0 => exact hB 0 l r hr hL
  | mB1 => exact hB 1 l r hr hL

-- ============================================================================
-- 6. Complete Segmented System Closure (`segmented_step_sound`)
-- ============================================================================

private theorem r011_nonempty {r : List (Fin 2)} (h : isR011Word r = true) (hne : r ≠ []) :
    ∃ rt, r = 0 :: 1 :: 1 :: rt ∧ isR011Word rt = true := by
  rcases r with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rt⟩⟩⟩
  · exact absurd rfl hne
  · nomatch h
  · nomatch h
  · have hb1 : b1 = 0 ∨ b1 = 1 := by omega
    have hb2 : b2 = 0 ∨ b2 = 1 := by omega
    have hb3 : b3 = 0 ∨ b3 = 1 := by omega
    rcases hb1 with rfl | rfl
    · rcases hb2 with rfl | rfl
      · nomatch h
      · rcases hb3 with rfl | rfl
        · nomatch h
        · exact ⟨rt, rfl, h⟩
    · nomatch h

private theorem trim_r011_nonempty {r : List (Fin 2)} (h : isR011Word r = true) (hne : r ≠ []) :
    trim r ≠ [] := by
  intro htr
  have happ := append_trim r
  rw [htr] at happ
  obtain ⟨rt, rfl, _⟩ := r011_nonempty h hne
  have h1 : ((0 :: 1 :: 1 :: rt) +> (default : ListBlank (Fin 2))).nth 1 = 1 := by
    simp [ListBlank.append, nth_cons_one, nth_cons_zero]
  rw [← happ] at h1
  simp [ListBlank.append, nth_default] at h1

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    SegStepOut target_tm ValidSeg evalCfg (evalCfg s) := by
  rcases s with ⟨m, b, initL, R0⟩
  set L0 := restoreL b initL
  cases m with
  | D0 =>
      obtain ⟨hL0, hR0⟩ := hs
      have hR0_word : isR011Word (expand R0) = true := by rw [hR0]; rfl
      have ⟨_, hsw⟩ := reach_sweepD0Go L0 0 R0 (evalCfg (.D0, b, initL, R0))
        (by rw [evalCfg_eq_mkCfg]; exact ReachesIn.zero target_tm _)
      have ⟨hL, hR⟩ := sweepD0Go_valid L0 0 R0 hL0 hR0_word
      set cL := (sweepD0Go L0 0 R0).1
      set L := (sweepD0Go L0 0 R0).2.1
      set R := (sweepD0Go L0 0 R0).2.2
      set l := expand L
      set r := expand R
      by_cases hl1 : (pop l).1 = 0
      · have hd0 := reach_D0_0 l r hl1
        by_cases hr_nil : r = []
        · have htr : ReachesIn target_tm (cL + 3) (evalCfg (.D0, b, initL, R0))
              (evalCfg (mkSegState .B0 (toToks (0 :: 1 :: (pop l).2)) [])) := by
            simpa [evalCfg_mkSegState, expand_toToks, expand, hr_nil, pop, l, r] using
              ReachesIn.trans hsw hd0
          have hv' : ValidSeg (mkSegState .B0 (toToks (0 :: 1 :: (pop l).2)) []) := by
            simp only [ValidSeg, ValidB0, mkSegState, expand_restoreL_splitBotOnes,
              expand_toToks, expand, pop]
            exact ⟨invL_step_D0_0 hL hl1, Or.inl trivial⟩
          exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
        · obtain ⟨rt, hrt_eq, hrt⟩ := r011_nonempty hR hr_nil
          have htr : ReachesIn target_tm (cL + 3) (evalCfg (.D0, b, initL, R0))
              (evalCfg (mkSegState .B0 (toToks (0 :: 1 :: (pop l).2)) (toToks (1 :: 1 :: rt)))) := by
            simpa [evalCfg_mkSegState, expand_toToks, hrt_eq, pop, l, r] using
              ReachesIn.trans hsw hd0
          have hv' : ValidSeg
              (mkSegState .B0 (toToks (0 :: 1 :: (pop l).2)) (toToks (1 :: 1 :: rt))) := by
            simp only [ValidSeg, ValidB0, mkSegState, expand_restoreL_splitBotOnes,
              expand_toToks, pop]
            exact ⟨invL_step_D0_0 hL hl1, Or.inr ⟨rt, rfl, hrt⟩⟩
          exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
      · have hl11 : (pop l).1 = 1 := fin2_eq_one_of_ne_zero hl1
        by_cases hl2 : (pop (pop l).2).1 = 0
        · have hd10 := reach_D0_10 l r hl11 hl2
          by_cases hr_nil : r = []
          · have htr : ReachesIn target_tm (cL + 5) (evalCfg (.D0, b, initL, R0))
                (evalCfg (mkSegState .B0 (toToks (0 :: 0 :: 1 :: (pop (pop l).2).2)) [])) := by
              simpa [evalCfg_mkSegState, expand_toToks, expand, hr_nil, pop, l, r] using
                ReachesIn.trans hsw hd10
            have hv' : ValidSeg
                (mkSegState .B0 (toToks (0 :: 0 :: 1 :: (pop (pop l).2).2)) []) := by
              simp only [ValidSeg, ValidB0, mkSegState, expand_restoreL_splitBotOnes,
                expand_toToks, expand, pop]
              exact ⟨invL_step_D0_10 hL hl11 hl2, Or.inl trivial⟩
            exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
          · obtain ⟨rt, hrt_eq, hrt⟩ := r011_nonempty hR hr_nil
            have htr : ReachesIn target_tm (cL + 5) (evalCfg (.D0, b, initL, R0))
                (evalCfg (mkSegState .B0 (toToks (0 :: 0 :: 1 :: (pop (pop l).2).2))
                  (toToks (1 :: 1 :: rt)))) := by
              simpa [evalCfg_mkSegState, expand_toToks, hrt_eq, pop, l, r] using
                ReachesIn.trans hsw hd10
            have hv' : ValidSeg (mkSegState .B0 (toToks (0 :: 0 :: 1 :: (pop (pop l).2).2))
                (toToks (1 :: 1 :: rt))) := by
              simp only [ValidSeg, ValidB0, mkSegState, expand_restoreL_splitBotOnes,
                expand_toToks, pop]
              exact ⟨invL_step_D0_10 hL hl11 hl2, Or.inr ⟨rt, rfl, hrt⟩⟩
            exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
        · have hl21 : (pop (pop l).2).1 = 1 := fin2_eq_one_of_ne_zero hl2
          have hd11 := reach_D0_11 l r hl11 hl21
          set l3 := pop (pop (pop l).2).2
          have hL3 := invL_step_D0_11 hL hl11 hl21
          have hR' : isR011Word (0 :: 1 :: 1 :: r) = true := hR
          by_cases hl3 : l3.1 = 0
          · have hplus : (evalCfg (.D0, b, initL, R0)) [target_tm]⊢⁺
                evalHubCfg .mD0 l3.2 (0 :: 1 :: 1 :: r) := by
              refine ReachesIn.to_plus (n := cL + 3) (by omega) ?_
              simpa [evalHubCfg, hl3, l, r, l3] using ReachesIn.trans hsw hd11
            have hL3' : InvL .mD0 (pop (0 :: 1 :: 1 :: r)).1 l3.2 := by
              dsimp only [hubOfBitD] at hL3
              change InvL (if l3.1 = 0 then HubMode.mD0 else HubMode.mD1) 0 l3.2 at hL3
              rw [if_pos hl3] at hL3
              exact hL3
            have htr_ne : trim (0 :: 1 :: 1 :: r) ≠ [] :=
              trim_r011_nonempty hR' (by simp)
            exact SegStepOut.trans hplus (era_return_aux .mD0 l3.2 (0 :: 1 :: 1 :: r) htr_ne hL3')
          · have hl31 : l3.1 = 1 := fin2_eq_one_of_ne_zero hl3
            have htr : ReachesIn target_tm (cL + 3) (evalCfg (.D0, b, initL, R0))
                (evalCfg (mkSegState .D1 (toToks l3.2) (pushMerge .w011 0 R))) := by
              simpa [evalCfg_mkSegState, expand_toToks, expand_pushMerge, tokWord, repWord,
                hl31, l, r, l3] using ReachesIn.trans hsw hd11
            have hL3_d1 : InvL .mD1 0 l3.2 := by
              change InvL (if l3.1 = 0 then HubMode.mD0 else HubMode.mD1) 0 l3.2 at hL3
              rw [if_neg hl3] at hL3
              exact hL3
            have hv' : ValidSeg (mkSegState .D1 (toToks l3.2) (pushMerge .w011 0 R)) := by
              simp only [ValidSeg, ValidD1, mkSegState, expand_restoreL_splitBotOnes,
                expand_toToks, expand_pushMerge, tokWord, repWord]
              exact ⟨hL3_d1, hR', by simp⟩
            exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
  | B0 =>
      obtain ⟨hL0, hr_cases⟩ := hs
      rcases hr_cases with hr_nil | ⟨rt, hrt_eq, _⟩
      · have hb0 := reach_B0_0 (expand L0) [] rfl
        have htr : ReachesIn target_tm 2 (evalCfg (.B0, b, initL, R0))
            (evalCfg (mkSegState .D0 (toToks (1 :: 1 :: expand L0)) [])) := by
          rw [evalCfg_eq_mkCfg]
          simpa [evalCfg_mkSegState, expand_toToks, expand, hr_nil, pop, L0] using hb0
        have hL0' : InvL .mB0 0 (expand L0) := by simpa [hr_nil, pop] using hL0
        have hv' : ValidSeg (mkSegState .D0 (toToks (1 :: 1 :: expand L0)) []) := by
          simp only [ValidSeg, ValidD0, mkSegState, expand_restoreL_splitBotOnes,
            expand_toToks, expand]
          exact ⟨invL_step_B0_0 (b2 := 0) (nr := 0) hL0', trivial⟩
        exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
      · have heval : evalCfg (.B0, b, initL, R0) = evalHubCfg .mB0 (expand L0) (expand R0) := by
          rw [evalCfg_eq_mkCfg]; rfl
        rw [heval]
        have htr_ne : trim (expand R0) ≠ [] := by
          intro htr
          have happ := append_trim (expand R0)
          rw [htr, hrt_eq] at happ
          have h0 : ((1 :: 1 :: rt) +> (default : ListBlank (Fin 2))).nth 0 = 1 := by
            simp [ListBlank.append, nth_cons_zero]
          rw [← happ] at h0
          simp [ListBlank.append, nth_default] at h0
        exact era_return_aux .mB0 (expand L0) (expand R0) htr_ne hL0
  | D1 =>
      obtain ⟨hL0, hR0, hne⟩ := hs
      have heval : evalCfg (.D1, b, initL, R0) = evalHubCfg .mD1 (expand L0) (expand R0) := by
        rw [evalCfg_eq_mkCfg]; rfl
      rw [heval]
      obtain ⟨rt, hrt_eq, _⟩ := r011_nonempty hR0 hne
      have hL0' : InvL .mD1 (pop (expand R0)).1 (expand L0) := by
        simpa [hrt_eq, pop] using hL0
      exact era_return_aux .mD1 (expand L0) (expand R0) (trim_r011_nonempty hR0 hne) hL0'

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_modeSpec ValidSeg modeOf segsL segsR encSegL encSegR evalCfg
    [.D0, .B0, .D1] (by decide) (by decide) (fun m => by cases m <;> simp)
    modeSpec (fun m => by cases m <;> decide) (fun m => by cases m <;> decide)
    (fun s _ => evalSegmentedHalf_segsL s)
    (fun s _ => evalSegmentedHalf_segsR s)
    (fun _ _ => rfl)
    (fun _ _ => ⟨Nat.le_succ 2, Nat.le_add_left 1 2⟩)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    s₀
    ⟨⟨2, rfl, rfl⟩, rfl⟩
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_HHH0RD
