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
# Busy Beaver Machine `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RCHHH_0RD0RE_1LE0RF_0LA0LD_1RD0RB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` (1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB, 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB)
-- E1 twin of 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA (mirror = false,
-- sigma sibling->anchor: {'A': 'E', 'B': 'A', 'C': 'B', 'D': 'C', 'E': 'D', 'F': 'F'}).

def anchor_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)


open WordRunStack

abbrev stA : Fin 6 := 0
abbrev stC : Fin 6 := 2

/-- Three nullary separator hub modes (`stC(0)`, `stC(1)`, `stA(0)`). -/
inductive SegMode where
  | C0
  | C1
  | A0
  deriving DecidableEq

/-- Positive-count word-run token kinds (`[0]`, `[1]`, `[0, 1]`, `[1, 0]`, `[0, 0, 1]`). -/
inductive TokKind where
  | z
  | o
  | p01
  | p10
  | t001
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
  | .p01 => [0, 1]
  | .p10 => [1, 0]
  | .t001 => [0, 0, 1]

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

def anchor_modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .C0 => { q := stC, dir := .mid, vL := .id [], vR := .id [] }
  | .C1 => { q := stC, dir := .right, vL := .id [], vR := .id [1] }
  | .A0 => { q := stA, dir := .mid, vL := .id [], vR := .id [] }

def anchor_evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg anchor_modeSpec modeOf encSegL encSegR s

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

-- ============================================================================
-- 1. Half-Tape Languages (`stepL`, `isR01Word`) & Bilateral `NoFactor` Proofs
-- ============================================================================

/-- 7-state right-to-left DFA on `L` certifying `NoFactor [0, 0, 0, 0, 1]` and
    odd `1`-run parity before `00` / `000`:
    `0`: `0^*` (all zeros), `1`: `1^+` before `0`/`z1`, `2`: `z1` (`01...`),
    `3`: `z2` (`001...`), `4`: `z3` (`0001...`),
    `5`: `1^{2k+1}` before `z2`/`z3`, `6`: `1^{2k+2}` before `z2`/`z3`. -/
def stepL (b : Fin 2) (q : Fin 7) : Option (Fin 7) :=
  if b = 0 then
    match q.val with
    | 0 => some 0
    | 1 => some 2
    | 2 => some 3
    | 3 => some 4
    | 4 => none
    | 5 => some 2
    | _ => none
  else
    match q.val with
    | 0 => some 1
    | 1 => some 1
    | 2 => some 1
    | 3 => some 5
    | 4 => some 5
    | 5 => some 6
    | _ => some 5

def runDFA (stepF : Fin 2 → Fin 7 → Option (Fin 7)) : List (Fin 2) → Option (Fin 7)
  | [] => some 0
  | b :: xs => (runDFA stepF xs).bind (stepF b)

def stepWord (stepF : Fin 2 → Fin 7 → Option (Fin 7)) : List (Fin 2) → Fin 7 → Option (Fin 7)
  | [], q => some q
  | b :: bs, q => (stepWord stepF bs q).bind (stepF b)

def pop : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: xs => (b, xs)

def isHubL (q : Fin 7) : Bool := q == 0 || q == 1 || q == 2 || q == 5
def isPreA0L (q : Fin 7) : Bool := q == 0 || q == 1 || q == 3 || q == 4 || q == 6

/-- Recognizer for `([0, 1] | [0, 0, 1])^*` on the right half-tape after a `.C0` shuttle. -/
def isR01Word : List (Fin 2) → Bool
  | [] => true
  | [_] => false
  | b1 :: b2 :: xs =>
      match b1.val, b2.val with
      | 0, 1 => isR01Word xs
      | 0, 0 =>
          match xs with
          | [] => false
          | b3 :: xs' =>
              match b3.val with
              | 0 => false
              | _ => isR01Word xs'
      | _, _ => false

def ValidC0 (l r : List (Fin 2)) : Prop :=
  (∃ qL, runDFA stepL l = some qL ∧ isHubL qL = true) ∧ r = []

def ValidC1 (l r : List (Fin 2)) : Prop :=
  (∃ qL, runDFA stepL l = some qL ∧ isHubL qL = true) ∧ isR01Word r = true ∧ r ≠ []

def ValidA0 (l r : List (Fin 2)) : Prop :=
  (∃ qL, runDFA stepL l = some qL ∧ isPreA0L qL = true) ∧
    ∃ rt, r = 1 :: rt ∧ isR01Word rt = true

def ValidSeg (s : SegState) : Prop :=
  let l := expand (restoreL s.2.1 s.2.2.1)
  let r := expand s.2.2.2
  match s.1 with
  | .C0 => ValidC0 l r
  | .C1 => ValidC1 l r
  | .A0 => ValidA0 l r


private theorem stateSpecL_aux : ∀ (l : List (Fin 2)) (q : Fin 7),
    runDFA stepL l = some q →
    NoFactor ([0, 0, 0, 0, 1] : List (Fin 2)) (ListBlank.append l default) ∧
      (match q.val with
       | 0 => ListBlank.append l default = default
       | 1 | 5 | 6 => (ListBlank.append l default).nth 0 = 1
       | 2 => (ListBlank.append l default).nth 1 = 1
       | 3 => (ListBlank.append l default).nth 2 = 1
       | _ => (ListBlank.append l default).nth 3 = 1)
  | [], q, h => by
      simp only [runDFA, Option.some.injEq] at h
      subst h
      exact ⟨noFactor_00001_default, rfl⟩
  | b :: xs, q, h => by
      simp only [runDFA] at h
      rcases hxs : runDFA stepL xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        obtain ⟨hnf, hpos⟩ := stateSpecL_aux xs q0 hxs
        rcases q0 with ⟨_ | _ | _ | _ | _ | _ | _ | n7, hlt7⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            simp only [ListBlank.append] at hpos ⊢
            rw [hpos, Counter.zero_cons_default]
            exact ⟨noFactor_00001_default, rfl⟩
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            simp only [ListBlank.append] at hpos ⊢
            exact ⟨noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ hnf 1 (by decide)
              (by rw [nth_cons_one, hpos]; decide), by rw [nth_cons_one, hpos]; exact rfl⟩
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            simp only [ListBlank.append] at hpos ⊢
            exact ⟨noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ hnf 2 (by decide)
              (by rw [nth_cons_two, hpos]; decide), by rw [nth_cons_two, hpos]; exact rfl⟩
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            simp only [ListBlank.append] at hpos ⊢
            exact ⟨noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ hnf 3 (by decide)
              (by rw [nth_cons_three, hpos]; decide), by rw [nth_cons_three, hpos]⟩
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · nomatch h
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · injection h with hq; subst hq
            simp only [ListBlank.append] at hpos ⊢
            exact ⟨noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ hnf 1 (by decide)
              (by rw [nth_cons_one, hpos]; decide), by rw [nth_cons_one, hpos]; exact rfl⟩
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl <;> simp only [stepL, ↓reduceIte] at h
          · nomatch h
          · injection h with hq; subst hq
            exact ⟨noFactor_00001_one_cons hnf, nth_cons_zero 1 _⟩
        · exact absurd hlt7 (by omega)

private theorem noFactor_11_default : NoFactor ([1, 1] : List (Fin 2)) default :=
  noFactor_default [1, 1] 0 (by decide) (by decide)

private theorem noFactor_11_zero_cons {t : ListBlank (Fin 2)}
    (ht : NoFactor ([1, 1] : List (Fin 2)) t) :
    NoFactor ([1, 1] : List (Fin 2)) ((0 : Fin 2) >> t) :=
  noFactor_cons_of_nth_ne [1, 1] 0 t ht 0 (by decide) (by rw [nth_cons_zero]; decide)

private theorem isR01Word_spec : ∀ (r : List (Fin 2)),
    isR01Word r = true →
    NoFactor ([1, 1] : List (Fin 2)) (ListBlank.append r default) ∧
      (ListBlank.append r default).nth 0 = 0
  | [], _ => ⟨noFactor_11_default, nth_default 0⟩
  | [_], h => by nomatch h
  | b1 :: b2 :: xs, h => by
      have hb1 : b1 = 0 ∨ b1 = 1 := by omega
      have hb2 : b2 = 0 ∨ b2 = 1 := by omega
      rcases hb1 with rfl | rfl
      · rcases hb2 with rfl | rfl
        · rcases xs with _ | ⟨b3, xs'⟩
          · nomatch h
          · have hb3 : b3 = 0 ∨ b3 = 1 := by omega
            rcases hb3 with rfl | rfl
            · nomatch h
            · obtain ⟨hnf, h0⟩ := isR01Word_spec xs' h
              have h1 : NoFactor ([1, 1] : List (Fin 2)) ((1 : Fin 2) >> (xs' +> default)) :=
                noFactor_cons_of_nth_ne [1, 1] 1 _ hnf 1 (by decide) (by rw [nth_cons_one, h0]; decide)
              exact ⟨noFactor_11_zero_cons (noFactor_11_zero_cons h1), nth_cons_zero 0 _⟩
        · obtain ⟨hnf, h0⟩ := isR01Word_spec xs h
          have h1 : NoFactor ([1, 1] : List (Fin 2)) ((1 : Fin 2) >> (xs +> default)) :=
            noFactor_cons_of_nth_ne [1, 1] 1 _ hnf 1 (by decide) (by rw [nth_cons_one, h0]; decide)
          exact ⟨noFactor_11_zero_cons h1, nth_cons_zero 0 _⟩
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
  | [(.p01, c)] => rfl
  | [(.p10, c)] => rfl
  | [(.t001, c)] => rfl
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
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegL [0, 0, 0, 0, 1] ?_)
  rintro ⟨m, b, initL, R⟩ hs
  cases m with
  | C0 =>
      obtain ⟨⟨qL, hL, _⟩, _⟩ := hs
      exact (stateSpecL_aux _ qL hL).1
  | C1 =>
      obtain ⟨⟨qL, hL, _⟩, _, _⟩ := hs
      exact (stateSpecL_aux _ qL hL).1
  | A0 =>
      obtain ⟨⟨qL, hL, _⟩, _⟩ := hs
      exact (stateSpecL_aux _ qL hL).1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsR
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegR [1, 1] ?_)
  rintro ⟨m, b, initL, R⟩ hs
  cases m with
  | C0 =>
      obtain ⟨_, hr0⟩ := hs
      change NoFactor [1, 1] (ListBlank.append (expand R) default)
      rw [hr0]
      exact noFactor_11_default
  | C1 =>
      obtain ⟨_, hr, _⟩ := hs
      exact (isR01Word_spec _ hr).1
  | A0 =>
      obtain ⟨_, rt, hrt_eq, hrt⟩ := hs
      change NoFactor [1, 1] (ListBlank.append (expand R) default)
      rw [hrt_eq]
      obtain ⟨hnf, h0⟩ := isR01Word_spec rt hrt
      exact noFactor_cons_of_nth_ne [1, 1] 1 _ hnf 1 (by decide) (by rw [nth_cons_one, h0]; decide)

-- ============================================================================
-- 2. Coalescing Word-Run Transducer (`sweepLGo`) & `ReachesIn` Primitives
-- ============================================================================

def pushMerge (k : TokKind) (c : ℕ) : List Tok → List Tok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
    if k = k0 then (k0, c + 1 + c0) :: xs
    else (k, c) :: (k0, c0) :: xs

def pushTok (k : TokKind) (c : ℕ) : List Tok → List Tok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
    match k, k0, c0 with
    | .o, .p01, c0 =>
      let t2 := pushMerge .p10 c0 (pushTok .o 0 xs)
      match c with
      | 0 => t2
      | c' + 1 => (.o, c') :: t2
    | .z, .p10, c0 =>
      let t2 := pushMerge .p01 c0 (pushTok .z 0 xs)
      match c with
      | 0 => t2
      | c' + 1 => (.z, c') :: t2
    | .z, .o, 0 =>
      let t2 := pushMerge .p01 0 xs
      match c with
      | 0 => t2
      | c' + 1 => (.z, c') :: t2
    | .o, .z, 0 =>
      let t2 := pushMerge .p10 0 xs
      match c with
      | 0 => t2
      | c' + 1 => (.o, c') :: t2
    | _, _, _ => pushMerge k c ((k0, c0) :: xs)

def pushBit (b : Fin 2) (xs : List Tok) : List Tok :=
  pushTok (if b = 1 then .o else .z) 0 xs

def toToks : List (Fin 2) → List Tok
  | [] => []
  | b :: xs => pushBit b (toToks xs)

def popBit : List Tok → Fin 2 × List Tok
  | [] => (0, [])
  | (.z, 0) :: xs => (0, xs)
  | (.z, c + 1) :: xs => (0, (.z, c) :: xs)
  | (.o, 0) :: xs => (1, xs)
  | (.o, c + 1) :: xs => (1, (.o, c) :: xs)
  | (.p01, 0) :: xs => (0, pushBit 1 xs)
  | (.p01, c + 1) :: xs => (0, pushBit 1 ((.p01, c) :: xs))
  | (.p10, 0) :: xs => (1, pushBit 0 xs)
  | (.p10, c + 1) :: xs => (1, pushBit 0 ((.p10, c) :: xs))
  | (.t001, 0) :: xs => (0, pushTok .p01 0 xs)
  | (.t001, c + 1) :: xs => (0, pushTok .p01 0 ((.t001, c) :: xs))

def sweepLGo : Fin 4 → ℕ → List Tok → List Tok → ℕ × List Tok × List Tok
  | 0, acc, [], R => (acc, [], R)
  | 1, acc, [], R => (acc, [(.o, 0)], R)
  | 2, acc, [], R => (acc, [(.z, 0)], R)
  | 3, acc, [], R => (acc, [(.p01, 0)], R)
  | 0, acc, (.p10, c) :: Lt, R =>
    sweepLGo 0 (acc + 2 * (c + 1)) Lt (pushTok .p01 c R)
  | 0, acc, (.o, 0) :: Lt, R =>
    sweepLGo 1 acc Lt R
  | 0, acc, (.o, c' + 1) :: Lt, R =>
    (acc, (.o, c' + 1) :: Lt, R)
  | 0, acc, (.z, 0) :: Lt, R =>
    sweepLGo 2 acc Lt R
  | 0, acc, (.z, c' + 1) :: Lt, R =>
    (acc, (.z, c' + 1) :: Lt, R)
  | 0, acc, (.p01, 0) :: Lt, R =>
    sweepLGo 3 acc Lt R
  | 0, acc, (.p01, 1) :: Lt, R =>
    sweepLGo 1 (acc + 3) Lt (pushTok .t001 0 R)
  | 0, acc, (.p01, c2 + 2) :: Lt, R =>
    sweepLGo 1 (acc + 3 + 2 * (c2 + 1)) Lt (pushTok .p01 c2 (pushTok .t001 0 R))
  | 0, acc, (.t001, c) :: Lt, R =>
    (acc, (.t001, c) :: Lt, R)
  | 1, acc, (.z, 0) :: Lt, R =>
    sweepLGo 0 (acc + 2) Lt (pushTok .p01 0 R)
  | 1, acc, (.z, 1) :: Lt, R =>
    sweepLGo 2 (acc + 2) Lt (pushTok .p01 0 R)
  | 1, acc, (.z, c2 + 2) :: Lt, R =>
    (acc + 2, (.z, c2 + 1) :: Lt, pushTok .p01 0 R)
  | 1, acc, (.o, c) :: Lt, R =>
    (acc, pushTok .o 0 ((.o, c) :: Lt), R)
  | 1, acc, (.p01, c) :: Lt, R =>
    sweepLGo 1 (acc + 2 * (c + 1)) Lt (pushTok .p01 c R)
  | 1, acc, (.p10, c) :: Lt, R =>
    (acc, pushTok .o 0 ((.p10, c) :: Lt), R)
  | 1, acc, (.t001, 0) :: Lt, R =>
    sweepLGo 3 (acc + 2) Lt (pushTok .p01 0 R)
  | 1, acc, (.t001, c1 + 1) :: Lt, R =>
    sweepLGo 3 (acc + 2 + 3 * (c1 + 1)) Lt (pushTok .t001 c1 (pushTok .p01 0 R))
  | 2, acc, (.z, c) :: Lt, R =>
    (acc, pushTok .z 0 ((.z, c) :: Lt), R)
  | 2, acc, (.o, 0) :: Lt, R =>
    sweepLGo 3 acc Lt R
  | 2, acc, (.o, c1 + 1) :: Lt, R =>
    (acc, pushTok .z 0 ((.o, c1 + 1) :: Lt), R)
  | 2, acc, (.p01, c) :: Lt, R =>
    (acc, pushTok .z 0 ((.p01, c) :: Lt), R)
  | 2, acc, (.p10, 0) :: Lt, R =>
    sweepLGo 0 (acc + 3) Lt (pushTok .t001 0 R)
  | 2, acc, (.p10, c1 + 1) :: Lt, R =>
    sweepLGo 0 (acc + 3 + 2 * (c1 + 1)) Lt (pushTok .p01 c1 (pushTok .t001 0 R))
  | 2, acc, (.t001, c) :: Lt, R =>
    (acc, pushTok .z 0 ((.t001, c) :: Lt), R)
  | 3, acc, (.z, 0) :: Lt, R =>
    sweepLGo 0 (acc + 3) Lt (pushTok .t001 0 R)
  | 3, acc, (.z, 1) :: Lt, R =>
    sweepLGo 2 (acc + 3) Lt (pushTok .t001 0 R)
  | 3, acc, (.z, c2 + 2) :: Lt, R =>
    (acc + 3, (.z, c2 + 1) :: Lt, pushTok .t001 0 R)
  | 3, acc, (.o, c) :: Lt, R =>
    (acc, pushTok .p01 0 ((.o, c) :: Lt), R)
  | 3, acc, (.p01, 0) :: Lt, R =>
    sweepLGo 1 (acc + 3) Lt (pushTok .t001 0 R)
  | 3, acc, (.p01, c1 + 1) :: Lt, R =>
    sweepLGo 1 (acc + 3 + 2 * (c1 + 1)) Lt (pushTok .p01 c1 (pushTok .t001 0 R))
  | 3, acc, (.p10, c) :: Lt, R =>
    (acc, pushTok .p01 0 ((.p10, c) :: Lt), R)
  | 3, acc, (.t001, c) :: Lt, R =>
    sweepLGo 3 (acc + 3 * (c + 1)) Lt (pushTok .t001 c R)

private theorem fin2_eq_one_of_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  omega

private theorem reachesIn_trans_eq {n m k : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : ReachesIn anchor_tm n c₁ c₂) (h₂ : ReachesIn anchor_tm m c₂ c₃)
    (hk : n + m = k) : ReachesIn anchor_tm k c₁ c₃ :=
  hk ▸ ReachesIn.trans h₁ h₂

private theorem append_eq_cons_pop (xs : List (Fin 2)) :
    ListBlank.append xs default =
      ListBlank.cons (pop xs).1 (ListBlank.append (pop xs).2 default) := by
  cases xs with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons a rest => rfl

private theorem step_mkCfg_right {q q' : Fin 6} {h b : Fin 2}
    (hM : anchor_tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step anchor_tm (mkCfg q h l r) = some (mkCfg q' (pop r).1 (b :: l) (pop r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_left {q q' : Fin 6} {h b : Fin 2}
    (hM : anchor_tm q h = some (some q', Stmt.write b Dir.left)) (l r : List (Fin 2)) :
    step anchor_tm (mkCfg q h l r) = some (mkCfg q' (pop l).1 (pop l).2 (b :: r)) := by
  unfold mkCfg
  rw [append_eq_cons_pop l]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_none {q : Fin 6} {h : Fin 2}
    (hM : anchor_tm q h = none) (l r : List (Fin 2)) :
    step anchor_tm (mkCfg q h l r) = none := by
  simp [mkCfg, step, hM]

private theorem anchor_evalCfg_mkSegState (m : SegMode) (L R : List Tok) :
    anchor_evalCfg (mkSegState m L R) =
      mkCfg (match m with | .A0 => stA | _ => stC)
        (match m with | .C1 => 1 | _ => 0) (expand L) (expand R) := by
  cases m <;>
    simp [anchor_evalCfg, evalSegCfg, evalSegModeSpec, anchor_modeSpec, modeOf, mkSegState,
      encSegL, encSegR, expand_restoreL_splitBotOnes, applyView, mkCfg]

private theorem anchor_evalCfg_eq_mkCfg (s : SegState) :
    anchor_evalCfg s =
      mkCfg (match s.1 with | .A0 => stA | _ => stC)
        (match s.1 with | .C1 => 1 | _ => 0)
        (expand (restoreL s.2.1 s.2.2.1)) (expand s.2.2.2) := by
  rcases s with ⟨_ | _ | _, b, initL, R⟩ <;>
    simp [anchor_evalCfg, evalSegCfg, evalSegModeSpec, anchor_modeSpec, modeOf, encSegL, encSegR, applyView, mkCfg]


private theorem reach_C0_10_one (l r : List (Fin 2)) :
    ReachesIn anchor_tm 2 (mkCfg stC 0 (1 :: 0 :: l) r) (mkCfg stC 0 l (0 :: 1 :: r)) := by
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C0_010_one (l r : List (Fin 2)) :
    ReachesIn anchor_tm 3 (mkCfg stC 0 (0 :: 1 :: 0 :: l) r) (mkCfg stC 0 l (0 :: 0 :: 1 :: r)) := by
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C1_01_one (l r : List (Fin 2)) :
    ReachesIn anchor_tm 2 (mkCfg stC 1 l (0 :: 1 :: r)) (mkCfg stC 1 (1 :: 0 :: l) r) := by
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_A0_10_one (l r : List (Fin 2)) :
    ReachesIn anchor_tm 4 (mkCfg stA 0 l (1 :: 0 :: r)) (mkCfg stA 0 (1 :: 1 :: l) r) := by
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem repWord_add (w : List (Fin 2)) : ∀ (a b : ℕ) (rest : List (Fin 2)),
    repWord w (a + b) rest = repWord w a (repWord w b rest)
  | 0, _, _ => by simp [repWord]
  | a + 1, b, rest => by
    simp only [Nat.succ_add, repWord, List.append_assoc, repWord_add w a b rest]

private theorem repWord_snoc (w : List (Fin 2)) (k : ℕ) (rest : List (Fin 2)) :
    repWord w k (w ++ rest) = repWord w (k + 1) rest := by
  simpa [repWord] using (repWord_add w k 1 rest).symm

private theorem reach_C0_10_rep : ∀ (n : ℕ) (l r : List (Fin 2)),
    ReachesIn anchor_tm (2 * n)
      (mkCfg stC 0 (repWord [1, 0] n l) r)
      (mkCfg stC 0 l (repWord [0, 1] n r))
  | 0, _, _ => ReachesIn.zero anchor_tm _
  | n + 1, l, r => by
    simp only [repWord, List.cons_append, List.nil_append]
    have h1 := reach_C0_10_one (repWord [1, 0] n l) r
    have hih := reach_C0_10_rep n l (0 :: 1 :: r)
    have hsn : repWord [0, 1] n (0 :: 1 :: r) = 0 :: 1 :: repWord [0, 1] n r := by
      simpa [repWord] using repWord_snoc [0, 1] n r
    rw [hsn] at hih
    exact reachesIn_trans_eq h1 hih (by omega)

private theorem reach_C0_010_rep : ∀ (n : ℕ) (l r : List (Fin 2)),
    ReachesIn anchor_tm (3 * n)
      (mkCfg stC 0 (repWord [0, 1, 0] n l) r)
      (mkCfg stC 0 l (repWord [0, 0, 1] n r))
  | 0, _, _ => ReachesIn.zero anchor_tm _
  | n + 1, l, r => by
    simp only [repWord, List.cons_append, List.nil_append]
    have h1 := reach_C0_010_one (repWord [0, 1, 0] n l) r
    have hih := reach_C0_010_rep n l (0 :: 0 :: 1 :: r)
    have hsn : repWord [0, 0, 1] n (0 :: 0 :: 1 :: r) = 0 :: 0 :: 1 :: repWord [0, 0, 1] n r := by
      simpa [repWord] using repWord_snoc [0, 0, 1] n r
    rw [hsn] at hih
    exact reachesIn_trans_eq h1 hih (by omega)

private theorem reach_A0_0 (l r : List (Fin 2)) (hr1 : (pop r).1 = 0) :
    let r2 := pop (pop r).2
    ReachesIn anchor_tm 2 (mkCfg stA 0 l r) (mkCfg stC r2.1 (0 :: 1 :: l) r2.2) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_A0_10 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 0) :
    let r2 := pop (pop r).2
    ReachesIn anchor_tm 4 (mkCfg stA 0 l r) (mkCfg stA 0 (1 :: 1 :: l) r2.2) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr2]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_A0_11 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 1) :
    let r2 := pop (pop r).2
    ReachesIn anchor_tm 3 (mkCfg stA 0 l r) (mkCfg stC 0 (1 :: l) (0 :: r2.2)) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr2]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C0_00 (l r : List (Fin 2))
    (hl1 : (pop l).1 = 0) (hl2 : (pop (pop l).2).1 = 0) :
    let l2 := pop (pop l).2
    ReachesIn anchor_tm 3 (mkCfg stC 0 l r) (mkCfg stA 0 (1 :: l2.2) (1 :: r)) := by
  intro l2
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl1]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl2]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C0_01 (l r : List (Fin 2))
    (hl1 : (pop l).1 = 0) (hl2 : (pop (pop l).2).1 = 1) :
    let l3 := pop (pop (pop l).2).2
    ReachesIn anchor_tm 3 (mkCfg stC 0 l r) (mkCfg stC l3.1 l3.2 (0 :: 0 :: 1 :: r)) := by
  intro l3
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl1]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl2]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C0_1 (l r : List (Fin 2)) (hl1 : (pop l).1 = 1) :
    let l2 := pop (pop l).2
    ReachesIn anchor_tm 2 (mkCfg stC 0 l r) (mkCfg stC l2.1 l2.2 (0 :: 1 :: r)) := by
  intro l2
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  rw [hl1]
  refine ReachesIn.step_left (step_mkCfg_left rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C1_0 (l r : List (Fin 2)) (hr1 : (pop r).1 = 0) :
    let r2 := pop (pop r).2
    ReachesIn anchor_tm 2 (mkCfg stC 1 l r) (mkCfg stC r2.1 (1 :: 0 :: l) r2.2) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  exact ReachesIn.zero anchor_tm _

private theorem reach_C1_10 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 0) :
    let r2 := pop (pop r).2
    ReachesIn anchor_tm 2 (mkCfg stC 1 l r) (mkCfg stA 0 (0 :: 0 :: l) r2.2) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr2]
  exact ReachesIn.zero anchor_tm _

private theorem reach_C1_11 (l r : List (Fin 2))
    (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 1) :
    let r2 := pop (pop r).2
    ReachesIn anchor_tm 2 (mkCfg stC 1 l r) (mkCfg stA 1 (0 :: 0 :: l) r2.2) := by
  intro r2
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr1]
  refine ReachesIn.step_left (step_mkCfg_right rfl _ _) ?_
  rw [hr2]
  exact ReachesIn.zero anchor_tm _

private theorem shift_o_p01 : ∀ (n : ℕ) (xs : List (Fin 2)),
    1 :: repWord [0, 1] n xs = repWord [1, 0] n (1 :: xs)
  | 0, _ => rfl
  | n + 1, xs => by
    simp only [repWord, List.cons_append, List.nil_append]
    rw [shift_o_p01 n xs]

private theorem shift_z_p10 : ∀ (n : ℕ) (xs : List (Fin 2)),
    0 :: repWord [1, 0] n xs = repWord [0, 1] n (0 :: xs)
  | 0, _ => rfl
  | n + 1, xs => by
    simp only [repWord, List.cons_append, List.nil_append]
    rw [shift_z_p10 n xs]

private theorem shift_01_t001 : ∀ (n : ℕ) (xs : List (Fin 2)),
    0 :: 1 :: repWord [0, 0, 1] n xs = repWord [0, 1, 0] n (0 :: 1 :: xs)
  | 0, _ => rfl
  | n + 1, xs => by
    simp only [repWord, List.cons_append, List.nil_append]
    exact congrArg (0 :: ·) (congrArg (1 :: ·) (congrArg (0 :: ·) (shift_01_t001 n xs)))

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

@[simp]
private theorem expand_pushTok : ∀ (xs : List Tok) (k : TokKind) (c : ℕ),
    expand (pushTok k c xs) = repWord (tokWord k) (c + 1) (expand xs)
  | [], _, _ => rfl
  | (k0, c0) :: xs', k, c => by
    cases k <;> cases k0
    · exact expand_pushMerge .z c ((.z, c0) :: xs')
    · rcases c0 with _ | c0'
      · rcases c with _ | c'
        · simp [pushTok, expand_pushMerge, expand, tokWord, repWord]
        · simp only [pushTok, expand, expand_pushMerge, tokWord]
          simpa [repWord] using repWord_snoc [0] (c' + 1) (1 :: expand xs')
      · exact expand_pushMerge .z c ((.o, c0' + 1) :: xs')
    · exact expand_pushMerge .z c ((.p01, c0) :: xs')
    · rcases c with _ | c'
      · simp only [pushTok, expand_pushMerge, expand_pushTok xs' .z 0, expand, tokWord]
        simpa [repWord] using (shift_z_p10 (c0 + 1) (expand xs')).symm
      · simp only [pushTok, expand, expand_pushMerge, expand_pushTok xs' .z 0, tokWord]
        have hsh : repWord [0, 1] (c0 + 1) (repWord [0] 1 (expand xs')) =
            0 :: repWord [1, 0] (c0 + 1) (expand xs') :=
          (shift_z_p10 (c0 + 1) (expand xs')).symm
        rw [hsh]
        exact repWord_snoc [0] (c' + 1) (repWord [1, 0] (c0 + 1) (expand xs'))
    · exact expand_pushMerge .z c ((.t001, c0) :: xs')
    · rcases c0 with _ | c0'
      · rcases c with _ | c'
        · simp [pushTok, expand_pushMerge, expand, tokWord, repWord]
        · simp only [pushTok, expand, expand_pushMerge, tokWord]
          simpa [repWord] using repWord_snoc [1] (c' + 1) (0 :: expand xs')
      · exact expand_pushMerge .o c ((.z, c0' + 1) :: xs')
    · exact expand_pushMerge .o c ((.o, c0) :: xs')
    · rcases c with _ | c'
      · simp only [pushTok, expand_pushMerge, expand_pushTok xs' .o 0, expand, tokWord]
        simpa [repWord] using (shift_o_p01 (c0 + 1) (expand xs')).symm
      · simp only [pushTok, expand, expand_pushMerge, expand_pushTok xs' .o 0, tokWord]
        have hsh : repWord [1, 0] (c0 + 1) (repWord [1] 1 (expand xs')) =
            1 :: repWord [0, 1] (c0 + 1) (expand xs') :=
          (shift_o_p01 (c0 + 1) (expand xs')).symm
        rw [hsh]
        exact repWord_snoc [1] (c' + 1) (repWord [0, 1] (c0 + 1) (expand xs'))
    · exact expand_pushMerge .o c ((.p10, c0) :: xs')
    · exact expand_pushMerge .o c ((.t001, c0) :: xs')
    · exact expand_pushMerge .p01 c ((.z, c0) :: xs')
    · exact expand_pushMerge .p01 c ((.o, c0) :: xs')
    · exact expand_pushMerge .p01 c ((.p01, c0) :: xs')
    · exact expand_pushMerge .p01 c ((.p10, c0) :: xs')
    · exact expand_pushMerge .p01 c ((.t001, c0) :: xs')
    · exact expand_pushMerge .p10 c ((.z, c0) :: xs')
    · exact expand_pushMerge .p10 c ((.o, c0) :: xs')
    · exact expand_pushMerge .p10 c ((.p01, c0) :: xs')
    · exact expand_pushMerge .p10 c ((.p10, c0) :: xs')
    · exact expand_pushMerge .p10 c ((.t001, c0) :: xs')
    · exact expand_pushMerge .t001 c ((.z, c0) :: xs')
    · exact expand_pushMerge .t001 c ((.o, c0) :: xs')
    · exact expand_pushMerge .t001 c ((.p01, c0) :: xs')
    · exact expand_pushMerge .t001 c ((.p10, c0) :: xs')
    · exact expand_pushMerge .t001 c ((.t001, c0) :: xs')

@[simp]
private theorem expand_pushBit (b : Fin 2) (xs : List Tok) :
    expand (pushBit b xs) = b :: expand xs := by
  unfold pushBit
  rw [expand_pushTok]
  by_cases hb : b = 1
  · subst hb; rfl
  · have hb0 : b = 0 := by omega
    subst hb0; simp [tokWord, repWord]

@[simp]
private theorem expand_toToks : ∀ l : List (Fin 2), expand (toToks l) = l
  | [] => rfl
  | b :: xs => by simp [toToks, expand_pushBit, expand_toToks xs]

private theorem popBit_fst (xs : List Tok) :
    (popBit xs).1 = (pop (expand xs)).1 := by
  rcases xs with _ | ⟨⟨_ | _ | _ | _ | _, _ | c⟩, xs'⟩ <;>
    simp [popBit, expand, tokWord, repWord, pop]

private theorem popBit_snd (xs : List Tok) :
    expand (popBit xs).2 = (pop (expand xs)).2 := by
  rcases xs with _ | ⟨⟨_ | _ | _ | _ | _, _ | c⟩, xs'⟩ <;>
    simp [popBit, expand, tokWord, repWord, pop, expand_pushBit, expand_pushTok]

def bufLBits : Fin 4 → List (Fin 2)
  | 0 => []
  | 1 => [1]
  | 2 => [0]
  | 3 => [0, 1]

theorem reach_sweepLGo : ∀ (L : List Tok) (st : Fin 4) (acc : ℕ) (R : List Tok)
    (c0 : Cfg (Fin 2) (Fin 6)),
    ReachesIn anchor_tm acc c0 (mkCfg stC 0 (bufLBits st ++ expand L) (expand R)) →
    acc ≤ (sweepLGo st acc L R).1 ∧
      ReachesIn anchor_tm (sweepLGo st acc L R).1 c0
        (mkCfg stC 0 (expand (sweepLGo st acc L R).2.1) (expand (sweepLGo st acc L R).2.2))
  | [], ⟨0, _⟩, acc, R, c0, hacc => ⟨Nat.le_refl acc, hacc⟩
  | [], ⟨1, _⟩, acc, R, c0, hacc => ⟨Nat.le_refl acc, hacc⟩
  | [], ⟨2, _⟩, acc, R, c0, hacc => ⟨Nat.le_refl acc, hacc⟩
  | [], ⟨3, _⟩, acc, R, c0, hacc => ⟨Nat.le_refl acc, hacc⟩
  | [], ⟨n + 4, hn⟩, _, _, _, _ => absurd hn (by omega)
  | (k, c) :: Lt, ⟨0, _⟩, acc, R, c0, hacc => by
    cases k with
    | p10 =>
      simp only [sweepLGo]
      have hs := reach_C0_10_rep (c + 1) (expand Lt) (expand R)
      have h1 : ReachesIn anchor_tm (acc + 2 * (c + 1)) c0
          (mkCfg stC 0 (bufLBits 0 ++ expand Lt) (expand (pushTok .p01 c R))) := by
        simpa [bufLBits, expand, tokWord, expand_pushTok] using reachesIn_trans_eq hacc hs rfl
      have ⟨hle, hr⟩ := reach_sweepLGo Lt 0 (acc + 2 * (c + 1)) (pushTok .p01 c R) c0 h1
      exact ⟨by omega, hr⟩
    | o =>
      rcases c with _ | c1
      · simp only [sweepLGo]
        exact reach_sweepLGo Lt 1 acc R c0 (by simpa [bufLBits, expand, tokWord, repWord] using hacc)
      · exact ⟨Nat.le_refl acc, hacc⟩
    | z =>
      rcases c with _ | c1
      · simp only [sweepLGo]
        exact reach_sweepLGo Lt 2 acc R c0 (by simpa [bufLBits, expand, tokWord, repWord] using hacc)
      · exact ⟨Nat.le_refl acc, hacc⟩
    | p01 =>
      rcases c with _ | _ | c2
      · simp only [sweepLGo]
        exact reach_sweepLGo Lt 3 acc R c0 (by simpa [bufLBits, expand, tokWord, repWord] using hacc)
      · simp only [sweepLGo]
        have hs := reach_C0_010_one (1 :: expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 3) c0
            (mkCfg stC 0 (bufLBits 1 ++ expand Lt) (expand (pushTok .t001 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 1 (acc + 3) (pushTok .t001 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hsh : expand ((.p01, c2 + 2) :: Lt) =
            0 :: 1 :: 0 :: repWord [1, 0] (c2 + 1) (1 :: expand Lt) := by
          simp only [expand, tokWord, repWord, List.cons_append, List.nil_append]
          exact congrArg (0 :: ·) (congrArg (1 :: ·) (congrArg (0 :: ·)
            (shift_o_p01 (c2 + 1) (expand Lt))))
        have hacc' : ReachesIn anchor_tm acc c0
            (mkCfg stC 0 (0 :: 1 :: 0 :: repWord [1, 0] (c2 + 1) (1 :: expand Lt)) (expand R)) := by
          simpa [bufLBits, hsh] using hacc
        have hs1 := reach_C0_010_one (repWord [1, 0] (c2 + 1) (1 :: expand Lt)) (expand R)
        have hs2 := reach_C0_10_rep (c2 + 1) (1 :: expand Lt) (0 :: 0 :: 1 :: expand R)
        have h2 : ReachesIn anchor_tm (acc + 3 + 2 * (c2 + 1)) c0
            (mkCfg stC 0 (bufLBits 1 ++ expand Lt)
              (expand (pushTok .p01 c2 (pushTok .t001 0 R)))) := by
          simpa [bufLBits, expand_pushTok, tokWord, repWord] using
            reachesIn_trans_eq (reachesIn_trans_eq hacc' hs1 rfl) hs2 rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 1 (acc + 3 + 2 * (c2 + 1))
          (pushTok .p01 c2 (pushTok .t001 0 R)) c0 h2
        exact ⟨by omega, hr⟩
    | t001 =>
      exact ⟨Nat.le_refl acc, hacc⟩
  | (k, c) :: Lt, ⟨1, _⟩, acc, R, c0, hacc => by
    cases k with
    | z =>
      rcases c with _ | _ | c2
      · simp only [sweepLGo]
        have hs := reach_C0_10_one (expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 2) c0
            (mkCfg stC 0 (bufLBits 0 ++ expand Lt) (expand (pushTok .p01 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 0 (acc + 2) (pushTok .p01 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hs := reach_C0_10_one (0 :: expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 2) c0
            (mkCfg stC 0 (bufLBits 2 ++ expand Lt) (expand (pushTok .p01 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 2 (acc + 2) (pushTok .p01 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hs := reach_C0_10_one (expand ((.z, c2 + 1) :: Lt)) (expand R)
        refine ⟨by omega, ?_⟩
        simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
          reachesIn_trans_eq hacc hs rfl
    | o =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | p01 =>
      simp only [sweepLGo]
      have hsh : [1] ++ expand ((.p01, c) :: Lt) =
          repWord [1, 0] (c + 1) (1 :: expand Lt) := by
        simpa [expand, tokWord] using shift_o_p01 (c + 1) (expand Lt)
      have hacc' : ReachesIn anchor_tm acc c0
          (mkCfg stC 0 (repWord [1, 0] (c + 1) (1 :: expand Lt)) (expand R)) := by
        dsimp only [bufLBits] at hacc
        rwa [hsh] at hacc
      have hs := reach_C0_10_rep (c + 1) (1 :: expand Lt) (expand R)
      have h1 : ReachesIn anchor_tm (acc + 2 * (c + 1)) c0
          (mkCfg stC 0 (bufLBits 1 ++ expand Lt) (expand (pushTok .p01 c R))) := by
        simpa [bufLBits, expand_pushTok, tokWord] using reachesIn_trans_eq hacc' hs rfl
      have ⟨hle, hr⟩ := reach_sweepLGo Lt 1 (acc + 2 * (c + 1)) (pushTok .p01 c R) c0 h1
      exact ⟨by omega, hr⟩
    | p10 =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | t001 =>
      rcases c with _ | c1
      · simp only [sweepLGo]
        have hs := reach_C0_10_one (0 :: 1 :: expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 2) c0
            (mkCfg stC 0 (bufLBits 3 ++ expand Lt) (expand (pushTok .p01 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 3 (acc + 2) (pushTok .p01 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hsh : [1] ++ expand ((.t001, c1 + 1) :: Lt) =
            1 :: 0 :: repWord [0, 1, 0] (c1 + 1) (0 :: 1 :: expand Lt) := by
          simp only [expand, tokWord, repWord, List.cons_append, List.nil_append]
          exact congrArg (1 :: ·) (congrArg (0 :: ·) (shift_01_t001 (c1 + 1) (expand Lt)))
        have hacc' : ReachesIn anchor_tm acc c0
            (mkCfg stC 0 (1 :: 0 :: repWord [0, 1, 0] (c1 + 1) (0 :: 1 :: expand Lt)) (expand R)) := by
          dsimp only [bufLBits] at hacc
          rwa [hsh] at hacc
        have hs1 := reach_C0_10_one (repWord [0, 1, 0] (c1 + 1) (0 :: 1 :: expand Lt)) (expand R)
        have hs2 := reach_C0_010_rep (c1 + 1) (0 :: 1 :: expand Lt) (0 :: 1 :: expand R)
        have h2 : ReachesIn anchor_tm (acc + 2 + 3 * (c1 + 1)) c0
            (mkCfg stC 0 (bufLBits 3 ++ expand Lt)
              (expand (pushTok .t001 c1 (pushTok .p01 0 R)))) := by
          simpa [bufLBits, expand_pushTok, tokWord, repWord] using
            reachesIn_trans_eq (reachesIn_trans_eq hacc' hs1 rfl) hs2 rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 3 (acc + 2 + 3 * (c1 + 1))
          (pushTok .t001 c1 (pushTok .p01 0 R)) c0 h2
        exact ⟨by omega, hr⟩
  | (k, c) :: Lt, ⟨2, _⟩, acc, R, c0, hacc => by
    cases k with
    | z =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | o =>
      rcases c with _ | c1
      · simp only [sweepLGo]
        exact reach_sweepLGo Lt 3 acc R c0 (by simpa [bufLBits, expand, tokWord, repWord] using hacc)
      · simp only [sweepLGo]
        exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | p01 =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | p10 =>
      rcases c with _ | c1
      · simp only [sweepLGo]
        have hs := reach_C0_010_one (expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 3) c0
            (mkCfg stC 0 (bufLBits 0 ++ expand Lt) (expand (pushTok .t001 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 0 (acc + 3) (pushTok .t001 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hs1 := reach_C0_010_one (repWord [1, 0] (c1 + 1) (expand Lt)) (expand R)
        have hs2 := reach_C0_10_rep (c1 + 1) (expand Lt) (0 :: 0 :: 1 :: expand R)
        have h2 : ReachesIn anchor_tm (acc + 3 + 2 * (c1 + 1)) c0
            (mkCfg stC 0 (bufLBits 0 ++ expand Lt)
              (expand (pushTok .p01 c1 (pushTok .t001 0 R)))) := by
          simpa [bufLBits, expand_pushTok, tokWord, repWord] using
            reachesIn_trans_eq (reachesIn_trans_eq hacc hs1 rfl) hs2 rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 0 (acc + 3 + 2 * (c1 + 1))
          (pushTok .p01 c1 (pushTok .t001 0 R)) c0 h2
        exact ⟨by omega, hr⟩
    | t001 =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
  | (k, c) :: Lt, ⟨3, _⟩, acc, R, c0, hacc => by
    cases k with
    | z =>
      rcases c with _ | _ | c2
      · simp only [sweepLGo]
        have hs := reach_C0_010_one (expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 3) c0
            (mkCfg stC 0 (bufLBits 0 ++ expand Lt) (expand (pushTok .t001 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 0 (acc + 3) (pushTok .t001 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hs := reach_C0_010_one (0 :: expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 3) c0
            (mkCfg stC 0 (bufLBits 2 ++ expand Lt) (expand (pushTok .t001 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 2 (acc + 3) (pushTok .t001 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hs := reach_C0_010_one (expand ((.z, c2 + 1) :: Lt)) (expand R)
        refine ⟨by omega, ?_⟩
        simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
          reachesIn_trans_eq hacc hs rfl
    | o =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | p01 =>
      rcases c with _ | c1
      · simp only [sweepLGo]
        have hs := reach_C0_010_one (1 :: expand Lt) (expand R)
        have h1 : ReachesIn anchor_tm (acc + 3) c0
            (mkCfg stC 0 (bufLBits 1 ++ expand Lt) (expand (pushTok .t001 0 R))) := by
          simpa [bufLBits, expand, tokWord, repWord, expand_pushTok] using
            reachesIn_trans_eq hacc hs rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 1 (acc + 3) (pushTok .t001 0 R) c0 h1
        exact ⟨by omega, hr⟩
      · simp only [sweepLGo]
        have hsh : [0, 1] ++ expand ((.p01, c1 + 1) :: Lt) =
            0 :: 1 :: 0 :: repWord [1, 0] (c1 + 1) (1 :: expand Lt) := by
          simp only [expand, tokWord, repWord, List.cons_append, List.nil_append]
          exact congrArg (0 :: ·) (congrArg (1 :: ·) (congrArg (0 :: ·)
            (shift_o_p01 (c1 + 1) (expand Lt))))
        have hacc' : ReachesIn anchor_tm acc c0
            (mkCfg stC 0 (0 :: 1 :: 0 :: repWord [1, 0] (c1 + 1) (1 :: expand Lt)) (expand R)) := by
          dsimp only [bufLBits] at hacc
          rwa [hsh] at hacc
        have hs1 := reach_C0_010_one (repWord [1, 0] (c1 + 1) (1 :: expand Lt)) (expand R)
        have hs2 := reach_C0_10_rep (c1 + 1) (1 :: expand Lt) (0 :: 0 :: 1 :: expand R)
        have h2 : ReachesIn anchor_tm (acc + 3 + 2 * (c1 + 1)) c0
            (mkCfg stC 0 (bufLBits 1 ++ expand Lt)
              (expand (pushTok .p01 c1 (pushTok .t001 0 R)))) := by
          simpa [bufLBits, expand_pushTok, tokWord, repWord] using
            reachesIn_trans_eq (reachesIn_trans_eq hacc' hs1 rfl) hs2 rfl
        have ⟨hle, hr⟩ := reach_sweepLGo Lt 1 (acc + 3 + 2 * (c1 + 1))
          (pushTok .p01 c1 (pushTok .t001 0 R)) c0 h2
        exact ⟨by omega, hr⟩
    | p10 =>
      simp only [sweepLGo]
      exact ⟨Nat.le_refl acc, by simpa [bufLBits, expand_pushTok, tokWord, repWord] using hacc⟩
    | t001 =>
      simp only [sweepLGo]
      have hsh : [0, 1] ++ expand ((.t001, c) :: Lt) =
          repWord [0, 1, 0] (c + 1) (0 :: 1 :: expand Lt) := by
        simpa [expand, tokWord] using shift_01_t001 (c + 1) (expand Lt)
      have hacc' : ReachesIn anchor_tm acc c0
          (mkCfg stC 0 (repWord [0, 1, 0] (c + 1) (0 :: 1 :: expand Lt)) (expand R)) := by
        dsimp only [bufLBits] at hacc
        rwa [hsh] at hacc
      have hs := reach_C0_010_rep (c + 1) (0 :: 1 :: expand Lt) (expand R)
      have h1 : ReachesIn anchor_tm (acc + 3 * (c + 1)) c0
          (mkCfg stC 0 (bufLBits 3 ++ expand Lt) (expand (pushTok .t001 c R))) := by
        simpa [bufLBits, expand_pushTok, tokWord] using reachesIn_trans_eq hacc' hs rfl
      have ⟨hle, hr⟩ := reach_sweepLGo Lt 3 (acc + 3 * (c + 1)) (pushTok .t001 c R) c0 h1
      exact ⟨by omega, hr⟩
  | _, ⟨n + 4, hn⟩, _, _, _, _ => absurd hn (by omega)

-- ============================================================================
-- 3. `stepL` / `isR01Word` Preservation Across `sweepLGo`
-- ============================================================================

private theorem runDFA_append (stepF : Fin 2 → Fin 7 → Option (Fin 7)) :
    ∀ (u v : List (Fin 2)), runDFA stepF (u ++ v) = (runDFA stepF v).bind (stepWord stepF u)
  | [], _ => by simp [runDFA, stepWord]
  | b :: us, v => by
      simp only [List.cons_append, runDFA, stepWord, runDFA_append stepF us v]
      cases runDFA stepF v <;> rfl

private theorem runDFA_cons2 (stepF : Fin 2 → Fin 7 → Option (Fin 7))
    (a b : Fin 2) (xs : List (Fin 2)) :
    runDFA stepF (a :: b :: xs) = (runDFA stepF xs).bind (stepWord stepF [a, b]) :=
  runDFA_append stepF [a, b] xs

private theorem runDFA_cons3 (stepF : Fin 2 → Fin 7 → Option (Fin 7))
    (a b c : Fin 2) (xs : List (Fin 2)) :
    runDFA stepF (a :: b :: c :: xs) = (runDFA stepF xs).bind (stepWord stepF [a, b, c]) :=
  runDFA_append stepF [a, b, c] xs

private theorem dfaL_push_10_hub :
    ∀ q : Fin 7, isHubL q = true → ∃ q', stepWord stepL [1, 0] q = some q' ∧ isHubL q' = true := by
  decide

private theorem dfaL_push_00_hub :
    ∀ q : Fin 7, isHubL q = true → ∃ q', stepWord stepL [0, 0] q = some q' ∧ isPreA0L q' = true := by
  decide

private theorem dfaL_push_11_preA0 :
    ∀ q : Fin 7, isPreA0L q = true → ∃ q', stepWord stepL [1, 1] q = some q' ∧ isPreA0L q' = true := by
  decide

private theorem dfaL_exit_01_preA0 :
    ∀ q : Fin 7, isPreA0L q = true → ∃ q', stepWord stepL [0, 1] q = some q' ∧ isHubL q' = true := by
  decide

private theorem dfaL_exit_1_preA0 :
    ∀ q : Fin 7, isPreA0L q = true → ∃ q', stepL 1 q = some q' ∧ isHubL q' = true := by
  decide

private theorem dfaL_inv_10_hub :
    ∀ q0 q : Fin 7, stepWord stepL [1, 0] q0 = some q → (isHubL q = true ∨ q = 3) →
      (isHubL q0 = true ∨ q0 = 3) := by
  decide

private theorem dfaL_inv_010_hub :
    ∀ q0 q : Fin 7, stepWord stepL [0, 1, 0] q0 = some q → (isHubL q = true ∨ q = 3) →
      (isHubL q0 = true ∨ q0 = 3) := by
  decide

private theorem dfaL_inv_10_rep :
    ∀ (n : ℕ) (xs : List (Fin 2)) (q : Fin 7),
      runDFA stepL (repWord [1, 0] n xs) = some q → (isHubL q = true ∨ q = 3) →
      ∃ q0, runDFA stepL xs = some q0 ∧ (isHubL q0 = true ∨ q0 = 3)
  | 0, xs, q, h, hp => ⟨q, h, hp⟩
  | n + 1, xs, q, h, hp => by
      simp only [repWord, List.cons_append, List.nil_append, runDFA_cons2] at h
      rcases hsub : runDFA stepL (repWord [1, 0] n xs) with _ | q1
      · simp [hsub] at h
      · simp only [hsub, Option.bind_some] at h
        exact dfaL_inv_10_rep n xs q1 hsub (dfaL_inv_10_hub q1 q h hp)

private theorem dfaL_inv_010_rep :
    ∀ (n : ℕ) (xs : List (Fin 2)) (q : Fin 7),
      runDFA stepL (repWord [0, 1, 0] n xs) = some q → (isHubL q = true ∨ q = 3) →
      ∃ q0, runDFA stepL xs = some q0 ∧ (isHubL q0 = true ∨ q0 = 3)
  | 0, xs, q, h, hp => ⟨q, h, hp⟩
  | n + 1, xs, q, h, hp => by
      simp only [repWord, List.cons_append, List.nil_append, runDFA_cons3] at h
      rcases hsub : runDFA stepL (repWord [0, 1, 0] n xs) with _ | q1
      · simp [hsub] at h
      · simp only [hsub, Option.bind_some] at h
        exact dfaL_inv_010_rep n xs q1 hsub (dfaL_inv_010_hub q1 q h hp)

private theorem isR01Word_rep_01 : ∀ (n : ℕ) {xs : List (Fin 2)},
    isR01Word xs = true → isR01Word (repWord [0, 1] n xs) = true
  | 0, _, h => h
  | n + 1, _, h => isR01Word_rep_01 n h

private theorem isR01Word_rep_001 : ∀ (n : ℕ) {xs : List (Fin 2)},
    isR01Word xs = true → isR01Word (repWord [0, 0, 1] n xs) = true
  | 0, _, h => h
  | n + 1, _, h => isR01Word_rep_001 n h

/-- Loop invariant for `sweepLGo` from an outer `.C0` state (`r = []`). -/
private def InvSweepL (l r : List (Fin 2)) : Prop :=
  (∃ qL, runDFA stepL l = some qL ∧ (isHubL qL = true ∨ qL = 3)) ∧ isR01Word r = true

private theorem invSweepL_step_10 {lt r : List (Fin 2)} (n : ℕ)
    (h : InvSweepL (repWord [1, 0] (n + 1) lt) r) :
    InvSweepL lt (repWord [0, 1] (n + 1) r) := by
  obtain ⟨⟨qL, hL, hqL⟩, hR⟩ := h
  obtain ⟨qL0, hL0, hqL0⟩ := dfaL_inv_10_rep (n + 1) lt qL hL hqL
  exact ⟨⟨qL0, hL0, hqL0⟩, isR01Word_rep_01 (n + 1) hR⟩

private theorem invSweepL_step_010 {lt r : List (Fin 2)} (n : ℕ)
    (h : InvSweepL (repWord [0, 1, 0] (n + 1) lt) r) :
    InvSweepL lt (repWord [0, 0, 1] (n + 1) r) := by
  obtain ⟨⟨qL, hL, hqL⟩, hR⟩ := h
  obtain ⟨qL0, hL0, hqL0⟩ := dfaL_inv_010_rep (n + 1) lt qL hL hqL
  exact ⟨⟨qL0, hL0, hqL0⟩, isR01Word_rep_001 (n + 1) hR⟩

private theorem sweepLGo_valid : ∀ (L : List Tok) (st : Fin 4) (acc : ℕ) (R : List Tok),
    InvSweepL (bufLBits st ++ expand L) (expand R) →
    let res := sweepLGo st acc L R
    let lOut := expand res.2.1
    let rOut := expand res.2.2
    InvSweepL lOut rOut ∧
      ((lOut = [1] ∨ ¬ ((pop lOut).1 = 1 ∧ (pop (pop lOut).2).1 = 0)) ∧
       (lOut = [0, 1] ∨ ¬ ((pop lOut).1 = 0 ∧ (pop (pop lOut).2).1 = 1 ∧
         (pop (pop (pop lOut).2).2).1 = 0)))
  | [], ⟨0, _⟩, acc, R, h =>
      ⟨h, Or.inr (by simp [sweepLGo, expand, pop]), Or.inr (by simp [sweepLGo, expand, pop])⟩
  | [], ⟨1, _⟩, acc, R, h =>
      ⟨by simpa [sweepLGo, bufLBits, expand, tokWord, repWord] using h,
       Or.inl rfl, Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop])⟩
  | [], ⟨2, _⟩, acc, R, h =>
      ⟨by simpa [sweepLGo, bufLBits, expand, tokWord, repWord] using h,
       Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop]),
       Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop])⟩
  | [], ⟨3, _⟩, acc, R, h =>
      ⟨by simpa [sweepLGo, bufLBits, expand, tokWord, repWord] using h,
       Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop]), Or.inl rfl⟩
  | [], ⟨n + 4, hn⟩, _, _, _ => absurd hn (by omega)
  | (k, c) :: Lt, ⟨0, _⟩, acc, R, h => by
      cases k with
      | p10 =>
          simp only [sweepLGo]
          apply sweepLGo_valid Lt 0 (acc + 2 * (c + 1)) (pushTok .p01 c R)
          simpa [bufLBits, expand_pushTok, tokWord] using
            invSweepL_step_10 c (by simpa [bufLBits, expand, tokWord] using h)
      | o =>
          rcases c with _ | c1
          · simp only [sweepLGo]
            exact sweepLGo_valid Lt 1 acc R (by simpa [bufLBits, expand, tokWord, repWord] using h)
          · exact ⟨by simpa [sweepLGo, bufLBits] using h,
              Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop]),
              Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop])⟩
      | z =>
          rcases c with _ | c1
          · simp only [sweepLGo]
            exact sweepLGo_valid Lt 2 acc R (by simpa [bufLBits, expand, tokWord, repWord] using h)
          · exact ⟨by simpa [sweepLGo, bufLBits] using h,
              Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop]),
              Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop])⟩
      | p01 =>
          rcases c with _ | _ | c2
          · simp only [sweepLGo]
            exact sweepLGo_valid Lt 3 acc R (by simpa [bufLBits, expand, tokWord, repWord] using h)
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 1 (acc + 3) (pushTok .t001 0 R)
            have h1 := invSweepL_step_010 0
              (lt := 1 :: expand Lt) (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 1 (acc + 3 + 2 * (c2 + 1))
              (pushTok .p01 c2 (pushTok .t001 0 R))
            have hsh : expand ((.p01, c2 + 2) :: Lt) =
                repWord [0, 1, 0] 1 (repWord [1, 0] (c2 + 1) (1 :: expand Lt)) := by
              simp only [expand, tokWord, repWord, List.cons_append, List.nil_append]
              exact congrArg (0 :: ·) (congrArg (1 :: ·) (congrArg (0 :: ·)
                (shift_o_p01 (c2 + 1) (expand Lt))))
            have h1 := invSweepL_step_010 0 (lt := repWord [1, 0] (c2 + 1) (1 :: expand Lt))
              (by simpa [bufLBits, hsh] using h)
            have h2 := invSweepL_step_10 c2 h1
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h2
      | t001 =>
          exact ⟨by simpa [sweepLGo, bufLBits] using h,
            Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop]),
            Or.inr (by simp [sweepLGo, expand, tokWord, repWord, pop])⟩
  | (k, c) :: Lt, ⟨1, _⟩, acc, R, h => by
      cases k with
      | z =>
          rcases c with _ | _ | c2
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 0 (acc + 2) (pushTok .p01 0 R)
            have h1 := invSweepL_step_10 0 (lt := expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 2 (acc + 2) (pushTok .p01 0 R)
            have h1 := invSweepL_step_10 0 (lt := 0 :: expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            have h1 := invSweepL_step_10 0 (lt := expand ((.z, c2 + 1) :: Lt))
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            exact ⟨by simpa [expand_pushTok, tokWord, repWord] using h1,
              Or.inr (by simp [expand, tokWord, repWord, pop]),
              Or.inr (by simp [expand, tokWord, repWord, pop])⟩
      | o =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | p01 =>
          simp only [sweepLGo]
          apply sweepLGo_valid Lt 1 (acc + 2 * (c + 1)) (pushTok .p01 c R)
          have hsh : [1] ++ expand ((.p01, c) :: Lt) =
              repWord [1, 0] (c + 1) (1 :: expand Lt) := by
            simpa [expand, tokWord] using shift_o_p01 (c + 1) (expand Lt)
          have h1 := invSweepL_step_10 c (lt := 1 :: expand Lt)
            (by dsimp only [bufLBits] at h; rwa [hsh] at h)
          simpa [bufLBits, expand_pushTok, tokWord] using h1
      | p10 =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | t001 =>
          rcases c with _ | c1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 3 (acc + 2) (pushTok .p01 0 R)
            have h1 := invSweepL_step_10 0 (lt := 0 :: 1 :: expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 3 (acc + 2 + 3 * (c1 + 1))
              (pushTok .t001 c1 (pushTok .p01 0 R))
            have hsh : [1] ++ expand ((.t001, c1 + 1) :: Lt) =
                repWord [1, 0] 1 (repWord [0, 1, 0] (c1 + 1) (0 :: 1 :: expand Lt)) := by
              simp only [expand, tokWord, repWord, List.cons_append, List.nil_append]
              exact congrArg (1 :: ·) (congrArg (0 :: ·) (shift_01_t001 (c1 + 1) (expand Lt)))
            have h1 := invSweepL_step_10 0
              (lt := repWord [0, 1, 0] (c1 + 1) (0 :: 1 :: expand Lt))
              (by dsimp only [bufLBits] at h; rwa [hsh] at h)
            have h2 := invSweepL_step_010 c1 h1
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h2
  | (k, c) :: Lt, ⟨2, _⟩, acc, R, h => by
      cases k with
      | z =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | o =>
          rcases c with _ | c1
          · simp only [sweepLGo]
            exact sweepLGo_valid Lt 3 acc R (by simpa [bufLBits, expand, tokWord, repWord] using h)
          · simp only [sweepLGo]
            exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
              Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
              Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | p01 =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | p10 =>
          rcases c with _ | c1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 0 (acc + 3) (pushTok .t001 0 R)
            have h1 := invSweepL_step_010 0 (lt := expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 0 (acc + 3 + 2 * (c1 + 1))
              (pushTok .p01 c1 (pushTok .t001 0 R))
            have h1 := invSweepL_step_010 0 (lt := repWord [1, 0] (c1 + 1) (expand Lt))
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            have h2 := invSweepL_step_10 c1 h1
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h2
      | t001 =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
  | (k, c) :: Lt, ⟨3, _⟩, acc, R, h => by
      cases k with
      | z =>
          rcases c with _ | _ | c2
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 0 (acc + 3) (pushTok .t001 0 R)
            have h1 := invSweepL_step_010 0 (lt := expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 2 (acc + 3) (pushTok .t001 0 R)
            have h1 := invSweepL_step_010 0 (lt := 0 :: expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            have h1 := invSweepL_step_010 0 (lt := expand ((.z, c2 + 1) :: Lt))
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            exact ⟨by simpa [expand_pushTok, tokWord, repWord] using h1,
              Or.inr (by simp [expand, tokWord, repWord, pop]),
              Or.inr (by simp [expand, tokWord, repWord, pop])⟩
      | o =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | p01 =>
          rcases c with _ | c1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 1 (acc + 3) (pushTok .t001 0 R)
            have h1 := invSweepL_step_010 0 (lt := 1 :: expand Lt)
              (by simpa [bufLBits, expand, tokWord, repWord] using h)
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h1
          · simp only [sweepLGo]
            apply sweepLGo_valid Lt 1 (acc + 3 + 2 * (c1 + 1))
              (pushTok .p01 c1 (pushTok .t001 0 R))
            have hsh : [0, 1] ++ expand ((.p01, c1 + 1) :: Lt) =
                0 :: 1 :: 0 :: repWord [1, 0] (c1 + 1) (1 :: expand Lt) := by
              simp only [expand, tokWord, repWord, List.cons_append, List.nil_append]
              exact congrArg (0 :: ·) (congrArg (1 :: ·) (congrArg (0 :: ·)
                (shift_o_p01 (c1 + 1) (expand Lt))))
            have h1 := invSweepL_step_010 0 (lt := repWord [1, 0] (c1 + 1) (1 :: expand Lt))
              (by dsimp only [bufLBits] at h; rwa [hsh] at h)
            have h2 := invSweepL_step_10 c1 h1
            simpa [bufLBits, expand_pushTok, tokWord, repWord] using h2
      | p10 =>
          simp only [sweepLGo]
          exact ⟨by simpa [bufLBits, expand_pushTok, tokWord, repWord] using h,
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop]),
            Or.inr (by simp [expand_pushTok, expand, tokWord, repWord, pop])⟩
      | t001 =>
          simp only [sweepLGo]
          apply sweepLGo_valid Lt 3 (acc + 3 * (c + 1)) (pushTok .t001 c R)
          have hsh : [0, 1] ++ expand ((.t001, c) :: Lt) =
              repWord [0, 1, 0] (c + 1) (0 :: 1 :: expand Lt) := by
            simpa [expand, tokWord] using shift_01_t001 (c + 1) (expand Lt)
          have h1 := invSweepL_step_010 c (lt := 0 :: 1 :: expand Lt)
            (by dsimp only [bufLBits] at h; rwa [hsh] at h)
          simpa [bufLBits, expand_pushTok, tokWord] using h1
  | _, ⟨n + 4, hn⟩, _, _, _ => absurd hn (by omega)

private theorem fin_pop_00_L :
    ∀ q2 qL : Fin 7, stepWord stepL [0, 0] q2 = some qL → (isHubL qL = true ∨ qL = 3) →
      ∃ qL', stepL 1 q2 = some qL' ∧ isPreA0L qL' = true := by
  decide

private theorem fin_pop_011_L :
    ∀ q3 qL : Fin 7, stepWord stepL [0, 1, 1] q3 = some qL → (isHubL qL = true ∨ qL = 3) →
      isHubL q3 = true := by
  decide

private theorem fin_pop_11_L :
    ∀ q2 qL : Fin 7, stepWord stepL [1, 1] q2 = some qL → (isHubL qL = true ∨ qL = 3) →
      isHubL q2 = true := by
  decide

private theorem pop_inv_00_L {l : List (Fin 2)} {qL : Fin 7}
    (hL : runDFA stepL l = some qL) (hqL : isHubL qL = true ∨ qL = 3)
    (hl1 : (pop l).1 = 0) (hl2 : (pop (pop l).2).1 = 0) :
    ∃ qL', runDFA stepL (1 :: (pop (pop l).2).2) = some qL' ∧ isPreA0L qL' = true := by
  rcases l with _ | ⟨b1, _ | ⟨b2, lt2⟩⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · simp only [pop] at hl1 hl2; subst hl1; subst hl2
    rw [runDFA_cons2] at hL
    simp only [pop]
    rcases hlt2 : runDFA stepL lt2 with _ | q2
    · simp [hlt2] at hL
    · simp only [hlt2, Option.bind_some] at hL
      obtain ⟨qL', hst, hpre⟩ := fin_pop_00_L q2 qL hL hqL
      exact ⟨qL', by simp [runDFA, hlt2, hst], hpre⟩

private theorem pop_inv_011_L {l : List (Fin 2)} {qL : Fin 7}
    (hL : runDFA stepL l = some qL) (hqL : isHubL qL = true ∨ qL = 3)
    (hl1 : (pop l).1 = 0) (hl2 : (pop (pop l).2).1 = 1)
    (hl3 : (pop (pop (pop l).2).2).1 = 1) :
    ∃ qL', runDFA stepL (pop (pop (pop l).2).2).2 = some qL' ∧ isHubL qL' = true := by
  rcases l with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, lt3⟩⟩⟩
  · simp [pop] at hl2
  · simp [pop] at hl2
  · simp [pop] at hl3
  · simp only [pop] at hl1 hl2 hl3; subst hl1; subst hl2; subst hl3
    rw [runDFA_cons3] at hL
    dsimp only [pop]
    rcases hlt3 : runDFA stepL lt3 with _ | q3
    · simp [hlt3] at hL
    · simp only [hlt3, Option.bind_some] at hL
      exact ⟨q3, rfl, fin_pop_011_L q3 qL hL hqL⟩

private theorem pop_inv_11_L {l : List (Fin 2)} {qL : Fin 7}
    (hL : runDFA stepL l = some qL) (hqL : isHubL qL = true ∨ qL = 3)
    (hl1 : (pop l).1 = 1) (hl2 : (pop (pop l).2).1 = 1) :
    ∃ qL', runDFA stepL (pop (pop l).2).2 = some qL' ∧ isHubL qL' = true := by
  rcases l with _ | ⟨b1, _ | ⟨b2, lt2⟩⟩
  · simp [pop] at hl1
  · simp [pop] at hl2
  · simp only [pop] at hl1 hl2; subst hl1; subst hl2
    rw [runDFA_cons2] at hL
    dsimp only [pop]
    rcases hlt2 : runDFA stepL lt2 with _ | q2
    · simp [hlt2] at hL
    · simp only [hlt2, Option.bind_some] at hL
      exact ⟨q2, rfl, fin_pop_11_L q2 qL hL hqL⟩


-- ============================================================================
-- 4. Zero-Run Internal Era Engine (`encZ`, `stepA0ZGo`, `stepIntZ`) & Soundness
-- ============================================================================

def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z

def encZ : List ℕ → List (Fin 2)
  | [] => []
  | z :: zs => zWord z ++ encZ zs

def r01ToZ : List (Fin 2) → List ℕ
  | [] => []
  | [_] => []
  | b1 :: b2 :: xs =>
      match b1.val, b2.val with
      | 0, 1 => 1 :: r01ToZ xs
      | 0, 0 =>
          match xs with
          | [] => []
          | b3 :: xs' =>
              match b3.val with
              | 0 => []
              | _ => 2 :: r01ToZ xs'
      | _, _ => []

private theorem encZ_r01ToZ : ∀ (r : List (Fin 2)),
    isR01Word r = true → encZ (r01ToZ r) = r ∧ (r ≠ [] → r01ToZ r ≠ [])
  | [], _ => ⟨rfl, fun h => absurd rfl h⟩
  | [_], h => by nomatch h
  | ⟨0, _⟩ :: ⟨0, _⟩ :: [], h => by nomatch h
  | ⟨0, _⟩ :: ⟨0, _⟩ :: ⟨0, _⟩ :: _, h => by nomatch h
  | ⟨0, h1⟩ :: ⟨0, h2⟩ :: ⟨1, h3⟩ :: xs', h => by
      obtain ⟨heq, _⟩ := encZ_r01ToZ xs' h
      change 0 :: 0 :: 1 :: encZ (r01ToZ xs') = ⟨0, h1⟩ :: ⟨0, h2⟩ :: ⟨1, h3⟩ :: xs' ∧ _
      rw [heq]
      exact ⟨rfl, fun _ hnil => by nomatch hnil⟩
  | ⟨0, _⟩ :: ⟨0, _⟩ :: ⟨n3 + 2, h3⟩ :: _, _ => absurd h3 (by omega)
  | ⟨0, h1⟩ :: ⟨1, h2⟩ :: xs, h => by
      obtain ⟨heq, _⟩ := encZ_r01ToZ xs h
      change 0 :: 1 :: encZ (r01ToZ xs) = ⟨0, h1⟩ :: ⟨1, h2⟩ :: xs ∧ _
      rw [heq]
      exact ⟨rfl, fun _ hnil => by nomatch hnil⟩
  | ⟨0, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _ => absurd h2 (by omega)
  | ⟨1, _⟩ :: _ :: _, h => by nomatch h
  | ⟨n1 + 2, h1⟩ :: _ :: _, _ => absurd h1 (by omega)

inductive IntOut where
  | done (l : List (Fin 2))
  | cont (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ)
  | halt

def sweepLZ : List (Fin 2) → List ℕ → List (Fin 2) × List ℕ
  | [], zs => ([], zs)
  | [b1], zs =>
      match b1.val with
      | 0 => ([b1], zs)
      | _ => ([], 1 :: zs)
  | b1 :: b2 :: xs, zs =>
      match b1.val, b2.val with
      | 1, 0 => sweepLZ xs (1 :: zs)
      | 1, _ => (b1 :: b2 :: xs, zs)
      | 0, 0 => (b1 :: b2 :: xs, zs)
      | _, _ =>
          match xs with
          | [] => ([], 2 :: zs)
          | b3 :: xs' =>
              match b3.val with
              | 0 => sweepLZ xs' (2 :: zs)
              | _ => (b1 :: b2 :: b3 :: xs', zs)

def split01RZ : List (Fin 2) → List ℕ → List (Fin 2) × List ℕ
  | l, 1 :: zt => split01RZ (1 :: 0 :: l) zt
  | l, zs => (l, zs)

def stepA0ZGo (l : List (Fin 2)) (z0 : ℕ) (zt : List ℕ) : IntOut :=
  match z0 with
  | 0 =>
      match zt with
      | [] => .done (0 :: 1 :: 1 :: 1 :: l)
      | (z1 + 1) :: zt' => stepA0ZGo (1 :: 1 :: l) z1 zt'
      | 0 :: [] => .done (1 :: l)
      | 0 :: z2 :: zt' => .cont Bool.false (1 :: l) ((z2 + 1) :: zt')
  | 1 =>
      match zt with
      | [] => .done (1 :: 0 :: 0 :: 1 :: l)
      | z2 :: zt' => .cont Bool.true (0 :: 1 :: l) (z2 :: zt')
  | z + 2 => .cont Bool.false (0 :: 1 :: l) (z :: zt)

def stepIntZ (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ) : IntOut :=
  match isC1 with
  | Bool.true =>
      let sw := split01RZ l zs
      match sw.2 with
      | [] => .done (1 :: 0 :: sw.1)
      | 0 :: [] => .done (0 :: 1 :: 0 :: 0 :: sw.1)
      | 0 :: 0 :: _ => .halt
      | 0 :: (z1 + 1) :: zt => stepA0ZGo (0 :: 0 :: sw.1) z1 zt
      | (z + 2) :: zt => .cont Bool.false (1 :: 0 :: sw.1) (z :: zt)
      | 1 :: _ => .halt
  | Bool.false =>
      let sw := sweepLZ l zs
      let l1 := sw.1
      let zs1 := sw.2
      if (pop l1).1 = 1 then
        .cont Bool.true (pop (pop l1).2).2 (1 :: zs1)
      else if (pop (pop l1).2).1 = 1 then
        .cont Bool.true (pop (pop (pop l1).2).2).2 (2 :: zs1)
      else
        stepA0ZGo (1 :: (pop (pop l1).2).2) 0 zs1

def evalIntCfg (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  mkCfg stC (match isC1 with | Bool.true => 1 | Bool.false => 0) l (encZ zs)

def headOK (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ) : Prop :=
  zs ≠ [] ∧ (isC1 = Bool.true ∨ (∃ z0 zt, zs = (z0 + 1) :: zt) ∨
    (pop l).1 = 1 ∨ ((pop l).1 = 0 ∧ (pop (pop l).2).1 = 1))

def IntValid (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ) : Prop :=
  (∃ qL, runDFA stepL l = some qL ∧ isHubL qL = true) ∧ headOK isC1 l zs

private def outSpec (c0 : Cfg (Fin 2) (Fin 6)) : IntOut → Prop
  | .done l' =>
      (c0 [anchor_tm]⊢⁺ mkCfg stC 0 l' []) ∧
        ∃ qL', runDFA stepL l' = some qL' ∧ isHubL qL' = true
  | .cont isC1' l' zs' =>
      (c0 [anchor_tm]⊢⁺ evalIntCfg isC1' l' zs') ∧ IntValid isC1' l' zs'
  | .halt =>
      ∃ cfg', (c0 [anchor_tm]⊢⁺ cfg') ∧ (step anchor_tm cfg').isNone

private theorem outSpec_step_left {c0 c1 : Cfg (Fin 2) (Fin 6)} {out : IntOut}
    (h01 : c0 [anchor_tm]⊢* c1) (h1 : outSpec c1 out) : outSpec c0 out := by
  cases out with
  | done l' => exact ⟨Counter.stepStar_stepPlus_trans h01 h1.1, h1.2⟩
  | cont isC1' l' zs' => exact ⟨Counter.stepStar_stepPlus_trans h01 h1.1, h1.2⟩
  | halt =>
      obtain ⟨cfg', hp, hh⟩ := h1
      exact ⟨cfg', Counter.stepStar_stepPlus_trans h01 hp, hh⟩

private theorem mkCfg_zero_right_nil (q : Fin 6) (h : Fin 2) (l : List (Fin 2)) :
    mkCfg q h l [0] = mkCfg q h l [] := by
  simp [mkCfg, ListBlank.append, Counter.zero_cons_default]

private theorem stepA0ZGo_sound : ∀ (zt : List ℕ) (l : List (Fin 2)) (z0 : ℕ),
    (∃ qL, runDFA stepL l = some qL ∧ isPreA0L qL = true) →
    outSpec (mkCfg stA 0 l (encZ (z0 :: zt))) (stepA0ZGo l z0 zt)
  | [], l, 0, ⟨qL, hL, hqL⟩ => by
      have h1 := reach_A0_10 l [1] rfl rfl
      have h2 := reach_A0_0 (1 :: 1 :: l) [] rfl
      obtain ⟨qL1, hw1, hqL1⟩ := dfaL_push_11_preA0 qL hqL
      obtain ⟨qL2, hw2, hqL2⟩ := dfaL_exit_01_preA0 qL1 hqL1
      refine And.intro (ReachesIn.to_plus (by omega) (ReachesIn.trans h1 h2)) ⟨qL2, ?_, hqL2⟩
      have hL1 : runDFA stepL (1 :: 1 :: l) = some qL1 := by simp [runDFA_cons2, hL, hw1]
      simp [runDFA_cons2, hL1, hw2]
  | (z1 + 1) :: zt, l, 0, ⟨qL, hL, hqL⟩ => by
      have hstep : (mkCfg stA 0 l (encZ (0 :: (z1 + 1) :: zt))) [anchor_tm]⊢*
          mkCfg stA 0 (1 :: 1 :: l) (encZ (z1 :: zt)) :=
        (reach_A0_10_one l (encZ (z1 :: zt))).to_star
      obtain ⟨qL1, hw1, hqL1⟩ := dfaL_push_11_preA0 qL hqL
      exact outSpec_step_left hstep
        (stepA0ZGo_sound zt (1 :: 1 :: l) z1 ⟨qL1, by simp [runDFA_cons2, hL, hw1], hqL1⟩)
  | 0 :: [], l, 0, ⟨qL, hL, hqL⟩ => by
      have h1 := reach_A0_11 l [1, 1] rfl rfl
      dsimp only [pop] at h1
      rw [mkCfg_zero_right_nil] at h1
      obtain ⟨qL', hw, hqL'⟩ := dfaL_exit_1_preA0 qL hqL
      exact And.intro (ReachesIn.to_plus (by omega) h1) ⟨qL', by simp [runDFA, hL, hw], hqL'⟩
  | 0 :: z2 :: zt, l, 0, ⟨qL, hL, hqL⟩ => by
      have h1 : ReachesIn anchor_tm 3 (mkCfg stA 0 l (encZ (0 :: 0 :: z2 :: zt)))
          (mkCfg stC 0 (1 :: l) (encZ ((z2 + 1) :: zt))) :=
        reach_A0_11 l (1 :: 1 :: encZ (z2 :: zt)) rfl rfl
      obtain ⟨qL', hw, hqL'⟩ := dfaL_exit_1_preA0 qL hqL
      exact And.intro (ReachesIn.to_plus (by omega) h1)
        (And.intro ⟨qL', by simp [runDFA, hL, hw], hqL'⟩
          (And.intro (fun hnil => by nomatch hnil) (Or.inr (Or.inl ⟨z2, zt, rfl⟩))))
  | [], l, 1, ⟨qL, hL, hqL⟩ => by
      have h1 := reach_A0_0 l [0, 1] rfl
      have h2 := reach_C1_0 (0 :: 1 :: l) [] rfl
      obtain ⟨qL1, hw1, hqL1⟩ := dfaL_exit_01_preA0 qL hqL
      obtain ⟨qL2, hw2, hqL2⟩ := dfaL_push_10_hub qL1 hqL1
      refine And.intro (ReachesIn.to_plus (by omega) (ReachesIn.trans h1 h2)) ⟨qL2, ?_, hqL2⟩
      have hL1 : runDFA stepL (0 :: 1 :: l) = some qL1 := by simp [runDFA_cons2, hL, hw1]
      simp [runDFA_cons2, hL1, hw2]
  | z2 :: zt, l, 1, ⟨qL, hL, hqL⟩ => by
      have h1 : ReachesIn anchor_tm 2 (mkCfg stA 0 l (encZ (1 :: z2 :: zt)))
          (mkCfg stC 1 (0 :: 1 :: l) (encZ (z2 :: zt))) :=
        reach_A0_0 l (0 :: 1 :: encZ (z2 :: zt)) rfl
      obtain ⟨qL', hw, hqL'⟩ := dfaL_exit_01_preA0 qL hqL
      exact And.intro (ReachesIn.to_plus (by omega) h1)
        (And.intro ⟨qL', by simp [runDFA_cons2, hL, hw], hqL'⟩
          (And.intro (fun hnil => by nomatch hnil) (Or.inl rfl)))
  | zt, l, z + 2, ⟨qL, hL, hqL⟩ => by
      have h_eq : stepA0ZGo l (z + 2) zt = .cont Bool.false (0 :: 1 :: l) (z :: zt) := by
        cases zt <;> rfl
      rw [h_eq]
      have h1 : ReachesIn anchor_tm 2 (mkCfg stA 0 l (encZ ((z + 2) :: zt)))
          (mkCfg stC 0 (0 :: 1 :: l) (encZ (z :: zt))) :=
        reach_A0_0 l (0 :: 0 :: encZ (z :: zt)) rfl
      obtain ⟨qL', hw, hqL'⟩ := dfaL_exit_01_preA0 qL hqL
      exact And.intro (ReachesIn.to_plus (by omega) h1)
        (And.intro ⟨qL', by simp [runDFA_cons2, hL, hw], hqL'⟩
          (And.intro (fun hnil => by nomatch hnil) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

private theorem split01RZ_spec : ∀ (l : List (Fin 2)) (zs : List ℕ),
    (∃ qL, runDFA stepL l = some qL ∧ isHubL qL = true) →
    ((mkCfg stC 1 l (encZ zs)) [anchor_tm]⊢*
      mkCfg stC 1 (split01RZ l zs).1 (encZ (split01RZ l zs).2)) ∧
      (∃ qL', runDFA stepL (split01RZ l zs).1 = some qL' ∧ isHubL qL' = true) ∧
      (∀ zt, (split01RZ l zs).2 ≠ 1 :: zt)
  | l, [], hL => ⟨ReachesStar.refl anchor_tm _, hL, fun _ h => by nomatch h⟩
  | l, 0 :: _, hL => ⟨ReachesStar.refl anchor_tm _, hL, fun _ h => by nomatch h⟩
  | l, (_ + 2) :: _, hL => ⟨ReachesStar.refl anchor_tm _, hL, fun _ h => by nomatch h⟩
  | l, 1 :: zt, ⟨qL, hL, hqL⟩ => by
      obtain ⟨qL1, hw1, hqL1⟩ := dfaL_push_10_hub qL hqL
      have hstep : (mkCfg stC 1 l (encZ (1 :: zt))) [anchor_tm]⊢*
          mkCfg stC 1 (1 :: 0 :: l) (encZ zt) :=
        (reach_C1_01_one l (encZ zt)).to_star
      obtain ⟨hrest, hhub, hnot1⟩ := split01RZ_spec (1 :: 0 :: l) zt
        ⟨qL1, by simp [runDFA_cons2, hL, hw1], hqL1⟩
      exact ⟨ReachesStar.trans hstep hrest, hhub, hnot1⟩

private theorem sweepLZ_spec : ∀ (l : List (Fin 2)) (zs : List ℕ),
    (∃ qL, runDFA stepL l = some qL ∧ (isHubL qL = true ∨ qL = 3)) →
    headOK Bool.false l zs →
    ((mkCfg stC 0 l (encZ zs)) [anchor_tm]⊢*
      mkCfg stC 0 (sweepLZ l zs).1 (encZ (sweepLZ l zs).2)) ∧
      (∃ qL', runDFA stepL (sweepLZ l zs).1 = some qL' ∧ (isHubL qL' = true ∨ qL' = 3)) ∧
      ((∃ z0 zt, (sweepLZ l zs).2 = (z0 + 1) :: zt) ∨
        ((pop (sweepLZ l zs).1).1 = 1 ∧ (pop (pop (sweepLZ l zs).1).2).1 = 1) ∨
        ((pop (sweepLZ l zs).1).1 = 0 ∧ (pop (pop (sweepLZ l zs).1).2).1 = 1 ∧
          (pop (pop (pop (sweepLZ l zs).1).2).2).1 = 1)) ∧
      ((pop (sweepLZ l zs).1).1 = 1 → (pop (pop (sweepLZ l zs).1).2).1 = 1) ∧
      ((pop (sweepLZ l zs).1).1 = 0 → (pop (pop (sweepLZ l zs).1).2).1 = 1 →
        (pop (pop (pop (sweepLZ l zs).1).2).2).1 = 1)
  | [], _, hL, ⟨_, hh⟩ => by
      refine ⟨ReachesStar.refl anchor_tm _, hL, ?_, fun h => (by nomatch h),
        fun _ h => (by nomatch h)⟩
      rcases hh with htrue | hz | hp1 | ⟨_, hp2⟩
      · nomatch htrue
      · exact Or.inl hz
      · nomatch hp1
      · nomatch hp2
  | [⟨0, _⟩], _, ⟨qL, hL, hqL⟩, ⟨_, hh⟩ => by
      refine ⟨ReachesStar.refl anchor_tm _, ⟨qL, hL, hqL⟩, ?_, fun h => (by nomatch h),
        fun _ h => (by nomatch h)⟩
      rcases hh with htrue | hz | hp1 | ⟨_, hp2⟩
      · nomatch htrue
      · exact Or.inl hz
      · nomatch hp1
      · nomatch hp2
  | [⟨1, h1⟩], zs, _, _ => by
      have hstep : (mkCfg stC 0 [⟨1, h1⟩] (encZ zs)) [anchor_tm]⊢*
          mkCfg stC 0 [] (encZ (1 :: zs)) :=
        (reach_C0_1 [⟨1, h1⟩] (encZ zs) rfl).to_star
      exact ⟨hstep, ⟨0, rfl, Or.inl rfl⟩, Or.inl ⟨0, zs, rfl⟩,
        fun h => (by nomatch h), fun _ h => (by nomatch h)⟩
  | [⟨n1 + 2, h1⟩], _, _, _ => absurd h1 (by omega)
  | ⟨0, _⟩ :: ⟨0, _⟩ :: _, _, ⟨qL, hL, hqL⟩, ⟨_, hh⟩ => by
      refine ⟨ReachesStar.refl anchor_tm _, ⟨qL, hL, hqL⟩, ?_, fun h => (by nomatch h),
        fun _ h => (by nomatch h)⟩
      rcases hh with htrue | hz | hp1 | ⟨_, hp2⟩
      · nomatch htrue
      · exact Or.inl hz
      · nomatch hp1
      · nomatch hp2
  | ⟨0, h1⟩ :: ⟨1, h2⟩ :: [], zs, _, _ => by
      have hstep : (mkCfg stC 0 [⟨0, h1⟩, ⟨1, h2⟩] (encZ zs)) [anchor_tm]⊢*
          mkCfg stC 0 [] (encZ (2 :: zs)) :=
        (reach_C0_01 [⟨0, h1⟩, ⟨1, h2⟩] (encZ zs) rfl rfl).to_star
      exact ⟨hstep, ⟨0, rfl, Or.inl rfl⟩, Or.inl ⟨1, zs, rfl⟩,
        fun h => (by nomatch h), fun _ h => (by nomatch h)⟩
  | ⟨0, h1⟩ :: ⟨1, h2⟩ :: ⟨0, h3⟩ :: xs', zs, ⟨qL, hL, hqL⟩, _ => by
      obtain ⟨qL0, hL0, hqL0⟩ := dfaL_inv_010_rep 1 xs' qL hL hqL
      have hstep : (mkCfg stC 0 (⟨0, h1⟩ :: ⟨1, h2⟩ :: ⟨0, h3⟩ :: xs') (encZ zs)) [anchor_tm]⊢*
          mkCfg stC 0 xs' (encZ (2 :: zs)) :=
        (reach_C0_010_one xs' (encZ zs)).to_star
      have hok' : headOK Bool.false xs' (2 :: zs) :=
        And.intro (fun hnil => by nomatch hnil) (Or.inr (Or.inl ⟨1, zs, rfl⟩))
      obtain ⟨hr, hh', hc1, hc2, hc3⟩ := sweepLZ_spec xs' (2 :: zs) ⟨qL0, hL0, hqL0⟩ hok'
      exact ⟨ReachesStar.trans hstep hr, hh', hc1, hc2, hc3⟩
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨1, _⟩ :: _, _, ⟨qL, hL, hqL⟩, _ =>
      ⟨ReachesStar.refl anchor_tm _, ⟨qL, hL, hqL⟩, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩),
        fun h => (by nomatch h), fun _ _ => rfl⟩
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨n3 + 2, h3⟩ :: _, _, _, _ => absurd h3 (by omega)
  | ⟨0, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _, _, _ => absurd h2 (by omega)
  | ⟨1, h1⟩ :: ⟨0, h2⟩ :: xs, zs, ⟨qL, hL, hqL⟩, _ => by
      obtain ⟨qL0, hL0, hqL0⟩ := dfaL_inv_10_rep 1 xs qL hL hqL
      have hstep : (mkCfg stC 0 (⟨1, h1⟩ :: ⟨0, h2⟩ :: xs) (encZ zs)) [anchor_tm]⊢*
          mkCfg stC 0 xs (encZ (1 :: zs)) :=
        (reach_C0_10_one xs (encZ zs)).to_star
      have hok' : headOK Bool.false xs (1 :: zs) :=
        And.intro (fun hnil => by nomatch hnil) (Or.inr (Or.inl ⟨0, zs, rfl⟩))
      obtain ⟨hr, hh', hc1, hc2, hc3⟩ := sweepLZ_spec xs (1 :: zs) ⟨qL0, hL0, hqL0⟩ hok'
      exact ⟨ReachesStar.trans hstep hr, hh', hc1, hc2, hc3⟩
  | ⟨1, _⟩ :: ⟨1, _⟩ :: _, _, ⟨qL, hL, hqL⟩, _ =>
      ⟨ReachesStar.refl anchor_tm _, ⟨qL, hL, hqL⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
        fun _ => rfl, fun h => (by nomatch h)⟩
  | ⟨1, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _, _, _ => absurd h2 (by omega)
  | ⟨n1 + 2, h1⟩ :: _ :: _, _, _, _ => absurd h1 (by omega)

private theorem stepIntZ_sound (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ)
    (hv : IntValid isC1 l zs) :
    outSpec (evalIntCfg isC1 l zs) (stepIntZ isC1 l zs) := by
  obtain ⟨hL0, hok0⟩ := hv
  cases isC1 with
  | true =>
      dsimp only [stepIntZ, evalIntCfg]
      obtain ⟨hsw, ⟨qL, hL, hqL⟩, hnot1⟩ := split01RZ_spec l zs hL0
      set l1 := (split01RZ l zs).1
      generalize (split01RZ l zs).2 = zs1 at hsw hnot1 ⊢
      rcases zs1 with _ | ⟨z0, zt⟩
      · obtain ⟨qL', hw, hqL'⟩ := dfaL_push_10_hub qL hqL
        exact outSpec_step_left hsw
          (And.intro (ReachesIn.to_plus (by omega) (reach_C1_0 l1 [] rfl))
            ⟨qL', by simp [runDFA_cons2, hL, hw], hqL'⟩)
      · rcases z0 with _ | _ | z
        · rcases zt with _ | ⟨z1, zt2⟩
          · have h1 := reach_C1_10 l1 [1] rfl rfl
            have h2 := reach_A0_0 (0 :: 0 :: l1) [] rfl
            obtain ⟨qLa, hwa, hqLa⟩ := dfaL_push_00_hub qL hqL
            obtain ⟨qLb, hwb, hqLb⟩ := dfaL_exit_01_preA0 qLa hqLa
            have hLa : runDFA stepL (0 :: 0 :: l1) = some qLa := by simp [runDFA_cons2, hL, hwa]
            exact outSpec_step_left hsw
              (And.intro (ReachesIn.to_plus (by omega) (ReachesIn.trans h1 h2))
                ⟨qLb, by simp [runDFA_cons2, hLa, hwb], hqLb⟩)
          · rcases z1 with _ | z1'
            · have h1 := reach_C1_11 l1 (1 :: 1 :: encZ zt2) rfl rfl
              exact outSpec_step_left hsw
                ⟨_, ReachesIn.to_plus (by omega) h1,
                 by simp [step_mkCfg_none (q := stA) (h := 1) rfl]⟩
            · have h1 : (mkCfg stC 1 l1 (encZ (0 :: (z1' + 1) :: zt2))) [anchor_tm]⊢*
                  mkCfg stA 0 (0 :: 0 :: l1) (encZ (z1' :: zt2)) :=
                (reach_C1_10 l1 (1 :: 0 :: encZ (z1' :: zt2)) rfl rfl).to_star
              obtain ⟨qLa, hwa, hqLa⟩ := dfaL_push_00_hub qL hqL
              exact outSpec_step_left (ReachesStar.trans hsw h1)
                (stepA0ZGo_sound zt2 (0 :: 0 :: l1) z1'
                  ⟨qLa, by simp [runDFA_cons2, hL, hwa], hqLa⟩)
        · exact absurd rfl (hnot1 zt)
        · have h1 : ReachesIn anchor_tm 2 (mkCfg stC 1 l1 (encZ ((z + 2) :: zt)))
              (mkCfg stC 0 (1 :: 0 :: l1) (encZ (z :: zt))) :=
            reach_C1_0 l1 (0 :: 0 :: encZ (z :: zt)) rfl
          obtain ⟨qL', hw, hqL'⟩ := dfaL_push_10_hub qL hqL
          exact outSpec_step_left hsw
            (And.intro (ReachesIn.to_plus (by omega) h1)
              (And.intro ⟨qL', by simp [runDFA_cons2, hL, hw], hqL'⟩
                (And.intro (fun hnil => by nomatch hnil) (Or.inr (Or.inr (Or.inl rfl))))))
  | false =>
      dsimp only [stepIntZ, evalIntCfg]
      obtain ⟨qL0, hL0_eq, hqL0⟩ := hL0
      obtain ⟨hsw, ⟨qL, hL, hqL⟩, _, hc11, hc011⟩ :=
        sweepLZ_spec l zs ⟨qL0, hL0_eq, Or.inl hqL0⟩ hok0
      set l1 := (sweepLZ l zs).1
      set zs1 := (sweepLZ l zs).2
      by_cases hp1 : (pop l1).1 = 1
      · rw [if_pos hp1]
        have hp2 : (pop (pop l1).2).1 = 1 := hc11 hp1
        have h1 := reach_C0_1 l1 (encZ zs1) hp1
        dsimp only at h1
        rw [hp2] at h1
        obtain ⟨qL', hL', hqL'⟩ := pop_inv_11_L hL hqL hp1 hp2
        exact outSpec_step_left hsw
          (And.intro (ReachesIn.to_plus (by omega) h1)
            (And.intro ⟨qL', hL', hqL'⟩
              (And.intro (fun hnil => by nomatch hnil) (Or.inl rfl))))
      · rw [if_neg hp1]
        have hp10 : (pop l1).1 = 0 := by
          have := (pop l1).1.isLt; omega
        by_cases hp2 : (pop (pop l1).2).1 = 1
        · rw [if_pos hp2]
          have hp3 : (pop (pop (pop l1).2).2).1 = 1 := hc011 hp10 hp2
          have h1 := reach_C0_01 l1 (encZ zs1) hp10 hp2
          dsimp only at h1
          rw [hp3] at h1
          obtain ⟨qL', hL', hqL'⟩ := pop_inv_011_L hL hqL hp10 hp2 hp3
          exact outSpec_step_left hsw
            (And.intro (ReachesIn.to_plus (by omega) h1)
              (And.intro ⟨qL', hL', hqL'⟩
                (And.intro (fun hnil => by nomatch hnil) (Or.inl rfl))))
        · rw [if_neg hp2]
          have hp20 : (pop (pop l1).2).1 = 0 := by
            have := (pop (pop l1).2).1.isLt; omega
          have h1 : (mkCfg stC 0 l1 (encZ zs1)) [anchor_tm]⊢*
              mkCfg stA 0 (1 :: (pop (pop l1).2).2) (encZ (0 :: zs1)) :=
            (reach_C0_00 l1 (encZ zs1) hp10 hp20).to_star
          obtain ⟨qLa, hLa, hqLa⟩ := pop_inv_00_L hL hqL hp10 hp20
          exact outSpec_step_left (ReachesStar.trans hsw h1)
            (stepA0ZGo_sound zs1 (1 :: (pop (pop l1).2).2) 0 ⟨qLa, hLa, hqLa⟩)

-- ============================================================================
-- 5. Closed-Form Era-Return Potential (`mainVal`) & Termination (`era_return_aux`)
-- ============================================================================

def stepZ : ℕ → ℕ → ℕ
  | 0, x => 256 * x + 50
  | 1, x => x + 20
  | 2, x => 256 * x + 1000
  | z + 3, x => 256 * stepZ (z + 2) x

def evalZ : List ℕ → ℕ
  | [] => 64
  | z :: zs => stepZ z (evalZ zs)

def evalL : List (Fin 2) → ℕ → ℕ
  | [], x => x
  | [b1], x =>
      match b1.val with
      | 0 => x
      | _ => x + 20
  | b1 :: b2 :: xs, x =>
      match b1.val, b2.val with
      | 1, 0 => evalL xs (x + 20)
      | 1, _ => evalL xs (x + 15)
      | 0, 0 => evalL xs x
      | _, _ =>
          match xs with
          | [] => 256 * x + 100
          | b3 :: xs' =>
              match b3.val with
              | 0 => evalL xs' (256 * x + 100)
              | _ => evalL xs' (256 * x + 200)

def mainVal (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ) : ℕ :=
  evalL l (match isC1 with | Bool.true => evalZ zs | Bool.false => evalZ zs + 10)

private theorem stepZ_ge_64 : ∀ (z x : ℕ), 64 ≤ x → 64 ≤ stepZ z x
  | 0, _, hx => by dsimp only [stepZ]; omega
  | 1, _, hx => by dsimp only [stepZ]; omega
  | 2, _, hx => by dsimp only [stepZ]; omega
  | z + 3, x, hx => by
      have ih := stepZ_ge_64 (z + 2) x hx
      dsimp only [stepZ]; omega

private theorem evalZ_ge_64 : ∀ zs : List ℕ, 64 ≤ evalZ zs
  | [] => by decide
  | z :: zs => stepZ_ge_64 z (evalZ zs) (evalZ_ge_64 zs)

private theorem evalL_strictMono : ∀ (l : List (Fin 2)) {a b : ℕ},
    a < b → evalL l a < evalL l b
  | [], _, _, h => h
  | [⟨0, _⟩], _, _, h => h
  | [⟨1, _⟩], _, _, h => by change _ + 20 < _ + 20; omega
  | [⟨n1 + 2, h1⟩], _, _, _ => absurd h1 (by omega)
  | ⟨0, _⟩ :: ⟨0, _⟩ :: xs, _, _, h => evalL_strictMono xs h
  | ⟨0, _⟩ :: ⟨1, _⟩ :: [], _, _, h => by change 256 * _ + 100 < 256 * _ + 100; omega
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨0, _⟩ :: xs', _, _, h => evalL_strictMono xs' (by omega)
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨1, _⟩ :: xs', _, _, h => evalL_strictMono xs' (by omega)
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨n3 + 2, h3⟩ :: _, _, _, _ => absurd h3 (by omega)
  | ⟨0, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _, _, _ => absurd h2 (by omega)
  | ⟨1, _⟩ :: ⟨0, _⟩ :: xs, _, _, h => evalL_strictMono xs (by omega)
  | ⟨1, _⟩ :: ⟨1, _⟩ :: xs, _, _, h => evalL_strictMono xs (by omega)
  | ⟨1, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _, _, _ => absurd h2 (by omega)
  | ⟨n1 + 2, h1⟩ :: _ :: _, _, _, _ => absurd h1 (by omega)

private theorem evalL_mono {l : List (Fin 2)} {a b : ℕ} (h : a ≤ b) :
    evalL l a ≤ evalL l b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (evalL_strictMono l hlt)

private theorem evalL_zero_cons : ∀ (l : List (Fin 2)) (x : ℕ),
    evalL (0 :: l) x ≤ evalL l (256 * x + 200)
  | [], x => by change x ≤ 256 * x + 200; omega
  | [⟨0, _⟩], x => by change x ≤ 256 * x + 200; omega
  | [⟨1, _⟩], x => by change 256 * x + 100 ≤ 256 * x + 200 + 20; omega
  | [⟨n1 + 2, h1⟩], _ => absurd h1 (by omega)
  | ⟨0, _⟩ :: ⟨0, _⟩ :: xs, x => evalL_zero_cons xs x
  | ⟨0, _⟩ :: ⟨1, _⟩ :: [], x => by change x + 20 ≤ 256 * (256 * x + 200) + 100; omega
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨0, _⟩ :: xs', x => by
      change evalL xs' (x + 20) ≤ evalL xs' (256 * (256 * x + 200) + 100)
      exact evalL_mono (by omega)
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨1, _⟩ :: xs', x => by
      change evalL xs' (x + 15) ≤ evalL xs' (256 * (256 * x + 200) + 200)
      exact evalL_mono (by omega)
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨n3 + 2, h3⟩ :: _, _ => absurd h3 (by omega)
  | ⟨0, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _ => absurd h2 (by omega)
  | ⟨1, _⟩ :: ⟨0, _⟩ :: xs, x => by
      change evalL xs (256 * x + 100) ≤ evalL xs (256 * x + 200 + 20)
      exact evalL_mono (by omega)
  | ⟨1, _⟩ :: ⟨1, _⟩ :: xs, x => by
      change evalL xs (256 * x + 200) ≤ evalL xs (256 * x + 200 + 15)
      exact evalL_mono (by omega)
  | ⟨1, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _ => absurd h2 (by omega)
  | ⟨n1 + 2, h1⟩ :: _ :: _, _ => absurd h1 (by omega)

private theorem stepZ_inc_bound (z2 w : ℕ) (hw : 64 ≤ w) :
    stepZ (z2 + 1) w + 25 < 256 * stepZ z2 w + 65 ∧
      256 * (stepZ (z2 + 1) w + 30) + 200 < 65536 * stepZ z2 w + 17970 := by
  rcases z2 with _ | _ | _ | k
  · dsimp only [stepZ]; omega
  · dsimp only [stepZ]; omega
  · dsimp only [stepZ]; omega
  · have hk : 64 ≤ stepZ (k + 2) w := stepZ_ge_64 (k + 2) w hw
    dsimp only [stepZ]
    omega

private theorem stepZ_add3_bound (z w : ℕ) (hw : 64 ≤ w) :
    256 * stepZ z w + 2760 < stepZ (z + 3) w - 5 ∧
      256 * (256 * (stepZ z w + 10) + 100) + 200 < 256 * stepZ (z + 3) w + 50 := by
  rcases z with _ | _ | _ | k
  · dsimp only [stepZ]; omega
  · dsimp only [stepZ]; omega
  · dsimp only [stepZ]; omega
  · have hk : 64 ≤ stepZ (k + 2) w := stepZ_ge_64 (k + 2) w hw
    dsimp only [stepZ]
    omega

private theorem stepA0ZGo_one_lt : ∀ (zt : List ℕ) (lr : List (Fin 2)) (z : ℕ)
    (isC1' : Bool) (l' : List (Fin 2)) (zs' : List ℕ),
    stepA0ZGo (1 :: lr) z zt = .cont isC1' l' zs' →
    mainVal isC1' l' zs' < evalL lr (evalZ ((z + 1) :: zt) - 5)
  | [], _, 0, _, _, _, h => by nomatch h
  | (z1 + 1) :: zt, lr, 0, isC1', l', zs', h => by
      have ih := stepA0ZGo_one_lt zt (1 :: 1 :: lr) z1 isC1' l' zs' h
      have hge : 64 ≤ evalZ ((z1 + 1) :: zt) := evalZ_ge_64 _
      have hlt : evalL (1 :: 1 :: lr) (evalZ ((z1 + 1) :: zt) - 5) <
          evalL lr (evalZ (1 :: (z1 + 1) :: zt) - 5) := by
        change evalL lr (evalZ ((z1 + 1) :: zt) - 5 + 15) <
          evalL lr (evalZ ((z1 + 1) :: zt) + 20 - 5)
        exact evalL_strictMono lr (by omega)
      exact Nat.lt_trans ih hlt
  | 0 :: [], _, 0, _, _, _, h => by nomatch h
  | 0 :: z2 :: zt, lr, 0, isC1', l', zs', h => by
      injection h with hc hl hz; subst hc; subst hl; subst hz
      change evalL lr (stepZ (z2 + 1) (evalZ zt) + 10 + 15) <
        evalL lr (256 * stepZ z2 (evalZ zt) + 50 + 20 - 5)
      have hb := (stepZ_inc_bound z2 (evalZ zt) (evalZ_ge_64 zt)).1
      exact evalL_strictMono lr (by omega)
  | [], _, 1, _, _, _, h => by nomatch h
  | z2 :: zt, lr, 1, isC1', l', zs', h => by
      injection h with hc hl hz; subst hc; subst hl; subst hz
      change evalL lr (256 * evalZ (z2 :: zt) + 200) <
        evalL lr (256 * evalZ (z2 :: zt) + 1000 - 5)
      exact evalL_strictMono lr (by omega)
  | zt, lr, z + 2, isC1', l', zs', h => by
      have h_eq : stepA0ZGo (1 :: lr) (z + 2) zt = .cont Bool.false (0 :: 1 :: 1 :: lr) (z :: zt) := by
        cases zt <;> rfl
      rw [h_eq] at h
      injection h with hc hl hz; subst hc; subst hl; subst hz
      change evalL lr (256 * (evalZ (z :: zt) + 10) + 200) <
        evalL lr (stepZ (z + 3) (evalZ zt) - 5)
      have hb := (stepZ_add3_bound z (evalZ zt) (evalZ_ge_64 zt)).1
      dsimp only [evalZ]
      exact evalL_strictMono lr (by omega)

private theorem stepA0ZGo_c1_lt (l : List (Fin 2)) (z1 : ℕ) (zt : List ℕ)
    (isC1' : Bool) (l' : List (Fin 2)) (zs' : List ℕ)
    (h : stepA0ZGo (0 :: 0 :: l) z1 zt = .cont isC1' l' zs') :
    mainVal isC1' l' zs' < evalL l (evalZ (0 :: (z1 + 1) :: zt)) := by
  rcases z1 with _ | _ | z
  · rcases zt with _ | ⟨z2, zt2⟩
    · nomatch h
    · rcases z2 with _ | z2'
      · rcases zt2 with _ | ⟨z3, zt3⟩
        · nomatch h
        · injection h with hc hl hz; subst hc; subst hl; subst hz
          have h1 : mainVal Bool.false (1 :: 0 :: 0 :: l) ((z3 + 1) :: zt3) =
              evalL (0 :: l) (stepZ (z3 + 1) (evalZ zt3) + 30) := rfl
          rw [h1]
          have h2 := evalL_zero_cons l (stepZ (z3 + 1) (evalZ zt3) + 30)
          have hb := (stepZ_inc_bound z3 (evalZ zt3) (evalZ_ge_64 zt3)).2
          have h3 : evalL l (256 * (stepZ (z3 + 1) (evalZ zt3) + 30) + 200) <
              evalL l (evalZ (0 :: 1 :: 0 :: z3 :: zt3)) := by
            dsimp only [evalZ, stepZ]
            exact evalL_strictMono l (by omega)
          exact Nat.lt_of_le_of_lt h2 h3
      · have h1 := stepA0ZGo_one_lt zt2 (1 :: 0 :: 0 :: l) z2' isC1' l' zs' h
        have hge : 64 ≤ evalZ ((z2' + 1) :: zt2) := evalZ_ge_64 _
        have h2 : evalL (1 :: 0 :: 0 :: l) (evalZ ((z2' + 1) :: zt2) - 5) =
            evalL (0 :: l) (evalZ ((z2' + 1) :: zt2) + 15) := by
          change evalL (0 :: l) (evalZ ((z2' + 1) :: zt2) - 5 + 20) = _
          congr 1; omega
        rw [h2] at h1
        have h3 := evalL_zero_cons l (evalZ ((z2' + 1) :: zt2) + 15)
        have h4 : evalL l (256 * (evalZ ((z2' + 1) :: zt2) + 15) + 200) <
            evalL l (evalZ (0 :: 1 :: (z2' + 1) :: zt2)) := by
          dsimp only [evalZ, stepZ]
          exact evalL_strictMono l (by omega)
        exact Nat.lt_trans h1 (Nat.lt_of_le_of_lt h3 h4)
  · rcases zt with _ | ⟨z2, zt2⟩
    · nomatch h
    · injection h with hc hl hz; subst hc; subst hl; subst hz
      have h1 : mainVal Bool.true (0 :: 1 :: 0 :: 0 :: l) (z2 :: zt2) =
          evalL (0 :: l) (256 * evalZ (z2 :: zt2) + 100) := rfl
      rw [h1]
      have h2 := evalL_zero_cons l (256 * evalZ (z2 :: zt2) + 100)
      have h3 : evalL l (256 * (256 * evalZ (z2 :: zt2) + 100) + 200) <
          evalL l (evalZ (0 :: 2 :: z2 :: zt2)) := by
        dsimp only [evalZ, stepZ]
        exact evalL_strictMono l (by omega)
      exact Nat.lt_of_le_of_lt h2 h3
  · have h_eq : stepA0ZGo (0 :: 0 :: l) (z + 2) zt =
        .cont Bool.false (0 :: 1 :: 0 :: 0 :: l) (z :: zt) := by
      cases zt <;> rfl
    rw [h_eq] at h
    injection h with hc hl hz; subst hc; subst hl; subst hz
    have h1 : mainVal Bool.false (0 :: 1 :: 0 :: 0 :: l) (z :: zt) =
        evalL (0 :: l) (256 * (evalZ (z :: zt) + 10) + 100) := rfl
    rw [h1]
    have h2 := evalL_zero_cons l (256 * (evalZ (z :: zt) + 10) + 100)
    have hb := (stepZ_add3_bound z (evalZ zt) (evalZ_ge_64 zt)).2
    have h3 : evalL l (256 * (256 * (evalZ (z :: zt) + 10) + 100) + 200) <
        evalL l (evalZ (0 :: (z + 3) :: zt)) :=
      evalL_strictMono l hb
    exact Nat.lt_of_le_of_lt h2 h3

private theorem split01RZ_val : ∀ (l : List (Fin 2)) (zs : List ℕ),
    evalL (split01RZ l zs).1 (evalZ (split01RZ l zs).2) = evalL l (evalZ zs)
  | _, [] => rfl
  | _, 0 :: _ => rfl
  | _, (_ + 2) :: _ => rfl
  | l, 1 :: zt => by
      rw [show split01RZ l (1 :: zt) = split01RZ (1 :: 0 :: l) zt from rfl,
          split01RZ_val (1 :: 0 :: l) zt]
      rfl

private theorem sweepLZ_val_le : ∀ (l : List (Fin 2)) (zs : List ℕ),
    evalL (sweepLZ l zs).1 (evalZ (sweepLZ l zs).2 + 10) ≤ evalL l (evalZ zs + 10)
  | [], _ => Nat.le_refl _
  | [⟨0, _⟩], _ => Nat.le_refl _
  | [⟨1, _⟩], zs => by change evalZ zs + 20 + 10 ≤ evalZ zs + 10 + 20; omega
  | [⟨n1 + 2, h1⟩], _ => absurd h1 (by omega)
  | ⟨0, _⟩ :: ⟨0, _⟩ :: _, _ => Nat.le_refl _
  | ⟨0, _⟩ :: ⟨1, _⟩ :: [], zs => by
      change 256 * evalZ zs + 1000 + 10 ≤ 256 * (evalZ zs + 10) + 100; omega
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨0, _⟩ :: xs', zs =>
      Nat.le_trans (sweepLZ_val_le xs' (2 :: zs))
        (by change evalL xs' (256 * evalZ zs + 1000 + 10) ≤
              evalL xs' (256 * (evalZ zs + 10) + 100); exact evalL_mono (by omega))
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨1, _⟩ :: _, _ => Nat.le_refl _
  | ⟨0, _⟩ :: ⟨1, _⟩ :: ⟨n3 + 2, h3⟩ :: _, _ => absurd h3 (by omega)
  | ⟨0, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _ => absurd h2 (by omega)
  | ⟨1, _⟩ :: ⟨0, _⟩ :: xs, zs =>
      Nat.le_trans (sweepLZ_val_le xs (1 :: zs))
        (by change evalL xs (evalZ zs + 20 + 10) ≤ evalL xs (evalZ zs + 10 + 20);
            exact evalL_mono (by omega))
  | ⟨1, _⟩ :: ⟨1, _⟩ :: _, _ => Nat.le_refl _
  | ⟨1, _⟩ :: ⟨n2 + 2, h2⟩ :: _, _ => absurd h2 (by omega)
  | ⟨n1 + 2, h1⟩ :: _ :: _, _ => absurd h1 (by omega)

private theorem evalL_pop00_eq : ∀ (l : List (Fin 2)) (x : ℕ),
    (pop l).1 = 0 → (pop (pop l).2).1 = 0 →
    evalL (pop (pop l).2).2 x = evalL l x
  | [], _, _, _ => rfl
  | [b1], _, h1, _ => by
      simp only [pop] at h1; subst h1; rfl
  | b1 :: b2 :: xs, x, h1, h2 => by
      simp only [pop] at h1 h2; subst h1; subst h2; rfl

private theorem stepIntZ_decreases (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ)
    (hv : IntValid isC1 l zs)
    {isC1' : Bool} {l' : List (Fin 2)} {zs' : List ℕ}
    (hstep : stepIntZ isC1 l zs = .cont isC1' l' zs') :
    mainVal isC1' l' zs' < mainVal isC1 l zs := by
  cases isC1 with
  | true =>
      have hsw_val := split01RZ_val l zs
      obtain ⟨_, _, hnot1⟩ := split01RZ_spec l zs hv.1
      dsimp only [stepIntZ] at hstep
      set l1 := (split01RZ l zs).1
      set zs1 := (split01RZ l zs).2
      change mainVal isC1' l' zs' < evalL l (evalZ zs)
      rw [← hsw_val]
      rcases hzs1 : zs1 with _ | ⟨z0, zt⟩
      · rw [hzs1] at hstep; nomatch hstep
      · rw [hzs1] at hstep
        rcases z0 with _ | _ | z
        · rcases zt with _ | ⟨z1, zt2⟩
          · nomatch hstep
          · rcases z1 with _ | z1'
            · nomatch hstep
            · exact stepA0ZGo_c1_lt l1 z1' zt2 isC1' l' zs' hstep
        · exact absurd hzs1 (hnot1 zt)
        · injection hstep with hc hl hz; subst hc; subst hl; subst hz
          change evalL l1 (evalZ (z :: zt) + 10 + 20) < evalL l1 (evalZ ((z + 2) :: zt))
          have hw : 64 ≤ evalZ zt := evalZ_ge_64 zt
          refine evalL_strictMono l1 ?_
          rcases z with _ | _ | k
          · dsimp only [evalZ, stepZ]; omega
          · dsimp only [evalZ, stepZ]; omega
          · have hk : 64 ≤ stepZ (k + 2) (evalZ zt) := stepZ_ge_64 (k + 2) (evalZ zt) hw
            change stepZ (k + 2) (evalZ zt) + 10 + 20 <
              256 * (256 * stepZ (k + 2) (evalZ zt))
            omega
  | false =>
      have hsw_le := sweepLZ_val_le l zs
      obtain ⟨qL0, hL0_eq, hqL0⟩ := hv.1
      obtain ⟨_, _, hcases, hc11, hc011⟩ :=
        sweepLZ_spec l zs ⟨qL0, hL0_eq, Or.inl hqL0⟩ hv.2
      dsimp only [stepIntZ] at hstep
      set l1 := (sweepLZ l zs).1
      set zs1 := (sweepLZ l zs).2
      change mainVal isC1' l' zs' < evalL l (evalZ zs + 10)
      refine Nat.lt_of_lt_of_le ?_ hsw_le
      by_cases hp1 : (pop l1).1 = 1
      · rw [if_pos hp1] at hstep
        injection hstep with hc hl hz; subst hc; subst hl; subst hz
        have hp2 : (pop (pop l1).2).1 = 1 := hc11 hp1
        rcases l1 with _ | ⟨b1, _ | ⟨b2, lt2⟩⟩
        · simp [pop] at hp1
        · simp [pop] at hp2
        · simp only [pop] at hp1 hp2; subst hp1; subst hp2
          change evalL lt2 (evalZ zs1 + 20) < evalL lt2 (evalZ zs1 + 10 + 15)
          exact evalL_strictMono lt2 (by omega)
      · rw [if_neg hp1] at hstep
        have hp10 : (pop l1).1 = 0 := by have := (pop l1).1.isLt; omega
        by_cases hp2 : (pop (pop l1).2).1 = 1
        · rw [if_pos hp2] at hstep
          injection hstep with hc hl hz; subst hc; subst hl; subst hz
          have hp3 : (pop (pop (pop l1).2).2).1 = 1 := hc011 hp10 hp2
          rcases l1 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, lt3⟩⟩⟩
          · simp [pop] at hp2
          · simp [pop] at hp2
          · simp [pop] at hp3
          · simp only [pop] at hp10 hp2 hp3; subst hp10; subst hp2; subst hp3
            change evalL lt3 (256 * evalZ zs1 + 1000) <
              evalL lt3 (256 * (evalZ zs1 + 10) + 200)
            exact evalL_strictMono lt3 (by omega)
        · rw [if_neg hp2] at hstep
          have hp20 : (pop (pop l1).2).1 = 0 := by have := (pop (pop l1).2).1.isLt; omega
          have hz_pos : ∃ z0 zt, zs1 = (z0 + 1) :: zt := by
            rcases hcases with hz | ⟨h1, _⟩ | ⟨_, h2, _⟩
            · exact hz
            · exact absurd h1 hp1
            · exact absurd h2 hp2
          obtain ⟨z0, zt, hzs1⟩ := hz_pos
          rw [hzs1] at hstep ⊢
          set lt2 := (pop (pop l1).2).2
          have h1 := stepA0ZGo_one_lt zt (1 :: 1 :: lt2) z0 isC1' l' zs' hstep
          have hge : 64 ≤ evalZ ((z0 + 1) :: zt) := evalZ_ge_64 _
          have h2 : evalL (1 :: 1 :: lt2) (evalZ ((z0 + 1) :: zt) - 5) =
              evalL lt2 (evalZ ((z0 + 1) :: zt) + 10) := by
            change evalL lt2 (evalZ ((z0 + 1) :: zt) - 5 + 15) = _
            congr 1; omega
          rw [h2, evalL_pop00_eq l1 _ hp10 hp20] at h1
          exact h1

private theorem outSpec_to_segStepOut {c0 : Cfg (Fin 2) (Fin 6)} {out : IntOut}
    (hsnd : outSpec c0 out)
    (hcont : ∀ isC1' l' zs', out = .cont isC1' l' zs' →
      SegStepOut anchor_tm ValidSeg anchor_evalCfg (evalIntCfg isC1' l' zs')) :
    SegStepOut anchor_tm ValidSeg anchor_evalCfg c0 := by
  cases out with
  | done l' =>
      obtain ⟨hplus, qL', hL', hqL'⟩ := hsnd
      have hv' : ValidSeg (mkSegState .C0 (toToks l') []) := by
        simp only [ValidSeg, mkSegState, expand_restoreL_splitBotOnes, expand_toToks, expand]
        exact ⟨⟨qL', hL', hqL'⟩, rfl⟩
      have heval : anchor_evalCfg (mkSegState .C0 (toToks l') []) = mkCfg stC 0 l' [] := by
        simp [anchor_evalCfg_mkSegState, expand_toToks, expand]
      rw [← heval] at hplus
      exact SegStepOut.step hv' hplus
  | halt =>
      obtain ⟨cfg', hplus, hnone⟩ := hsnd
      exact SegStepOut.halt hplus hnone
  | cont isC1' l' zs' =>
      exact SegStepOut.trans hsnd.1 (hcont isC1' l' zs' rfl)

private theorem era_return_aux :
    ∀ (M : ℕ) (isC1 : Bool) (l : List (Fin 2)) (zs : List ℕ),
      mainVal isC1 l zs = M →
      IntValid isC1 l zs →
      SegStepOut anchor_tm ValidSeg anchor_evalCfg (evalIntCfg isC1 l zs) := by
  intro M
  refine Nat.strongRecOn M (fun M ihM isC1 l zs hM hv => ?_)
  have hsnd := stepIntZ_sound isC1 l zs hv
  refine outSpec_to_segStepOut hsnd (fun isC1' l' zs' hcont => ?_)
  have hlt : mainVal isC1' l' zs' < M := by
    rw [← hM]
    exact stepIntZ_decreases isC1 l zs hv hcont
  obtain ⟨_, hv'⟩ : ((evalIntCfg isC1 l zs) [anchor_tm]⊢⁺ evalIntCfg isC1' l' zs') ∧
      IntValid isC1' l' zs' := by
    rwa [hcont] at hsnd
  exact ihM _ hlt isC1' l' zs' rfl hv'

-- ============================================================================
-- 6. Complete Segmented System Closure (`anchor_segmented_step_sound`)
-- ============================================================================

theorem anchor_segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    SegStepOut anchor_tm ValidSeg anchor_evalCfg (anchor_evalCfg s) := by
  rcases s with ⟨m, b, initL, R0⟩
  set L0 := restoreL b initL
  cases m with
  | C0 =>
      obtain ⟨⟨qL0, hL0, hqL0⟩, hR0⟩ := hs
      have h_in : InvSweepL (bufLBits 0 ++ expand L0) (expand R0) :=
        ⟨⟨qL0, by simpa [bufLBits] using hL0, Or.inl hqL0⟩, by rw [hR0]; rfl⟩
      have ⟨_, hsw⟩ := reach_sweepLGo L0 0 0 R0 (anchor_evalCfg (.C0, b, initL, R0))
        (by rw [anchor_evalCfg_eq_mkCfg]; simp [bufLBits]; exact ReachesIn.zero anchor_tm _)
      have ⟨⟨⟨qL, hL, hqL⟩, hR⟩, hstop10, hstop010⟩ := sweepLGo_valid L0 0 0 R0 h_in
      set cL := (sweepLGo 0 0 L0 R0).1
      set L := (sweepLGo 0 0 L0 R0).2.1
      set R := (sweepLGo 0 0 L0 R0).2.2
      by_cases hl1 : (popBit L).1 = 0
      · have hl1u : (pop (expand L)).1 = 0 := by rwa [← popBit_fst]
        by_cases hl2 : (popBit (popBit L).2).1 = 0
        · have hl2u : (pop (pop (expand L)).2).1 = 0 := by rwa [← popBit_snd, ← popBit_fst]
          have hc00 := reach_C0_00 (expand L) (expand R) hl1u hl2u
          obtain ⟨qLa, hLa, hqLa⟩ := pop_inv_00_L hL hqL hl1u hl2u
          have htr : ReachesIn anchor_tm (cL + 3) (anchor_evalCfg (.C0, b, initL, R0))
              (anchor_evalCfg (mkSegState .A0 (pushBit 1 (popBit (popBit L).2).2) (pushBit 1 R))) := by
            simpa [anchor_evalCfg_mkSegState, expand_pushBit, popBit_snd] using ReachesIn.trans hsw hc00
          have hva0 : ValidSeg (mkSegState .A0 (pushBit 1 (popBit (popBit L).2).2) (pushBit 1 R)) := by
            simp only [ValidSeg, mkSegState, expand_restoreL_splitBotOnes, expand_pushBit, popBit_snd]
            exact ⟨⟨qLa, hLa, hqLa⟩, expand R, rfl, hR⟩
          exact SegStepOut.step hva0 (ReachesIn.to_plus (by omega) htr)
        · have hl2u : (pop (pop (expand L)).2).1 = 1 :=
            fin2_eq_one_of_ne_zero (by rwa [← popBit_snd, ← popBit_fst])
          have hc01 := reach_C0_01 (expand L) (expand R) hl1u hl2u
          set l3 := popBit (popBit (popBit L).2).2
          have hR' : isR01Word (expand (pushTok .t001 0 R)) = true := by
            simpa [expand_pushTok, tokWord, repWord] using isR01Word_rep_001 1 hR
          by_cases hl3 : l3.1 = 0
          · have hl3u : (pop (pop (pop (expand L)).2).2).1 = 0 := by
              simpa [l3, popBit_fst, popBit_snd] using hl3
            rcases hstop010 with hL01 | hcontra
            · have hmid : ReachesIn anchor_tm (cL + 3) (anchor_evalCfg (.C0, b, initL, R0))
                  (mkCfg stC 0 [] (expand (pushTok .t001 0 R))) := by
                simpa [hl3u, expand_pushTok, tokWord, repWord, hL01, pop] using
                  ReachesIn.trans hsw hc01
              have hc00 := reach_C0_00 [] (expand (pushTok .t001 0 R)) rfl rfl
              have htr : ReachesIn anchor_tm (cL + 3 + 3) (anchor_evalCfg (.C0, b, initL, R0))
                  (anchor_evalCfg (mkSegState .A0 [(.o, 0)] (pushBit 1 (pushTok .t001 0 R)))) := by
                simpa [anchor_evalCfg_mkSegState, expand, tokWord, repWord, expand_pushBit, pop] using
                  ReachesIn.trans hmid hc00
              have hva0 : ValidSeg (mkSegState .A0 [(.o, 0)] (pushBit 1 (pushTok .t001 0 R))) := by
                simp only [ValidSeg, mkSegState, expand_restoreL_splitBotOnes,
                  expand, tokWord, repWord, expand_pushBit]
                exact ⟨⟨1, rfl, rfl⟩, expand (pushTok .t001 0 R), rfl, hR'⟩
              exact SegStepOut.step hva0 (ReachesIn.to_plus (by omega) htr)
            · exact absurd ⟨hl1u, hl2u, hl3u⟩ hcontra
          · have hl3u : (pop (pop (pop (expand L)).2).2).1 = 1 :=
              fin2_eq_one_of_ne_zero (by simpa [l3, popBit_fst, popBit_snd] using hl3)
            obtain ⟨qL', hL', hqL'⟩ := pop_inv_011_L hL hqL hl1u hl2u hl3u
            have htr : ReachesIn anchor_tm (cL + 3) (anchor_evalCfg (.C0, b, initL, R0))
                (anchor_evalCfg (mkSegState .C1 l3.2 (pushTok .t001 0 R))) := by
              simpa [anchor_evalCfg_mkSegState, hl3u, expand_pushTok, tokWord, repWord,
                l3, popBit_snd] using ReachesIn.trans hsw hc01
            have hv' : ValidSeg (mkSegState .C1 l3.2 (pushTok .t001 0 R)) := by
              simp only [ValidSeg, mkSegState, expand_restoreL_splitBotOnes]
              exact ⟨⟨qL', by simpa [l3, popBit_snd] using hL', hqL'⟩, hR',
                by simp [expand_pushTok, tokWord, repWord]⟩
            exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
      · have hl1u : (pop (expand L)).1 = 1 :=
          fin2_eq_one_of_ne_zero (by rwa [← popBit_fst])
        have hc1 := reach_C0_1 (expand L) (expand R) hl1u
        set l2 := popBit (popBit L).2
        have hR' : isR01Word (expand (pushTok .p01 0 R)) = true := by
          simpa [expand_pushTok, tokWord, repWord] using isR01Word_rep_01 1 hR
        by_cases hl2 : l2.1 = 0
        · have hl2u : (pop (pop (expand L)).2).1 = 0 := by
            simpa [l2, popBit_fst, popBit_snd] using hl2
          rcases hstop10 with hL1 | hcontra
          · have hmid : ReachesIn anchor_tm (cL + 2) (anchor_evalCfg (.C0, b, initL, R0))
                (mkCfg stC 0 [] (expand (pushTok .p01 0 R))) := by
              simpa [hl2u, expand_pushTok, tokWord, repWord, hL1, pop] using
                ReachesIn.trans hsw hc1
            have hc00 := reach_C0_00 [] (expand (pushTok .p01 0 R)) rfl rfl
            have htr : ReachesIn anchor_tm (cL + 2 + 3) (anchor_evalCfg (.C0, b, initL, R0))
                (anchor_evalCfg (mkSegState .A0 [(.o, 0)] (pushBit 1 (pushTok .p01 0 R)))) := by
              simpa [anchor_evalCfg_mkSegState, expand, tokWord, repWord, expand_pushBit, pop] using
                ReachesIn.trans hmid hc00
            have hva0 : ValidSeg (mkSegState .A0 [(.o, 0)] (pushBit 1 (pushTok .p01 0 R))) := by
              simp only [ValidSeg, mkSegState, expand_restoreL_splitBotOnes,
                expand, tokWord, repWord, expand_pushBit]
              exact ⟨⟨1, rfl, rfl⟩, expand (pushTok .p01 0 R), rfl, hR'⟩
            exact SegStepOut.step hva0 (ReachesIn.to_plus (by omega) htr)
          · exact absurd ⟨hl1u, hl2u⟩ hcontra
        · have hl2u : (pop (pop (expand L)).2).1 = 1 :=
            fin2_eq_one_of_ne_zero (by simpa [l2, popBit_fst, popBit_snd] using hl2)
          obtain ⟨qL', hL', hqL'⟩ := pop_inv_11_L hL hqL hl1u hl2u
          have htr : ReachesIn anchor_tm (cL + 2) (anchor_evalCfg (.C0, b, initL, R0))
              (anchor_evalCfg (mkSegState .C1 l2.2 (pushTok .p01 0 R))) := by
            simpa [anchor_evalCfg_mkSegState, hl2u, expand_pushTok, tokWord, repWord,
              l2, popBit_snd] using ReachesIn.trans hsw hc1
          have hv' : ValidSeg (mkSegState .C1 l2.2 (pushTok .p01 0 R)) := by
            simp only [ValidSeg, mkSegState, expand_restoreL_splitBotOnes]
            exact ⟨⟨qL', by simpa [l2, popBit_snd] using hL', hqL'⟩, hR',
              by simp [expand_pushTok, tokWord, repWord]⟩
          exact SegStepOut.step hv' (ReachesIn.to_plus (by omega) htr)
  | C1 =>
      obtain ⟨hL0, hR0, hne⟩ := hs
      obtain ⟨heqZ, hneZ⟩ := encZ_r01ToZ (expand R0) hR0
      have hiv : IntValid Bool.true (expand L0) (r01ToZ (expand R0)) :=
        ⟨hL0, ⟨hneZ hne, Or.inl rfl⟩⟩
      have heval : anchor_evalCfg (.C1, b, initL, R0) =
          evalIntCfg Bool.true (expand L0) (r01ToZ (expand R0)) := by
        rw [anchor_evalCfg_eq_mkCfg]
        simp [evalIntCfg, heqZ, L0]
      rw [heval]
      exact era_return_aux _ Bool.true (expand L0) (r01ToZ (expand R0)) rfl hiv
  | A0 =>
      obtain ⟨hL0, rt, hrt_eq, hrt⟩ := hs
      obtain ⟨heqZ, _⟩ := encZ_r01ToZ rt hrt
      have heval : anchor_evalCfg (.A0, b, initL, R0) =
          mkCfg stA 0 (expand L0) (encZ (0 :: r01ToZ rt)) := by
        rw [anchor_evalCfg_eq_mkCfg, hrt_eq]
        simp [encZ, zWord, heqZ, L0]
      rw [heval]
      have hsnd := stepA0ZGo_sound (r01ToZ rt) (expand L0) 0 hL0
      refine outSpec_to_segStepOut hsnd (fun isC1' l' zs' hcont => ?_)
      obtain ⟨_, hv'⟩ :
          ((mkCfg stA 0 (expand L0) (encZ (0 :: r01ToZ rt))) [anchor_tm]⊢⁺
            evalIntCfg isC1' l' zs') ∧ IntValid isC1' l' zs' := by
        rwa [hcont] at hsnd
      exact era_return_aux _ isC1' l' zs' rfl hv'

theorem anchor_segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((anchor_evalCfg s) [anchor_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone) :=
  anchor_segmented_step_sound s hs

-- ============================================================================
-- E1 Conjugation from `anchor_tm` (`1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA`) to `target_tm`
-- ============================================================================

@[simp] def σ_e1 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 0
  | 5 => 5

def conjOut (σ : Fin 6 → Fin 6) :
    Option (Fin 6) × Stmt (Fin 2) → Option (Fin 6) × Stmt (Fin 2)
  | (q', st) => (q'.map σ, st)

def conjCfg (σ : Fin 6 → Fin 6) (c : Cfg (Fin 2) (Fin 6)) :
    Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map σ, c.tape⟩

def TableIso (M' M : Machine (Fin 2) (Fin 6)) (σ : Fin 6 → Fin 6) : Prop :=
  Function.Injective σ ∧ ∀ q a, M' (σ q) a = (M q a).map (conjOut σ)

theorem tableIso_e1 : TableIso target_tm anchor_tm σ_e1 := by
  refine ⟨?_, ?_⟩
  · intro a b h; revert a b h; decide
  · intro q a
    rcases q with ⟨_ | _ | _ | _ | _ | _ | q, hq⟩ <;>
      rcases a with ⟨_ | _ | a, ha⟩ <;> first | rfl | omega

theorem step_conj_eq {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6}
    (h : TableIso M' M σ) (c : Cfg (Fin 2) (Fin 6)) :
    step M' (conjCfg σ c) = (step M c).map (conjCfg σ) := by
  rcases c with ⟨_ | q, T⟩
  · rfl
  · simp only [conjCfg, step, Option.map_some, h.2 q T.head, Option.map_map]
    congr 1

theorem enc_multiStep_conj_eq {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6}
    (h : TableIso M' M σ) (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) :
    multiStep M' (conjCfg σ c) n = (multiStep M c n).map (conjCfg σ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [multiStep, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    cases (Option.bind · (step M))^[n] (some c) with
    | none => rfl
    | some W => simp [step_conj_eq h]

def modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .C0 => { q := σ_e1 stC, dir := .mid, vL := .id [], vR := .id [] }
  | .C1 => { q := σ_e1 stC, dir := .right, vL := .id [], vR := .id [1] }
  | .A0 => { q := σ_e1 stA, dir := .mid, vL := .id [], vR := .id [] }

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg modeSpec modeOf encSegL encSegR s

theorem evalCfg_eq_conj (s : SegState) :
    evalCfg s = conjCfg σ_e1 (anchor_evalCfg s) := by
  rcases s with ⟨_ | _ | _, b, initL, R⟩ <;>
    simp [evalCfg, anchor_evalCfg, evalSegCfg, evalSegModeSpec,
      modeSpec, anchor_modeSpec, modeOf, conjCfg, applyView]

def s₀ : SegState := (.C0, 2, [(.z, 0)], [])

private theorem step_mkCfg_right_t {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop r).1 (b :: l) (pop r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h0 : (init [] : Cfg (Fin 2) (Fin 6)) = mkCfg 0 0 [] [] := rfl
  have h_goal : evalCfg s₀ = mkCfg 3 0 [0, 1, 1] [] := by
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, s₀,
      encSegL, encSegR, restoreL, expand, tokWord, repWord, applyView, mkCfg, σ_e1, stC]
  rw [h0, h_goal]
  refine ReachesIn.to_plus (n := 3) (by omega) ?_
  refine ReachesIn.step_left (step_mkCfg_right_t rfl [] []) ?_
  refine ReachesIn.step_left (step_mkCfg_right_t rfl [1] []) ?_
  refine ReachesIn.step_left (step_mkCfg_right_t rfl [1, 1] []) ?_
  exact ReachesIn.zero target_tm _

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg_a, ⟨n, hn, hstep⟩, h_next⟩ := anchor_segmented_system_closed s hs
  refine ⟨conjCfg σ_e1 cfg_a, ⟨n, hn, ?_⟩, ?_⟩
  · rw [evalCfg_eq_conj s]
    rw [enc_multiStep_conj_eq tableIso_e1 n (anchor_evalCfg s), hstep]
    rfl
  · rcases h_next with ⟨s', hs', rfl⟩ | h_halt
    · exact Or.inl ⟨s', hs', (evalCfg_eq_conj s').symm⟩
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

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_modeSpec ValidSeg modeOf segsL segsR encSegL encSegR evalCfg
    [.C0, .C1, .A0] (by decide) (by decide) (fun m => by cases m <;> simp)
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

end BusyBeaver.M_1RB0LD_1RCHHH_0RD0RE_1LE0RF_0LA0LD_1RD0RB
