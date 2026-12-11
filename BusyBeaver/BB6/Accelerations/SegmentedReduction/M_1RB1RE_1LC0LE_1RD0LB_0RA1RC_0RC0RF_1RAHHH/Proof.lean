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
# Busy Beaver Machine `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open BusyBeaver

attribute [local simp] BusyBeaver.pow_zero_list BusyBeaver.pow_succ_list
  BusyBeaver.cons_append_list BusyBeaver.nil_append_list

local notation "zB" => ListBlank (Fin 2)

/-- Canonical control modes of the 3-region dominant-wall segmented system. -/
inductive SegMode where
  | hub0
  | hub2
  | pump
  deriving DecidableEq

namespace Anchor672

/-- Anchor transition function `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`). -/
def src_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => none

/-- Canonical segmented state `(mode, leadingRun, tailBlocks)`. -/
abbrev SegState := SegMode × ℕ × List (ℕ × ℕ)

/-- Control mode projection. -/
@[simp] def modeOf (s : SegState) : SegMode := s.1

/-- Convert `(b, c)` block stack to `.wordRun` frames encoding `([1,0]^b ++ [1]^c ++ [0])`. -/
def blocksToFrames : List (ℕ × ℕ) → List (List (Fin 2) × ℕ)
  | [] => []
  | (b, c) :: rest => ([1, 0], b) :: ([1], c) :: ([0], 1) :: blocksToFrames rest

/-- Total bit-span of a `(b, c)` block stack. -/
def blockSpan : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b, c) :: rest => 2 * b + c + 1 + blockSpan rest

/-- First-block dominance invariant: the leading register strictly dominates `blockSpan tail`. -/
def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .hub0 => 20 * blockSpan s.2.2 + 500 ≤ s.2.1
  | .hub2 => 20 * blockSpan s.2.2 + 500 ≤ s.2.1
  | .pump => 12 * blockSpan s.2.2 + 500 ≤ s.2.1

/-- Left segmented half-tape (always blank `default`). -/
def segsL (_ : SegState) : List (SegRegionKind (Fin 2)) := []

/-- Right segmented half-tape (3 distinct non-blank regions in every mode). -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.1 with
  | .hub0 => [.reg [1, 0] s.2.1, .gadget [0], .wordRun (blocksToFrames s.2.2)]
  | .hub2 => [.reg [1, 0] s.2.1, .gadget [1, 1, 0], .wordRun (blocksToFrames s.2.2)]
  | .pump => [.gadget [1, 0], .reg [1] s.2.1, .wordRun (([0], 1) :: blocksToFrames s.2.2)]

/-- Direct configuration evaluator on the blank-left boundary in state `A = 0`. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 0, ⟨0, default, evalSegmentedHalf (segsR s)⟩⟩

/-! ### 2. `ListBlank` Indexing & Bilateral `IsNowhereDenseHalf` Proofs -/

theorem list_pow_length (u : List (Fin 2)) (n : ℕ) : (u ^ n).length = n * u.length := by
  induction n with
  | zero => simp [HPow.hPow, List.replicate, List.flatten]
  | succ k ih =>
    simp only [BusyBeaver.pow_succ_list, List.length_append, ih]
    rw [Nat.succ_mul]
    omega

theorem nth_append_left (l : List (Fin 2)) (t : zB) (i : ℕ) (hi : i < l.length) :
    (l +> t).nth i = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [BusyBeaver.listblank_append_cons, ListBlank.nth_zero]
    | succ j =>
      simp only [BusyBeaver.listblank_append_cons, ListBlank.nth_succ, ListBlank.tail_cons]
      exact ih j (by simpa using hi)

theorem nth_append_right (l : List (Fin 2)) (t : zB) (i : ℕ) (hi : l.length ≤ i) :
    (l +> t).nth i = t.nth (i - l.length) := by
  induction l generalizing i with
  | nil => simp [BusyBeaver.listblank_append_nil]
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [BusyBeaver.listblank_append_cons, ListBlank.nth_succ, ListBlank.tail_cons,
        List.length_cons] at hi ⊢
      have hj : xs.length ≤ j := by omega
      rw [ih j hj]
      congr 1
      omega

theorem nth_default_eq_zero (i : ℕ) : (default : zB).nth i = 0 := by
  induction i with
  | zero => rfl
  | succ j ih => simp [ListBlank.nth_succ, BusyBeaver.default_tail, ih]

theorem nth_append_default_ge (l : List (Fin 2)) (i : ℕ) (hi : l.length ≤ i) :
    (l +> (default : zB)).nth i = 0 := by
  rw [nth_append_right l default i hi, nth_default_eq_zero]

theorem nth_pow10 (a i : ℕ) (hi : i < 2 * a) :
    ((([1, 0] : List (Fin 2)) ^ a)[i]'(by rw [list_pow_length]; simp; omega)) =
      if i % 2 = 0 then 1 else 0 := by
  induction a generalizing i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ m =>
        have hm : m < 2 * k := by omega
        have h := ih m hm
        have hmod : (m + 2) % 2 = m % 2 := by omega
        simpa [BusyBeaver.pow_succ_list, hmod] using h

theorem nth_pow1 (a i : ℕ) (hi : i < a) :
    ((([1] : List (Fin 2)) ^ a)[i]'(by rw [list_pow_length]; simpa using hi)) = 1 := by
  induction a generalizing i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < k := by omega
      simpa [BusyBeaver.pow_succ_list] using ih j hj

theorem nth_pow001_end (m : ℕ) :
    ((([0, 0, 1] : List (Fin 2)) ^ (m + 1))[3 * m + 2]'(by rw [list_pow_length]; simp; omega)) = 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simpa [BusyBeaver.pow_succ_list, Nat.mul_add, Nat.add_assoc] using ih

theorem evalSegRegion_blocksToFrames_len (tail : List (ℕ × ℕ)) :
    (evalSegRegion (.wordRun (blocksToFrames tail))).length = blockSpan tail := by
  induction tail with
  | nil => simp [blocksToFrames, evalSegRegion, blockSpan]
  | cons hd rest ih =>
    rcases hd with ⟨b, c⟩
    simp only [blocksToFrames, evalSegRegion, List.length_append, list_pow_length,
      List.length_cons, List.length_nil, blockSpan, ih]
    omega

/-- Flatten a segmented half-tape list into a single finite `List (Fin 2)`. -/
def segsFlat : List (SegRegionKind (Fin 2)) → List (Fin 2)
  | [] => []
  | r :: rs => evalSegRegion r ++ segsFlat rs

theorem evalSegmentedHalf_eq_flat (rs : List (SegRegionKind (Fin 2))) :
    evalSegmentedHalf rs = (segsFlat rs) +> (default : zB) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [evalSegmentedHalf, segsFlat, ih, BusyBeaver.listblank_append_right_assoc]

/-- Prefix extraction of length `n` from any `ListBlank (Fin 2)`. -/
def takePrefix : ℕ → zB → List (Fin 2)
  | 0, _ => []
  | n + 1, t => t.head :: takePrefix n t.tail

theorem takePrefix_length (n : ℕ) (t : zB) : (takePrefix n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih => simp [takePrefix, ih]

theorem takePrefix_get (n : ℕ) (t : zB) (i : ℕ) (hi : i < n) :
    (takePrefix n t)[i]'(by rw [takePrefix_length]; exact hi) = t.nth i := by
  induction n generalizing t i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => simp [takePrefix, ListBlank.nth_zero]
    | succ j =>
      simp only [takePrefix, List.getElem_cons_succ, ListBlank.nth_succ]
      exact ih t.tail j (by omega)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  intro s _ n
  refine ⟨((([0] : List (Fin 2)) ^ n) ++ [1]) +> default, ?_, ?_⟩
  · intro i hi
    have hlen : ((([0] : List (Fin 2)) ^ n) ++ [1]).length = n + 1 := by
      simp [list_pow_length]
    rw [nth_append_left _ default i (by omega)]
    have h0 : ((([0] : List (Fin 2)) ^ n) ++ [1])[i]'(by omega) =
        (([0] : List (Fin 2)) ^ n)[i]'(by rw [list_pow_length]; simpa using hi) := by
      apply List.getElem_append_left
    rw [h0]
    have hpow : ∀ (k j : ℕ) (hj : j < k),
        (([0] : List (Fin 2)) ^ k)[j]'(by rw [list_pow_length]; simpa using hj) = 0 := by
      intro k
      induction k with
      | zero => intro j hj; omega
      | succ k ih =>
        intro j hj
        cases j with
        | zero => rfl
        | succ m => simpa [BusyBeaver.pow_succ_list] using ih m (by omega)
    rw [hpow n i hi]
    simp [segsL, evalSegmentedHalf, nth_default_eq_zero]
  · intro s' _ heq
    have hnth := congrArg (fun t => t.nth n) heq
    have hlen : ((([0] : List (Fin 2)) ^ n) ++ [1]).length = n + 1 := by
      simp [list_pow_length]
    rw [nth_append_left _ default n (by omega)] at hnth
    have h1 : ((([0] : List (Fin 2)) ^ n) ++ [1])[n]'(by omega) = 1 := by
      have hln : (([0] : List (Fin 2)) ^ n).length = n := by simp [list_pow_length]
      rw [List.getElem_append_right (by omega)]
      simp [hln]
    rw [h1] at hnth
    simp [segsL, evalSegmentedHalf, nth_default_eq_zero] at hnth

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  intro s _ n
  let p := takePrefix n (evalSegmentedHalf (segsR s))
  let bad : zB := (p ++ (([0, 0, 1] : List (Fin 2)) ^ (n + 10))) +> default
  refine ⟨bad, ?_, ?_⟩
  · intro i hi
    have hp_len : p.length = n := takePrefix_length n _
    have hlt : i < (p ++ (([0, 0, 1] : List (Fin 2)) ^ (n + 10))).length := by
      simp [hp_len, list_pow_length]; omega
    rw [nth_append_left _ default i hlt]
    rw [List.getElem_append_left (by omega)]
    exact takePrefix_get n _ i hi
  · intro s' hv' heq
    dsimp only at heq
    have hp_len : p.length = n := takePrefix_length n _
    have hbad_n : bad.nth n = 0 := by
      have hlt : n < (p ++ (([0, 0, 1] : List (Fin 2)) ^ (n + 10))).length := by
        simp [hp_len, list_pow_length]
      rw [nth_append_left _ default n hlt, List.getElem_append_right (by omega)]
      simp [hp_len, BusyBeaver.pow_succ_list]
    have hbad_n1 : bad.nth (n + 1) = 0 := by
      have hlt : n + 1 < (p ++ (([0, 0, 1] : List (Fin 2)) ^ (n + 10))).length := by
        simp [hp_len, list_pow_length]
      rw [nth_append_left _ default (n + 1) hlt, List.getElem_append_right (by omega)]
      have hidx : n + 1 - p.length = 1 := by omega
      simp [hidx, BusyBeaver.pow_succ_list]
    have hbad_end : bad.nth (4 * n + 29) = 1 := by
      have hlt : 4 * n + 29 < (p ++ (([0, 0, 1] : List (Fin 2)) ^ (n + 10))).length := by
        simp [hp_len, list_pow_length]; omega
      rw [nth_append_left _ default (4 * n + 29) hlt, List.getElem_append_right (by omega)]
      have hidx : 4 * n + 29 - p.length = 3 * (n + 9) + 2 := by omega
      have hpow_eq : (([0, 0, 1] : List (Fin 2)) ^ (n + 10))[4 * n + 29 - p.length]'(by
          simp [hp_len, list_pow_length]; omega) =
          (([0, 0, 1] : List (Fin 2)) ^ ((n + 9) + 1))[3 * (n + 9) + 2]'(by
            rw [list_pow_length]; simp; omega) := by
        congr 1
      rw [hpow_eq]
      exact nth_pow001_end (n + 9)
    rcases s' with ⟨m', a', tail'⟩
    have ha_le : a' ≤ n + 1 := by
      cases m' with
      | hub0 =>
        rcases Nat.lt_or_ge (n + 1) a' with hgt | hle
        · exfalso
          have hlt1 : n + 1 < 2 * a' := by omega
          have hlt0 : n < 2 * a' := by omega
          have hget : ∀ k (hk : k < 2 * a'),
              (evalSegmentedHalf (segsR (.hub0, a', tail'))).nth k = if k % 2 = 0 then 1 else 0 := by
            intro k hk
            rw [evalSegmentedHalf_eq_flat]
            have hpre : (([1, 0] : List (Fin 2)) ^ a').length = 2 * a' := by simp [list_pow_length]; omega
            simp only [segsR, segsFlat, evalSegRegion]
            rw [nth_append_left _ default k (by simp [hpre]; omega),
                List.getElem_append_left (by omega)]
            exact nth_pow10 a' k hk
          have h0 : bad.nth n = if n % 2 = 0 then 1 else 0 := by rw [← heq]; exact hget n hlt0
          have h1 : bad.nth (n + 1) = if (n + 1) % 2 = 0 then 1 else 0 := by
            rw [← heq]; exact hget (n + 1) hlt1
          rw [hbad_n] at h0; rw [hbad_n1] at h1
          have hpar : n % 2 = 0 ∨ (n + 1) % 2 = 0 := by omega
          rcases hpar with hp | hp
          · simp [hp] at h0
          · simp [hp] at h1
        · exact hle
      | hub2 =>
        rcases Nat.lt_or_ge (n + 1) a' with hgt | hle
        · exfalso
          have hlt1 : n + 1 < 2 * a' := by omega
          have hlt0 : n < 2 * a' := by omega
          have hget : ∀ k (hk : k < 2 * a'),
              (evalSegmentedHalf (segsR (.hub2, a', tail'))).nth k = if k % 2 = 0 then 1 else 0 := by
            intro k hk
            rw [evalSegmentedHalf_eq_flat]
            have hpre : (([1, 0] : List (Fin 2)) ^ a').length = 2 * a' := by simp [list_pow_length]; omega
            simp only [segsR, segsFlat, evalSegRegion]
            rw [nth_append_left _ default k (by simp [hpre]; omega),
                List.getElem_append_left (by omega)]
            exact nth_pow10 a' k hk
          have h0 : bad.nth n = if n % 2 = 0 then 1 else 0 := by rw [← heq]; exact hget n hlt0
          have h1 : bad.nth (n + 1) = if (n + 1) % 2 = 0 then 1 else 0 := by
            rw [← heq]; exact hget (n + 1) hlt1
          rw [hbad_n] at h0; rw [hbad_n1] at h1
          have hpar : n % 2 = 0 ∨ (n + 1) % 2 = 0 := by omega
          rcases hpar with hp | hp
          · simp [hp] at h0
          · simp [hp] at h1
        · exact hle
      | pump =>
        rcases Nat.lt_or_ge (n + 1) a' with hgt | hle
        · exfalso
          cases n with
          | zero =>
            have h0 : (evalSegmentedHalf (segsR (.pump, a', tail'))).nth 0 = 1 := by
              rw [evalSegmentedHalf_eq_flat]
              simp [segsR, segsFlat, evalSegRegion, BusyBeaver.listblank_append_cons, ListBlank.nth_zero]
            rw [heq] at h0
            rw [hbad_n] at h0
            exact absurd h0 (by decide)
          | succ n' =>
            have hk : n' < a' := by omega
            have h1 : (evalSegmentedHalf (segsR (.pump, a', tail'))).nth (n' + 2) = 1 := by
              rw [evalSegmentedHalf_eq_flat]
              simp only [segsR, segsFlat, evalSegRegion, List.cons_append, List.nil_append]
              have hlen1 : (([1] : List (Fin 2)) ^ a').length = a' := by simp [list_pow_length]
              rw [nth_append_left _ default (n' + 2) (by simp [hlen1]; omega)]
              simp only [List.getElem_cons_succ]
              rw [List.getElem_append_left (by omega)]
              exact nth_pow1 a' n' hk
            rw [heq] at h1
            have hidx : n' + 2 = (n' + 1) + 1 := by omega
            rw [hidx, hbad_n1] at h1
            exact absurd h1 (by decide)
        · exact hle
    have hsp_le : blockSpan tail' ≤ a' := by
      cases m' <;> simp only [ValidSeg] at hv' <;> omega
    have hflat_len : (segsFlat (segsR (m', a', tail'))).length ≤ 4 * n + 29 := by
      cases m' <;>
        simp only [segsR, segsFlat, evalSegRegion, List.length_append, list_pow_length,
          List.length_cons, List.length_nil, evalSegRegion_blocksToFrames_len] <;> omega
    have hzero : (evalSegmentedHalf (segsR (m', a', tail'))).nth (4 * n + 29) = 0 := by
      rw [evalSegmentedHalf_eq_flat]
      exact nth_append_default_ge _ _ hflat_len
    rw [heq, hbad_end] at hzero
    exact absurd hzero (by decide)

/-! ### 3. 1-Run Encoding, Block Conversion, Potential `phiR`, `spanR`, `cnt2R` -/

/-- Half-tape encoding of a `(b, c)` block stack (matches `evalSegmentedHalf (wordRun)`). -/
def encBlocks : List (ℕ × ℕ) → zB
  | [] => default
  | (b, c) :: rest =>
    (([1, 0] : List (Fin 2)) ^ b) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encBlocks rest))

theorem evalWordRun_blocksToFrames (tail : List (ℕ × ℕ)) :
    (evalSegRegion (.wordRun (blocksToFrames tail))) +> (default : zB) = encBlocks tail := by
  induction tail with
  | nil => simp [blocksToFrames, evalSegRegion, encBlocks, BusyBeaver.listblank_append_nil]
  | cons hd rest ih =>
    rcases hd with ⟨b, c⟩
    simp only [blocksToFrames, evalSegRegion, BusyBeaver.listblank_append_right_assoc, ih, encBlocks]
    simp [HPow.hPow, List.replicate, List.flatten, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]

/-- Half-tape encoding of a 1-run list `List ℕ` as `(1^x 0)` concatenated onto `default`. -/
def encRuns : List ℕ → zB
  | [] => default
  | x :: xs => (([1] : List (Fin 2)) ^ x) +> ((0 : Fin 2) >> encRuns xs)

theorem encRuns_replicate_one (a : ℕ) (xs : List ℕ) :
    encRuns (List.replicate a 1 ++ xs) = (([1, 0] : List (Fin 2)) ^ a) +> encRuns xs := by
  induction a with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, encRuns, ih, BusyBeaver.pow_succ_list,
      BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
      BusyBeaver.listblank_append_nil]
    rfl

/-- Convert `(b, c)` blocks to a 1-run list `List ℕ`. -/
def blocksToRuns : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (b, c) :: rest => List.replicate b 1 ++ c :: blocksToRuns rest

/-- Convert a 1-run list `List ℕ` back to `(b, c)` blocks by grouping leading `1`s. -/
def runsToBlocksAux : ℕ → List ℕ → List (ℕ × ℕ)
  | a, [] => if a = 0 then [] else [(a, 0)]
  | a, 1 :: xs => runsToBlocksAux (a + 1) xs
  | a, x :: xs => (a, x) :: runsToBlocksAux 0 xs

def runsToBlocks (R : List ℕ) : List (ℕ × ℕ) := runsToBlocksAux 0 R

/-- Total bit-span of a 1-run list: `∑ (x + 1)`. -/
def spanR : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 1 + spanR xs

theorem spanR_append (xs ys : List ℕ) : spanR (xs ++ ys) = spanR xs + spanR ys := by
  induction xs with
  | nil => simp [spanR]
  | cons x xs ih => simp [spanR, ih]; omega

theorem spanR_replicate_one (a : ℕ) : spanR (List.replicate a 1) = 2 * a := by
  induction a with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, spanR, ih]; omega

theorem encRuns_blocksToRuns (tail : List (ℕ × ℕ)) :
    encRuns (blocksToRuns tail) = encBlocks tail := by
  induction tail with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨b, c⟩
    simp only [blocksToRuns, encRuns_replicate_one, encRuns, ih, encBlocks]

theorem spanR_blocksToRuns (tail : List (ℕ × ℕ)) :
    spanR (blocksToRuns tail) = blockSpan tail := by
  induction tail with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨b, c⟩
    simp only [blocksToRuns, spanR_append, spanR_replicate_one, spanR, blockSpan, ih]
    omega

theorem encBlocks_runsToBlocksAux (a : ℕ) (R : List ℕ) :
    encBlocks (runsToBlocksAux a R) = (([1, 0] : List (Fin 2)) ^ a) +> encRuns R := by
  induction R generalizing a with
  | nil =>
    cases a with
    | zero => rfl
    | succ k =>
      simp only [runsToBlocksAux, Nat.succ_ne_zero, ↓reduceIte, encBlocks, encRuns,
        BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
  | cons x xs ih =>
    cases x with
    | zero =>
      simp only [runsToBlocksAux, encBlocks, encRuns, ih, BusyBeaver.pow_zero_list,
        BusyBeaver.listblank_append_nil]
    | succ x' =>
      cases x' with
      | zero =>
        change encBlocks (runsToBlocksAux (a + 1) xs) =
          (([1, 0] : List (Fin 2)) ^ a) +> encRuns (1 :: xs)
        rw [ih, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) a 1,
            BusyBeaver.listblank_append_right_assoc]
        rfl
      | succ x'' =>
        change encBlocks ((a, x'' + 2) :: runsToBlocksAux 0 xs) =
          (([1, 0] : List (Fin 2)) ^ a) +> encRuns ((x'' + 2) :: xs)
        simp only [encBlocks, encRuns, ih, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]

theorem encBlocks_runsToBlocks (R : List ℕ) : encBlocks (runsToBlocks R) = encRuns R := by
  simpa [runsToBlocks] using encBlocks_runsToBlocksAux 0 R

theorem blockSpan_runsToBlocksAux (a : ℕ) (R : List ℕ) :
    blockSpan (runsToBlocksAux a R) ≤ 2 * a + spanR R + 1 := by
  induction R generalizing a with
  | nil =>
    cases a with
    | zero => simp [runsToBlocksAux, blockSpan, spanR]
    | succ k => simp [runsToBlocksAux, blockSpan, spanR]
  | cons x xs ih =>
    cases x with
    | zero =>
      have h := ih 0
      simp only [runsToBlocksAux, blockSpan, spanR] at h ⊢
      omega
    | succ x' =>
      cases x' with
      | zero =>
        have h := ih (a + 1)
        change blockSpan (runsToBlocksAux (a + 1) xs) ≤ 2 * a + spanR (1 :: xs) + 1
        simp only [spanR] at h ⊢
        omega
      | succ x'' =>
        have h := ih 0
        simp only [runsToBlocksAux, blockSpan, spanR] at h ⊢
        omega

theorem blockSpan_runsToBlocks (R : List ℕ) : blockSpan (runsToBlocks R) ≤ spanR R + 1 := by
  simpa [runsToBlocks] using blockSpan_runsToBlocksAux 0 R

/-- Normalized 1-run list (no trailing `0`). -/
def IsNorm : List ℕ → Prop
  | [] => True
  | [0] => False
  | [_ + 1] => True
  | _ :: y :: ys => IsNorm (y :: ys)

/-- Strip trailing `0`s from a 1-run list. -/
def normR : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    match normR xs with
    | [] => if x = 0 then [] else [x]
    | y :: ys => x :: y :: ys

theorem isNorm_normR (R : List ℕ) : IsNorm (normR R) := by
  induction R with
  | nil => trivial
  | cons x xs ih =>
    simp only [normR]
    cases h : normR xs with
    | nil =>
      cases x with
      | zero => simp [IsNorm]
      | succ k => simp [IsNorm]
    | cons y ys =>
      rw [h] at ih
      simpa [IsNorm] using ih

theorem normR_cons_one_head_ne_two (xs : List ℕ) : (normR (1 :: xs)).head? ≠ some 2 := by
  simp only [normR]
  cases normR xs <;> simp

theorem isNorm_cons {x : ℕ} {xs : List ℕ} (hxs : IsNorm xs) (hne : xs ≠ [] ∨ x ≠ 0) :
    IsNorm (x :: xs) := by
  cases xs with
  | nil =>
    rcases hne with h | hx
    · exact absurd rfl h
    · cases x with
      | zero => exact absurd rfl hx
      | succ k => trivial
  | cons y ys => simpa [IsNorm] using hxs

theorem isNorm_replicate_one_append (a : ℕ) {xs : List ℕ} (hxs : IsNorm xs) :
    IsNorm (List.replicate a 1 ++ xs) := by
  induction a with
  | zero => exact hxs
  | succ k ih => exact isNorm_cons ih (Or.inr (by omega))

theorem isNorm_tail {x : ℕ} {xs : List ℕ} (h : IsNorm (x :: xs)) : IsNorm xs := by
  cases xs with
  | nil => trivial
  | cons y ys => simpa [IsNorm] using h

theorem isNorm_of_replicate_one_append (k : ℕ) {xs : List ℕ} (h : IsNorm (List.replicate k 1 ++ xs)) :
    IsNorm xs := by
  induction k with
  | zero => exact h
  | succ j ih => exact ih (isNorm_tail (by simpa [List.replicate_succ] using h))

theorem encRuns_normR (R : List ℕ) : encRuns (normR R) = encRuns R := by
  induction R with
  | nil => rfl
  | cons x xs ih =>
    simp only [normR]
    cases h : normR xs with
    | nil =>
      rw [h] at ih
      cases x with
      | zero =>
        simp only [↓reduceIte, encRuns, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, ← ih,
          BusyBeaver.zero_cons_default]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, encRuns, ← ih]
    | cons y ys =>
      rw [h] at ih
      simp only [encRuns, ← ih]

theorem spanR_normR_le (R : List ℕ) : spanR (normR R) ≤ spanR R := by
  induction R with
  | nil => simp [normR, spanR]
  | cons x xs ih =>
    simp only [normR]
    cases h : normR xs with
    | nil =>
      cases x with
      | zero => simp [spanR]
      | succ k => simp [spanR]
    | cons y ys =>
      rw [h] at ih
      simp only [spanR] at ih ⊢
      omega

/-- Count of `2`s in a 1-run list (strong induction measure for `eval_ar0B` / `eval_arK`). -/
def cnt2R : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x = 2 then 1 else 0) + cnt2R xs

theorem cnt2R_replicate_one_append (a : ℕ) (xs : List ℕ) :
    cnt2R (List.replicate a 1 ++ xs) = cnt2R xs := by
  induction a with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, cnt2R, ih]

theorem cnt2R_normR (R : List ℕ) : cnt2R (normR R) = cnt2R R := by
  induction R with
  | nil => rfl
  | cons x xs ih =>
    simp only [normR]
    cases h : normR xs with
    | nil =>
      rw [h] at ih
      cases x with
      | zero => simp [cnt2R] at ih ⊢; exact ih
      | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte, cnt2R] at ih ⊢; omega
    | cons y ys =>
      rw [h] at ih
      simp only [cnt2R] at ih ⊢; omega

/-- Exact block-potential `phiR`: `(0, 2) ↦ 6`, `(a+1, 2) ↦ 10`, `(a, 3q+2 [q≥1]) ↦ 4`, else `0`. -/
def phiAux : Bool → List ℕ → ℕ
  | _, [] => 0
  | _, 1 :: xs => phiAux true xs
  | h1, x :: xs =>
    (if x = 2 then (if h1 then 10 else 6)
     else if 5 ≤ x ∧ x % 3 = 2 then 4
     else 0) + phiAux false xs

def phiR (R : List ℕ) : ℕ := phiAux false R

theorem phiAux_replicate_one (a : ℕ) (h1 : Bool) (xs : List ℕ) :
    phiAux h1 (List.replicate (a + 1) 1 ++ xs) = phiAux true xs := by
  induction a generalizing h1 with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, phiAux]
    exact ih true

theorem phiAux_true_le (xs : List ℕ) : phiAux true xs ≤ phiR xs + 4 := by
  cases xs with
  | nil => simp [phiR, phiAux]
  | cons x xs =>
    cases x with
    | zero => simp [phiR, phiAux]
    | succ x' =>
      cases x' with
      | zero => simp [phiR, phiAux]
      | succ x'' =>
        cases x'' with
        | zero => simp [phiR, phiAux]; omega
        | succ _ => simp [phiR, phiAux]

theorem phiAux_false_le_true (xs : List ℕ) : phiR xs ≤ phiAux true xs := by
  cases xs with
  | nil => simp [phiR, phiAux]
  | cons x xs =>
    cases x with
    | zero => simp [phiR, phiAux]
    | succ x' =>
      cases x' with
      | zero => simp [phiR, phiAux]
      | succ x'' =>
        cases x'' with
        | zero => simp [phiR, phiAux]
        | succ _ => simp [phiR, phiAux]

theorem phiAux_true_eq_of_head_ne_two {xs : List ℕ} (h : xs.head? ≠ some 2) :
    phiAux true xs = phiR xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | zero => rfl
    | succ x' =>
      cases x' with
      | zero => rfl
      | succ x'' =>
        cases x'' with
        | zero => exact absurd rfl h
        | succ _ => rfl

theorem head_eq_two_or_ne (xs : List ℕ) : (∃ xt, xs = 2 :: xt) ∨ xs.head? ≠ some 2 := by
  cases xs with
  | nil => exact Or.inr (by simp)
  | cons x xt =>
    cases x with
    | zero => exact Or.inr (by simp)
    | succ x' =>
      cases x' with
      | zero => exact Or.inr (by simp)
      | succ x'' =>
        cases x'' with
        | zero => exact Or.inl ⟨xt, rfl⟩
        | succ _ => exact Or.inr (by simp)

theorem phiAux_normR (h1 : Bool) (R : List ℕ) : phiAux h1 (normR R) = phiAux h1 R := by
  induction R generalizing h1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [normR]
    cases h : normR xs with
    | nil =>
      have h0 := ih false
      have h1' := ih true
      rw [h] at h0 h1'
      cases x with
      | zero => simp [phiAux] at h0 ⊢; omega
      | succ x' =>
        cases x' with
        | zero =>
          change phiAux h1 [1] = phiAux h1 (1 :: xs)
          simpa [phiAux] using h1'
        | succ x'' =>
          simp [phiAux] at h0 ⊢; omega
    | cons y ys =>
      cases x with
      | zero =>
        have h0 := ih false; rw [h] at h0
        simp [phiAux]; exact h0
      | succ x' =>
        cases x' with
        | zero =>
          have h1' := ih true; rw [h] at h1'
          change phiAux h1 (1 :: y :: ys) = phiAux h1 (1 :: xs)
          simpa [phiAux] using h1'
        | succ x'' =>
          have h0 := ih false; rw [h] at h0
          simp [phiAux]; exact h0

theorem phiR_normR (R : List ℕ) : phiR (normR R) = phiR R := phiAux_normR false R

theorem phiAux_le_two_span (h1 : Bool) (R : List ℕ) :
    phiAux h1 R ≤ 2 * spanR R + (if h1 then 4 else 0) := by
  induction R generalizing h1 with
  | nil => simp [phiAux, spanR]
  | cons x xs ih =>
    cases x with
    | zero =>
      have h := ih false
      simp [phiAux, spanR] at h ⊢; split_ifs <;> omega
    | succ x' =>
      cases x' with
      | zero =>
        have h := ih true
        change phiAux h1 (1 :: xs) ≤ 2 * spanR (1 :: xs) + (if h1 then 4 else 0)
        simp only [phiAux, spanR] at h ⊢; cases h1 <;> simp at h ⊢ <;> omega
      | succ x'' =>
        have h := ih false
        cases x'' with
        | zero =>
          simp [phiAux, spanR] at h ⊢; cases h1 <;> simp at h ⊢ <;> omega
        | succ _ =>
          simp [phiAux, spanR] at h ⊢; cases h1 <;> simp at h ⊢ <;> split_ifs <;> omega

theorem phiR_le_two_span (R : List ℕ) : phiR R ≤ 2 * spanR R := by
  simpa [phiR] using phiAux_le_two_span false R

/-- Add `d` to the leading run of `R` (producing `(result, r_added_step)`). -/
def addHead1 : List ℕ → List ℕ × ℕ
  | [] => ([1], 1)
  | x :: xs => ((x + 1) :: xs, 0)

theorem encRuns_addHead1 (Y : List ℕ) :
    encRuns (addHead1 Y).1 = (1 : Fin 2) >> encRuns Y := by
  cases Y with
  | nil =>
    simp [addHead1, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list,
      BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
      BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
  | cons x xs =>
    simp only [addHead1, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
      BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons]

theorem isNorm_addHead1 {Y : List ℕ} (hY : IsNorm Y) : IsNorm (addHead1 Y).1 := by
  cases Y with
  | nil => trivial
  | cons x xs =>
    cases xs with
    | nil => trivial
    | cons z zs => simpa [addHead1, IsNorm] using hY

theorem spanR_addHead1 (Y : List ℕ) : spanR (addHead1 Y).1 = spanR Y + 1 + (addHead1 Y).2 := by
  cases Y with
  | nil => rfl
  | cons x xs => simp [addHead1, spanR]; omega

theorem cnt2R_addHead1 (Y : List ℕ) : cnt2R (addHead1 Y).1 ≤ cnt2R Y + 1 := by
  cases Y with
  | nil => simp [addHead1, cnt2R]
  | cons x xs => simp [addHead1, cnt2R]; split_ifs <;> omega

theorem phiR_addHead1 (Y : List ℕ) :
    (addHead1 Y).2 + phiR (addHead1 Y).1 ≤ phiR Y + 6 := by
  cases Y with
  | nil => simp [addHead1, phiR, phiAux]
  | cons x xs =>
    cases x with
    | zero =>
      have h := phiAux_true_le xs
      change 0 + phiAux false (1 :: xs) ≤ phiAux false (0 :: xs) + 6
      simp [phiR, phiAux] at h ⊢; omega
    | succ x' =>
      cases x' with
      | zero =>
        have h := phiAux_false_le_true xs
        change 0 + phiAux false (2 :: xs) ≤ phiAux false (1 :: xs) + 6
        simp [phiR, phiAux] at h ⊢; omega
      | succ x'' =>
        cases x'' with
        | zero =>
          change 0 + phiAux false (3 :: xs) ≤ phiAux false (2 :: xs) + 6
          simp [phiR, phiAux]; omega
        | succ _ => simp [addHead1, phiR, phiAux]; split_ifs <;> omega

/-- Splitting a 1-run list into leading `1`s and the first non-`1` element (if any). -/
def splitLead1 : List ℕ → ℕ × List ℕ
  | 1 :: xs => let p := splitLead1 xs; (p.1 + 1, p.2)
  | xs => (0, xs)

theorem splitLead1_spec (R : List ℕ) :
    R = List.replicate (splitLead1 R).1 1 ++ (splitLead1 R).2 ∧
    (splitLead1 R).2.head? ≠ some 1 := by
  induction R with
  | nil => simp [splitLead1]
  | cons x xs ih =>
    cases x with
    | zero => simp [splitLead1]
    | succ x' =>
      cases x' with
      | zero =>
        obtain ⟨heq, hne⟩ := ih
        refine ⟨?_, hne⟩
        simpa [splitLead1, List.replicate_succ] using congrArg (1 :: ·) heq
      | succ x'' => simp [splitLead1]

/-! ### 4. 5-Mode Configurations & Primitive TM Step Lemmas -/

def cfgAR (l r : zB) : Cfg (Fin 2) (Fin 6) := ⟨some 0, ⟨0, (0 : Fin 2) >> l, r⟩⟩
def cfgBL (l r : zB) : Cfg (Fin 2) (Fin 6) := ⟨some 1, ⟨0, l, r⟩⟩
def cfgCL (l r : zB) : Cfg (Fin 2) (Fin 6) := ⟨some 2, ⟨l.head, l.tail, r⟩⟩
def cfgDL (l r : zB) : Cfg (Fin 2) (Fin 6) := ⟨some 3, ⟨l.head, l.tail, r⟩⟩
def cfgFL (l r : zB) : Cfg (Fin 2) (Fin 6) := ⟨some 5, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩
def cfgHalt (l r : zB) : Cfg (Fin 2) (Fin 6) := ⟨some 5, ⟨1, l, r⟩⟩

theorem halt_isNone (l r : zB) : (step src_tm (cfgHalt l r)).isNone := rfl

local macro "go_refl" : tactic =>
  `(tactic| (
    try simp only [cfgAR, cfgBL, cfgCL, cfgDL, cfgFL, cfgHalt,
      BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
      BusyBeaver.default_head, BusyBeaver.default_tail,
      ListBlank.head_cons, ListBlank.tail_cons]
    exact ReachesStar.refl _ _))

local macro "go_step" : tactic =>
  `(tactic| (
    refine ReachesStar.head (by
      try simp only [cfgAR, cfgBL, cfgCL, cfgDL, cfgFL, cfgHalt, init, Tape.mk₁, Tape.mk₂, Tape.mk',
        List.cons_append, List.nil_append, List.append_nil,
        BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
        BusyBeaver.default_head, BusyBeaver.default_tail,
        ListBlank.mk_nil, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
      rfl) ?_
    try simp only [Tape.write, Tape.move,
      BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
      BusyBeaver.default_head, BusyBeaver.default_tail,
      ListBlank.head_cons, ListBlank.tail_cons]))

local macro "go_star" : tactic =>
  `(tactic| repeat (first | go_refl | go_step))

local macro "go_plus" : tactic =>
  `(tactic| (
    refine stepPlus_stepStar_stepPlus (step_stepPlus _ _ _ (by
      try simp only [cfgAR, cfgBL, cfgCL, cfgDL, cfgFL, cfgHalt, init, Tape.mk₁, Tape.mk₂, Tape.mk',
        List.cons_append, List.nil_append, List.append_nil,
        BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
        BusyBeaver.default_head, BusyBeaver.default_tail,
        ListBlank.mk_nil, ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]
      rfl)) ?_
    dsimp only [Option.map]
    try simp only [Tape.write, Tape.move,
      BusyBeaver.listblank_append_nil, BusyBeaver.listblank_append_cons, BusyBeaver.zero_cons_default,
      BusyBeaver.default_head, BusyBeaver.default_tail,
      ListBlank.head_cons, ListBlank.tail_cons]
    go_star))

-- Primitive 5-mode transitions on opaque half-tapes `l, r : zB`:
theorem st_ar_0 (l r : zB) : (cfgAR l ((0 : Fin 2) >> r)) [src_tm]⊢⁺ cfgBL ((1 : Fin 2) >> (0 : Fin 2) >> l) r := by go_plus
theorem st_ar_1 (l r : zB) : (cfgAR l ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺ cfgAR ((1 : Fin 2) >> (0 : Fin 2) >> l) r := by go_plus
theorem st_ar_2 (l r : zB) : (cfgAR l ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺ cfgBL ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) ((0 : Fin 2) >> r) := by go_plus
theorem st_ar_3 (l r : zB) : (cfgAR l ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) [src_tm]⊢⁺ cfgFL ((1 : Fin 2) >> (0 : Fin 2) >> l) r := by go_plus

theorem st_bl_10 (l r : zB) : (cfgBL ((1 : Fin 2) >> (0 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgBL l ((1 : Fin 2) >> (1 : Fin 2) >> r) := by go_plus
theorem st_bl_cl (l r : zB) : (cfgBL l r) [src_tm]⊢⁺ cfgCL l ((1 : Fin 2) >> r) := by go_plus

theorem st_cl_0 (l r : zB) : (cfgCL ((0 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgDL l ((0 : Fin 2) >> r) := by go_plus
theorem st_cl_2_1 (l r : zB) : (cfgCL ((1 : Fin 2) >> (1 : Fin 2) >> l) ((1 : Fin 2) >> r)) [src_tm]⊢⁺ cfgFL l r := by go_plus

theorem st_fl_10 (l r : zB) : (cfgFL ((1 : Fin 2) >> (0 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgFL l ((1 : Fin 2) >> (0 : Fin 2) >> r) := by go_plus
theorem st_fl_dl (l r : zB) : (cfgFL l r) [src_tm]⊢⁺ cfgDL ((0 : Fin 2) >> l) ((1 : Fin 2) >> (0 : Fin 2) >> r) := by go_plus

theorem st_dl_3_halt (l r : zB) : (cfgDL ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgHalt l ((0 : Fin 2) >> (1 : Fin 2) >> r) := by go_plus
theorem st_dl_2_0 (l r : zB) : (cfgDL ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgFL l ((1 : Fin 2) >> r) := by go_plus
theorem st_dl_2_1 (l r : zB) : (cfgDL ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgDL ((1 : Fin 2) >> l) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) := by go_plus
theorem st_dl_1_0 (l r : zB) : (cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgBL l ((0 : Fin 2) >> (1 : Fin 2) >> r) := by go_plus
theorem st_dl_1_1 (l r : zB) : (cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgAR l ((1 : Fin 2) >> r) := by go_plus
theorem st_dl_0_1 (l r : zB) : (cfgDL ((0 : Fin 2) >> (1 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgDL l ((1 : Fin 2) >> (0 : Fin 2) >> r) := by go_plus
theorem st_dl_000 (l r : zB) : (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) r) [src_tm]⊢⁺ cfgAR l ((1 : Fin 2) >> r) := by go_plus
theorem st_dl_001_0 (l r : zB) : (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) ((0 : Fin 2) >> r)) [src_tm]⊢⁺ cfgAR ((1 : Fin 2) >> (1 : Fin 2) >> l) r := by go_plus
theorem st_dl_001_1 (l r : zB) : (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺ cfgBL ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) ((0 : Fin 2) >> r) := by go_plus

-- Fixed boundary recovery rules on blank left tape `default`:
theorem st_bl_empty (r : zB) :
    (cfgBL default r) [src_tm]⊢⁺ cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) := by
  go_plus

theorem st_fl_empty (r : zB) :
    (cfgFL default r) [src_tm]⊢⁺ cfgAR default ((([1, 0] : List (Fin 2)) ^ 4) +> r) := by
  dsimp [HPow.hPow, List.replicate, List.flatten]
  go_plus

theorem st_ar_2_empty (r : zB) :
    (cfgAR default ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 4) +> r) := by
  dsimp [HPow.hPow, List.replicate, List.flatten]
  go_plus

-- Inductive sweeps across `([1, 0] ^ n)`:
theorem sweep_ar_10 (n : ℕ) (l r : zB) :
    (cfgAR l ((([1, 0] : List (Fin 2)) ^ n) +> r)) [src_tm]⊢*
      cfgAR ((([1, 0] : List (Fin 2)) ^ n) +> l) r := by
  induction n generalizing l with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    have h1 : (cfgAR l ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> r)) [src_tm]⊢⁺
        cfgAR ((1 : Fin 2) >> (0 : Fin 2) >> l) ((([1, 0] : List (Fin 2)) ^ k) +> r) := by
      simpa [BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
        BusyBeaver.listblank_append_cons] using st_ar_1 l ((([1, 0] : List (Fin 2)) ^ k) +> r)
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> l)
    have hl : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> l)) =
        ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> l) := by
      rw [show k + 1 = k + 1 from rfl, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) k 1,
          BusyBeaver.listblank_append_right_assoc]; rfl
    rw [hl] at h2
    exact h1.to_star.trans h2

theorem sweep_bl_10 (n : ℕ) (l r : zB) :
    (cfgBL ((([1, 0] : List (Fin 2)) ^ n) +> l) r) [src_tm]⊢*
      cfgBL l ((([1] : List (Fin 2)) ^ (2 * n)) +> r) := by
  induction n generalizing r with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    have h1 : (cfgBL ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> l) r) [src_tm]⊢⁺
        cfgBL ((([1, 0] : List (Fin 2)) ^ k) +> l) ((1 : Fin 2) >> (1 : Fin 2) >> r) := by
      simpa [BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
        BusyBeaver.listblank_append_cons] using st_bl_10 ((([1, 0] : List (Fin 2)) ^ k) +> l) r
    have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> r)
    have hr : ((([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> r)) =
        ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +> r) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) (2 * k) 2,
          BusyBeaver.listblank_append_right_assoc]; rfl
    rw [hr] at h2
    exact h1.to_star.trans h2

theorem sweep_fl_10 (n : ℕ) (l r : zB) :
    (cfgFL ((([1, 0] : List (Fin 2)) ^ n) +> l) r) [src_tm]⊢*
      cfgFL l ((([1, 0] : List (Fin 2)) ^ n) +> r) := by
  induction n generalizing r with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    have h1 : (cfgFL ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> l) r) [src_tm]⊢⁺
        cfgFL ((([1, 0] : List (Fin 2)) ^ k) +> l) ((1 : Fin 2) >> (0 : Fin 2) >> r) := by
      simpa [BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
        BusyBeaver.listblank_append_cons] using st_fl_10 ((([1, 0] : List (Fin 2)) ^ k) +> l) r
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> r)
    have hr : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> r)) =
        ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> r) := by
      rw [BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) k 1, BusyBeaver.listblank_append_right_assoc]; rfl
    rw [hr] at h2
    exact h1.to_star.trans h2

theorem sweep_dl0_10 (n : ℕ) (l r : zB) :
    (cfgDL ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ n) +> l)) r) [src_tm]⊢*
      cfgDL ((0 : Fin 2) >> l) ((([1, 0] : List (Fin 2)) ^ n) +> r) := by
  induction n generalizing r with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    have h1 : (cfgDL ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> l)) r) [src_tm]⊢⁺
        cfgDL ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> l)) ((1 : Fin 2) >> (0 : Fin 2) >> r) := by
      simpa [BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
        BusyBeaver.listblank_append_cons] using st_dl_0_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> l)) r
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> r)
    have hr : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> r)) =
        ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> r) := by
      rw [BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) k 1, BusyBeaver.listblank_append_right_assoc]; rfl
    rw [hr] at h2
    exact h1.to_star.trans h2

-- Contracted hub Collatz rules (`c + 3 → c` triple drain, `c = 0` doubling pump):
theorem hub_c3_step (a c : ℕ) (r : zB) :
    (cfgAR default ((([1, 0] : List (Fin 2)) ^ a) +> ((([1] : List (Fin 2)) ^ (c + 3)) +> r))) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ (a + 5)) +> ((([1] : List (Fin 2)) ^ c) +> r)) := by
  have h1 := sweep_ar_10 a default ((([1] : List (Fin 2)) ^ (c + 3)) +> r)
  have hsplit : ((([1] : List (Fin 2)) ^ (c + 3)) +> r) =
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ c) +> r)) := by
    rw [show c + 3 = 3 + c by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 c,
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hsplit] at h1
  have h2 := st_ar_3 ((([1, 0] : List (Fin 2)) ^ a) +> default) ((([1] : List (Fin 2)) ^ c) +> r)
  have hl : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> default)) =
      ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> default) := by
    rw [show a + 1 = 1 + a by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 1 a,
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hl] at h2
  have h3 := sweep_fl_10 (a + 1) default ((([1] : List (Fin 2)) ^ c) +> r)
  have h4 := st_fl_empty ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ c) +> r))
  have hr : ((([1, 0] : List (Fin 2)) ^ 4) +> ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ c) +> r))) =
      ((([1, 0] : List (Fin 2)) ^ (a + 5)) +> ((([1] : List (Fin 2)) ^ c) +> r)) := by
    rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add, show 4 + (a + 1) = a + 5 by omega]
  rw [hr] at h4
  exact h1.trans_plus (h2.trans_star (h3.trans h4.to_star))

theorem hub_c3_iter (q a rem : ℕ) (r : zB) :
    (cfgAR default ((([1, 0] : List (Fin 2)) ^ a) +> ((([1] : List (Fin 2)) ^ (3 * q + rem)) +> r))) [src_tm]⊢*
      cfgAR default ((([1, 0] : List (Fin 2)) ^ (a + 5 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> r)) := by
  induction q generalizing a with
  | zero => simp [ReachesStar.refl]
  | succ q ih =>
    have h1 := hub_c3_step a (3 * q + rem) r
    rw [show 3 * (q + 1) + rem = (3 * q + rem) + 3 by omega]
    have h2 := ih (a + 5)
    rw [show a + 5 + 5 * q = a + 5 * (q + 1) by omega] at h2
    exact h1.to_star.trans h2

theorem hub_c0_step (a : ℕ) (r : zB) :
    (cfgAR default ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> r))) [src_tm]⊢⁺
      cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a + 3)) +> r)) := by
  have h1 := sweep_ar_10 a default ((0 : Fin 2) >> r)
  have h2 := st_ar_0 ((([1, 0] : List (Fin 2)) ^ a) +> default) r
  have hl : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> default)) =
      ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> default) := by
    rw [show a + 1 = 1 + a by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 1 a,
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hl] at h2
  have h3 := sweep_bl_10 (a + 1) default r
  have h4 := st_bl_empty ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> r)
  have hr : ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> r)) =
      ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a + 3)) +> r)) := by
    rw [show 2 * a + 3 = 1 + 2 * (a + 1) by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 1 (2 * (a + 1)),
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hr] at h4
  exact h1.trans_plus (h2.trans_star (h3.trans h4.to_star))

theorem hub_bl_exit (M : ℕ) (r : zB) :
    (cfgBL ((([1, 0] : List (Fin 2)) ^ M) +> default) r) [src_tm]⊢⁺
      cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 1)) +> r)) := by
  have h1 := sweep_bl_10 M default r
  have h2 := st_bl_empty ((([1] : List (Fin 2)) ^ (2 * M)) +> r)
  have hr : ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M)) +> r)) =
      ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 1)) +> r)) := by
    rw [show 2 * M + 1 = 1 + 2 * M by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 1 (2 * M),
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hr] at h2
  exact h1.trans_plus h2

theorem hub_fl_exit (M : ℕ) (r : zB) :
    (cfgFL ((([1, 0] : List (Fin 2)) ^ M) +> default) r) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + 4)) +> r) := by
  have h1 := sweep_fl_10 M default r
  have h2 := st_fl_empty ((([1, 0] : List (Fin 2)) ^ M) +> r)
  have hr : ((([1, 0] : List (Fin 2)) ^ 4) +> ((([1, 0] : List (Fin 2)) ^ M) +> r)) =
      ((([1, 0] : List (Fin 2)) ^ (M + 4)) +> r) := by
    rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add, show 4 + M = M + 4 by omega]
  rw [hr] at h2
  exact h1.trans_plus h2

theorem hub_dl0_exit (M : ℕ) (r : zB) :
    (cfgDL ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (M + 1)) +> default)) r) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + 4)) +> r) := by
  have h1 := sweep_dl0_10 (M + 1) default r
  have h2 : (cfgDL ((0 : Fin 2) >> default) ((([1, 0] : List (Fin 2)) ^ (M + 1)) +> r)) [src_tm]⊢⁺
      cfgAR default ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ M) +> r)) := by
    have h0 : ((0 : Fin 2) >> (default : zB)) = ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default) := by
      simp [BusyBeaver.zero_cons_default]
    rw [h0]
    simpa [BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
      BusyBeaver.listblank_append_cons] using
      st_dl_000 default ((([1, 0] : List (Fin 2)) ^ (M + 1)) +> r)
  have h3 := st_ar_2_empty ((([1, 0] : List (Fin 2)) ^ M) +> r)
  have hr : ((([1, 0] : List (Fin 2)) ^ 4) +> ((([1, 0] : List (Fin 2)) ^ M) +> r)) =
      ((([1, 0] : List (Fin 2)) ^ (M + 4)) +> r) := by
    rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add, show 4 + M = M + 4 by omega]
  rw [hr] at h3
  exact h1.trans_plus (h2.trans h3)

/-! ### 5. Opaque-`B` Mutual Evaluation (`eval_ar0B` & `eval_arK`) -/

/-- Input class of `R` for `eval_ar0B`. -/
inductive Cls where
  | any
  | ge2
  | c112
  deriving DecidableEq

/-- Structural precondition for `eval_ar0B` in class `cls`. -/
def ClsOK (cls : Cls) (R : List ℕ) : Prop :=
  IsNorm R ∧ R ≠ [] ∧ R ≠ [1] ∧
  match cls with
  | .any => True
  | .ge2 => ∃ t, R = 1 :: 1 :: t
  | .c112 => ∃ t, R = 1 :: 1 :: 2 :: t

/-- Exit kinds of `eval_ar0B` on opaque left stack `B`. -/
inductive Exit0 where
  | ar2
  | ar1
  | bl
  | fl1
  | fl2
  | dl00_1
  | dl00_1_2
  | dl00_0
  | dl0
  | dl
  | dl_ge3
  | dl_ge7
  deriving DecidableEq

/-- Exit kinds of `eval_arK` (`k ≥ 2`) on opaque left stack `B`. -/
inductive ExitK where
  | dl00_1
  | fl
  | dl1
  | dl2
  | ar1
  deriving DecidableEq

def exit0Cfg (B : zB) (e : Exit0) (X : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  match e with
  | .ar2 => cfgAR B (encRuns (2 :: X))
  | .ar1 => cfgAR B (encRuns (1 :: X))
  | .bl => cfgBL B (encRuns (0 :: X))
  | .fl1 => cfgFL B (encRuns X)
  | .fl2 => cfgFL B (encRuns X)
  | .dl00_1 => cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (1 :: X))
  | .dl00_1_2 => cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (1 :: X))
  | .dl00_0 => cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (0 :: X))
  | .dl0 => cfgDL ((0 : Fin 2) >> B) (encRuns (0 :: X))
  | .dl => cfgDL B (encRuns (0 :: X))
  | .dl_ge3 => cfgDL B (encRuns (0 :: X))
  | .dl_ge7 => cfgDL B (encRuns (0 :: X))

def Exit0OK (e : Exit0) (X : List ℕ) : Prop :=
  IsNorm X ∧
  match e with
  | .ar2 => True
  | .ar1 => X ≠ []
  | .bl => True
  | .fl1 => X.head? ≠ some 2
  | .fl2 => True
  | .dl00_1 => X.head? ≠ some 2
  | .dl00_1_2 => True
  | .dl00_0 => X ≠ []
  | .dl0 => X ≠ []
  | .dl => ∃ t, X = 1 :: t
  | .dl_ge3 => ∃ c t, X = (c + 3) :: t
  | .dl_ge7 => ∃ c t, X = (c + 7) :: t

def exitKCfg (B : zB) (e : ExitK) (Y : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  match e with
  | .dl00_1 => cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (1 :: Y))
  | .fl => cfgFL B (encRuns Y)
  | .dl1 => cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (1 :: Y))
  | .dl2 => cfgDL ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns Y)
  | .ar1 => cfgAR ((1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns Y)

def ExitKOK (e : ExitK) (Y : List ℕ) : Prop :=
  IsNorm Y ∧
  match e with
  | .dl00_1 => True
  | .fl => Y.head? ≠ some 2
  | .dl1 => True
  | .dl2 => True
  | .ar1 => Y ≠ []

/-- Verified `cnt2R` delta table `d0` for mutual termination. -/
def d0 : Exit0 → ℤ
  | .ar2 => 0 | .ar1 => 0 | .bl => 1 | .fl1 => 0 | .fl2 => 0
  | .dl00_1 => 1 | .dl00_1_2 => 0 | .dl00_0 => -1 | .dl0 => 0
  | .dl => 0 | .dl_ge3 => 0 | .dl_ge7 => 0

def d2 : ExitK → ℤ
  | .dl00_1 => 1 | .fl => 1 | .dl1 => 1 | .dl2 => 1 | .ar1 => 1

theorem d2_eq_one (e : ExitK) : d2 e = 1 := by cases e <;> rfl

/-- Verified integer amortized potential table `b0` (`w0=0, w2_0=6, w2_1=10, wm2=4`). -/
def b0 : Cls → Exit0 → ℤ
  | .any, .ar2 => -4 | .any, .ar1 => 0 | .any, .bl => 2 | .any, .fl1 => -4 | .any, .fl2 => 1
  | .any, .dl00_1 => 6 | .any, .dl00_1_2 => 2 | .any, .dl00_0 => -14 | .any, .dl0 => -4
  | .any, .dl => -4 | .any, .dl_ge3 => 4 | .any, .dl_ge7 => 6
  | .ge2, .ar2 => -4 | .ge2, .ar1 => 0 | .ge2, .bl => 2 | .ge2, .fl1 => -4 | .ge2, .fl2 => 1
  | .ge2, .dl00_1 => 6 | .ge2, .dl00_1_2 => 2 | .ge2, .dl00_0 => -14 | .ge2, .dl0 => -4
  | .ge2, .dl => -4 | .ge2, .dl_ge3 => 0 | .ge2, .dl_ge7 => 6
  | .c112, .ar2 => -8 | .c112, .ar1 => -4 | .c112, .bl => -4 | .c112, .fl1 => -4 | .c112, .fl2 => -3
  | .c112, .dl00_1 => 2 | .c112, .dl00_1_2 => -2 | .c112, .dl00_0 => -18 | .c112, .dl0 => -8
  | .c112, .dl => -8 | .c112, .dl_ge3 => -4 | .c112, .dl_ge7 => 2

def b2 : ExitK → ℤ
  | .dl00_1 => 16 | .fl => 10 | .dl1 => 10 | .dl2 => 10 | .ar1 => 12

/-- Exact `E`-conservation span offset tables `s0` and `s2`. -/
def s0 : Exit0 → ℤ
  | .ar2 => 2 | .ar1 => 1 | .bl => -1 | .fl1 => 0 | .fl2 => 0
  | .dl00_1 => 1 | .dl00_1_2 => 1 | .dl00_0 => 0 | .dl0 => -1
  | .dl => -2 | .dl_ge3 => -2 | .dl_ge7 => -2

def s2 : ExitK → ℤ
  | .dl00_1 => 1 | .fl => 0 | .dl1 => 1 | .dl2 => 0 | .ar1 => 1

/-- Postcondition of `eval_ar0B` (either halts or reaches an exit with exact bounds). -/
def Res0 (B : zB) (cls : Cls) (R : List ℕ) (startCfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ c', (startCfg [src_tm]⊢⁺ c') ∧ (step src_tm c').isNone) ∨
  ∃ (e : Exit0) (X : List ℕ) (ra : ℕ),
    (startCfg [src_tm]⊢⁺ exit0Cfg B e X) ∧
    Exit0OK e X ∧
    ((cnt2R X : ℤ) ≤ cnt2R R + d0 e) ∧
    ((ra : ℤ) + phiR X ≤ phiR R + b0 cls e) ∧
    ((spanR X : ℤ) + s0 e ≤ spanR R + ra)

/-- Postcondition of `eval_arK` (`k ≥ 2`). -/
def ResK (B : zB) (k : ℕ) (R : List ℕ) (startCfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ c', (startCfg [src_tm]⊢⁺ c') ∧ (step src_tm c').isNone) ∨
  ∃ (e : ExitK) (Y : List ℕ) (ra : ℕ),
    (startCfg [src_tm]⊢⁺ exitKCfg B e Y) ∧
    ExitKOK e Y ∧
    ((cnt2R Y : ℤ) ≤ cnt2R R + d2 e) ∧
    ((ra : ℤ) + phiR Y ≤ phiR R + b2 e) ∧
    ((spanR Y : ℤ) + s2 e ≤ spanR R + k + ra)

theorem res0_prepend {B : zB} {cls : Cls} {R : List ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (hs : (c₁) [src_tm]⊢* c₂) (h : Res0 B cls R c₂) : Res0 B cls R c₁ := by
  rcases h with ⟨ch, hp, hn⟩ | ⟨e, X, ra, hp, hok, hd, hb, hsp⟩
  · exact Or.inl ⟨ch, hs.trans_plus hp, hn⟩
  · exact Or.inr ⟨e, X, ra, hs.trans_plus hp, hok, hd, hb, hsp⟩

theorem resK_prepend {B : zB} {k : ℕ} {R : List ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (hs : (c₁) [src_tm]⊢* c₂) (h : ResK B k R c₂) : ResK B k R c₁ := by
  rcases h with ⟨ch, hp, hn⟩ | ⟨e, Y, ra, hp, hok, hd, hb, hsp⟩
  · exact Or.inl ⟨ch, hs.trans_plus hp, hn⟩
  · exact Or.inr ⟨e, Y, ra, hs.trans_plus hp, hok, hd, hb, hsp⟩

-- Compound micro-step lemmas for `eval_ar0B` and `eval_arK`:

theorem step_ar_1_2_enter (a : ℕ) (B r : zB) :
    (cfgAR B ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r))) [src_tm]⊢⁺
      cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> B)) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) := by
  have h1 := sweep_ar_10 (a + 1) B ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
  have h2 := st_ar_2 ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> B) r
  have h3 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> B)) ((0 : Fin 2) >> r)
  have h4 := st_cl_0 ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> B)) ((1 : Fin 2) >> (0 : Fin 2) >> r)
  have hl : ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> B) =
      ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> B)) := rfl
  rw [hl] at h4
  have h5 := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> B)) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
  exact h1.trans_plus (h2.trans (h3.trans (h4.trans h5)))

theorem step_ar0B_case2 (a c : ℕ) (B r : zB) :
    (cfgAR ((0 : Fin 2) >> B) ((([1, 0] : List (Fin 2)) ^ a) +> ((([1] : List (Fin 2)) ^ (c + 3)) +> ((0 : Fin 2) >> r)))) [src_tm]⊢⁺
      cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B)
        ((([1, 0] : List (Fin 2)) ^ (a + 2)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r))) := by
  have h1 := sweep_ar_10 a ((0 : Fin 2) >> B) ((([1] : List (Fin 2)) ^ (c + 3)) +> ((0 : Fin 2) >> r))
  have hsp : ((([1] : List (Fin 2)) ^ (c + 3)) +> ((0 : Fin 2) >> r)) =
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r))) := by
    rw [show c + 3 = 3 + c by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 c,
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hsp] at h1
  have h2 := st_ar_3 ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r))
  have hl : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B))) =
      ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> B)) := rfl
  rw [hl] at h2
  have h3 := sweep_fl_10 (a + 1) ((0 : Fin 2) >> B) ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r))
  have h4 := st_fl_dl ((0 : Fin 2) >> B) ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r)))
  have hr : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r)))) =
      ((([1, 0] : List (Fin 2)) ^ (a + 2)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r))) := rfl
  rw [hr] at h4
  exact h1.trans_plus (h2.trans (h3.trans_plus h4))

theorem step_ar0B_case3 (B r : zB) :
    (cfgAR ((0 : Fin 2) >> B) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgBL B ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) := by
  go_plus

theorem step_bl_1a0B (a : ℕ) (B r : zB) :
    (cfgBL ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) ((0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgDL B ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a + 1)) +> ((0 : Fin 2) >> r))) := by
  have h1 := sweep_bl_10 a ((0 : Fin 2) >> B) ((0 : Fin 2) >> r)
  have h2 := st_bl_cl ((0 : Fin 2) >> B) ((([1] : List (Fin 2)) ^ (2 * a)) +> ((0 : Fin 2) >> r))
  have h3 := st_cl_0 B ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a)) +> ((0 : Fin 2) >> r)))
  have hr : ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a)) +> ((0 : Fin 2) >> r))) =
      ((([1] : List (Fin 2)) ^ (2 * a + 1)) +> ((0 : Fin 2) >> r)) := by
    rw [show 2 * a + 1 = 1 + 2 * a by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 1 (2 * a),
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hr] at h3
  exact h1.trans_plus (h2.trans h3)

theorem step_fl_1a0B (a : ℕ) (B r : zB) :
    (cfgFL ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) r) [src_tm]⊢⁺
      cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> r)) := by
  have h1 := sweep_fl_10 a ((0 : Fin 2) >> B) r
  have h2 := st_fl_dl ((0 : Fin 2) >> B) ((([1, 0] : List (Fin 2)) ^ a) +> r)
  exact h1.trans_plus h2

theorem step_dl00_1_on_1a0B_0 (B r : zB) :
    (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgAR B ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) := by go_plus

theorem step_dl00_1_on_1a0B_1 (B r : zB) :
    (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgFL B ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) := by go_plus

theorem step_dl00_1_on_1a0B_2 (B r : zB) :
    (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> B)
      ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgBL B ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) := by
  go_plus

theorem step_dl00_1_on_13B (B r : zB) :
    (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 3) +> B)) ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgBL B ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> r)) := by
  dsimp [HPow.hPow, List.replicate, List.flatten]
  go_plus

theorem step_dl00_1_on_1aB_ge3 (m : ℕ) (B r : zB) :
    (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (m + 3)) +> B)) ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgBL ((([1, 0] : List (Fin 2)) ^ m) +> B) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> r)) := by
  have hsp : ((([1, 0] : List (Fin 2)) ^ (m + 3)) +> B) =
      ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1, 0] : List (Fin 2)) ^ m) +> B)) := by
    rw [show m + 3 = 3 + m by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 3 m,
        BusyBeaver.listblank_append_right_assoc]
  rw [hsp]
  exact step_dl00_1_on_13B ((([1, 0] : List (Fin 2)) ^ m) +> B) r

theorem step_dl1_on_1m0B_1 (B r : zB) :
    (cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgDL B ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 3) +> r)) := by
  dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus

theorem step_dl1_on_1m0B_ge2 (m : ℕ) (B r : zB) :
    (cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)))
      ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgDL B ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * m + 3)) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> r)))) := by
  have h1 : (cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)))
      ((1 : Fin 2) >> (0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgBL ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> r)) := by
    have hsp : ((([1, 0] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) =
        ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
    rw [hsp]
    dsimp [HPow.hPow, List.replicate, List.flatten]
    have ha := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) ((1 : Fin 2) >> (0 : Fin 2) >> r)
    have hb := step_ar0B_case3 ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) r
    exact ha.trans hb
  have h2 := step_bl_1a0B (m + 1) B ((([1, 0] : List (Fin 2)) ^ 2) +> r)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h2
  exact h1.trans h2

theorem step_bl_1bkB (b m : ℕ) (B r : zB) :
    (cfgBL ((([1, 0] : List (Fin 2)) ^ b) +> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))) ((0 : Fin 2) >> r)) [src_tm]⊢⁺
      cfgFL ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) ((([1] : List (Fin 2)) ^ (2 * b)) +> ((0 : Fin 2) >> r)) := by
  have h1 := sweep_bl_10 b ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) ((0 : Fin 2) >> r)
  have h2 := st_bl_cl ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) ((([1] : List (Fin 2)) ^ (2 * b)) +> ((0 : Fin 2) >> r))
  have hm : ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) =
      ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B))) := by
    rw [show m + 2 = 2 + m by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 2 m,
        BusyBeaver.listblank_append_right_assoc]; rfl
  rw [hm] at h2
  have h3 := st_cl_2_1 ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) ((([1] : List (Fin 2)) ^ (2 * b)) +> ((0 : Fin 2) >> r))
  exact h1.trans_plus (h2.trans h3)

theorem step_fl_on_mB (m : ℕ) (B r : zB) :
    match m with
    | 0 => (cfgFL ((0 : Fin 2) >> B) r) [src_tm]⊢⁺ cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> r)
    | 1 => (cfgFL ((1 : Fin 2) >> (0 : Fin 2) >> B) r) [src_tm]⊢⁺ cfgFL B ((1 : Fin 2) >> (0 : Fin 2) >> r)
    | 2 => (cfgFL ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) r) [src_tm]⊢⁺
        cfgDL ((1 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
    | 3 => (cfgFL ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) r) [src_tm]⊢⁺
        cfgDL ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
    | m' + 4 => ∃ c', ((cfgFL ((([1] : List (Fin 2)) ^ (m' + 4)) +> ((0 : Fin 2) >> B)) r) [src_tm]⊢⁺ c') ∧ (step src_tm c').isNone := by
  rcases m with _ | _ | _ | _ | m'
  · exact st_fl_dl ((0 : Fin 2) >> B) r
  · exact st_fl_10 B r
  · exact (st_fl_dl ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) r).trans
      (st_dl_0_1 ((1 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> r))
  · exact (st_fl_dl ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) r).trans
      (st_dl_0_1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> r))
  · dsimp only
    have hsp : ((([1] : List (Fin 2)) ^ (m' + 4)) +> ((0 : Fin 2) >> B)) =
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
      rw [show m' + 4 = 4 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 4 m',
          BusyBeaver.listblank_append_right_assoc]; rfl
    rw [hsp]
    refine ⟨cfgHalt ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))
        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r), ?_, halt_isNone _ _⟩
    exact (st_fl_dl _ r).trans ((st_dl_0_1 _ _).trans (st_dl_3_halt _ _))

-- Helper: resolve `fl (m :: B, encRuns X)` into `ResK B (m + 2) R` given bounds on `X`:
theorem resolve_fl_mB {B : zB} {m : ℕ} {R X : List ℕ} (ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (hs : c0 [src_tm]⊢⁺ cfgFL ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) (encRuns X))
    (hX : IsNorm X)
    (hd : (cnt2R X : ℤ) ≤ cnt2R R + 1)
    (hb : (ra : ℤ) + phiAux true X ≤ phiR R + 10)
    (hsp : (spanR X : ℤ) ≤ spanR R + 1 + ra) :
    ResK B (m + 2) R c0 := by
  rcases m with _ | _ | _ | _ | m'
  · refine Or.inr ⟨.dl00_1, X, ra, hs.trans (st_fl_dl _ _), ⟨hX, trivial⟩, ?_, ?_, ?_⟩
    · simp only [d2]; omega
    · have hle := phiAux_false_le_true X
      simp only [phiR, b2] at hle hb ⊢; omega
    · simp only [s2]; omega
  · refine Or.inr ⟨.fl, 1 :: X, ra, ?_, ⟨isNorm_cons hX (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
    · exact hs.trans (st_fl_10 B (encRuns X))
    · simp [cnt2R, d2]; omega
    · simp [phiR, phiAux, b2] at hb ⊢; omega
    · simp [spanR, s2]; omega
  · refine Or.inr ⟨.dl1, 1 :: X, ra, ?_, ⟨isNorm_cons hX (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
    · have hst := step_fl_on_mB 2 B (encRuns X)
      exact hs.trans hst
    · simp [cnt2R, d2]; omega
    · simp [phiR, phiAux, b2] at hb ⊢; omega
    · simp [spanR, s2]; omega
  · refine Or.inr ⟨.dl2, 1 :: 1 :: X, ra, ?_, ⟨isNorm_cons (isNorm_cons hX (Or.inr (by omega))) (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
    · have hst := step_fl_on_mB 3 B (encRuns X)
      exact hs.trans hst
    · simp [cnt2R, d2]; omega
    · simp [phiR, phiAux, b2] at hb ⊢; omega
    · simp [spanR, s2]; omega
  · obtain ⟨ch, hch, hnone⟩ := step_fl_on_mB (m' + 4) B (encRuns X)
    exact Or.inl ⟨ch, hs.trans hch, hnone⟩

-- Helper: resolve `dl ((m + 1) :: B, encRuns X)` (`k = m + 2`) into `ResK B (m + 2) R`:
theorem resolve_dl_predk {B : zB} {m : ℕ} {R X : List ℕ} (ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (hs : c0 [src_tm]⊢⁺ cfgDL ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: X)))
    (hX : IsNorm X)
    (hd : (cnt2R X : ℤ) ≤ cnt2R R + 1)
    (hb : (ra : ℤ) + phiR X ≤ phiR R + 6)
    (hsp : (spanR X : ℤ) ≤ spanR R + 1 + ra) :
    ResK B (m + 2) R c0 := by
  rcases m with _ | _ | m'
  · refine Or.inr ⟨.dl1, X, ra, hs, ⟨hX, trivial⟩, ?_, ?_, ?_⟩
    · simp only [d2]; omega
    · simp only [b2]; omega
    · simp only [s2]; omega
  · refine Or.inr ⟨.dl2, 1 :: X, ra, hs, ⟨isNorm_cons hX (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
    · simp [cnt2R, d2]; omega
    · have hp := phiAux_true_le X
      simp [phiR, phiAux, b2] at hp hb ⊢; omega
    · simp [spanR, s2]; omega
  · have hsp3 : ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) =
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
      rw [show m' + 3 = 3 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 m',
          BusyBeaver.listblank_append_right_assoc]; rfl
    rw [hsp3] at hs
    exact Or.inl ⟨_, hs.trans (st_dl_3_halt _ _), halt_isNone _ _⟩

-- Helper: resolve `dl (0 :: 0 :: 1^a ++ 0 :: B, 1 :: X)` into `Res0 B cls R`:
theorem resolve_dl00_1_on_1a0B {B : zB} {cls : Cls} {a : ℕ} {R X : List ℕ} (ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (hs : c0 [src_tm]⊢⁺ cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B))) (encRuns (1 :: X)))
    (hX : IsNorm X)
    (hd : (cnt2R X : ℤ) ≤ cnt2R R)
    (hb0 : (ra : ℤ) + phiR X ≤ phiR R + b0 cls .ar2)
    (hb_dpx : (ra : ℤ) + phiAux true X ≤ phiR R + b0 cls .dl)
    (hb_bl : (ra : ℤ) + phiAux true X + 6 ≤ phiR R + b0 cls .bl)
    (hb_fl1 : (ra : ℤ) + phiAux true X ≤ phiR R + b0 cls .fl1)
    (hb_ge3 : (ra : ℤ) + phiAux true X + 4 ≤ phiR R + b0 cls .dl_ge3)
    (hsp : (spanR X : ℤ) + 2 * a ≤ spanR R + ra - 2) :
    Res0 B cls R c0 := by
  rcases a with _ | _ | _ | _ | m
  · refine Or.inr ⟨.ar2, X, ra, hs.trans (step_dl00_1_on_1a0B_0 B (encRuns X)), ⟨hX, trivial⟩, ?_, ?_, ?_⟩
    · simp only [d0]; omega
    · exact hb0
    · simp only [s0]; omega
  · refine Or.inr ⟨.fl1, 1 :: 1 :: X, ra, hs.trans (step_dl00_1_on_1a0B_1 B (encRuns X)),
        ⟨isNorm_cons (isNorm_cons hX (Or.inr (by omega))) (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
    · simp [cnt2R, d0]; omega
    · simpa [phiR, phiAux] using hb_fl1
    · simp only [spanR, s0]; omega
  · refine Or.inr ⟨.bl, 2 :: 1 :: 1 :: X, ra, hs.trans (step_dl00_1_on_1a0B_2 B (encRuns X)),
        ⟨isNorm_cons (isNorm_cons (isNorm_cons hX (Or.inr (by omega))) (Or.inr (by omega))) (Or.inr (by omega)), trivial⟩,
        ?_, ?_, ?_⟩
    · simp [cnt2R, d0]; omega
    · simp [phiR, phiAux] at hb_bl ⊢; omega
    · simp only [spanR, s0]; omega
  · have h1 := step_dl00_1_on_13B ((0 : Fin 2) >> B) (encRuns X)
    have h2 := step_bl_1a0B 0 B ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)
    have hr : cfgDL B ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)))) =
        exit0Cfg B .dl (List.replicate 5 1 ++ X) := by
      simp only [exit0Cfg, encRuns, encRuns_replicate_one]
      rfl
    refine Or.inr ⟨.dl, List.replicate 5 1 ++ X, ra, ?_, ⟨isNorm_replicate_one_append 5 hX, ⟨List.replicate 4 1 ++ X, rfl⟩⟩,
        ?_, ?_, ?_⟩
    · rw [← hr]; exact hs.trans (h1.trans h2)
    · simp only [cnt2R_replicate_one_append, d0]; omega
    · have hp : phiR (List.replicate 5 1 ++ X) = phiAux true X := phiAux_replicate_one 4 false X
      rw [hp]; exact hb_dpx
    · simp only [spanR_append, spanR_replicate_one, s0]; omega
  · have h1 := step_dl00_1_on_1aB_ge3 (m + 1) ((0 : Fin 2) >> B) (encRuns X)
    have h2 := step_bl_1a0B (m + 1) B ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)
    have hr : cfgDL B ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m + 1) + 1)) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)))) =
        exit0Cfg B .dl_ge3 ((2 * m + 3) :: (List.replicate 4 1 ++ X)) := by
      simp only [exit0Cfg, encRuns, encRuns_replicate_one, BusyBeaver.pow_zero_list,
        BusyBeaver.listblank_append_nil, show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    refine Or.inr ⟨.dl_ge3, (2 * m + 3) :: (List.replicate 4 1 ++ X), ra, ?_,
        ⟨isNorm_cons (isNorm_replicate_one_append 4 hX) (Or.inr (by omega)), ⟨2 * m, List.replicate 4 1 ++ X, rfl⟩⟩,
        ?_, ?_, ?_⟩
    · rw [← hr]; exact hs.trans (h1.trans h2)
    · simp only [cnt2R, cnt2R_replicate_one_append, d0]; split_ifs <;> omega
    · have hp : phiR ((2 * m + 3) :: (List.replicate 4 1 ++ X)) ≤ 4 + phiAux true X := by
        have h4 := phiAux_replicate_one 3 false X
        simp only [phiR, phiAux] at h4 ⊢
        rw [h4]; split_ifs <;> omega
      omega
    · simp only [spanR, spanR_append, spanR_replicate_one, s0]; omega

-- Helper: resolve `dl (0 :: 0 :: 1^b ++ (m + 2) :: B, 1 :: X)` into `ResK B (m + 2) R` given `ihK` for `< k`:
theorem resolve_dl00_1_on_1bkB {B : zB} {b m : ℕ} {R X : List ℕ} (ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (ihK_lt : ∀ (k' : ℕ) (R' : List ℕ), 2 ≤ k' → k' < m + 2 → IsNorm R' → R' ≠ [] → cnt2R R' ≤ cnt2R R →
      ResK B k' R' (cfgAR ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B)) (encRuns R')))
    (hs : c0 [src_tm]⊢⁺ cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)))) (encRuns (1 :: X)))
    (hX : IsNorm X)
    (hd : (cnt2R X : ℤ) ≤ cnt2R R)
    (hb_dpx : (ra : ℤ) + phiAux true X ≤ phiR R)
    (hsp : (spanR X : ℤ) + 2 * b ≤ spanR R + ra - 2) :
    ResK B (m + 2) R c0 := by
  rcases b with _ | _ | _ | b'
  · -- b = 0: `dl(0::0::(m+2)::B, 1::X) -> bl(0::(m+3)::B, 0::X) -> cl -> dl((m+3)::B, 0::1::X) -> HALT!`
    have h1 : ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) =
        ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
    rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, h1] at hs
    have h2 := st_dl_001_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns X)
    have h3 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) ((0 : Fin 2) >> encRuns X)
    have h4 := st_cl_0 ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns X)
    have h5 : ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) =
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B))) := rfl
    rw [h5] at h4
    exact Or.inl ⟨_, hs.trans (h2.trans (h3.trans (h4.trans (st_dl_3_halt _ _)))), halt_isNone _ _⟩
  · -- b = 1: `dl(0::0::1::(m+2)::B, 1::X) -> ... -> dl((m+2)::B, 1^3::X)` -> `DL2` (m=0) or `HALT` (m>=1)!
    have hstep : (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))))
        ((1 : Fin 2) >> (0 : Fin 2) >> encRuns X)) [src_tm]⊢⁺
        cfgDL ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns X) := by
      have hm1 : ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) =
          ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
      rw [hm1]; go_plus
    cases m with
    | zero =>
      refine Or.inr ⟨.dl2, 1 :: 1 :: 1 :: X, ra, hs.trans hstep,
          ⟨isNorm_replicate_one_append 3 hX, trivial⟩, ?_, ?_, ?_⟩
      · simp [cnt2R, d2]; omega
      · simp [phiR, phiAux, b2] at hb_dpx ⊢; omega
      · simp [spanR, s2]; omega
    | succ m' =>
      have hm3 : ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) =
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
        rw [show m' + 3 = 3 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 m',
            BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hm3] at hstep
      exact Or.inl ⟨_, hs.trans (hstep.trans (st_dl_3_halt _ _)), halt_isNone _ _⟩
  · -- b = 2: `-> ar((m+1)::B, 2::1::1::X)`: m=0 -> AR1(2::1::1::X); m=1 -> AR1(1^4::X); m>=2 -> ihK_lt(m, 1^4::X)!
    have hstep : (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))))
        ((1 : Fin 2) >> (0 : Fin 2) >> encRuns X)) [src_tm]⊢⁺
        cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))
          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns X) := by
      have hm1 : ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) =
          ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
      rw [hm1]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
    rcases m with _ | _ | m'
    · refine Or.inr ⟨.ar1, 2 :: 1 :: 1 :: X, ra, hs.trans hstep,
          ⟨isNorm_cons (isNorm_replicate_one_append 2 hX) (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
      · simp [cnt2R, d2]; omega
      · simp [phiR, phiAux, b2] at hb_dpx ⊢; omega
      · simp [spanR, s2]; omega
    · have h2 : (cfgAR ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B)
          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns X)) [src_tm]⊢⁺
          cfgAR ((1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (List.replicate 4 1 ++ X)) := by
        simp only [encRuns_replicate_one]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
      refine Or.inr ⟨.ar1, List.replicate 4 1 ++ X, ra, hs.trans (hstep.trans h2),
          ⟨isNorm_replicate_one_append 4 hX, by simp⟩, ?_, ?_, ?_⟩
      · simp only [cnt2R_replicate_one_append, d2]; omega
      · have hp := phiAux_replicate_one 3 false X
        simp only [phiR, b2] at hp hb_dpx ⊢; rw [hp]; omega
      · simp only [spanR_append, spanR_replicate_one, s2]; omega
    · have h2 : (cfgAR ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B))
          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns X)) [src_tm]⊢⁺
          cfgAR ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B)) (encRuns (List.replicate 4 1 ++ X)) := by
        have hm3 : ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) =
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B))) := rfl
        rw [hm3]; simp only [encRuns_replicate_one]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
      have hrec := ihK_lt (m' + 2) (List.replicate 4 1 ++ X) (by omega) (by omega)
        (isNorm_replicate_one_append 4 hX) (by simp) (by simp only [cnt2R_replicate_one_append]; omega)
      rcases hrec with hlt | ⟨e, Y, ra2, hp2, hok2, hd2, hb2, hsp2⟩
      · exact Or.inl ⟨hlt.choose, (hs.trans (hstep.trans h2)).trans hlt.choose_spec.1, hlt.choose_spec.2⟩
      · refine Or.inr ⟨e, Y, ra + ra2, (hs.trans (hstep.trans h2)).trans hp2, hok2, ?_, ?_, ?_⟩
        · simp only [cnt2R_replicate_one_append] at hd2; omega
        · have hp4 := phiAux_replicate_one 3 false X
          simp only [phiR] at hp4 hb2 hb_dpx ⊢; rw [hp4] at hb2; push_cast at hb2 ⊢; omega
        · simp only [spanR_append, spanR_replicate_one] at hsp2; push_cast at hsp2 ⊢; omega
  · -- b = b' + 3: `-> bl(1^b' :: (m+2) :: B, 0 :: 1^4 :: X) -> fl(m :: B, (2*b') :: 1^4 :: X)`!
    have h1 := step_dl00_1_on_1aB_ge3 b' ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)) (encRuns X)
    have h2 := step_bl_1bkB b' m B ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)
    let Z := (2 * b') :: (List.replicate 4 1 ++ X)
    have hZ_enc : encRuns Z = ((([1] : List (Fin 2)) ^ (2 * b')) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X))) := by
      simp only [Z, encRuns, encRuns_replicate_one]
    rw [← hZ_enc] at h2
    refine resolve_fl_mB ra (hs.trans (h1.trans h2))
      (isNorm_cons (isNorm_replicate_one_append 4 hX) (Or.inl (by simp))) ?_ ?_ ?_
    · simp only [Z, cnt2R, cnt2R_replicate_one_append]; split_ifs <;> omega
    · have hp4 := phiAux_replicate_one 3 false X
      have hne1 : 2 * b' ≠ 1 := by omega
      have hZ_phi : phiAux true Z ≤ 10 + phiAux true X := by
        cases b' with
        | zero => simp [Z, phiAux, hp4]
        | succ b'' =>
          change phiAux true ((2 * b'' + 2) :: (List.replicate 4 1 ++ X)) ≤ 10 + phiAux true X
          simp [phiAux, hp4]; split_ifs <;> omega
      omega
    · simp only [Z, spanR, spanR_append, spanR_replicate_one]; omega

/-- Base cases of `eval_ar0B` starting after `a` leading `1`s are already on `0 :: B`. -/
theorem eval_ar0B_base (B : zB) (cls : Cls) (a : ℕ) (rest : List ℕ)
    (hcls : ClsOK cls (List.replicate a 1 ++ rest))
    (hnon2 : rest = [] ∨ (∃ r0 r1, rest = 0 :: r0 :: r1) ∨ (∃ c t, rest = (c + 3) :: t) ∨ (a = 0 ∧ ∃ t, rest = 2 :: t)) :
    Res0 B cls (List.replicate a 1 ++ rest)
      (cfgAR ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) (encRuns rest)) := by
  rcases hnon2 with rfl | ⟨r0, r1, rfl⟩ | ⟨c, t, rfl⟩ | ⟨rfl, t, rfl⟩
  · -- Case 1a: R = 1^a (a ≥ 2 since R ≠ [] and R ≠ [1]!) -> DL_ge7 ([2*a + 3]), r_added = 2
    have ha2 : 2 ≤ a := by
      rcases hcls with ⟨_, hne0, hne1, _⟩
      rcases a with _ | _ | a'
      · exact absurd rfl hne0
      · exact absurd rfl hne1
      · omega
    have hnot112 : cls ≠ .c112 := by
      intro hc; subst hc; rcases hcls.2.2.2 with ⟨t, ht⟩
      rw [List.append_nil] at ht
      have hno2 : ∀ (k i : ℕ), (List.replicate k 1)[i]? ≠ some 2 := by
        intro k; induction k with
        | zero => intro i; simp
        | succ k ih => intro i; cases i with | zero => simp | succ j => simpa [List.replicate_succ] using ih j
      exact hno2 a 2 (by rw [ht]; rfl)
    have h2 : (cfgAR ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) default) [src_tm]⊢⁺
        cfgBL ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> B)) default := by
      have h0 : (default : zB) = (0 : Fin 2) >> default := BusyBeaver.zero_cons_default.symm
      conv_lhs => rw [h0]
      exact st_ar_0 ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) default
    have h3 := sweep_bl_10 (a + 1) ((0 : Fin 2) >> B) default
    have h4 := st_bl_cl ((0 : Fin 2) >> B) ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> default)
    have h5 := st_cl_0 B ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> default))
    have hr : cfgDL B ((0 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> default))) =
        exit0Cfg B .dl_ge7 [2 * a + 3] := by
      simp only [exit0Cfg, encRuns, BusyBeaver.zero_cons_default]
      rw [show 2 * a + 3 = 1 + 2 * (a + 1) by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 1 (2 * (a + 1)),
          BusyBeaver.listblank_append_right_assoc]; rfl
    refine Or.inr ⟨.dl_ge7, [2 * a + 3], 2, ?_, ⟨trivial, ⟨2 * a - 4, [], by congr 1; omega⟩⟩, ?_, ?_, ?_⟩
    · rw [← hr]; exact h2.trans (h3.trans_plus (h4.trans h5))
    · simp only [List.append_nil, cnt2R, cnt2R_replicate_one_append, d0]; split_ifs <;> omega
    · have hp : phiR [2 * a + 3] ≤ 4 := by simp only [phiR, phiAux]; split_ifs <;> omega
      cases cls with
      | any | ge2 => simp only [b0]; omega
      | c112 => exact absurd rfl hnot112
    · simp only [List.append_nil, spanR, spanR_replicate_one, s0]; omega
  · -- Case 1b: R = 1^a :: 0 :: r0 :: r1 -> DL_ge7 (if ge2) / DL_ge3 (if any), r_added = 0
    have hnot112 : cls ≠ .c112 := by
      intro hc; subst hc; rcases hcls.2.2.2 with ⟨t, ht⟩
      rcases a with _ | _ | a'
      · simp at ht
      · simp at ht
      · cases a' <;> simp [List.replicate_succ] at ht
    have hr1 : IsNorm r1 := isNorm_tail (isNorm_tail (isNorm_of_replicate_one_append a hcls.1))
    have h2 := st_ar_0 ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) (encRuns (r0 :: r1))
    have h3 := sweep_bl_10 (a + 1) ((0 : Fin 2) >> B) (encRuns (r0 :: r1))
    have h4 := st_bl_cl ((0 : Fin 2) >> B) ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> encRuns (r0 :: r1))
    have h5 := st_cl_0 B ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> encRuns (r0 :: r1)))
    have hr : cfgDL B ((0 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> encRuns (r0 :: r1)))) =
        cfgDL B (encRuns (0 :: (r0 + 2 * a + 3) :: r1)) := by
      simp only [encRuns, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]
      have hpow : ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (a + 1))) +> ((([1] : List (Fin 2)) ^ r0) +> ((0 : Fin 2) >> encRuns r1)))) =
          ((([1] : List (Fin 2)) ^ (r0 + 2 * a + 3)) +> ((0 : Fin 2) >> encRuns r1)) := by
        rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
        have heq : r0 + 2 * a + 3 = 1 + (2 * (a + 1) + r0) := by omega
        rw [heq, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 1 (2 * (a + 1) + r0),
            BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hpow]
    have hreach : (cfgAR ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) (encRuns (0 :: r0 :: r1))) [src_tm]⊢⁺
        cfgDL B (encRuns (0 :: (r0 + 2 * a + 3) :: r1)) := by
      rw [← hr]; exact h2.trans (h3.trans_plus (h4.trans h5))
    have hnormX : IsNorm ((r0 + 2 * a + 3) :: r1) := isNorm_cons hr1 (Or.inr (by omega))
    have hphi : phiR ((r0 + 2 * a + 3) :: r1) ≤ phiR (List.replicate a 1 ++ 0 :: r0 :: r1) + 4 := by
      have hp1 : phiR (List.replicate a 1 ++ 0 :: r0 :: r1) = phiR (0 :: r0 :: r1) := by
        cases a with | zero => rfl | succ k => rw [phiR, phiAux_replicate_one]; rfl
      rw [hp1]
      have hbase : phiR r1 ≤ phiR (0 :: r0 :: r1) := by
        cases r0 with
        | zero => simp [phiR, phiAux]
        | succ r0' =>
          cases r0' with
          | zero =>
            have hle := phiAux_false_le_true r1
            change phiAux false r1 ≤ phiAux false (0 :: 1 :: r1)
            simp [phiR, phiAux] at hle ⊢; omega
          | succ _ => simp [phiR, phiAux]
      have hnew : phiR ((r0 + 2 * a + 3) :: r1) ≤ 4 + phiR r1 := by
        simp only [phiR, phiAux]; split_ifs <;> omega
      omega
    cases cls with
    | any =>
      refine Or.inr ⟨.dl_ge3, (r0 + 2 * a + 3) :: r1, 0, hreach, ⟨hnormX, ⟨r0 + 2 * a, r1, rfl⟩⟩, ?_, ?_, ?_⟩
      · simp only [cnt2R_replicate_one_append, cnt2R, d0]; split_ifs <;> omega
      · simp only [b0]; omega
      · simp only [spanR_append, spanR_replicate_one, spanR, s0]; omega
    | ge2 =>
      have ha2 : 2 ≤ a := by
        rcases hcls.2.2.2 with ⟨t, ht⟩
        rcases a with _ | _ | a'
        · simp at ht
        · simp [List.replicate_succ] at ht
        · omega
      refine Or.inr ⟨.dl_ge7, (r0 + 2 * a + 3) :: r1, 0, hreach, ⟨hnormX, ⟨r0 + 2 * a - 4, r1, by congr 1; omega⟩⟩, ?_, ?_, ?_⟩
      · simp only [cnt2R_replicate_one_append, cnt2R, d0]; split_ifs <;> omega
      · simp only [b0]; omega
      · simp only [spanR_append, spanR_replicate_one, spanR, s0]; omega
    | c112 => exact absurd rfl hnot112
  · -- Case 2: R = 1^a :: (c + 3) :: t -> DL00_1 (normR (1^{a+1} :: c :: t)), r_added = 0
    have hnot112 : cls ≠ .c112 := by
      intro hc; subst hc; rcases hcls.2.2.2 with ⟨u, hu⟩
      rcases a with _ | _ | a'
      · simp at hu
      · simp [List.replicate_succ] at hu
      · cases a' <;> simp [List.replicate_succ] at hu
    let X := normR (List.replicate (a + 1) 1 ++ c :: t)
    have hX_head : X.head? ≠ some 2 := by
      simp only [X, List.replicate_succ, List.cons_append, normR]
      cases normR (List.replicate a 1 ++ c :: t) <;> simp
    have hreach : (cfgAR ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) (encRuns ((c + 3) :: t))) [src_tm]⊢⁺
        exit0Cfg B .dl00_1 X := by
      have hsp : ((([1] : List (Fin 2)) ^ (c + 3)) +> ((0 : Fin 2) >> encRuns t)) =
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))) := by
        rw [show c + 3 = 3 + c by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 c,
            BusyBeaver.listblank_append_right_assoc]; rfl
      have h2 := st_ar_3 ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))
      have hl : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B))) =
          ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> B)) := rfl
      rw [hl] at h2
      have h3 := sweep_fl_10 (a + 1) ((0 : Fin 2) >> B) ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))
      have h4 := st_fl_dl ((0 : Fin 2) >> B) ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t)))
      have hr : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B)
          ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t)))) =
          exit0Cfg B .dl00_1 X := by
        simp only [exit0Cfg, X, encRuns_normR, encRuns, encRuns_replicate_one]; rfl
      rw [← hr]; simp only [encRuns]; rw [hsp]
      exact h2.trans (h3.trans_plus h4)
    have hphi : phiR X ≤ phiR (List.replicate a 1 ++ (c + 3) :: t) + 6 := by
      simp only [X, phiR_normR]
      have hL : phiR (List.replicate (a + 1) 1 ++ c :: t) = phiAux true (c :: t) :=
        phiAux_replicate_one a false (c :: t)
      rw [hL]
      have hR : phiR (List.replicate a 1 ++ (c + 3) :: t) = phiR ((c + 3) :: t) := by
        cases a with
        | zero => rfl
        | succ k => rw [phiR, phiAux_replicate_one]; rfl
      rw [hR]
      cases c with
      | zero => simp [phiR, phiAux]
      | succ c' =>
        cases c' with
        | zero =>
          have h := phiAux_true_le t
          change phiAux true (1 :: t) ≤ phiR (4 :: t) + 6
          simp [phiR, phiAux] at h ⊢; omega
        | succ c'' =>
          cases c'' with
          | zero =>
            change phiAux true (2 :: t) ≤ phiR (5 :: t) + 6
            simp [phiR, phiAux]; omega
          | succ c''' => simp [phiR, phiAux]; split_ifs <;> omega
    refine Or.inr ⟨.dl00_1, X, 0, hreach, ⟨isNorm_normR _, hX_head⟩, ?_, ?_, ?_⟩
    · simp only [X, cnt2R_normR, cnt2R_replicate_one_append, cnt2R, d0]; split_ifs <;> omega
    · cases cls with
      | any | ge2 => simp only [b0]; omega
      | c112 => exact absurd rfl hnot112
    · have hsp_n := spanR_normR_le (List.replicate (a + 1) 1 ++ c :: t)
      simp only [X, spanR_append, spanR_replicate_one, spanR, s0] at hsp_n ⊢; omega
  · -- Case 3: R = 2 :: t (a = 0 -> ANY only!) -> BL (1 :: 1 :: t), r_added = 0
    have hcls_any : cls = .any := by
      cases cls with
      | any => rfl
      | ge2 => rcases hcls.2.2.2 with ⟨u, hu⟩; simp at hu
      | c112 => rcases hcls.2.2.2 with ⟨u, hu⟩; simp at hu
    subst hcls_any
    have ht_norm : IsNorm t := isNorm_tail hcls.1
    refine Or.inr ⟨.bl, 1 :: 1 :: t, 0, ?_, ⟨isNorm_replicate_one_append 2 ht_norm, trivial⟩, ?_, ?_, ?_⟩
    · simpa [exit0Cfg, encRuns, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using step_ar0B_case3 B (encRuns t)
    · simp [cnt2R, d0]; omega
    · have hp := phiAux_true_le t
      simp [phiR, phiAux, b0] at hp ⊢; omega
    · simp only [List.replicate_zero, List.nil_append, spanR, s0]; omega

-- Unified `a'`-resolution loop for Case 4 of `eval_ar0B` (`1^{a'+1} :: 2 :: rest`):
theorem resolve_on_1a0B
    {B : zB} {cls : Cls} {Rorig : List ℕ}
    (ih0 : ∀ (B' : zB) (cls' : Cls) (a0 : ℕ) (Rt : List ℕ),
      ClsOK cls' (List.replicate a0 1 ++ Rt) → cnt2R (List.replicate a0 1 ++ Rt) < cnt2R Rorig →
      Res0 B' cls' (List.replicate a0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ a0) +> ((0 : Fin 2) >> B')) (encRuns Rt)))
    (ihK : ∀ (B' : zB) (k' b0 : ℕ) (Rt : List ℕ),
      2 ≤ k' → IsNorm (List.replicate b0 1 ++ Rt) → (List.replicate b0 1 ++ Rt) ≠ [] →
      cnt2R (List.replicate b0 1 ++ Rt) < cnt2R Rorig →
      ResK B' k' (List.replicate b0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ b0) +> ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B'))) (encRuns Rt)))
    (a : ℕ) :
    ∀ (sc : Cls) (Rsub : List ℕ) (ra0 : ℕ) (off : ℤ) (c0 : Cfg (Fin 2) (Fin 6)),
      ClsOK sc Rsub →
      cnt2R Rsub < cnt2R Rorig →
      ((cls ≠ .c112 ∧ ((sc = .ge2 ∧ off ≤ -10) ∨ (sc = .c112 ∧ off ≤ -6))) ∨
       (cls = .c112 ∧ ((a = 1 ∧ ((sc = .ge2 ∧ off ≤ -10) ∨ (sc = .c112 ∧ off ≤ -6))) ∨
                       (a = 0 ∧ ((sc = .ge2 ∧ off ≤ -14) ∨ (sc = .c112 ∧ off ≤ -10)))))) →
      ((ra0 : ℤ) + phiR Rsub ≤ phiR Rorig + off) →
      ((spanR Rsub : ℤ) + 2 * a ≤ spanR Rorig + ra0 - 1) →
      (c0 [src_tm]⊢⁺ cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B))) (encRuns Rsub)) →
      Res0 B cls Rorig c0 := by
  induction a using Nat.strong_induction_on with
  | _ a ihA =>
    intro sc Rsub ra0 off c0 hsc hlt hoff hphi0 hsp0 hs0
    have hcall := ih0 ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) sc 0 Rsub hsc hlt
    simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hcall
    rcases hcall with ⟨ch, hch, hnone⟩ | ⟨e1, X1, ra1, hp1, hok1, hd1, hb1, hsp1⟩
    · exact Or.inl ⟨ch, hs0.trans hch, hnone⟩
    · have hs1 : c0 [src_tm]⊢⁺ exit0Cfg ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) e1 X1 :=
        hs0.trans hp1
      have hX1_norm : IsNorm X1 := hok1.1
      -- Helper arithmetic: `off + b0 sc e1` upper bound!
      have hphi1 : ((ra0 + ra1 : ℕ) : ℤ) + phiR X1 ≤ phiR Rorig + (off + b0 sc e1) := by
        push_cast; omega
      have hsp1' : (spanR X1 : ℤ) + 2 * a + s0 e1 ≤ spanR Rorig + (ra0 + ra1 : ℕ) - 1 := by
        push_cast; omega
      cases e1 with
      | bl =>
        have hstep := step_bl_1a0B a B (encRuns X1)
        cases a with
        | zero =>
          refine Or.inr ⟨.dl, 1 :: X1, ra0 + ra1, hs1.trans hstep,
              ⟨isNorm_cons hX1_norm (Or.inr (by omega)), ⟨X1, rfl⟩⟩, ?_, ?_, ?_⟩
          · simp [cnt2R, d0] at hd1 ⊢; omega
          · have hp := phiAux_true_le X1
            simp only [phiR, phiAux, b0] at hp hphi1 ⊢
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [spanR, s0] at hsp1' ⊢; omega
        | succ a' =>
          refine Or.inr ⟨.dl_ge3, (2 * a' + 3) :: X1, ra0 + ra1, ?_,
              ⟨isNorm_cons hX1_norm (Or.inr (by omega)), ⟨2 * a', X1, rfl⟩⟩, ?_, ?_, ?_⟩
          · have h2 : 2 * (a' + 1) + 1 = 2 * a' + 3 := by omega
            rw [h2] at hstep; exact hs1.trans hstep
          · simp [cnt2R, d0] at hd1 ⊢; omega
          · have hp : phiR ((2 * a' + 3) :: X1) ≤ 4 + phiR X1 := by
              simp only [phiR, phiAux]; split_ifs <;> omega
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩
            · (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
            · (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
            · have ha0 : a' = 0 := by omega
              subst ha0
              have hp3 : phiR (3 :: X1) = phiR X1 := by simp [phiR, phiAux]
              rw [hp3]; simp only [b0] at hphi1 ⊢; omega
            · have ha0 : a' = 0 := by omega
              subst ha0
              have hp3 : phiR (3 :: X1) = phiR X1 := by simp [phiR, phiAux]
              rw [hp3]; simp only [b0] at hphi1 ⊢; omega
            · omega
          · simp only [spanR, s0] at hsp1' ⊢; omega
      | fl1 =>
        have hstep := step_fl_1a0B a B (encRuns X1)
        let Xout := List.replicate a 1 ++ X1
        have hhead : Xout.head? ≠ some 2 := by
          cases a with
          | zero => exact hok1.2
          | succ k => simp [Xout, List.replicate_succ]
        have hphiX : phiR Xout = phiR X1 := by
          cases a with
          | zero => rfl
          | succ k => rw [phiR, phiAux_replicate_one, phiAux_true_eq_of_head_ne_two hok1.2]
        refine Or.inr ⟨.dl00_1, Xout, ra0 + ra1, ?_, ⟨isNorm_replicate_one_append a hX1_norm, hhead⟩, ?_, ?_, ?_⟩
        · have heq : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> encRuns X1)) =
              exit0Cfg B .dl00_1 Xout := by
            simp only [exit0Cfg, Xout, encRuns, encRuns_replicate_one]; rfl
          rw [← heq]; exact hs1.trans hstep
        · simp only [Xout, cnt2R_replicate_one_append, d0] at hd1 ⊢; omega
        · rw [hphiX]
          rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
            (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
        · simp only [Xout, spanR_append, spanR_replicate_one, s0] at hsp1' ⊢; omega
      | fl2 =>
        have hstep := step_fl_1a0B a B (encRuns X1)
        cases a with
        | zero =>
          refine Or.inr ⟨.dl00_1_2, X1, ra0 + ra1, hs1.trans hstep, ⟨hX1_norm, trivial⟩, ?_, ?_, ?_⟩
          · simp only [d0] at hd1 ⊢; omega
          · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [s0] at hsp1' ⊢; omega
        | succ a' =>
          let Xout := List.replicate (a' + 1) 1 ++ X1
          refine Or.inr ⟨.dl00_1, Xout, ra0 + ra1, ?_,
              ⟨isNorm_replicate_one_append (a' + 1) hX1_norm, by simp [Xout, List.replicate_succ]⟩, ?_, ?_, ?_⟩
          · have heq : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> encRuns X1)) =
                exit0Cfg B .dl00_1 Xout := by
              simp only [exit0Cfg, Xout, encRuns, encRuns_replicate_one]; rfl
            rw [← heq]; exact hs1.trans hstep
          · simp only [Xout, cnt2R_replicate_one_append, d0] at hd1 ⊢; omega
          · have hp : phiR Xout ≤ phiR X1 + 4 := by
              rw [phiR, phiAux_replicate_one]; exact phiAux_true_le X1
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [Xout, spanR_append, spanR_replicate_one, s0] at hsp1' ⊢; omega
      | dl0 =>
        cases a with
        | zero =>
          refine Or.inr ⟨.dl00_0, X1, ra0 + ra1, hs1, ⟨hX1_norm, hok1.2⟩, ?_, ?_, ?_⟩
          · simp only [d0] at hd1 ⊢; omega
          · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [s0] at hsp1' ⊢; omega
        | succ a' =>
          have hstep_p : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) .dl0 X1) [src_tm]⊢⁺
              exit0Cfg B .dl00_1 (List.replicate a' 1 ++ 0 :: X1) := by
            have h1 := st_dl_0_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (0 :: X1))
            have h2 := sweep_dl0_10 a' ((0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns (0 :: X1))
            have hr : ((([1, 0] : List (Fin 2)) ^ a') +> ((1 : Fin 2) >> (0 : Fin 2) >> encRuns (0 :: X1))) =
                encRuns (1 :: (List.replicate a' 1 ++ 0 :: X1)) := by
              have h10 : ((1 : Fin 2) >> (0 : Fin 2) >> encRuns (0 :: X1)) =
                  ((([1, 0] : List (Fin 2)) ^ 1) +> encRuns (0 :: X1)) := by
                simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
                  BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
              rw [h10, ← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add, Nat.add_comm a' 1,
                  BusyBeaver.list_pow_add, BusyBeaver.listblank_append_right_assoc]
              simp only [encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list,
                BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
                BusyBeaver.listblank_append_nil]
            rw [hr] at h2
            exact h1.trans_star h2
          let Xout := List.replicate a' 1 ++ 0 :: X1
          have hhead : Xout.head? ≠ some 2 := by
            cases a' with | zero => simp [Xout] | succ _ => simp [Xout, List.replicate_succ]
          have hphiX : phiR Xout = phiR X1 := by
            cases a' with
            | zero => simp [Xout, phiR, phiAux]
            | succ k => simp only [Xout, phiR, phiAux_replicate_one]; simp [phiAux]
          refine Or.inr ⟨.dl00_1, Xout, ra0 + ra1, hs1.trans hstep_p,
              ⟨isNorm_replicate_one_append a' (isNorm_cons hX1_norm (Or.inl hok1.2)), hhead⟩, ?_, ?_, ?_⟩
          · simp [Xout, cnt2R_replicate_one_append, cnt2R, d0] at hd1 ⊢; omega
          · rw [hphiX]
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [Xout, spanR_append, spanR_replicate_one, spanR, s0] at hsp1' ⊢; omega
      | dl00_1 =>
        have hp_eq : phiAux true X1 = phiR X1 := phiAux_true_eq_of_head_ne_two hok1.2
        cases cls with
        | c112 =>
          rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨rfl, hor⟩ | ⟨rfl, hor⟩⟩
          · exact absurd rfl hnc
          · -- a = 1 -> FL_1(1::1::X1)!
            refine Or.inr ⟨.fl1, 1 :: 1 :: X1, ra0 + ra1, hs1.trans (step_dl00_1_on_1a0B_1 B (encRuns X1)),
                ⟨isNorm_replicate_one_append 2 hX1_norm, by simp⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0] at hd1 ⊢; omega
            · simp only [phiR, phiAux, b0] at hp_eq hphi1 ⊢
              rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0] at hsp1' ⊢; omega
          · -- a = 0 -> AR2(X1)!
            refine Or.inr ⟨.ar2, X1, ra0 + ra1, hs1.trans (step_dl00_1_on_1a0B_0 B (encRuns X1)),
                ⟨hX1_norm, trivial⟩, ?_, ?_, ?_⟩
            · simp only [d0] at hd1 ⊢; omega
            · rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 ⊢ <;> omega
            · simp only [s0] at hsp1' ⊢; omega
        | any | ge2 =>
          rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) hs1 hX1_norm (by simp only [d0] at hd1; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by simp only [s0] at hsp1'; omega)
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) hs1 hX1_norm (by simp only [d0] at hd1; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by rw [hp_eq]; simp only [b0] at hphi1 ⊢; omega)
              (by simp only [s0] at hsp1'; omega)
          · exact absurd hc (by decide)
      | dl00_1_2 =>
        have hp_le := phiAux_true_le X1
        cases cls with
        | c112 =>
          rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨rfl, hor⟩ | ⟨rfl, hor⟩⟩
          · exact absurd rfl hnc
          · refine Or.inr ⟨.fl1, 1 :: 1 :: X1, ra0 + ra1, hs1.trans (step_dl00_1_on_1a0B_1 B (encRuns X1)),
                ⟨isNorm_replicate_one_append 2 hX1_norm, by simp⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0] at hd1 ⊢; omega
            · simp only [phiR, phiAux, b0] at hp_le hphi1 ⊢
              rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0] at hsp1' ⊢; omega
          · refine Or.inr ⟨.ar2, X1, ra0 + ra1, hs1.trans (step_dl00_1_on_1a0B_0 B (encRuns X1)),
                ⟨hX1_norm, trivial⟩, ?_, ?_, ?_⟩
            · simp only [d0] at hd1 ⊢; omega
            · rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 ⊢ <;> omega
            · simp only [s0] at hsp1' ⊢; omega
        | any | ge2 =>
          rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) hs1 hX1_norm (by simp only [d0] at hd1; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [s0] at hsp1'; omega)
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) hs1 hX1_norm (by simp only [d0] at hd1; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [b0] at hphi1 ⊢; omega)
              (by simp only [s0] at hsp1'; omega)
          · exact absurd hc (by decide)
      | dl_ge3 =>
        rcases hok1.2 with ⟨c, Y, rfl⟩
        rcases a with _ | _ | a'
        · refine Or.inr ⟨.dl0, (c + 3) :: Y, ra0 + ra1, hs1, ⟨hX1_norm, by simp⟩, ?_, ?_, ?_⟩
          · simp only [d0] at hd1 ⊢; omega
          · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | omega)
          · simp only [s0] at hsp1' ⊢; omega
        · have hstep := st_dl_1_0 B (encRuns (0 :: (c + 3) :: Y))
          have hphi1' : phiR (1 :: (c + 3) :: Y) = phiR ((c + 3) :: Y) :=
            phiAux_true_eq_of_head_ne_two (by simp)
          refine Or.inr ⟨.bl, 1 :: (c + 3) :: Y, ra0 + ra1, ?_,
              ⟨isNorm_cons hX1_norm (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
          · simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs1.trans hstep
          · simp [cnt2R, d0] at hd1 ⊢; omega
          · rw [hphi1']
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | omega)
          · simp only [spanR, s0] at hsp1' ⊢; omega
        · have hcls_ne : cls ≠ .c112 := by
            rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨ha, _⟩ | ⟨ha, _⟩⟩ <;> first | exact hnc | omega
          have hstep1 : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (a' + 2)) +> ((0 : Fin 2) >> B)) .dl_ge3 ((c + 3) :: Y)) [src_tm]⊢⁺
              cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (1 :: (c + 3) :: Y)) := by
            simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
              st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (0 :: (c + 3) :: Y))
          have hstep2 := step_ar0B_case2 1 c ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B)) (encRuns Y)
          let Z := normR (1 :: 1 :: c :: Y)
          have hZ_enc : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B)))
              ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y))) =
              cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B)))
              (encRuns (1 :: Z)) := by
            simp only [Z, encRuns, encRuns_normR]; rfl
          rw [hZ_enc] at hstep2
          have hZ_head : Z.head? ≠ some 2 := normR_cons_one_head_ne_two _
          have hZ_phi_eq : phiAux true Z = phiR Z := phiAux_true_eq_of_head_ne_two hZ_head
          have hZ_cnt2 : (cnt2R Z : ℤ) ≤ cnt2R Rorig := by
            simp only [Z, cnt2R_normR, cnt2R, d0] at hd1 ⊢; split_ifs <;> omega
          have hZ_phi : phiR Z ≤ phiR ((c + 3) :: Y) + 6 := by
            simp only [Z, phiR_normR]
            cases c with
            | zero => simp [phiR, phiAux]
            | succ c' =>
              cases c' with
              | zero =>
                have h := phiAux_true_le Y
                change phiAux false (1 :: 1 :: 1 :: Y) ≤ phiR (4 :: Y) + 6
                simp [phiR, phiAux] at h ⊢; omega
              | succ c'' =>
                cases c'' with
                | zero =>
                  change phiAux false (1 :: 1 :: 2 :: Y) ≤ phiR (5 :: Y) + 6
                  simp [phiR, phiAux]; omega
                | succ _ => simp [phiR, phiAux]; split_ifs <;> omega
          have hZ_sp : (spanR Z : ℤ) + 2 * a' ≤ spanR Rorig + (ra0 + ra1 : ℕ) - 2 := by
            have hn := spanR_normR_le (1 :: 1 :: c :: Y)
            simp only [Z, spanR, s0] at hn hsp1' ⊢; omega
          rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) (hs1.trans (hstep1.trans hstep2)) (isNorm_normR _) hZ_cnt2 ?_ ?_ ?_ ?_ ?_ hZ_sp
            · cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) (hs1.trans (hstep1.trans hstep2)) (isNorm_normR _) hZ_cnt2 ?_ ?_ ?_ ?_ ?_ hZ_sp
            · cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
          · exact absurd hc hcls_ne
      | dl_ge7 =>
        rcases hok1.2 with ⟨c4, Y, rfl⟩
        rcases a with _ | _ | a'
        · refine Or.inr ⟨.dl0, (c4 + 7) :: Y, ra0 + ra1, hs1, ⟨hX1_norm, by simp⟩, ?_, ?_, ?_⟩
          · simp only [d0] at hd1 ⊢; omega
          · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | omega)
          · simp only [s0] at hsp1' ⊢; omega
        · have hstep := st_dl_1_0 B (encRuns (0 :: (c4 + 7) :: Y))
          have hphi1' : phiR (1 :: (c4 + 7) :: Y) = phiR ((c4 + 7) :: Y) :=
            phiAux_true_eq_of_head_ne_two (by simp)
          refine Or.inr ⟨.bl, 1 :: (c4 + 7) :: Y, ra0 + ra1, ?_,
              ⟨isNorm_cons hX1_norm (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
          · simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs1.trans hstep
          · simp [cnt2R, d0] at hd1 ⊢; omega
          · rw [hphi1']
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | omega)
          · simp only [spanR, s0] at hsp1' ⊢; omega
        · have hcls_ne : cls ≠ .c112 := by
            rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨ha, _⟩ | ⟨ha, _⟩⟩ <;> first | exact hnc | omega
          have hstep1 : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (a' + 2)) +> ((0 : Fin 2) >> B)) .dl_ge7 ((c4 + 7) :: Y)) [src_tm]⊢⁺
              cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (1 :: (c4 + 7) :: Y)) := by
            simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
              st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (0 :: (c4 + 7) :: Y))
          have hstep2 := step_ar0B_case2 1 (c4 + 4) ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B)) (encRuns Y)
          let Z := normR (1 :: 1 :: (c4 + 4) :: Y)
          have hZ_enc : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B)))
              ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ (c4 + 4)) +> ((0 : Fin 2) >> encRuns Y))) =
              cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B)))
              (encRuns (1 :: Z)) := by
            simp only [Z, encRuns, encRuns_normR]; rfl
          rw [hZ_enc] at hstep2
          have hZ_head : Z.head? ≠ some 2 := normR_cons_one_head_ne_two _
          have hZ_phi_eq : phiAux true Z = phiR Z := phiAux_true_eq_of_head_ne_two hZ_head
          have hZ_cnt2 : (cnt2R Z : ℤ) ≤ cnt2R Rorig := by
            simp only [Z, cnt2R_normR, cnt2R, d0] at hd1 ⊢; split_ifs <;> omega
          have hZ_phi : phiR Z ≤ phiR ((c4 + 7) :: Y) := by
            rw [show phiR Z = phiR (1 :: 1 :: (c4 + 4) :: Y) from phiR_normR _]
            simp only [phiR, phiAux]
            have hmod : (c4 + 4) % 3 = (c4 + 7) % 3 := by omega
            split_ifs <;> omega
          have hZ_sp : (spanR Z : ℤ) + 2 * a' ≤ spanR Rorig + (ra0 + ra1 : ℕ) - 2 := by
            have hn := spanR_normR_le (1 :: 1 :: (c4 + 4) :: Y)
            simp only [Z, spanR, s0] at hn hsp1' ⊢; omega
          rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) (hs1.trans (hstep1.trans hstep2)) (isNorm_normR _) hZ_cnt2 ?_ ?_ ?_ ?_ ?_ hZ_sp
            · cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
          · refine resolve_dl00_1_on_1a0B (ra0 + ra1) (hs1.trans (hstep1.trans hstep2)) (isNorm_normR _) hZ_cnt2 ?_ ?_ ?_ ?_ ?_ hZ_sp
            · cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
            · rw [hZ_phi_eq]; cases cls <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hcls_ne | omega)
          · exact absurd hc hcls_ne
      | dl =>
        rcases hok1.2 with ⟨Y, rfl⟩
        rcases a with _ | _ | a'
        · refine Or.inr ⟨.dl0, 1 :: Y, ra0 + ra1, hs1, ⟨hX1_norm, by simp⟩, ?_, ?_, ?_⟩
          · simp only [d0] at hd1 ⊢; omega
          · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [s0] at hsp1' ⊢; omega
        · have hstep := st_dl_1_0 B (encRuns (0 :: 1 :: Y))
          refine Or.inr ⟨.bl, 1 :: 1 :: Y, ra0 + ra1, ?_,
              ⟨isNorm_cons hX1_norm (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
          · simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs1.trans hstep
          · simp [cnt2R, d0] at hd1 ⊢; omega
          · have hp : phiR (1 :: 1 :: Y) = phiR (1 :: Y) := rfl
            rw [hp]
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [spanR, s0] at hsp1' ⊢; omega
        · -- Call 2b on `1 :: 1 :: Y` (`sc' = .ge2`) at `a'`!
          have hcls_ne : cls ≠ .c112 := by
            rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨ha, _⟩ | ⟨ha, _⟩⟩
            · exact hnc
            · omega
            · omega
          have hstep := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (0 :: 1 :: Y))
          have h11 : ClsOK .ge2 (1 :: 1 :: Y) := ⟨isNorm_cons hX1_norm (Or.inr (by omega)), by simp, by simp, ⟨Y, rfl⟩⟩
          have hcnt : cnt2R (1 :: 1 :: Y) < cnt2R Rorig := by
            simp [cnt2R, d0] at hd1 ⊢; omega
          have hoff' : (off + b0 sc .dl) ≤ -10 := by
            rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
            · simp only [b0]; omega
            · simp only [b0]; omega
            · exact absurd hc hcls_ne
          exact ihA a' (by omega) .ge2 (1 :: 1 :: Y) (ra0 + ra1) (off + b0 sc .dl) c0 h11 hcnt
            (Or.inl ⟨hcls_ne, Or.inl ⟨rfl, hoff'⟩⟩)
            (by simpa [phiR, phiAux] using hphi1)
            (by simp only [spanR, s0] at hsp1' ⊢; omega)
            (by simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs1.trans hstep)
      | ar2 =>
        cases a with
        | zero =>
          have hstep := step_ar0B_case3 B (encRuns X1)
          refine Or.inr ⟨.bl, 1 :: 1 :: X1, ra0 + ra1, ?_,
              ⟨isNorm_replicate_one_append 2 hX1_norm, trivial⟩, ?_, ?_, ?_⟩
          · simpa [exit0Cfg, encRuns] using hs1.trans hstep
          · simp [cnt2R, d0] at hd1 ⊢; omega
          · have hp : phiR (1 :: 1 :: X1) ≤ phiR X1 + 4 := phiAux_true_le X1
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [spanR, s0] at hsp1' ⊢; omega
        | succ a' =>
          -- Call 2a on `1 :: 1 :: X1` at `a'`! Split on whether `X1` starts with `2`!
          have hstep' : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) .ar2 X1) [src_tm]⊢⁺
              cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (1 :: 1 :: X1)) := by
            have hl : ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) =
                ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) := rfl
            have h1 := st_ar_2 ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) (encRuns X1)
            have h2 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B))) ((0 : Fin 2) >> encRuns X1)
            have h3 := st_cl_0 ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B))) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns X1)
            rw [hl] at h3
            have h4 := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns X1)
            exact h1.trans (h2.trans (h3.trans h4))
          have hcnt : cnt2R (1 :: 1 :: X1) < cnt2R Rorig := by simp [cnt2R, d0] at hd1 ⊢; omega
          rcases head_eq_two_or_ne X1 with ⟨xt, rfl⟩ | hx2
          · have h112 : ClsOK .c112 (1 :: 1 :: 2 :: xt) :=
              ⟨isNorm_replicate_one_append 2 hX1_norm, by simp, by simp, ⟨xt, rfl⟩⟩
            have hphi2 : ((ra0 + ra1 : ℕ) : ℤ) + phiR (1 :: 1 :: 2 :: xt) ≤ phiR Rorig + (off + b0 sc .ar2 + 4) := by
              have hp := phiAux_true_le (2 :: xt)
              simp only [phiR, phiAux] at hp hphi1 ⊢; omega
            have hoff' : (cls ≠ .c112 ∧ (off + b0 sc .ar2 + 4 ≤ -6)) ∨
                         (cls = .c112 ∧ a' = 0 ∧ (off + b0 sc .ar2 + 4 ≤ -10)) := by
              rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩
              · exact Or.inl ⟨hnc, by simp only [b0]; omega⟩
              · exact Or.inl ⟨hnc, by simp only [b0]; omega⟩
              · exact Or.inr ⟨rfl, by omega, by simp only [b0]; omega⟩
              · exact Or.inr ⟨rfl, by omega, by simp only [b0]; omega⟩
              · omega
            refine ihA a' (by omega) .c112 (1 :: 1 :: 2 :: xt) (ra0 + ra1) (off + b0 sc .ar2 + 4) c0 h112 hcnt ?_ hphi2
              (by simp only [spanR, s0] at hsp1' ⊢; omega) (hs1.trans hstep')
            rcases hoff' with ⟨hnc, ho⟩ | ⟨rfl, rfl, ho⟩
            · exact Or.inl ⟨hnc, Or.inr ⟨rfl, ho⟩⟩
            · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ho⟩⟩⟩
          · have hge2 : ClsOK .ge2 (1 :: 1 :: X1) :=
              ⟨isNorm_replicate_one_append 2 hX1_norm, by simp, by simp, ⟨X1, rfl⟩⟩
            have hphi2 : ((ra0 + ra1 : ℕ) : ℤ) + phiR (1 :: 1 :: X1) ≤ phiR Rorig + (off + b0 sc .ar2) := by
              have hp := phiAux_true_eq_of_head_ne_two hx2
              simp only [phiR, phiAux] at hp hphi1 ⊢; omega
            have hoff' : (cls ≠ .c112 ∧ (off + b0 sc .ar2 ≤ -10)) ∨
                         (cls = .c112 ∧ a' = 0 ∧ (off + b0 sc .ar2 ≤ -14)) := by
              rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨ha, _⟩⟩
              · exact Or.inl ⟨hnc, by simp only [b0]; omega⟩
              · exact Or.inl ⟨hnc, by simp only [b0]; omega⟩
              · exact Or.inr ⟨rfl, by omega, by simp only [b0]; omega⟩
              · exact Or.inr ⟨rfl, by omega, by simp only [b0]; omega⟩
              · omega
            refine ihA a' (by omega) .ge2 (1 :: 1 :: X1) (ra0 + ra1) (off + b0 sc .ar2) c0 hge2 hcnt ?_ hphi2
              (by simp only [spanR, s0] at hsp1' ⊢; omega) (hs1.trans hstep')
            rcases hoff' with ⟨hnc, ho⟩ | ⟨rfl, rfl, ho⟩
            · exact Or.inl ⟨hnc, Or.inl ⟨rfl, ho⟩⟩
            · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, ho⟩⟩⟩
      | ar1 =>
        -- `cfgAR (1^a :: 0 :: B) (1 :: X1) --[st_ar_1]--> cfgAR (1^{a+1} :: 0 :: B) X1` = `ih0 B cls_sub (a+1) X1`!
        have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) .ar1 X1) [src_tm]⊢⁺
            cfgAR ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> B)) (encRuns X1) := by
          have hl : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B))) =
              ((([1, 0] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> B)) := rfl
          rw [← hl]
          simpa [exit0Cfg, encRuns] using st_ar_1 ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> B)) (encRuns X1)
        have hne1 : List.replicate (a + 1) 1 ++ X1 ≠ [1] := by
          intro h
          cases a with
          | zero =>
            simp at h
            exact hok1.2 h
          | succ k => simp [List.replicate_succ] at h
        have hcls_sub : ClsOK (if a = 0 then .any else .ge2) (List.replicate (a + 1) 1 ++ X1) := by
          refine ⟨isNorm_replicate_one_append (a + 1) hX1_norm, by simp, hne1, ?_⟩
          cases a with
          | zero => simp
          | succ k => exact ⟨List.replicate k 1 ++ X1, by simp [List.replicate_succ]⟩
        have hcnt_sub : cnt2R (List.replicate (a + 1) 1 ++ X1) < cnt2R Rorig := by
          simp only [cnt2R_replicate_one_append, d0] at hd1 ⊢; omega
        have hrec := ih0 B (if a = 0 then .any else .ge2) (a + 1) X1 hcls_sub hcnt_sub
        rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, X2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
        · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
        · refine Or.inr ⟨e2, X2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
          · simp only [cnt2R_replicate_one_append, d0] at hd1 hd2 ⊢; omega
          · have hp_sub : phiR (List.replicate (a + 1) 1 ++ X1) ≤ phiR X1 + 4 := by
              rw [phiR, phiAux_replicate_one]; exact phiAux_true_le X1
            push_cast at hb2 ⊢
            rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩
            · cases a <;> (try cases cls) <;> cases e2 <;> simp only [↓reduceIte, Nat.succ_ne_zero, b0] at hphi1 hb2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
            · cases a <;> (try cases cls) <;> cases e2 <;> simp only [↓reduceIte, Nat.succ_ne_zero, b0] at hphi1 hb2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
            · cases e2 <;> simp only [Nat.one_ne_zero, ↓reduceIte, b0] at hphi1 hb2 ⊢ <;> omega
            · cases e2 <;> simp only [Nat.one_ne_zero, ↓reduceIte, b0] at hphi1 hb2 ⊢ <;> omega
            · cases e2 <;> simp only [↓reduceIte, b0] at hphi1 hb2 ⊢ <;> omega
            · cases e2 <;> simp only [↓reduceIte, b0] at hphi1 hb2 ⊢ <;> omega
          · simp only [spanR_append, spanR_replicate_one, s0] at hsp1' hsp2 ⊢; push_cast; omega
      | dl00_0 =>
        cases a with
        | zero =>
          have hstep : (exit0Cfg ((0 : Fin 2) >> B) .dl00_0 X1) [src_tm]⊢⁺ exit0Cfg B .ar1 X1 := by
            simpa [exit0Cfg, encRuns] using st_dl_000 B (encRuns (0 :: X1))
          refine Or.inr ⟨.ar1, X1, ra0 + ra1, hs1.trans hstep, ⟨hX1_norm, hok1.2⟩, ?_, ?_, ?_⟩
          · simp only [d0] at hd1 ⊢; omega
          · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨ha, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩ <;>
              (try cases cls) <;> simp only [b0] at hphi1 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
          · simp only [s0] at hsp1' ⊢; omega
        | succ m =>
          have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) .dl00_0 X1) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)))) (encRuns X1) := by
            simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
              st_dl_001_0 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B))) (encRuns X1)
          have hcnt_k : cnt2R X1 < cnt2R Rorig := by simp only [d0] at hd1; omega
          have hcallK := ihK ((([1, 0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) 2 0 X1 (by omega) hX1_norm hok1.2 hcnt_k
          simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hcallK
          rcases hcallK with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
          · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
          · have hs2 := (hs1.trans hstep).trans hp2
            have hY2_norm : IsNorm Y2 := hok2.1
            have hcnt2 : (cnt2R Y2 : ℤ) ≤ cnt2R Rorig - 1 := by
              rw [d2_eq_one] at hd2; simp only [d0] at hd1; omega
            have hphi2 : (((ra0 + ra1) + ra2 : ℕ) : ℤ) + phiR Y2 ≤ phiR Rorig + (off + b0 sc .dl00_0 + b2 e2) := by
              push_cast at hphi1 hb2 ⊢; omega
            have hsp2' : (spanR Y2 : ℤ) + 2 * m + s2 e2 ≤ spanR Rorig + ((ra0 + ra1) + ra2 : ℕ) - 1 := by
              simp only [s0] at hsp1'; push_cast at hsp1' hsp2 ⊢; omega
            cases e2 with
            | dl00_1 =>
              have hp_le := phiAux_true_le Y2
              cases cls with
              | c112 =>
                rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨hm, hor⟩ | ⟨hm, _⟩⟩
                · exact absurd rfl hnc
                · have hm0 : m = 0 := by omega
                  subst hm0
                  refine Or.inr ⟨.ar2, Y2, (ra0 + ra1) + ra2, hs2.trans (step_dl00_1_on_1a0B_0 B (encRuns Y2)),
                      ⟨hY2_norm, trivial⟩, ?_, ?_, ?_⟩
                  · simp only [d0]; omega
                  · rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 ⊢ <;> omega
                  · simp only [s0, s2] at hsp2' ⊢; omega
                · omega
              | any | ge2 =>
                rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
                · refine resolve_dl00_1_on_1a0B ((ra0 + ra1) + ra2) hs2 hY2_norm (by omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [s2] at hsp2'; omega)
                · refine resolve_dl00_1_on_1a0B ((ra0 + ra1) + ra2) hs2 hY2_norm (by omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [b0, b2] at hphi2 ⊢; omega)
                    (by simp only [s2] at hsp2'; omega)
                · exact absurd hc (by decide)
            | fl =>
              have hstepF := step_fl_1a0B m B (encRuns Y2)
              let Xout := List.replicate m 1 ++ Y2
              have hhead : Xout.head? ≠ some 2 := by
                cases m with | zero => exact hok2.2 | succ _ => simp [Xout, List.replicate_succ]
              have hphiX : phiR Xout = phiR Y2 := by
                cases m with
                | zero => rfl
                | succ _ => rw [phiR, phiAux_replicate_one, phiAux_true_eq_of_head_ne_two hok2.2]
              refine Or.inr ⟨.dl00_1, Xout, (ra0 + ra1) + ra2, ?_, ⟨isNorm_replicate_one_append m hY2_norm, hhead⟩, ?_, ?_, ?_⟩
              · have heq : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> B) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> encRuns Y2)) =
                    exit0Cfg B .dl00_1 Xout := by simp only [exit0Cfg, Xout, encRuns, encRuns_replicate_one]; rfl
                rw [← heq]; exact hs2.trans hstepF
              · simp only [Xout, cnt2R_replicate_one_append, d0]; omega
              · rw [hphiX]
                rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hm, _⟩⟩ <;>
                  (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
              · simp only [Xout, spanR_append, spanR_replicate_one, s0, s2] at hsp2' ⊢; omega
            | dl1 =>
              rcases m with _ | _ | m'
              · have hst := st_dl_1_0 B (encRuns (1 :: Y2))
                refine Or.inr ⟨.bl, 2 :: Y2, (ra0 + ra1) + ra2, ?_,
                    ⟨isNorm_cons hY2_norm (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
                · simpa [exit0Cfg, encRuns] using hs2.trans hst
                · simp [cnt2R, d0]; omega
                · have hp2 : phiR (2 :: Y2) = 6 + phiR Y2 := by simp [phiR, phiAux]
                  rw [hp2]
                  rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hm, _⟩⟩ <;>
                    (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                · simp only [spanR, s0, s2] at hsp2' ⊢; omega
              · have hcls_ne : cls ≠ .c112 := by
                  rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨hm, _⟩ | ⟨hm, _⟩⟩ <;> first | exact hnc | omega
                have hst := step_dl1_on_1m0B_1 B (encRuns Y2)
                refine Or.inr ⟨.dl, List.replicate 3 1 ++ Y2, (ra0 + ra1) + ra2, ?_,
                    ⟨isNorm_replicate_one_append 3 hY2_norm, ⟨1 :: 1 :: Y2, rfl⟩⟩, ?_, ?_, ?_⟩
                · simpa [exit0Cfg, encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
                    BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs2.trans hst
                · simp only [cnt2R_replicate_one_append, d0]; omega
                · have hp : phiR (List.replicate 3 1 ++ Y2) ≤ phiR Y2 + 4 := by
                    rw [phiR, phiAux_replicate_one]; exact phiAux_true_le Y2
                  rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · exact absurd hc hcls_ne
                · simp only [spanR_append, spanR_replicate_one, s0, s2] at hsp2' ⊢; omega
              · have hcls_ne : cls ≠ .c112 := by
                  rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨hm, _⟩ | ⟨hm, _⟩⟩ <;> first | exact hnc | omega
                have hst := step_dl1_on_1m0B_ge2 m' B (encRuns Y2)
                refine Or.inr ⟨.dl_ge3, (2 * m' + 3) :: (1 :: 1 :: Y2), (ra0 + ra1) + ra2, ?_,
                    ⟨isNorm_cons (isNorm_replicate_one_append 2 hY2_norm) (Or.inr (by omega)), ⟨2 * m', 1 :: 1 :: Y2, rfl⟩⟩,
                    ?_, ?_, ?_⟩
                · simpa [exit0Cfg, encRuns, encRuns_replicate_one] using hs2.trans hst
                · simp [cnt2R, d0]; omega
                · have hp : phiR ((2 * m' + 3) :: 1 :: 1 :: Y2) ≤ 8 + phiR Y2 := by
                    have h := phiAux_true_le Y2
                    simp only [phiR, phiAux] at h ⊢; split_ifs <;> omega
                  rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · exact absurd hc hcls_ne
                · simp only [spanR, s0, s2] at hsp2' ⊢; omega
            | dl2 =>
              let p1 := addHead1 Y2
              have hY' : IsNorm p1.1 := isNorm_addHead1 hY2_norm
              have hY'_enc : encRuns p1.1 = (1 : Fin 2) >> encRuns Y2 := encRuns_addHead1 Y2
              have hY'_sp : spanR p1.1 = spanR Y2 + 1 + p1.2 := spanR_addHead1 Y2
              have hY'_c2 : cnt2R p1.1 ≤ cnt2R Y2 + 1 := cnt2R_addHead1 Y2
              have hY'_ph : p1.2 + phiR p1.1 ≤ phiR Y2 + 6 := phiR_addHead1 Y2
              rcases m with _ | _ | _ | m'
              · have hst := st_dl_2_0 B (encRuns Y2)
                rw [← hY'_enc] at hst
                refine Or.inr ⟨.fl2, p1.1, (ra0 + ra1) + ra2 + p1.2, hs2.trans hst, ⟨hY', trivial⟩, ?_, ?_, ?_⟩
                · simp only [d0]; omega
                · rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hm, _⟩⟩ <;>
                    (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                · simp only [s0, s2] at hsp2' ⊢; push_cast; omega
              · have hcls_ne : cls ≠ .c112 := by
                  rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨hm, _⟩ | ⟨hm, _⟩⟩ <;> first | exact hnc | omega
                have hst1 := st_dl_2_1 ((0 : Fin 2) >> (0 : Fin 2) >> B) (encRuns Y2)
                have hst2 := st_dl_1_0 B ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRuns Y2)
                have hst := hst1.trans hst2
                rw [← hY'_enc] at hst
                refine Or.inr ⟨.bl, 2 :: p1.1, (ra0 + ra1) + ra2 + p1.2, ?_,
                    ⟨isNorm_cons hY' (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
                · simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
                    BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs2.trans hst
                · simp [cnt2R, d0]; omega
                · have hp2 : phiR (2 :: p1.1) = 6 + phiR p1.1 := by simp [phiR, phiAux]
                  rw [hp2]
                  rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · exact absurd hc hcls_ne
                · simp only [spanR, s0, s2] at hsp2' ⊢; push_cast; omega
              · have hcls_ne : cls ≠ .c112 := by
                  rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨hm, _⟩ | ⟨hm, _⟩⟩ <;> first | exact hnc | omega
                have hst1 := st_dl_2_1 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> B) (encRuns Y2)
                have hst2 := step_dl1_on_1m0B_1 B ((1 : Fin 2) >> encRuns Y2)
                have hst := hst1.trans hst2
                rw [← hY'_enc] at hst
                refine Or.inr ⟨.dl, List.replicate 3 1 ++ p1.1, (ra0 + ra1) + ra2 + p1.2, ?_,
                    ⟨isNorm_replicate_one_append 3 hY', ⟨1 :: 1 :: p1.1, rfl⟩⟩, ?_, ?_, ?_⟩
                · simpa [exit0Cfg, encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
                    BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs2.trans hst
                · simp only [cnt2R_replicate_one_append, d0]; omega
                · have hp := phiAux_true_le p1.1
                  rw [show phiR (List.replicate 3 1 ++ p1.1) = phiAux true p1.1 from phiAux_replicate_one 2 false p1.1]
                  rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · exact absurd hc hcls_ne
                · simp only [spanR_append, spanR_replicate_one, s0, s2] at hsp2' ⊢; push_cast; omega
              · have hcls_ne : cls ≠ .c112 := by
                  rcases hoff with ⟨hnc, _⟩ | ⟨_, ⟨hm, _⟩ | ⟨hm, _⟩⟩ <;> first | exact hnc | omega
                have hst1 := st_dl_2_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B))) (encRuns Y2)
                have hst2 := step_dl1_on_1m0B_ge2 m' B ((1 : Fin 2) >> encRuns Y2)
                have hst := hst1.trans hst2
                rw [← hY'_enc] at hst
                refine Or.inr ⟨.dl_ge3, (2 * m' + 3) :: (1 :: 1 :: p1.1), (ra0 + ra1) + ra2 + p1.2, ?_,
                    ⟨isNorm_cons (isNorm_replicate_one_append 2 hY') (Or.inr (by omega)), ⟨2 * m', 1 :: 1 :: p1.1, rfl⟩⟩,
                    ?_, ?_, ?_⟩
                · simpa [exit0Cfg, encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
                    BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs2.trans hst
                · simp [cnt2R, d0]; omega
                · have hp : phiR ((2 * m' + 3) :: 1 :: 1 :: p1.1) ≤ 8 + phiR p1.1 := by
                    have h := phiAux_true_le p1.1
                    simp only [phiR, phiAux] at h ⊢; split_ifs <;> omega
                  rcases hoff with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hc, _⟩
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · (try cases cls) <;> simp only [b0, b2] at hphi2 ⊢ <;> push_cast <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                  · exact absurd hc hcls_ne
                · simp only [spanR, s0, s2] at hsp2' ⊢; push_cast; omega
            | ar1 =>
              -- `cfgAR (1^{m+1} :: 0 :: B) Y2` = `ih0 B .any (m + 1) Y2`!
              have hne1 : List.replicate (m + 1) 1 ++ Y2 ≠ [1] := by
                intro h
                cases m with
                | zero => simp at h; exact hok2.2 h
                | succ _ => simp [List.replicate_succ] at h
              have hcls_y : ClsOK .any (List.replicate (m + 1) 1 ++ Y2) :=
                ⟨isNorm_replicate_one_append (m + 1) hY2_norm, by simp, hne1, trivial⟩
              have hcnt_y : cnt2R (List.replicate (m + 1) 1 ++ Y2) < cnt2R Rorig := by
                simp only [cnt2R_replicate_one_append]; omega
              have hrec := ih0 B .any (m + 1) Y2 hcls_y hcnt_y
              have heq_cfg : exitKCfg ((([1, 0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) .ar1 Y2 =
                  cfgAR ((([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns Y2) := rfl
              rw [heq_cfg] at hs2
              rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e3, X3, ra3, hp3, hok3, hd3, hb3, hsp3⟩
              · exact Or.inl ⟨ch, hs2.trans hch, hnone⟩
              · refine Or.inr ⟨e3, X3, ((ra0 + ra1) + ra2) + ra3, hs2.trans hp3, hok3, ?_, ?_, ?_⟩
                · simp only [cnt2R_replicate_one_append] at hd3; omega
                · have hp_sub : phiR (List.replicate (m + 1) 1 ++ Y2) ≤ phiR Y2 + 4 := by
                    rw [phiR, phiAux_replicate_one]; exact phiAux_true_le Y2
                  push_cast at hb3 ⊢
                  rcases hoff with ⟨hnc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hm, _⟩⟩ <;>
                    (try cases cls) <;> cases e3 <;> simp only [b0, b2] at hphi2 hb3 ⊢ <;> (first | exact absurd rfl hnc | exact absurd rfl hcls_ne | omega)
                · simp only [spanR_append, spanR_replicate_one, s2] at hsp2' hsp3 ⊢; push_cast; omega

/-- Base cases of `eval_arK` (`k = m + 2 ≥ 2`) starting after `b` leading `1`s are on `k :: B`. -/
theorem eval_arK_base {B : zB} {m b : ℕ} {rest : List ℕ}
    (ihK_lt : ∀ (k' b0 : ℕ) (Rt : List ℕ), 2 ≤ k' → k' < m + 2 →
      IsNorm (List.replicate b0 1 ++ Rt) → (List.replicate b0 1 ++ Rt) ≠ [] →
      cnt2R (List.replicate b0 1 ++ Rt) < cnt2R (List.replicate b 1 ++ rest) →
      ResK B k' (List.replicate b0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ b0) +> ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B))) (encRuns Rt)))
    (hnorm : IsNorm (List.replicate b 1 ++ rest))
    (hne : List.replicate b 1 ++ rest ≠ [])
    (hnon2 : rest = [] ∨ (∃ r0 r1, rest = 0 :: r0 :: r1) ∨ (∃ c t, rest = (c + 3) :: t) ∨ (b = 0 ∧ ∃ t, rest = 2 :: t)) :
    ResK B (m + 2) (List.replicate b 1 ++ rest)
      (cfgAR ((([1, 0] : List (Fin 2)) ^ b) +> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))) (encRuns rest)) := by
  let Lbase := ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))
  rcases hnon2 with rfl | ⟨r0, r1, rfl⟩ | ⟨c, t, rfl⟩ | ⟨rfl, t, rfl⟩
  · -- Base c=0, rest = [] (b ≥ 1 since R ≠ []!): r_added = 2, X = [2*b + 2] (≥ 4)
    have hb1 : 1 ≤ b := by cases b with | zero => exact absurd rfl hne | succ _ => omega
    have h2 : (cfgAR ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) default) [src_tm]⊢⁺
        cfgBL ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> Lbase) default := by
      have h0 : (default : zB) = (0 : Fin 2) >> default := BusyBeaver.zero_cons_default.symm
      conv_lhs => rw [h0]
      exact st_ar_0 ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) default
    have h3 := sweep_bl_10 (b + 1) Lbase default
    have h4 := st_bl_cl Lbase ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> default)
    have h5 : (cfgCL Lbase ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> default))) [src_tm]⊢⁺
        cfgFL ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) (encRuns [2 * b + 2]) := by
      have hm : Lbase = ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B))) := by
        simp only [Lbase, show m + 2 = 2 + m by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 2 m,
          BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hm]
      have hr : encRuns [2 * b + 2] = ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> default) := by
        simp only [encRuns, BusyBeaver.zero_cons_default, show 2 * (b + 1) = 2 * b + 2 by omega]
      rw [hr]
      exact st_cl_2_1 ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> default)
    refine resolve_fl_mB 2 (h2.trans (h3.trans_plus (h4.trans h5))) (by trivial) ?_ ?_ ?_
    · simp only [List.append_nil, cnt2R, cnt2R_replicate_one_append]; split_ifs <;> omega
    · have hp : phiAux true [2 * b + 2] ≤ 4 := by
        have hne2 : 2 * b + 2 ≠ 2 := by omega
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        change phiAux true [2 * b' + 4] ≤ 4
        simp [phiAux]; split_ifs <;> omega
      omega
    · simp only [List.append_nil, spanR, spanR_replicate_one]; omega
  · -- Base c=0, rest = 0 :: r0 :: r1: r_added = 0, X = (r0 + 2*b + 2) :: r1
    have hr1 : IsNorm r1 := isNorm_tail (isNorm_tail (isNorm_of_replicate_one_append b hnorm))
    have h2 := st_ar_0 ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) (encRuns (r0 :: r1))
    have h3 := sweep_bl_10 (b + 1) Lbase (encRuns (r0 :: r1))
    have h4 := st_bl_cl Lbase ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> encRuns (r0 :: r1))
    have h5 : (cfgCL Lbase ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> encRuns (r0 :: r1)))) [src_tm]⊢⁺
        cfgFL ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) (encRuns ((r0 + 2 * b + 2) :: r1)) := by
      have hm : Lbase = ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B))) := by
        simp only [Lbase, show m + 2 = 2 + m by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 2 m,
          BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hm]
      have hr : encRuns ((r0 + 2 * b + 2) :: r1) = ((([1] : List (Fin 2)) ^ (2 * (b + 1))) +> encRuns (r0 :: r1)) := by
        simp only [encRuns, ← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
        rw [show r0 + 2 * b + 2 = 2 * (b + 1) + r0 by omega]
      rw [hr]
      exact st_cl_2_1 ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> B)) _
    refine resolve_fl_mB 0 (h2.trans (h3.trans_plus (h4.trans h5))) (isNorm_cons hr1 (Or.inr (by omega))) ?_ ?_ ?_
    · simp only [cnt2R_replicate_one_append, cnt2R]; split_ifs <;> omega
    · have hp1 : phiR (List.replicate b 1 ++ 0 :: r0 :: r1) = phiR (0 :: r0 :: r1) := by
        cases b with | zero => rfl | succ _ => rw [phiR, phiAux_replicate_one]; rfl
      rw [hp1]
      have hbase : phiR r1 ≤ phiR (0 :: r0 :: r1) := by
        cases r0 with
        | zero => simp [phiR, phiAux]
        | succ r0' =>
          cases r0' with
          | zero =>
            have hle := phiAux_false_le_true r1
            change phiAux false r1 ≤ phiAux false (0 :: 1 :: r1)
            simp [phiR, phiAux] at hle ⊢; omega
          | succ _ => simp [phiR, phiAux]
      have hnew : phiAux true ((r0 + 2 * b + 2) :: r1) ≤ 10 + phiR r1 := by
        simp [phiR, phiAux]; split_ifs <;> omega
      omega
    · simp only [spanR_append, spanR_replicate_one, spanR]; omega
  · -- Base c = c + 3: `-> fl(k::B, 1^{b+1}::c::t) -> dl((m+1)::B, 1^{b+3}::c::t)` -> `resolve_dl_predk`!
    have hsp3 : encRuns ((c + 3) :: t) =
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))) := by
      simp only [encRuns, show c + 3 = 3 + c by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 c,
        BusyBeaver.listblank_append_right_assoc]; rfl
    have h1 : (cfgAR ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) (encRuns ((c + 3) :: t))) [src_tm]⊢⁺
        cfgFL ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> Lbase) ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t)) := by
      rw [hsp3]; exact st_ar_3 ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) _
    have h2 := sweep_fl_10 (b + 1) Lbase ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))
    have h3 := st_fl_dl Lbase ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t)))
    have h4 : (cfgDL ((0 : Fin 2) >> Lbase) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))))) [src_tm]⊢⁺
        cfgDL ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: normR (List.replicate (b + 2) 1 ++ c :: t))) := by
      have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
      rw [hm1]
      have hst := st_dl_0_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))
        ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t))))
      have hr : ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns t)))) =
          encRuns (1 :: normR (List.replicate (b + 2) 1 ++ c :: t)) := by
        simp only [encRuns, encRuns_normR, encRuns_replicate_one, BusyBeaver.pow_succ_list,
          BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons]; rfl
      rw [hr] at hst; exact hst
    let X := normR (List.replicate (b + 2) 1 ++ c :: t)
    refine resolve_dl_predk 0 (h1.trans (h2.trans_plus (h3.trans h4))) (isNorm_normR _) ?_ ?_ ?_
    · simp only [X, cnt2R_normR, cnt2R_replicate_one_append, cnt2R]; split_ifs <;> omega
    · simp only [X, phiR_normR]
      rw [phiR, phiAux_replicate_one]
      have hR : phiR (List.replicate b 1 ++ (c + 3) :: t) = phiR ((c + 3) :: t) := by
        cases b with | zero => rfl | succ _ => rw [phiR, phiAux_replicate_one]; rfl
      rw [hR]
      have hphi_step : phiAux true (c :: t) ≤ phiR ((c + 3) :: t) + 6 := by
        cases c with
        | zero => simp [phiR, phiAux]
        | succ c' =>
          cases c' with
          | zero =>
            have h := phiAux_true_le t
            change phiAux true (1 :: t) ≤ phiR (4 :: t) + 6
            simp [phiR, phiAux] at h ⊢; omega
          | succ c'' =>
            cases c'' with
            | zero =>
              change phiAux true (2 :: t) ≤ phiR (5 :: t) + 6
              simp [phiR, phiAux]; omega
            | succ _ => simp [phiR, phiAux]; split_ifs <;> omega
      omega
    · have hn := spanR_normR_le (List.replicate (b + 2) 1 ++ c :: t)
      simp only [X, spanR_append, spanR_replicate_one, spanR] at hn ⊢; omega
  · -- Base c=2, b=0: `ar((m+2)::B, 2::t) -> ar((m+1)::B, 1::1::t)`!
    have ht_norm : IsNorm t := isNorm_tail hnorm
    have hstep : (cfgAR Lbase (encRuns (2 :: t))) [src_tm]⊢⁺
        cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: 1 :: t)) := by
      have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
      rw [hm1]; simp only [encRuns]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
    cases m with
    | zero =>
      refine Or.inr ⟨.ar1, 1 :: 1 :: t, 0,
          by simpa [Lbase, exitKCfg, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using hstep,
          ⟨isNorm_replicate_one_append 2 ht_norm, by simp⟩, ?_, ?_, ?_⟩
      · simp [cnt2R, d2]; omega
      · have hp := phiAux_true_le t
        simp [phiR, phiAux, b2] at hp ⊢; omega
      · simp only [List.replicate_zero, List.nil_append, spanR, s2]; omega
    | succ m' =>
      have hstep' : (cfgAR ((([1, 0] : List (Fin 2)) ^ 0) +> Lbase) (encRuns (2 :: t))) [src_tm]⊢⁺
          cfgAR ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: 1 :: t)) := by
        simpa [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using hstep
      have hrec := ihK_lt (m' + 2) 0 (1 :: 1 :: t) (by omega) (by omega)
        (isNorm_replicate_one_append 2 ht_norm) (by simp)
        (by simp [cnt2R])
      simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hrec
      rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e, Y, ra, hp, hok, hd, hb, hsp⟩
      · exact Or.inl ⟨ch, hstep'.trans hch, hnone⟩
      · refine Or.inr ⟨e, Y, ra, hstep'.trans hp, hok, ?_, ?_, ?_⟩
        · simp [cnt2R] at hd ⊢; omega
        · have hp' := phiAux_true_le t
          simp [phiR, phiAux] at hp' hb ⊢; omega
        · simp only [List.replicate_zero, List.nil_append, spanR] at hsp ⊢; omega

/-- Unified `b'`-resolution loop for Case 4 of `eval_arK` (`1^{b'+1} :: 2 :: rest`, `k = m + 2`). -/
theorem resolve_on_1bkB
    {B : zB} {m : ℕ} {Rorig : List ℕ}
    (ih0 : ∀ (B' : zB) (cls' : Cls) (a0 : ℕ) (Rt : List ℕ),
      ClsOK cls' (List.replicate a0 1 ++ Rt) → cnt2R (List.replicate a0 1 ++ Rt) < cnt2R Rorig →
      Res0 B' cls' (List.replicate a0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ a0) +> ((0 : Fin 2) >> B')) (encRuns Rt)))
    (ihK_cnt : ∀ (B' : zB) (k' b0 : ℕ) (Rt : List ℕ),
      2 ≤ k' → IsNorm (List.replicate b0 1 ++ Rt) → (List.replicate b0 1 ++ Rt) ≠ [] →
      cnt2R (List.replicate b0 1 ++ Rt) < cnt2R Rorig →
      ResK B' k' (List.replicate b0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ b0) +> ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B'))) (encRuns Rt)))
    (ihK_lt : ∀ (k' : ℕ) (R' : List ℕ), 2 ≤ k' → k' < m + 2 → IsNorm R' → R' ≠ [] → cnt2R R' ≤ cnt2R Rorig →
      ResK B k' R' (cfgAR ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B)) (encRuns R')))
    (b : ℕ) :
    ∀ (sc : Cls) (Rsub : List ℕ) (ra0 : ℕ) (off : ℤ) (c0 : Cfg (Fin 2) (Fin 6)),
      ClsOK sc Rsub →
      cnt2R Rsub < cnt2R Rorig →
      ((sc = .ge2 ∧ off ≤ -10) ∨ (sc = .c112 ∧ off ≤ -6)) →
      ((ra0 : ℤ) + phiR Rsub ≤ phiR Rorig + off) →
      ((spanR Rsub : ℤ) + 2 * b ≤ spanR Rorig + ra0 - 1) →
      (c0 [src_tm]⊢⁺ cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B)))) (encRuns Rsub)) →
      ResK B (m + 2) Rorig c0 := by
  let Lbase := ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))
  induction b using Nat.strong_induction_on with
  | _ b ihB =>
    intro sc Rsub ra0 off c0 hsc hlt hoff hphi0 hsp0 hs0
    have hcall := ih0 ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) sc 0 Rsub hsc hlt
    simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hcall
    rcases hcall with ⟨ch, hch, hnone⟩ | ⟨e1, X1, ra1, hp1, hok1, hd1, hb1, hsp1⟩
    · exact Or.inl ⟨ch, hs0.trans hch, hnone⟩
    · have hs1 := hs0.trans hp1
      have hX1_norm : IsNorm X1 := hok1.1
      have hphi1 : ((ra0 + ra1 : ℕ) : ℤ) + phiR X1 ≤ phiR Rorig + (off + b0 sc e1) := by
        push_cast; omega
      have hsp1' : (spanR X1 : ℤ) + 2 * b + s0 e1 ≤ spanR Rorig + (ra0 + ra1 : ℕ) - 1 := by
        push_cast; omega
      cases e1 with
      | bl =>
        have hstep := step_bl_1bkB b m B (encRuns X1)
        let Z := normR ((2 * b) :: X1)
        have hZ_enc : encRuns Z = ((([1] : List (Fin 2)) ^ (2 * b)) +> ((0 : Fin 2) >> encRuns X1)) := by
          simp only [Z, encRuns_normR, encRuns]
        rw [← hZ_enc] at hstep
        refine resolve_fl_mB (ra0 + ra1) (hs1.trans hstep) (isNorm_normR _) ?_ ?_ ?_
        · simp only [Z, cnt2R_normR, cnt2R, d0] at hd1 ⊢; split_ifs <;> omega
        · have hpZ : phiAux true Z ≤ 10 + phiR X1 := by
            simp only [Z, phiAux_normR]
            cases b with
            | zero => simp [phiR, phiAux]
            | succ b' =>
              change phiAux true ((2 * b' + 2) :: X1) ≤ 10 + phiR X1
              simp [phiR, phiAux]; split_ifs <;> omega
          rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
        · have hn := spanR_normR_le ((2 * b) :: X1)
          simp only [Z, spanR, s0] at hn hsp1' ⊢; omega
      | fl1 =>
        have h1 := sweep_fl_10 b Lbase (encRuns X1)
        have h2 := st_fl_dl Lbase ((([1, 0] : List (Fin 2)) ^ b) +> encRuns X1)
        have h3 : (cfgDL ((0 : Fin 2) >> Lbase) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> encRuns X1))) [src_tm]⊢⁺
            cfgDL ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: (List.replicate (b + 1) 1 ++ X1))) := by
          have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          rw [hm1]
          simpa [encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
            st_dl_0_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))
              ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> encRuns X1))
        refine resolve_dl_predk (ra0 + ra1) (hs1.trans (h1.trans_plus (h2.trans h3))) (isNorm_replicate_one_append (b + 1) hX1_norm) ?_ ?_ ?_
        · simp only [cnt2R_replicate_one_append, d0] at hd1 ⊢; omega
        · have hp : phiR (List.replicate (b + 1) 1 ++ X1) ≤ phiR X1 + 4 := by
            rw [phiR, phiAux_replicate_one]; exact phiAux_true_le X1
          rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
        · simp only [spanR_append, spanR_replicate_one, s0] at hsp1' ⊢; omega
      | fl2 =>
        have h1 := sweep_fl_10 b Lbase (encRuns X1)
        have h2 := st_fl_dl Lbase ((([1, 0] : List (Fin 2)) ^ b) +> encRuns X1)
        have h3 : (cfgDL ((0 : Fin 2) >> Lbase) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> encRuns X1))) [src_tm]⊢⁺
            cfgDL ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: (List.replicate (b + 1) 1 ++ X1))) := by
          have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          rw [hm1]
          simpa [encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
            st_dl_0_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))
              ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> encRuns X1))
        refine resolve_dl_predk (ra0 + ra1) (hs1.trans (h1.trans_plus (h2.trans h3))) (isNorm_replicate_one_append (b + 1) hX1_norm) ?_ ?_ ?_
        · simp only [cnt2R_replicate_one_append, d0] at hd1 ⊢; omega
        · have hp : phiR (List.replicate (b + 1) 1 ++ X1) ≤ phiR X1 + 4 := by
            rw [phiR, phiAux_replicate_one]; exact phiAux_true_le X1
          rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
        · simp only [spanR_append, spanR_replicate_one, s0] at hsp1' ⊢; omega
      | dl0 =>
        have h1 := sweep_dl0_10 b Lbase (encRuns (0 :: X1))
        have h2 : (cfgDL ((0 : Fin 2) >> Lbase) ((([1, 0] : List (Fin 2)) ^ b) +> encRuns (0 :: X1))) [src_tm]⊢⁺
            cfgDL ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: (List.replicate b 1 ++ 0 :: X1))) := by
          have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          rw [hm1]
          simpa [encRuns, encRuns_replicate_one] using
            st_dl_0_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) ((([1, 0] : List (Fin 2)) ^ b) +> encRuns (0 :: X1))
        refine resolve_dl_predk (ra0 + ra1) (hs1.trans (h1.trans_plus h2))
            (isNorm_replicate_one_append b (isNorm_cons hX1_norm (Or.inl hok1.2))) ?_ ?_ ?_
        · simp [cnt2R_replicate_one_append, cnt2R, d0] at hd1 ⊢; omega
        · have hp : phiR (List.replicate b 1 ++ 0 :: X1) = phiR X1 := by
            cases b with | zero => simp [phiR, phiAux] | succ _ => simp only [phiR, phiAux_replicate_one]; simp [phiAux]
          rw [hp]; rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
        · simp only [spanR_append, spanR_replicate_one, spanR, s0] at hsp1' ⊢; omega
      | dl00_1 =>
        have hp_eq : phiAux true X1 = phiR X1 := phiAux_true_eq_of_head_ne_two hok1.2
        refine resolve_dl00_1_on_1bkB (ra0 + ra1) ihK_lt hs1 hX1_norm (by simp only [d0] at hd1; omega) ?_ (by simp only [s0] at hsp1'; omega)
        rw [hp_eq]; rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
      | dl00_1_2 =>
        have hp_le := phiAux_true_le X1
        refine resolve_dl00_1_on_1bkB (ra0 + ra1) ihK_lt hs1 hX1_norm (by simp only [d0] at hd1; omega) ?_ (by simp only [s0] at hsp1'; omega)
        rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
      | dl_ge3 =>
        rcases hok1.2 with ⟨c, Y, rfl⟩
        rcases b with _ | _ | b'
        · cases m with
          | zero =>
            refine Or.inr ⟨.dl2, 0 :: (c + 3) :: Y, ra0 + ra1, hs1, ⟨isNorm_cons hX1_norm (Or.inl (by simp)), trivial⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · have hp0 : phiR (0 :: (c + 3) :: Y) = phiR ((c + 3) :: Y) := by simp [phiR, phiAux]
              rw [hp0]; simp only [b2]
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hm3 : Lbase = ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
              simp only [Lbase, show m' + 1 + 2 = 3 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 m',
                BusyBeaver.listblank_append_right_assoc]; rfl
            rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs1
            have hlt_step : (exit0Cfg Lbase .dl_ge3 ((c + 3) :: Y)) [src_tm]⊢⁺
                cfgHalt ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B)) ((0 : Fin 2) >> (1 : Fin 2) >> encRuns (0 :: (c + 3) :: Y)) := by
              simp only [exit0Cfg]; rw [hm3]; exact st_dl_3_halt _ _
            exact Or.inl ⟨_, hs1.trans hlt_step, halt_isNone _ _⟩
        · have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ 1) +> Lbase) .dl_ge3 ((c + 3) :: Y)) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: (c + 3) :: Y)) := by
            simp only [exit0Cfg, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
            rw [hm1]; exact st_dl_1_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (0 :: (c + 3) :: Y))
          have hp_eq : phiR (1 :: (c + 3) :: Y) = phiR ((c + 3) :: Y) :=
            phiAux_true_eq_of_head_ne_two (by simp)
          cases m with
          | zero =>
            refine Or.inr ⟨.ar1, 1 :: (c + 3) :: Y, ra0 + ra1, hs1.trans hstep,
                ⟨isNorm_cons hX1_norm (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · rw [hp_eq]; rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi1 ⊢ <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hcnt : cnt2R (1 :: (c + 3) :: Y) < cnt2R Rorig := by
              simp [cnt2R, d0] at hd1 ⊢; omega
            have hrec := ihK_cnt B (m' + 2) 0 (1 :: (c + 3) :: Y) (by omega)
              (isNorm_cons hX1_norm (Or.inr (by omega))) (by simp) hcnt
            simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hrec
            rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
            · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
            · refine Or.inr ⟨e2, Y2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
              · omega
              · rw [hp_eq] at hb2; push_cast at hb2 ⊢
                rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
              · simp only [spanR, s0] at hsp1' hsp2 ⊢; push_cast; omega
        · have hstep1 : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (b' + 2)) +> Lbase) .dl_ge3 ((c + 3) :: Y)) [src_tm]⊢⁺
              cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (1 :: (c + 3) :: Y)) := by
            simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
              st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (0 :: (c + 3) :: Y))
          have hstep2 := step_ar0B_case2 1 c ((([1, 0] : List (Fin 2)) ^ b') +> Lbase) (encRuns Y)
          let Z := normR (1 :: 1 :: c :: Y)
          have hZ_enc : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase))
              ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y))) =
              cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (1 :: Z)) := by
            simp only [Z, encRuns, encRuns_normR]; rfl
          rw [hZ_enc] at hstep2
          have hZ_head : Z.head? ≠ some 2 := normR_cons_one_head_ne_two _
          have hZ_phi_eq : phiAux true Z = phiR Z := phiAux_true_eq_of_head_ne_two hZ_head
          refine resolve_dl00_1_on_1bkB (ra0 + ra1) ihK_lt (hs1.trans (hstep1.trans hstep2)) (isNorm_normR _) ?_ ?_ ?_
          · simp only [Z, cnt2R_normR, cnt2R, d0] at hd1 ⊢; split_ifs <;> omega
          · rw [hZ_phi_eq]; simp only [Z, phiR_normR]
            have hsub : phiR (1 :: 1 :: c :: Y) ≤ phiR ((c + 3) :: Y) + 6 := by
              cases c with
              | zero => simp [phiR, phiAux]
              | succ c' =>
                cases c' with
                | zero =>
                  have h := phiAux_true_le Y
                  change phiAux false (1 :: 1 :: 1 :: Y) ≤ phiR (4 :: Y) + 6
                  simp [phiR, phiAux] at h ⊢; omega
                | succ c'' =>
                  cases c'' with
                  | zero =>
                    change phiAux false (1 :: 1 :: 2 :: Y) ≤ phiR (5 :: Y) + 6
                    simp [phiR, phiAux]; omega
                  | succ _ => simp [phiR, phiAux]; split_ifs <;> omega
            rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
          · have hn := spanR_normR_le (1 :: 1 :: c :: Y)
            simp only [Z, spanR, s0] at hn hsp1' ⊢; omega
      | dl_ge7 =>
        rcases hok1.2 with ⟨c4, Y, rfl⟩
        rcases b with _ | _ | b'
        · cases m with
          | zero =>
            refine Or.inr ⟨.dl2, 0 :: (c4 + 7) :: Y, ra0 + ra1, hs1, ⟨isNorm_cons hX1_norm (Or.inl (by simp)), trivial⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · have hp0 : phiR (0 :: (c4 + 7) :: Y) = phiR ((c4 + 7) :: Y) := by simp [phiR, phiAux]
              rw [hp0]; simp only [b2]
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hm3 : Lbase = ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
              simp only [Lbase, show m' + 1 + 2 = 3 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 m',
                BusyBeaver.listblank_append_right_assoc]; rfl
            rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs1
            have hlt_step : (exit0Cfg Lbase .dl_ge7 ((c4 + 7) :: Y)) [src_tm]⊢⁺
                cfgHalt ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B)) ((0 : Fin 2) >> (1 : Fin 2) >> encRuns (0 :: (c4 + 7) :: Y)) := by
              simp only [exit0Cfg]; rw [hm3]; exact st_dl_3_halt _ _
            exact Or.inl ⟨_, hs1.trans hlt_step, halt_isNone _ _⟩
        · have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ 1) +> Lbase) .dl_ge7 ((c4 + 7) :: Y)) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: (c4 + 7) :: Y)) := by
            simp only [exit0Cfg, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
            rw [hm1]; exact st_dl_1_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (0 :: (c4 + 7) :: Y))
          have hp_eq : phiR (1 :: (c4 + 7) :: Y) = phiR ((c4 + 7) :: Y) :=
            phiAux_true_eq_of_head_ne_two (by simp)
          cases m with
          | zero =>
            refine Or.inr ⟨.ar1, 1 :: (c4 + 7) :: Y, ra0 + ra1, hs1.trans hstep,
                ⟨isNorm_cons hX1_norm (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · rw [hp_eq]; rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi1 ⊢ <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hcnt : cnt2R (1 :: (c4 + 7) :: Y) < cnt2R Rorig := by
              simp [cnt2R, d0] at hd1 ⊢; omega
            have hrec := ihK_cnt B (m' + 2) 0 (1 :: (c4 + 7) :: Y) (by omega)
              (isNorm_cons hX1_norm (Or.inr (by omega))) (by simp) hcnt
            simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hrec
            rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
            · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
            · refine Or.inr ⟨e2, Y2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
              · omega
              · rw [hp_eq] at hb2; push_cast at hb2 ⊢
                rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
              · simp only [spanR, s0] at hsp1' hsp2 ⊢; push_cast; omega
        · have hstep1 : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (b' + 2)) +> Lbase) .dl_ge7 ((c4 + 7) :: Y)) [src_tm]⊢⁺
              cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (1 :: (c4 + 7) :: Y)) := by
            simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
              st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (0 :: (c4 + 7) :: Y))
          have hstep2 := step_ar0B_case2 1 (c4 + 4) ((([1, 0] : List (Fin 2)) ^ b') +> Lbase) (encRuns Y)
          let Z := normR (1 :: 1 :: (c4 + 4) :: Y)
          have hZ_enc : cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase))
              ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ (c4 + 4)) +> ((0 : Fin 2) >> encRuns Y))) =
              cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (1 :: Z)) := by
            simp only [Z, encRuns, encRuns_normR]; rfl
          rw [hZ_enc] at hstep2
          have hZ_head : Z.head? ≠ some 2 := normR_cons_one_head_ne_two _
          have hZ_phi_eq : phiAux true Z = phiR Z := phiAux_true_eq_of_head_ne_two hZ_head
          refine resolve_dl00_1_on_1bkB (ra0 + ra1) ihK_lt (hs1.trans (hstep1.trans hstep2)) (isNorm_normR _) ?_ ?_ ?_
          · simp only [Z, cnt2R_normR, cnt2R, d0] at hd1 ⊢; split_ifs <;> omega
          · rw [hZ_phi_eq]; simp only [Z, phiR_normR]
            have hsub : phiR (1 :: 1 :: (c4 + 4) :: Y) ≤ phiR ((c4 + 7) :: Y) := by
              simp only [phiR, phiAux]
              have hmod : (c4 + 4) % 3 = (c4 + 7) % 3 := by omega
              split_ifs <;> omega
            rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
          · have hn := spanR_normR_le (1 :: 1 :: (c4 + 4) :: Y)
            simp only [Z, spanR, s0] at hn hsp1' ⊢; omega
      | dl =>
        rcases hok1.2 with ⟨Y, rfl⟩
        rcases b with _ | _ | b'
        · cases m with
          | zero =>
            refine Or.inr ⟨.dl2, 0 :: 1 :: Y, ra0 + ra1, hs1, ⟨isNorm_cons hX1_norm (Or.inl (by simp)), trivial⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · have hp0 : phiR (0 :: 1 :: Y) = phiR (1 :: Y) := by simp [phiR, phiAux]
              rw [hp0]; simp only [b2]
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hm3 : Lbase = ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
              simp only [Lbase, show m' + 1 + 2 = 3 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 m',
                BusyBeaver.listblank_append_right_assoc]; rfl
            rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs1
            have hlt_step : (exit0Cfg Lbase .dl (1 :: Y)) [src_tm]⊢⁺
                cfgHalt ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B)) ((0 : Fin 2) >> (1 : Fin 2) >> encRuns (0 :: 1 :: Y)) := by
              simp only [exit0Cfg]; rw [hm3]; exact st_dl_3_halt _ _
            exact Or.inl ⟨_, hs1.trans hlt_step, halt_isNone _ _⟩
        · have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ 1) +> Lbase) .dl (1 :: Y)) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: 1 :: Y)) := by
            simp only [exit0Cfg, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
            rw [hm1]; exact st_dl_1_1 _ (encRuns (0 :: 1 :: Y))
          cases m with
          | zero =>
            refine Or.inr ⟨.ar1, 1 :: 1 :: Y, ra0 + ra1, hs1.trans hstep,
                ⟨isNorm_cons hX1_norm (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · have hp11 : phiR (1 :: 1 :: Y) = phiR (1 :: Y) := rfl
              rw [hp11]; simp only [b2]
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hcnt : cnt2R (1 :: 1 :: Y) < cnt2R Rorig := by simp [cnt2R, d0] at hd1 ⊢; omega
            have hrec := ihK_cnt B (m' + 2) 0 (1 :: 1 :: Y) (by omega)
              (isNorm_cons hX1_norm (Or.inr (by omega))) (by simp) hcnt
            simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hrec
            rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
            · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
            · refine Or.inr ⟨e2, Y2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
              · omega
              · have hp11 : phiR (1 :: 1 :: Y) = phiR (1 :: Y) := rfl
                rw [hp11] at hb2; push_cast at hb2 ⊢
                rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
              · simp only [spanR, s0] at hsp1' hsp2 ⊢; push_cast; omega
        · -- Call 2b on `1 :: 1 :: Y` at `b'`!
          have hstep := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (0 :: 1 :: Y))
          have h11 : ClsOK .ge2 (1 :: 1 :: Y) := ⟨isNorm_cons hX1_norm (Or.inr (by omega)), by simp, by simp, ⟨Y, rfl⟩⟩
          have hcnt : cnt2R (1 :: 1 :: Y) < cnt2R Rorig := by simp [cnt2R, d0] at hd1 ⊢; omega
          have hoff' : off + b0 sc .dl ≤ -10 := by rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] <;> omega
          exact ihB b' (by omega) .ge2 (1 :: 1 :: Y) (ra0 + ra1) (off + b0 sc .dl) c0 h11 hcnt
            (Or.inl ⟨rfl, hoff'⟩) (by simpa [phiR, phiAux] using hphi1)
            (by simp only [spanR, s0] at hsp1' ⊢; omega)
            (by simpa [Lbase, exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using hs1.trans hstep)
      | ar2 =>
        cases b with
        | zero =>
          have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          have hstep : (exit0Cfg Lbase .ar2 X1) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: 1 :: X1)) := by
            simp only [exit0Cfg, encRuns]; rw [hm1]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
          rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs1
          cases m with
          | zero =>
            refine Or.inr ⟨.ar1, 1 :: 1 :: X1, ra0 + ra1, hs1.trans hstep,
                ⟨isNorm_replicate_one_append 2 hX1_norm, by simp⟩, ?_, ?_, ?_⟩
            · simp [cnt2R, d0, d2] at hd1 ⊢; omega
            · have hp11 : phiR (1 :: 1 :: X1) ≤ phiR X1 + 4 := phiAux_true_le X1
              simp only [b2]
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [spanR, s0, s2] at hsp1' ⊢; omega
          | succ m' =>
            have hcnt : cnt2R (1 :: 1 :: X1) < cnt2R Rorig := by simp [cnt2R, d0] at hd1 ⊢; omega
            have hrec := ihK_cnt B (m' + 2) 0 (1 :: 1 :: X1) (by omega)
              (isNorm_replicate_one_append 2 hX1_norm) (by simp) hcnt
            simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hrec
            rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
            · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
            · refine Or.inr ⟨e2, Y2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
              · omega
              · have hp11 : phiR (1 :: 1 :: X1) ≤ phiR X1 + 4 := phiAux_true_le X1
                push_cast at hb2 ⊢
                rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
              · simp only [spanR, s0] at hsp1' hsp2 ⊢; push_cast; omega
        | succ b' =>
          have hstep' : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) .ar2 X1) [src_tm]⊢⁺
              cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (1 :: 1 :: X1)) := by
            have hl : ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) =
                ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) := rfl
            have h1 := st_ar_2 ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) (encRuns X1)
            have h2 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase)) ((0 : Fin 2) >> encRuns X1)
            have h3 := st_cl_0 ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase)) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns X1)
            rw [hl] at h3
            have h4 := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns X1)
            exact h1.trans (h2.trans (h3.trans h4))
          have hcnt : cnt2R (1 :: 1 :: X1) < cnt2R Rorig := by simp [cnt2R, d0] at hd1 ⊢; omega
          rcases head_eq_two_or_ne X1 with ⟨xt, rfl⟩ | hx2
          · have h112 : ClsOK .c112 (1 :: 1 :: 2 :: xt) :=
              ⟨isNorm_replicate_one_append 2 hX1_norm, by simp, by simp, ⟨xt, rfl⟩⟩
            have hoff' : off + b0 sc .ar2 + 4 ≤ -6 := by
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] <;> omega
            exact ihB b' (by omega) .c112 (1 :: 1 :: 2 :: xt) (ra0 + ra1) (off + b0 sc .ar2 + 4) c0 h112 hcnt
              (Or.inr ⟨rfl, hoff'⟩)
              (by have hp := phiAux_true_le (2 :: xt); simp only [phiR, phiAux] at hp hphi1 ⊢; omega)
              (by simp only [spanR, s0] at hsp1' ⊢; omega) (hs1.trans hstep')
          · have hge2 : ClsOK .ge2 (1 :: 1 :: X1) :=
              ⟨isNorm_replicate_one_append 2 hX1_norm, by simp, by simp, ⟨X1, rfl⟩⟩
            have hoff' : off + b0 sc .ar2 ≤ -10 := by
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] <;> omega
            exact ihB b' (by omega) .ge2 (1 :: 1 :: X1) (ra0 + ra1) (off + b0 sc .ar2) c0 hge2 hcnt
              (Or.inl ⟨rfl, hoff'⟩)
              (by have hp := phiAux_true_eq_of_head_ne_two hx2; simp only [phiR, phiAux] at hp hphi1 ⊢; omega)
              (by simp only [spanR, s0] at hsp1' ⊢; omega) (hs1.trans hstep')
      | ar1 =>
        have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) .ar1 X1) [src_tm]⊢⁺
            cfgAR ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> Lbase) (encRuns X1) := by
          have hl : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b) +> Lbase)) =
              ((([1, 0] : List (Fin 2)) ^ (b + 1)) +> Lbase) := rfl
          rw [← hl]
          simpa [exit0Cfg, encRuns] using st_ar_1 ((([1, 0] : List (Fin 2)) ^ b) +> Lbase) (encRuns X1)
        have hcnt : cnt2R (List.replicate (b + 1) 1 ++ X1) < cnt2R Rorig := by
          simp only [cnt2R_replicate_one_append, d0] at hd1 ⊢; omega
        have hrec := ihK_cnt B (m + 2) (b + 1) X1 (by omega) (isNorm_replicate_one_append (b + 1) hX1_norm) (by simp) hcnt
        rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
        · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
        · refine Or.inr ⟨e2, Y2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
          · omega
          · have hp : phiR (List.replicate (b + 1) 1 ++ X1) ≤ phiR X1 + 4 := by
              rw [phiR, phiAux_replicate_one]; exact phiAux_true_le X1
            push_cast at hb2 ⊢
            rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
          · simp only [spanR_append, spanR_replicate_one, s0] at hsp1' hsp2 ⊢; push_cast; omega
      | dl00_0 =>
        cases b with
        | zero =>
          have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
          have hstep : (exit0Cfg Lbase .dl00_0 X1) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ (m + 3)) +> ((0 : Fin 2) >> B)) (encRuns X1) := by
            simp only [exit0Cfg, encRuns]; rw [hm1]
            have hst := st_dl_001_0 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns X1)
            have hl : ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) =
                ((([1] : List (Fin 2)) ^ (m + 3)) +> ((0 : Fin 2) >> B)) := by
              rw [show m + 3 = 2 + (m + 1) by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 2 (m + 1),
                  BusyBeaver.listblank_append_right_assoc]; rfl
            rw [hl] at hst; exact hst
          rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs1
          have hcnt : cnt2R X1 < cnt2R Rorig := by simp only [d0] at hd1; omega
          have hrec := ihK_cnt B (m + 3) 0 X1 (by omega) hX1_norm hok1.2 hcnt
          simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hrec
          rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
          · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
          · refine Or.inr ⟨e2, Y2, (ra0 + ra1) + ra2, (hs1.trans hstep).trans hp2, hok2, ?_, ?_, ?_⟩
            · omega
            · push_cast at hb2 ⊢; rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0] at hphi1 <;> omega
            · simp only [s0] at hsp1'; push_cast at hsp1' hsp2 ⊢; omega
        | succ b' =>
          have hstep : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) .dl00_0 X1) [src_tm]⊢⁺
              cfgAR ((([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase))) (encRuns X1) := by
            simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
              st_dl_001_0 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns X1)
          have hcnt_k : cnt2R X1 < cnt2R Rorig := by simp only [d0] at hd1; omega
          have hcallK := ihK_cnt ((([1, 0] : List (Fin 2)) ^ b') +> Lbase) 2 0 X1 (by omega) hX1_norm hok1.2 hcnt_k
          simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hcallK
          rcases hcallK with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, hd2, hb2, hsp2⟩
          · exact Or.inl ⟨ch, (hs1.trans hstep).trans hch, hnone⟩
          · have hs2 := (hs1.trans hstep).trans hp2
            have hY2_norm : IsNorm Y2 := hok2.1
            have hcnt2 : (cnt2R Y2 : ℤ) ≤ cnt2R Rorig - 1 := by rw [d2_eq_one] at hd2; simp only [d0] at hd1; omega
            have hphi2 : (((ra0 + ra1) + ra2 : ℕ) : ℤ) + phiR Y2 ≤ phiR Rorig + (off + b0 sc .dl00_0 + b2 e2) := by
              push_cast at hphi1 hb2 ⊢; omega
            have hsp2' : (spanR Y2 : ℤ) + 2 * b' + s2 e2 ≤ spanR Rorig + ((ra0 + ra1) + ra2 : ℕ) - 1 := by
              simp only [s0] at hsp1'; push_cast at hsp1' hsp2 ⊢; omega
            cases e2 with
            | dl00_1 =>
              have hp_le := phiAux_true_le Y2
              refine resolve_dl00_1_on_1bkB ((ra0 + ra1) + ra2) ihK_lt hs2 hY2_norm (by omega) ?_ (by simp only [s2] at hsp2'; omega)
              rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
            | fl =>
              have h1 := sweep_fl_10 b' Lbase (encRuns Y2)
              have h2 := st_fl_dl Lbase ((([1, 0] : List (Fin 2)) ^ b') +> encRuns Y2)
              have h3 : (cfgDL ((0 : Fin 2) >> Lbase) ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> encRuns Y2))) [src_tm]⊢⁺
                  cfgDL ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: (List.replicate (b' + 1) 1 ++ Y2))) := by
                have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
                rw [hm1]
                simpa [encRuns, encRuns_replicate_one, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
                  BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
                  st_dl_0_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))
                    ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> encRuns Y2))
              refine resolve_dl_predk ((ra0 + ra1) + ra2) (hs2.trans (h1.trans_plus (h2.trans h3))) (isNorm_replicate_one_append (b' + 1) hY2_norm) ?_ ?_ ?_
              · simp only [cnt2R_replicate_one_append]; omega
              · have hp : phiR (List.replicate (b' + 1) 1 ++ Y2) = phiR Y2 := by
                  rw [phiR, phiAux_replicate_one, phiAux_true_eq_of_head_ne_two hok2.2]
                rw [hp]; rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
              · simp only [spanR_append, spanR_replicate_one, s2] at hsp2' ⊢; omega
            | dl1 =>
              cases b' with
              | zero =>
                have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
                have hst : (exitKCfg Lbase .dl1 Y2) [src_tm]⊢⁺
                    cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (2 :: Y2)) := by
                  simp only [exitKCfg, encRuns]; rw [hm1]; exact st_dl_1_1 _ (encRuns (1 :: Y2))
                rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs2
                rcases m with _ | _ | m'
                · refine Or.inr ⟨.ar1, 2 :: Y2, (ra0 + ra1) + ra2, hs2.trans hst,
                      ⟨isNorm_cons hY2_norm (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
                  · simp [cnt2R, d2]; omega
                  · have hp2 : phiR (2 :: Y2) = 6 + phiR Y2 := by simp [phiR, phiAux]
                    rw [hp2]; simp only [b2]
                    rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                  · simp only [spanR, s2] at hsp2' ⊢; omega
                · have hst2 : (cfgAR ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (2 :: Y2))) [src_tm]⊢⁺
                      cfgAR ((1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (1 :: 1 :: Y2)) := by
                    simp only [encRuns]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
                  refine Or.inr ⟨.ar1, 1 :: 1 :: Y2, (ra0 + ra1) + ra2, hs2.trans (hst.trans hst2),
                      ⟨isNorm_replicate_one_append 2 hY2_norm, by simp⟩, ?_, ?_, ?_⟩
                  · simp [cnt2R, d2]; omega
                  · have hp11 : phiR (1 :: 1 :: Y2) ≤ phiR Y2 + 4 := phiAux_true_le Y2
                    simp only [b2]
                    rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                  · simp only [spanR, s2] at hsp2' ⊢; omega
                · have hst2 : (cfgAR ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) (encRuns (2 :: Y2))) [src_tm]⊢⁺
                      cfgAR ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: 1 :: Y2)) := by
                    have hm3 : ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) =
                        ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B))) := rfl
                    rw [hm3]; simp only [encRuns]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
                  have hrec := ihK_lt (m' + 2) (1 :: 1 :: Y2) (by omega) (by omega)
                    (isNorm_replicate_one_append 2 hY2_norm) (by simp) (by simp [cnt2R]; omega)
                  rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e3, Y3, ra3, hp3, hok3, hd3, hb3, hsp3⟩
                  · exact Or.inl ⟨ch, (hs2.trans (hst.trans hst2)).trans hch, hnone⟩
                  · refine Or.inr ⟨e3, Y3, ((ra0 + ra1) + ra2) + ra3, (hs2.trans (hst.trans hst2)).trans hp3, hok3, ?_, ?_, ?_⟩
                    · simp [cnt2R] at hd3; omega
                    · have hp11 : phiR (1 :: 1 :: Y2) ≤ phiR Y2 + 4 := phiAux_true_le Y2
                      push_cast at hb3 ⊢
                      rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                    · simp only [spanR, s2] at hsp2' hsp3 ⊢; push_cast; omega
              | succ b'' =>
                have hst1 : (exitKCfg ((([1, 0] : List (Fin 2)) ^ (b'' + 1)) +> Lbase) .dl1 Y2) [src_tm]⊢⁺
                    cfgBL ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> encRuns Y2)) := by
                  simp only [exitKCfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
                    BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons]
                  have ha := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase)) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns Y2)
                  have hb := step_ar0B_case3 ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase) (encRuns Y2)
                  exact ha.trans hb
                have hst2 := step_bl_1bkB b'' m B ((([1, 0] : List (Fin 2)) ^ 2) +> encRuns Y2)
                let Z := (2 * b'') :: (1 :: 1 :: Y2)
                have hZ_enc : encRuns Z = ((([1] : List (Fin 2)) ^ (2 * b'')) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> encRuns Y2))) := by
                  simp only [Z, encRuns]; rfl
                rw [← hZ_enc] at hst2
                refine resolve_fl_mB ((ra0 + ra1) + ra2) (hs2.trans (hst1.trans hst2))
                    (isNorm_cons (isNorm_replicate_one_append 2 hY2_norm) (Or.inl (by simp))) ?_ ?_ ?_
                · simp [Z, cnt2R]; split_ifs <;> omega
                · have hp := phiAux_true_le Y2
                  have hpZ : phiAux true Z ≤ 14 + phiR Y2 := by
                    cases b'' with
                    | zero => simp [Z, phiR, phiAux] at hp ⊢; omega
                    | succ k =>
                      change phiAux true ((2 * k + 2) :: 1 :: 1 :: Y2) ≤ 14 + phiR Y2
                      simp [phiR, phiAux] at hp ⊢; split_ifs <;> omega
                  rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                · simp only [Z, spanR, s2] at hsp2' ⊢; omega
            | dl2 =>
              let p1 := addHead1 Y2
              have hY' : IsNorm p1.1 := isNorm_addHead1 hY2_norm
              have hY'_enc : encRuns p1.1 = (1 : Fin 2) >> encRuns Y2 := encRuns_addHead1 Y2
              have hY'_sp : spanR p1.1 = spanR Y2 + 1 + p1.2 := spanR_addHead1 Y2
              have hY'_c2 : cnt2R p1.1 ≤ cnt2R Y2 + 1 := cnt2R_addHead1 Y2
              have hY'_ph : p1.2 + phiR p1.1 ≤ phiR Y2 + 6 := phiR_addHead1 Y2
              rcases b' with _ | _ | b''
              · have hst : (exitKCfg Lbase .dl2 Y2) [src_tm]⊢⁺ cfgDL Lbase (encRuns (1 :: p1.1)) := by
                  have h0 := st_dl_2_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns Y2)
                  rw [← hY'_enc] at h0
                  simpa [exitKCfg, Lbase, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list,
                    BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
                    BusyBeaver.listblank_append_nil] using h0
                rw [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hs2
                cases m with
                | zero =>
                  refine Or.inr ⟨.dl2, 1 :: p1.1, (ra0 + ra1) + ra2 + p1.2, hs2.trans hst,
                      ⟨isNorm_cons hY' (Or.inr (by omega)), trivial⟩, ?_, ?_, ?_⟩
                  · simp [cnt2R, d2]; omega
                  · have hp1 : phiR (1 :: p1.1) ≤ phiR p1.1 + 4 := phiAux_true_le p1.1
                    simp only [b2]; push_cast
                    rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                  · simp only [spanR, s2] at hsp2' ⊢; push_cast; omega
                | succ m' =>
                  have hm3 : Lbase = ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m') +> ((0 : Fin 2) >> B))) := by
                    simp only [Lbase, show m' + 1 + 2 = 3 + m' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 m',
                      BusyBeaver.listblank_append_right_assoc]; rfl
                  rw [hm3] at hst
                  exact Or.inl ⟨_, (hs2.trans hst).trans (st_dl_3_halt _ _), halt_isNone _ _⟩
              · have hm1 : Lbase = ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B))) := rfl
                have hst1 : (exitKCfg ((([1, 0] : List (Fin 2)) ^ 1) +> Lbase) .dl2 Y2) [src_tm]⊢⁺
                    cfgAR ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) (encRuns (2 :: p1.1)) := by
                  have ha := st_dl_2_1 ((0 : Fin 2) >> Lbase) (encRuns Y2)
                  rw [hm1] at ha
                  have hb := st_dl_1_1 ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> B)) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRuns Y2)
                  have hab := ha.trans hb
                  rw [← hY'_enc] at hab
                  simpa [exitKCfg, Lbase, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list,
                    BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
                    BusyBeaver.listblank_append_nil] using hab
                rcases m with _ | _ | m'
                · refine Or.inr ⟨.ar1, 2 :: p1.1, (ra0 + ra1) + ra2 + p1.2, hs2.trans hst1,
                      ⟨isNorm_cons hY' (Or.inr (by omega)), by simp⟩, ?_, ?_, ?_⟩
                  · simp [cnt2R, d2]; omega
                  · have hp2 : phiR (2 :: p1.1) = 6 + phiR p1.1 := by simp [phiR, phiAux]
                    rw [hp2]; simp only [b2]; push_cast
                    rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                  · simp only [spanR, s2] at hsp2' ⊢; push_cast; omega
                · have hst2 : (cfgAR ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (2 :: p1.1))) [src_tm]⊢⁺
                      cfgAR ((1 : Fin 2) >> (0 : Fin 2) >> B) (encRuns (1 :: 1 :: p1.1)) := by
                    simp only [encRuns]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
                  refine Or.inr ⟨.ar1, 1 :: 1 :: p1.1, (ra0 + ra1) + ra2 + p1.2, hs2.trans (hst1.trans hst2),
                      ⟨isNorm_replicate_one_append 2 hY', by simp⟩, ?_, ?_, ?_⟩
                  · simp [cnt2R, d2]; omega
                  · have hp11 : phiR (1 :: 1 :: p1.1) ≤ phiR p1.1 + 4 := phiAux_true_le p1.1
                    simp only [b2]; push_cast
                    rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                  · simp only [spanR, s2] at hsp2' ⊢; push_cast; omega
                · have hst2 : (cfgAR ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) (encRuns (2 :: p1.1))) [src_tm]⊢⁺
                      cfgAR ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B)) (encRuns (1 :: 1 :: p1.1)) := by
                    have hm3 : ((([1] : List (Fin 2)) ^ (m' + 3)) +> ((0 : Fin 2) >> B)) =
                        ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m' + 2)) +> ((0 : Fin 2) >> B))) := rfl
                    rw [hm3]; simp only [encRuns]; dsimp [HPow.hPow, List.replicate, List.flatten]; go_plus
                  have hrec := ihK_lt (m' + 2) (1 :: 1 :: p1.1) (by omega) (by omega)
                    (isNorm_replicate_one_append 2 hY') (by simp) (by simp [cnt2R]; omega)
                  rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e3, Y3, ra3, hp3, hok3, hd3, hb3, hsp3⟩
                  · exact Or.inl ⟨ch, (hs2.trans (hst1.trans hst2)).trans hch, hnone⟩
                  · refine Or.inr ⟨e3, Y3, ((ra0 + ra1) + ra2 + p1.2) + ra3, (hs2.trans (hst1.trans hst2)).trans hp3, hok3, ?_, ?_, ?_⟩
                    · simp [cnt2R] at hd3; omega
                    · have hp11 : phiR (1 :: 1 :: p1.1) ≤ phiR p1.1 + 4 := phiAux_true_le p1.1
                      push_cast at hb3 ⊢
                      rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                    · simp only [spanR, s2] at hsp2' hsp3 ⊢; push_cast; omega
              · have hst1 : (exitKCfg ((([1, 0] : List (Fin 2)) ^ (b'' + 2)) +> Lbase) .dl2 Y2) [src_tm]⊢⁺
                    cfgBL ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> encRuns p1.1)) := by
                  have ha := st_dl_2_1 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase)) (encRuns Y2)
                  have hb := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase)) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRuns Y2)
                  have hc := step_ar0B_case3 ((([1, 0] : List (Fin 2)) ^ b'') +> Lbase) ((1 : Fin 2) >> encRuns Y2)
                  have habc := ha.trans (hb.trans hc)
                  rw [← hY'_enc] at habc
                  simpa [exitKCfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list,
                    BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
                    BusyBeaver.listblank_append_nil] using habc
                have hst2 := step_bl_1bkB b'' m B ((([1, 0] : List (Fin 2)) ^ 2) +> encRuns p1.1)
                let Z := (2 * b'') :: (1 :: 1 :: p1.1)
                have hZ_enc : encRuns Z = ((([1] : List (Fin 2)) ^ (2 * b'')) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> encRuns p1.1))) := by
                  simp only [Z, encRuns]; rfl
                rw [← hZ_enc] at hst2
                refine resolve_fl_mB ((ra0 + ra1) + ra2 + p1.2) (hs2.trans (hst1.trans hst2))
                    (isNorm_cons (isNorm_replicate_one_append 2 hY') (Or.inl (by simp))) ?_ ?_ ?_
                · simp [Z, cnt2R]; split_ifs <;> omega
                · have hp := phiAux_true_le p1.1
                  have hpZ : phiAux true Z ≤ 14 + phiR p1.1 := by
                    cases b'' with
                    | zero => simp [Z, phiR, phiAux] at hp ⊢; omega
                    | succ k =>
                      change phiAux true ((2 * k + 2) :: 1 :: 1 :: p1.1) ≤ 14 + phiR p1.1
                      simp [phiR, phiAux] at hp ⊢; split_ifs <;> omega
                  push_cast
                  rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                · simp only [Z, spanR, s2] at hsp2' ⊢; push_cast; omega
            | ar1 =>
              have heq_cfg : exitKCfg ((([1, 0] : List (Fin 2)) ^ b') +> Lbase) .ar1 Y2 =
                  cfgAR ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) (encRuns Y2) := rfl
              rw [heq_cfg] at hs2
              have hcnt_y : cnt2R (List.replicate (b' + 1) 1 ++ Y2) < cnt2R Rorig := by
                simp only [cnt2R_replicate_one_append]; omega
              have hrec := ihK_cnt B (m + 2) (b' + 1) Y2 (by omega) (isNorm_replicate_one_append (b' + 1) hY2_norm) (by simp) hcnt_y
              rcases hrec with ⟨ch, hch, hnone⟩ | ⟨e3, Y3, ra3, hp3, hok3, hd3, hb3, hsp3⟩
              · exact Or.inl ⟨ch, hs2.trans hch, hnone⟩
              · refine Or.inr ⟨e3, Y3, ((ra0 + ra1) + ra2) + ra3, hs2.trans hp3, hok3, ?_, ?_, ?_⟩
                · simp only [cnt2R_replicate_one_append] at hd3; omega
                · have hp : phiR (List.replicate (b' + 1) 1 ++ Y2) ≤ phiR Y2 + 4 := by
                    rw [phiR, phiAux_replicate_one]; exact phiAux_true_le Y2
                  push_cast at hb3 ⊢
                  rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [b0, b2] at hphi2 <;> omega
                · simp only [spanR_append, spanR_replicate_one, s2] at hsp2' hsp3 ⊢; push_cast; omega

/-- Master mutual strong induction proving both `eval_ar0B` and `eval_arK` for ALL `R` and `k ≥ 2`. -/
theorem eval_ar0B_and_arK (N : ℕ) :
    (∀ (B : zB) (cls : Cls) (a0 : ℕ) (Rt : List ℕ),
      ClsOK cls (List.replicate a0 1 ++ Rt) → cnt2R (List.replicate a0 1 ++ Rt) = N →
      Res0 B cls (List.replicate a0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ a0) +> ((0 : Fin 2) >> B)) (encRuns Rt))) ∧
    (∀ (B : zB) (k b0 : ℕ) (Rt : List ℕ),
      2 ≤ k → IsNorm (List.replicate b0 1 ++ Rt) → (List.replicate b0 1 ++ Rt) ≠ [] →
      cnt2R (List.replicate b0 1 ++ Rt) = N →
      ResK B k (List.replicate b0 1 ++ Rt)
        (cfgAR ((([1, 0] : List (Fin 2)) ^ b0) +> ((([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> B))) (encRuns Rt))) := by
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    have ih0 : ∀ (B' : zB) (cls' : Cls) (a0 : ℕ) (Rt : List ℕ),
        ClsOK cls' (List.replicate a0 1 ++ Rt) → cnt2R (List.replicate a0 1 ++ Rt) < N →
        Res0 B' cls' (List.replicate a0 1 ++ Rt)
          (cfgAR ((([1, 0] : List (Fin 2)) ^ a0) +> ((0 : Fin 2) >> B')) (encRuns Rt)) :=
      fun B' cls' a0 Rt hok hlt => (ihN _ hlt).1 B' cls' a0 Rt hok rfl
    have ihK : ∀ (B' : zB) (k' b0 : ℕ) (Rt : List ℕ),
        2 ≤ k' → IsNorm (List.replicate b0 1 ++ Rt) → (List.replicate b0 1 ++ Rt) ≠ [] →
        cnt2R (List.replicate b0 1 ++ Rt) < N →
        ResK B' k' (List.replicate b0 1 ++ Rt)
          (cfgAR ((([1, 0] : List (Fin 2)) ^ b0) +> ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B'))) (encRuns Rt)) :=
      fun B' k' b0 Rt hk hn hne hlt => (ihN _ hlt).2 B' k' b0 Rt hk hn hne rfl
    constructor
    · -- Part A: `eval_ar0B`
      intro B cls a0 Rt hcls hN
      rcases hsp : splitLead1 Rt with ⟨p, rest⟩
      have hsp_spec := splitLead1_spec Rt
      rw [hsp] at hsp_spec
      dsimp only at hsp_spec
      obtain ⟨hRt, hsp_ne1⟩ := hsp_spec
      have hfull : List.replicate a0 1 ++ Rt = List.replicate (a0 + p) 1 ++ rest := by
        rw [hRt, ← List.append_assoc, ← List.replicate_add]
      have hsw : (cfgAR ((([1, 0] : List (Fin 2)) ^ a0) +> ((0 : Fin 2) >> B)) (encRuns Rt)) [src_tm]⊢*
          cfgAR ((([1, 0] : List (Fin 2)) ^ (a0 + p)) +> ((0 : Fin 2) >> B)) (encRuns rest) := by
        rw [hRt, encRuns_replicate_one]
        have hs := sweep_ar_10 p ((([1, 0] : List (Fin 2)) ^ a0) +> ((0 : Fin 2) >> B)) (encRuns rest)
        rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add, Nat.add_comm p a0] at hs
        exact hs
      rw [hfull] at hcls hN ⊢
      refine res0_prepend hsw ?_
      cases rest with
      | nil => exact eval_ar0B_base B cls (a0 + p) [] hcls (Or.inl rfl)
      | cons c t =>
        rcases c with _ | _ | _ | c'
        · cases t with
          | nil =>
            exfalso
            exact isNorm_of_replicate_one_append (a0 + p) hcls.1
          | cons r0 r1 => exact eval_ar0B_base B cls (a0 + p) (0 :: r0 :: r1) hcls (Or.inr (Or.inl ⟨r0, r1, rfl⟩))
        · exact absurd rfl hsp_ne1
        · cases ha : a0 + p with
          | zero =>
            rw [ha] at hcls
            exact eval_ar0B_base B cls 0 (2 :: t) hcls (Or.inr (Or.inr (Or.inr ⟨rfl, t, rfl⟩)))
          | succ a' =>
            -- Case 4: `1^{a'+1} :: 2 :: t`!
            rw [ha] at hcls hN
            have ht_norm : IsNorm t := isNorm_tail (isNorm_of_replicate_one_append (a' + 1) hcls.1)
            have hstep : (cfgAR ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) (encRuns (2 :: t))) [src_tm]⊢⁺
                cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) (encRuns (1 :: 1 :: t)) := by
              have h1 := st_ar_2 ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) (encRuns t)
              have h2 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B))) ((0 : Fin 2) >> encRuns t)
              have h3 := st_cl_0 ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B))) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns t)
              have hl : ((([1, 0] : List (Fin 2)) ^ (a' + 1)) +> ((0 : Fin 2) >> B)) =
                  ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) := rfl
              rw [hl] at h3
              have h4 := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> ((0 : Fin 2) >> B))) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns t)
              exact h1.trans (h2.trans (h3.trans h4))
            have hcnt_sub : cnt2R (1 :: 1 :: t) < cnt2R (List.replicate (a' + 1) 1 ++ 2 :: t) := by
              simp [cnt2R_replicate_one_append, cnt2R]
            have hphi_orig : phiR (List.replicate (a' + 1) 1 ++ 2 :: t) = 10 + phiR t := by
              rw [phiR, phiAux_replicate_one]; rfl
            have ha_c112 : cls = .c112 → a' = 1 := by
              intro hc; subst hc; rcases hcls.2.2.2 with ⟨u, hu⟩
              rcases a' with _ | _ | a''
              · simp [List.replicate_succ] at hu
              · rfl
              · simp [List.replicate_succ] at hu
            rcases head_eq_two_or_ne t with ⟨tt, rfl⟩ | ht2
            · have h112 : ClsOK .c112 (1 :: 1 :: 2 :: tt) :=
                ⟨isNorm_replicate_one_append 2 ht_norm, by simp, by simp, ⟨tt, rfl⟩⟩
              refine resolve_on_1a0B
                (fun B' c' a'0 Rt' hc' hl' => ih0 B' c' a'0 Rt' hc' (by omega))
                (fun B' k' b'0 Rt' hk' hn' hne' hl' => ihK B' k' b'0 Rt' hk' hn' hne' (by omega))
                a' .c112 (1 :: 1 :: 2 :: tt) 0 (-6) _ h112 hcnt_sub ?_ ?_ ?_ hstep
              · cases cls with
                | any | ge2 => exact Or.inl ⟨by decide, Or.inr ⟨rfl, by omega⟩⟩
                | c112 => exact Or.inr ⟨rfl, Or.inl ⟨ha_c112 rfl, Or.inr ⟨rfl, by omega⟩⟩⟩
              · rw [hphi_orig]; simp [phiR, phiAux]; omega
              · simp only [spanR_append, spanR_replicate_one, spanR]; omega
            · have hge2 : ClsOK .ge2 (1 :: 1 :: t) :=
                ⟨isNorm_replicate_one_append 2 ht_norm, by simp, by simp, ⟨t, rfl⟩⟩
              refine resolve_on_1a0B
                (fun B' c' a'0 Rt' hc' hl' => ih0 B' c' a'0 Rt' hc' (by omega))
                (fun B' k' b'0 Rt' hk' hn' hne' hl' => ihK B' k' b'0 Rt' hk' hn' hne' (by omega))
                a' .ge2 (1 :: 1 :: t) 0 (-10) _ hge2 hcnt_sub ?_ ?_ ?_ hstep
              · cases cls with
                | any | ge2 => exact Or.inl ⟨by decide, Or.inl ⟨rfl, by omega⟩⟩
                | c112 => exact Or.inr ⟨rfl, Or.inl ⟨ha_c112 rfl, Or.inl ⟨rfl, by omega⟩⟩⟩
              · rw [hphi_orig]
                have hp := phiAux_true_eq_of_head_ne_two ht2
                simp only [phiR, phiAux] at hp ⊢; omega
              · simp only [spanR_append, spanR_replicate_one, spanR]; omega
        · exact eval_ar0B_base B cls (a0 + p) ((c' + 3) :: t) hcls (Or.inr (Or.inr (Or.inl ⟨c', t, rfl⟩)))
    · -- Part B: `eval_arK` (inner strong induction on `k`)
      intro B k
      induction k using Nat.strong_induction_on with
      | _ k ihK_k =>
        intro b0 Rt hk hnorm hne hN
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rcases hsp : splitLead1 Rt with ⟨p, rest⟩
        have hsp_spec := splitLead1_spec Rt
        rw [hsp] at hsp_spec
        dsimp only at hsp_spec
        obtain ⟨hRt, hsp_ne1⟩ := hsp_spec
        have hfull : List.replicate b0 1 ++ Rt = List.replicate (b0 + p) 1 ++ rest := by
          rw [hRt, ← List.append_assoc, ← List.replicate_add]
        let Lbase := ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> B))
        have hsw : (cfgAR ((([1, 0] : List (Fin 2)) ^ b0) +> Lbase) (encRuns Rt)) [src_tm]⊢*
            cfgAR ((([1, 0] : List (Fin 2)) ^ (b0 + p)) +> Lbase) (encRuns rest) := by
          rw [hRt, encRuns_replicate_one]
          have hs := sweep_ar_10 p ((([1, 0] : List (Fin 2)) ^ b0) +> Lbase) (encRuns rest)
          rw [← BusyBeaver.listblank_append_right_assoc (([1, 0] : List (Fin 2)) ^ p) (([1, 0] : List (Fin 2)) ^ b0) Lbase,
              ← BusyBeaver.list_pow_add, Nat.add_comm p b0] at hs
          exact hs
        rw [hfull] at hnorm hne hN ⊢
        refine resK_prepend hsw ?_
        have ihK_lt_base : ∀ (k' b0' : ℕ) (Rt' : List ℕ), 2 ≤ k' → k' < m + 2 →
            IsNorm (List.replicate b0' 1 ++ Rt') → (List.replicate b0' 1 ++ Rt') ≠ [] →
            cnt2R (List.replicate b0' 1 ++ Rt') < cnt2R (List.replicate (b0 + p) 1 ++ rest) →
            ResK B k' (List.replicate b0' 1 ++ Rt')
              (cfgAR ((([1, 0] : List (Fin 2)) ^ b0') +> ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B))) (encRuns Rt')) :=
          fun k' b0' Rt' hk' _ hn' hne' hl' => ihK B k' b0' Rt' hk' hn' hne' (by omega)
        cases rest with
        | nil => exact eval_arK_base ihK_lt_base hnorm hne (Or.inl rfl)
        | cons c t =>
          rcases c with _ | _ | _ | c'
          · cases t with
            | nil =>
              exfalso
              exact isNorm_of_replicate_one_append (b0 + p) hnorm
            | cons r0 r1 => exact eval_arK_base ihK_lt_base hnorm hne (Or.inr (Or.inl ⟨r0, r1, rfl⟩))
          · exact absurd rfl hsp_ne1
          · cases hb : b0 + p with
            | zero =>
              rw [hb] at hnorm hne
              exact eval_arK_base (by rw [hb] at ihK_lt_base; exact ihK_lt_base) hnorm hne (Or.inr (Or.inr (Or.inr ⟨rfl, t, rfl⟩)))
            | succ b' =>
              rw [hb] at hnorm hne hN
              change cnt2R (List.replicate (b' + 1) 1 ++ 2 :: t) = N at hN
              have ht_norm : IsNorm t := isNorm_tail (isNorm_of_replicate_one_append (b' + 1) hnorm)
              have hstep : (cfgAR ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) (encRuns (2 :: t))) [src_tm]⊢⁺
                  cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) (encRuns (1 :: 1 :: t)) := by
                have h1 := st_ar_2 ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) (encRuns t)
                have h2 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase)) ((0 : Fin 2) >> encRuns t)
                have h3 := st_cl_0 ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase)) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns t)
                have hl : ((([1, 0] : List (Fin 2)) ^ (b' + 1)) +> Lbase) =
                    ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) := rfl
                rw [hl] at h3
                have h4 := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ b') +> Lbase)) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns t)
                exact h1.trans (h2.trans (h3.trans h4))
              have hcnt_sub : cnt2R (1 :: 1 :: t) < cnt2R (List.replicate (b' + 1) 1 ++ 2 :: t) := by
                simp [cnt2R_replicate_one_append, cnt2R]
              have hphi_orig : phiR (List.replicate (b' + 1) 1 ++ 2 :: t) = 10 + phiR t := by
                rw [phiR, phiAux_replicate_one]; rfl
              have ihK_lt_le : ∀ (k' : ℕ) (R' : List ℕ), 2 ≤ k' → k' < m + 2 → IsNorm R' → R' ≠ [] →
                  cnt2R R' ≤ cnt2R (List.replicate (b' + 1) 1 ++ 2 :: t) →
                  ResK B k' R' (cfgAR ((([1] : List (Fin 2)) ^ k') +> ((0 : Fin 2) >> B)) (encRuns R')) := by
                intro k' R' hk' hlt' hn' hne' hle'
                rcases Nat.eq_or_lt_of_le (by omega : cnt2R R' ≤ N) with heq | hltN
                · simpa [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using
                    ihK_k k' hlt' 0 R' hk' hn' hne' heq
                · simpa [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using
                    ihK B k' 0 R' hk' hn' hne' hltN
              rcases head_eq_two_or_ne t with ⟨tt, rfl⟩ | ht2
              · have h112 : ClsOK .c112 (1 :: 1 :: 2 :: tt) :=
                  ⟨isNorm_replicate_one_append 2 ht_norm, by simp, by simp, ⟨tt, rfl⟩⟩
                exact resolve_on_1bkB
                  (fun B' c' a'0 Rt' hc' hl' => ih0 B' c' a'0 Rt' hc' (by omega))
                  (fun B' k' b'0 Rt' hk' hn' hne' hl' => ihK B' k' b'0 Rt' hk' hn' hne' (by omega))
                  ihK_lt_le b' .c112 (1 :: 1 :: 2 :: tt) 0 (-6) _ h112 hcnt_sub
                  (Or.inr ⟨rfl, by omega⟩)
                  (by rw [hphi_orig]; simp [phiR, phiAux]; omega)
                  (by simp only [spanR_append, spanR_replicate_one, spanR]; omega) hstep
              · have hge2 : ClsOK .ge2 (1 :: 1 :: t) :=
                  ⟨isNorm_replicate_one_append 2 ht_norm, by simp, by simp, ⟨t, rfl⟩⟩
                exact resolve_on_1bkB
                  (fun B' c' a'0 Rt' hc' hl' => ih0 B' c' a'0 Rt' hc' (by omega))
                  (fun B' k' b'0 Rt' hk' hn' hne' hl' => ihK B' k' b'0 Rt' hk' hn' hne' (by omega))
                  ihK_lt_le b' .ge2 (1 :: 1 :: t) 0 (-10) _ hge2 hcnt_sub
                  (Or.inl ⟨rfl, by omega⟩)
                  (by rw [hphi_orig]; have hp := phiAux_true_eq_of_head_ne_two ht2; simp only [phiR, phiAux] at hp ⊢; omega)
                  (by simp only [spanR_append, spanR_replicate_one, spanR]; omega) hstep
          · exact eval_arK_base ihK_lt_base hnorm hne (Or.inr (Or.inr (Or.inl ⟨c', t, rfl⟩)))

/-! ### 6. List-Inductive Mod-1 Draining, `B = 1^A` Wall Loop & Global Closure -/

/-- Helper lemma connecting `evalCfg` directly to `cfgAR default`. -/
theorem evalCfg_eq_cfgAR (s : SegState) :
    evalCfg s =
      match s.1 with
      | .hub0 => cfgAR default ((([1, 0] : List (Fin 2)) ^ s.2.1) +> ((0 : Fin 2) >> encBlocks s.2.2))
      | .hub2 => cfgAR default ((([1, 0] : List (Fin 2)) ^ s.2.1) +> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks s.2.2))
      | .pump => cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ s.2.1) +> ((0 : Fin 2) >> encBlocks s.2.2))) := by
  rcases s with ⟨m, a, tail⟩
  cases m <;>
    simp only [evalCfg, cfgAR, segsR, evalSegmentedHalf, evalSegRegion, evalWordRun_blocksToFrames,
      BusyBeaver.zero_cons_default, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil,
      BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list]

/-- Multi-step reachability theorem inducting explicitly over `tail : List (ℕ × ℕ)`:
    drains leading `c % 3 = 1` blocks from `cfgAR default (([1,0]^a) +> encBlocks tail)`
    until hitting a `hub0` or `hub2` configuration with `a' ≥ a` and `blockSpan tail' ≤ blockSpan tail`. -/
theorem drainMod1_reaches (tail : List (ℕ × ℕ)) :
    ∀ a : ℕ, ∃ (m : SegMode) (a' : ℕ) (tail' : List (ℕ × ℕ)),
      (m = .hub0 ∨ m = .hub2) ∧
      a ≤ a' ∧ blockSpan tail' ≤ blockSpan tail ∧
      (cfgAR default ((([1, 0] : List (Fin 2)) ^ a) +> encBlocks tail)) [src_tm]⊢* evalCfg (m, a', tail') := by
  induction tail with
  | nil =>
    intro a
    refine ⟨.hub0, a, [], Or.inl rfl, le_rfl, le_rfl, ?_⟩
    rw [evalCfg_eq_cfgAR]; simp only [encBlocks, BusyBeaver.zero_cons_default]; exact ReachesStar.refl _ _
  | cons hd rest ih =>
    intro a
    rcases hd with ⟨b, c⟩
    have hmerge : cfgAR default ((([1, 0] : List (Fin 2)) ^ a) +> encBlocks ((b, c) :: rest)) =
        cfgAR default ((([1, 0] : List (Fin 2)) ^ (a + b)) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encBlocks rest))) := by
      simp only [encBlocks]
      rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
    rw [hmerge]
    let q := c / 3
    let rem := c % 3
    have hc : c = 3 * q + rem := by omega
    have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    have hdrain := hub_c3_iter q (a + b) rem ((0 : Fin 2) >> encBlocks rest)
    rw [← hc] at hdrain
    rcases hrem with hr | hr | hr
    · refine ⟨.hub0, a + b + 5 * q, rest, Or.inl rfl, by omega, by simp [blockSpan], ?_⟩
      rw [evalCfg_eq_cfgAR]; simpa [hr, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using hdrain
    · have hcollapse : cfgAR default ((([1, 0] : List (Fin 2)) ^ (a + b + 5 * q)) +> ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encBlocks rest))) =
          cfgAR default ((([1, 0] : List (Fin 2)) ^ (a + b + 5 * q + 1)) +> encBlocks rest) := by
        rw [BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) (a + b + 5 * q) 1, BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hr] at hdrain
      rw [hcollapse] at hdrain
      obtain ⟨m, a', tail', hm, ha', hsp', hst⟩ := ih (a + b + 5 * q + 1)
      exact ⟨m, a', tail', hm, by omega, by simp [blockSpan]; omega, hdrain.trans hst⟩
    · refine ⟨.hub2, a + b + 5 * q, rest, Or.inr rfl, by omega, by simp [blockSpan], ?_⟩
      rw [evalCfg_eq_cfgAR]
      simpa [hr, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
        BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using hdrain

/-- Draining `R : List ℕ` on `cfgAR default (([1,0]^M) +> encRuns R)` after `EXIT_FL`:
    either reaches `hub0` (immediately pumping to `.pump`) OR reaches `cfgAR default (([1,0]^M') +> encRuns (2 :: rest'))`
    with `M ≤ M'`, `spanR rest' + 3 ≤ spanR R`, and `phiR rest' + 4 ≤ phiR R`. -/
theorem drainFL_runs (R : List ℕ) :
    IsNorm R → ∀ M : ℕ,
      (∃ (M' : ℕ) (tail' : List ℕ), IsNorm tail' ∧ M ≤ M' ∧ spanR tail' ≤ spanR R ∧
        (cfgAR default ((([1, 0] : List (Fin 2)) ^ M) +> encRuns R)) [src_tm]⊢*
          cfgAR default ((([1, 0] : List (Fin 2)) ^ M') +> ((0 : Fin 2) >> encRuns tail'))) ∨
      (∃ (M' : ℕ) (rest' : List ℕ), IsNorm rest' ∧ M ≤ M' ∧ spanR rest' + 3 ≤ spanR R ∧
        phiR rest' + 4 ≤ phiR R ∧
        (cfgAR default ((([1, 0] : List (Fin 2)) ^ M) +> encRuns R)) [src_tm]⊢*
          cfgAR default ((([1, 0] : List (Fin 2)) ^ M') +> encRuns (2 :: rest'))) := by
  induction R with
  | nil =>
    intro _ M
    left; refine ⟨M, [], trivial, le_rfl, le_rfl, ?_⟩
    simp only [encRuns, BusyBeaver.zero_cons_default]; exact ReachesStar.refl _ _
  | cons x xs ih =>
    intro hnorm M
    have hxs_norm : IsNorm xs := isNorm_tail hnorm
    let q := x / 3
    let rem := x % 3
    have hx : x = 3 * q + rem := by omega
    have hdrain := hub_c3_iter q M rem ((0 : Fin 2) >> encRuns xs)
    rw [← hx] at hdrain
    have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem with hr | hr | hr
    · left
      refine ⟨M + 5 * q, xs, hxs_norm, by omega, by simp [spanR], ?_⟩
      simpa [encRuns, hr, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using hdrain
    · have hcoll : cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + 5 * q)) +> ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encRuns xs))) =
          cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + 5 * q + 1)) +> encRuns xs) := by
        rw [BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) (M + 5 * q) 1, BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hr] at hdrain; rw [hcoll] at hdrain
      rcases ih hxs_norm (M + 5 * q + 1) with ⟨M', tail', ht, hM, hsp, hst⟩ | ⟨M', rest', hrn, hM, hsp, hph, hst⟩
      · left; exact ⟨M', tail', ht, by omega, by simp [spanR]; omega, hdrain.trans hst⟩
      · right
        have hp_le : phiR xs ≤ phiR (x :: xs) := by
          rcases x with _ | _ | x''
          · omega
          · exact phiAux_false_le_true xs
          · simp only [phiR, phiAux]; split_ifs <;> omega
        exact ⟨M', rest', hrn, by omega, by simp [spanR]; omega, by omega, hdrain.trans hst⟩
    · right
      have hp_drop : phiR xs + 4 ≤ phiR (x :: xs) := by
        rcases x with _ | _ | _ | x3
        · omega
        · omega
        · change phiAux false xs + 4 ≤ phiAux false (2 :: xs)
          simp [phiAux]; omega
        · have hx5 : 5 ≤ x3 + 3 := by omega
          have hmod : (x3 + 3) % 3 = 2 := hr
          have hne2 : x3 + 3 ≠ 2 := by omega
          change phiAux false xs + 4 ≤ phiAux false ((x3 + 3) :: xs)
          simp [phiAux, hne2, hx5, hmod]; omega
      refine ⟨M + 5 * q, xs, hxs_norm, by omega, by simp [spanR]; omega, hp_drop, ?_⟩
      simpa [encRuns, hr, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
        BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using hdrain

/-- Wall constant `clsC`: `16` for `.ge2`, `12` for `.c112`. -/
def clsC : Cls → ℕ
  | .c112 => 12
  | _ => 16

/-- Postcondition of `wall_loop`: either halts or reaches a `.pump` state with exact amortized bounds. -/
def WallRes (A : ℕ) (cls : Cls) (R : List ℕ) (startCfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ c', (startCfg [src_tm]⊢⁺ c') ∧ (step src_tm c').isNone) ∨
  ∃ (cOut : ℕ) (tailOut : List (ℕ × ℕ)) (eaten ra : ℕ),
    (startCfg [src_tm]⊢⁺ evalCfg (.pump, cOut, tailOut)) ∧
    2 * eaten + ra ≤ phiR R + clsC cls ∧
    eaten ≤ A ∧
    2 * (A - eaten) + 1 ≤ cOut ∧
    blockSpan tailOut ≤ spanR R + 2 * eaten + ra + 8

/-- Helper: turning `cfgAR default ((1::0) ++ ([1]^c) +> (0 >> encRuns tail))` into `WallRes`. -/
theorem wallRes_of_pump_runs {A : ℕ} {cls : Cls} {R tail : List ℕ} {cOut : ℕ} (eaten ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (hs : c0 [src_tm]⊢⁺ cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ cOut) +> ((0 : Fin 2) >> encRuns tail))))
    (h1 : 2 * eaten + ra ≤ phiR R + clsC cls)
    (h2 : eaten ≤ A)
    (h3 : 2 * (A - eaten) + 1 ≤ cOut)
    (h4 : spanR tail ≤ spanR R + 2 * eaten + ra + 7) :
    WallRes A cls R c0 := by
  refine Or.inr ⟨cOut, runsToBlocks tail, eaten, ra, ?_, h1, h2, h3, ?_⟩
  · rw [evalCfg_eq_cfgAR, encBlocks_runsToBlocks]; exact hs
  · have hb := blockSpan_runsToBlocks tail; omega

/-- Helper: turning `cfgBL (([1,0]^M) +> default) (encRuns (0 :: X))` into `WallRes`. -/
theorem wallRes_of_bl_exit {A M : ℕ} {cls : Cls} {R X : List ℕ} (eaten ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (hs : c0 [src_tm]⊢⁺ cfgBL ((([1, 0] : List (Fin 2)) ^ M) +> default) (encRuns (0 :: X)))
    (hM : A - eaten ≤ M)
    (h1 : 2 * eaten + ra ≤ phiR R + clsC cls)
    (h2 : eaten ≤ A)
    (h4 : spanR X ≤ spanR R + 2 * eaten + ra + 7) :
    WallRes A cls R c0 := by
  have hbl : (cfgBL ((([1, 0] : List (Fin 2)) ^ M) +> default) (encRuns (0 :: X))) [src_tm]⊢⁺
      cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 1)) +> ((0 : Fin 2) >> encRuns X))) := by
    simpa [encRuns, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using
      hub_bl_exit M ((0 : Fin 2) >> encRuns X)
  exact wallRes_of_pump_runs eaten ra (hs.trans hbl) h1 h2 (by omega) h4

/-- Helper: turning `cfgAR default (([1,0]^M) +> ((0:Fin 2) >> encRuns X))` (a `hub0` state) into `WallRes`. -/
theorem wallRes_of_hub0_exit {A M : ℕ} {cls : Cls} {R X : List ℕ} (eaten ra : ℕ) {c0 : Cfg (Fin 2) (Fin 6)}
    (hs : c0 [src_tm]⊢⁺ cfgAR default ((([1, 0] : List (Fin 2)) ^ M) +> ((0 : Fin 2) >> encRuns X)))
    (hM : A - eaten ≤ M)
    (h1 : 2 * eaten + ra ≤ phiR R + clsC cls)
    (h2 : eaten ≤ A)
    (h4 : spanR X ≤ spanR R + 2 * eaten + ra + 7) :
    WallRes A cls R c0 := by
  have hc0 := hub_c0_step M (encRuns X)
  cases X with
  | nil =>
    have hr : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 3)) +> encRuns [])) =
        ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 3)) +> ((0 : Fin 2) >> encRuns []))) := by
      simp [encRuns, BusyBeaver.zero_cons_default]
    rw [hr] at hc0
    exact wallRes_of_pump_runs eaten ra (hs.trans hc0) h1 h2 (by omega) h4
  | cons x0 x1 =>
    have hr : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 3)) +> encRuns (x0 :: x1))) =
        ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * M + 3 + x0)) +> ((0 : Fin 2) >> encRuns x1))) := by
      simp only [encRuns, ← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
    rw [hr] at hc0
    exact wallRes_of_pump_runs eaten ra (hs.trans hc0) h1 h2 (by omega) (by simp only [spanR] at h4; omega)

/-- Master `B = 1^A` wall loop proved by strong induction on `W = phiR R + clsC cls`! -/
theorem wall_loop (W : ℕ) :
    ∀ (A : ℕ) (cls : Cls) (R : List ℕ),
      (cls = .ge2 ∨ cls = .c112) →
      ClsOK cls R →
      phiR R + clsC cls = W →
      phiR R + clsC cls + 40 ≤ 2 * A →
      WallRes A cls R (cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A) +> default)) (encRuns R)) := by
  induction W using Nat.strong_induction_on with
  | _ W ihW =>
    intro A cls R hcls_t hcls hW hA
    have hA_big : 20 ≤ A := by omega
    let wallB := (([1, 0] : List (Fin 2)) ^ A) +> (default : zB)
    have hev := (eval_ar0B_and_arK (cnt2R R)).1 wallB cls 0 R hcls rfl
    simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hev
    rcases hev with ⟨ch, hch, hnone⟩ | ⟨e, X, ra, hp, hok, _, hb, hsp⟩
    · exact Or.inl ⟨ch, hch, hnone⟩
    · -- Helper: re-enter `wall_loop` after `ar(1^{A'}, 2 :: Y)` (`eat_extra` already subtracted from `A`)
      have reenter_ar2 : ∀ (A' eat_tot ra_tot : ℕ) (Y : List ℕ) (c1 : Cfg (Fin 2) (Fin 6)),
          IsNorm Y →
          A - eat_tot ≤ A' →
          eat_tot + 1 ≤ A →
          1 ≤ A' →
          ((cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) [src_tm]⊢⁺ c1) →
          (c1 = cfgAR ((([1, 0] : List (Fin 2)) ^ A') +> default) (encRuns (2 :: Y))) →
          ((2 * (eat_tot + 1) + ra_tot : ℤ) + phiR Y + 16 ≤ W) →
          ((2 * (eat_tot + 1) + ra_tot : ℤ) + phiAux true Y + 12 ≤ W) →
          ((spanR Y : ℤ) ≤ spanR R + 2 * eat_tot + ra_tot - 2) →
          WallRes A cls R (cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) := by
        intro A' eat_tot ra_tot Y c1 hYn hA' heat1 hA'1 hc1 heq1 hW_ge2 hW_112 hspY
        subst heq1
        obtain ⟨A'', rfl⟩ : ∃ A'', A' = A'' + 1 := ⟨A' - 1, by omega⟩
        have hstep : (cfgAR ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default) (encRuns (2 :: Y))) [src_tm]⊢⁺
            cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A'') +> default)) (encRuns (1 :: 1 :: Y)) := by
          have h1 := st_ar_2 ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default) (encRuns Y)
          have h2 := st_bl_cl ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default)) ((0 : Fin 2) >> encRuns Y)
          have h3 := st_cl_0 ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default)) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns Y)
          have hl : ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> (default : zB)) =
              ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A'') +> default)) := rfl
          rw [hl] at h3
          have h4 := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A'') +> default)) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRuns Y)
          exact h1.trans (h2.trans (h3.trans h4))
        rcases head_eq_two_or_ne Y with ⟨yt, rfl⟩ | hy2
        · have h112 : ClsOK .c112 (1 :: 1 :: 2 :: yt) :=
            ⟨isNorm_replicate_one_append 2 hYn, by simp, by simp, ⟨yt, rfl⟩⟩
          have hp_eq : phiR (1 :: 1 :: 2 :: yt) = phiAux true (2 :: yt) := rfl
          have hWlt : phiR (1 :: 1 :: 2 :: yt) + clsC .c112 < W := by
            rw [hp_eq]; simp only [clsC] at hW_112 ⊢; omega
          have hA'' : phiR (1 :: 1 :: 2 :: yt) + clsC .c112 + 40 ≤ 2 * A'' := by
            rw [hp_eq]; simp only [clsC] at hW_112 ⊢; omega
          rcases ihW _ hWlt A'' .c112 (1 :: 1 :: 2 :: yt) (Or.inr rfl) h112 rfl hA'' with
            ⟨ch, hch, hnone⟩ | ⟨cO, tO, e2, r2, hp2, hb2, he2, hc2, hs2⟩
          · exact Or.inl ⟨ch, (hc1.trans hstep).trans hch, hnone⟩
          · have hbound_tot : 2 * (eat_tot + 1 + e2) + (ra_tot + r2) ≤ phiR R + clsC cls := by
              rw [hp_eq] at hb2; simp only [clsC] at hb2; omega
            refine Or.inr ⟨cO, tO, eat_tot + 1 + e2, ra_tot + r2, (hc1.trans hstep).trans hp2, hbound_tot, ?_, ?_, ?_⟩
            · omega
            · omega
            · simp only [spanR] at hs2 hspY ⊢; omega
        · have hge2 : ClsOK .ge2 (1 :: 1 :: Y) :=
            ⟨isNorm_replicate_one_append 2 hYn, by simp, by simp, ⟨Y, rfl⟩⟩
          have hp_eq : phiR (1 :: 1 :: Y) = phiR Y := phiAux_true_eq_of_head_ne_two hy2
          have hWlt : phiR (1 :: 1 :: Y) + clsC .ge2 < W := by
            rw [hp_eq]; simp only [clsC] at hW_ge2 ⊢; omega
          have hA'' : phiR (1 :: 1 :: Y) + clsC .ge2 + 40 ≤ 2 * A'' := by
            rw [hp_eq]; simp only [clsC] at hW_ge2 ⊢; omega
          rcases ihW _ hWlt A'' .ge2 (1 :: 1 :: Y) (Or.inl rfl) hge2 rfl hA'' with
            ⟨ch, hch, hnone⟩ | ⟨cO, tO, e2, r2, hp2, hb2, he2, hc2, hs2⟩
          · exact Or.inl ⟨ch, (hc1.trans hstep).trans hch, hnone⟩
          · have hbound_tot : 2 * (eat_tot + 1 + e2) + (ra_tot + r2) ≤ phiR R + clsC cls := by
              rw [hp_eq] at hb2; simp only [clsC] at hb2; omega
            refine Or.inr ⟨cO, tO, eat_tot + 1 + e2, ra_tot + r2, (hc1.trans hstep).trans hp2, hbound_tot, ?_, ?_, ?_⟩
            · omega
            · omega
            · simp only [spanR] at hs2 hspY ⊢; omega
      -- Helper: handle `cfgFL (([1,0]^M) +> default) (encRuns Z)` (`EXIT_FL`!)
      have handle_fl : ∀ (M eat_so ra_so : ℕ) (Z : List ℕ),
          IsNorm Z → A - eat_so ≤ M → eat_so + 1 ≤ A →
          ((cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) [src_tm]⊢⁺ cfgFL ((([1, 0] : List (Fin 2)) ^ M) +> default) (encRuns Z)) →
          ((2 * eat_so + ra_so : ℤ) + phiR Z ≤ W) →
          ((2 * eat_so + ra_so : ℤ) + phiR Z + 15 ≤ W) →
          ((spanR Z : ℤ) ≤ spanR R + 2 * eat_so + ra_so) →
          WallRes A cls R (cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) := by
        intro M eat_so ra_so Z hZn hM heat1 hfl hW_term hW_re hspZ
        have hfl_ex := hub_fl_exit M (encRuns Z)
        rcases drainFL_runs Z hZn (M + 4) with ⟨M', tail', ht', hM', hspt', hdr⟩ | ⟨M', rest', hrn', hM', hspr', hphr', hdr⟩
        · exact wallRes_of_hub0_exit eat_so ra_so (hfl.trans (hfl_ex.trans_star hdr)) (by omega) (by omega) (by omega) (by omega)
        · exact reenter_ar2 M' eat_so ra_so rest' _ hrn' (by omega) heat1 (by omega)
            (hfl.trans (hfl_ex.trans_star (hdr.trans (sweep_ar_10 M' default (encRuns (2 :: rest')))))) rfl (by omega)
            (by have := phiAux_true_le rest'; omega) (by omega)
      -- Helper: handle `cfgAR (([1,0]^M) +> default) (encRuns Z)` (`AR1` wall entry!)
      have handle_ar_wall : ∀ (M eat_so ra_so : ℕ) (Z : List ℕ),
          IsNorm Z → A - eat_so ≤ M → eat_so + 1 ≤ A → 1 ≤ M →
          ((cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) [src_tm]⊢⁺ cfgAR ((([1, 0] : List (Fin 2)) ^ M) +> default) (encRuns Z)) →
          ((2 * eat_so + ra_so : ℤ) + phiR Z + 16 ≤ W) →
          ((spanR Z : ℤ) ≤ spanR R + 2 * eat_so + ra_so - 1) →
          WallRes A cls R (cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) := by
        intro M eat_so ra_so Z hZn hM heat1 hM1 har hW_re hspZ
        rcases hsp : splitLead1 Z with ⟨p, rest⟩
        have hsp_spec := splitLead1_spec Z
        rw [hsp] at hsp_spec
        dsimp only at hsp_spec
        obtain ⟨hZ, hsp_ne1⟩ := hsp_spec
        have hsw : (cfgAR ((([1, 0] : List (Fin 2)) ^ M) +> default) (encRuns Z)) [src_tm]⊢*
            cfgAR ((([1, 0] : List (Fin 2)) ^ (M + p)) +> default) (encRuns rest) := by
          rw [hZ, encRuns_replicate_one]
          have hs := sweep_ar_10 p ((([1, 0] : List (Fin 2)) ^ M) +> default) (encRuns rest)
          rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add, Nat.add_comm p M] at hs; exact hs
        have hrest_norm : IsNorm rest := by
          rw [hZ] at hZn; exact isNorm_of_replicate_one_append p hZn
        have hsp_rest : spanR rest ≤ spanR Z := by
          rw [hZ, spanR_append, spanR_replicate_one]; omega
        cases rest with
        | nil =>
          have h0 : (cfgAR ((([1, 0] : List (Fin 2)) ^ (M + p)) +> default) default) [src_tm]⊢⁺
              cfgBL ((([1, 0] : List (Fin 2)) ^ (M + p + 1)) +> default) (encRuns (0 :: [])) := by
            have hst := st_ar_0 ((([1, 0] : List (Fin 2)) ^ (M + p)) +> default) default
            simpa [encRuns, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default] using hst
          exact wallRes_of_bl_exit eat_so ra_so (har.trans (hsw.trans_plus h0)) (by omega) (by omega) (by omega) (by simp [spanR])
        | cons c t =>
          have ht_norm : IsNorm t := isNorm_tail hrest_norm
          rcases c with _ | _ | _ | c'
          · have h0 := st_ar_0 ((([1, 0] : List (Fin 2)) ^ (M + p)) +> default) (encRuns t)
            have hbl := hub_bl_exit (M + p + 1) (encRuns t)
            cases t with
            | nil =>
              have hr : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (M + p + 1) + 1)) +> encRuns [])) =
                  ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (M + p + 1) + 1)) +> ((0 : Fin 2) >> encRuns []))) := by
                simp [encRuns, BusyBeaver.zero_cons_default]
              rw [hr] at hbl
              exact wallRes_of_pump_runs eat_so ra_so (har.trans (hsw.trans_plus (h0.trans hbl))) (by omega) (by omega) (by omega) (by simp [spanR])
            | cons t0 t1 =>
              have hr : ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (M + p + 1) + 1)) +> encRuns (t0 :: t1))) =
                  ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (M + p + 1) + 1 + t0)) +> ((0 : Fin 2) >> encRuns t1))) := by
                simp only [encRuns, ← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
              rw [hr] at hbl
              exact wallRes_of_pump_runs eat_so ra_so (har.trans (hsw.trans_plus (h0.trans hbl))) (by omega) (by omega) (by omega)
                (by simp only [spanR] at hsp_rest; omega)
          · exact absurd rfl hsp_ne1
          · have hp_2 : phiR t + 6 ≤ phiR Z := by
              rw [hZ]; cases p with
              | zero => simp [phiR, phiAux]; omega
              | succ _ => simp only [phiR]; rw [phiAux_replicate_one]; simp [phiAux]; omega
            have hsp_t : spanR t + 3 ≤ spanR Z := by simp only [spanR] at hsp_rest; omega
            exact reenter_ar2 (M + p) eat_so ra_so t _ ht_norm (by omega) heat1 (by omega)
              (har.trans_star hsw) rfl (by omega) (by have := phiAux_true_le t; omega) (by omega)
          · have hsp3 : encRuns ((c' + 3) :: t) =
                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ c') +> ((0 : Fin 2) >> encRuns t))) := by
              simp only [encRuns, show c' + 3 = 3 + c' by omega, BusyBeaver.list_pow_add ([1] : List (Fin 2)) 3 c',
                BusyBeaver.listblank_append_right_assoc]; rfl
            have h3 : (cfgAR ((([1, 0] : List (Fin 2)) ^ (M + p)) +> default) (encRuns ((c' + 3) :: t))) [src_tm]⊢⁺
                cfgFL ((([1, 0] : List (Fin 2)) ^ (M + p + 1)) +> default) ((([1] : List (Fin 2)) ^ c') +> ((0 : Fin 2) >> encRuns t)) := by
              rw [hsp3]; exact st_ar_3 ((([1, 0] : List (Fin 2)) ^ (M + p)) +> default) _
            have hfl_ex := hub_fl_exit (M + p + 1) ((([1] : List (Fin 2)) ^ c') +> ((0 : Fin 2) >> encRuns t))
            let q := c' / 3
            let rem := c' % 3
            have hc' : c' = 3 * q + rem := by omega
            have hdrain := hub_c3_iter q (M + p + 5) rem ((0 : Fin 2) >> encRuns t)
            rw [← hc'] at hdrain
            have hreach_rem : (cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) [src_tm]⊢⁺
                cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + p + 5 + 5 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> ((0 : Fin 2) >> encRuns t))) :=
              har.trans (hsw.trans_plus ((h3.trans hfl_ex).trans_star hdrain))
            have hZ_eq : phiR Z = phiR ((c' + 3) :: t) := by
              rw [hZ]; cases p with | zero => rfl | succ _ => rw [phiR, phiAux_replicate_one]; rfl
            have hsp_t : spanR t + 4 ≤ spanR Z := by simp only [spanR] at hsp_rest; omega
            have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
            rcases hrem with hr | hr | hr
            · rw [hr, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hreach_rem
              exact wallRes_of_hub0_exit eat_so ra_so hreach_rem (by omega) (by omega) (by omega) (by omega)
            · have hcoll : cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + p + 5 + 5 * q)) +> ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encRuns t))) =
                  cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + p + 5 + 5 * q + 1)) +> encRuns t) := by
                rw [BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) (M + p + 5 + 5 * q) 1, BusyBeaver.listblank_append_right_assoc]; rfl
              rw [hr, hcoll] at hreach_rem
              have hp_t : phiR t ≤ phiR Z := by
                rw [hZ_eq]; simp [phiR, phiAux]
              rcases drainFL_runs t ht_norm (M + p + 5 + 5 * q + 1) with ⟨M', tail', ht', hM', hspt', hdr⟩ | ⟨M', rest', hrn', hM', hspr', hphr', hdr⟩
              · exact wallRes_of_hub0_exit eat_so ra_so (hreach_rem.trans_star hdr) (by omega) (by omega) (by omega) (by omega)
              · exact reenter_ar2 M' eat_so ra_so rest' _ hrn' (by omega) heat1 (by omega)
                  (hreach_rem.trans_star (hdr.trans (sweep_ar_10 M' default (encRuns (2 :: rest'))))) rfl (by omega)
                  (by have := phiAux_true_le rest'; omega) (by omega)
            · have hp_t : phiR t + 4 ≤ phiR Z := by
                rw [hZ_eq]
                have hx5 : 5 ≤ c' + 3 := by omega
                have hmod : (c' + 3) % 3 = 2 := by omega
                have hne2 : c' + 3 ≠ 2 := by omega
                change phiAux false t + 4 ≤ phiAux false ((c' + 3) :: t)
                simp [phiAux, hne2, hx5, hmod]; omega
              have hr2 : cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + p + 5 + 5 * q)) +> ((([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> encRuns t))) =
                  cfgAR default ((([1, 0] : List (Fin 2)) ^ (M + p + 5 + 5 * q)) +> encRuns (2 :: t)) := rfl
              rw [hr, hr2] at hreach_rem
              exact reenter_ar2 (M + p + 5 + 5 * q) eat_so ra_so t _ ht_norm (by omega) heat1 (by omega)
                (hreach_rem.trans_star (sweep_ar_10 (M + p + 5 + 5 * q) default (encRuns (2 :: t)))) rfl (by omega)
                (by have := phiAux_true_le t; omega) (by omega)
      -- Helper for `dl_ge3` and `dl_ge7` exits on `wallB`:
      have handle_dl_ge_wall : ∀ (c : ℕ) (Y : List ℕ),
          ((cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) [src_tm]⊢⁺ cfgDL wallB (encRuns (0 :: (c + 3) :: Y))) →
          ((ra : ℤ) + phiR ((c + 3) :: Y) ≤ W - 10) →
          ((spanR ((c + 3) :: Y) : ℤ) - 2 ≤ spanR R + ra) →
          WallRes A cls R (cfgAR ((0 : Fin 2) >> wallB) (encRuns R)) := by
        intro c Y hdl_ge hb_ge hsp_ge
        obtain ⟨A', hAeq⟩ : ∃ A', A = A' + 5 := ⟨A - 5, by omega⟩
        have hwall : wallB = ((([1, 0] : List (Fin 2)) ^ (A' + 5)) +> default) := by
          simp only [wallB, hAeq]
        have h1 : (cfgDL wallB (encRuns (0 :: (c + 3) :: Y))) [src_tm]⊢⁺
            cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A' + 3)) +> default)) (encRuns (1 :: (c + 3) :: Y)) := by
          rw [hwall]
          simpa [encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
            st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A' + 3)) +> default)) (encRuns (0 :: (c + 3) :: Y))
        have h2 := step_ar0B_case2 1 c ((([1, 0] : List (Fin 2)) ^ (A' + 3)) +> default) (encRuns Y)
        have h3 := step_dl00_1_on_1aB_ge3 A' default ((([1, 0] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y)))
        have h23 : (cfgDL ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A' + 3)) +> default))
            ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y)))) [src_tm]⊢⁺
            cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default) (encRuns (0 :: (List.replicate 6 1 ++ c :: Y))) := by
          have heq : ((([1, 0] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y))) =
              ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y)))) := rfl
          rw [heq]
          have hfin : cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default)
              ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> ((([1, 0] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encRuns Y))))) =
              cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default) (encRuns (0 :: (List.replicate 6 1 ++ c :: Y))) := by
            simp only [encRuns, encRuns_replicate_one, ← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]; rfl
          rw [← hfin]; exact h3
        refine wallRes_of_bl_exit 5 ra (hdl_ge.trans (h1.trans (h2.trans h23))) (by omega) (by omega) (by omega) ?_
        simp only [spanR_append, spanR_replicate_one, spanR] at hsp_ge ⊢; omega
      -- Now dispatch all 12 exits of `eval_ar0B` on `wallB = ([1, 0]^A) +> default`!
      cases e with
      | bl =>
        refine wallRes_of_bl_exit 0 ra hp (by omega) ?_ (by omega) ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | dl0 =>
        obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
        have hdl : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (A' + 1)) +> default) .dl0 X) [src_tm]⊢⁺
            cfgAR default ((([1, 0] : List (Fin 2)) ^ (A' + 4)) +> ((0 : Fin 2) >> encRuns X)) := by
          simpa [exit0Cfg, encRuns, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] using
            hub_dl0_exit A' ((0 : Fin 2) >> encRuns X)
        refine wallRes_of_hub0_exit 0 ra (hp.trans hdl) (by omega) ?_ (by omega) ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | dl00_1 =>
        obtain ⟨A', rfl⟩ : ∃ A', A = A' + 3 := ⟨A - 3, by omega⟩
        have hst := step_dl00_1_on_1aB_ge3 A' default (encRuns X)
        have hbl : cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)) =
            cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default) (encRuns (0 :: (List.replicate 4 1 ++ X))) := by
          simp only [encRuns, encRuns_replicate_one, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]
        rw [hbl] at hst
        refine wallRes_of_bl_exit 3 ra (hp.trans hst) (by omega) ?_ (by omega) ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [spanR_append, spanR_replicate_one, s0] at hsp ⊢; omega
      | dl00_1_2 =>
        obtain ⟨A', rfl⟩ : ∃ A', A = A' + 3 := ⟨A - 3, by omega⟩
        have hst := step_dl00_1_on_1aB_ge3 A' default (encRuns X)
        have hbl : cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns X)) =
            cfgBL ((([1, 0] : List (Fin 2)) ^ A') +> default) (encRuns (0 :: (List.replicate 4 1 ++ X))) := by
          simp only [encRuns, encRuns_replicate_one, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]
        rw [hbl] at hst
        refine wallRes_of_bl_exit 3 ra (hp.trans hst) (by omega) ?_ (by omega) ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [spanR_append, spanR_replicate_one, s0] at hsp ⊢; omega
      | dl_ge3 =>
        rcases hok.2 with ⟨c, Y, rfl⟩
        refine handle_dl_ge_wall c Y hp ?_ ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | dl_ge7 =>
        rcases hok.2 with ⟨c4, Y, rfl⟩
        refine handle_dl_ge_wall (c4 + 4) Y hp ?_ ?_
        · rw [show c4 + 4 + 3 = c4 + 7 by omega]
          rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · rw [show c4 + 4 + 3 = c4 + 7 by omega]
          simp only [s0] at hsp; omega
      | fl1 =>
        refine handle_fl A 0 ra X hok.1 (by omega) (by omega) hp ?_ ?_ ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | fl2 =>
        refine handle_fl A 0 ra X hok.1 (by omega) (by omega) hp ?_ ?_ ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | ar2 =>
        refine reenter_ar2 A 0 ra X _ hok.1 (by omega) (by omega) (by omega) hp rfl ?_ ?_ ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · have := phiAux_true_le X
          rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | dl =>
        rcases hok.2 with ⟨Y, rfl⟩
        obtain ⟨A', rfl⟩ : ∃ A', A = A' + 2 := ⟨A - 2, by omega⟩
        have h1 : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (A' + 2)) +> default) .dl (1 :: Y)) [src_tm]⊢⁺
            cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A') +> default)) (encRuns (1 :: 1 :: Y)) := by
          simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
            st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A') +> default)) (encRuns (0 :: 1 :: Y))
        have hge2 : ClsOK .ge2 (1 :: 1 :: Y) := ⟨isNorm_cons hok.1 (Or.inr (by omega)), by simp, by simp, ⟨Y, rfl⟩⟩
        have hp_eq : phiR (1 :: 1 :: Y) = phiR (1 :: Y) := rfl
        have hWlt : phiR (1 :: 1 :: Y) + clsC .ge2 < W := by
          rw [hp_eq]; rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        have hA' : phiR (1 :: 1 :: Y) + clsC .ge2 + 40 ≤ 2 * A' := by
          rw [hp_eq]; rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW hA ⊢ <;> omega
        rcases ihW _ hWlt A' .ge2 (1 :: 1 :: Y) (Or.inl rfl) hge2 rfl hA' with
          ⟨ch, hch, hnone⟩ | ⟨cO, tO, e2, r2, hp2, hb2, he2, hc2, hs2⟩
        · exact Or.inl ⟨ch, (hp.trans h1).trans hch, hnone⟩
        · have hbound_tot : 2 * (2 + e2) + (ra + r2) ≤ phiR R + clsC cls := by
            rw [hp_eq] at hb2; rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hb2 hW ⊢ <;> omega
          refine Or.inr ⟨cO, tO, 2 + e2, ra + r2, (hp.trans h1).trans hp2, hbound_tot, ?_, ?_, ?_⟩
          · omega
          · omega
          · simp only [spanR, s0] at hsp hs2 ⊢; omega
      | ar1 =>
        have h1 : (exit0Cfg wallB .ar1 X) [src_tm]⊢⁺
            cfgAR ((([1, 0] : List (Fin 2)) ^ (A + 1)) +> default) (encRuns X) := by
          simpa [exit0Cfg, wallB, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using st_ar_1 wallB (encRuns X)
        refine handle_ar_wall (A + 1) 0 ra X hok.1 (by omega) (by omega) (by omega) (hp.trans h1) ?_ ?_
        · rcases hcls_t with rfl | rfl <;> simp only [b0, clsC] at hb hW ⊢ <;> omega
        · simp only [s0] at hsp; omega
      | dl00_0 =>
        obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
        have h1 : (exit0Cfg ((([1, 0] : List (Fin 2)) ^ (A' + 1)) +> default) .dl00_0 X) [src_tm]⊢⁺
            cfgAR ((([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A') +> default))) (encRuns X) := by
          simpa [exit0Cfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.cons_append_list,
            BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons] using
            st_dl_001_0 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ A') +> default)) (encRuns X)
        have hcallK := (eval_ar0B_and_arK (cnt2R X)).2 ((([1, 0] : List (Fin 2)) ^ A') +> default) 2 0 X (by omega) hok.1 hok.2 rfl
        simp only [List.replicate_zero, List.nil_append, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil] at hcallK
        rcases hcallK with ⟨ch, hch, hnone⟩ | ⟨e2, Y2, ra2, hp2, hok2, _, hb2, hsp2⟩
        · exact Or.inl ⟨ch, (hp.trans h1).trans hch, hnone⟩
        · have hs2 := (hp.trans h1).trans hp2
          have hphi_tot : ((ra + ra2 : ℕ) : ℤ) + phiR Y2 ≤ phiR R + b0 cls .dl00_0 + b2 e2 := by
            push_cast at hb hb2 ⊢; omega
          have hsp_tot : (spanR Y2 : ℤ) + s2 e2 ≤ spanR R + (ra + ra2 : ℕ) + 2 := by
            simp only [s0] at hsp; push_cast at hsp hsp2 ⊢; omega
          cases e2 with
          | dl00_1 =>
            obtain ⟨A'', rfl⟩ : ∃ A'', A' = A'' + 3 := ⟨A' - 3, by omega⟩
            have hst := step_dl00_1_on_1aB_ge3 A'' default (encRuns Y2)
            have hbl : cfgBL ((([1, 0] : List (Fin 2)) ^ A'') +> default) ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 4) +> encRuns Y2)) =
                cfgBL ((([1, 0] : List (Fin 2)) ^ A'') +> default) (encRuns (0 :: (List.replicate 4 1 ++ Y2))) := by
              simp only [encRuns, encRuns_replicate_one, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]
            rw [hbl] at hst
            refine wallRes_of_bl_exit 4 (ra + ra2) (hs2.trans hst) (by omega) ?_ (by omega) ?_
            · rcases hcls_t with rfl | rfl <;> simp only [b0, b2, clsC] at hphi_tot hW ⊢ <;> omega
            · simp only [spanR_append, spanR_replicate_one, s2] at hsp_tot ⊢; omega
          | fl =>
            refine handle_fl A' 1 (ra + ra2) Y2 hok2.1 (by omega) (by omega) hs2 ?_ ?_ ?_
            · rcases hcls_t with rfl | rfl <;> simp only [b0, b2, clsC] at hphi_tot hW ⊢ <;> omega
            · rcases hcls_t with rfl | rfl <;> simp only [b0, b2, clsC] at hphi_tot hW ⊢ <;> omega
            · simp only [s2] at hsp_tot; omega
          | dl1 =>
            obtain ⟨A'', rfl⟩ : ∃ A'', A' = A'' + 2 := ⟨A' - 2, by omega⟩
            have hst1 : (exitKCfg ((([1, 0] : List (Fin 2)) ^ (A'' + 2)) +> default) .dl1 Y2) [src_tm]⊢⁺
                cfgBL ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default) (encRuns (0 :: (1 :: 1 :: Y2))) := by
              simp only [exitKCfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
                BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
              have ha := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default)) ((1 : Fin 2) >> (0 : Fin 2) >> encRuns Y2)
              have hb := step_ar0B_case3 ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default) (encRuns Y2)
              exact ha.trans hb
            refine wallRes_of_bl_exit 2 (ra + ra2) (hs2.trans hst1) (by omega) ?_ (by omega) ?_
            · rcases hcls_t with rfl | rfl <;> simp only [b0, b2, clsC] at hphi_tot hW ⊢ <;> omega
            · simp only [spanR, s2] at hsp_tot ⊢; omega
          | dl2 =>
            obtain ⟨A'', rfl⟩ : ∃ A'', A' = A'' + 3 := ⟨A' - 3, by omega⟩
            let p1 := addHead1 Y2
            have hY'_enc : encRuns p1.1 = (1 : Fin 2) >> encRuns Y2 := encRuns_addHead1 Y2
            have hY'_sp : spanR p1.1 = spanR Y2 + 1 + p1.2 := spanR_addHead1 Y2
            have hY'_ph : p1.2 + phiR p1.1 ≤ phiR Y2 + 6 := phiR_addHead1 Y2
            have hst1 : (exitKCfg ((([1, 0] : List (Fin 2)) ^ (A'' + 3)) +> default) .dl2 Y2) [src_tm]⊢⁺
                cfgBL ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default) (encRuns (0 :: (1 :: 1 :: p1.1))) := by
              have ha := st_dl_2_1 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default)) (encRuns Y2)
              have hb := st_dl_1_1 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default)) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRuns Y2)
              have hc := step_ar0B_case3 ((([1, 0] : List (Fin 2)) ^ (A'' + 1)) +> default) ((1 : Fin 2) >> encRuns Y2)
              have habc := ha.trans (hb.trans hc)
              rw [← hY'_enc] at habc
              simpa [exitKCfg, encRuns, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list,
                BusyBeaver.cons_append_list, BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons,
                BusyBeaver.listblank_append_nil] using habc
            refine wallRes_of_bl_exit 3 (ra + ra2 + p1.2) (hs2.trans hst1) (by omega) ?_ (by omega) ?_
            · rcases hcls_t with rfl | rfl <;> simp only [b0, b2, clsC] at hphi_tot hW ⊢ <;> omega
            · simp only [spanR, s2] at hsp_tot ⊢; omega
          | ar1 =>
            have heq : exitKCfg ((([1, 0] : List (Fin 2)) ^ A') +> default) .ar1 Y2 =
                cfgAR ((([1, 0] : List (Fin 2)) ^ (A' + 1)) +> default) (encRuns Y2) := rfl
            rw [heq] at hs2
            refine handle_ar_wall (A' + 1) 1 (ra + ra2) Y2 hok2.1 (by omega) (by omega) (by omega) hs2 ?_ ?_
            · rcases hcls_t with rfl | rfl <;> simp only [b0, b2, clsC] at hphi_tot hW ⊢ <;> omega
            · simp only [s2] at hsp_tot; omega

theorem anchor_step_sound (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [src_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step src_tm cfg').isNone) := by
  rcases s with ⟨m, a, tail⟩
  cases m with
  | hub0 =>
    simp only [ValidSeg] at hv
    have hst := hub_c0_step a (encBlocks tail)
    have hev : evalCfg (.hub0, a, tail) =
        cfgAR default ((([1, 0] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encBlocks tail)) :=
      evalCfg_eq_cfgAR (.hub0, a, tail)
    rw [← hev] at hst
    cases tail with
    | nil =>
      have hfin : cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a + 3)) +> encBlocks [])) =
          evalCfg (.pump, 2 * a + 3, []) := by
        rw [evalCfg_eq_cfgAR]; simp [encBlocks, BusyBeaver.zero_cons_default]
      rw [hfin] at hst
      exact ⟨evalCfg (.pump, 2 * a + 3, []), hst, Or.inl ⟨(.pump, 2 * a + 3, []), by simp [ValidSeg, blockSpan] at hv ⊢; omega, rfl⟩⟩
    | cons hd rest =>
      rcases hd with ⟨b, c⟩
      cases b with
      | zero =>
        have hfin : cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a + 3)) +> encBlocks ((0, c) :: rest))) =
            evalCfg (.pump, 2 * a + 3 + c, rest) := by
          rw [evalCfg_eq_cfgAR]
          dsimp only
          simp only [encBlocks, BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]
          rw [← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
        rw [hfin] at hst
        exact ⟨evalCfg (.pump, 2 * a + 3 + c, rest), hst,
          Or.inl ⟨(.pump, 2 * a + 3 + c, rest), by simp only [ValidSeg, blockSpan] at hv ⊢; omega, rfl⟩⟩
      | succ b' =>
        have hfin : cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * a + 3)) +> encBlocks ((b' + 1, c) :: rest))) =
            evalCfg (.pump, 2 * a + 4, (b', c) :: rest) := by
          rw [evalCfg_eq_cfgAR]
          dsimp only
          have htail : encBlocks ((b' + 1, c) :: rest) =
              ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encBlocks ((b', c) :: rest))) := by
            simp only [encBlocks, BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
              BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
          rw [htail, ← BusyBeaver.listblank_append_right_assoc, ← BusyBeaver.list_pow_add]
        rw [hfin] at hst
        exact ⟨evalCfg (.pump, 2 * a + 4, (b', c) :: rest), hst,
          Or.inl ⟨(.pump, 2 * a + 4, (b', c) :: rest), by simp only [ValidSeg, blockSpan] at hv ⊢; omega, rfl⟩⟩
  | pump =>
    simp only [ValidSeg] at hv
    let q := a / 3
    let rem := a % 3
    have ha : a = 3 * q + rem := by omega
    have hq1 : 1 ≤ q := by omega
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hstep1 : (cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encBlocks tail)))) [src_tm]⊢⁺
        cfgAR default ((([1, 0] : List (Fin 2)) ^ 6) +> ((([1] : List (Fin 2)) ^ (3 * q' + rem)) +> ((0 : Fin 2) >> encBlocks tail))) := by
      rw [ha, hq', show 3 * (q' + 1) + rem = (3 * q' + rem) + 3 by omega]
      exact hub_c3_step 1 (3 * q' + rem) ((0 : Fin 2) >> encBlocks tail)
    have hstep2 := hub_c3_iter q' 6 rem ((0 : Fin 2) >> encBlocks tail)
    have hstep_all : (evalCfg (.pump, a, tail)) [src_tm]⊢⁺
        cfgAR default ((([1, 0] : List (Fin 2)) ^ (1 + 5 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> ((0 : Fin 2) >> encBlocks tail))) := by
      rw [evalCfg_eq_cfgAR]
      rw [show 1 + 5 * q = 6 + 5 * q' by omega]
      exact hstep1.trans_star hstep2
    have ha1_dom : 20 * blockSpan tail + 500 ≤ 1 + 5 * q := by omega
    have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hrem with hr | hr | hr
    · rw [hr] at hstep_all
      have hfin : cfgAR default ((([1, 0] : List (Fin 2)) ^ (1 + 5 * q)) +> ((([1] : List (Fin 2)) ^ 0) +> ((0 : Fin 2) >> encBlocks tail))) =
          evalCfg (.hub0, 1 + 5 * q, tail) := by
        rw [evalCfg_eq_cfgAR]; simp [BusyBeaver.pow_zero_list, BusyBeaver.listblank_append_nil]
      rw [hfin] at hstep_all
      exact ⟨evalCfg (.hub0, 1 + 5 * q, tail), hstep_all, Or.inl ⟨(.hub0, 1 + 5 * q, tail), ha1_dom, rfl⟩⟩
    · rw [hr] at hstep_all
      have hcoll : cfgAR default ((([1, 0] : List (Fin 2)) ^ (1 + 5 * q)) +> ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encBlocks tail))) =
          cfgAR default ((([1, 0] : List (Fin 2)) ^ (1 + 5 * q + 1)) +> encBlocks tail) := by
        rw [BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) (1 + 5 * q) 1, BusyBeaver.listblank_append_right_assoc]; rfl
      rw [hcoll] at hstep_all
      obtain ⟨m', a', tail', hm', ha', hsp', hst⟩ := drainMod1_reaches tail (1 + 5 * q + 1)
      refine ⟨evalCfg (m', a', tail'), hstep_all.trans_star hst, Or.inl ⟨(m', a', tail'), ?_, rfl⟩⟩
      rcases hm' with rfl | rfl <;> simp only [ValidSeg] <;> omega
    · rw [hr] at hstep_all
      have hfin : cfgAR default ((([1, 0] : List (Fin 2)) ^ (1 + 5 * q)) +> ((([1] : List (Fin 2)) ^ 2) +> ((0 : Fin 2) >> encBlocks tail))) =
          evalCfg (.hub2, 1 + 5 * q, tail) := by
        rw [evalCfg_eq_cfgAR]
        simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
          BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
      rw [hfin] at hstep_all
      exact ⟨evalCfg (.hub2, 1 + 5 * q, tail), hstep_all, Or.inl ⟨(.hub2, 1 + 5 * q, tail), ha1_dom, rfl⟩⟩
  | hub2 =>
    simp only [ValidSeg] at hv
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    let R := normR (blocksToRuns tail)
    have hR_enc : encRuns R = encBlocks tail := by rw [encRuns_normR, encRuns_blocksToRuns]
    have hR_sp : spanR R ≤ blockSpan tail := by
      have := spanR_normR_le (blocksToRuns tail); rw [spanR_blocksToRuns] at this; exact this
    have hR_norm : IsNorm R := isNorm_normR _
    have henter : (evalCfg (.hub2, a' + 1, tail)) [src_tm]⊢⁺
        cfgAR ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ a') +> default)) (encRuns (1 :: 1 :: R)) := by
      rw [evalCfg_eq_cfgAR, ← hR_enc]
      simpa [encRuns] using step_ar_1_2_enter a' default (encRuns R)
    have hge2 : ClsOK .ge2 (1 :: 1 :: R) := ⟨isNorm_replicate_one_append 2 hR_norm, by simp, by simp, ⟨R, rfl⟩⟩
    have hphi_le : phiR (1 :: 1 :: R) ≤ 2 * blockSpan tail + 4 := by
      have h1 := phiAux_true_le R
      have h2 := phiR_le_two_span R
      simp only [phiR, phiAux] at h1 h2 ⊢; omega
    have hA' : phiR (1 :: 1 :: R) + clsC .ge2 + 40 ≤ 2 * a' := by
      simp only [clsC]; omega
    rcases wall_loop (phiR (1 :: 1 :: R) + clsC .ge2) a' .ge2 (1 :: 1 :: R) (Or.inl rfl) hge2 rfl hA' with
      ⟨ch, hch, hnone⟩ | ⟨cO, tO, eaten, ra, hp, hbound, heat, hcO, hspO⟩
    · exact ⟨ch, henter.trans hch, Or.inr hnone⟩
    · refine ⟨evalCfg (.pump, cO, tO), henter.trans hp, Or.inl ⟨(.pump, cO, tO), ?_, rfl⟩⟩
      simp only [ValidSeg, clsC, spanR] at hbound hspO ⊢
      omega


/-! ### 7. Anchor `D`-Start Entry Trace (`step 0` → `step 216,867`: `(.pump, 1125, [(14, 0)])`) -/

/-- Starting `src_tm` from blank tape in state `D = 3`, reach `PUMP(5, [])` at step `11`. -/
theorem initD_to_pump5 :
    (⟨some 3, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [src_tm]⊢⁺
      cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 5) +> default)) := by
  dsimp [HPow.hPow, List.replicate, List.flatten]
  go_plus

/-- Local 61-step bounce on `HUB2(_, [])` eating 6 wall pairs `([1, 0]^6)` with parametric left tail `B`. -/
theorem local_hub2_nil (B : zB) :
    (cfgAR ((([1, 0] : List (Fin 2)) ^ 6) +> B) ((1 : Fin 2) >> (1 : Fin 2) >> default)) [src_tm]⊢⁺
      cfgBL B ((0 : Fin 2) >> encBlocks [(6, 4)]) := by
  have h0 : (⟨some 0, ⟨(0 : Fin 2), (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 2, ⟨(0 : Fin 2), (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have h1 : (⟨some 2, ⟨(0 : Fin 2), (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 1, ⟨(1 : Fin 2), (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have h2 : (⟨some 1, ⟨(1 : Fin 2), (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 1, ⟨(0 : Fin 2), B, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have hL : cfgAR ((([1, 0] : List (Fin 2)) ^ 6) +> B) ((1 : Fin 2) >> (1 : Fin 2) >> default) =
      ⟨some 0, ⟨(0 : Fin 2), (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by
    simp [cfgAR, HPow.hPow, List.replicate, List.flatten, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
  have hR : cfgBL B ((0 : Fin 2) >> encBlocks [(6, 4)]) =
      ⟨some 1, ⟨(0 : Fin 2), B, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by
    simp [cfgBL, encBlocks, HPow.hPow, List.replicate, List.flatten, BusyBeaver.listblank_append_cons,
      BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
  rw [hL, hR]
  exact (h0.trans h1).trans h2

/-- Local 87-step bounce on `HUB2(_, [(6, 4)])` eating 4 wall pairs `([1, 0]^4)` with parametric left tail `B`. -/
theorem local_hub2_6_4 (B : zB) :
    (cfgAR ((([1, 0] : List (Fin 2)) ^ 4) +> B) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)])) [src_tm]⊢⁺
      cfgBL B ((0 : Fin 2) >> encBlocks [(14, 0)]) := by
  have h0 : (⟨some 0, ⟨(0 : Fin 2), (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 1, ⟨(1 : Fin 2), (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have h1 : (⟨some 1, ⟨(1 : Fin 2), (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 4, ⟨(1 : Fin 2), (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have h2 : (⟨some 4, ⟨(1 : Fin 2), (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 3, ⟨(0 : Fin 2), (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have h3 : (⟨some 3, ⟨(0 : Fin 2), (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩) [src_tm]⊢⁺
      ⟨some 1, ⟨(0 : Fin 2), B, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by go_plus
  have hL : cfgAR ((([1, 0] : List (Fin 2)) ^ 4) +> B)
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)]) =
      ⟨some 0, ⟨(0 : Fin 2), (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> B, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by
    simp [cfgAR, encBlocks, HPow.hPow, List.replicate, List.flatten, BusyBeaver.listblank_append_cons,
      BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
  have hR : cfgBL B ((0 : Fin 2) >> encBlocks [(14, 0)]) =
      ⟨some 1, ⟨(0 : Fin 2), B, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : zB)⟩⟩ := by
    simp [cfgBL, encBlocks, HPow.hPow, List.replicate, List.flatten, BusyBeaver.listblank_append_cons,
      BusyBeaver.listblank_append_nil, BusyBeaver.zero_cons_default]
  rw [hL, hR]
  exact ((h0.trans h1).trans h2).trans h3

/-- Exact macro chain in `Anchor672.src_tm` from `(D, blank)` to `(.pump, 1125, [(14, 0)])` (step 216,867). -/
theorem initD_reaches_s0 :
    (⟨some 3, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [src_tm]⊢⁺
      evalCfg (.pump, 1125, [(14, 0)]) := by
  -- Step 0 -> 11: PUMP(5, [])
  have h01 := initD_to_pump5
  -- Step 11 -> 38: HUB2(6, [])
  have h02 : (cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 5) +> default))) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 6) +> ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
    simpa [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
      BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using hub_c3_step 1 2 default
  -- Step 38 -> 50: sweep (10)^6 right
  have h03 := sweep_ar_10 6 default ((1 : Fin 2) >> (1 : Fin 2) >> default)
  -- Step 50 -> 111: local 61-step bounce on B = default
  have h04 := local_hub2_nil default
  -- Step 111 -> 114: empty left bounce to cfgAR default ((10)^8 ++ 1^4)
  have h05 : (cfgBL default ((0 : Fin 2) >> encBlocks [(6, 4)])) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 8) +> ((([1] : List (Fin 2)) ^ 4) +> default)) := by
    have ht := st_bl_empty ((0 : Fin 2) >> encBlocks [(6, 4)])
    have heq : ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)]) =
        ((([1, 0] : List (Fin 2)) ^ 8) +> ((([1] : List (Fin 2)) ^ 4) +> default)) := by
      simp only [encBlocks, BusyBeaver.zero_cons_default]
      rw [show (8 : ℕ) = 2 + 6 by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 2 6,
          BusyBeaver.listblank_append_right_assoc]
      simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
        BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil]
    rw [heq] at ht; exact ht
  -- Step 114 -> 183: hub_c3_step 8 1 -> HUB0(14, [])
  have h06 : (cfgAR default ((([1, 0] : List (Fin 2)) ^ 8) +> ((([1] : List (Fin 2)) ^ 4) +> default))) [src_tm]⊢⁺
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 14) +> ((0 : Fin 2) >> default)) := by
    have ht := hub_c3_step 8 1 default
    have heq : ((([1, 0] : List (Fin 2)) ^ 13) +> ((([1] : List (Fin 2)) ^ 1) +> (default : zB))) =
        ((([1, 0] : List (Fin 2)) ^ 14) +> ((0 : Fin 2) >> default)) := by
      rw [show (14 : ℕ) = 13 + 1 by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 13 1,
          BusyBeaver.listblank_append_right_assoc]
      simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
        BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil,
        BusyBeaver.zero_cons_default]
    rw [heq] at ht; exact ht
  -- Step 183 -> 245: PUMP(31, [])
  have h07 := hub_c0_step 14 default
  -- Step 245 -> 1,865: HUB0(52, [])
  have h08 : (cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 31) +> default))) [src_tm]⊢*
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 52) +> ((0 : Fin 2) >> default)) := by
    have ht : (cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 31) +> default))) [src_tm]⊢*
        cfgAR default ((([1, 0] : List (Fin 2)) ^ 51) +> ((([1] : List (Fin 2)) ^ 1) +> default)) := by
      simpa [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
        BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using hub_c3_iter 10 1 1 default
    have hr : ((([1, 0] : List (Fin 2)) ^ 51) +> ((([1] : List (Fin 2)) ^ 1) +> (default : zB))) =
        ((([1, 0] : List (Fin 2)) ^ 52) +> ((0 : Fin 2) >> default)) := by
      rw [show (52 : ℕ) = 51 + 1 by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 51 1,
          BusyBeaver.listblank_append_right_assoc]
      simp [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list,
        BusyBeaver.nil_append_list, BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil,
        BusyBeaver.zero_cons_default]
    rw [hr] at ht; exact ht
  -- Step 1,865 -> 2,079: PUMP(107, [])
  have h09 := hub_c0_step 52 default
  -- Step 2,079 -> 20,874: HUB2(176, [])
  have h10 : (cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 107) +> default))) [src_tm]⊢*
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 176) +> ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
    simpa [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
      BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using hub_c3_iter 35 1 2 default
  -- Step 20,874 -> 21,226: sweep (10)^176 right
  have h11 : (cfgAR default ((([1, 0] : List (Fin 2)) ^ 176) +> ((1 : Fin 2) >> (1 : Fin 2) >> default))) [src_tm]⊢*
      cfgAR ((([1, 0] : List (Fin 2)) ^ 6) +> ((([1, 0] : List (Fin 2)) ^ 170) +> default))
        ((1 : Fin 2) >> (1 : Fin 2) >> default) := by
    have ht := sweep_ar_10 176 default ((1 : Fin 2) >> (1 : Fin 2) >> default)
    have hsp : ((([1, 0] : List (Fin 2)) ^ 176) +> (default : zB)) =
        ((([1, 0] : List (Fin 2)) ^ 6) +> ((([1, 0] : List (Fin 2)) ^ 170) +> default)) := by
      rw [show (176 : ℕ) = 6 + 170 by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 6 170,
          BusyBeaver.listblank_append_right_assoc]
    rw [hsp] at ht; exact ht
  -- Step 21,226 -> 21,287: local 61-step bounce on B = (10)^170 +> default
  have h12 := local_hub2_nil ((([1, 0] : List (Fin 2)) ^ 170) +> default)
  -- Step 21,287 -> 21,630: hub_bl_exit 170 -> PUMP(341, [(6, 4)])
  have h13 := hub_bl_exit 170 ((0 : Fin 2) >> encBlocks [(6, 4)])
  -- Step 21,630 -> 214,521: hub_c3_iter 113 1 2 -> HUB2(566, [(6, 4)])
  have h14 : (cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 341) +> ((0 : Fin 2) >> encBlocks [(6, 4)])))) [src_tm]⊢*
      cfgAR default ((([1, 0] : List (Fin 2)) ^ 566) +> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)])) := by
    simpa [BusyBeaver.pow_succ_list, BusyBeaver.pow_zero_list, BusyBeaver.cons_append_list, BusyBeaver.nil_append_list,
      BusyBeaver.listblank_append_cons, BusyBeaver.listblank_append_nil] using
      hub_c3_iter 113 1 2 ((0 : Fin 2) >> encBlocks [(6, 4)])
  -- Step 214,521 -> 215,653: sweep (10)^566 right
  have h15 : (cfgAR default ((([1, 0] : List (Fin 2)) ^ 566) +> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)]))) [src_tm]⊢*
      cfgAR ((([1, 0] : List (Fin 2)) ^ 4) +> ((([1, 0] : List (Fin 2)) ^ 562) +> default))
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)]) := by
    have ht := sweep_ar_10 566 default ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encBlocks [(6, 4)])
    have hsp : ((([1, 0] : List (Fin 2)) ^ 566) +> (default : zB)) =
        ((([1, 0] : List (Fin 2)) ^ 4) +> ((([1, 0] : List (Fin 2)) ^ 562) +> default)) := by
      rw [show (566 : ℕ) = 4 + 562 by omega, BusyBeaver.list_pow_add ([1, 0] : List (Fin 2)) 4 562,
          BusyBeaver.listblank_append_right_assoc]
    rw [hsp] at ht; exact ht
  -- Step 215,653 -> 215,740: local 87-step bounce on B = (10)^562 +> default
  have h16 := local_hub2_6_4 ((([1, 0] : List (Fin 2)) ^ 562) +> default)
  -- Step 215,740 -> 216,867: hub_bl_exit 562 -> PUMP(1125, [(14, 0)])
  have h17 := hub_bl_exit 562 ((0 : Fin 2) >> encBlocks [(14, 0)])
  have hfin : cfgAR default ((1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 1125) +> ((0 : Fin 2) >> encBlocks [(14, 0)]))) =
      evalCfg (.pump, 1125, [(14, 0)]) := by
    rw [evalCfg_eq_cfgAR]
  rw [hfin] at h17
  exact h01.trans (h02.trans_star (h03.trans (h04.to_star.trans (h05.to_star.trans (h06.to_star.trans (h07.to_star.trans
    (h08.trans (h09.to_star.trans (h10.trans (h11.trans (h12.to_star.trans (h13.to_star.trans (h14.trans
      (h15.trans (h16.to_star.trans h17.to_star)))))))))))))))

end Anchor672

/-! ### 8. E1 Mirror-Conjugation Transport (`Anchor672.src_tm` → `target_tm`) -/

/-- Direction reflection swapping `.left ↔ .right`. -/
def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

/-- Statement reflection preserving the written bit and flipping move direction. -/
def flipStmt (a : Stmt (Fin 2)) : Stmt (Fin 2) :=
  Stmt.write a.symbol (flipDir a.dir)

/-- State bijection `Anchor672 → target_tm`: `A↦B, B↦C, C↦D, D↦A, E↦E, F↦F`. -/
def permState : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | 4 => 4
  | 5 => 5

/-- Tape mirror swapping left and right half-tapes while preserving the head symbol. -/
def mapFlipTape (T : Tape (Fin 2)) : Tape (Fin 2) :=
  ⟨T.1, T.right, T.left⟩

/-- Configuration conjugation combining `permState` with `L ↔ R` tape mirroring. -/
def mapFlipCfg (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map permState, mapFlipTape c.tape⟩

/-- Exact 12-entry E1 table isomorphism (`target_tm` vs mirrored `Anchor672.src_tm`). -/
theorem table_iso (q : Fin 6) (b : Fin 2) :
    target_tm (permState q) b =
      (Anchor672.src_tm q b).map (fun ⟨q', a⟩ => ⟨q'.map permState, flipStmt a⟩) := by
  match q, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- Single-step commutation of `mapFlipCfg` with `step`. -/
theorem step_mapFlip (c : Cfg (Fin 2) (Fin 6)) :
    step target_tm (mapFlipCfg c) = (step Anchor672.src_tm c).map mapFlipCfg := by
  rcases c with ⟨qopt, T⟩
  cases qopt with
  | none => rfl
  | some q =>
    rcases T with ⟨h, L, R⟩
    simp only [step, mapFlipCfg, mapFlipTape, Option.map_some, table_iso q h]
    cases Anchor672.src_tm q h with
    | none => rfl
    | some pair =>
      rcases pair with ⟨q', ⟨a, d⟩⟩
      cases d <;> rfl

/-- `n`-step commutation of `mapFlipCfg` with `multiStep`. -/
theorem multiStep_mapFlip (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm (mapFlipCfg c) n = (multiStep Anchor672.src_tm c n).map mapFlipCfg := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [multiStep, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    cases (Option.bind · (step Anchor672.src_tm))^[k] (some c) with
    | none => rfl
    | some c' => exact step_mapFlip c'

/-- Positive-step reachability transport across `mapFlipCfg`. -/
theorem reachesPlus_mapFlip {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : c₁ [Anchor672.src_tm]⊢⁺ c₂) :
    (mapFlipCfg c₁) [target_tm]⊢⁺ mapFlipCfg c₂ := by
  rcases h with ⟨n, hn, hm⟩
  exact ⟨n, hn, by rw [multiStep_mapFlip, hm]; rfl⟩

/-- Halting-configuration transport across `mapFlipCfg`. -/
theorem isNone_mapFlip {c : Cfg (Fin 2) (Fin 6)}
    (h : (step Anchor672.src_tm c).isNone) :
    (step target_tm (mapFlipCfg c)).isNone := by
  rw [step_mapFlip]
  cases hstep : step Anchor672.src_tm c with
  | none => rfl
  | some _ => simp [hstep] at h

/-- Mirrored segmented half-tape (left half carries the 3-region dominant wall). -/
def segsL (s : Anchor672.SegState) : List (SegRegionKind (Fin 2)) :=
  Anchor672.segsR s

/-- Mirrored blank right half-tape (`default`). -/
def segsR (_ : Anchor672.SegState) : List (SegRegionKind (Fin 2)) := []

/-- Direct configuration evaluator for `target_tm` in mirrored state `B = 1` on blank-right boundary. -/
def evalCfg (s : Anchor672.SegState) : Cfg (Fin 2) (Fin 6) :=
  mapFlipCfg (Anchor672.evalCfg s)

theorem segs_len_le_three (s : Anchor672.SegState) (_ : Anchor672.ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, a, tail⟩
  cases m <;> simp [segsL, segsR, Anchor672.segsR]

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s, Anchor672.ValidSeg s → Anchor672.modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  refine ⟨1, .id [], .id [], by simp [viewPrefixLen], by simp [viewPrefixLen], ?_⟩
  intro s _ _
  exact Or.inl (by simp [evalCfg, Anchor672.evalCfg, mapFlipCfg, mapFlipTape, permState,
    applyView, segsL, segsR, evalSegmentedHalf])

theorem segsL_nowhere_dense : IsNowhereDenseHalf Anchor672.ValidSeg segsL :=
  Anchor672.segsR_nowhere_dense

theorem segsR_nowhere_dense : IsNowhereDenseHalf Anchor672.ValidSeg segsR :=
  Anchor672.segsL_nowhere_dense

/-- Initial valid segmented configuration `(.pump, 1125, [(14, 0)])` reached at step `216,867`. -/
def s₀ : Anchor672.SegState := (.pump, 1125, [(14, 0)])

theorem valid_s₀ : Anchor672.ValidSeg s₀ := by
  simp [s₀, Anchor672.ValidSeg, Anchor672.blockSpan]

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) =
      mapFlipCfg (⟨some 3, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) := by
    simp [init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.mk_nil, mapFlipCfg, mapFlipTape, permState]
  rw [hinit]
  exact reachesPlus_mapFlip Anchor672.initD_reaches_s0

/-- Every valid segmented state advances in `≥ 1` steps under `target_tm` to a valid state or halts. -/
theorem segmented_step_sound (s : Anchor672.SegState) (hv : Anchor672.ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', Anchor672.ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hplus, hpost⟩ := Anchor672.anchor_step_sound s hv
  refine ⟨mapFlipCfg cfg', reachesPlus_mapFlip hplus, ?_⟩
  rcases hpost with ⟨s', hv', rfl⟩ | hnone
  · exact Or.inl ⟨s', hv', rfl⟩
  · exact Or.inr (isNone_mapFlip hnone)

/-- Closure of the canonical segmented system under `⊢⁺`. -/
theorem segmented_system_closed :
    ∀ s, Anchor672.ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', Anchor672.ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 Anchor672.SegState
    SegMode
    Anchor672.ValidSeg
    Anchor672.modeOf
    segsL
    segsR
    evalCfg
    ⟨[.hub0, .hub2, .pump], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RAHHH
