/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH.SolutionPart0

/-!
# Generic Constructive Bilateral `IsNowhereDenseHalf` (`SolutionPart2`)

Self-contained kernel-verified constructive non-surjectivity proof (zero `Classical.em`)
importing ONLY `BusyBeaver.Import` and `SolutionPart0`:

Any family of half-tapes whose evaluated `ListBlank (Fin 2)` equals either `default` or
`encodeSide side` with `sideBitlen side ≤ 3 * sidePopcount side + 3` is constructively
`IsNowhereDenseHalf` (witness: `pfx ++ 0^(3*n + 8) ++ [1] +> default`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH

def sideBits : Side → List (Fin 2)
  | .nil => []
  | .tZ k rest => repBit 0 (k + 1) ++ sideBits rest
  | .tO k rest => repBit 1 (k + 1) ++ sideBits rest
  | .tP k rest => repP (k + 1) ++ sideBits rest

def sideNP : Side → ℕ
  | .nil => 0
  | .tP k r => k + 1 + sideNP r
  | .tO _ r => sideNP r
  | .tZ _ r => sideNP r

def sideNO : Side → ℕ
  | .nil => 0
  | .tP _ r => sideNO r
  | .tO k r => k + 1 + sideNO r
  | .tZ _ r => sideNO r

def sideNZ : Side → ℕ
  | .nil => 0
  | .tP _ r => sideNZ r
  | .tO _ r => sideNZ r
  | .tZ k r => k + 1 + sideNZ r

def sideBitlen (s : Side) : ℕ := 2 * sideNP s + sideNO s + sideNZ s
def sidePopcount (s : Side) : ℕ := sideNP s + sideNO s

theorem repBit_length (b : Fin 2) (n : ℕ) : (repBit b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repBit, ih]

theorem repP_length (n : ℕ) : (repP n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repP, ih]; omega

theorem repBit_count_one_zero (n : ℕ) : (repBit 0 n).count (1 : Fin 2) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repBit, ih]

theorem repBit_count_one_one (n : ℕ) : (repBit 1 n).count (1 : Fin 2) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repBit, ih]

theorem repP_count_one (n : ℕ) : (repP n).count (1 : Fin 2) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repP, ih]

theorem encodeSide_eq_sideBits (s : Side) :
    encodeSide s = ListBlank.append (sideBits s) default := by
  induction s with
  | nil => rfl
  | tZ k rest ih => simp only [encodeSide, sideBits, ih, lb_append_assoc]
  | tO k rest ih => simp only [encodeSide, sideBits, ih, lb_append_assoc]
  | tP k rest ih => simp only [encodeSide, sideBits, ih, lb_append_assoc]

theorem sideBits_length (s : Side) : (sideBits s).length = sideBitlen s := by
  induction s with
  | nil => rfl
  | tZ k rest ih =>
    simp only [sideBits, List.length_append, repBit_length, ih, sideBitlen, sideNP, sideNO, sideNZ]
    omega
  | tO k rest ih =>
    simp only [sideBits, List.length_append, repBit_length, ih, sideBitlen, sideNP, sideNO, sideNZ]
    omega
  | tP k rest ih =>
    simp only [sideBits, List.length_append, repP_length, ih, sideBitlen, sideNP, sideNO, sideNZ]
    omega

theorem sideBits_count_one (s : Side) : (sideBits s).count (1 : Fin 2) = sidePopcount s := by
  induction s with
  | nil => rfl
  | tZ k rest ih =>
    simp only [sideBits, List.count_append, repBit_count_one_zero, ih, sidePopcount, sideNP, sideNO]
    omega
  | tO k rest ih =>
    simp only [sideBits, List.count_append, repBit_count_one_one, ih, sidePopcount, sideNP, sideNO]
    omega
  | tP k rest ih =>
    simp only [sideBits, List.count_append, repP_count_one, ih, sidePopcount, sideNP, sideNO]
    omega

private theorem lb_nth_default (i : ℕ) :
    (default : ListBlank (Fin 2)).nth i = 0 := by
  induction i with
  | zero => exact ListBlank.head_default
  | succ i ih =>
    rw [ListBlank.nth_succ, ListBlank.tail_default]
    exact ih

private theorem lb_nth_append_default (xs : List (Fin 2)) (i : ℕ) :
    (ListBlank.append xs (default : ListBlank (Fin 2))).nth i =
      if h : i < xs.length then xs[i] else 0 := by
  induction xs generalizing i with
  | nil =>
    simp only [ListBlank.append, List.length_nil, Nat.not_lt_zero, dite_false]
    exact lb_nth_default i
  | cons a rest ih =>
    cases i with
    | zero => simp [ListBlank.append]
    | succ i =>
      simp only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons, ih, List.length_cons]
      by_cases hi : i < rest.length
      · have h2 : i + 1 < rest.length + 1 := by omega
        simp [hi, h2]
      · have h2 : ¬ (i + 1 < rest.length + 1) := by omega
        simp [hi, h2]

private theorem count_one_le_length (xs : List (Fin 2)) :
    xs.count (1 : Fin 2) ≤ xs.length := List.count_le_length

private theorem lb_append_default_count_eq :
    ∀ {xs ys : List (Fin 2)},
      ListBlank.append xs (default : ListBlank (Fin 2)) =
        ListBlank.append ys (default : ListBlank (Fin 2)) →
      xs.count (1 : Fin 2) = ys.count (1 : Fin 2)
  | [], [], _ => rfl
  | [], b :: ys, h => by
    have h0 := congrArg ListBlank.head h
    have ht := congrArg ListBlank.tail h
    simp only [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons,
      ListBlank.head_default, ListBlank.tail_default] at h0 ht
    have hb : b = 0 := h0.symm
    subst hb
    have ih := lb_append_default_count_eq (xs := []) (ys := ys) ht
    simpa [List.count_cons] using ih
  | a :: xs, [], h => by
    have h0 := congrArg ListBlank.head h
    have ht := congrArg ListBlank.tail h
    simp only [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons,
      ListBlank.head_default, ListBlank.tail_default] at h0 ht
    have ha : a = 0 := h0
    subst ha
    have ih := lb_append_default_count_eq (xs := xs) (ys := []) ht
    simpa [List.count_cons] using ih
  | a :: xs, b :: ys, h => by
    have h0 := congrArg ListBlank.head h
    have ht := congrArg ListBlank.tail h
    simp only [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons] at h0 ht
    subst h0
    have ih := lb_append_default_count_eq (xs := xs) (ys := ys) ht
    simp [List.count_cons, ih]

private theorem bad_witness_ne_side (pfx : List (Fin 2)) (s' : Side)
    (hbound : sideBitlen s' ≤ 3 * sidePopcount s' + 3) :
    encodeSide s' ≠ ListBlank.append (pfx ++ repBit 0 (3 * pfx.length + 8) ++ [1]) default := by
  intro heq
  rw [encodeSide_eq_sideBits] at heq
  let badBits := pfx ++ repBit 0 (3 * pfx.length + 8) ++ [1]
  have hbad_len : badBits.length = 4 * pfx.length + 9 := by
    simp [badBits, repBit_length]; omega
  have hnth := congrArg (fun lb => lb.nth (4 * pfx.length + 8)) heq
  rw [lb_nth_append_default, lb_nth_append_default] at hnth
  have hidx_lt : 4 * pfx.length + 8 < badBits.length := by omega
  have hbad_one : badBits[4 * pfx.length + 8]'hidx_lt = 1 := by
    have hsplit : (pfx ++ repBit 0 (3 * pfx.length + 8)).length = 4 * pfx.length + 8 := by
      simp [repBit_length]; omega
    simp only [badBits]
    rw [List.getElem_append_right (by omega)]
    simp [hsplit]
  rw [dif_pos hidx_lt, hbad_one] at hnth
  have hlen_ge : 4 * pfx.length + 9 ≤ (sideBits s').length := by
    by_contra hlt
    have hnot : ¬ (4 * pfx.length + 8 < (sideBits s').length) := by omega
    rw [dif_neg hnot] at hnth
    exact absurd hnth (by decide)
  have hcnt_eq : (sideBits s').count (1 : Fin 2) = badBits.count (1 : Fin 2) :=
    lb_append_default_count_eq heq
  have hbad_cnt : badBits.count (1 : Fin 2) ≤ pfx.length + 1 := by
    have hp := count_one_le_length pfx
    simp only [badBits, List.count_append, repBit_count_one_zero]
    have h1 : ([1] : List (Fin 2)).count (1 : Fin 2) = 1 := by decide
    omega
  rw [sideBits_length] at hlen_ge
  rw [sideBits_count_one] at hcnt_eq
  omega

private theorem bad_witness_ne_default (pfx : List (Fin 2)) :
    (default : ListBlank (Fin 2)) ≠
      ListBlank.append (pfx ++ repBit 0 (3 * pfx.length + 8) ++ [1]) default := by
  have h := bad_witness_ne_side pfx .nil (by simp [sideBitlen, sidePopcount, sideNP, sideNO, sideNZ])
  exact h

/-- Generic constructive `IsNowhereDenseHalf` theorem for any segmented half-tape family
whose non-blank images satisfy `sideBitlen ≤ 3 * sidePopcount + 3`. -/
theorem isNowhereDense_of_side_density {S : Type} (Valid : S → Prop)
    (toSideOpt : S → Option Side)
    (segs : S → List (SegRegionKind (Fin 2)))
    (h_eval : ∀ s, Valid s →
      evalSegmentedHalf (segs s) =
        match toSideOpt s with | none => default | some side => encodeSide side)
    (h_bound : ∀ s side, Valid s → toSideOpt s = some side →
      sideBitlen side ≤ 3 * sidePopcount side + 3) :
    IsNowhereDenseHalf Valid segs := by
  intro s _ n
  let pfx : List (Fin 2) := List.ofFn (fun i : Fin n => (evalSegmentedHalf (segs s)).nth i.1)
  have hpfx_len : pfx.length = n := List.length_ofFn
  let bad : ListBlank (Fin 2) := ListBlank.append (pfx ++ repBit 0 (3 * pfx.length + 8) ++ [1]) default
  refine ⟨bad, ?_, ?_⟩
  · intro i hi
    have hlt_bad : i < (pfx ++ repBit 0 (3 * pfx.length + 8) ++ [1]).length := by
      simp [hpfx_len, repBit_length]; omega
    simp only [bad, lb_nth_append_default, dif_pos hlt_bad]
    have hlt_p : i < pfx.length := by omega
    have hlt_p2 : i < (pfx ++ repBit 0 (3 * pfx.length + 8)).length := by
      simp [hpfx_len, repBit_length]; omega
    rw [List.getElem_append_left hlt_p2, List.getElem_append_left hlt_p]
    simp [pfx]
  · intro s' hs' heq
    dsimp only at heq
    rw [h_eval s' hs'] at heq
    cases hopt : toSideOpt s' with
    | none =>
      rw [hopt] at heq
      exact bad_witness_ne_default pfx heq
    | some side =>
      rw [hopt] at heq
      exact bad_witness_ne_side pfx side (h_bound s' side hs' hopt) heq

end BusyBeaver.M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH
