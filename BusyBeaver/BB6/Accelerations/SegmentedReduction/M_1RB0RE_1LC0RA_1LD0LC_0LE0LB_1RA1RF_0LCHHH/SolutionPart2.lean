/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.SolutionPart0

/-!
# Constructive Bilateral `IsNowhereDenseHalf` for `List Bool` Density (`SolutionPart2`)

Self-contained constructive non-surjectivity proof (zero `Classical.em`):
any family of segmented half-tapes whose evaluated `ListBlank (Fin 2)` equals either `default`
or `encHalf172 bs` with `bs.length ≤ 4 * ones bs + 8` is constructively `IsNowhereDenseHalf`
(witness: `pfx ++ 0^(4*n + 13) ++ [1] +> default`).
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH

def repBit (b : Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => b :: repBit b n

private theorem repBit_length (b : Fin 2) (n : ℕ) : (repBit b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repBit, ih]

private theorem repBit_count_one_zero (n : ℕ) : (repBit 0 n).count (1 : Fin 2) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repBit, ih]

private theorem encHalf172_eq_append (bs : List Bool) :
    encHalf172 bs = ListBlank.append (bs.map toBit) default := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [encHalf172, pushBits, List.map_cons, ListBlank.append]
    exact congrArg (ListBlank.cons (toBit b)) ih

private theorem map_toBit_count_one (bs : List Bool) :
    (bs.map toBit).count (1 : Fin 2) = ones bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp [toBit, ones, ih]
    · simp [toBit, ones, ih]; omega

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

private theorem bad_witness_ne_bool (pfx : List (Fin 2)) (bs : List Bool)
    (hbound : bs.length ≤ 4 * ones bs + 8) :
    encHalf172 bs ≠ ListBlank.append (pfx ++ repBit 0 (4 * pfx.length + 13) ++ [1]) default := by
  intro heq
  rw [encHalf172_eq_append] at heq
  let badBits := pfx ++ repBit 0 (4 * pfx.length + 13) ++ [1]
  have hbad_len : badBits.length = 5 * pfx.length + 14 := by
    simp [badBits, repBit_length]; omega
  have hnth := congrArg (fun lb => lb.nth (5 * pfx.length + 13)) heq
  rw [lb_nth_append_default, lb_nth_append_default] at hnth
  have hidx_lt : 5 * pfx.length + 13 < badBits.length := by omega
  have hbad_one : badBits[5 * pfx.length + 13]'hidx_lt = 1 := by
    have hsplit : (pfx ++ repBit 0 (4 * pfx.length + 13)).length = 5 * pfx.length + 13 := by
      simp [repBit_length]; omega
    simp only [badBits]
    rw [List.getElem_append_right (by omega)]
    simp [hsplit]
  rw [dif_pos hidx_lt, hbad_one] at hnth
  have hlen_ge : 5 * pfx.length + 14 ≤ (bs.map toBit).length := by
    rcases Nat.lt_or_ge (5 * pfx.length + 13) (bs.map toBit).length with hgt | hle
    · omega
    · have hnot : ¬ (5 * pfx.length + 13 < (bs.map toBit).length) := by omega
      rw [dif_neg hnot] at hnth
      exact absurd hnth (by decide)
  have hcnt_eq : (bs.map toBit).count (1 : Fin 2) = badBits.count (1 : Fin 2) :=
    lb_append_default_count_eq heq
  have hbad_cnt : badBits.count (1 : Fin 2) ≤ pfx.length + 1 := by
    have hp := count_one_le_length pfx
    simp only [badBits, List.count_append, repBit_count_one_zero]
    have h1 : ([1] : List (Fin 2)).count (1 : Fin 2) = 1 := by decide
    omega
  rw [List.length_map] at hlen_ge
  rw [map_toBit_count_one] at hcnt_eq
  omega

private theorem bad_witness_ne_default (pfx : List (Fin 2)) :
    (default : ListBlank (Fin 2)) ≠
      ListBlank.append (pfx ++ repBit 0 (4 * pfx.length + 13) ++ [1]) default :=
  bad_witness_ne_bool pfx [] (by simp [ones])

/-- Generic constructive `IsNowhereDenseHalf` for any segmented half-tape family
whose non-blank images satisfy `bs.length ≤ 4 * ones bs + 8`. -/
theorem isNowhereDense_of_bool_density {S : Type} (Valid : S → Prop)
    (toListOpt : S → Option (List Bool))
    (segs : S → List (SegRegionKind (Fin 2)))
    (h_eval : ∀ s, Valid s →
      evalSegmentedHalf (segs s) =
        match toListOpt s with | none => default | some bs => encHalf172 bs)
    (h_bound : ∀ s bs, Valid s → toListOpt s = some bs →
      bs.length ≤ 4 * ones bs + 8) :
    IsNowhereDenseHalf Valid segs := by
  intro s _ n
  let pfx : List (Fin 2) := List.ofFn (fun i : Fin n => (evalSegmentedHalf (segs s)).nth i.1)
  have hpfx_len : pfx.length = n := List.length_ofFn
  let bad : ListBlank (Fin 2) :=
    ListBlank.append (pfx ++ repBit 0 (4 * pfx.length + 13) ++ [1]) default
  refine ⟨bad, ?_, ?_⟩
  · intro i hi
    have hlt_bad : i < (pfx ++ repBit 0 (4 * pfx.length + 13) ++ [1]).length := by
      simp [hpfx_len, repBit_length]; omega
    simp only [bad, lb_nth_append_default, dif_pos hlt_bad]
    have hlt_p : i < pfx.length := by omega
    have hlt_p2 : i < (pfx ++ repBit 0 (4 * pfx.length + 13)).length := by
      simp [hpfx_len, repBit_length]; omega
    rw [List.getElem_append_left hlt_p2, List.getElem_append_left hlt_p]
    simp [pfx]
  · intro s' hs' heq
    dsimp only at heq
    rw [h_eval s' hs'] at heq
    cases hopt : toListOpt s' with
    | none =>
      rw [hopt] at heq
      exact bad_witness_ne_default pfx heq
    | some bs =>
      rw [hopt] at heq
      exact bad_witness_ne_bool pfx bs (h_bound s' bs hs' hopt) heq

end BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH
