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
public import BusyBeaver.Calculi.ProofKit

/-!
# Busy Beaver Machine `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open scoped BusyBeaver.ProofKit

set_option quotPrecheck false
set_option maxRecDepth 4000000
set_option maxHeartbeats 8000000

variable {zG_ zL_ : Type*} [Inhabited zG_] [Inhabited zL_]
local notation "zB" => ListBlank (Fin 2)
local notation "zF" => List (Fin 2)

abbrev Q_A : Fin 6 := 0
abbrev Q_B : Fin 6 := 1
abbrev Q_C : Fin 6 := 2
abbrev Q_F : Fin 6 := 5
local notation3 l " {{|" q "|}}> " r => (l {{q}}> r)
local notation3 l " <{{|" q "|}} " r => (l <{{q}} r)

@[simp] theorem append_nil (s : zB) : ([] : zF) +> s = s := rfl
@[simp] theorem append_cons (a : Fin 2) (l : zF) (s : zB) :
    (a :: l) +> s = a >> (l +> s) := rfl
@[simp] theorem append_assoc (l1 l2 : zF) (s : zB) :
    (l1 ++ l2) +> s = l1 +> (l2 +> s) := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih => simp only [List.cons_append, append_cons, ih]

theorem z03 {tm : Machine zG_ zL_} {c_1 c_2 c_3 : Cfg zG_ zL_}
    (h₁ : c_1 [tm]⊢* c_2) (h₂ : c_2 [tm]⊢⁺ c_3) : c_1 [tm]⊢⁺ c_3 := by
  obtain ⟨n, hn⟩ := h₁; obtain ⟨m, m_pos, hm⟩ := h₂
  exact ⟨n + m, by omega, zMt tm c_1 c_2 c_3 n m hn hm⟩
theorem z04 {tm : Machine zG_ zL_} {c_1 c_2 c_3 : Cfg zG_ zL_}
    (h₁ : c_1 [tm]⊢ c_2) (h₂ : c_2 [tm]⊢* c_3) : c_1 [tm]⊢⁺ c_3 :=
  z02 (z01 tm c_1 c_2 h₁) h₂

@[simp] theorem z06 {α : Type*} (l : List α) : l ^ (0 : Nat) = [] := rfl
@[simp] theorem zLp {α : Type*} (l : List α) (n : Nat) : l ^ (n + 1) = l ++ l ^ n := rfl
@[simp] theorem z07 {α : Type*} (l : List α) : l ^ (1 : Nat) = l := by
  change l ++ [] = l; exact List.append_nil l
theorem z09 {α : Type*} (l : List α) (n : Nat) : l ^ n ++ l = l ++ l ^ n := by
  induction n with
  | zero => simp [z06, z07]
  | succ n ih => rw [zLp, List.append_assoc, ih]
theorem z09' {α : Type*} (l : List α) (n : Nat) : l ^ (n + 1) = l ^ n ++ l := by
  rw [zLp]; exact (z09 l n).symm

macro "step" : tactic =>
  `(tactic| (try refine zPs ?_) <;>
    refine z04 (by (try simp only [append_cons, append_nil, Turing.ListBlank.head_cons, zDh]); rfl) ?_ <;>
    simp only [Turing.Tape.move, append_cons, append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write, z00, zDh, zDt])
macro "execute" : tactic =>
  `(tactic| repeat (any_goals (first | finish | step)))

/-! ## Binary Counter Encodings (Period-3 Right Digits) -/

def bit : Bool → Fin 2
  | false => 0
  | true => 1

def data : List Bool → zB
  | [] => [1, 1] +> default
  | b :: u => [1, bit b] +> data u

@[simp] theorem data_nil : data [] = [1, 1] +> default := rfl
@[simp] theorem data_cons (b : Bool) (u : List Bool) : data (b :: u) = [1, bit b] +> data u := rfl

abbrev rd0 : zF := [0, 0, 0]
abbrev rd1 : zF := [1, 0, 0]
abbrev ones3 : zF := [1, 1, 1]

def rblock : Bool → zF
  | false => rd0
  | true => rd1

def rdataOn : List Bool → zB → zB
  | [], r => r
  | b :: z, r => rblock b +> rdataOn z r

abbrev rdata (z : List Bool) : zB := rdataOn z default

def Conf (w : List Bool) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  (([0] +> data w) {{|Q_B|}}> r)

@[simp] theorem rdataOn_nil (r : zB) : rdataOn [] r = r := rfl
@[simp] theorem rdataOn_cons (b : Bool) (z : List Bool) (r : zB) :
    rdataOn (b :: z) r = rblock b +> rdataOn z r := rfl

theorem rdataOn_append (u v : List Bool) (r : zB) :
    rdataOn (u ++ v) r = rdataOn u (rdataOn v r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, rdataOn_cons, ih]

theorem rd0_default : rd0 +> (default : zB) = default := by
  simp only [rd0, append_cons, append_nil, z00]

theorem rdata_replicate_false (n : Nat) : rdata (List.replicate n false) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, rdata, rdataOn_cons, rblock]
    rw [show rdataOn (List.replicate n false) default = rdata (List.replicate n false) from rfl, ih, rd0_default]

theorem rdata_append_replicate_false (z : List Bool) (n : Nat) :
    rdata (z ++ List.replicate n false) = rdata z := by
  rw [rdata, rdataOn_append, show rdataOn (List.replicate n false) default = rdata (List.replicate n false) from rfl, rdata_replicate_false, rdata]

theorem rd0_pow_rdataOn (k : Nat) (r : zB) :
    rd0 ^ k +> r = rdataOn (List.replicate k false) r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [zLp, List.replicate_succ, rdataOn_cons, rblock, append_assoc, ih]

/-! ## Binary Increment and Remaining Capacity `rem` -/

def incB : List Bool → List Bool
  | [] => [true]
  | false :: u => true :: u
  | true :: u => false :: incB u

def iterInc : Nat → List Bool → List Bool
  | 0, u => u
  | n + 1, u => incB (iterInc n u)

def rem : List Bool → Nat
  | [] => 0
  | false :: u => 2 * rem u + 1
  | true :: u => 2 * rem u

theorem iterInc_add (a b : Nat) (u : List Bool) :
    iterInc (a + b) u = iterInc a (iterInc b u) := by
  induction a with
  | zero => simp [iterInc]
  | succ a ih =>
    rw [Nat.succ_add, iterInc, iterInc, ih]

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem rem_le (u : List Bool) : rem u ≤ 2 ^ u.length - 1 := by
  induction u with
  | nil => simp [rem]
  | cons b u ih =>
    have hp := pow2_pos u.length
    cases b <;> simp only [rem, List.length_cons, Nat.pow_succ] <;> omega

theorem rem_append (u v : List Bool) : rem (u ++ v) = 2 ^ u.length * rem v + rem u := by
  induction u with
  | nil => simp [rem]
  | cons b u ih =>
    have h_mul : 2 ^ (u.length + 1) * rem v = 2 * (2 ^ u.length * rem v) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ u.length) 2, Nat.mul_assoc]
    cases b <;> simp only [List.cons_append, rem, List.length_cons, ih, h_mul] <;> omega

theorem rem_replicate_true (n : Nat) : rem (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, rem, ih]

theorem rem_replicate_false (n : Nat) : rem (List.replicate n false) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := pow2_pos n
    simp only [List.replicate_succ, rem, ih, Nat.pow_succ]
    omega

theorem eq_of_rem_eq_of_length_eq {u v : List Bool} (h_len : u.length = v.length) (h_rem : rem u = rem v) :
    u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h_len
  | cons a u ih =>
    cases v with
    | nil => simp at h_len
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h_len
      cases a <;> cases b <;> simp only [rem] at h_rem
      · congr 1; exact ih h_len (by omega)
      · omega
      · omega
      · congr 1; exact ih h_len (by omega)

theorem true_mem_of_rem_lt {u : List Bool} (h : rem u < 2 ^ u.length - 1) : true ∈ u := by
  induction u with
  | nil => simp [rem] at h
  | cons b u ih =>
    cases b
    · have hp := pow2_pos u.length
      simp only [rem, List.length_cons, Nat.pow_succ] at h
      exact List.mem_cons_of_mem false (ih (by omega))
    · exact List.mem_cons_self

theorem eq_replicate_false_of_not_mem_true {u : List Bool} (h : true ∉ u) :
    u = List.replicate u.length false := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih (fun hm => h (List.mem_cons_of_mem false hm))
    · exfalso; exact h List.mem_cons_self

theorem exists_split_first_true {z : List Bool} (h : true ∈ z) :
    ∃ k s, z = List.replicate k false ++ (true :: s) := by
  induction z with
  | nil => cases h
  | cons b z ih =>
    cases b
    · rcases List.mem_cons.mp h with h_eq | hm
      · cases h_eq
      · rcases ih hm with ⟨k, s, rfl⟩
        exact ⟨k + 1, s, rfl⟩
    · exact ⟨0, z, rfl⟩

theorem exists_split_first_false {z : List Bool} (hz : 0 < rem z) :
    ∃ k s, z = List.replicate k true ++ (false :: s) ∧
      incB z = List.replicate k false ++ (true :: s) := by
  induction z with
  | nil => simp [rem] at hz
  | cons b z ih =>
    cases b
    · exact ⟨0, z, rfl, rfl⟩
    · simp only [rem] at hz
      rcases ih (by omega) with ⟨k, s, hz_eq, hinc_eq⟩
      refine ⟨k + 1, s, ?_, ?_⟩
      · simp only [List.replicate_succ, List.cons_append, hz_eq]
      · simp only [incB, List.replicate_succ, List.cons_append, hinc_eq]

theorem length_incB (u : List Bool) (hu : 0 < rem u) : (incB u).length = u.length := by
  induction u with
  | nil => simp [rem] at hu
  | cons b u ih =>
    cases b
    · rfl
    · simp only [rem] at hu
      simp only [incB, List.length_cons, ih (by omega)]

theorem rem_incB (u : List Bool) (hu : 0 < rem u) : rem (incB u) = rem u - 1 := by
  induction u with
  | nil => simp [rem] at hu
  | cons b u ih =>
    cases b
    · simp [incB, rem]
    · simp only [rem] at hu
      have h_ih := ih (by omega)
      simp only [incB, rem, h_ih]
      omega

theorem rem_iterInc (n : Nat) (u : List Bool) (hn : n ≤ rem u) :
    rem (iterInc n u) = rem u - n := by
  induction n with
  | zero => simp [iterInc]
  | succ n ih =>
    simp only [iterInc]
    rw [rem_incB _ (by rw [ih (by omega)]; omega), ih (by omega)]
    omega

theorem length_iterInc (n : Nat) (u : List Bool) (hn : n ≤ rem u) :
    (iterInc n u).length = u.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h_rem := rem_iterInc n u (by omega)
    simp only [iterInc]
    rw [length_incB _ (by omega), ih (by omega)]

theorem iterInc_rem_eq (u : List Bool) :
    iterInc (rem u) u = List.replicate u.length true := by
  apply eq_of_rem_eq_of_length_eq
  · rw [length_iterInc (rem u) u (le_refl _), List.length_replicate]
  · rw [rem_iterInc (rem u) u (le_refl _), Nat.sub_self, rem_replicate_true]

/-! ## Micro-Step Scan and Sweep Primitives (Period 3) -/

theorem d_scan_true (k : Nat) (L r : zB) :
    (L {{|Q_B|}}> rdataOn (List.replicate k true) r) [target_tm]⊢*
    ((ones3 ^ k +> L) {{|Q_B|}}> r) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, rdataOn_nil, z06, append_nil]
    exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd1]
    have h1 : (L {{|Q_B|}}> ([1, 0, 0] +> rdataOn (List.replicate k true) r)) [target_tm]⊢⁺
        ((ones3 +> L) {{|Q_B|}}> rdataOn (List.replicate k true) r) := by
      unfold ones3; execute
    have h2 := zSt (zPs h1) (ih (ones3 +> L))
    have h_eq : ones3 ^ (k + 1) +> L = ones3 ^ k +> (ones3 +> L) := by
      rw [z09' ones3 k, append_assoc]
    rw [h_eq]
    exact h2

theorem e_sweep3 (k : Nat) (L R : zB) :
    ((ones3 ^ k +> L) <{{|Q_C|}} R) [target_tm]⊢*
    (L <{{|Q_C|}} (rd0 ^ k +> R)) := by
  induction k generalizing R with
  | zero =>
    simp only [z06, append_nil]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_lhs : ones3 ^ (k + 1) +> L = ones3 +> (ones3 ^ k +> L) := by
      rw [zLp, append_assoc]
    have h_rhs : rd0 ^ (k + 1) +> R = rd0 ^ k +> (rd0 +> R) := by
      rw [z09' rd0 k, append_assoc]
    rw [h_lhs, h_rhs]
    have h1 : ((ones3 +> (ones3 ^ k +> L)) <{{|Q_C|}} R) [target_tm]⊢⁺
        ((ones3 ^ k +> L) <{{|Q_C|}} (rd0 +> R)) := by
      unfold ones3 rd0; execute
    exact zSt (zPs h1) (ih (rd0 +> R))

theorem c_sweep3 (k : Nat) (L R : zB) :
    ((ones3 ^ k +> L) <{{|Q_A|}} R) [target_tm]⊢*
    (L <{{|Q_A|}} (ones3 ^ k +> R)) := by
  induction k generalizing R with
  | zero =>
    simp only [z06, append_nil]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_lhs : ones3 ^ (k + 1) +> L = ones3 +> (ones3 ^ k +> L) := by
      rw [zLp, append_assoc]
    have h_rhs : ones3 ^ (k + 1) +> R = ones3 ^ k +> (ones3 +> R) := by
      rw [z09' ones3 k, append_assoc]
    rw [h_lhs, h_rhs]
    have h1 : ((ones3 +> (ones3 ^ k +> L)) <{{|Q_A|}} R) [target_tm]⊢⁺
        ((ones3 ^ k +> L) <{{|Q_A|}} (ones3 +> R)) := by
      unfold ones3; execute
    exact zSt (zPs h1) (ih (ones3 +> R))

theorem de_scan_true (k : Nat) (L r : zB) :
    (([0] +> L) {{|Q_B|}}> rdataOn (List.replicate k true) ([0] +> r)) [target_tm]⊢⁺
    (L <{{|Q_A|}} ([1] +> rdataOn (List.replicate k false) ([1] +> r))) := by
  have h1 := d_scan_true k ([0] +> L) ([0] +> r)
  have h2 : ((ones3 ^ k +> ([0] +> L)) {{|Q_B|}}> ([0] +> r)) [target_tm]⊢⁺
      ((ones3 ^ k +> ([0] +> L)) <{{|Q_C|}} ([1] +> r)) := by execute
  have h3 := e_sweep3 k ([0] +> L) ([1] +> r)
  have h4 : (([0] +> L) <{{|Q_C|}} (rd0 ^ k +> ([1] +> r))) [target_tm]⊢⁺
      (L <{{|Q_A|}} ([1] +> (rd0 ^ k +> ([1] +> r)))) := by execute
  have h24 := zPt (z02 h2 h3) h4
  rw [rd0_pow_rdataOn] at h24
  exact z03 h1 h24

theorem de_scan_on (z : List Bool) (hz : 0 < rem z) (L r : zB) :
    (([0] +> L) {{|Q_B|}}> rdataOn z r) [target_tm]⊢⁺
    (L <{{|Q_A|}} ([1] +> rdataOn (incB z) r)) := by
  rcases exists_split_first_false hz with ⟨k, s, hz_eq, hinc_eq⟩
  have h := de_scan_true k L ([0, 0] +> rdataOn s r)
  have h_in : rdataOn (List.replicate k true) ([0] +> ([0, 0] +> rdataOn s r)) = rdataOn z r := by
    rw [hz_eq, rdataOn_append]; rfl
  have h_out : rdataOn (List.replicate k false) ([1] +> ([0, 0] +> rdataOn s r)) = rdataOn (incB z) r := by
    rw [hinc_eq, rdataOn_append]; rfl
  rw [h_in, h_out] at h
  exact h

theorem push_false_step (w : List Bool) (s : zB) :
    (Conf w ([1, 1] +> s)) [target_tm]⊢⁺ (Conf (false :: w) s) := by
  unfold Conf; simp only [data_cons, bit]; execute

theorem push_ones3_pair (m : Nat) (u : List Bool) (s : zB) :
    (Conf u (ones3 ^ (2 * m) +> s)) [target_tm]⊢* (Conf (List.replicate (3 * m) false ++ u) s) := by
  induction m generalizing u with
  | zero =>
    simp only [Nat.mul_zero, z06, append_nil, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ m ih =>
    have h_mul : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h_mul, zLp, zLp, append_assoc, append_assoc]
    have h1 : (Conf u (ones3 +> (ones3 +> (ones3 ^ (2 * m) +> s)))) [target_tm]⊢⁺
        (Conf (List.replicate 3 false ++ u) (ones3 ^ (2 * m) +> s)) := by
      unfold Conf ones3
      simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
      execute
    have h2 := zSt (zPs h1) (ih (List.replicate 3 false ++ u))
    have h_rep : List.replicate (3 * m) false ++ (List.replicate 3 false ++ u) =
        List.replicate (3 * (m + 1)) false ++ u := by
      rw [← List.append_assoc, ← List.replicate_add]
      have : 3 * m + 3 = 3 * (m + 1) := by omega
      rw [this]
    rw [h_rep] at h2
    exact h2

theorem cInc (w : List Bool) (s : zB) (hw : 0 < rem w) :
    (data w <{{|Q_A|}} ([1] +> s)) [target_tm]⊢⁺ (Conf (incB w) s) := by
  induction w generalizing s with
  | nil => simp [rem] at hw
  | cons b u ih =>
    cases b
    · unfold Conf incB; simp only [data_cons, bit]; execute
    · simp only [rem] at hw
      have h1 : (data (true :: u) <{{|Q_A|}} ([1] +> s)) [target_tm]⊢⁺
          (data u <{{|Q_A|}} ([1] +> ([1, 1] +> s))) := by
        simp only [data_cons, bit]; execute
      have h2 := ih ([1, 1] +> s) (by omega)
      have h3 := push_false_step (incB u) s
      exact zPt h1 (zPt h2 h3)

theorem cReset (L : Nat) (s : zB) :
    (data (List.replicate L true) <{{|Q_A|}} ([1] +> s)) [target_tm]⊢⁺
    (Conf (List.replicate L false) ([1] +> s)) := by
  induction L generalizing s with
  | zero => unfold Conf; simp only [List.replicate, data_nil]; execute
  | succ L ih =>
    simp only [List.replicate_succ]
    have h1 : (data (true :: List.replicate L true) <{{|Q_A|}} ([1] +> s)) [target_tm]⊢⁺
        (data (List.replicate L true) <{{|Q_A|}} ([1] +> ([1, 1] +> s))) := by
      simp only [data_cons, bit]; execute
    have h2 := ih ([1, 1] +> s)
    have h3 := push_false_step (List.replicate L false) ([1] +> s)
    exact zPt h1 (zPt h2 h3)

/-! ## Counter Increment and Overflow Transitions -/

theorem step_inc_on (w z : List Bool) (r : zB) (hw : 0 < rem w) (hz : 0 < rem z) :
    (Conf w (rdataOn z r)) [target_tm]⊢⁺ (Conf (incB w) (rdataOn (incB z) r)) :=
  zPt (de_scan_on z hz (data w) r) (cInc w (rdataOn (incB z) r) hw)

theorem steps_inc_on (n : Nat) (w z : List Bool) (r : zB) (hw : n ≤ rem w) (hz : n ≤ rem z) :
    (Conf w (rdataOn z r)) [target_tm]⊢* (Conf (iterInc n w) (rdataOn (iterInc n z) r)) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    have hw_n := rem_iterInc n w (by omega)
    have hz_n := rem_iterInc n z (by omega)
    have h1 := ih (by omega) (by omega)
    have h2 := step_inc_on (iterInc n w) (iterInc n z) r (by omega) (by omega)
    exact zSt h1 (zPs h2)

theorem step_inc_true (w : List Bool) (k : Nat) (r : zB) (hw : 0 < rem w) :
    (Conf w (rdataOn (List.replicate k true) ([0] +> r))) [target_tm]⊢⁺
    (Conf (incB w) (rdataOn (List.replicate k false) ([1] +> r))) :=
  zPt (de_scan_true k (data w) r) (cInc w (rdataOn (List.replicate k false) ([1] +> r)) hw)

theorem LOverflow_default (L : Nat) (z_1 : List Bool) (hz : 0 < rem z_1) :
    (Conf (List.replicate L true) (rdata z_1)) [target_tm]⊢⁺
    (Conf (List.replicate L false) ([1] +> rdata (incB z_1))) :=
  zPt (de_scan_on z_1 hz (data (List.replicate L true)) default) (cReset L (rdata (incB z_1)))

theorem ones3_comm_11 (n : Nat) (R : zB) :
    ones3 ^ n +> ([1, 1] +> R) = [1, 1] +> (ones3 ^ n +> R) := by
  induction n with
  | zero => simp only [z06, append_nil]
  | succ m ih => rw [zLp, append_assoc, ih]; rfl

theorem R101_on_core (k : Nat) (u z : List Bool) (hz : 0 < rem z) (r : zB) :
    (Conf u (rdataOn (List.replicate k true) ([1, 0, 1, 0, 0] +> rdataOn z r))) [target_tm]⊢⁺
    (Conf (true :: u) (ones3 ^ (k + 1) +> rdataOn (incB z) r)) := by
  have h1 := d_scan_true k ([0] +> data u) ([1, 0, 1, 0, 0] +> rdataOn z r)
  have h2 : ((ones3 ^ k +> ([0] +> data u)) {{|Q_B|}}> ([1, 0, 1, 0, 0] +> rdataOn z r)) [target_tm]⊢⁺
      (([0] +> ([1, 1, 1, 1] +> (ones3 ^ k +> ([0] +> data u)))) {{|Q_B|}}> rdataOn z r) := by
    execute
  have h3 := de_scan_on z hz ([1, 1, 1, 1] +> (ones3 ^ k +> ([0] +> data u))) r
  have h4 : (([1, 1, 1, 1] +> (ones3 ^ k +> ([0] +> data u))) <{{|Q_A|}} ([1] +> rdataOn (incB z) r)) [target_tm]⊢⁺
      ((ones3 ^ k +> ([0] +> data u)) <{{|Q_A|}} (ones3 +> ([1, 1] +> rdataOn (incB z) r))) := by
    unfold ones3; execute
  have h5 := c_sweep3 k ([0] +> data u) (ones3 +> ([1, 1] +> rdataOn (incB z) r))
  have h_pow : ones3 ^ k +> (ones3 +> ([1, 1] +> rdataOn (incB z) r)) =
      [1, 1] +> (ones3 ^ (k + 1) +> rdataOn (incB z) r) := by
    rw [← append_assoc, z09 ones3 k, ← zLp, ones3_comm_11 (k + 1)]
  rw [h_pow] at h5
  have h6 : (([0] +> data u) <{{|Q_A|}} ([1, 1] +> (ones3 ^ (k + 1) +> rdataOn (incB z) r))) [target_tm]⊢⁺
      (Conf (true :: u) (ones3 ^ (k + 1) +> rdataOn (incB z) r)) := by
    unfold Conf; simp only [data_cons, bit]; execute
  exact z03 h1 (zPt h2 (zPt h3 (zPt (z02 h4 h5) h6)))

theorem mode2_count (k : Nat) (w : List Bool) (r : zB) (hw : 2 ^ (k + 1) - 1 ≤ rem w) :
    (Conf w (rdataOn (List.replicate k false) ([0] +> r))) [target_tm]⊢*
    (Conf (iterInc (2 ^ (k + 1) - 1) w) (rdataOn (List.replicate k true) ([1] +> r))) := by
  have hp := pow2_pos k
  have h_pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have h_rem_f : rem (List.replicate k false) = 2 ^ k - 1 := rem_replicate_false k
  have h_iter_f : iterInc (2 ^ k - 1) (List.replicate k false) = List.replicate k true := by
    have := iterInc_rem_eq (List.replicate k false)
    rw [h_rem_f, List.length_replicate] at this
    exact this
  have h1 := steps_inc_on (2 ^ k - 1) w (List.replicate k false) ([0] +> r) (by omega) (by omega)
  rw [h_iter_f] at h1
  have h_rem_w1 : rem (iterInc (2 ^ k - 1) w) = rem w - (2 ^ k - 1) := rem_iterInc _ _ (by omega)
  have h2 := step_inc_true (iterInc (2 ^ k - 1) w) k r (by omega)
  have h_w2 : incB (iterInc (2 ^ k - 1) w) = iterInc (2 ^ k) w := by
    have : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    conv_rhs => rw [this, iterInc]
  rw [h_w2] at h2
  have h_rem_w2 : rem (iterInc (2 ^ k) w) = rem w - 2 ^ k := rem_iterInc _ _ (by omega)
  have h3 := steps_inc_on (2 ^ k - 1) (iterInc (2 ^ k) w) (List.replicate k false) ([1] +> r) (by omega) (by omega)
  rw [h_iter_f, ← iterInc_add] at h3
  have h_sum : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by omega
  rw [h_sum] at h3
  exact zSt h1 (zPs (z02 h2 h3))

theorem default_count (k0 : Nat) (w : List Bool) (r : zB) (hw : 2 ^ (k0 + 2) - 2 ≤ rem w) :
    (Conf w (rdataOn (true :: List.replicate k0 false) ([0] +> r))) [target_tm]⊢*
    (Conf (iterInc (2 ^ (k0 + 2) - 2) w) (rdataOn (List.replicate (k0 + 1) true) ([1] +> r))) := by
  have hp := pow2_pos k0
  have hp1 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (k0 + 2) = 4 * 2 ^ k0 := by rw [Nat.pow_succ, hp1]; omega
  have h_rem_z0 : rem (true :: List.replicate k0 false) = 2 ^ (k0 + 1) - 2 := by
    simp only [rem, rem_replicate_false]; omega
  have h_iter_z0 : iterInc (2 ^ (k0 + 1) - 2) (true :: List.replicate k0 false) = List.replicate (k0 + 1) true := by
    have := iterInc_rem_eq (true :: List.replicate k0 false)
    rw [h_rem_z0] at this
    simpa using this
  have h1 := steps_inc_on (2 ^ (k0 + 1) - 2) w (true :: List.replicate k0 false) ([0] +> r) (by omega) (by omega)
  rw [h_iter_z0] at h1
  have h_rem_w1 := rem_iterInc (2 ^ (k0 + 1) - 2) w (by omega)
  have h2 := step_inc_true (iterInc (2 ^ (k0 + 1) - 2) w) (k0 + 1) r (by omega)
  have h_w2 : incB (iterInc (2 ^ (k0 + 1) - 2) w) = iterInc (2 ^ (k0 + 1) - 1) w := by
    have : 2 ^ (k0 + 1) - 1 = (2 ^ (k0 + 1) - 2) + 1 := by omega
    conv_rhs => rw [this, iterInc]
  rw [h_w2] at h2
  have h_rem_w2 := rem_iterInc (2 ^ (k0 + 1) - 1) w (by omega)
  have h_rem_f := rem_replicate_false (k0 + 1)
  have h_iter_f : iterInc (2 ^ (k0 + 1) - 1) (List.replicate (k0 + 1) false) = List.replicate (k0 + 1) true := by
    have := iterInc_rem_eq (List.replicate (k0 + 1) false)
    rw [h_rem_f, List.length_replicate] at this
    exact this
  have h3 := steps_inc_on (2 ^ (k0 + 1) - 1) (iterInc (2 ^ (k0 + 1) - 1) w) (List.replicate (k0 + 1) false) ([1] +> r) (by omega) (by omega)
  rw [h_iter_f, ← iterInc_add] at h3
  have h_sum : 2 ^ (k0 + 1) - 1 + (2 ^ (k0 + 1) - 1) = 2 ^ (k0 + 2) - 2 := by omega
  rw [h_sum] at h3
  exact zSt h1 (zPs (z02 h2 h3))

theorem ones3_even_data (q : Nat) (w : List Bool) :
    [1] +> (ones3 ^ (2 * q) +> ([0] +> data w)) =
    data (List.replicate (3 * q) true ++ (false :: w)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    have h3q : 3 * (q + 1) = 3 + 3 * q := by omega
    rw [h2q, zLp, zLp, append_assoc, append_assoc]
    have h_step : [1] +> (ones3 +> (ones3 +> (ones3 ^ (2 * q) +> ([0] +> data w)))) =
        [1, 1, 1, 1, 1, 1] +> ([1] +> (ones3 ^ (2 * q) +> ([0] +> data w))) := rfl
    rw [h_step, ih, h3q, List.replicate_add, List.append_assoc]
    rfl

theorem step_B_11 (L R : zB) :
    (L {{|Q_B|}}> ([1, 1, 0, 0] +> R)) [target_tm]⊢⁺
    (([0] +> ([1] +> L)) {{|Q_B|}}> ([0, 0] +> R)) := by execute

theorem odd_ones3_QB_to_pad1 (p : Nat) (u : List Bool) (r : zB) :
    ((ones3 ^ (2 * p + 1) +> ([0] +> data u)) {{|Q_B|}}> ([1, 1, 0, 0] +> r)) [target_tm]⊢⁺
    (Conf (List.replicate (3 * p + 2) false ++ (true :: u)) ([0] +> r)) := by
  set k := 2 * p + 1
  set r0 := [0] +> r
  have h1 : ((ones3 ^ k +> ([0] +> data u)) {{|Q_B|}}> ([1, 1, 0, 0] +> r)) [target_tm]⊢⁺
      ((ones3 ^ k +> ([0] +> data u)) <{{|Q_A|}} (ones3 +> r0)) := by
    unfold ones3; execute
  have h2 := c_sweep3 k ([0] +> data u) (ones3 +> r0)
  have h_shift : ones3 ^ k +> (ones3 +> r0) = [1, 1] +> (ones3 ^ k +> ([1] +> r0)) := by
    clear h1 h2
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [zLp, append_assoc, ih]
      rfl
  rw [h_shift] at h2
  have h3 : (([0] +> data u) <{{|Q_A|}} ([1, 1] +> (ones3 ^ k +> ([1] +> r0)))) [target_tm]⊢⁺
      (Conf (true :: u) (ones3 ^ k +> ([1] +> r0))) := by
    unfold Conf; simp only [data_cons, bit]; execute
  have h_pow_split : ones3 ^ (2 * p + 1) +> ([1] +> r0) =
      ones3 ^ (2 * p) +> (ones3 +> ([1] +> r0)) := by
    rw [z09' ones3 (2 * p), append_assoc]
  rw [h_pow_split] at h2 h3
  have h4 := push_ones3_pair p (true :: u) (ones3 +> ([1] +> r0))
  have h5 : (Conf (List.replicate (3 * p) false ++ (true :: u)) (ones3 +> ([1] +> r0))) [target_tm]⊢⁺
      (Conf (List.replicate 2 false ++ (List.replicate (3 * p) false ++ (true :: u))) r0) := by
    unfold Conf ones3
    simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
    execute
  have h_rep : List.replicate 2 false ++ (List.replicate (3 * p) false ++ (true :: u)) =
      List.replicate (3 * p + 2) false ++ (true :: u) := by
    rw [← List.append_assoc, ← List.replicate_add]
    have : 2 + 3 * p = 3 * p + 2 := by omega
    rw [this]
  rw [h_rep] at h5
  exact zPt (z02 h1 h2) (zPt h3 (z03 h4 h5))

theorem rdata_shift1_false (k0 : Nat) (r : zB) :
    [0] +> rdataOn (List.replicate k0 false) ([1] +> r) =
    rdataOn (List.replicate k0 false) ([0] +> ([1] +> r)) := by
  induction k0 with
  | zero => rfl
  | succ k0 ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd0]
    change [0] +> ([0, 0, 0] +> rdataOn (List.replicate k0 false) ([1] +> r)) =
      [0, 0, 0] +> rdataOn (List.replicate k0 false) ([0] +> ([1] +> r))
    rw [← ih]
    rfl

theorem rdata_one_replicate_false_succ (k0 : Nat) (z3 : List Bool) :
    [1] +> rdata (List.replicate (k0 + 1) false ++ (true :: z3)) =
    rdataOn (true :: List.replicate k0 false) ([0] +> ([1] +> ([0, 0] +> rdata z3))) := by
  simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_append, rdataOn_cons, rblock, rd0, rd1]
  change [1, 0, 0] +> ([0] +> rdataOn (List.replicate k0 false) ([1] +> ([0, 0] +> rdata z3))) =
    [1, 0, 0] +> rdataOn (List.replicate k0 false) ([0] +> ([1] +> ([0, 0] +> rdata z3)))
  rw [rdata_shift1_false]

theorem zero2_rdataOn_replicate_false (k : Nat) (r : zB) :
    ([0, 0] +> rdataOn (List.replicate k false) r) =
    rdataOn (List.replicate k false) ([0, 0] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd0]
    change ([0, 0] +> ([0, 0, 0] +> rdataOn (List.replicate k false) r)) =
      [0, 0, 0] +> rdataOn (List.replicate k false) ([0, 0] +> r)
    rw [← ih]
    rfl

theorem zero1_rdataOn_replicate_false (k : Nat) (r : zB) :
    ([0] +> rdataOn (List.replicate k false) r) =
    rdataOn (List.replicate k false) ([0] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd0]
    change ([0] +> ([0, 0, 0] +> rdataOn (List.replicate k false) r)) =
      [0, 0, 0] +> rdataOn (List.replicate k false) ([0] +> r)
    rw [← ih]
    rfl

/-! ## Inductive Invariant `Inv` (Mode 0, Mode 1, and Mode 2) -/

inductive Inv : Cfg (Fin 2) (Fin 6) → Prop
  | mode0 (w z : List Bool) :
      true ∈ z →
      w.length ≥ z.length + 1 →
      rem w ≥ 2 ^ z.length →
      Inv (Conf w (rdata z))
  | mode1 (w z : List Bool) :
      true ∈ z →
      w.length ≥ z.length + 1 →
      rem w ≥ 2 ^ z.length →
      Inv (Conf w ([0] +> rdata z))
  | mode2 (w z : List Bool) :
      true ∈ z →
      w.length ≥ z.length + 1 →
      rem w ≥ 2 ^ z.length →
      Inv (Conf w ([0, 0] +> rdata z))

theorem step_default_to_mode0 (w_new : List Bool)
    (h_len2 : w_new.length ≥ 2) (h_rem3 : rem w_new ≥ 3) :
    ∃ c', ((Conf w_new default) [target_tm]⊢⁺ c') ∧ Inv c' := by
  have h_in : (default : zB) = rdataOn [false] default := by
    simp [rdataOn, rblock, rd0_default]
  have h1 : (Conf w_new default) [target_tm]⊢⁺ (Conf (incB w_new) (rdata [true])) := by
    rw [h_in]
    exact step_inc_on w_new [false] default (by omega) (by decide)
  refine ⟨Conf (incB w_new) (rdata [true]), h1, ?_⟩
  apply Inv.mode0
  · decide
  · rw [length_incB w_new (by omega)]; simp; omega
  · rw [rem_incB w_new (by omega)]; simp; omega

theorem ones3_1100_step (K : Nat) (w_2 s : List Bool)
    (h_len : w_2.length ≥ s.length + 1)
    (h_rem : rem w_2 ≥ 2 ^ s.length - 1)
    (h_cap : K ≥ 1 ∨ (w_2.length ≥ 2 ∧ rem w_2 ≥ 1)) :
    ∃ c', (((ones3 ^ K +> ([0] +> data w_2)) {{|Q_B|}}> ([1, 1, 0, 0] +> rdata s)) [target_tm]⊢⁺ c') ∧ Inv c' := by
  have hs_pos := pow2_pos s.length
  have hK_par : (∃ q, K = q + q) ∨ (∃ p, K = 2 * p + 1) := by
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · exact Or.inl ⟨K / 2, by omega⟩
    · exact Or.inr ⟨K / 2, by omega⟩
  rcases hK_par with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · have hq2 : q + q = 2 * q := by omega
    rw [hq2] at h_cap ⊢
    have h1 := step_B_11 (ones3 ^ (2 * q) +> ([0] +> data w_2)) (rdata s)
    rw [ones3_even_data q w_2] at h1
    set w_new := List.replicate (3 * q) true ++ (false :: w_2)
    have hw_new_len : w_new.length = 3 * q + 1 + w_2.length := by
      simp only [w_new, List.length_append, List.length_replicate, List.length_cons]; omega
    have hw_new_len2 : w_new.length ≥ 2 := by
      rcases h_cap with hq | ⟨hw2, _⟩ <;> omega
    have hp_3q := pow2_pos (3 * q)
    have hw_new_rem : rem w_new = 2 ^ (3 * q) * (2 * rem w_2 + 1) := by
      simp only [w_new, rem_append, List.length_replicate, rem_replicate_true, rem]; omega
    have hw_new_ge_s : rem w_new ≥ 2 ^ s.length := by
      have : 1 * (2 * rem w_2 + 1) ≤ 2 ^ (3 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul_right _ hp_3q
      omega
    have hw_new_ge_3 : rem w_new ≥ 3 := by
      rcases h_cap with hq | ⟨_, hr2⟩
      · have hq1 : 1 ≤ q := by omega
        have h3q : 3 * q = 3 * (q - 1) + 3 := by omega
        have hp_sub := pow2_pos (3 * (q - 1))
        have h_pow8 : 8 ≤ 2 ^ (3 * q) := by
          rw [h3q, Nat.pow_add]
          change 8 ≤ 2 ^ (3 * (q - 1)) * 8
          omega
        have : 8 * 1 ≤ 2 ^ (3 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul h_pow8 (by omega)
        omega
      · have : 1 * (2 * rem w_2 + 1) ≤ 2 ^ (3 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul_right _ hp_3q
        omega
    by_cases hs : true ∈ s
    · refine ⟨Conf w_new ([0, 0] +> rdata s), h1, ?_⟩
      exact Inv.mode2 w_new s hs (by omega) hw_new_ge_s
    · have hs_def : ([0, 0] +> rdata s) = default := by
        rw [eq_replicate_false_of_not_mem_true hs, rdata_replicate_false]
        simp [z00]
      rw [hs_def] at h1
      rcases step_default_to_mode0 w_new hw_new_len2 hw_new_ge_3 with ⟨c', h2, h_inv⟩
      exact ⟨c', zPt h1 h2, h_inv⟩
  · have h1 := odd_ones3_QB_to_pad1 p w_2 (rdata s)
    set w_new := List.replicate (3 * p + 2) false ++ (true :: w_2)
    have hw_new_len : w_new.length = 3 * p + 3 + w_2.length := by
      simp only [w_new, List.length_append, List.length_replicate, List.length_cons]; omega
    have hp_3p2 : 4 ≤ 2 ^ (3 * p + 2) := by
      rw [Nat.pow_add]
      have := pow2_pos (3 * p)
      change 4 ≤ 2 ^ (3 * p) * 4
      omega
    have hw_new_rem : rem w_new = 2 ^ (3 * p + 2) * (2 * rem w_2) + (2 ^ (3 * p + 2) - 1) := by
      simp only [w_new, rem_append, List.length_replicate, rem_replicate_false, rem]
    have hw_new_ge_s : rem w_new ≥ 2 ^ s.length := by
      have : 4 * (2 * rem w_2) ≤ 2 ^ (3 * p + 2) * (2 * rem w_2) := Nat.mul_le_mul_right _ hp_3p2
      omega
    have hw_new_ge_3 : rem w_new ≥ 3 := by omega
    by_cases hs : true ∈ s
    · refine ⟨Conf w_new ([0] +> rdata s), h1, ?_⟩
      exact Inv.mode1 w_new s hs (by omega) hw_new_ge_s
    · have hs_def : ([0] +> rdata s) = default := by
        rw [eq_replicate_false_of_not_mem_true hs, rdata_replicate_false]
        simp [z00]
      rw [hs_def] at h1
      rcases step_default_to_mode0 w_new (by omega) hw_new_ge_3 with ⟨c', h2, h_inv⟩
      exact ⟨c', zPt h1 h2, h_inv⟩

theorem step_one_rdata_true (w0 s' : List Bool)
    (h_len : w0.length ≥ s'.length) (h_len1 : w0.length ≥ 1)
    (h_rem : 2 * rem w0 + 1 ≥ 2 ^ s'.length) (h_rem1 : rem w0 ≥ 1) :
    ∃ c', ((Conf w0 ([1] +> rdata (true :: s'))) [target_tm]⊢⁺ c') ∧ Inv c' := by
  have h1 : (Conf w0 ([1] +> rdata (true :: s'))) [target_tm]⊢⁺
      (Conf (false :: w0) ([0, 0] +> rdata s')) :=
    push_false_step w0 ([0, 0] +> rdata s')
  set w_new := false :: w0
  have hw_new_len : w_new.length = w0.length + 1 := rfl
  have hw_new_rem : rem w_new = 2 * rem w0 + 1 := rfl
  by_cases hs' : true ∈ s'
  · refine ⟨Conf w_new ([0, 0] +> rdata s'), h1, ?_⟩
    exact Inv.mode2 w_new s' hs' (by omega) (by omega)
  · have hs'_def : ([0, 0] +> rdata s') = default := by
      rw [eq_replicate_false_of_not_mem_true hs', rdata_replicate_false]
      simp [z00]
    rw [hs'_def] at h1
    rcases step_default_to_mode0 w_new (by omega) (by omega) with ⟨c', h2, h_inv⟩
    exact ⟨c', zPt h1 h2, h_inv⟩

theorem step_one_rdata_false (k0 : Nat) (w0 s' : List Bool)
    (h_len : w0.length ≥ s'.length + 1)
    (h_rem : rem w0 ≥ (2 ^ (k0 + 2) - 2) + (2 ^ s'.length - 1)) :
    ∃ c', ((Conf w0 ([1] +> rdata (false :: List.replicate k0 false ++ (true :: s')))) [target_tm]⊢⁺ c') ∧ Inv c' := by
  have h_eq : (false :: List.replicate k0 false ++ (true :: s')) =
      List.replicate (k0 + 1) false ++ (true :: s') := rfl
  rw [h_eq, rdata_one_replicate_false_succ k0 s']
  have h1 := default_count k0 w0 ([1] +> ([0, 0] +> rdata s')) (by omega)
  set w_2 := iterInc (2 ^ (k0 + 2) - 2) w0
  have hw2_len : w_2.length = w0.length := length_iterInc _ _ (by omega)
  have hw2_rem : rem w_2 = rem w0 - (2 ^ (k0 + 2) - 2) := rem_iterInc _ _ (by omega)
  have h2 := d_scan_true (k0 + 1) ([0] +> data w_2) ([1, 1, 0, 0] +> rdata s')
  rcases ones3_1100_step (k0 + 1) w_2 s' (by omega) (by omega) (Or.inl (by omega)) with ⟨c', h3, h_inv⟩
  exact ⟨c', z03 (zSt h1 h2) h3, h_inv⟩

theorem mode1_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    ∃ c', ((Conf w ([0] +> rdata z)) [target_tm]⊢⁺ c') ∧ Inv c' := by
  rcases exists_split_first_true hz with ⟨k, s, rfl⟩
  have hz_len : (List.replicate k false ++ (true :: s)).length = (k + 1) + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have hs_pos := pow2_pos s.length
  have hk_pos := pow2_pos k
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_2k1 : 2 ^ (k + 1) - 1 ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rdata : ([0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([1, 0, 0] +> rdata s)) := by
    rw [rdata, rdataOn_append, zero1_rdataOn_replicate_false]
    rfl
  rw [h_rdata]
  have h1 := mode2_count k w ([1, 0, 0] +> rdata s) h_rem_2k1
  set w_2 := iterInc (2 ^ (k + 1) - 1) w
  have hw2_len : w_2.length = w.length := length_iterInc _ _ h_rem_2k1
  have hw2_rem : rem w_2 = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_2k1
  have hw2_ge : rem w_2 ≥ 2 ^ (s.length + 1) - 1 := by
    have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (k + 1) * (2 ^ s.length - 1) := Nat.mul_le_mul_right _ h_2k1_ge
    have h_dist : 2 ^ (k + 1) * (2 ^ s.length - 1) = 2 ^ (k + 1) * 2 ^ s.length - 2 ^ (k + 1) * 1 :=
      Nat.mul_sub_left_distrib (2 ^ (k + 1)) (2 ^ s.length) 1
    have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    rw [Nat.pow_succ]
    omega
  have h2 := d_scan_true k ([0] +> data w_2) ([1, 1, 0, 0] +> rdata s)
  have h_s1 : 2 ^ s.length ≤ 2 ^ (s.length + 1) := by rw [Nat.pow_succ]; omega
  rcases ones3_1100_step k w_2 s (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) with ⟨c', h3, h_inv⟩
  exact ⟨c', z03 (zSt h1 h2) h3, h_inv⟩

theorem mode2_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    ∃ c', ((Conf w ([0, 0] +> rdata z)) [target_tm]⊢⁺ c') ∧ Inv c' := by
  rcases exists_split_first_true hz with ⟨k, s, rfl⟩
  have hz_len : (List.replicate k false ++ (true :: s)).length = (k + 1) + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have hs_pos := pow2_pos s.length
  have hk_pos := pow2_pos k
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_2k1 : 2 ^ (k + 1) - 1 ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rdata : ([0, 0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([0, 1, 0, 0] +> rdata s)) := by
    rw [rdata, rdataOn_append, zero2_rdataOn_replicate_false]
    rfl
  rw [h_rdata]
  have h1 := mode2_count k w ([0, 1, 0, 0] +> rdata s) h_rem_2k1
  set w_inc := iterInc (2 ^ (k + 1) - 1) w
  have hw_inc_len : w_inc.length = w.length := length_iterInc _ _ h_rem_2k1
  have hw_inc_rem : rem w_inc = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_2k1
  have hw_inc_ge : rem w_inc ≥ 2 ^ (k + 1) * (2 ^ s.length - 1) + 1 := by
    have h_dist : 2 ^ (k + 1) * (2 ^ s.length - 1) = 2 ^ (k + 1) * 2 ^ s.length - 2 ^ (k + 1) * 1 :=
      Nat.mul_sub_left_distrib (2 ^ (k + 1)) (2 ^ s.length) 1
    have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_sf_rem : rem (s ++ [false]) = 2 ^ s.length + rem s := by
    rw [rem_append]; simp [rem]
  have h_sf_pos : 0 < rem (s ++ [false]) := by omega
  have h_rdata_sf : rdata s = rdataOn (s ++ [false]) default := by
    change rdata s = rdata (s ++ List.replicate 1 false)
    exact (rdata_append_replicate_false s 1).symm
  have h2 := R101_on_core k w_inc (s ++ [false]) h_sf_pos default
  rw [← h_rdata_sf] at h2
  set z1 := incB (s ++ [false])
  have hz1_len : z1.length = s.length + 1 := by
    simp only [z1, length_incB _ h_sf_pos, List.length_append, List.length_singleton]
  have hz1_rem : rem z1 = 2 ^ s.length + rem s - 1 := by
    simp only [z1, rem_incB _ h_sf_pos, h_sf_rem]
  have hz1_mem : true ∈ z1 := by
    apply true_mem_of_rem_lt
    have hs_le := rem_le s
    rw [hz1_len, hz1_rem, Nat.pow_succ]
    omega
  have h_step12 := z03 h1 h2
  have h_k_par : (∃ m, k = m + m) ∨ (∃ m, k = 2 * m + 1) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact Or.inl ⟨k / 2, by omega⟩
    · exact Or.inr ⟨k / 2, by omega⟩
  rcases h_k_par with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : m + m = 2 * m := by omega
    rw [hm2] at h_step12 hw_inc_ge h_len hz_len h_2k1_ge ⊢
    have h_pow_split : ones3 ^ (2 * m + 1) +> rdataOn z1 default =
        ones3 ^ (2 * m) +> ([1, 1] +> ([1] +> rdata z1)) := by
      rw [z09' ones3 (2 * m), append_assoc]; rfl
    rw [h_pow_split] at h_step12
    have h3a := push_ones3_pair m (true :: w_inc) ([1, 1] +> ([1] +> rdata z1))
    have h3b := push_false_step (List.replicate (3 * m) false ++ (true :: w_inc)) ([1] +> rdata z1)
    have h_w0_eq : false :: (List.replicate (3 * m) false ++ (true :: w_inc)) =
        List.replicate (3 * m + 1) false ++ (true :: w_inc) := by
      rw [← List.cons_append, ← List.replicate_succ]
    rw [h_w0_eq] at h3b
    set w0 := List.replicate (3 * m + 1) false ++ (true :: w_inc)
    have h_to_w0 := zPt h_step12 (z03 h3a h3b)
    have hw0_len : w0.length = 3 * m + 2 + w.length := by
      simp only [w0, List.length_append, List.length_replicate, List.length_cons, hw_inc_len]; omega
    have hp_3m1 : 2 ≤ 2 ^ (3 * m + 1) := by
      rw [Nat.pow_succ]; have := pow2_pos (3 * m); omega
    have hw0_rem : rem w0 = 2 ^ (3 * m + 1) * (2 * rem w_inc) + (2 ^ (3 * m + 1) - 1) := by
      simp only [w0, rem_append, List.length_replicate, rem_replicate_false, rem]
    have hw0_ge_4 : rem w0 ≥ 4 * rem w_inc + 1 := by
      have : 2 * (2 * rem w_inc) ≤ 2 ^ (3 * m + 1) * (2 * rem w_inc) := Nat.mul_le_mul_right _ hp_3m1
      omega
    rcases exists_split_first_true hz1_mem with ⟨k1, s', hz1_eq⟩
    have hz1_split_len : k1 + 1 + s'.length = s.length + 1 := by
      have := congrArg List.length hz1_eq
      simp only [List.length_append, List.length_replicate, List.length_cons] at this
      omega
    rw [hz1_eq] at h_to_w0
    cases k1 with
    | zero =>
      simp only [List.replicate, List.nil_append] at h_to_w0 hz1_split_len
      have hs'_len : s'.length = s.length := by omega
      have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (2 * m + 1) * (2 ^ s.length - 1) :=
        Nat.mul_le_mul_right _ h_2k1_ge
      rcases step_one_rdata_true w0 s' (by omega) (by omega) (by rw [hs'_len]; omega) (by omega) with ⟨c', h4, h_inv⟩
      exact ⟨c', zPt h_to_w0 h4, h_inv⟩
    | succ k0 =>
      simp only [List.replicate_succ, List.cons_append] at h_to_w0
      have hs_split : s.length = (k0 + 1) + s'.length := by omega
      have h_pow_s : 2 ^ s.length = 2 ^ (k0 + 1) * 2 ^ s'.length := by rw [hs_split, Nat.pow_add]
      have hp_k01 : 2 ≤ 2 ^ (k0 + 1) := by rw [Nat.pow_succ]; have := pow2_pos k0; omega
      have hp_k02 : 2 ^ (k0 + 2) = 2 * 2 ^ (k0 + 1) := by rw [Nat.pow_succ]; omega
      have hp_s' := pow2_pos s'.length
      have h_mul_2m1 : 2 * (2 ^ s.length - 1) ≤ 2 ^ (2 * m + 1) * (2 ^ s.length - 1) :=
        Nat.mul_le_mul_right _ h_2k1_ge
      have h_ge_k02 : 2 ^ (k0 + 2) * 1 ≤ 2 ^ (k0 + 2) * 2 ^ s'.length := Nat.mul_le_mul_left _ hp_s'
      have h_ge_s' : 4 * 2 ^ s'.length ≤ 2 ^ (k0 + 2) * 2 ^ s'.length := by
        apply Nat.mul_le_mul_right; omega
      have h_2s : 2 * (2 ^ s.length - 1) = 2 ^ (k0 + 2) * 2 ^ s'.length - 2 := by
        rw [Nat.mul_sub_left_distrib, h_pow_s, ← Nat.mul_assoc, ← hp_k02, Nat.mul_one]
      have h_w_inc_bound : rem w_inc ≥ 2 ^ (k0 + 2) * 2 ^ s'.length - 1 := by omega
      rcases step_one_rdata_false k0 w0 s' (by omega) (by omega) with ⟨c', h4, h_inv⟩
      exact ⟨c', zPt h_to_w0 h4, h_inv⟩
  · have h_even : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h_even] at h_step12
    have h3 := push_ones3_pair (m + 1) (true :: w_inc) (rdata z1)
    set w_new := List.replicate (3 * (m + 1)) false ++ (true :: w_inc)
    have h_all := z02 h_step12 h3
    refine ⟨Conf w_new (rdata z1), h_all, ?_⟩
    apply Inv.mode0 w_new z1 hz1_mem
    · simp only [w_new, List.length_append, List.length_replicate, List.length_cons, hw_inc_len, hz1_len]
      omega
    · simp only [w_new, rem_append, List.length_replicate, rem_replicate_false, rem, hz1_len]
      have hp_3m := pow2_pos (3 * (m + 1))
      have : 1 * (2 * rem w_inc) ≤ 2 ^ (3 * (m + 1)) * (2 * rem w_inc) := Nat.mul_le_mul_right _ hp_3m
      have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (2 * m + 1 + 1) * (2 ^ s.length - 1) :=
        Nat.mul_le_mul_right _ h_2k1_ge
      rw [Nat.pow_succ]
      omega

/-! ## Exact Halting Trajectory on the Overflow Boundary (`mode2_overflow_halts`) -/

theorem qb_1011_halts (L R : zB) :
    ∃ cfg, ((L {{|Q_B|}}> ([1, 0, 1, 1] +> R)) [target_tm]⊢⁺ cfg) ∧
      (step target_tm cfg).isNone := by
  refine ⟨(([0, 1, 1] +> L) {{|Q_F|}}> ([1] +> R)), ?_, ?_⟩
  · execute
  · simp only [step, append_cons, append_nil, Turing.ListBlank.head_cons, zDh]; rfl

theorem mode2_overflow_halts (m : Nat) :
    ∃ cfg, ((Conf (List.replicate (m + 1) false) ([1] +> rdata (List.replicate (m + 1) false ++ [true]))) [target_tm]⊢⁺ cfg) ∧
      (step target_tm cfg).isNone := by
  have hp := pow2_pos m
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, hp1]; omega
  have h_r_eq : ([1] +> rdata (List.replicate (m + 1) false ++ [true])) =
      rdataOn (true :: List.replicate m false) ([0] +> ([1] +> default)) := by
    rw [rdata_one_replicate_false_succ m []]
    simp only [rdata, rdataOn_nil, append_cons, append_nil, z00]
  rw [h_r_eq]
  have h_rem_z0 : rem (true :: List.replicate m false) = 2 ^ (m + 1) - 2 := by
    simp only [rem, rem_replicate_false]; omega
  have h_iter_z0 : iterInc (2 ^ (m + 1) - 2) (true :: List.replicate m false) = List.replicate (m + 1) true := by
    have := iterInc_rem_eq (true :: List.replicate m false)
    rw [h_rem_z0] at this
    simpa using this
  have h_rem_w0 : rem (List.replicate (m + 1) false) = 2 ^ (m + 1) - 1 := rem_replicate_false (m + 1)
  have h1 := steps_inc_on (2 ^ (m + 1) - 2) (List.replicate (m + 1) false) (true :: List.replicate m false)
    ([0] +> ([1] +> default)) (by omega) (by omega)
  rw [h_iter_z0] at h1
  set w1 := iterInc (2 ^ (m + 1) - 2) (List.replicate (m + 1) false)
  have hw1_rem : rem w1 = 1 := by
    have h_rw := rem_iterInc (2 ^ (m + 1) - 2) (List.replicate (m + 1) false) (by omega)
    simp only [w1, h_rw, h_rem_w0]
    omega
  have h2 := step_inc_true w1 (m + 1) ([1] +> default) (by omega)
  have hw1_inc : incB w1 = List.replicate (m + 1) true := by
    have h_eq : incB w1 = iterInc (2 ^ (m + 1) - 1) (List.replicate (m + 1) false) := by
      have : 2 ^ (m + 1) - 1 = (2 ^ (m + 1) - 2) + 1 := by omega
      conv_rhs => rw [this, iterInc]
    rw [h_eq]
    have := iterInc_rem_eq (List.replicate (m + 1) false)
    rw [h_rem_w0, List.length_replicate] at this
    exact this
  rw [hw1_inc] at h2
  have h_rep_m1 : rdataOn (List.replicate (m + 1) false) ([1] +> ([1] +> default)) =
      rdataOn (List.replicate 0 true) ([0] +> ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))) := by
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd0, List.replicate, rdataOn_nil, append_cons, append_nil]
  rw [h_rep_m1] at h2
  have h3a : (Conf (List.replicate (m + 1) true)
      (rdataOn (List.replicate 0 true) ([0] +> ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))))) [target_tm]⊢⁺
      (data (List.replicate (m + 1) true) <{{|Q_A|}}
        ([1] +> ([1] +> ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))))) :=
    de_scan_true 0 (data (List.replicate (m + 1) true))
      ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))
  have h3b := cReset (m + 1) ([1] +> ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default)))
  have h3c : (Conf (List.replicate (m + 1) false) ([1] +> ([1] +> ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))))) [target_tm]⊢⁺
      (Conf (List.replicate (m + 2) false) ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))) :=
    push_false_step (List.replicate (m + 1) false) ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default))
  have h_rem_m2 : 2 ^ (m + 1) - 1 ≤ rem (List.replicate (m + 2) false) := by
    rw [rem_replicate_false (m + 2)]; omega
  have h4 := mode2_count m (List.replicate (m + 2) false) ([0, 1, 1] +> default) h_rem_m2
  have h_r_m2 : rdataOn (List.replicate m false) ([0] +> ([0, 1, 1] +> default)) =
      ([0, 0] +> rdataOn (List.replicate m false) ([1, 1] +> default)) :=
    (zero2_rdataOn_replicate_false m ([1, 1] +> default)).symm
  rw [h_r_m2] at h4
  set w_fin := iterInc (2 ^ (m + 1) - 1) (List.replicate (m + 2) false)
  have h5 := d_scan_true m ([0] +> data w_fin) ([1] +> ([0, 1, 1] +> default))
  rcases qb_1011_halts (ones3 ^ m +> ([0] +> data w_fin)) default with ⟨cfg, h6, h_none⟩
  exact ⟨cfg, z03 h1 (zPt h2 (zPt h3a (zPt h3b (zPt (z02 h3c (zSt h4 h5)) h6)))), h_none⟩

/-! ## Mode 0 Step & Unconditional Cryptid-Style Closure of `Inv` -/

theorem mode0_cryptid_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    ∃ c', ((Conf w (rdata z)) [target_tm]⊢⁺ c') ∧
      (Inv c' ∨ (step target_tm c').isNone) := by
  set L := w.length
  have hz_pos : 1 ≤ z.length := by
    cases z with
    | nil => cases hz
    | cons _ _ => simp
  have hL_ge2 : 2 ≤ L := by omega
  set d := L - z.length
  have hd_pos : 1 ≤ d := by omega
  set v := z ++ List.replicate d false
  set u := v ++ [false]
  have hv_len : v.length = L := by
    simp only [v, List.length_append, List.length_replicate]; omega
  have hu_len : u.length = L + 1 := by
    simp only [u, List.length_append, List.length_singleton, hv_len]
  have hu_eq : z ++ List.replicate (d + 1) false = u := by
    simp only [u, v, List.append_assoc]
    congr 1
    rw [List.replicate_add]
    rfl
  have hrdata_u : rdata u = rdata z := by
    rw [← hu_eq, rdata_append_replicate_false]
  have h_rem_v_lt : rem v < 2 ^ L - 1 := by
    by_contra h_ge
    have hv_le := rem_le v
    rw [hv_len] at hv_le
    have hv_eq : v = List.replicate L false := by
      apply eq_of_rem_eq_of_length_eq
      · rw [hv_len, List.length_replicate]
      · rw [rem_replicate_false L]; omega
    have h_mem : true ∈ List.replicate L false := by
      rw [← hv_eq]
      exact List.mem_append_left _ hz
    exact Bool.noConfusion (List.eq_of_mem_replicate h_mem)
  have h_rem_u : rem u = 2 ^ L + rem v := by
    change rem (v ++ [false]) = 2 ^ L + rem v
    rw [rem_append, hv_len]
    simp [rem]
  have hw_le : rem w ≤ 2 ^ L - 1 := rem_le w
  have h_w_lt_u : rem w < rem u := by omega
  have h1 := steps_inc_on (rem w) w u default (le_refl _) (by omega)
  rw [show rdataOn u default = rdata u from rfl, hrdata_u, iterInc_rem_eq w] at h1
  have h_rem_iter_u : 0 < rem (iterInc (rem w) u) := by
    rw [rem_iterInc _ _ (by omega)]; omega
  have h2 := LOverflow_default L (iterInc (rem w) u) h_rem_iter_u
  have h_inc_iter : incB (iterInc (rem w) u) = iterInc (rem w + 1) u := rfl
  rw [h_inc_iter] at h2
  set z1 := iterInc (rem w + 1) u
  have hz1_len : z1.length = L + 1 := by
    rw [length_iterInc _ _ (by omega), hu_len]
  have hz1_rem : rem z1 = rem u - (rem w + 1) := rem_iterInc _ _ (by omega)
  have hz1_mem : true ∈ z1 := by
    apply true_mem_of_rem_lt
    rw [hz1_len, hz1_rem, Nat.pow_succ]
    have := pow2_pos z.length
    omega
  have h_step12 := z03 h1 h2
  rcases exists_split_first_true hz1_mem with ⟨k1, s', hz1_eq⟩
  have hz1_split_len : k1 + 1 + s'.length = L + 1 := by
    have := congrArg List.length hz1_eq
    simp only [List.length_append, List.length_replicate, List.length_cons] at this
    omega
  rw [hz1_eq] at h_step12
  cases k1 with
  | zero =>
    simp only [List.replicate, List.nil_append] at h_step12 hz1_split_len
    have hs'_len : s'.length = L := by omega
    have hp_L := pow2_pos L
    have h_rem_L : rem (List.replicate L false) = 2 ^ L - 1 := rem_replicate_false L
    have h_2L : 2 ≤ 2 ^ L := by
      have : L = (L - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; have := pow2_pos (L - 1); omega
    rcases step_one_rdata_true (List.replicate L false) s'
      (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
      (by rw [h_rem_L, hs'_len]; omega) (by rw [h_rem_L]; omega)
      with ⟨c', h3, h_inv⟩
    exact ⟨c', zPt h_step12 h3, Or.inl h_inv⟩
  | succ k0 =>
    cases s' with
    | nil =>
      simp only [List.length_nil] at hz1_split_len
      have hk0_L : L = k0 + 1 := by omega
      rw [hk0_L] at h_step12
      rcases mode2_overflow_halts k0 with ⟨cfg, h_halt, h_none⟩
      exact ⟨cfg, zPt h_step12 h_halt, Or.inr h_none⟩
    | cons b s_tail =>
      simp only [List.replicate_succ, List.cons_append] at h_step12
      set s_ne := b :: s_tail
      have hs_ne_len : s_ne.length = s_tail.length + 1 := rfl
      have hL_split : L = (k0 + 1) + s_ne.length := by omega
      have h_pow_L : 2 ^ L = 2 ^ (k0 + 1) * 2 ^ s_ne.length := by rw [hL_split, Nat.pow_add]
      have hp_k01 := pow2_pos (k0 + 1)
      have hp_k02 : 2 ^ (k0 + 2) = 2 * 2 ^ (k0 + 1) := by rw [Nat.pow_succ]; omega
      have hp_sne : 2 ≤ 2 ^ s_ne.length := by
        rw [hs_ne_len, Nat.pow_succ]; have := pow2_pos s_tail.length; omega
      have h_mul_sne : 1 * (2 ^ s_ne.length - 2) ≤ 2 ^ (k0 + 1) * (2 ^ s_ne.length - 2) :=
        Nat.mul_le_mul_right _ hp_k01
      have h_dist : 2 ^ (k0 + 1) * (2 ^ s_ne.length - 2) = 2 ^ (k0 + 1) * 2 ^ s_ne.length - 2 ^ (k0 + 1) * 2 :=
        Nat.mul_sub_left_distrib _ _ _
      have h_le_mul2 : 2 ^ (k0 + 1) * 2 ≤ 2 ^ (k0 + 1) * 2 ^ s_ne.length :=
        Nat.mul_le_mul_left _ hp_sne
      have h_rem_L : rem (List.replicate L false) = 2 ^ L - 1 := rem_replicate_false L
      rcases step_one_rdata_false k0 (List.replicate L false) s_ne
        (by rw [List.length_replicate]; omega) (by rw [h_rem_L, h_pow_L]; omega)
        with ⟨c', h3, h_inv⟩
      exact ⟨c', zPt h_step12 h3, Or.inl h_inv⟩

theorem inv_cryptid_closed (c : Cfg (Fin 2) (Fin 6)) (h : Inv c) :
    ∃ c', (c [target_tm]⊢⁺ c') ∧ (Inv c' ∨ (step target_tm c').isNone) := by
  rcases h with ⟨w, z, hz, h_len, h_rem⟩ | ⟨w, z, hz, h_len, h_rem⟩ | ⟨w, z, hz, h_len, h_rem⟩
  · exact mode0_cryptid_step w z hz h_len h_rem
  · rcases mode1_step w z hz h_len h_rem with ⟨c', h_step, h_inv⟩
    exact ⟨c', h_step, Or.inl h_inv⟩
  · rcases mode2_step w z hz h_len h_rem with ⟨c', h_step, h_inv⟩
    exact ⟨c', h_step, Or.inl h_inv⟩

theorem init_inv_mode0 : ∃ c, ((init []) [target_tm]⊢⁺ c) ∧ Inv c := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = (default {{0}}> default) := rfl
  have h1 : ((init []) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      (Conf [false, false] (rdata [true])) := by
    rw [h_init]
    unfold Conf rdata
    simp only [data_cons, data_nil, bit, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons, append_nil, z00]
    execute
  refine ⟨Conf [false, false] (rdata [true]), h1, ?_⟩
  exact Inv.mode0 [false, false] [true] (by decide) (by decide) (by decide)

/-! ## `HasSegmentedReduction` Witness Packaging -/

inductive SegMode where
  | mode0
  | mode1
  | mode2
deriving DecidableEq, Repr

abbrev SegState := SegMode × List Bool × List Bool

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def lblock (b : Bool) : zF := [1, bit b]

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget [0], .finWord (s.2.1.map lblock), .gadget [1, 1]]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rblock)]

theorem evalSegRegion_lblock (w : List Bool) :
    evalSegRegion (.finWord (w.map lblock)) +> ([1, 1] +> (default : zB)) = data w := by
  induction w with
  | nil => simp [evalSegRegion, data, append_nil]
  | cons b rest ih =>
    simp only [List.map_cons, evalSegRegion, data, lblock, ← ih]
    exact append_assoc [1, bit b] (evalSegRegion (.finWord (rest.map lblock))) ([1, 1] +> default)

theorem evalSegRegion_rblock (z : List Bool) :
    evalSegRegion (.finWord (z.map rblock)) +> (default : zB) = rdata z := by
  induction z with
  | nil => simp [evalSegRegion, rdata, rdataOn, append_nil]
  | cons b rest ih =>
    simp only [List.map_cons, evalSegRegion, rdata, rdataOn_cons, ← ih]
    exact append_assoc (rblock b) (evalSegRegion (.finWord (rest.map rblock))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (w z : List Bool) :
    evalSegmentedHalf (segsL (m, w, z)) = [0] +> data w := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_lblock]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (w z : List Bool) :
    evalSegmentedHalf (segsR (m, w, z)) = rdata z :=
  evalSegRegion_rblock z

theorem noFactor_11_cons_zero (t : zB) (h : WordRunStack.NoFactor [1, 1] t) :
    WordRunStack.NoFactor [1, 1] ((0 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1] (0 : Fin 2) t h 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_11_rdata : ∀ z : List Bool, WordRunStack.NoFactor [1, 1] (rdata z)
  | [] => WordRunStack.noFactor_default [1, 1] 0 (by decide) (by decide)
  | b :: z => by
    have ih := noFactor_11_rdata z
    have h2 := noFactor_11_cons_zero _ (noFactor_11_cons_zero _ ih)
    cases b with
    | false =>
      simp only [rdata, rdataOn_cons, rblock, rd0, append_cons, append_nil]
      exact noFactor_11_cons_zero _ h2
    | true =>
      simp only [rdata, rdataOn_cons, rblock, rd1, append_cons, append_nil]
      exact WordRunStack.noFactor_cons_of_nth_ne [1, 1] (1 : Fin 2) _ h2 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

def ValidSeg (s : SegState) : Prop :=
  true ∈ s.2.2 ∧
  s.2.1.length ≥ s.2.2.length + 1 ∧
  rem s.2.1 ≥ 2 ^ s.2.2.length

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1]
    (fun ⟨_, _, z⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_11_rdata z)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List Bool → List Bool → Cfg (Fin 2) (Fin 6)
  | .mode0, w, z => Conf w (rdata z)
  | .mode1, w, z => Conf w ([0] +> rdata z)
  | .mode2, w, z => Conf w ([0, 0] +> rdata z)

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
  | mode0 =>
    refine ⟨Q_B, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, w, z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mode1 =>
    refine ⟨Q_B, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, w, z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mode2 =>
    refine ⟨Q_B, .id [], .id [0, 0], by decide, by decide, ?_⟩
    rintro ⟨_, w, z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

theorem data_nth_zero : ∀ u : List Bool, (data u).nth 0 = 1
  | [] => by
    simp only [data, append_cons, append_nil]
    exact WordRunStack.nth_cons_zero (1 : Fin 2) _
  | _ :: _ => by
    simp only [data, append_cons, append_nil]
    exact WordRunStack.nth_cons_zero (1 : Fin 2) _

theorem noFactor_001_data : ∀ u : List Bool, WordRunStack.NoFactor [0, 0, 1] (data u)
  | [] => by
    simp only [data, append_cons, append_nil]
    have hd : WordRunStack.NoFactor [0, 0, 1] (default : zB) :=
      WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
    have h1 : WordRunStack.NoFactor [0, 0, 1] ((1 : Fin 2) >> (default : zB)) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) default hd 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | b :: u => by
    have ih := noFactor_001_data u
    simp only [data, append_cons, append_nil]
    have hb : WordRunStack.NoFactor [0, 0, 1] (bit b >> data u) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (bit b) (data u) ih 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, data_nth_zero u]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) (bit b >> data u) hb 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_zero_data (w : List Bool) :
    WordRunStack.NoFactor [0, 0, 1] ([0] +> data w) := by
  simp only [append_cons, append_nil]
  exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) (data w) (noFactor_001_data w) 1 (by decide)
    (by rw [WordRunStack.nth_cons_one, data_nth_zero w]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, w, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_zero_data w)

theorem exists_validSeg_of_inv {c : Cfg (Fin 2) (Fin 6)} (h : Inv c) :
    ∃ s', ValidSeg s' ∧ c = evalCfg s' := by
  rcases h with ⟨w, z, hz, h_len, h_rem⟩ | ⟨w, z, hz, h_len, h_rem⟩ | ⟨w, z, hz, h_len, h_rem⟩
  · exact ⟨(.mode0, w, z), ⟨hz, h_len, h_rem⟩, rfl⟩
  · exact ⟨(.mode1, w, z), ⟨hz, h_len, h_rem⟩, rfl⟩
  · exact ⟨(.mode2, w, z), ⟨hz, h_len, h_rem⟩, rfl⟩

theorem inv_of_validSeg {s : SegState} (h : ValidSeg s) : Inv (evalCfg s) := by
  rcases s with ⟨m, w, z⟩
  rcases h with ⟨hz, h_len, h_rem⟩
  cases m with
  | mode0 => exact Inv.mode0 w z hz h_len h_rem
  | mode1 => exact Inv.mode1 w z hz h_len h_rem
  | mode2 => exact Inv.mode2 w z hz h_len h_rem

theorem init_reaches_segmented_system :
    ∃ s₀, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  rcases init_inv_mode0 with ⟨c₀, h_step, h_inv⟩
  rcases exists_validSeg_of_inv h_inv with ⟨s₀, h_valid, rfl⟩
  exact ⟨s₀, h_valid, h_step⟩

theorem segmented_step_sound (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases inv_cryptid_closed (evalCfg s) (inv_of_validSeg h) with ⟨cfg', h_step, h_inv | h_none⟩
  · exact ⟨cfg', h_step, Or.inl (exists_validSeg_of_inv h_inv)⟩
  · exact ⟨cfg', h_step, Or.inr h_none⟩

theorem segmented_system_closed (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s h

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
    ⟨[.mode0, .mode1, .mode2], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inr segsR_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH
