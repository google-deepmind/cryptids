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
# Busy Beaver Machine `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 2, Stmt.write 1 Dir.left)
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
local notation3 l " {{|" q "|}}> " r => (r <{{q}} l)
local notation3 l " <{{|" q "|}} " r => (r {{q}}> l)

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

/-! ## Binary Counter Encodings -/

def bit : Bool → Fin 2
  | false => 0
  | true => 1

def data : List Bool → zB
  | [] => [1, 1] +> default
  | b :: u => [1, bit b] +> data u

@[simp] theorem data_nil : data [] = [1, 1] +> default := rfl
@[simp] theorem data_cons (b : Bool) (u : List Bool) : data (b :: u) = [1, bit b] +> data u := rfl

abbrev rd0 : zF := [0, 0, 0, 0, 0]
abbrev rd1 : zF := [1, 0, 0, 0, 0]
abbrev ones5 : zF := [1, 1, 1, 1, 1]

def rblock : Bool → zF
  | false => rd0
  | true => rd1

def rdataOn : List Bool → zB → zB
  | [], r => r
  | b :: z, r => rblock b +> rdataOn z r

abbrev rdata (z : List Bool) : zB := rdataOn z default

def Conf (w : List Bool) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  (([0] +> data w) {{|Q_A|}}> r)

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
    ∃ k s, z = List.replicate k true ++ (false :: s) /\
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

/-! ## Micro-Step Scan and Sweep Primitives -/

theorem d_scan_true (k : Nat) (L r : zB) :
    (L {{|Q_A|}}> rdataOn (List.replicate k true) r) [target_tm]⊢*
    ((ones5 ^ k +> L) {{|Q_A|}}> r) := by
  induction k generalizing L with
  | zero =>
    simp only [List.replicate, rdataOn_nil, z06, append_nil]
    exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd1]
    have h1 : (L {{|Q_A|}}> ([1, 0, 0, 0, 0] +> rdataOn (List.replicate k true) r)) [target_tm]⊢⁺
        ((ones5 +> L) {{|Q_A|}}> rdataOn (List.replicate k true) r) := by
      unfold ones5; execute
    have h2 := zSt (zPs h1) (ih (ones5 +> L))
    have h_eq : ones5 ^ (k + 1) +> L = ones5 ^ k +> (ones5 +> L) := by
      rw [z09' ones5 k, append_assoc]
    rw [h_eq]
    exact h2

theorem e_sweep5 (k : Nat) (L R : zB) :
    ((ones5 ^ k +> L) <{{|Q_B|}} R) [target_tm]⊢*
    (L <{{|Q_B|}} (rd0 ^ k +> R)) := by
  induction k generalizing R with
  | zero =>
    simp only [z06, append_nil]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_lhs : ones5 ^ (k + 1) +> L = ones5 +> (ones5 ^ k +> L) := by
      rw [zLp, append_assoc]
    have h_rhs : rd0 ^ (k + 1) +> R = rd0 ^ k +> (rd0 +> R) := by
      rw [z09' rd0 k, append_assoc]
    rw [h_lhs, h_rhs]
    have h1 : ((ones5 +> (ones5 ^ k +> L)) <{{|Q_B|}} R) [target_tm]⊢⁺
        ((ones5 ^ k +> L) <{{|Q_B|}} (rd0 +> R)) := by
      unfold ones5 rd0; execute
    exact zSt (zPs h1) (ih (rd0 +> R))

theorem c_sweep5 (k : Nat) (L R : zB) :
    ((ones5 ^ k +> L) <{{|Q_C|}} R) [target_tm]⊢*
    (L <{{|Q_C|}} (ones5 ^ k +> R)) := by
  induction k generalizing R with
  | zero =>
    simp only [z06, append_nil]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_lhs : ones5 ^ (k + 1) +> L = ones5 +> (ones5 ^ k +> L) := by
      rw [zLp, append_assoc]
    have h_rhs : ones5 ^ (k + 1) +> R = ones5 ^ k +> (ones5 +> R) := by
      rw [z09' ones5 k, append_assoc]
    rw [h_lhs, h_rhs]
    have h1 : ((ones5 +> (ones5 ^ k +> L)) <{{|Q_C|}} R) [target_tm]⊢⁺
        ((ones5 ^ k +> L) <{{|Q_C|}} (ones5 +> R)) := by
      unfold ones5; execute
    exact zSt (zPs h1) (ih (ones5 +> R))

theorem de_scan_true (k : Nat) (L r : zB) :
    (([0] +> L) {{|Q_A|}}> rdataOn (List.replicate k true) ([0] +> r)) [target_tm]⊢⁺
    (L <{{|Q_C|}} ([1] +> rdataOn (List.replicate k false) ([1] +> r))) := by
  have h1 := d_scan_true k ([0] +> L) ([0] +> r)
  have h2 : ((ones5 ^ k +> ([0] +> L)) {{|Q_A|}}> ([0] +> r)) [target_tm]⊢⁺
      ((ones5 ^ k +> ([0] +> L)) <{{|Q_B|}} ([1] +> r)) := by execute
  have h3 := e_sweep5 k ([0] +> L) ([1] +> r)
  have h4 : (([0] +> L) <{{|Q_B|}} (rd0 ^ k +> ([1] +> r))) [target_tm]⊢⁺
      (L <{{|Q_C|}} ([1] +> (rd0 ^ k +> ([1] +> r)))) := by execute
  have h24 := zPt (z02 h2 h3) h4
  rw [rd0_pow_rdataOn] at h24
  exact z03 h1 h24

theorem de_scan_on (z : List Bool) (hz : 0 < rem z) (L r : zB) :
    (([0] +> L) {{|Q_A|}}> rdataOn z r) [target_tm]⊢⁺
    (L <{{|Q_C|}} ([1] +> rdataOn (incB z) r)) := by
  rcases exists_split_first_false hz with ⟨k, s, hz_eq, hinc_eq⟩
  have h := de_scan_true k L ([0, 0, 0, 0] +> rdataOn s r)
  have h_in : rdataOn (List.replicate k true) ([0] +> ([0, 0, 0, 0] +> rdataOn s r)) = rdataOn z r := by
    rw [hz_eq, rdataOn_append]; rfl
  have h_out : rdataOn (List.replicate k false) ([1] +> ([0, 0, 0, 0] +> rdataOn s r)) = rdataOn (incB z) r := by
    rw [hinc_eq, rdataOn_append]; rfl
  rw [h_in, h_out] at h
  exact h

theorem push_false_step (w : List Bool) (s : zB) :
    (Conf w ([1, 1] +> s)) [target_tm]⊢⁺ (Conf (false :: w) s) := by
  unfold Conf; simp only [data_cons, bit]; execute

theorem push_ones5_pair (m : Nat) (u : List Bool) (s : zB) :
    (Conf u (ones5 ^ (2 * m) +> s)) [target_tm]⊢* (Conf (List.replicate (5 * m) false ++ u) s) := by
  induction m generalizing u with
  | zero =>
    simp only [Nat.mul_zero, z06, append_nil, List.replicate, List.nil_append]
    exact ⟨0, rfl⟩
  | succ m ih =>
    have h_mul : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h_mul, zLp, zLp, append_assoc, append_assoc]
    have h1 : (Conf u (ones5 +> (ones5 +> (ones5 ^ (2 * m) +> s)))) [target_tm]⊢⁺
        (Conf (List.replicate 5 false ++ u) (ones5 ^ (2 * m) +> s)) := by
      unfold Conf ones5
      simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
      execute
    have h2 := zSt (zPs h1) (ih (List.replicate 5 false ++ u))
    have h_rep : List.replicate (5 * m) false ++ (List.replicate 5 false ++ u) =
        List.replicate (5 * (m + 1)) false ++ u := by
      rw [← List.append_assoc, ← List.replicate_add]
      have : 5 * m + 5 = 5 * (m + 1) := by omega
      rw [this]
    rw [h_rep] at h2
    exact h2

theorem cInc (w : List Bool) (s : zB) (hw : 0 < rem w) :
    (data w <{{|Q_C|}} ([1] +> s)) [target_tm]⊢⁺ (Conf (incB w) s) := by
  induction w generalizing s with
  | nil => simp [rem] at hw
  | cons b u ih =>
    cases b
    · unfold Conf incB; simp only [data_cons, bit]; execute
    · simp only [rem] at hw
      have h1 : (data (true :: u) <{{|Q_C|}} ([1] +> s)) [target_tm]⊢⁺
          (data u <{{|Q_C|}} ([1] +> ([1, 1] +> s))) := by
        simp only [data_cons, bit]; execute
      have h2 := ih ([1, 1] +> s) (by omega)
      have h3 := push_false_step (incB u) s
      exact zPt h1 (zPt h2 h3)

theorem cReset (L : Nat) (s : zB) :
    (data (List.replicate L true) <{{|Q_C|}} ([1] +> s)) [target_tm]⊢⁺
    (Conf (List.replicate L false) ([1] +> s)) := by
  induction L generalizing s with
  | zero => unfold Conf; simp only [List.replicate, data_nil]; execute
  | succ L ih =>
    simp only [List.replicate_succ]
    have h1 : (data (true :: List.replicate L true) <{{|Q_C|}} ([1] +> s)) [target_tm]⊢⁺
        (data (List.replicate L true) <{{|Q_C|}} ([1] +> ([1, 1] +> s))) := by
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

theorem LOverflow (L : Nat) (z_tail : List Bool) :
    (Conf (List.replicate L true) (rdata (false :: z_tail))) [target_tm]⊢⁺
    (Conf (List.replicate (L + 1) false) ([0, 0, 0, 0] +> rdata z_tail)) := by
  have hz : 0 < rem (false :: z_tail) := by simp [rem]
  have h1 := de_scan_on (false :: z_tail) hz (data (List.replicate L true)) default
  have h2 := cReset L (rdata (true :: z_tail))
  have h3 : (Conf (List.replicate L false) ([1] +> rdata (true :: z_tail))) [target_tm]⊢⁺
      (Conf (List.replicate (L + 1) false) ([0, 0, 0, 0] +> rdata z_tail)) := by
    simp only [List.replicate_succ]
    exact push_false_step (List.replicate L false) ([0, 0, 0, 0] +> rdata z_tail)
  exact zPt h1 (zPt h2 h3)

theorem LOverflow_default (L : Nat) (z_1 : List Bool) (hz : 0 < rem z_1) :
    (Conf (List.replicate L true) (rdata z_1)) [target_tm]⊢⁺
    (Conf (List.replicate L false) ([1] +> rdata (incB z_1))) :=
  zPt (de_scan_on z_1 hz (data (List.replicate L true)) default) (cReset L (rdata (incB z_1)))

theorem R10001_core (k : Nat) (u : List Bool) (r : zB) :
    (Conf u (rdataOn (List.replicate k true) ([1, 0, 0, 0, 1] +> r))) [target_tm]⊢⁺
    (Conf (true :: u) (ones5 ^ k +> ([1, 1, 1] +> r))) := by
  have h1 := d_scan_true k ([0] +> data u) ([1, 0, 0, 0, 1] +> r)
  have h2 : ((ones5 ^ k +> ([0] +> data u)) {{|Q_A|}}> ([1, 0, 0, 0, 1] +> r)) [target_tm]⊢⁺
      ((ones5 ^ k +> ([0] +> data u)) <{{|Q_C|}} (ones5 +> r)) := by
    unfold ones5; execute
  have h3 := c_sweep5 k ([0] +> data u) (ones5 +> r)
  have h_pow : ones5 ^ k +> (ones5 +> r) = ones5 +> (ones5 ^ k +> r) := by
    rw [← append_assoc, z09 ones5 k, append_assoc]
  rw [h_pow] at h3
  have h4 : (([0] +> data u) <{{|Q_C|}} (ones5 +> (ones5 ^ k +> r))) [target_tm]⊢⁺
      (Conf (true :: u) (ones5 ^ k +> ([1, 1, 1] +> r))) := by
    have h4a : (([0] +> data u) <{{|Q_C|}} (ones5 +> (ones5 ^ k +> r))) [target_tm]⊢⁺
        (Conf (true :: u) ([1, 1, 1] +> (ones5 ^ k +> r))) := by
      unfold Conf ones5; simp only [data_cons, bit]; execute
    have h_comm : [1, 1, 1] +> (ones5 ^ k +> r) = ones5 ^ k +> ([1, 1, 1] +> r) := by
      clear h1 h2 h3 h_pow h4a
      induction k with
      | zero => simp only [z06, append_nil]
      | succ k ih =>
        rw [zLp, append_assoc, append_assoc, ← ih]
        rfl
    rw [h_comm] at h4a
    exact h4a
  exact z03 h1 (zPt (z02 h2 h3) h4)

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

/-! ## Inductive Invariant `Inv` (Mode 1 and Mode 2) -/

inductive Inv : Cfg (Fin 2) (Fin 6) → Prop
  | mode1 (w z : List Bool) :
      (∃ w_tail, w = false :: w_tail) →
      (∃ z_tail, z = true :: z_tail) →
      w.length ≥ z.length + 1 →
      rem w ≥ 2 ^ z.length →
      Inv (Conf w (rdata z))
  | mode2 (w z : List Bool) :
      true ∈ z →
      w.length ≥ z.length + 1 →
      rem w ≥ 2 ^ z.length →
      Inv (Conf w ([0, 0, 0, 0] +> rdata z))

theorem mode1_step (w z : List Bool)
    (hw_head : ∃ w_tail, w = false :: w_tail)
    (hz_head : ∃ z_tail, z = true :: z_tail)
    (h_len : w.length ≥ z.length + 1)
    (h_rem : rem w ≥ 2 ^ z.length) :
    ∃ c', ((Conf w (rdata z)) [target_tm]⊢⁺ c') /\ Inv c' := by
  rcases hw_head with ⟨w_tail, rfl⟩
  rcases hz_head with ⟨z_tail, rfl⟩
  set L := (false :: w_tail).length
  set d := w_tail.length - z_tail.length
  have hd_pos : 1 ≤ d := by simp only [L, List.length_cons] at h_len; omega
  set v := z_tail ++ List.replicate d false
  set u := v ++ [false]
  have hv_len : v.length = w_tail.length := by
    simp only [v, List.length_append, List.length_replicate]; omega
  have hu_len : u.length = L := by
    simp only [u, L, List.length_append, List.length_cons, List.length_nil, hv_len]
  have hu_eq : z_tail ++ List.replicate (d + 1) false = u := by
    simp only [u, v, List.append_assoc]
    congr 1
    rw [List.replicate_add]
    rfl
  have hrdata_u : rdata (true :: u) = rdata (true :: z_tail) := by
    rw [← hu_eq]
    have : (true :: (z_tail ++ List.replicate (d + 1) false)) = (true :: z_tail) ++ List.replicate (d + 1) false := rfl
    rw [this, rdata_append_replicate_false]
  have hrem_u_ge : rem u ≥ 2 ^ w_tail.length := by
    simp only [u, rem_append, hv_len, rem]; omega
  have hrem_wt_le := rem_le w_tail
  have h_wt_pos := pow2_pos w_tail.length
  have h_rem_wt_le_u : rem w_tail + 1 ≤ rem u := by omega
  have h_rem_w_le_tu : rem (false :: w_tail) ≤ rem (true :: u) := by
    simp only [rem]; omega
  have h1 := steps_inc_on (rem (false :: w_tail)) (false :: w_tail) (true :: u) default (le_refl _) h_rem_w_le_tu
  rw [show rdataOn (true :: u) default = rdata (true :: u) from rfl, hrdata_u] at h1
  rw [iterInc_rem_eq (false :: w_tail)] at h1
  set z' := iterInc (rem w_tail + 1) u
  have hz'_len : z'.length = L := by
    rw [length_iterInc _ _ h_rem_wt_le_u, hu_len]
  have hz'_rem : rem z' = rem u - (rem w_tail + 1) := rem_iterInc _ _ h_rem_wt_le_u
  have h_iter_tu : iterInc (rem (false :: w_tail)) (true :: u) = false :: z' := by
    apply eq_of_rem_eq_of_length_eq
    · rw [length_iterInc _ _ h_rem_w_le_tu, List.length_cons, List.length_cons, hu_len, hz'_len]
    · rw [rem_iterInc _ _ h_rem_w_le_tu]
      simp only [rem, hz'_rem]
      omega
  rw [h_iter_tu] at h1
  have h2 := LOverflow L z'
  have h_step := z03 h1 h2
  refine ⟨Conf (List.replicate (L + 1) false) ([0, 0, 0, 0] +> rdata z'), h_step, ?_⟩
  apply Inv.mode2
  · apply true_mem_of_rem_lt
    have hu_le := rem_le u
    rw [hu_len] at hu_le
    rw [hz'_len, hz'_rem]
    omega
  · simp [hz'_len]
  · rw [rem_replicate_false (L + 1), hz'_len, Nat.pow_succ]
    have := pow2_pos L
    omega

theorem mode2_step_even (w s : List Bool) (m : Nat)
    (h_len : w.length ≥ (List.replicate (m + m) false ++ (true :: s)).length + 1)
    (h_rem : rem w ≥ 2 ^ (List.replicate (m + m) false ++ (true :: s)).length) :
    ∃ c', ((Conf w ([0, 0, 0, 0] +> rdata (List.replicate (m + m) false ++ (true :: s)))) [target_tm]⊢⁺ c') /\ Inv c' := by
  set k := m + m
  have hz_len : (List.replicate k false ++ (true :: s)).length = k + 1 + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have hk_pos := pow2_pos k
  have hs_pos := pow2_pos s.length
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_ge_2k1 : 2 ^ (k + 1) - 1 ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rdata_z : ([0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
    clear h_len h_rem h_rem_ge_2k1 h_pow_z hz_len hk_pos hs_pos h_2k1_ge
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd0]
      change ([0, 0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s)))) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)))
      rw [← ih]
      rfl
  have h1 := mode2_count k w ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)) h_rem_ge_2k1
  rw [← h_rdata_z] at h1
  set w_inc := iterInc (2 ^ (k + 1) - 1) w
  have hw_inc_len : w_inc.length = w.length := length_iterInc _ _ h_rem_ge_2k1
  have hw_inc_rem : rem w_inc = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_ge_2k1
  have hw_inc_ge : rem w_inc ≥ 2 ^ (s.length + 1) - 1 := by
    have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (k + 1) * (2 ^ s.length - 1) := Nat.mul_le_mul_right _ h_2k1_ge
    have h_dist : 2 ^ (k + 1) * (2 ^ s.length - 1) = 2 ^ (k + 1) * 2 ^ s.length - 2 ^ (k + 1) * 1 :=
      Nat.mul_sub_left_distrib (2 ^ (k + 1)) (2 ^ s.length) 1
    have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    rw [Nat.pow_succ]
    omega
  have h2 := R10001_core k w_inc ([0, 0, 0, 0] +> rdata s)
  have h_step12 := z03 h1 h2
  have hm_eq : k = 2 * m := by omega
  have h3a := push_ones5_pair m (true :: w_inc) ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s))
  rw [← hm_eq] at h3a
  have h3b := push_false_step (List.replicate (5 * m) false ++ (true :: w_inc)) ([1] +> ([0, 0, 0, 0] +> rdata s))
  have h_r_eq : ([1] +> ([0, 0, 0, 0] +> rdata s)) = rdata (true :: s) := rfl
  rw [h_r_eq] at h3b
  set w' := false :: (List.replicate (5 * m) false ++ (true :: w_inc))
  refine ⟨Conf w' (rdata (true :: s)), zPt h_step12 (z03 h3a h3b), ?_⟩
  have hw'_eq : w' = List.replicate (5 * m + 1) false ++ (true :: w_inc) := by
    simp only [w', ← List.cons_append, ← List.replicate_succ]
  apply Inv.mode1
  · exact ⟨List.replicate (5 * m) false ++ (true :: w_inc), rfl⟩
  · exact ⟨s, rfl⟩
  · simp only [hw'_eq, List.length_append, List.length_replicate, List.length_cons, hw_inc_len]
    omega
  · simp only [hw'_eq, rem_append, List.length_replicate, rem, rem_replicate_false, List.length_cons]
    have hp := pow2_pos (5 * m + 1)
    have : 1 * (2 * rem w_inc) ≤ 2 ^ (5 * m + 1) * (2 * rem w_inc) := Nat.mul_le_mul_right _ hp
    omega

theorem mode2_step_odd_mem (w s : List Bool) (m : Nat)
    (hs_mem : true ∈ s)
    (h_len : w.length ≥ (List.replicate (2 * m + 1) false ++ (true :: s)).length + 1)
    (h_rem : rem w ≥ 2 ^ (List.replicate (2 * m + 1) false ++ (true :: s)).length) :
    ∃ c', ((Conf w ([0, 0, 0, 0] +> rdata (List.replicate (2 * m + 1) false ++ (true :: s)))) [target_tm]⊢⁺ c') /\ Inv c' := by
  set k := 2 * m + 1
  have hz_len : (List.replicate k false ++ (true :: s)).length = k + 1 + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have hk_pos := pow2_pos k
  have hs_pos := pow2_pos s.length
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_ge_2k1 : 2 ^ (k + 1) - 1 ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rdata_z : ([0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
    clear h_len h_rem h_rem_ge_2k1 h_pow_z hz_len hk_pos hs_pos h_2k1_ge hs_mem
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd0]
      change ([0, 0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s)))) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)))
      rw [← ih]
      rfl
  have h1 := mode2_count k w ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)) h_rem_ge_2k1
  rw [← h_rdata_z] at h1
  set w_inc := iterInc (2 ^ (k + 1) - 1) w
  have hw_inc_len : w_inc.length = w.length := length_iterInc _ _ h_rem_ge_2k1
  have hw_inc_rem : rem w_inc = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_ge_2k1
  have hw_inc_ge : rem w_inc ≥ 2 ^ (s.length + 1) - 1 := by
    have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (k + 1) * (2 ^ s.length - 1) := Nat.mul_le_mul_right _ h_2k1_ge
    have h_dist : 2 ^ (k + 1) * (2 ^ s.length - 1) = 2 ^ (k + 1) * 2 ^ s.length - 2 ^ (k + 1) * 1 :=
      Nat.mul_sub_left_distrib (2 ^ (k + 1)) (2 ^ s.length) 1
    have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    rw [Nat.pow_succ]
    omega
  have h2 := R10001_core k w_inc ([0, 0, 0, 0] +> rdata s)
  have h_step12 := z03 h1 h2
  have h3 : (Conf (true :: w_inc) (ones5 ^ (2 * m + 1) +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
      (Conf (List.replicate (5 * m + 4) false ++ (true :: w_inc)) ([0, 0, 0, 0] +> rdata s)) := by
    have h_pow_split : ones5 ^ (2 * m + 1) +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)) =
        ones5 ^ (2 * m) +> (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
      rw [z09' ones5 (2 * m), append_assoc]
    rw [h_pow_split]
    have h3a := push_ones5_pair m (true :: w_inc) (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))
    have h3b : (Conf (List.replicate (5 * m) false ++ (true :: w_inc)) (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
        (Conf (List.replicate 4 false ++ (List.replicate (5 * m) false ++ (true :: w_inc))) ([0, 0, 0, 0] +> rdata s)) := by
      unfold Conf ones5
      simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
      execute
    have h_rep : List.replicate 4 false ++ (List.replicate (5 * m) false ++ (true :: w_inc)) =
        List.replicate (5 * m + 4) false ++ (true :: w_inc) := by
      rw [← List.append_assoc, ← List.replicate_add]
      have : 4 + 5 * m = 5 * m + 4 := by omega
      rw [this]
    rw [h_rep] at h3b
    exact z03 h3a h3b
  have h_step13 := zPt h_step12 h3
  set w' := List.replicate (5 * m + 4) false ++ (true :: w_inc)
  refine ⟨Conf w' ([0, 0, 0, 0] +> rdata s), h_step13, ?_⟩
  apply Inv.mode2 w' s hs_mem
  · simp only [w', List.length_append, List.length_replicate, List.length_cons, hw_inc_len]
    omega
  · simp only [w', rem_append, List.length_replicate, rem, rem_replicate_false]
    have hp := pow2_pos (5 * m + 4)
    have : 1 * (2 * rem w_inc) ≤ 2 ^ (5 * m + 4) * (2 * rem w_inc) := Nat.mul_le_mul_right _ hp
    have : 2 ^ s.length ≤ 2 ^ (s.length + 1) := by rw [Nat.pow_succ]; omega
    omega

/-! ## Upgraded Parity Dichotomy: `k ≡ 1 (mod 4)` Closure (`mode2_step_odd_nil_even_m`) & `k ≡ 3 (mod 4)` Halting Witness -/

theorem iterInc_mul_pow2_replicate_false (a N : Nat) (u0 : List Bool) (hN : N ≤ rem u0) :
    iterInc (2 ^ a * N) (List.replicate a false ++ u0) =
    List.replicate a false ++ iterInc N u0 := by
  have hp := pow2_pos a
  have h_rem_rep : rem (List.replicate a false ++ u0) = 2 ^ a * rem u0 + (2 ^ a - 1) := by
    rw [rem_append, List.length_replicate, rem_replicate_false]
  have h_le : 2 ^ a * N ≤ rem (List.replicate a false ++ u0) := by
    have : 2 ^ a * N ≤ 2 ^ a * rem u0 := Nat.mul_le_mul_left _ hN
    omega
  apply eq_of_rem_eq_of_length_eq
  · rw [length_iterInc _ _ h_le, List.length_append, List.length_append, length_iterInc _ _ hN]
  · rw [rem_iterInc _ _ h_le, h_rem_rep, rem_append, List.length_replicate, rem_replicate_false, rem_iterInc _ _ hN]
    have h_dist : 2 ^ a * (rem u0 - N) = 2 ^ a * rem u0 - 2 ^ a * N := Nat.mul_sub_left_distrib _ _ _
    have h_le_mul : 2 ^ a * N ≤ 2 ^ a * rem u0 := Nat.mul_le_mul_left _ hN
    omega

theorem iterInc_odd_cons_false (M : Nat) (u1 : List Bool) (hM : M ≤ rem u1) :
    iterInc (2 * M + 1) (false :: u1) = true :: iterInc M u1 := by
  have h_le : 2 * M + 1 ≤ rem (false :: u1) := by simp only [rem]; omega
  apply eq_of_rem_eq_of_length_eq
  · rw [length_iterInc _ _ h_le, List.length_cons, List.length_cons, length_iterInc _ _ hM]
  · rw [rem_iterInc _ _ h_le, rem, rem, rem_iterInc _ _ hM]
    omega

theorem ones5_even_data (q : Nat) (w : List Bool) :
    [1] +> (ones5 ^ (2 * q) +> ([0] +> data w)) =
    data (List.replicate (5 * q) true ++ (false :: w)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    have h5q : 5 * (q + 1) = 5 + 5 * q := by omega
    rw [h2q, zLp, zLp, append_assoc, append_assoc]
    have h_step : [1] +> (ones5 +> (ones5 +> (ones5 ^ (2 * q) +> ([0] +> data w)))) =
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] +> ([1] +> (ones5 ^ (2 * q) +> ([0] +> data w))) := rfl
    rw [h_step, ih, h5q, List.replicate_add, List.append_assoc]
    rfl

theorem rdata_shift1_false (k0 : Nat) (r : zB) :
    [0] +> rdataOn (List.replicate k0 false) ([1] +> r) =
    rdataOn (List.replicate k0 false) ([0] +> ([1] +> r)) := by
  induction k0 with
  | zero => rfl
  | succ k0 ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd0]
    change [0] +> ([0, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([1] +> r)) =
      [0, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([0] +> ([1] +> r))
    rw [← ih]
    rfl

theorem rdata_one_replicate_false_succ (k0 : Nat) (z3 : List Bool) :
    [1] +> rdata (List.replicate (k0 + 1) false ++ (true :: z3)) =
    rdataOn (true :: List.replicate k0 false) ([0] +> ([1] +> ([0, 0, 0, 0] +> rdata z3))) := by
  simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_append, rdataOn_cons, rblock, rd0, rd1]
  change [1, 0, 0, 0, 0] +> ([0] +> rdataOn (List.replicate k0 false) ([1] +> ([0, 0, 0, 0] +> rdata z3))) =
    [1, 0, 0, 0, 0] +> rdataOn (List.replicate k0 false) ([0] +> ([1] +> ([0, 0, 0, 0] +> rdata z3)))
  rw [rdata_shift1_false]

theorem step_A_11 (L R : zB) :
    (L {{|Q_A|}}> ([1] +> ([1] +> R))) [target_tm]⊢⁺
    (([0] +> ([1] +> L)) {{|Q_A|}}> R) := by execute

theorem mode2_step_odd_nil_even_m (w s : List Bool) (j : Nat)
    (hs_not_mem : true ∉ s)
    (h_len : w.length ≥ (List.replicate (2 * (2 * j) + 1) false ++ (true :: s)).length + 1)
    (h_rem : rem w ≥ 2 ^ (List.replicate (2 * (2 * j) + 1) false ++ (true :: s)).length) :
    ∃ c', ((Conf w ([0, 0, 0, 0] +> rdata (List.replicate (2 * (2 * j) + 1) false ++ (true :: s)))) [target_tm]⊢⁺ c') ∧ Inv c' := by
  set m := 2 * j
  set k := 2 * m + 1
  have hz_len : (List.replicate k false ++ (true :: s)).length = k + 1 + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have hk_pos := pow2_pos k
  have hs_pos := pow2_pos s.length
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_ge_2k1 : 2 ^ (k + 1) ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rem_ge_2k1_sub : 2 ^ (k + 1) - 1 ≤ rem w := by omega
  have h_rdata_z : ([0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
    clear h_len h_rem h_rem_ge_2k1 h_rem_ge_2k1_sub h_pow_z hz_len hk_pos hs_pos h_2k1_ge hs_not_mem
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd0]
      change ([0, 0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s)))) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)))
      rw [← ih]
      rfl
  have h1 := mode2_count k w ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)) h_rem_ge_2k1_sub
  rw [← h_rdata_z] at h1
  set w_inc := iterInc (2 ^ (k + 1) - 1) w
  have hw_inc_len : w_inc.length = w.length := length_iterInc _ _ h_rem_ge_2k1_sub
  have hw_inc_rem : rem w_inc = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_ge_2k1_sub
  have hw_inc_pos : 1 ≤ rem w_inc := by omega
  have hw_inc_le : rem w_inc ≤ 2 ^ w.length - 1 := by
    have := rem_le w_inc
    rw [hw_inc_len] at this
    exact this
  have h2 := R10001_core k w_inc ([0, 0, 0, 0] +> rdata s)
  have h_step12 := z03 h1 h2
  have h3 : (Conf (true :: w_inc) (ones5 ^ (2 * m + 1) +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
      (Conf (List.replicate (5 * m + 4) false ++ (true :: w_inc)) ([0, 0, 0, 0] +> rdata s)) := by
    have h_pow_split : ones5 ^ (2 * m + 1) +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)) =
        ones5 ^ (2 * m) +> (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
      rw [z09' ones5 (2 * m), append_assoc]
    rw [h_pow_split]
    have h3a := push_ones5_pair m (true :: w_inc) (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))
    have h3b : (Conf (List.replicate (5 * m) false ++ (true :: w_inc)) (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
        (Conf (List.replicate 4 false ++ (List.replicate (5 * m) false ++ (true :: w_inc))) ([0, 0, 0, 0] +> rdata s)) := by
      unfold Conf ones5
      simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
      execute
    have h_rep : List.replicate 4 false ++ (List.replicate (5 * m) false ++ (true :: w_inc)) =
        List.replicate (5 * m + 4) false ++ (true :: w_inc) := by
      rw [← List.append_assoc, ← List.replicate_add]
      have : 4 + 5 * m = 5 * m + 4 := by omega
      rw [this]
    rw [h_rep] at h3b
    exact z03 h3a h3b
  have h_step13 := zPt h_step12 h3
  have hs_default : ([0, 0, 0, 0] +> rdata s) = default := by
    rw [eq_replicate_false_of_not_mem_true hs_not_mem, rdata_replicate_false]
    simp [z00]
  rw [hs_default] at h_step13
  set q := 5 * j + 2
  set a := 2 * q
  have ha_eq : 5 * m + 4 = a := by omega
  rw [ha_eq] at h_step13
  set w' := List.replicate a false ++ (true :: w_inc)
  set L' := w'.length
  have hL'_eq : L' = a + 1 + w.length := by
    simp only [L', w', List.length_append, List.length_replicate, List.length_cons, hw_inc_len]; omega
  set u1 := List.replicate w.length false
  have hu1_rem : rem u1 = 2 ^ w.length - 1 := rem_replicate_false w.length
  have hw_inc_le_u1 : rem w_inc ≤ rem u1 := by omega
  set z1 := List.replicate a false ++ (false :: u1)
  have hz1_rep : z1 = List.replicate (a + (1 + w.length)) false := by
    simp only [z1, u1]
    have : false :: List.replicate w.length false = List.replicate (1 + w.length) false := by
      rw [Nat.add_comm 1 w.length, List.replicate_succ]
    rw [this, ← List.replicate_add]
  have hz1_rdata : rdataOn z1 default = default := by
    change rdata z1 = default
    rw [hz1_rep, rdata_replicate_false]
  have h_rem_w' : rem w' = 2 ^ a * (2 * rem w_inc) + (2 ^ a - 1) := by
    simp only [w', rem_append, List.length_replicate, rem, rem_replicate_false]
  have h_rem_z1 : rem z1 = 2 ^ a * (2 * rem u1 + 1) + (2 ^ a - 1) := by
    simp only [z1, rem_append, List.length_replicate, rem, rem_replicate_false]
  have hp_a := pow2_pos a
  have h_w'_lt_z1 : rem w' < rem z1 := by
    have : 2 * rem w_inc < 2 * rem u1 + 1 := by omega
    have : 2 ^ a * (2 * rem w_inc) < 2 ^ a * (2 * rem u1 + 1) :=
      (Nat.mul_lt_mul_left hp_a).mpr this
    omega
  have h4 := steps_inc_on (rem w') w' z1 default (le_refl _) (by omega)
  rw [hz1_rdata, iterInc_rem_eq w'] at h4
  have h_rem_iter_z1 : 0 < rem (iterInc (rem w') z1) := by
    rw [rem_iterInc _ _ (by omega)]
    omega
  have h5 := LOverflow_default L' (iterInc (rem w') z1) h_rem_iter_z1
  set z3 := iterInc (rem w_inc) u1
  have hz2_eq : incB (iterInc (rem w') z1) = List.replicate a false ++ (true :: z3) := by
    have h_inc : incB (iterInc (rem w') z1) = iterInc (rem w' + 1) z1 := rfl
    have h_w'1 : rem w' + 1 = 2 ^ a * (2 * rem w_inc + 1) := by
      rw [h_rem_w']
      have : 2 ^ a * (2 * rem w_inc) + (2 ^ a - 1) + 1 = 2 ^ a * (2 * rem w_inc) + 2 ^ a * 1 := by omega
      rw [this, ← Nat.mul_add]
    rw [h_inc, h_w'1, iterInc_mul_pow2_replicate_false a (2 * rem w_inc + 1) (false :: u1) (by simp only [rem]; omega)]
    rw [iterInc_odd_cons_false (rem w_inc) u1 hw_inc_le_u1]
  rw [hz2_eq] at h5
  set k0 := 10 * j + 3
  have hk0_eq : k0 + 1 = a := by omega
  rw [← hk0_eq, rdata_one_replicate_false_succ k0 z3] at h5
  have h_L'_split : L' = (k0 + 2) + w.length := by omega
  have h_pow_L' : 2 ^ L' = 2 ^ (k0 + 2) * 2 ^ w.length := by rw [h_L'_split, Nat.pow_add]
  have hp_k02 : 2 ≤ 2 ^ (k0 + 2) := by rw [Nat.pow_succ]; have := pow2_pos (k0 + 1); omega
  have hp_w := pow2_pos w.length
  have h_rem_L' : 2 ^ (k0 + 2) - 2 ≤ rem (List.replicate L' false) := by
    rw [rem_replicate_false L']
    have : 2 ^ (k0 + 2) * 1 ≤ 2 ^ (k0 + 2) * 2 ^ w.length := Nat.mul_le_mul_left _ hp_w
    omega
  have h6 := default_count k0 (List.replicate L' false) ([1] +> ([0, 0, 0, 0] +> rdata z3)) h_rem_L'
  rw [hk0_eq] at h6
  set w_2 := iterInc (2 ^ (k0 + 2) - 2) (List.replicate L' false)
  have h7 := d_scan_true a ([0] +> data w_2) ([1] +> ([1] +> ([0, 0, 0, 0] +> rdata z3)))
  have h8 := step_A_11 (ones5 ^ a +> ([0] +> data w_2)) ([0, 0, 0, 0] +> rdata z3)
  rw [ones5_even_data q w_2] at h8
  set w_final := List.replicate (5 * q) true ++ (false :: w_2)
  have h_step_all : (Conf w ([0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s)))) [target_tm]⊢⁺
      (Conf w_final ([0, 0, 0, 0] +> rdata z3)) :=
    zPt h_step13 (z03 h4 (zPt h5 (z03 h6 (z03 h7 h8))))
  refine ⟨Conf w_final ([0, 0, 0, 0] +> rdata z3), h_step_all, ?_⟩
  have hz3_len : z3.length = w.length := by
    simp only [z3, u1, length_iterInc _ _ hw_inc_le_u1, List.length_replicate]
  have hz3_rem : rem z3 = (2 ^ w.length - 1) - rem w_inc := by
    simp only [z3, rem_iterInc _ _ hw_inc_le_u1, hu1_rem]
  have hw2_len : w_2.length = L' := by
    simp only [w_2, length_iterInc _ _ h_rem_L', List.length_replicate]
  have hw2_rem : rem w_2 = (2 ^ L' - 1) - (2 ^ (k0 + 2) - 2) := by
    simp only [w_2, rem_iterInc _ _ h_rem_L', rem_replicate_false]
  apply Inv.mode2 w_final z3
  · apply true_mem_of_rem_lt
    rw [hz3_len, hz3_rem]
    omega
  · simp only [w_final, List.length_append, List.length_replicate, List.length_cons, hw2_len, hz3_len]
    omega
  · simp only [w_final, rem_append, List.length_replicate, rem_replicate_true, rem, hz3_len]
    have hp_5q := pow2_pos (5 * q)
    have h_mul_w : 2 * 2 ^ w.length ≤ 2 ^ (k0 + 2) * 2 ^ w.length := Nat.mul_le_mul_right _ hp_k02
    have h_le1 : 2 ^ (k0 + 2) * 1 ≤ 2 ^ (k0 + 2) * 2 ^ w.length := Nat.mul_le_mul_left _ hp_w
    have h_dist : 2 ^ (k0 + 2) * 2 ^ w.length - 2 ^ (k0 + 2) * 1 = 2 ^ (k0 + 2) * (2 ^ w.length - 1) :=
      (Nat.mul_sub_left_distrib _ _ _).symm
    have h_le2 : 1 * (2 ^ w.length - 1) ≤ 2 ^ (k0 + 2) * (2 ^ w.length - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h_w2_ge : 2 ^ w.length ≤ rem w_2 := by
      rw [hw2_rem, h_pow_L']
      omega
    have : 1 * (2 * rem w_2 + 1) ≤ 2 ^ (5 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul_right _ hp_5q
    omega

theorem init_to_step_stem :
    ((init []) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (Conf [false, false, true, true, false] (rdata (List.replicate 5 false))) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = (default {{0}}> default) := rfl
  rw [h_init, rdata_replicate_false]
  unfold Conf
  simp only [data_cons, data_nil, bit]
  execute

theorem step430_to_step581 :
    (Conf (List.replicate 5 false) ([1] +> rdata [false, false, true, false, true])) [target_tm]⊢⁺
    (Conf [true, true, true, true, true, false, false, true, true, false, false] ([0, 0, 0, 0] +> rdata [false, true])) := by
  have h_r : ([1] +> rdata [false, false, true, false, true]) =
      rdataOn (true :: List.replicate 1 false) ([0] +> ([1] +> ([0, 0, 0, 0] +> rdata [false, true]))) :=
    rdata_one_replicate_false_succ 1 [false, true]
  rw [h_r]
  have h1 := default_count 1 (List.replicate 5 false) ([1] +> ([0, 0, 0, 0] +> rdata [false, true])) (by decide)
  have h_w2 : iterInc (2 ^ (1 + 2) - 2) (List.replicate 5 false) = [false, true, true, false, false] := by decide
  rw [h_w2] at h1
  have h2 := d_scan_true 2 ([0] +> data [false, true, true, false, false]) ([1] +> ([1] +> ([0, 0, 0, 0] +> rdata [false, true])))
  have h3 := step_A_11 (ones5 ^ 2 +> ([0] +> data [false, true, true, false, false])) ([0, 0, 0, 0] +> rdata [false, true])
  have h4 := ones5_even_data 1 [false, true, true, false, false]
  change [1] +> (ones5 ^ 2 +> ([0] +> data [false, true, true, false, false])) =
    data [true, true, true, true, true, false, false, true, true, false, false] at h4
  rw [h4] at h3
  exact z03 h1 (z03 h2 h3)

theorem init_inv_mode2 : ∃ c, ((init []) [target_tm]⊢⁺ c) ∧ Inv c := by
  have h1 := init_to_step_stem
  have h2 := steps_inc_on 19 [false, false, true, true, false] (List.replicate 5 false) default (by decide) (by decide)
  have hw19 : iterInc 19 [false, false, true, true, false] = List.replicate 5 true := by decide
  have hz19 : iterInc 19 (List.replicate 5 false) = [true, true, false, false, true] := by decide
  rw [hw19, hz19] at h2
  have h3 := LOverflow_default 5 [true, true, false, false, true] (by decide)
  have hinc : incB [true, true, false, false, true] = [false, false, true, false, true] := rfl
  rw [hinc] at h3
  have h4 := step430_to_step581
  refine ⟨Conf [true, true, true, true, true, false, false, true, true, false, false] ([0, 0, 0, 0] +> rdata [false, true]),
    zPt (z02 h1 h2) (zPt h3 h4), ?_⟩
  apply Inv.mode2
  · decide
  · decide
  · decide

/-! ## Part 4: Parametric Halting on the `k ≡ 3 (mod 4)` Pure Power-of-2 Branch & Unconditional Cryptid-Style Closure of `Inv` -/

theorem zero3_rdataOn_replicate_false (k : Nat) (r : zB) :
    ([0, 0, 0] +> rdataOn (List.replicate k false) r) =
    rdataOn (List.replicate k false) ([0, 0, 0] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd0]
    change ([0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) r)) =
      [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0, 0, 0] +> r)
    rw [← ih]
    rfl

theorem zero3_rdata_replicate_false_true (r0 : Nat) (z_rest : List Bool) :
    ([0, 0, 0] +> rdata (List.replicate r0 false ++ (true :: z_rest))) =
    rdataOn (List.replicate r0 false) ([0] +> ([0, 0, 1] +> ([0, 0, 0, 0] +> rdata z_rest))) := by
  rw [rdata, rdataOn_append, zero3_rdataOn_replicate_false]
  rfl

theorem qa_1001_halts (L R : zB) :
    ∃ cfg, ((L {{|Q_A|}}> ([1] +> ([0, 0, 1] +> R))) [target_tm]⊢⁺ cfg) ∧
      (step target_tm cfg).isNone := by
  refine ⟨(([1, 1, 1] +> L) {{|Q_F|}}> ([1] +> R)), ?_, ?_⟩
  · execute
  · simp only [step, append_cons, append_nil, Turing.ListBlank.head_cons, zDh]; rfl

theorem pad3_rdata_halts (w z : List Bool) (hz_mem : true ∈ z) (h_rem : rem w ≥ 2 ^ z.length - 1) :
    ∃ cfg, ((Conf w ([0, 0, 0] +> rdata z)) [target_tm]⊢⁺ cfg) ∧
      (step target_tm cfg).isNone := by
  rcases exists_split_first_true hz_mem with ⟨r0, z_rest, rfl⟩
  have hz_len : (List.replicate r0 false ++ (true :: z_rest)).length = (r0 + 1) + z_rest.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have h_pow_z : 2 ^ (List.replicate r0 false ++ (true :: z_rest)).length = 2 ^ (r0 + 1) * 2 ^ z_rest.length := by
    rw [hz_len, Nat.pow_add]
  have hs_pos := pow2_pos z_rest.length
  have h_rem_r0 : 2 ^ (r0 + 1) - 1 ≤ rem w := by
    have : 2 ^ (r0 + 1) * 1 ≤ 2 ^ (r0 + 1) * 2 ^ z_rest.length := Nat.mul_le_mul_left _ hs_pos
    omega
  rw [zero3_rdata_replicate_false_true]
  have h1 := mode2_count r0 w ([0, 0, 1] +> ([0, 0, 0, 0] +> rdata z_rest)) h_rem_r0
  set w_fin := iterInc (2 ^ (r0 + 1) - 1) w
  have h2 := d_scan_true r0 ([0] +> data w_fin) ([1] +> ([0, 0, 1] +> ([0, 0, 0, 0] +> rdata z_rest)))
  rcases qa_1001_halts (ones5 ^ r0 +> ([0] +> data w_fin)) ([0, 0, 0, 0] +> rdata z_rest) with ⟨cfg, h3, h_none⟩
  exact ⟨cfg, z03 (zSt h1 h2) h3, h_none⟩

theorem odd_ones5_QA_to_pad3 (p : Nat) (u : List Bool) (r : zB) :
    ((ones5 ^ (2 * p + 1) +> ([0] +> data u)) {{|Q_A|}}> ([1] +> ([1] +> ([0, 0, 0, 0] +> r)))) [target_tm]⊢⁺
    (Conf (List.replicate (5 * p + 3) false ++ (true :: u)) ([0, 0, 0] +> r)) := by
  set k := 2 * p + 1
  set r0 := [0, 0, 0] +> r
  have h1 : ((ones5 ^ k +> ([0] +> data u)) {{|Q_A|}}> ([1] +> ([1] +> ([0, 0, 0, 0] +> r)))) [target_tm]⊢⁺
      ((ones5 ^ k +> ([0] +> data u)) <{{|Q_C|}} ([1, 1, 1] +> r0)) := by execute
  have h2 := c_sweep5 k ([0] +> data u) ([1, 1, 1] +> r0)
  have h_shift : ones5 ^ k +> ([1, 1, 1] +> r0) = [1, 1] +> (ones5 ^ k +> ([1] +> r0)) := by
    clear h1 h2
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [zLp, append_assoc, ih]
      rfl
  rw [h_shift] at h2
  have h3 : (([0] +> data u) <{{|Q_C|}} ([1, 1] +> (ones5 ^ k +> ([1] +> r0)))) [target_tm]⊢⁺
      (Conf (true :: u) (ones5 ^ k +> ([1] +> r0))) := by
    unfold Conf; simp only [data_cons, bit]; execute
  have h_pow_split : ones5 ^ (2 * p + 1) +> ([1] +> r0) =
      ones5 ^ (2 * p) +> (ones5 +> ([1] +> r0)) := by
    rw [z09' ones5 (2 * p), append_assoc]
  rw [h_pow_split] at h2 h3
  have h4 := push_ones5_pair p (true :: u) (ones5 +> ([1] +> r0))
  have h5 : (Conf (List.replicate (5 * p) false ++ (true :: u)) (ones5 +> ([1] +> r0))) [target_tm]⊢⁺
      (Conf (List.replicate 3 false ++ (List.replicate (5 * p) false ++ (true :: u))) r0) := by
    unfold Conf ones5
    simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
    execute
  have h_rep : List.replicate 3 false ++ (List.replicate (5 * p) false ++ (true :: u)) =
      List.replicate (5 * p + 3) false ++ (true :: u) := by
    rw [← List.append_assoc, ← List.replicate_add]
    have : 3 + 5 * p = 5 * p + 3 := by omega
    rw [this]
  rw [h_rep] at h5
  exact zPt (z02 h1 h2) (zPt h3 (z03 h4 h5))

/-- Parametric halting theorem on the `k = 4 * j + 3` (`m = 2 * j + 1` odd) pure power-of-2 branch (`true ∉ s`):
every configuration satisfying the premise of `Mod4ThreeFreeHyp` transitions in `⊢⁺` to a halting state (`Q_F 1`). -/
theorem mode2_step_odd_nil_odd_m_halts (w s : List Bool) (j : Nat)
    (hs_not_mem : true ∉ s)
    (h_len : w.length ≥ (List.replicate (2 * (2 * j + 1) + 1) false ++ (true :: s)).length + 1)
    (h_rem : rem w ≥ 2 ^ (List.replicate (2 * (2 * j + 1) + 1) false ++ (true :: s)).length) :
    ∃ cfg, ((Conf w ([0, 0, 0, 0] +> rdata (List.replicate (2 * (2 * j + 1) + 1) false ++ (true :: s)))) [target_tm]⊢⁺ cfg) ∧
      (step target_tm cfg).isNone := by
  set m := 2 * j + 1
  set k := 2 * m + 1
  have hz_len : (List.replicate k false ++ (true :: s)).length = k + 1 + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have hk_pos := pow2_pos k
  have hs_pos := pow2_pos s.length
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_ge_2k1 : 2 ^ (k + 1) ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rem_ge_2k1_sub : 2 ^ (k + 1) - 1 ≤ rem w := by omega
  have h_rdata_z : ([0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
    clear h_len h_rem h_rem_ge_2k1 h_rem_ge_2k1_sub h_pow_z hz_len hk_pos hs_pos h_2k1_ge hs_not_mem
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd0]
      change ([0, 0, 0, 0] +> ([0, 0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s)))) =
        [0, 0, 0, 0, 0] +> rdataOn (List.replicate k false) ([0] +> ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)))
      rw [← ih]
      rfl
  have h1 := mode2_count k w ([0, 0, 0, 1] +> ([0, 0, 0, 0] +> rdata s)) h_rem_ge_2k1_sub
  rw [← h_rdata_z] at h1
  set w_inc := iterInc (2 ^ (k + 1) - 1) w
  have hw_inc_len : w_inc.length = w.length := length_iterInc _ _ h_rem_ge_2k1_sub
  have hw_inc_rem : rem w_inc = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_ge_2k1_sub
  have hw_inc_pos : 1 ≤ rem w_inc := by omega
  have hw_inc_le : rem w_inc ≤ 2 ^ w.length - 1 := by
    have := rem_le w_inc
    rw [hw_inc_len] at this
    exact this
  have h2 := R10001_core k w_inc ([0, 0, 0, 0] +> rdata s)
  have h_step12 := z03 h1 h2
  have h3 : (Conf (true :: w_inc) (ones5 ^ (2 * m + 1) +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
      (Conf (List.replicate (5 * m + 4) false ++ (true :: w_inc)) ([0, 0, 0, 0] +> rdata s)) := by
    have h_pow_split : ones5 ^ (2 * m + 1) +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)) =
        ones5 ^ (2 * m) +> (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s))) := by
      rw [z09' ones5 (2 * m), append_assoc]
    rw [h_pow_split]
    have h3a := push_ones5_pair m (true :: w_inc) (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))
    have h3b : (Conf (List.replicate (5 * m) false ++ (true :: w_inc)) (ones5 +> ([1, 1, 1] +> ([0, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
        (Conf (List.replicate 4 false ++ (List.replicate (5 * m) false ++ (true :: w_inc))) ([0, 0, 0, 0] +> rdata s)) := by
      unfold Conf ones5
      simp only [List.replicate_succ, List.replicate, List.cons_append, List.nil_append, data_cons, bit]
      execute
    have h_rep : List.replicate 4 false ++ (List.replicate (5 * m) false ++ (true :: w_inc)) =
        List.replicate (5 * m + 4) false ++ (true :: w_inc) := by
      rw [← List.append_assoc, ← List.replicate_add]
      have : 4 + 5 * m = 5 * m + 4 := by omega
      rw [this]
    rw [h_rep] at h3b
    exact z03 h3a h3b
  have h_step13 := zPt h_step12 h3
  have hs_default : ([0, 0, 0, 0] +> rdata s) = default := by
    rw [eq_replicate_false_of_not_mem_true hs_not_mem, rdata_replicate_false]
    simp [z00]
  rw [hs_default] at h_step13
  set p := 5 * j + 4
  set a := 2 * p + 1
  have ha_eq : 5 * m + 4 = a := by omega
  rw [ha_eq] at h_step13
  set w' := List.replicate a false ++ (true :: w_inc)
  set L' := w'.length
  have hL'_eq : L' = a + 1 + w.length := by
    simp only [L', w', List.length_append, List.length_replicate, List.length_cons, hw_inc_len]; omega
  set u1 := List.replicate w.length false
  have hu1_rem : rem u1 = 2 ^ w.length - 1 := rem_replicate_false w.length
  have hw_inc_le_u1 : rem w_inc ≤ rem u1 := by omega
  set z1 := List.replicate a false ++ (false :: u1)
  have hz1_rep : z1 = List.replicate (a + (1 + w.length)) false := by
    simp only [z1, u1]
    have : false :: List.replicate w.length false = List.replicate (1 + w.length) false := by
      rw [Nat.add_comm 1 w.length, List.replicate_succ]
    rw [this, ← List.replicate_add]
  have hz1_rdata : rdataOn z1 default = default := by
    change rdata z1 = default
    rw [hz1_rep, rdata_replicate_false]
  have h_rem_w' : rem w' = 2 ^ a * (2 * rem w_inc) + (2 ^ a - 1) := by
    simp only [w', rem_append, List.length_replicate, rem, rem_replicate_false]
  have h_rem_z1 : rem z1 = 2 ^ a * (2 * rem u1 + 1) + (2 ^ a - 1) := by
    simp only [z1, rem_append, List.length_replicate, rem, rem_replicate_false]
  have hp_a := pow2_pos a
  have h_w'_lt_z1 : rem w' < rem z1 := by
    have : 2 * rem w_inc < 2 * rem u1 + 1 := by omega
    have : 2 ^ a * (2 * rem w_inc) < 2 ^ a * (2 * rem u1 + 1) :=
      (Nat.mul_lt_mul_left hp_a).mpr this
    omega
  have h4 := steps_inc_on (rem w') w' z1 default (le_refl _) (by omega)
  rw [hz1_rdata, iterInc_rem_eq w'] at h4
  have h_rem_iter_z1 : 0 < rem (iterInc (rem w') z1) := by
    rw [rem_iterInc _ _ (by omega)]
    omega
  have h5 := LOverflow_default L' (iterInc (rem w') z1) h_rem_iter_z1
  set z3 := iterInc (rem w_inc) u1
  have hz2_eq : incB (iterInc (rem w') z1) = List.replicate a false ++ (true :: z3) := by
    have h_inc : incB (iterInc (rem w') z1) = iterInc (rem w' + 1) z1 := rfl
    have h_w'1 : rem w' + 1 = 2 ^ a * (2 * rem w_inc + 1) := by
      rw [h_rem_w']
      have : 2 ^ a * (2 * rem w_inc) + (2 ^ a - 1) + 1 = 2 ^ a * (2 * rem w_inc) + 2 ^ a * 1 := by omega
      rw [this, ← Nat.mul_add]
    rw [h_inc, h_w'1, iterInc_mul_pow2_replicate_false a (2 * rem w_inc + 1) (false :: u1) (by simp only [rem]; omega)]
    rw [iterInc_odd_cons_false (rem w_inc) u1 hw_inc_le_u1]
  rw [hz2_eq] at h5
  set k0 := 2 * p
  have hk0_eq : k0 + 1 = a := by omega
  rw [← hk0_eq, rdata_one_replicate_false_succ k0 z3] at h5
  have h_L'_split : L' = (k0 + 2) + w.length := by omega
  have h_pow_L' : 2 ^ L' = 2 ^ (k0 + 2) * 2 ^ w.length := by rw [h_L'_split, Nat.pow_add]
  have hp_k02 : 2 ≤ 2 ^ (k0 + 2) := by rw [Nat.pow_succ]; have := pow2_pos (k0 + 1); omega
  have hp_w := pow2_pos w.length
  have h_rem_L' : 2 ^ (k0 + 2) - 2 ≤ rem (List.replicate L' false) := by
    rw [rem_replicate_false L']
    have : 2 ^ (k0 + 2) * 1 ≤ 2 ^ (k0 + 2) * 2 ^ w.length := Nat.mul_le_mul_left _ hp_w
    omega
  have h6 := default_count k0 (List.replicate L' false) ([1] +> ([0, 0, 0, 0] +> rdata z3)) h_rem_L'
  rw [hk0_eq] at h6
  set w_2 := iterInc (2 ^ (k0 + 2) - 2) (List.replicate L' false)
  have h7 := d_scan_true a ([0] +> data w_2) ([1] +> ([1] +> ([0, 0, 0, 0] +> rdata z3)))
  have h8 := odd_ones5_QA_to_pad3 p w_2 (rdata z3)
  set w_3 := List.replicate (5 * p + 3) false ++ (true :: w_2)
  have h_reach_pad3 : (Conf w ([0, 0, 0, 0] +> rdata (List.replicate k false ++ (true :: s)))) [target_tm]⊢⁺
      (Conf w_3 ([0, 0, 0] +> rdata z3)) :=
    zPt h_step13 (z03 h4 (zPt h5 (z03 h6 (z03 h7 h8))))
  have hz3_len : z3.length = w.length := by
    simp only [z3, u1, length_iterInc _ _ hw_inc_le_u1, List.length_replicate]
  have hz3_rem : rem z3 = (2 ^ w.length - 1) - rem w_inc := by
    simp only [z3, rem_iterInc _ _ hw_inc_le_u1, hu1_rem]
  have hz3_mem : true ∈ z3 := by
    apply true_mem_of_rem_lt
    rw [hz3_len, hz3_rem]
    omega
  have hw2_rem : rem w_2 = (2 ^ L' - 1) - (2 ^ (k0 + 2) - 2) := by
    simp only [w_2, rem_iterInc _ _ h_rem_L', rem_replicate_false]
  have h_w3_rem : rem w_3 ≥ 2 ^ z3.length - 1 := by
    simp only [w_3, rem_append, List.length_replicate, rem_replicate_false, rem, hz3_len]
    have hp_5p3 := pow2_pos (5 * p + 3)
    have h_mul_w : 2 * 2 ^ w.length ≤ 2 ^ (k0 + 2) * 2 ^ w.length := Nat.mul_le_mul_right _ hp_k02
    have h_le1 : 2 ^ (k0 + 2) * 1 ≤ 2 ^ (k0 + 2) * 2 ^ w.length := Nat.mul_le_mul_left _ hp_w
    have h_dist : 2 ^ (k0 + 2) * 2 ^ w.length - 2 ^ (k0 + 2) * 1 = 2 ^ (k0 + 2) * (2 ^ w.length - 1) :=
      (Nat.mul_sub_left_distrib _ _ _).symm
    have h_le2 : 1 * (2 ^ w.length - 1) ≤ 2 ^ (k0 + 2) * (2 ^ w.length - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h_w2_ge : 2 ^ w.length ≤ rem w_2 := by
      rw [hw2_rem, h_pow_L']
      omega
    have : 1 * (2 * rem w_2) ≤ 2 ^ (5 * p + 3) * (2 * rem w_2) := Nat.mul_le_mul_right _ hp_5p3
    omega
  rcases pad3_rdata_halts w_3 z3 hz3_mem h_w3_rem with ⟨cfg, h_halt, h_none⟩
  exact ⟨cfg, zPt h_reach_pad3 h_halt, h_none⟩

/-- Unconditional cryptid-style Mode 2 step: every `Inv.mode2` configuration transitions in `⊢⁺`
either to another `Inv` configuration (`mode1` or `mode2`) or to a halting state. -/
theorem mode2_cryptid_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    ∃ c', ((Conf w ([0, 0, 0, 0] +> rdata z)) [target_tm]⊢⁺ c') ∧
      (Inv c' ∨ (step target_tm c').isNone) := by
  rcases exists_split_first_true hz with ⟨k, s, rfl⟩
  have hk_par : (∃ m, k = m + m) ∨ (∃ m, k = 2 * m + 1) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact Or.inl ⟨k / 2, by omega⟩
    · exact Or.inr ⟨k / 2, by omega⟩
  rcases hk_par with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases mode2_step_even w s m h_len h_rem with ⟨c', h_step, h_inv⟩
    exact ⟨c', h_step, Or.inl h_inv⟩
  · by_cases hs : true ∈ s
    · rcases mode2_step_odd_mem w s m hs h_len h_rem with ⟨c', h_step, h_inv⟩
      exact ⟨c', h_step, Or.inl h_inv⟩
    · have hm_par : (∃ j, m = j + j) ∨ (∃ j, m = 2 * j + 1) := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · exact Or.inl ⟨m / 2, by omega⟩
        · exact Or.inr ⟨m / 2, by omega⟩
      rcases hm_par with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hm2 : j + j = 2 * j := by omega
        rw [hm2] at h_len h_rem ⊢
        rcases mode2_step_odd_nil_even_m w s j hs h_len h_rem with ⟨c', h_step, h_inv⟩
        exact ⟨c', h_step, Or.inl h_inv⟩
      · rcases mode2_step_odd_nil_odd_m_halts w s j hs h_len h_rem with ⟨cfg, h_step, h_none⟩
        exact ⟨cfg, h_step, Or.inr h_none⟩

/-- Unconditional cryptid-style closure of the counter+stack invariant `Inv`:
every configuration in `Inv` transitions in `⊢⁺` either to another configuration in `Inv`
or to a halting configuration (`(step target_tm c').isNone`). -/
theorem inv_cryptid_closed (c : Cfg (Fin 2) (Fin 6)) (h : Inv c) :
    ∃ c', (c [target_tm]⊢⁺ c') ∧ (Inv c' ∨ (step target_tm c').isNone) := by
  rcases h with ⟨w, z, hw, hz, h_len, h_rem⟩ | ⟨w, z, hz, h_len, h_rem⟩
  · rcases mode1_step w z hw hz h_len h_rem with ⟨c', h_step, h_inv⟩
    exact ⟨c', h_step, Or.inl h_inv⟩
  · exact mode2_cryptid_step w z hz h_len h_rem

/-! ## `HasSegmentedReduction` Witness Packaging -/

inductive SegMode where
  | mode1
  | mode2
deriving DecidableEq, Repr

abbrev SegState := SegMode × List Bool × List Bool

@[simp]
def modeOf (s : SegState) : SegMode := s.1

def lblock (b : Bool) : zF := [1, bit b]

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rblock)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget [0], .finWord (s.2.1.map lblock), .gadget [1, 1]]

theorem evalSegRegion_rblock (z : List Bool) :
    evalSegRegion (.finWord (z.map rblock)) +> (default : zB) = rdata z := by
  induction z with
  | nil => simp [evalSegRegion, rdata, rdataOn, append_nil]
  | cons b rest ih =>
    simp only [List.map_cons, evalSegRegion, rdata, rdataOn_cons, ← ih]
    exact append_assoc (rblock b) (evalSegRegion (.finWord (rest.map rblock))) default

theorem evalSegRegion_lblock (w : List Bool) :
    evalSegRegion (.finWord (w.map lblock)) +> ([1, 1] +> (default : zB)) = data w := by
  induction w with
  | nil => simp [evalSegRegion, data, append_nil]
  | cons b rest ih =>
    simp only [List.map_cons, evalSegRegion, data, lblock, ← ih]
    exact append_assoc [1, bit b] (evalSegRegion (.finWord (rest.map lblock))) ([1, 1] +> default)

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (w z : List Bool) :
    evalSegmentedHalf (segsL (m, w, z)) = rdata z :=
  evalSegRegion_rblock z

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (w z : List Bool) :
    evalSegmentedHalf (segsR (m, w, z)) = [0] +> data w := by
  simp only [segsR, evalSegmentedHalf, evalSegRegion, evalSegRegion_lblock]

theorem noFactor_11_cons_zero (t : zB) (h : WordRunStack.NoFactor [1, 1] t) :
    WordRunStack.NoFactor [1, 1] ((0 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1] (0 : Fin 2) t h 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_11_rdata : ∀ z : List Bool, WordRunStack.NoFactor [1, 1] (rdata z)
  | [] => WordRunStack.noFactor_default [1, 1] 0 (by decide) (by decide)
  | b :: z => by
    have ih := noFactor_11_rdata z
    have h4 := noFactor_11_cons_zero _ (noFactor_11_cons_zero _
      (noFactor_11_cons_zero _ (noFactor_11_cons_zero _ ih)))
    cases b with
    | false =>
      simp only [rdata, rdataOn_cons, rblock, rd0, append_cons, append_nil]
      exact noFactor_11_cons_zero _ h4
    | true =>
      simp only [rdata, rdataOn_cons, rblock, rd1, append_cons, append_nil]
      exact WordRunStack.noFactor_cons_of_nth_ne [1, 1] (1 : Fin 2) _ h4 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

def ValidSeg (s : SegState) : Prop :=
  match s.1 with
  | .mode1 =>
    (∃ w_tail, s.2.1 = false :: w_tail) ∧
    (∃ z_tail, s.2.2 = true :: z_tail) ∧
    s.2.1.length ≥ s.2.2.length + 1 ∧
    rem s.2.1 ≥ 2 ^ s.2.2.length
  | .mode2 =>
    true ∈ s.2.2 ∧
    s.2.1.length ≥ s.2.2.length + 1 ∧
    rem s.2.1 ≥ 2 ^ s.2.2.length

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1]
    (fun ⟨_, _, z⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_11_rdata z)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List Bool → List Bool → Cfg (Fin 2) (Fin 6)
  | .mode1, w, z => Conf w (rdata z)
  | .mode2, w, z => Conf w ([0, 0, 0, 0] +> rdata z)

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
  | mode1 =>
    refine ⟨Q_A, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, w, z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mode2 =>
    refine ⟨Q_A, .id [0, 0, 0, 0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, w, z⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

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

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun ⟨_, w, _⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_001_zero_data w)

theorem exists_validSeg_of_inv {c : Cfg (Fin 2) (Fin 6)} (h : Inv c) :
    ∃ s', ValidSeg s' ∧ c = evalCfg s' := by
  rcases h with ⟨w, z, hw, hz, h_len, h_rem⟩ | ⟨w, z, hz, h_len, h_rem⟩
  · exact ⟨(.mode1, w, z), ⟨hw, hz, h_len, h_rem⟩, rfl⟩
  · exact ⟨(.mode2, w, z), ⟨hz, h_len, h_rem⟩, rfl⟩

theorem inv_of_validSeg {s : SegState} (h : ValidSeg s) : Inv (evalCfg s) := by
  rcases s with ⟨m, w, z⟩
  cases m with
  | mode1 =>
    rcases h with ⟨hw, hz, h_len, h_rem⟩
    exact Inv.mode1 w z hw hz h_len h_rem
  | mode2 =>
    rcases h with ⟨hz, h_len, h_rem⟩
    exact Inv.mode2 w z hz h_len h_rem

theorem init_reaches_segmented_system :
    ∃ s₀, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) := by
  rcases init_inv_mode2 with ⟨c₀, h_step, h_inv⟩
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
    ⟨[.mode1, .mode2], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH
