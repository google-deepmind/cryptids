/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Busy Beaver Holdout `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => none


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

section
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

private theorem z00 {n : ℕ} [NeZero n] :
    (0 : Fin n) >> (default : ListBlank (Fin n)) = default :=
  ListBlank.cons_zero_default

private theorem zDh {n : ℕ} [NeZero n] : (default : ListBlank (Fin n)).head = 0 :=
  ListBlank.head_default_fin

private theorem zDt {n : ℕ} [NeZero n] : (default : ListBlank (Fin n)).tail = default :=
  ListBlank.tail_default

private theorem zPz {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
private theorem zPsl {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ (l ^ n) := rfl

private theorem zPar {α : Type*} [Inhabited α] (u : List α) (m n : ℕ) (r : ListBlank α) :
    (u ^ (m + n)) +> r = (u ^ m) +> ((u ^ n) +> r) := by
  rw [list_pow_add, ← listblank_append_right_assoc]

private theorem zPsr {α : Type*} [Inhabited α] (u : List α) (n : ℕ) (r : ListBlank α) :
    (u ^ (n + 1)) +> r = u +> ((u ^ n) +> r) := by
  rw [pow_succ_list, ← listblank_append_right_assoc]

private theorem zPa1 {α : Type*} [Inhabited α] (u : List α) (k : ℕ) (r : ListBlank α) :
    (u ^ k) +> (u +> r) = (u ^ (k + 1)) +> r := by
  rw [← listblank_append_right_assoc, list_pow_append_one]

private theorem zPt {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ :=
  stepPlus_trans h₁ h₂

private theorem zPs {M : Machine Γ Λ} {c₁ c₂ : Cfg Γ Λ} (h : c₁ [M]⊢⁺ c₂) :
    c₁ [M]⊢* c₂ :=
  stepPlus_stepStar h

private theorem zSpp {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ :=
  stepStar_stepPlus_stepPlus h₁ h₂

private theorem z03 {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃ :=
  step_stepStar_stepPlus h₁ h₂


private theorem z01 (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [M]⊢ c₂) :
    c₁ [M]⊢⁺ c₂ := ⟨1, by decide, h⟩

private theorem z02 {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ h₂

private theorem z04 (M : Machine Γ Λ) (c : Cfg Γ Λ) : c [M]⊢* c := ⟨0, rfl⟩
private theorem z05 (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [M]⊢ c₂) :
    c₁ [M]⊢* c₂ := ⟨1, h⟩
private theorem z06 {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢* c₃ :=
  stepStar_trans h₁ h₂
private theorem zMa (M : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : ℕ) :
    multiStep M c₁ (n + m) = (multiStep M c₁ n).bind (fun c₂ => multiStep M c₂ m) :=
  multiStep_add M c₁ n m
private theorem zMt (M : Machine Γ Λ) (c₁ c₂ c₃ : Cfg Γ Λ) (n m : ℕ)
    (h₁ : c₁ [M]⊢^{n} c₂) (h₂ : c₂ [M]⊢^{m} c₃) : c₁ [M]⊢^{n + m} c₃ :=
  multiStep_trans h₁ h₂
private theorem zSt {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢* c₃ :=
  stepStar_trans h₁ h₂
private theorem zMz (M : Machine Γ Λ) (config : Cfg Γ Λ) :
    multiStep M config 0 = some config := rfl
private theorem zMo (M : Machine Γ Λ) (config : Cfg Γ Λ) :
    multiStep M config 1 = step M config := rfl
private theorem zMs (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) :
    multiStep M config (n + 1) = (multiStep M config n).bind (step M) :=
  multiStep_succ' M config n
private theorem zZcd {n : ℕ} [NeZero n] :
    (0 : Fin n) >> (default : ListBlank (Fin n)) = default :=
  ListBlank.cons_zero_default
private theorem zCal {α : Type*} (x : α) (xs ys : List α) :
    (x :: xs) ++ ys = x :: (xs ++ ys) := rfl
private theorem zAnl {α : Type*} (l : List α) : l ++ [] = l := List.append_nil l
private theorem zLan {α : Type*} [Inhabited α] (b : ListBlank α) : ([] : List α) +> b = b := rfl
private theorem zLac {α : Type*} [Inhabited α] (x : α) (xs : List α) (b : ListBlank α) :
    (x :: xs) +> b = x >> (xs +> b) := rfl
private theorem zLpa {α : Type*} (l : List α) (n m : ℕ) :
    l ^ (n + m) = l ^ n ++ l ^ m := list_pow_add l n m
private theorem zLpc {α : Type*} (l : List α) (n m : ℕ) :
    l ^ n ++ l ^ m = l ^ m ++ l ^ n := list_pow_add_comm l n m
private theorem zLaa {α : Type*} [Inhabited α] (s : ListBlank α) (l₁ l₂ : List α) :
    (s <+ l₁) <+ l₂ = s <+ (l₂ ++ l₁) := listblank_append_append s l₁ l₂
private theorem zLp1 {α : Type*} (u : List α) (k : ℕ) : u ^ k ++ u = u ^ (k + 1) :=
  list_pow_append_one u k
private theorem zPl {α : Type*} [Inhabited α] (s : ListBlank α) (u : List α) (m n : ℕ) :
    s <+ (u ^ (m + n)) = (s <+ (u ^ m)) <+ (u ^ n) := by
  rw [listblank_append_append, list_pow_add_comm, ← list_pow_add]
private theorem zPal {α : Type*} [Inhabited α] (l : ListBlank α) (u : List α) (k : ℕ) :
    (l <+ u) <+ (u ^ k) = l <+ (u ^ (k + 1)) := by
  rw [listblank_append_append, list_pow_append_one]
private theorem zSp2 (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [M]⊢ c₂) :
    c₁ [M]⊢⁺ c₂ := z01 M c₁ c₂ h
private theorem zPsp {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃ := z02 h₁ h₂
private theorem zSsp {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃ := z03 h₁ h₂

end

local macro "finish" : tactic =>
  `(tactic| exists 0 <;> fail)

local macro "gstep" : tactic =>
  `(tactic| (try refine zPs ?_) <;>
    refine z03 (by (try simp only [listblank_append_cons, listblank_append_nil,
      Turing.ListBlank.head_cons, zDh, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      Tape.write, listblank_append_cons, listblank_append_nil,
      z00, zDh, zDt, zero_cons_default, default_head, default_tail])

local macro "execute" : tactic =>
  `(tactic| repeat (any_goals (first | finish | gstep)))

local macro "execute " n:num : tactic =>
  `(tactic| (iterate $n gstep
             finish))


open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction



local notation "zB" => ListBlank (Fin 2)
local notation "zF" => List (Fin 2)

private abbrev Q_A : Fin 6 := 0
private abbrev Q_B : Fin 6 := 1
private abbrev Q_C : Fin 6 := 2
private abbrev Q_D : Fin 6 := 3
private abbrev Q_E : Fin 6 := 4
private abbrev Q_F : Fin 6 := 5

@[simp] private theorem append_nil (s : zB) : ([] : zF) +> s = s := rfl
@[simp] private theorem append_cons (a : Fin 2) (l : zF) (s : zB) :
    (a :: l) +> s = ListBlank.cons a (l +> s) := rfl
@[simp] private theorem append_assoc (l1 l2 : zF) (s : zB) :
    (l1 ++ l2) +> s = l1 +> (l2 +> s) := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih => simp only [List.cons_append, append_cons, ih]

/-! ## Binary Counter Encodings -/

private def bit : Bool → Fin 2
  | false => 0
  | true => 1

private def lblock (b : Bool) : zF := [bit b, 1, 1]

private def data : List Bool → zB
  | [] => [1] +> default
  | b :: u => lblock b +> data u

@[simp] private theorem data_nil : data [] = [1] +> default := rfl
@[simp] private theorem data_cons (b : Bool) (u : List Bool) : data (b :: u) = [bit b, 1,
  1] +> data u := rfl

private abbrev rd0 : zF := [0, 0, 0, 0]
private abbrev rd1 : zF := [1, 0, 0, 0]

private def rblock : Bool → zF
  | false => rd0
  | true => rd1

private def rdataOn : List Bool → zB → zB
  | [], r => r
  | b :: z, r => rblock b +> rdataOn z r

private abbrev rdata (z : List Bool) : zB := rdataOn z default

private def Conf (w : List Bool) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  (([1, 1] +> data w) {{Q_A}}> r)

local macro "step1" : tactic =>
  `(tactic| (try refine zPs ?_) <;>
    refine z03 (by (try simp only [append_cons, append_nil, Turing.ListBlank.head_cons, zDh]); rfl)
      ?_ <;>
    simp only [Turing.Tape.move, append_cons, append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, Tape.write, z00, zDh, zDt])
local macro "execN " n:num : tactic =>
  `(tactic| simp only [Conf, data, lblock, rdata, rdataOn, rblock, rd0, rd1, bit,
      append_cons, append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, z00, zDh,
        zDt] <;>
    (iterate $n step1) <;> finish)

@[simp] private theorem rdataOn_nil (r : zB) : rdataOn [] r = r := rfl
@[simp] private theorem rdataOn_cons (b : Bool) (z : List Bool) (r : zB) :
    rdataOn (b :: z) r = rblock b +> rdataOn z r := rfl

private theorem rdataOn_append (u v : List Bool) (r : zB) :
    rdataOn (u ++ v) r = rdataOn u (rdataOn v r) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, rdataOn_cons, ih]

private theorem rd0_default : rd0 +> (default : zB) = default := by
  simp only [rd0, append_cons, append_nil, z00]

private theorem rdata_replicate_false (n : Nat) : rdata (List.replicate n false) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, rdata, rdataOn_cons, rblock]
    rw [show rdataOn (List.replicate n false) default = rdata (List.replicate n false) from rfl, ih,
      rd0_default]

private theorem rdata_append_replicate_false (z : List Bool) (n : Nat) :
    rdata (z ++ List.replicate n false) = rdata z := by
  rw [rdata, rdataOn_append, show rdataOn (List.replicate n false) default
    = rdata (List.replicate n false) from rfl, rdata_replicate_false, rdata]

/-! ## Binary Increment, Remaining Capacity `rem`, and Canonical Lists -/

private def incB : List Bool → List Bool
  | [] => [true]
  | false :: u => true :: u
  | true :: u => false :: incB u

private def iterInc : Nat → List Bool → List Bool
  | 0, u => u
  | n + 1, u => incB (iterInc n u)

private def rem : List Bool → Nat
  | [] => 0
  | false :: u => 2 * rem u + 1
  | true :: u => 2 * rem u

private def NoTrailZero : List Bool → Prop
  | [] => True
  | [b] => b = true
  | _ :: b :: u => NoTrailZero (b :: u)

private theorem iterInc_add (a b : Nat) (u : List Bool) :
    iterInc (a + b) u = iterInc a (iterInc b u) := by
  induction a with
  | zero => simp [iterInc]
  | succ a ih => rw [Nat.succ_add, iterInc, iterInc, ih]

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem rem_le (u : List Bool) : rem u ≤ 2 ^ u.length - 1 := by
  induction u with
  | nil => simp [rem]
  | cons b u ih =>
    have hp := pow2_pos u.length
    cases b <;> simp only [rem, List.length_cons, Nat.pow_succ] <;> omega

private theorem rem_append (u v : List Bool) : rem (u ++ v) = 2 ^ u.length * rem v + rem u := by
  induction u with
  | nil => simp [rem]
  | cons b u ih =>
    have h_mul : 2 ^ (u.length + 1) * rem v = 2 * (2 ^ u.length * rem v) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ u.length) 2, Nat.mul_assoc]
    cases b <;> simp only [List.cons_append, rem, List.length_cons, ih, h_mul] <;> omega

private theorem rem_replicate_true (n : Nat) : rem (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, rem, ih]

private theorem rem_replicate_false (n : Nat) : rem (List.replicate n false) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := pow2_pos n
    simp only [List.replicate_succ, rem, ih, Nat.pow_succ]
    omega

private theorem eq_of_rem_eq_of_length_eq {u v : List Bool} (h_len : u.length = v.length)
    (h_rem : rem u = rem v) :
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

private theorem length_incB (u : List Bool) (hu : 0 < rem u) : (incB u).length = u.length := by
  induction u with
  | nil => simp [rem] at hu
  | cons b u ih =>
    cases b
    · rfl
    · simp only [rem] at hu
      simp only [incB, List.length_cons, ih (by omega)]

private theorem length_incB_le (u : List Bool) : (incB u).length ≤ u.length + 1 := by
  induction u with
  | nil => simp [incB]
  | cons b u ih =>
    cases b
    · simp [incB]
    · simp only [incB, List.length_cons]; omega

private theorem incB_ne_nil (u : List Bool) : incB u ≠ [] := by
  cases u with
  | nil => simp [incB]
  | cons b u => cases b <;> simp [incB]

private theorem noTrailZero_tail {b : Bool} {u : List Bool} (h : NoTrailZero
    (b :: u)) : NoTrailZero u := by
  cases u with
  | nil => trivial
  | cons c v => exact h

private theorem noTrailZero_incB : ∀ {u : List Bool}, NoTrailZero u → NoTrailZero (incB u)
  | [], _ => rfl
  | [false], h => nomatch h
  | [true], _ => rfl
  | false :: c :: v, h => h
  | true :: c :: v, h => by
    have ih := noTrailZero_incB (u := c :: v) h
    rcases hv : incB (c :: v) with _ | ⟨d, w⟩
    · exact False.elim (incB_ne_nil (c :: v) hv)
    · rw [incB, hv]
      rw [hv] at ih
      exact ih

private theorem exists_split_noTrailZero : ∀ {z : List Bool}, NoTrailZero z →
    z = [] ∨ ∃ k s, z = List.replicate k false ++ (true :: s) ∧ NoTrailZero s
  | [], _ => Or.inl rfl
  | [false], h => nomatch h
  | [true], _ => Or.inr ⟨0, [], rfl, trivial⟩
  | false :: c :: v, h => by
    rcases exists_split_noTrailZero (z := c :: v) h with h_nil | ⟨k, s, heq, hs⟩
    · cases h_nil
    · exact Or.inr ⟨k + 1, s, by simp [List.replicate_succ, heq], hs⟩
  | true :: c :: v, h => Or.inr ⟨0, c :: v, rfl, h⟩

private theorem exists_split_first_false {z : List Bool} (hz : 0 < rem z) :
    ∃ k s, z = List.replicate k true ++ (false :: s) ∧
      incB z = List.replicate k false ++ (true :: s) := by
  induction z with
  | nil => simp [rem] at hz
  | cons b z ih =>
    cases b
    · exact ⟨0, z, rfl, rfl⟩
    · simp only [rem] at hz
      rcases ih (by omega) with ⟨k, s, hz_eq, hinc_eq⟩
      exact ⟨k + 1, s, by simp [List.replicate_succ, hz_eq], by
        simp [incB, List.replicate_succ, hinc_eq]⟩

private theorem rem_incB (u : List Bool) (hu : 0 < rem u) : rem (incB u) = rem u - 1 := by
  induction u with
  | nil => simp [rem] at hu
  | cons b u ih =>
    cases b
    · simp [incB, rem]
    · simp only [rem] at hu
      have h_ih := ih (by omega)
      simp only [incB, rem, h_ih]
      omega

private theorem rem_iterInc (n : Nat) (u : List Bool) (hn : n ≤ rem u) :
    rem (iterInc n u) = rem u - n := by
  induction n with
  | zero => simp [iterInc]
  | succ n ih =>
    simp only [iterInc]
    rw [rem_incB _ (by rw [ih (by omega)]; omega), ih (by omega)]
    omega

private theorem length_iterInc (n : Nat) (u : List Bool) (hn : n ≤ rem u) :
    (iterInc n u).length = u.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h_rem := rem_iterInc n u (by omega)
    simp only [iterInc]
    rw [length_incB _ (by omega), ih (by omega)]

private theorem iterInc_rem_eq (u : List Bool) :
    iterInc (rem u) u = List.replicate u.length true := by
  apply eq_of_rem_eq_of_length_eq
  · rw [length_iterInc _ _ (le_refl _), List.length_replicate]
  · rw [rem_iterInc _ _ (le_refl _), Nat.sub_self, rem_replicate_true]

/-! ## Sweep Primitives and Synchronized Binary Counter Increment -/

private theorem tr_B_step (l r : zB) :
    (([1] +> l) <{{Q_B}} ([0] +> r)) [target_tm]⊢⁺
    (l <{{Q_B}} ([0, 1] +> r)) := by execN 3

private theorem tr_B_0_bounce (l r : zB) :
    (([0] +> l) <{{Q_B}} ([0, 1] +> r)) [target_tm]⊢⁺
    (([1, 1, 1] +> l) {{Q_A}}> r) := by execN 5

private theorem tr_D_step (l r : zB) :
    (([1] +> l) <{{Q_D}} r) [target_tm]⊢⁺
    (l <{{Q_D}} ([0] +> r)) := by execN 1

private theorem tr_E_step (l r : zB) :
    (l {{Q_E}}> ([1, 1, 1] +> r)) [target_tm]⊢⁺
    (([0, 1, 1] +> l) {{Q_E}}> r) := by execN 3

private theorem tr_A_1 (l r : zB) :
    (l {{Q_A}}> ([1] +> r)) [target_tm]⊢⁺
    (([0] +> l) {{Q_E}}> r) := by execN 1

private theorem tr_A_0000 (l r : zB) :
    (l {{Q_A}}> ([0, 0, 0, 0] +> r)) [target_tm]⊢⁺
    (l <{{Q_D}} ([0, 0, 0, 1] +> r)) := by execN 9

private theorem tr_A_0001 (l r : zB) :
    (l {{Q_A}}> ([0, 0, 0, 1] +> r)) [target_tm]⊢⁺
    (([1, 1, 1, 1] +> l) {{Q_A}}> r) := by execN 6

private theorem sweep_D (k : Nat) (l r : zB) :
    (([1] ^ k +> l) <{{Q_D}} r) [target_tm]⊢*
    (l <{{Q_D}} ([0] ^ k +> r)) := by
  induction k generalizing r with
  | zero => simp only [zPz, append_nil]; finish
  | succ k ih =>
    rw [zPsr [1] k l]
    have h1 := tr_D_step ([1] ^ k +> l) r
    have h2 := ih ([0] +> r)
    rw [zPa1 [0] k r] at h2
    exact zPs (z02 h1 h2)

private theorem sweep_B (k : Nat) (l r : zB) :
    (([1] ^ k +> l) <{{Q_B}} ([0] +> r)) [target_tm]⊢*
    (l <{{Q_B}} ([0] +> ([1] ^ k +> r))) := by
  induction k generalizing r with
  | zero => simp only [zPz, append_nil]; finish
  | succ k ih =>
    rw [zPsr [1] k l]
    have h1 := tr_B_step ([1] ^ k +> l) r
    have h2 := ih ([1] +> r)
    change (([1] ^ k +> l) <{{Q_B}} ([0] +> ([1] +> r))) [target_tm]⊢*
      (l <{{Q_B}} ([0] +> ([1] ^ k +> ([1] +> r)))) at h2
    rw [zPa1 [1] k r] at h2
    exact zPs (z02 h1 h2)

private theorem sweep_E (k : Nat) (l r : zB) :
    (l {{Q_E}}> ([1, 1, 1] ^ k +> r)) [target_tm]⊢*
    (([0, 1, 1] ^ k +> l) {{Q_E}}> r) := by
  induction k generalizing l with
  | zero => simp only [zPz, append_nil]; finish
  | succ k ih =>
    rw [zPsr [1, 1, 1] k r]
    have h1 := tr_E_step l ([1, 1, 1] ^ k +> r)
    have h2 := ih ([0, 1, 1] +> l)
    rw [zPa1 [0, 1, 1] k l] at h2
    exact zPs (z02 h1 h2)

private theorem sweep_A_0001 (k : Nat) (l r : zB) :
    (l {{Q_A}}> ([0, 0, 0, 1] ^ k +> r)) [target_tm]⊢*
    (([1] ^ (4 * k) +> l) {{Q_A}}> r) := by
  induction k generalizing l with
  | zero => simp only [Nat.mul_zero, zPz, append_nil]; finish
  | succ k ih =>
    rw [zPsr [0, 0, 0, 1] k r]
    have h1 := tr_A_0001 l ([0, 0, 0, 1] ^ k +> r)
    have h2 := ih ([1, 1, 1, 1] +> l)
    have h_eq : [1] ^ (4 * k) +> ([1, 1, 1, 1] +> l) = [1] ^ (4 * (k + 1)) +> l := by
      have hm : 4 * (k + 1) = 4 * k + 4 := by omega
      rw [hm, zPar [1] (4 * k) 4 l]
      rfl
    rw [h_eq] at h2
    exact zPs (z02 h1 h2)

/-- Carry propagation across `data u` on the left tape. -/
private theorem cInc (u : List Bool) (r : zB) (hu : 0 < rem u) :
    ((data u) <{{Q_B}} ([0, 1, 1] +> r)) [target_tm]⊢⁺
    ((data (false :: incB u)) {{Q_E}}> r) := by
  induction u generalizing r with
  | nil => simp [rem] at hu
  | cons a u ih =>
    cases a with
    | false =>
      simp only [data, lblock, bit, incB]
      have h1 := tr_B_0_bounce ([1, 1] +> data u) ([1] +> r)
      have h2 := tr_A_1 ([1, 1, 1, 1, 1] +> data u) r
      exact zPt h1 h2
    | true =>
      simp only [rem] at hu
      simp only [data, lblock, bit, incB]
      have h1 : (([1, 1, 1] +> data u) <{{Q_B}} ([0, 1, 1] +> r)) [target_tm]⊢⁺
          ((data u) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1] +> r))) := by execN 9
      have h2 := ih ([1, 1, 1] +> r) (by omega)
      have h3 := tr_E_step (data (false :: incB u)) r
      exact zPt h1 (zPt h2 h3)

/-- Full left-counter increment from `data (false :: b :: u) <{{Q_D}} ([0,0,0,0] +> r)`. -/
private theorem cInc_wrap (b : Bool) (u : List Bool) (r : zB) (hu : 0 < rem u) :
    ((data (false :: b :: u)) <{{Q_D}} ([0, 0, 0, 0] +> r)) [target_tm]⊢⁺
    Conf (false :: b :: incB u) ([0, 0] +> r) := by
  cases b with
  | false =>
    have h1 : ((data (false :: false :: u)) <{{Q_D}} ([0, 0, 0, 0] +> r)) [target_tm]⊢⁺
        ((data u) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1, 1, 1, 0, 0] +> r))) := by execN 40
    have h2 := cInc u ([1, 1, 1, 1, 1, 0, 0] +> r) hu
    have h3 : ((data (false :: incB u)) {{Q_E}}> ([1, 1, 1, 1, 1, 0, 0] +> r)) [target_tm]⊢⁺
        Conf (false :: false :: incB u) ([0, 0] +> r) := by execN 5
    exact zPt h1 (zPt h2 h3)
  | true =>
    have h1 : ((data (false :: true :: u)) <{{Q_D}} ([0, 0, 0, 0] +> r)) [target_tm]⊢⁺
        ((data u) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1, 1, 0, 0, 0] +> r))) := by execN 20
    have h2 := cInc u ([1, 1, 1, 1, 0, 0, 0] +> r) hu
    have h3 : ((data (false :: incB u)) {{Q_E}}> ([1, 1, 1, 1, 0, 0, 0] +> r)) [target_tm]⊢⁺
        Conf (false :: true :: incB u) ([0, 0] +> r) := by execN 25
    exact zPt h1 (zPt h2 h3)

private theorem rdataOn_replicate_true (k : Nat) (r : zB) :
    [0, 0, 0] +> rdataOn (List.replicate k true) r = [0, 0, 0, 1] ^ k +> ([0, 0, 0] +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, rdataOn_cons, rblock, rd1, zPsl, append_assoc]
    change [0, 0, 0, 1] +> ([0, 0, 0] +> rdataOn (List.replicate k true) r) =
      [0, 0, 0, 1] +> ([0, 0, 0, 1] ^ k +> ([0, 0, 0] +> r))
    rw [ih]

private theorem zeros_4k_rdataOn (k : Nat) (r : zB) :
    [0] ^ (4 * k) +> r = rdataOn (List.replicate k false) r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [hm, zPar [0] 4 (4 * k) r, ih]
    rfl

/-- Single synchronized increment on `Conf (false :: b :: u) ([0, 0, 0] +> rdataOn z r)`. -/
private theorem step_inc_on (b : Bool) (u z : List Bool) (r : zB)
    (hu : 0 < rem u) (hz : 0 < rem z) :
    (Conf (false :: b :: u) ([0, 0, 0] +> rdataOn z r)) [target_tm]⊢⁺
    Conf (false :: b :: incB u) ([0, 0, 0] +> rdataOn (incB z) r) := by
  rcases exists_split_first_false hz with ⟨k, s, rfl, h_inc_z⟩
  rw [h_inc_z]
  have h_r1 : [0, 0, 0] +> rdataOn (List.replicate k true ++ (false :: s)) r =
      [0, 0, 0, 1] ^ k +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdataOn s r)) := by
    rw [rdataOn_append, rdataOn_replicate_true]
    rfl
  rw [h_r1, Conf]
  have h1 := sweep_A_0001 k ([1, 1] +> data (false :: b :: u)) ([0, 0, 0,
    0] +> ([0, 0, 0] +> rdataOn s r))
  have h2 := tr_A_0000 ([1] ^ (4 * k) +> ([1, 1] +> data (false :: b :: u)))
    ([0, 0, 0] +> rdataOn s r)
  have h_l_eq : ([1] ^ (4 * k) +> ([1, 1] +> data (false :: b :: u))) =
      [1] ^ (4 * k + 2) +> data (false :: b :: u) := by
    rw [zPar [1] (4 * k) 2]
    rfl
  rw [h_l_eq] at h1 h2
  have h3 := sweep_D (4 * k + 2) (data (false :: b :: u)) ([0, 0, 0,
    1] +> ([0, 0, 0] +> rdataOn s r))
  have h_r2 : [0] ^ (4 * k + 2) +> ([0, 0, 0, 1] +> ([0, 0, 0] +> rdataOn s r)) =
      [0, 0, 0, 0] +> ([0] +> rdataOn (List.replicate k false ++ (true :: s)) r) := by
    have hm : 4 * k + 2 = 2 + 4 * k := by omega
    rw [hm, zPar [0] 2 (4 * k)]
    change [0, 0] +> ([0] ^ (4 * k) +> ([0, 0, 0, 1, 0, 0, 0] +> rdataOn s r)) =
      [0, 0, 0, 0] +> ([0] +> rdataOn (List.replicate k false ++ (true :: s)) r)
    have h_comm : [0] ^ (4 * k) +> ([0, 0, 0, 1, 0, 0, 0] +> rdataOn s r) =
        [0, 0, 0] +> ([0] ^ (4 * k) +> ([1, 0, 0, 0] +> rdataOn s r)) := by
      have h_3 : [0, 0, 0, 1, 0, 0, 0] +> rdataOn s r = ([0] : zF) ^ 3 +>
        ([1, 0, 0, 0] +> rdataOn s r) := rfl
      rw [h_3, ← zPar [0] (4 * k) 3, show 4 * k + 3 = 3 + 4 * k from by omega, zPar [0] 3 (4 * k)]
      rfl
    rw [h_comm, zeros_4k_rdataOn, rdataOn_append]
    rfl
  rw [h_r2] at h3
  have h4 := cInc_wrap b u ([0] +> rdataOn (List.replicate k false ++ (true :: s)) r) hu
  exact zSpp h1 (zPt (z02 h2 h3) h4)

private theorem steps_inc_on (m : Nat) (b : Bool) (u z : List Bool) (r : zB)
    (hu : m ≤ rem u) (hz : m ≤ rem z) :
    (Conf (false :: b :: u) ([0, 0, 0] +> rdataOn z r)) [target_tm]⊢*
    Conf (false :: b :: iterInc m u) ([0, 0, 0] +> rdataOn (iterInc m z) r) := by
  induction m with
  | zero => simp only [iterInc]; finish
  | succ m ih =>
    have h1 := ih (by omega) (by omega)
    have h_ru := rem_iterInc m u (by omega)
    have h_rz := rem_iterInc m z (by omega)
    have h2 := step_inc_on b (iterInc m u) (iterInc m z) r (by omega) (by omega)
    exact zPs (zSpp h1 h2)

/-- Master `0^k` counting theorem: counts `2^k - 1` increments on `[0, 0, 0] +> rdataOn (0^k) ([1]
+> r)`
and sweeps the resulting `[0, 0, 0, 1]^(k+1)` into `1^(4k+4)` on `L`. -/
private theorem count_3plus4k (k : Nat) (b : Bool) (u : List Bool) (r : zB)
    (hu : 2 ^ k - 1 ≤ rem u) :
    (Conf (false :: b :: u) ([0, 0, 0] +> rdataOn (List.replicate k false) ([1] +> r)))
      [target_tm]⊢⁺
    (([1] ^ (4 * k + 4) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ k - 1) u))) {{Q_A}}> r) := by
  have hz_rem : 2 ^ k - 1 ≤ rem (List.replicate k false) := by
    rw [rem_replicate_false]
  have h1 := steps_inc_on (2 ^ k - 1) b u (List.replicate k false) ([1] +> r) hu hz_rem
  have h_iter_z : iterInc (2 ^ k - 1) (List.replicate k false) = List.replicate k true := by
    have h := iterInc_rem_eq (List.replicate k false)
    rw [rem_replicate_false, List.length_replicate] at h
    exact h
  rw [h_iter_z, rdataOn_replicate_true] at h1
  have h_pow1 : [0, 0, 0, 1] ^ k +> ([0, 0, 0] +> ([1] +> r)) = [0, 0, 0, 1] ^ (k + 1) +> r := by
    change [0, 0, 0, 1] ^ k +> ([0, 0, 0, 1] +> r) = [0, 0, 0, 1] ^ (k + 1) +> r
    exact zPa1 [0, 0, 0, 1] k r
  rw [h_pow1] at h1
  rw [zPsr [0, 0, 0, 1] k r] at h1
  have h2a := tr_A_0001 ([1, 1] +> data (false :: b :: iterInc (2 ^ k - 1) u))
    ([0, 0, 0, 1] ^ k +> r)
  have h2b := sweep_A_0001 k ([1, 1, 1, 1] +> ([1, 1] +> data (false :: b
    :: iterInc (2 ^ k - 1) u))) r
  have h_ones : [1] ^ (4 * k) +> ([1, 1, 1, 1] +> ([1, 1] +> data
    (false :: b :: iterInc (2 ^ k - 1) u))) =
      [1] ^ (4 * k + 4) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ k - 1) u)) := by
    rw [zPar [1] (4 * k) 4]
    rfl
  rw [h_ones] at h2b
  exact zSpp h1 (z02 h2a h2b)

/-! ## Segmented System Specification (`SegMode`, `SegState`, `ValidSeg`) -/

private inductive SegMode where
  | modeP3
  | modeP0
  | modeP1
  | modeP2
  | modeP10
  | modeP100
  | modeP0010
  | modeP00010
deriving DecidableEq

private abbrev SegState := SegMode × List Bool × List Bool


private def modePfx : SegMode → zF
  | .modeP3 => [0, 0, 0]
  | .modeP0 => []
  | .modeP1 => [0]
  | .modeP2 => [0, 0]
  | .modeP10 => [1, 0]
  | .modeP100 => [1, 0, 0]
  | .modeP0010 => [0, 0, 1, 0]
  | .modeP00010 => [0, 0, 0, 1, 0]

private def segEvalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  Conf s.2.1 (modePfx s.1 +> rdata s.2.2)

private def capExp (m : SegMode) (z : List Bool) : Nat :=
  let L := z.length
  match m with
  | .modeP3 => 0
  | .modeP0 => 2 ^ L
  | .modeP1 => if L = 0 then 1 else 2 ^ (L - 1) + 1
  | .modeP2 => if L = 0 then 1 else if L = 1 then 0 else 2 ^ (L - 1)
  | .modeP10 => if L = 0 then 1 else 2 ^ L + 1
  | .modeP100 => 2 ^ L
  | .modeP0010 => if L = 0 then 0 else 2 ^ (L - 1)
  | .modeP00010 => if L = 0 then 1 else 2 ^ L - 1

private def ValidSeg (s : SegState) : Prop :=
  ∃ b u, s.2.1 = false :: b :: u ∧
    2 ≤ u.length ∧
    s.2.2.length ≤ u.length ∧
    NoTrailZero s.2.2 ∧
    capExp s.1 s.2.2 ≤ rem u


private theorem data_replicate_false_append (k : Nat) (w : List Bool) :
    ([0, 1, 1] : zF) ^ k +> data w = data (List.replicate k false ++ w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [zPsr [0, 1, 1] k (data w), ih, List.replicate_succ, List.cons_append]
    simp only [data_cons, bit]

/-! ## Master Multi-Sweep Primitives (`count_4plus4k`, `qc_inc_rdata`, `qb_sweep`) -/

private theorem half_inc_on (k : Nat) (b : Bool) (u : List Bool) (r : zB)
    (hu : 2 ^ k ≤ rem u) :
    (Conf (false :: b :: u) (([0] : zF) ^ (4 * k + 4) +> r)) [target_tm]⊢⁺
    Conf (false :: b :: iterInc (2 ^ k) u) ([0, 0, 0] +> rdataOn (List.replicate k false)
      ([1] +> r)) := by
  have hp := pow2_pos k
  have h_in : ([0] : zF) ^ (4 * k + 4) +> r =
      [0, 0, 0] +> rdataOn (List.replicate k false) ([0] +> r) := by
    have hm : 4 * k + 4 = 3 + (4 * k + 1) := by omega
    rw [hm, zPar [0] 3 (4 * k + 1) r, zPar [0] (4 * k) 1 r, zeros_4k_rdataOn]
    rfl
  rw [h_in]
  have hz_rem : 2 ^ k - 1 ≤ rem (List.replicate k false) := by rw [rem_replicate_false]
  have h1 := steps_inc_on (2 ^ k - 1) b u (List.replicate k false) ([0] +> r) (by omega) hz_rem
  have h_iter_z : iterInc (2 ^ k - 1) (List.replicate k false) = List.replicate k true := by
    have h := iterInc_rem_eq (List.replicate k false)
    rw [rem_replicate_false, List.length_replicate] at h
    exact h
  rw [h_iter_z, rdataOn_replicate_true] at h1
  have h_four : [0, 0, 0] +> ([0] +> r) = [0, 0, 0, 0] +> r := rfl
  rw [h_four, Conf] at h1
  have h2 := sweep_A_0001 k ([1, 1] +> data (false :: b :: iterInc (2 ^ k - 1) u))
    ([0, 0, 0, 0] +> r)
  have h_l : ([1] ^ (4 * k) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ k - 1) u))) =
      [1] ^ (4 * k + 2) +> data (false :: b :: iterInc (2 ^ k - 1) u) := by
    rw [zPar [1] (4 * k) 2]
    rfl
  rw [h_l] at h2
  have h3 := tr_A_0000 ([1] ^ (4 * k + 2) +> data (false :: b :: iterInc (2 ^ k - 1) u)) r
  have h4 := sweep_D (4 * k + 2) (data (false :: b :: iterInc (2 ^ k - 1) u)) ([0, 0, 0, 1] +> r)
  have h_r2 : ([0] : zF) ^ (4 * k + 2) +> ([0, 0, 0, 1] +> r) =
      [0, 0, 0, 0] +> ([0] +> rdataOn (List.replicate k false) ([1] +> r)) := by
    have h_3 : [0, 0, 0, 1] +> r = ([0] : zF) ^ 3 +> ([1] +> r) := rfl
    rw [h_3, ← zPar [0] (4 * k + 2) 3, show 4 * k + 2 + 3 = 5 + 4 * k from by omega,
        zPar [0] 5 (4 * k) ([1] +> r), zeros_4k_rdataOn]
    rfl
  rw [h_r2] at h4
  have h_ru := rem_iterInc (2 ^ k - 1) u (by omega)
  have h5 := cInc_wrap b (iterInc (2 ^ k - 1) u) ([0] +> rdataOn (List.replicate k false)
    ([1] +> r)) (by omega)
  have h_inc_u : incB (iterInc (2 ^ k - 1) u) = iterInc (2 ^ k) u := by
    have hk : 2 ^ k = (2 ^ k - 1).succ := by omega
    rw [hk]
    rfl
  rw [h_inc_u] at h5
  exact zSpp h1 (zSpp h2 (zPt (z02 h3 h4) h5))

private theorem count_4plus4k (k : Nat) (b : Bool) (u : List Bool) (r : zB)
    (hu : 2 ^ (k + 1) - 1 ≤ rem u) :
    (Conf (false :: b :: u) (([0] : zF) ^ (4 * k + 4) +> r)) [target_tm]⊢⁺
    (([1] ^ (4 * k + 4) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ (k + 1) - 1) u)))
      {{Q_A}}> r) := by
  have hp := pow2_pos k
  have hp1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have h1 := half_inc_on k b u r (by omega)
  have h_ru := rem_iterInc (2 ^ k) u (by omega)
  have h2 := count_3plus4k k b (iterInc (2 ^ k) u) r (by omega)
  rw [← iterInc_add, show 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 from by omega] at h2
  exact zPt h1 h2

private theorem tr_D_0_to_B (l r : zB) :
    (([0] +> l) <{{Q_D}} ([0] +> r)) [target_tm]⊢⁺
    (l <{{Q_B}} ([0, 1] +> r)) := by execN 5

private theorem rdata_incB_append_false (s : List Bool) :
    rdata (incB (s ++ [false])) = rdata (incB s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a
    · simp only [List.cons_append, incB, rdata, rdataOn_cons]
      have h := rdata_append_replicate_false s 1
      simp only [List.replicate, rdata] at h
      rw [h]
    · simp only [List.cons_append, incB, rdata, rdataOn_cons]
      simp only [rdata] at ih
      rw [ih]

private theorem qc_inc_rdata (l : zB) (s : List Bool) :
    (([1, 0] +> l) {{Q_C}}> rdata s) [target_tm]⊢⁺
    (l <{{Q_B}} ([0, 1] +> rdata (incB s))) := by
  have hs0 : rdata s = rdata (s ++ [false]) := (rdata_append_replicate_false s 1).symm
  have hrem : 0 < rem (s ++ [false]) := by
    rw [rem_append]; simp only [rem]; have := pow2_pos s.length; omega
  rcases exists_split_first_false hrem with ⟨m, st, h_eq, h_inc⟩
  rw [hs0, ← rdata_incB_append_false, h_inc, h_eq]
  rcases m with _ | m'
  · simp only [List.replicate, List.nil_append, rdata, rdataOn_cons, rblock, rd0, rd1]
    execN 7
  · have h_in : rdata (List.replicate (m' + 1) true ++ false :: st) =
        [1] +> ([0, 0, 0, 1] ^ m' +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))) := by
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd1,
        append_cons, append_nil]
      change [1] +> ([0, 0, 0] +> rdataOn (List.replicate m' true ++ false :: st) default) = _
      rw [rdataOn_append, rdataOn_replicate_true]
      rfl
    rw [h_in]
    have h1 : (([1, 0] +> l) {{Q_C}}> ([1] +> ([0, 0, 0, 1] ^ m' +>
      ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))))) [target_tm]⊢⁺
        (([1, 1, 0] +> l) {{Q_A}}> ([0, 0, 0, 1] ^ m' +> ([0, 0, 0,
          0] +> ([0, 0, 0] +> rdata st)))) := by execN 1
    have h2 := sweep_A_0001 m' ([1, 1, 0] +> l) ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))
    have h_l : ([1] ^ (4 * m') +> ([1, 1, 0] +> l)) = [1] ^ (4 * m' + 2) +> ([0] +> l) := by
      rw [zPar [1] (4 * m') 2]; rfl
    rw [h_l] at h2
    have h3 := tr_A_0000 ([1] ^ (4 * m' + 2) +> ([0] +> l)) ([0, 0, 0] +> rdata st)
    have h4 := sweep_D (4 * m' + 2) ([0] +> l) ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata st))
    have h_r : ([0] : zF) ^ (4 * m' + 2) +> ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata st)) =
        [0] +> rdata (List.replicate (m' + 1) false ++ true :: st) := by
      have h_3 : [0, 0, 0, 1] +> ([0, 0, 0] +> rdata st) = ([0] : zF) ^ 3 +>
        ([1, 0, 0, 0] +> rdata st) := rfl
      rw [h_3, ← zPar [0] (4 * m' + 2) 3, show 4 * m' + 2 + 3 = 1 + 4 * (m' + 1) from by omega,
          zPar [0] 1 (4 * (m' + 1)), zeros_4k_rdataOn]
      simp only [rdata, rdataOn_append, rdataOn_cons, rblock, rd1]; rfl
    rw [h_r] at h4
    have h5 := tr_D_0_to_B l (rdata (List.replicate (m' + 1) false ++ true :: st))
    exact zPt h1 (zSpp h2 (zPt (z02 h3 h4) h5))

private theorem step_10 (b : Bool) (u z : List Bool) (hu : 0 < rem u) :
    (Conf (false :: b :: u) ([1, 0] +> rdata z)) [target_tm]⊢⁺
    Conf (false :: b :: incB u) ([0, 0] +> rdata (incB z)) := by
  have hz0 : rdata z = rdata (z ++ [false]) := (rdata_append_replicate_false z 1).symm
  have hrem : 0 < rem (z ++ [false]) := by
    rw [rem_append]; simp only [rem]; have := pow2_pos z.length; omega
  rcases exists_split_first_false hrem with ⟨m, st, h_eq, h_inc⟩
  rw [hz0, ← rdata_incB_append_false, h_inc, h_eq]
  rcases m with _ | m'
  · simp only [List.replicate, List.nil_append, rdata, rdataOn_cons, rblock, rd0, rd1]
    have h1 : (Conf (false :: b :: u) ([1, 0] +> ([0, 0, 0, 0] +> rdataOn st default)))
      [target_tm]⊢⁺
        ((data (false :: b :: u)) <{{Q_D}} ([0, 0, 0, 0] +> ([1, 0, 0,
          0] +> rdataOn st default))) := by execN 11
    have h2 := cInc_wrap b u ([1, 0, 0, 0] +> rdataOn st default) hu
    exact zPt h1 h2
  · have h_in : [1, 0] +> rdata (List.replicate (m' + 1) true ++ false :: st) =
        [1, 0, 1] +> ([0, 0, 0, 1] ^ m' +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))) := by
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd1]
      change [1, 0, 1] +> ([0, 0, 0] +> rdataOn (List.replicate m' true ++ false :: st) default) = _
      rw [rdataOn_append, rdataOn_replicate_true]
      rfl
    rw [h_in]
    have h1 : (Conf (false :: b :: u) ([1, 0, 1] +> ([0, 0, 0, 1] ^ m' +>
      ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))))) [target_tm]⊢⁺
        ((([1] : zF) ^ 5 +> data (false :: b :: u)) {{Q_A}}> ([0, 0, 0,
          1] ^ m' +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st)))) := by execN 7
    have h2 := sweep_A_0001 m' (([1] : zF) ^ 5 +> data (false :: b :: u))
      ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))
    have h_l : (([1] : zF) ^ (4 * m') +> (([1] : zF) ^ 5 +> data (false :: b :: u))) =
        ([1] : zF) ^ (4 * m' + 5) +> data (false :: b :: u) := by
      rw [← zPar [1] (4 * m') 5]
    rw [h_l] at h2
    have h3 := tr_A_0000 (([1] : zF) ^ (4 * m' + 5) +> data (false :: b :: u))
      ([0, 0, 0] +> rdata st)
    have h4 := sweep_D (4 * m' + 5) (data (false :: b :: u)) ([0, 0, 0,
      1] +> ([0, 0, 0] +> rdata st))
    have h_r : ([0] : zF) ^ (4 * m' + 5) +> ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata st)) =
        [0, 0, 0, 0] +> rdata (List.replicate (m' + 1) false ++ true :: st) := by
      have h_3 : [0, 0, 0, 1] +> ([0, 0, 0] +> rdata st) = ([0] : zF) ^ 3 +>
        ([1, 0, 0, 0] +> rdata st) := rfl
      rw [h_3, ← zPar [0] (4 * m' + 5) 3, show 4 * m' + 5 + 3 = 4 + 4 * (m' + 1) from by omega,
          zPar [0] 4 (4 * (m' + 1)), zeros_4k_rdataOn]
      simp only [rdata, rdataOn_append, rdataOn_cons, rblock, rd1]; rfl
    rw [h_r] at h4
    have h5 := cInc_wrap b u (rdata (List.replicate (m' + 1) false ++ true :: st)) hu
    exact zPt h1 (zSpp h2 (zPt (z02 h3 h4) h5))

private theorem ones_3Q (Q : Nat) (r : zB) :
    ([1] : zF) ^ (3 * Q) +> r = ([1, 1, 1] : zF) ^ Q +> r := by
  induction Q with
  | zero => rfl
  | succ Q ih =>
    have hm : 3 * (Q + 1) = 3 + 3 * Q := by omega
    rw [hm, zPar [1] 3 (3 * Q) r, ih]
    rfl

private theorem qb_to_E_sweep (Q rem_ones : Nat) (w : List Bool) (r : zB) :
    ((([1] : zF) ^ (3 * Q + rem_ones) +> data (false :: w)) <{{Q_B}} ([0, 1, 1] +> r)) [target_tm]⊢⁺
    (data (List.replicate (Q + 1) false ++ (true :: w)) {{Q_E}}> (([1] : zF) ^ rem_ones +> r)) := by
  have h1 := sweep_B (3 * Q + rem_ones) (data (false :: w)) ([1, 1] +> r)
  change ((([1] : zF) ^ (3 * Q + rem_ones) +> data (false :: w)) <{{Q_B}} ([0, 1, 1] +> r))
    [target_tm]⊢*
    (data (false :: w) <{{Q_B}} ([0] +> (([1] : zF) ^ (3 * Q + rem_ones) +> ([1, 1] +> r)))) at h1
  have h_r : ([1] : zF) ^ (3 * Q + rem_ones) +> ([1, 1] +> r) =
      [1, 1] +> (([1, 1, 1] : zF) ^ Q +> (([1] : zF) ^ rem_ones +> r)) := by
    have h_2 : [1, 1] +> r = ([1] : zF) ^ 2 +> r := rfl
    rw [h_2, ← zPar [1] (3 * Q + rem_ones) 2,
        show 3 * Q + rem_ones + 2 = 2 + (3 * Q + rem_ones) from by omega,
        zPar [1] 2 (3 * Q + rem_ones), zPar [1] (3 * Q) rem_ones, ones_3Q]
    rfl
  rw [h_r] at h1
  have h2 : (data (false :: w) <{{Q_B}} ([0, 1, 1] +> (([1, 1, 1] : zF) ^ Q +>
    (([1] : zF) ^ rem_ones +> r)))) [target_tm]⊢⁺
      (data (false :: true :: w) {{Q_E}}> (([1, 1, 1] : zF) ^ Q +>
        (([1] : zF) ^ rem_ones +> r))) := by execN 6
  have h3 := sweep_E Q (data (false :: true :: w)) (([1] : zF) ^ rem_ones +> r)
  rw [data_replicate_false_append] at h3
  have h_rep : List.replicate Q false ++ (false :: true :: w) = List.replicate (Q + 1) false
    ++ (true :: w) := by
    clear h1 h2 h3 h_r
    induction Q with
    | zero => rfl
    | succ Q ih => simp only [List.replicate_succ, List.cons_append, ih]
  rw [h_rep] at h3
  exact zSpp h1 (z02 h2 h3)

private theorem e_end_rem2 (w : List Bool) (r : zB) :
    (data (false :: w) {{Q_E}}> ([1, 1] +> r)) [target_tm]⊢⁺
    Conf (false :: w) r := by execN 2

private theorem e_end_rem1 (w : List Bool) (r : zB) :
    (data (false :: false :: w) {{Q_E}}> ([1, 0] +> r)) [target_tm]⊢⁺
    Conf (false :: true :: w) r := by execN 22

/-! ## Mode Closure Helpers and Non-`modeP3` Transitions -/

private theorem validSeg_mk (m : SegMode) (b : Bool) (u z : List Bool)
    (hu : 2 ≤ u.length) (hz : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp m z ≤ rem u) :
    ValidSeg (m, false :: b :: u, z) :=
  ⟨b, u, rfl, hu, hz, hntz, hcap⟩

private theorem ones_add2 (n : Nat) (r : zB) :
    ([1] : zF) ^ n +> ([1, 1] +> r) = ([1] : zF) ^ (n + 2) +> r := by
  change ([1] : zF) ^ n +> (([1] : zF) ^ 2 +> r) = _
  rw [← zPar [1] n 2]

private theorem ones_split2 (n : Nat) (r : zB) :
    ([1] : zF) ^ (n + 2) +> r = [1, 1] +> (([1] : zF) ^ n +> r) := by
  rw [show n + 2 = 2 + n from by omega, zPar [1] 2 n]; rfl


private theorem noTrailZero_cons (b : Bool) {u : List Bool} (hne : u ≠ []) (hu : NoTrailZero u) :
    NoTrailZero (b :: u) := by
  rcases u with _ | ⟨c, v⟩
  · contradiction
  · exact hu

private theorem noTrailZero_ne_nil_of_cons_false {u : List Bool} (h : NoTrailZero (false :: u)) : u
    ≠ [] := by
  intro hu
  rw [hu] at h
  exact nomatch h

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => omega
  | step _ ih => rw [Nat.pow_succ]; omega

private theorem pow2_length_incB_le (s : List Bool) : 2 ^ (incB s).length ≤ 2 * 2 ^ s.length := by
  have h := pow2_mono (length_incB_le s)
  rw [Nat.pow_succ] at h
  omega

private theorem rem_cons_ge (b : Bool) (v : List Bool) : 2 * rem v ≤ rem (b :: v) := by
  cases b <;> simp only [rem] <;> omega

private theorem rem_rep_false_true_cons (d : Nat) (b : Bool) (v : List Bool) :
    4 * rem v ≤ rem (List.replicate d false ++ (true :: b :: v)) := by
  rw [rem_append, List.length_replicate]
  have hp : 1 ≤ 2 ^ d := pow2_pos d
  have hb : 4 * rem v ≤ rem (true :: b :: v) := by cases b <;> simp only [rem] <;> omega
  have hm : 1 * (4 * rem v) ≤ 2 ^ d * rem (true :: b :: v) := Nat.mul_le_mul hp hb
  omega

private theorem mul_ge_add_of_ge_two {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a * b := by
  have h1 : a * b = a * (b - 1) + a := by
    rw [← Nat.mul_succ]; exact congrArg (a * ·) (by omega)
  have h2 : 2 * (b - 1) ≤ a * (b - 1) := Nat.mul_le_mul_right (b - 1) ha
  omega

private theorem iterInc_two_mul_cons (m : Nat) (b : Bool) (u : List Bool) :
    iterInc (2 * m) (b :: u) = b :: iterInc m u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hm, iterInc, iterInc, ih]
    cases b <;> rfl

private theorem tr_1000_to_D (l r : zB) :
    (([1, 1] +> l) {{Q_A}}> ([1, 0, 0, 0] +> r)) [target_tm]⊢⁺
    (l <{{Q_D}} ([0, 0, 0, 0, 1, 0] +> r)) := by execN 11

private theorem loop_4m3 (d m : Nat) (b : Bool) (v : List Bool) (r_end : zB)
    (hv : 2 ^ (m + d + 1) - 2 ^ m - 1 ≤ rem v) :
    (Conf (false :: b :: v) (([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))))
      [target_tm]⊢⁺
    ((([1] : zF) ^ (4 * (m + d) + 6) +> data (false :: b :: iterInc
      (2 ^ (m + d + 1) - 2 ^ m - 1) v)) {{Q_A}}> r_end) := by
  induction d generalizing m v with
  | zero =>
    have hp := pow2_pos m
    have hm_exp : 2 ^ (m + 0 + 1) - 2 ^ m - 1 = 2 ^ m - 1 := by
      simp only [Nat.add_zero, Nat.pow_succ]; omega
    rw [hm_exp] at hv ⊢
    have h_in : ([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ 0 +> r_end)) =
        [0, 0, 0] +> rdataOn (List.replicate m false) ([1] +> r_end) := by
      rw [show 4 * m + 3 = 3 + 4 * m from by omega, zPar [0] 3 (4 * m), zeros_4k_rdataOn]
      rfl
    rw [h_in]
    have h1 := count_3plus4k m b v r_end hv
    have h_l : ([1] ^ (4 * m + 4) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ m - 1) v))) =
        ([1] : zF) ^ (4 * (m + 0) + 6) +> data (false :: b :: iterInc (2 ^ m - 1) v) := by
      rw [ones_add2, show 4 * m + 4 + 2 = 4 * (m + 0) + 6 from by omega]
    rw [h_l] at h1
    exact h1
  | succ d ih =>
    have hp_m := pow2_pos m
    have hp_md := pow2_pos (m + d + 1)
    have h_md_ge : 2 ^ m ≤ 2 ^ (m + d) := pow2_mono (by omega)
    have h_pow_md1 : 2 ^ (m + d + 1) = 2 * 2 ^ (m + d) := by rw [Nat.pow_succ]; omega
    have h_pow_step : 2 ^ (m + (d + 1) + 1) = 2 * 2 ^ (m + d + 1) := by
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 from by omega, Nat.pow_succ]; omega
    have h_pow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have h_in : ([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end)) =
        [0, 0, 0] +> rdataOn (List.replicate m false ++ [true]) ([0] +>
          (([0] : zF) ^ (4 * d) +> r_end)) := by
      rw [show 4 * m + 3 = 3 + 4 * m from by omega, zPar [0] 3 (4 * m),
          show 4 * (d + 1) = 3 + (1 + 4 * d) from by omega,
          zPar [0] 3 (1 + 4 * d), zPar [0] 1 (4 * d),
          rdataOn_append, ← zeros_4k_rdataOn]
      rfl
    rw [h_in]
    have hz_rem : 2 ^ m - 1 ≤ rem (List.replicate m false ++ [true]) := by
      rw [rem_append, List.length_replicate, rem_replicate_false]; simp [rem]
    have h1 := steps_inc_on (2 ^ m - 1) b v (List.replicate m false ++ [true])
      ([0] +> (([0] : zF) ^ (4 * d) +> r_end)) (by omega) hz_rem
    have h_iter_z : iterInc (2 ^ m - 1) (List.replicate m false ++ [true])
      = List.replicate (m + 1) true := by
      apply eq_of_rem_eq_of_length_eq
      · rw [length_iterInc _ _ hz_rem, List.length_append, List.length_replicate,
          List.length_replicate];
        rfl
      · rw [rem_iterInc _ _ hz_rem, rem_append, List.length_replicate, rem_replicate_false,
          rem_replicate_true]
        simp [rem]
    rw [h_iter_z, rdataOn_replicate_true] at h1
    have h_r1 : [0, 0, 0] +> ([0] +> (([0] : zF) ^ (4 * d) +> r_end)) =
        [0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> r_end) := rfl
    rw [h_r1, Conf] at h1
    have h2 := sweep_A_0001 (m + 1) ([1, 1] +> data (false :: b :: iterInc (2 ^ m - 1) v))
      ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> r_end))
    have h_l2 : ([1] ^ (4 * (m + 1)) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ m - 1) v))) =
        ([1] : zF) ^ (4 * m + 6) +> data (false :: b :: iterInc (2 ^ m - 1) v) := by
      rw [ones_add2, show 4 * (m + 1) + 2 = 4 * m + 6 from by omega]
    rw [h_l2] at h2
    have h3 := tr_A_0000 (([1] : zF) ^ (4 * m + 6) +> data (false :: b :: iterInc (2 ^ m - 1) v))
      (([0] : zF) ^ (4 * d) +> r_end)
    have h4 := sweep_D (4 * m + 6) (data (false :: b :: iterInc (2 ^ m - 1) v))
      ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end))
    have h_r4 : ([0] : zF) ^ (4 * m + 6) +> ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end)) =
        [0, 0, 0, 0] +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) := by
      have h_3 : [0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end) =
          ([0] : zF) ^ 3 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)) := rfl
      rw [h_3, ← zPar [0] (4 * m + 6) 3, show 4 * m + 6 + 3 = 4 + (4 * m + 5) from by omega,
          zPar [0] 4 (4 * m + 5)]
      rfl
    rw [h_r4] at h4
    have h_rv := rem_iterInc (2 ^ m - 1) v (by omega)
    have h5 := cInc_wrap b (iterInc (2 ^ m - 1) v)
      (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) (by omega)
    have h_inc_v : incB (iterInc (2 ^ m - 1) v) = iterInc (2 ^ m) v := by
      have hm_eq : 2 ^ m = (2 ^ m - 1).succ := by omega
      rw [hm_eq]; rfl
    have h_r5 : [0, 0] +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) =
        ([0] : zF) ^ (4 * (m + 1) + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)) := by
      have h_2 : [0, 0] +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) =
          ([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^
            (4 * d) +> r_end))) := rfl
      rw [h_2, ← zPar [0] 2 (4 * m + 5), show 2 + (4 * m + 5) = 4 * (m + 1) + 3 from by omega]
    rw [h_inc_v, h_r5] at h5
    have h_rv2 := rem_iterInc (2 ^ m) v (by omega)
    have h6 := ih (m + 1) (iterInc (2 ^ m) v) (by
      rw [show m + 1 + d + 1 = m + (d + 1) + 1 from by omega]; omega)
    rw [← iterInc_add,
        show 2 ^ (m + 1 + d + 1) - 2 ^ (m + 1) - 1 + 2 ^ m = 2 ^ (m + (d + 1)
          + 1) - 2 ^ m - 1 from by
          rw [show m + 1 + d + 1 = m + (d + 1) + 1 from by omega]; omega,
        show m + 1 + d = m + (d + 1) from by omega] at h6
    exact zSpp h1 (zSpp h2 (zPt (z02 h3 h4) (zPt h5 h6)))

private theorem p2_to_QB (l : zB) (s : List Bool) :
    (([1, 1] +> l) {{Q_A}}> ([0, 0, 1, 0, 0, 0] +> rdata s)) [target_tm]⊢⁺
    (([1, 1] +> l) <{{Q_B}} ([0, 1, 1, 0, 0, 0] +> rdata (incB s))) := by
  have hs0 : rdata s = rdata (s ++ [false]) := (rdata_append_replicate_false s 1).symm
  have hrem : 0 < rem (s ++ [false]) := by
    rw [rem_append]; simp only [rem]; have := pow2_pos s.length; omega
  rcases exists_split_first_false hrem with ⟨m, st, h_eq, h_inc⟩
  rw [hs0, ← rdata_incB_append_false, h_inc, h_eq]
  rcases m with _ | m'
  · simp only [List.replicate, List.nil_append, rdata, rdataOn_cons, rblock, rd0, rd1]
    execN 21
  · have h_in : [0, 0, 1, 0, 0, 0] +> rdata (List.replicate (m' + 1) true ++ false :: st) =
        [0, 0, 1, 0, 0, 0, 1] +> ([0, 0, 0, 1] ^ m' +> ([0, 0, 0,
          0] +> ([0, 0, 0] +> rdata st))) := by
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd1]
      change [0, 0, 1, 0, 0, 0, 1] +> ([0, 0, 0] +> rdataOn (List.replicate m' true ++ false
        :: st) default) = _
      rw [rdataOn_append, rdataOn_replicate_true]; rfl
    rw [h_in]
    have h1 : (([1, 1] +> l) {{Q_A}}> ([0, 0, 1, 0, 0, 0, 1] +> ([0, 0, 0,
      1] ^ m' +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))))) [target_tm]⊢⁺
        ((([1] : zF) ^ 5 +> ([0, 1, 1, 1] +> l)) {{Q_A}}> ([0, 0, 0,
          1] ^ m' +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st)))) := by execN 9
    have h2 := sweep_A_0001 m' (([1] : zF) ^ 5 +> ([0, 1, 1, 1] +> l))
      ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata st))
    have h_l : (([1] : zF) ^ (4 * m') +> (([1] : zF) ^ 5 +> ([0, 1, 1, 1] +> l))) =
        ([1] : zF) ^ (4 * m' + 5) +> ([0, 1, 1, 1] +> l) := by rw [← zPar [1] (4 * m') 5]
    rw [h_l] at h2
    have h3 := tr_A_0000 (([1] : zF) ^ (4 * m' + 5) +> ([0, 1, 1, 1] +> l)) ([0, 0, 0] +> rdata st)
    have h4 := sweep_D (4 * m' + 5) ([0, 1, 1, 1] +> l) ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata st))
    have h_r : ([0] : zF) ^ (4 * m' + 5) +> ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata st)) =
        [0, 0, 0, 0] +> rdata (List.replicate (m' + 1) false ++ true :: st) := by
      have h_3 : [0, 0, 0, 1] +> ([0, 0, 0] +> rdata st) = ([0] : zF) ^ 3 +>
        ([1, 0, 0, 0] +> rdata st) := rfl
      rw [h_3, ← zPar [0] (4 * m' + 5) 3, show 4 * m' + 5 + 3 = 4 + 4 * (m' + 1) from by omega,
          zPar [0] 4 (4 * (m' + 1)), zeros_4k_rdataOn]
      simp only [rdata, rdataOn_append, rdataOn_cons, rblock, rd1]; rfl
    rw [h_r] at h4
    have h5 : (([0, 1, 1, 1] +> l) <{{Q_D}} ([0, 0, 0, 0] +> rdata
      (List.replicate (m' + 1) false ++ true :: st))) [target_tm]⊢⁺
        (([1, 1] +> l) <{{Q_B}} ([0, 1, 1, 0, 0, 0] +> rdata (List.replicate (m' + 1) false ++ true
          :: st))) := by execN 8
    exact zPt h1 (zSpp h2 (zPt (z02 h3 h4) h5))


private def trimR : List Bool → List Bool
  | [] => []
  | b :: u =>
    match trimR u with
    | [] => if b then [true] else []
    | c :: v => b :: c :: v

private theorem rdata_trimR (u : List Bool) : rdata (trimR u) = rdata u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [trimR]
    rcases h : trimR u with _ | ⟨c, v⟩
    · rw [h] at ih
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, rdata, rdataOn_cons, rblock]
        rw [show rdataOn u default = rdata u from rfl, ← ih, rdata, rdataOn_nil, rd0_default]
      · simp only [↓reduceIte, rdata, rdataOn_cons, rdataOn_nil]
        rw [show rdataOn u default = rdata u from rfl, ← ih]; rfl
    · simp only [rdata, rdataOn_cons]
      rw [show rdataOn u default = rdata u from rfl, ← ih, h]; rfl

private theorem trimR_length_le (u : List Bool) : (trimR u).length ≤ u.length := by
  induction u with
  | nil => simp [trimR]
  | cons b u ih =>
    simp only [trimR]
    rcases h : trimR u with _ | ⟨c, v⟩
    · cases b <;> simp
    · rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega

private theorem noTrailZero_trimR (u : List Bool) : NoTrailZero (trimR u) := by
  induction u with
  | nil => trivial
  | cons b u ih =>
    simp only [trimR]
    rcases h : trimR u with _ | ⟨c, v⟩
    · cases b <;> trivial
    · rw [h] at ih; exact ih

private theorem trimR_true_cons (u : List Bool) : trimR (true :: u) = true :: trimR u := by
  simp only [trimR]
  rcases trimR u with _ | ⟨c, v⟩ <;> rfl

private theorem trimR_false_cons_of_ne_nil (u : List Bool) (hne : trimR u ≠ []) :
    trimR (false :: u) = false :: trimR u := by
  simp only [trimR]
  rcases h : trimR u with _ | ⟨c, v⟩
  · contradiction
  · rfl

private theorem trimR_rep_false_true_cons (k : Nat) (u : List Bool) :
    trimR (List.replicate k false ++ true :: u) = List.replicate k false ++ true :: trimR u := by
  induction k with
  | zero => simp only [List.replicate, List.nil_append]; exact trimR_true_cons u
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [trimR_false_cons_of_ne_nil _ (by rw [ih]; cases k <;> simp), ih]

private theorem data_replicate_true (n : Nat) :
    data (List.replicate n true) = ([1] : zF) ^ (3 * n + 1) +> default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, data_cons, bit]
    rw [ih, show 3 * (n + 1) + 1 = 3 + (3 * n + 1) from by omega, zPar [1] 3 (3 * n + 1)]
    rfl

private theorem rep_false_append_false (n : Nat) :
    List.replicate n false ++ [false] = List.replicate (n + 1) false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem drain_core (n : Nat) (tail_b : zB) :
    ((data (List.replicate n true)) <{{Q_B}} ([0, 1, 1] +> tail_b)) [target_tm]⊢⁺
    ((data (List.replicate (n + 1) false)) {{Q_E}}> ([1] +> tail_b)) := by
  rw [data_replicate_true n]
  have h1 := sweep_B (3 * n + 1) default ([1, 1] +> tail_b)
  change ((([1] : zF) ^ (3 * n + 1) +> default) <{{Q_B}} ([0, 1, 1] +> tail_b)) [target_tm]⊢*
    (default <{{Q_B}} ([0] +> (([1] : zF) ^ (3 * n + 1) +> ([1, 1] +> tail_b)))) at h1
  have h_r : ([1] : zF) ^ (3 * n + 1) +> ([1, 1] +> tail_b) =
      [1, 1] +> (([1, 1, 1] : zF) ^ n +> ([1] +> tail_b)) := by
    have h_2 : [1, 1] +> tail_b = ([1] : zF) ^ 2 +> tail_b := rfl
    rw [h_2, ← zPar [1] (3 * n + 1) 2,
        show 3 * n + 1 + 2 = 2 + (3 * n + 1) from by omega,
        zPar [1] 2 (3 * n + 1), zPar [1] (3 * n) 1, ones_3Q]
    rfl
  rw [h_r] at h1
  have h2 : (default <{{Q_B}} ([0, 1, 1] +> (([1, 1, 1] : zF) ^ n +> ([1] +> tail_b))))
    [target_tm]⊢⁺
      ((data [false]) {{Q_E}}> (([1, 1, 1] : zF) ^ n +> ([1] +> tail_b))) := by
    have hd : (default : zB) = [0] +> default := by simp only [append_cons, append_nil, z00]
    conv => lhs; rw [hd]
    execN 6
  have h3 := sweep_E n (data [false]) ([1] +> tail_b)
  rw [data_replicate_false_append, rep_false_append_false] at h3
  exact zSpp h1 (z02 h2 h3)

private theorem drain_1n_false (n : Nat) (r : zB) :
    ((data (false :: false :: List.replicate n true)) <{{Q_D}} ([0, 0, 0, 0] +> r)) [target_tm]⊢⁺
    Conf (List.replicate (n + 2) false) ([1, 0, 0] +> r) := by
  have h1 : ((data (false :: false :: List.replicate n true)) <{{Q_D}} ([0, 0, 0, 0] +> r))
    [target_tm]⊢⁺
      ((data (List.replicate n true)) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1, 1, 1, 0, 0] +> r))) := by
        execN 40
  have h2 := drain_core n ([1, 1, 1, 1, 1, 0, 0] +> r)
  have h3 := tr_E_step (data (List.replicate (n + 1) false)) ([1, 1, 1, 0, 0] +> r)
  have hd : [0, 1, 1] +> data (List.replicate (n + 1) false) = data
    (false :: List.replicate (n + 1) false) := rfl
  rw [hd] at h3
  have h4 := e_end_rem2 (List.replicate (n + 1) false) ([1, 0, 0] +> r)
  exact zPt h1 (zPt h2 (zPt h3 h4))

private theorem drain_1n_true (n : Nat) (r : zB) :
    ((data (false :: true :: List.replicate n true)) <{{Q_D}} ([0, 0, 0, 0] +> r)) [target_tm]⊢⁺
    Conf (List.replicate (n + 2) false) ([0, 0, 0] +> r) := by
  have h1 : ((data (false :: true :: List.replicate n true)) <{{Q_D}} ([0, 0, 0, 0] +> r))
    [target_tm]⊢⁺
      ((data (List.replicate n true)) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1, 1, 0, 0, 0] +> r))) := by
        execN 20
  have h2 := drain_core n ([1, 1, 1, 1, 0, 0, 0] +> r)
  have h3 := tr_E_step (data (List.replicate (n + 1) false)) ([1, 1, 0, 0, 0] +> r)
  have hd : [0, 1, 1] +> data (List.replicate (n + 1) false) = data
    (false :: List.replicate (n + 1) false) := rfl
  rw [hd] at h3
  have h4 := e_end_rem2 (List.replicate (n + 1) false) ([0, 0, 0] +> r)
  exact zPt h1 (zPt h2 (zPt h3 h4))

private theorem rem_rep_false_true_false_cons (d : Nat) (v : List Bool) :
    2 ^ d * (4 * rem v + 2) + (2 ^ d - 1) = rem (List.replicate d false
      ++ (true :: false :: v)) := by
  rw [rem_append, List.length_replicate, rem_replicate_false]
  simp only [rem]
  rw [show 2 * (2 * rem v + 1) = 4 * rem v + 2 from by omega]


private theorem cycle2_shared (n : Nat) (r_end : zB) (hn : 2 ≤ n) :
    (Conf (List.replicate (n + 2) false) ([1] +> (([0] : zF) ^ (4 * n + 2) +> r_end))) [target_tm]⊢⁺
    ((([1] : zF) ^ (4 * n + 2) +> data (false :: true :: (List.replicate n false ++ [true])))
      {{Q_A}}> r_end) := by
  set d := n - 2
  have hn_eq : n = d + 2 := by omega
  rw [hn_eq]
  have hp_d : 1 ≤ 2 ^ d := pow2_pos d
  have hp_d2 : 4 ≤ 2 ^ (d + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have h_r0 : [1] +> (([0] : zF) ^ (4 * (d + 2) + 2) +> r_end) =
      [1, 0, 0, 0] +> (([0] : zF) ^ (4 * d + 7) +> r_end) := by
    rw [show 4 * (d + 2) + 2 = 3 + (4 * d + 7) from by omega, zPar [0] 3 (4 * d + 7)]; rfl
  rw [h_r0]
  have h_l0 : List.replicate (d + 2 + 2) false = false :: false :: List.replicate (d + 2) false :=
    rfl
  rw [h_l0]
  have h1 := tr_1000_to_D (data (false :: false :: List.replicate (d + 2) false))
    (([0] : zF) ^ (4 * d + 7) +> r_end)
  have h_ru0 : rem (List.replicate (d + 2) false) = 2 ^ (d + 2) - 1 := rem_replicate_false (d + 2)
  have h2 := cInc_wrap false (List.replicate (d + 2) false) ([1, 0] +>
    (([0] : zF) ^ (4 * d + 7) +> r_end)) (by omega)
  have h_inc0 : incB (List.replicate (d + 2) false) = true :: List.replicate (d + 1) false := rfl
  have h_r2 : [0, 0] +> ([1, 0] +> (([0] : zF) ^ (4 * d + 7) +> r_end)) =
      [0, 0, 1, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end) := by
    rw [show 4 * d + 7 = 3 + 4 * (d + 1) from by omega, zPar [0] 3 (4 * (d + 1))]; rfl
  rw [h_inc0, h_r2] at h2
  have h3 : (Conf (false :: false :: (true :: List.replicate (d + 1) false))
    ([0, 0, 1, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end))) [target_tm]⊢⁺
      Conf (false :: true :: (false :: true :: List.replicate (d + 1) false))
        ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end)) := by
    execN 35
  set u_cur := false :: true :: List.replicate (d + 1) false
  have hu_cur_rem : rem u_cur = 2 ^ (d + 3) - 3 := by
    change rem (false :: true :: List.replicate (d + 1) false) = 2 ^ (d + 3) - 3
    simp only [rem, rem_replicate_false, Nat.pow_succ]
    omega
  have h_m1 : (Conf (false :: true :: u_cur) ([0, 0, 0, 1] +> (([0] : zF) ^
    (4 * (d + 1)) +> r_end))) [target_tm]⊢⁺
      (([1, 1, 1, 1, 1, 1] +> data (false :: true :: u_cur)) {{Q_A}}>
        ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> r_end))) := by
    rw [show 4 * (d + 1) = 4 + 4 * d from by omega, zPar [0] 4 (4 * d)]
    exact tr_A_0001 ([1, 1] +> data (false :: true :: u_cur)) ([0, 0, 0,
      0] +> (([0] : zF) ^ (4 * d) +> r_end))
  have h_m2 := tr_A_0000 (([1] : zF) ^ 6 +> data (false :: true :: u_cur))
    (([0] : zF) ^ (4 * d) +> r_end)
  have h_m3 := sweep_D 6 (data (false :: true :: u_cur)) ([0, 0, 0,
    1] +> (([0] : zF) ^ (4 * d) +> r_end))
  have h_mr3 : ([0] : zF) ^ 6 +> ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end)) =
      [0, 0, 0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) := rfl
  rw [h_mr3] at h_m3
  have h_pow_d3 : 2 ^ (d + 3) = 2 * 2 ^ (d + 2) := by rw [Nat.pow_succ]; omega
  have h_m4 := cInc_wrap true u_cur (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) (by
    omega)
  have h_mr4 : [0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) =
      ([0] : zF) ^ (4 * 1 + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)) := rfl
  rw [h_mr4] at h_m4
  have h_ru_cur1 := rem_incB u_cur (by omega)
  have h_m5 := loop_4m3 d 1 true (incB u_cur) r_end (by
    rw [show 1 + d + 1 = d + 2 from by omega]; simp only [Nat.pow_one]; omega)
  have h_exp : iterInc (2 ^ (1 + d + 1) - 2 ^ 1 - 1) (incB u_cur) = List.replicate (d + 2) false
    ++ [true] := by
    have hm_eq : (2 ^ (1 + d + 1) - 2 ^ 1 - 1) + 1 = 2 ^ (d + 2) - 2 := by
      rw [show 1 + d + 1 = d + 2 from by omega]; simp only [Nat.pow_one]; omega
    have h_it : iterInc (2 ^ (1 + d + 1) - 2 ^ 1 - 1) (incB u_cur)
      = iterInc (2 ^ (d + 2) - 2) u_cur := by
      rw [← hm_eq, iterInc_add]; rfl
    rw [h_it]
    apply eq_of_rem_eq_of_length_eq
    · rw [length_iterInc _ u_cur (by omega), List.length_append, List.length_replicate]
      simp only [u_cur, List.length_cons, List.length_replicate, List.length_nil]
    · rw [rem_iterInc _ u_cur (by omega), rem_append, List.length_replicate, rem_replicate_false]
      simp only [rem, hu_cur_rem]; omega
  rw [h_exp, show 4 * (1 + d) + 6 = 4 * (d + 2) + 2 from by omega] at h_m5
  exact zPt h1 (zPt h2 (zPt h3 (zPt h_m1 (zPt (z02 h_m2 h_m3) (zPt h_m4 h_m5)))))


private theorem cycle1_drain (n : Nat) (r_after : zB) (hn : 2 ≤ n) :
    (Conf (List.replicate (n + 2) false) (([0] : zF) ^ (4 * n) +> ([1, 0, 0, 0] +> r_after)))
      [target_tm]⊢⁺
    Conf (List.replicate (n + 2) false) ([1] +> (([0] : zF) ^ (4 * n + 2) +>
      ([1, 0] +> r_after))) := by
  have hp := pow2_pos n
  have h_4n : 4 * n = 4 * (n - 1) + 4 := by omega
  have h_l0 : List.replicate (n + 2) false = false :: false :: List.replicate n false := rfl
  have h_rem : 2 ^ ((n - 1) + 1) - 1 ≤ rem (List.replicate n false) := by
    rw [rem_replicate_false, show (n - 1) + 1 = n from by omega]
  have h1 := count_4plus4k (n - 1) false (List.replicate n false) ([1, 0, 0, 0] +> r_after) h_rem
  have h_it : iterInc (2 ^ ((n - 1) + 1) - 1) (List.replicate n false) = List.replicate n true := by
    rw [show (n - 1) + 1 = n from by omega]
    have h := iterInc_rem_eq (List.replicate n false)
    rw [rem_replicate_false, List.length_replicate] at h; exact h
  have h_l1 : ([1] ^ (4 * (n - 1) + 4) +> ([1, 1] +> data (false :: false
    :: List.replicate n true))) =
      [1, 1] +> (([1] : zF) ^ (4 * n) +> data (false :: false :: List.replicate n true)) := by
    rw [ones_add2, ones_split2, show 4 * (n - 1) + 4 = 4 * n from by omega]
  rw [h_it, h_l1, ← h_4n, ← h_l0] at h1
  have h2 := tr_1000_to_D (([1] : zF) ^ (4 * n) +> data (false :: false :: List.replicate n true))
    r_after
  have h3 := sweep_D (4 * n) (data (false :: false :: List.replicate n true))
    ([0, 0, 0, 0, 1, 0] +> r_after)
  have h_r3 : ([0] : zF) ^ (4 * n) +> ([0, 0, 0, 0, 1, 0] +> r_after) =
      [0, 0, 0, 0] +> (([0] : zF) ^ (4 * n) +> ([1, 0] +> r_after)) := by
    have h_4 : [0, 0, 0, 0, 1, 0] +> r_after = ([0] : zF) ^ 4 +> ([1, 0] +> r_after) := rfl
    rw [h_4, ← zPar [0] (4 * n) 4, show 4 * n + 4 = 4 + 4 * n from by
      omega, zPar [0] 4 (4 * n)]; rfl
  rw [h_r3] at h3
  have h4 := drain_1n_false n (([0] : zF) ^ (4 * n) +> ([1, 0] +> r_after))
  have h_r4 : [1, 0, 0] +> (([0] : zF) ^ (4 * n) +> ([1, 0] +> r_after)) =
      [1] +> (([0] : zF) ^ (4 * n + 2) +> ([1, 0] +> r_after)) := by
    have h_2 : [1, 0, 0] +> (([0] : zF) ^ (4 * n) +> ([1, 0] +> r_after)) =
        [1] +> (([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * n) +> ([1, 0] +> r_after))) := rfl
    rw [h_2, ← zPar [0] 2 (4 * n), show 2 + 4 * n = 4 * n + 2 from by omega]
  rw [h_r4] at h4
  exact zPt h1 (zPt (z02 h2 h3) h4)

private theorem c2_tail (n : Nat) (r_tail : zB) (hn : 2 ≤ n) :
    ((data (false :: true :: (List.replicate n false ++ [true]))) <{{Q_D}}
      (([0] : zF) ^ (4 * n + 4) +> r_tail)) [target_tm]⊢⁺
    Conf (List.replicate (n + 3) false) ([0, 0, 0, 0] +> ([1, 0, 0,
      0] +> rdataOn (List.replicate (n - 2) true) ([1, 0, 0] +> r_tail))) := by
  have hp_n1 : 2 ≤ 2 ^ (n - 1) := pow2_mono (show 1 ≤ n - 1 from by omega)
  have h_pow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [Nat.mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  have h_r0 : ([0] : zF) ^ (4 * n + 4) +> r_tail = [0, 0, 0, 0] +>
    (([0] : zF) ^ (4 * n) +> r_tail) := by
    rw [show 4 * n + 4 = 4 + 4 * n from by omega, zPar [0] 4 (4 * n)]; rfl
  rw [h_r0]
  have h_rem0 : rem (List.replicate n false ++ [true]) = 2 ^ n - 1 := by
    rw [rem_append, List.length_replicate, rem_replicate_false]; simp [rem]
  have h1 := cInc_wrap true (List.replicate n false ++ [true]) (([0] : zF) ^ (4 * n) +> r_tail) (by
    omega)
  have h_inc0 : incB (List.replicate n false ++ [true]) = true :: (List.replicate (n - 1) false
    ++ [true]) := by
    rw [show n = (n - 1).succ from by omega]; rfl
  have h_r1 : [0, 0] +> (([0] : zF) ^ (4 * n) +> r_tail) =
      ([0] : zF) ^ (4 * (n - 1) + 4) +> ([0, 0] +> r_tail) := by
    have h_2 : [0, 0] +> (([0] : zF) ^ (4 * n) +> r_tail) = ([0] : zF) ^ 2 +>
      (([0] : zF) ^ (4 * n) +> r_tail) := rfl
    rw [h_2, ← zPar [0] 2 (4 * n), show 2 + 4 * n = (4 * (n - 1) + 4) + 2 from by
      omega, zPar [0] (4 * (n - 1) + 4) 2]; rfl
  rw [h_inc0, h_r1] at h1
  set u1 := true :: (List.replicate (n - 1) false ++ [true])
  have hu1_rem : rem u1 = 2 ^ n - 2 := by
    simp only [u1, rem, rem_append, List.length_replicate, rem_replicate_false]; omega
  have h2 := half_inc_on (n - 1) true u1 ([0, 0] +> r_tail) (by omega)
  set u_half := iterInc (2 ^ (n - 1)) u1
  have hu_half_rem : rem u_half = 2 ^ (n - 1) - 2 := by
    rw [rem_iterInc _ u1 (by omega)]; omega
  have hu_half_len : u_half.length = n + 1 := by
    rw [length_iterInc _ u1 (by omega)]
    simp only [u1, List.length_cons, List.length_append, List.length_replicate, List.length_nil];
    omega
  have hz_rem : 2 ^ (n - 1) - 2 ≤ rem (List.replicate (n - 1) false) := by
    rw [rem_replicate_false]; omega
  have h3 := steps_inc_on (2 ^ (n - 1) - 2) true u_half (List.replicate (n - 1) false)
    ([1, 0, 0] +> r_tail) (by omega) hz_rem
  have h_it_u : iterInc (2 ^ (n - 1) - 2) u_half = List.replicate (n + 1) true := by
    rw [← hu_half_rem, ← hu_half_len]; exact iterInc_rem_eq u_half
  have h_it_z : iterInc (2 ^ (n - 1) - 2) (List.replicate (n - 1) false) = false
    :: List.replicate (n - 2) true := by
    apply eq_of_rem_eq_of_length_eq
    · rw [length_iterInc _ _ hz_rem, List.length_replicate, List.length_cons,
        List.length_replicate];
      omega
    · rw [rem_iterInc _ _ hz_rem, rem_replicate_false, rem, rem_replicate_true]; omega
  rw [h_it_u, h_it_z] at h3
  have h_r3 : [0, 0, 0] +> rdataOn (false :: List.replicate (n - 2) true) ([1, 0, 0] +> r_tail) =
      [0, 0, 0, 0] +> ([0, 0, 0] +> rdataOn (List.replicate (n - 2) true) ([1, 0, 0] +> r_tail)) :=
        rfl
  rw [h_r3, Conf] at h3
  have h4 := tr_A_0000 ([1, 1] +> data (false :: true :: List.replicate (n + 1) true))
    ([0, 0, 0] +> rdataOn (List.replicate (n - 2) true) ([1, 0, 0] +> r_tail))
  have h5 := sweep_D 2 (data (false :: true :: List.replicate (n + 1) true))
    ([0, 0, 0, 1, 0, 0, 0] +> rdataOn (List.replicate (n - 2) true) ([1, 0, 0] +> r_tail))
  have h_r5 : ([0] : zF) ^ 2 +> ([0, 0, 0, 1, 0, 0, 0] +> rdataOn (List.replicate (n - 2) true)
    ([1, 0, 0] +> r_tail)) =
      [0, 0, 0, 0] +> ([0, 1, 0, 0, 0] +> rdataOn (List.replicate (n - 2) true)
        ([1, 0, 0] +> r_tail)) := rfl
  rw [h_r5] at h5
  have h6 := drain_1n_true (n + 1) ([0, 1, 0, 0, 0] +> rdataOn (List.replicate (n - 2) true)
    ([1, 0, 0] +> r_tail))
  exact zPt h1 (zPt h2 (zSpp h3 (zPt (z02 h4 h5) h6)))

private theorem chkPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (m : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : zB)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r) := by
      simp only [Conf, data, lblock, bit, List.replicate, List.cons_append, List.nil_append,
        append_cons, append_nil])
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r) := by
      simp only [Conf, data, lblock, bit, List.replicate, List.cons_append, List.nil_append,
        append_cons, append_nil])
    (hc : checkHeadRight false false target_tm (m + 1) q ls rs q' ls' rs' = true := by rfl) :
    c₁ [target_tm]⊢⁺ c₂ :=
  h₁ ▸ h₂ ▸ ⟨m + 1, Nat.succ_pos m,
    checkHeadRight_sound (bL := false) (bR := false) (m + 1) q ls rs q' ls' rs' l r
      (fun h => nomatch h) (fun h => nomatch h) hc⟩

private theorem chkPlusLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (m : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default) := by
      simp only [segEvalCfg, Conf, data, lblock, bit, modePfx, rdata, rdataOn, rblock, rd0, rd1,
        List.replicate, List.cons_append, List.nil_append, append_cons, append_nil, z00])
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default) := by
      simp only [segEvalCfg, Conf, data, lblock, bit, modePfx, rdata, rdataOn, rblock, rd0, rd1,
        List.replicate, List.cons_append, List.nil_append, append_cons, append_nil, z00])
    (hc : checkHeadRight true true target_tm (m + 1) q ls rs q' ls' rs' = true := by rfl) :
    c₁ [target_tm]⊢⁺ c₂ :=
  h₁ ▸ h₂ ▸ ⟨m + 1, Nat.succ_pos m,
    checkHeadRight_sound (bL := true) (bR := true) (m + 1) q ls rs q' ls' rs' default default
      (fun _ => rfl) (fun _ => rfl) hc⟩

set_option maxRecDepth 8192 in
private theorem shared_370 (w_tail : List Bool) (r_16 : zB) :
    (Conf (List.replicate 7 false ++ w_tail) ([0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
      0] +> r_16)) [target_tm]⊢⁺
    Conf ([false, true, true, false, true, false, true, true, false, false, false] ++ w_tail)
      ([0, 0, 1, 0] +> r_16) :=
  chkPlus 369 0 0
    [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1]
    [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1,
      0, 1, 1]
    [0, 0, 1, 0] (data w_tail) r_16

private theorem shared_56_to_426 (w_tail : List Bool) (r_21 : zB) :
    (Conf ([false, true, true, false, true, false, true, true, false, false, false] ++ w_tail)
      ([0, 0, 1, 0, 1, 0, 0, 0, 1] +> r_21)) [target_tm]⊢⁺
    Conf ([false, false, true, true, true, false, true, false, true, true, false, false, false]
      ++ w_tail) ([1, 0, 1] +> r_21) :=
  chkPlus 55 0 0
    [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1,
      0, 1, 1]
    [0, 0, 1, 0, 1, 0, 0, 0, 1]
    [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1,
      0, 1, 1, 0, 1, 1, 0, 1, 1]
    [1, 0, 1] (data w_tail) r_21


/-! ## Word-Run Stack System (`WordMode`, `TokL`, `TokR`, `specL`, `specR`) -/

private inductive WordMode where
  | mA
  | mB
  | mE
  deriving DecidableEq

private inductive TokL where
  | LF
  | L3
  deriving DecidableEq

private inductive TokR where
  | R0
  | R10
  | R3
  | R1100
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .LF => [0, 1, 1]
    | .L3 => [1, 1, 1]
  stride
    | .LF => 1
    | .L3 => 1
  offset := fun _ => 1
  base := [1]
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0]
    | .R10 => [1, 0]
    | .R3 => [1, 1, 1]
    | .R1100 => [1, 1, 0, 0]
  stride
    | .R3 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private abbrev eL (L : List (TokL × ℕ)) : zB := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : zB := encHalf specR Fin.elim0 R

private def qMode : WordMode → Fin 6
  | .mA => 0
  | .mB => 1
  | .mE => 4

private def vL : WordMode → HalfTapeView (Fin 2)
  | .mA => .id [1, 1]
  | .mB => .id []
  | .mE => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .mA => .id []
  | .mB => .id [0, 1, 1]
  | .mE => .id []

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mB => (applyView (vL .mB) (encHalf specL s.regsL s.L)) <{{qMode .mB}}
      (applyView (vR .mB) (encHalf specR s.regsR s.R))
  | m => (applyView (vL m) (encHalf specL s.regsL s.L)) {{qMode m}}>
      (applyView (vR m) (encHalf specR s.regsR s.R))

private theorem fin0_eq (f : Fin 0 → ℕ) : f = Fin.elim0 := by
  funext i; exact i.elim0

private def tokOfBool : Bool → TokL
  | false => .LF
  | true => .L3

private def boolOfTok : TokL → Bool
  | .LF => false
  | .L3 => true

private def encodeW : List Bool → List (TokL × ℕ)
  | [] => []
  | b :: w => pushRun (tokOfBool b) 0 (encodeW w)

private def decodeW : List (TokL × ℕ) → List Bool
  | [] => []
  | (t, d) :: rest => List.replicate (d + 1) (boolOfTok t) ++ decodeW rest

private def encRRdataNtz : List Bool → List (TokR × ℕ)
  | [] => []
  | [true] => [(.R10, 0)]
  | [false] => []
  | false :: b₂ :: rest =>
      (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdataNtz (b₂ :: rest)
  | true :: b₂ :: rest =>
      (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdataNtz (b₂ :: rest)

private def encRRdata (z : List Bool) : List (TokR × ℕ) :=
  encRRdataNtz (trimR z)

private def encodeRmA (m : SegMode) (z : List Bool) : List (TokR × ℕ) :=
  let rs := encRRdata z
  match m with
  | .modeP3 => if rs = [] then [] else (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: rs
  | .modeP0 => rs
  | .modeP1 => if rs = [] then [] else (.R0, 0) :: rs
  | .modeP2 => if rs = [] then [] else (.R0, 0) :: (.R0, 0) :: rs
  | .modeP10 => (.R10, 0) :: rs
  | .modeP100 => if rs = [] then [(.R10, 0)] else (.R10, 0) :: (.R0, 0) :: rs
  | .modeP0010 => (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rs
  | .modeP00010 => (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rs

private def decRdata : List (TokR × ℕ) → Option (List Bool)
  | [(.R10, 0)] => some [true]
  | (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: rest =>
      (decRdata rest).map (false :: ·)
  | (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: rest =>
      (decRdata rest).map (true :: ·)
  | _ => none

private def decodeRmA (R : List (TokR × ℕ)) : Option (SegMode × List Bool) :=
  if R = [] then some (.modeP3, [])
  else if R = [(.R10, 0)] then some (.modeP10, [])
  else if R = [(.R0, 0), (.R0, 0), (.R10, 0)] then some (.modeP0010, [])
  else if R = [(.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)] then some (.modeP3, [true])
  else
    let bl4 := (stackBitLen specR R) % 4
    match R with
    | [] => some (.modeP3, [])
    | (.R10, 0) :: rest =>
        if bl4 = 2 then (decRdata R).map (.modeP0, ·)
        else if bl4 = 0 then (decRdata rest).map (.modeP10, ·)
        else match rest with
          | (.R0, 0) :: rest2 =>
              if bl4 = 1 then (decRdata rest2).map (.modeP100, ·) else none
          | _ => none
    | _ =>
        match R with
        | (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rest3 =>
            if bl4 = 2 then (decRdata rest3).map (.modeP0010, ·)
            else if bl4 = 0 then (decRdata ((.R10, 0) :: rest3)).map (.modeP2, ·)
            else none
        | (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rest4 =>
            if bl4 = 3 then (decRdata rest4).map (.modeP00010, ·)
            else if bl4 = 1 then (decRdata ((.R10, 0) :: rest4)).map (.modeP3, ·)
            else none
        | _ =>
            if bl4 = 2 then (decRdata R).map (.modeP0, ·)
            else match R with
              | (.R0, 0) :: rest1 =>
                  if bl4 = 3 then (decRdata rest1).map (.modeP1, ·)
                  else match rest1 with
                    | (.R0, 0) :: rest2 =>
                        if bl4 = 0 then (decRdata rest2).map (.modeP2, ·)
                        else match rest2 with
                          | (.R0, 0) :: rest3 =>
                              if bl4 = 1 then (decRdata rest3).map (.modeP3, ·) else none
                          | _ => none
                    | _ => none
              | _ => none

private def rHalt : Nat → List (TokR × ℕ)
  | 0 => [(.R0, 0), (.R1100, 0)]
  | 1 => [(.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R1100, 0)]
  | _ => [(.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R1100, 0)]

private def preHaltL (n : Nat) : List (TokL × ℕ) :=
  let q3 := 4 * (n / 3)
  let baseL := encodeW (false :: true :: (List.replicate n false ++ [true]))
  if q3 = 0 then baseL else (.L3, q3 - 1) :: baseL

private def preHaltSys (n : Nat) : Sys :=
  mkSys .mA (preHaltL n) (rHalt (n % 3))

/-! ## Deterministic `nextSeg` and `ReachesRes` Bridge -/

private inductive NextSegRes where
  | seg (s : SegState)
  | preHalt (n : Nat)
  deriving DecidableEq

private def ValidNextSeg : NextSegRes → Prop
  | .seg s => ValidSeg s
  | .preHalt n => 2 ≤ n

private def evalNextSeg : NextSegRes → Cfg (Fin 2) (Fin 6)
  | .seg s => segEvalCfg s
  | .preHalt n => evalCfg (preHaltSys n)

private def ReachesRes (c : Cfg (Fin 2) (Fin 6)) (res : NextSegRes) : Prop :=
  (c [target_tm]⊢⁺ evalNextSeg res) ∧ ValidNextSeg res

private def splitNtz : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: s => some (0, s)
  | false :: z =>
      match splitNtz z with
      | none => none
      | some (k, s) => some (k + 1, s)

private theorem splitNtz_rep_false_true : ∀ (k : Nat) (s : List Bool),
    splitNtz (List.replicate k false ++ true :: s) = some (k, s)
  | 0, s => rfl
  | k + 1, s => by
      simp only [List.replicate_succ, List.cons_append, splitNtz, splitNtz_rep_false_true k s]

private def splitFirstFalse : List Bool → Nat × List Bool
  | [] => (0, [])
  | false :: s => (0, s)
  | true :: z =>
      let p := splitFirstFalse z
      (p.1 + 1, p.2)

private theorem splitFirstFalse_rep_true_false : ∀ (k : Nat) (s : List Bool),
    splitFirstFalse (List.replicate k true ++ false :: s) = (k, s)
  | 0, s => rfl
  | k + 1, s => by
      simp only [List.replicate_succ, List.cons_append, splitFirstFalse,
        splitFirstFalse_rep_true_false k s]

private def mod3Branch {α : Type*} (k : Nat) (b0 b1 b2 : α) : α :=
  match k % 3 with
  | 0 => b0
  | 1 => b1
  | _ => b2

private theorem mod3Branch_eq_0 {α : Type*} (k : Nat) (b0 b1 b2 : α) (h : k % 3 = 0) :
    mod3Branch k b0 b1 b2 = b0 := by
  simp only [mod3Branch, h]

private theorem mod3Branch_eq_1 {α : Type*} (k : Nat) (b0 b1 b2 : α) (h : k % 3 = 1) :
    mod3Branch k b0 b1 b2 = b1 := by
  simp only [mod3Branch, h]

private theorem mod3Branch_eq_2 {α : Type*} (k : Nat) (b0 b1 b2 : α) (h : k % 3 = 2) :
    mod3Branch k b0 b1 b2 = b2 := by
  simp only [mod3Branch, h]

private def p0PostCountNext (k' : Nat) (b0 : Bool) (v0 s : List Bool) : NextSegRes :=
  let q := k' / 3
  match s with
  | [] =>
      mod3Branch k'
        (.seg (.modeP0, false :: false :: (List.replicate (4 * q) false ++ (true :: b0 :: v0)),
          [true, true]))
        (.seg (.modeP0010, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)), []))
        (.seg (.modeP3, false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)),
          [true]))
  | false :: s' =>
      mod3Branch k'
        (.seg (.modeP0, false :: false :: (true :: false :: incB (List.replicate (4 * q) false
          ++ (true :: b0 :: v0))), incB s'))
        (.seg (.modeP0010, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)), s'))
        (.seg (.modeP00010, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: b0 :: v0)), s'))
  | true :: s' =>
      mod3Branch k'
        (.seg (.modeP0, false :: true :: (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0)),
          s'))
        (.seg (.modeP1, false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)),
          s'))
        (match s' with
          | [] =>
              .seg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: b0 :: v0)), [true])
          | c'' :: s'' =>
              .seg (.modeP10, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: b0 :: v0)), c'' :: s''))

private def postN1aNext : Nat → NextSegRes
  | 0 | 1 | 2 => .seg (.modeP0, [false, false, false, false, true, false, true, true, false], [])
  | 3 =>
      .seg (.modeP100, [false, true, false, false, true, false, true, true, false, false], [true])
  | 4 =>
      .seg (.modeP0, [false, true, false, true, true, true, false, true, false, true, true, false,
        false, false], [])
  | d' + 5 =>
      let wt := List.replicate (d' + 1) false
      let w_rest := [false, true, true, true, false, true, false, true, true, false, false, false]
        ++ wt
      let q := d' / 3
      mod3Branch d'
        (.seg (.modeP3, false :: false :: (List.replicate (4 * q) false ++ (true :: w_rest)),
          [true]))
        (.seg (.modeP0, false :: false :: (List.replicate (4 * q + 1) false ++ (true :: w_rest)),
          [true, true]))
        (.seg (.modeP0010, false :: true :: (List.replicate (4 * q + 3) false ++ (true :: w_rest)),
          []))

private def postN1bNext : Nat → NextSegRes
  | 0 | 1 | 2 => .seg (.modeP3, [false, true, false, false, true, false, true, true, false], [true])
  | 3 =>
      .seg (.modeP100, [false, true, false, false, true, false, true, true, false, false],
        [false, true])
  | 4 =>
      .seg (.modeP100, [false, false, true, false, false, false, false, true, true, false, true,
        true, false, false, false], [true])
  | 5 =>
      .seg (.modeP1, [false, true, false, false, true, false, true, false, false, true, true, false,
        true, true, false, false, false, false], [true])
  | e + 6 =>
      let wt := List.replicate (e + 2) false
      let v_in := [false, true, false, true, true, false, true, true, false, false, false] ++ wt
      let v_end := iterInc (2 ^ (1 + e + 1) - 2 ^ 1 - 1) v_in
      let q := e / 3
      mod3Branch e
        (.seg (.modeP2, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: false :: v_end)), [true]))
        (.seg (.modeP100, false :: false :: (List.replicate (4 * q + 4) false
          ++ (true :: false :: v_end)), [true]))
        (.seg (.modeP1, false :: true :: (List.replicate (4 * q + 6) false
          ++ (true :: false :: v_end)), [true]))

private def nextSegP3After (b : Bool) (n k1 : Nat) (zt : List Bool) : NextSegRes :=
  match b with
  | false =>
      let u1 := incB (List.replicate n false)
      match List.replicate k1 false ++ true :: zt with
      | false :: z_tail => .seg (.modeP00010, false :: true :: false :: u1, z_tail)
      | [true] => .seg (.modeP0, false :: false :: true :: false :: u1, [true])
      | true :: c' :: zt' => .seg (.modeP10, false :: false :: true :: false :: u1, c' :: zt')
      | [] => .seg (.modeP3, false :: false :: u1, [])
  | true =>
      if k1 + 2 ≤ n then
        if n = 2 ∧ k1 = 0 ∧ zt = [] then
          .seg (.modeP0010, [false, false, false, true, true, true], [true])
        else
          p0PostCountNext k1 false (iterInc (2 ^ (k1 + 2) - 1) (List.replicate n false)) zt
      else if k1 = n - 1 then
        match zt with
        | [] => postN1aNext n
        | _ :: _ => postN1bNext n
      else
        .preHalt n

private def nextSeg (m : SegMode) (b : Bool) (u z : List Bool) : NextSegRes :=
  match m with
  | .modeP10 =>
      match z with
      | [] => .seg (.modeP2, false :: b :: incB u, [true])
      | c :: zt => .seg (.modeP2, false :: b :: incB u, incB (c :: zt))
  | .modeP1 =>
      match z with
      | [] => .seg (.modeP3, false :: b :: incB u, [true])
      | false :: zt => .seg (.modeP00010, false :: b :: incB u, zt)
      | true :: zt => .seg (.modeP2, false :: true :: b :: u, zt)
  | .modeP0010 =>
      match z with
      | [] => .seg (.modeP3, false :: true :: b :: u, [true])
      | false :: zt => .seg (.modeP00010, false :: true :: b :: u, zt)
      | [true] => .seg (.modeP0, false :: false :: true :: b :: u, [true])
      | true :: c' :: zt' => .seg (.modeP10, false :: false :: true :: b :: u, c' :: zt')
  | .modeP2 =>
      match splitNtz z with
      | none => .seg (.modeP3, false :: b :: incB u, [true])
      | some (0, s) => .seg (.modeP3, false :: true :: b :: u, incB s)
      | some (k' + 1, s) =>
          let v := iterInc (2 ^ (k' + 1) - 1) u
          let q := k' / 3
          mod3Branch k'
            (.seg (.modeP0, false :: false :: (List.replicate (4 * q) false ++ (true :: b :: v)),
              true :: incB s))
            (.seg (.modeP2, false :: true :: (List.replicate (4 * q + 2) false ++ (true :: b :: v)),
              incB s))
            (.seg (.modeP3, false :: false :: (List.replicate (4 * q + 3) false
              ++ (true :: b :: v)), incB s))
  | .modeP00010 =>
      match splitNtz z with
      | none => .seg (.modeP3, false :: b :: incB u, [false, true])
      | some (0, []) => .seg (.modeP0, false :: false :: true :: b :: u, [true])
      | some (0, c' :: zt') => .seg (.modeP100, false :: false :: true :: b :: u, c' :: zt')
      | some (k' + 1, s) =>
          let v := iterInc (2 ^ (k' + 2) - 2) u
          let q := k' / 3
          mod3Branch k'
            (.seg (.modeP1, false :: true :: (List.replicate (4 * q + 2) false ++ (true :: b :: v)),
              s))
            (.seg (.modeP2, false :: false :: (List.replicate (4 * q + 3) false
              ++ (true :: b :: v)), s))
            (match s with
              | [] =>
                  .seg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                    ++ (true :: b :: v)), [true])
              | c'' :: s'' =>
                  .seg (.modeP100, false :: false :: (List.replicate (4 * q + 4) false
                    ++ (true :: b :: v)), c'' :: s''))
  | .modeP0 =>
      match splitNtz z with
      | none => .seg (.modeP3, false :: b :: incB u, [true])
      | some (0, s) => .seg (.modeP0010, false :: b :: incB u, s)
      | some (k' + 1, s) =>
          let v0 := iterInc (2 ^ (k' + 2) - 1) u
          p0PostCountNext k' b v0 s
  | .modeP100 =>
      match splitNtz z with
      | none => .seg (.modeP2, false :: b :: incB u, [true])
      | some (0, s) => .seg (.modeP0010, false :: true :: b :: incB u, s)
      | some (k' + 1, s) =>
          p0PostCountNext k' true (b :: iterInc (2 ^ (k' + 1)) u) s
  | .modeP3 =>
      let n := u.length
      let d := n - z.length
      let z_pad := z ++ List.replicate (d + 1) false
      let z1 := iterInc (rem u) z_pad
      let p := splitFirstFalse z1
      nextSegP3After b n p.1 (trimR p.2)

local macro "simp_res" : tactic =>
  `(tactic| (
      try dsimp only [nextSeg, nextSegP3After, p0PostCountNext, postN1aNext, postN1bNext, splitNtz];
      try rw [splitNtz_rep_false_true];
      first | done | (
        try dsimp only [nextSeg, nextSegP3After, p0PostCountNext, postN1aNext, postN1bNext];
        try (first
          | rw [mod3Branch_eq_0 _ _ _ _ (by omega)]
          | rw [mod3Branch_eq_1 _ _ _ _ (by omega)]
          | rw [mod3Branch_eq_2 _ _ _ _ (by omega)]);
        first | done | rfl)))

private theorem reachesRes_leaf {c rhs : Cfg (Fin 2) (Fin 6)} {res : NextSegRes} {s' : SegState}
    (hstep : c [target_tm]⊢⁺ rhs)
    (hv : ValidSeg s')
    (hres : res = .seg s' := by simp_res)
    (hrhs : rhs = segEvalCfg s' := by rfl) :
    ReachesRes c res := by
  rw [hres]; dsimp only [ReachesRes, evalNextSeg, ValidNextSeg]; rw [← hrhs]
  exact ⟨hstep, hv⟩

private theorem reachesRes_trans {c1 c2 : Cfg (Fin 2) (Fin 6)} {res : NextSegRes}
    (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ReachesRes c2 res) :
    ReachesRes c1 res :=
  ⟨zPt h1 h2.1, h2.2⟩

/-! ## Encoding / Decoding Lemmas & Pre-Halt Exit (`prehalt_from_n_plus_1`) -/

private theorem eL_encodeW : ∀ w : List Bool, eL (encodeW w) = data w
  | [] => rfl
  | b :: w => by
      dsimp only [encodeW, eL]
      rw [encHalf_pushRun specL (by cases b <;> rfl) (by cases b <;> rfl) Fin.elim0 0 (encodeW w),
        Nat.zero_add, pow_one_list]
      change specL.word (tokOfBool b) +> eL (encodeW w) = lblock b +> data w
      rw [eL_encodeW w]
      cases b <;> rfl

private theorem mrgL_encodeW : ∀ w : List Bool, MergedRunFrames specL (encodeW w)
  | [] => trivial
  | b :: w => mergedRunFrames_pushRun (by cases b <;> decide) 0 (mrgL_encodeW w)

private theorem eL_preHaltL (n : Nat) :
    eL (preHaltL n) =
      (([1, 1, 1] : zF) ^ (4 * (n / 3))) +> data (false :: true :: (List.replicate n false
        ++ [true])) := by
  dsimp only [preHaltL]
  split_ifs with hq
  · rw [hq, zPz, append_nil, eL_encodeW]
  · dsimp only [eL]
    rw [encHalf_cons, show specL.stride .L3 * (4 * (n / 3) - 1) + specL.offset .L3
      = 4 * (n / 3) from by
      change 1 * (4 * (n / 3) - 1) + 1 = 4 * (n / 3); omega]
    change ([1, 1, 1] : zF) ^ (4 * (n / 3)) +> eL (encodeW _) = _
    rw [eL_encodeW]

private theorem eR_rHalt_mod3 (n : Nat) :
    (([0, 0, 0, 1] : zF) ^ (n % 3)) +> ([0, 1, 1] +> (default : zB)) = eR (rHalt (n % 3)) := by
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0];
    simp only [rHalt, eR, encHalf, encRegs_zero, specR, Nat.mul_zero, zPz, zPsl, zAnl, append_cons,
      append_nil, z00]
  · rw [h1];
    simp only [rHalt, eR, encHalf, encRegs_zero, specR, Nat.mul_zero, zPz, zPsl, zAnl, append_cons,
      append_nil, z00]
  · rw [h2];
    simp only [rHalt, eR, encHalf, encRegs_zero, specR, Nat.mul_zero, zPz, zPsl, zAnl,
      List.cons_append, List.nil_append, append_cons, append_nil, z00]

private theorem loop_4m3_nosweep (d m : Nat) (b : Bool) (v : List Bool) (r_end : zB)
    (hm_pos : 1 ≤ m)
    (hv : 2 ^ (m + d + 1) - 2 ^ m - 1 ≤ rem v) :
    (Conf (false :: b :: v) (([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))))
      [target_tm]⊢⁺
    (([1, 1] +> data (false :: b :: iterInc (2 ^ (m + d + 1) - 2 ^ m - 1) v)) {{Q_A}}>
      (([0, 0, 0, 1] : zF) ^ (m + d + 1) +> r_end)) := by
  induction d generalizing m v with
  | zero =>
    have hp2 : 2 ≤ 2 ^ m := by
      rcases Nat.exists_eq_add_of_le' hm_pos with ⟨k, rfl⟩
      rw [Nat.pow_succ]; have := pow2_pos k; omega
    have hm_exp : 2 ^ (m + 0 + 1) - 2 ^ m - 1 = 2 ^ m - 1 := by
      simp only [Nat.add_zero, Nat.pow_succ]; omega
    rw [hm_exp] at hv ⊢
    have h_in : ([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ 0 +> r_end)) =
        [0, 0, 0] +> rdataOn (List.replicate m false) ([1] +> r_end) := by
      rw [show 4 * m + 3 = 3 + 4 * m from by omega, zPar [0] 3 (4 * m), zeros_4k_rdataOn]
      rfl
    rw [h_in]
    have hz_rem : 2 ^ m - 1 ≤ rem (List.replicate m false) := by rw [rem_replicate_false]
    have h1a := steps_inc_on (2 ^ m - 2) b v (List.replicate m false) ([1] +> r_end) (by omega) (by
      omega)
    have h_ru := rem_iterInc (2 ^ m - 2) v (by omega)
    have h_rz := rem_iterInc (2 ^ m - 2) (List.replicate m false) (by omega)
    have h1b := step_inc_on b (iterInc (2 ^ m - 2) v) (iterInc (2 ^ m - 2) (List.replicate m false))
      ([1] +> r_end) (by omega) (by omega)
    have h1 := zSpp h1a h1b
    have hm_succ : (2 ^ m - 2).succ = 2 ^ m - 1 := by omega
    change (Conf (false :: b :: v) ([0, 0, 0] +> rdataOn (List.replicate m false) ([1] +> r_end)))
      [target_tm]⊢⁺
      Conf (false :: b :: iterInc (2 ^ m - 2).succ v)
        ([0, 0, 0] +> rdataOn (iterInc (2 ^ m - 2).succ (List.replicate m false))
          ([1] +> r_end)) at h1
    rw [hm_succ] at h1
    have h_iter_z : iterInc (2 ^ m - 1) (List.replicate m false) = List.replicate m true := by
      have h := iterInc_rem_eq (List.replicate m false)
      rw [rem_replicate_false, List.length_replicate] at h
      exact h
    rw [h_iter_z, rdataOn_replicate_true] at h1
    have h_r1 : [0, 0, 0, 1] ^ m +> ([0, 0, 0] +> ([1] +> r_end)) =
        ([0, 0, 0, 1] : zF) ^ (m + 0 + 1) +> r_end := by
      change [0, 0, 0, 1] ^ m +> ([0, 0, 0, 1] +> r_end) = ([0, 0, 0, 1] : zF) ^ (m + 1) +> r_end
      exact zPa1 [0, 0, 0, 1] m r_end
    rw [Conf, h_r1] at h1
    exact h1
  | succ d ih =>
    have hp_m := pow2_pos m
    have hp_md := pow2_pos (m + d + 1)
    have h_md_ge : 2 ^ m ≤ 2 ^ (m + d) := pow2_mono (by omega)
    have h_pow_md1 : 2 ^ (m + d + 1) = 2 * 2 ^ (m + d) := by rw [Nat.pow_succ]; omega
    have h_pow_step : 2 ^ (m + (d + 1) + 1) = 2 * 2 ^ (m + d + 1) := by
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 from by omega, Nat.pow_succ]; omega
    have h_pow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have h_in : ([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end)) =
        [0, 0, 0] +> rdataOn (List.replicate m false ++ [true]) ([0] +>
          (([0] : zF) ^ (4 * d) +> r_end)) := by
      rw [show 4 * m + 3 = 3 + 4 * m from by omega, zPar [0] 3 (4 * m),
          show 4 * (d + 1) = 3 + (1 + 4 * d) from by omega,
          zPar [0] 3 (1 + 4 * d), zPar [0] 1 (4 * d),
          rdataOn_append, ← zeros_4k_rdataOn]
      rfl
    rw [h_in]
    have hz_rem : 2 ^ m - 1 ≤ rem (List.replicate m false ++ [true]) := by
      rw [rem_append, List.length_replicate, rem_replicate_false]; simp [rem]
    have h1 := steps_inc_on (2 ^ m - 1) b v (List.replicate m false ++ [true])
      ([0] +> (([0] : zF) ^ (4 * d) +> r_end)) (by omega) hz_rem
    have h_iter_z : iterInc (2 ^ m - 1) (List.replicate m false ++ [true])
      = List.replicate (m + 1) true := by
      apply eq_of_rem_eq_of_length_eq
      · rw [length_iterInc _ _ hz_rem, List.length_append, List.length_replicate,
          List.length_replicate];
        rfl
      · rw [rem_iterInc _ _ hz_rem, rem_append, List.length_replicate, rem_replicate_false,
          rem_replicate_true]
        simp [rem]
    rw [h_iter_z, rdataOn_replicate_true] at h1
    have h_r1 : [0, 0, 0] +> ([0] +> (([0] : zF) ^ (4 * d) +> r_end)) =
        [0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> r_end) := rfl
    rw [h_r1, Conf] at h1
    have h2 := sweep_A_0001 (m + 1) ([1, 1] +> data (false :: b :: iterInc (2 ^ m - 1) v))
      ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> r_end))
    have h_l2 : ([1] ^ (4 * (m + 1)) +> ([1, 1] +> data (false :: b :: iterInc (2 ^ m - 1) v))) =
        ([1] : zF) ^ (4 * m + 6) +> data (false :: b :: iterInc (2 ^ m - 1) v) := by
      rw [ones_add2, show 4 * (m + 1) + 2 = 4 * m + 6 from by omega]
    rw [h_l2] at h2
    have h3 := tr_A_0000 (([1] : zF) ^ (4 * m + 6) +> data (false :: b :: iterInc (2 ^ m - 1) v))
      (([0] : zF) ^ (4 * d) +> r_end)
    have h4 := sweep_D (4 * m + 6) (data (false :: b :: iterInc (2 ^ m - 1) v))
      ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end))
    have h_r4 : ([0] : zF) ^ (4 * m + 6) +> ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end)) =
        [0, 0, 0, 0] +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) := by
      have h_3 : [0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end) =
          ([0] : zF) ^ 3 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)) := rfl
      rw [h_3, ← zPar [0] (4 * m + 6) 3, show 4 * m + 6 + 3 = 4 + (4 * m + 5) from by omega,
          zPar [0] 4 (4 * m + 5)]
      rfl
    rw [h_r4] at h4
    have h_rv := rem_iterInc (2 ^ m - 1) v (by omega)
    have h5 := cInc_wrap b (iterInc (2 ^ m - 1) v)
      (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) (by omega)
    have h_inc_v : incB (iterInc (2 ^ m - 1) v) = iterInc (2 ^ m) v := by
      have hm_eq : 2 ^ m = (2 ^ m - 1).succ := by omega
      rw [hm_eq]; rfl
    have h_r5 : [0, 0] +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) =
        ([0] : zF) ^ (4 * (m + 1) + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)) := by
      have h_2 : [0, 0] +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) =
          ([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * m + 5) +> ([1] +> (([0] : zF) ^
            (4 * d) +> r_end))) := rfl
      rw [h_2, ← zPar [0] 2 (4 * m + 5), show 2 + (4 * m + 5) = 4 * (m + 1) + 3 from by omega]
    rw [h_inc_v, h_r5] at h5
    have h_rv2 := rem_iterInc (2 ^ m) v (by omega)
    have h6 := ih (m + 1) (iterInc (2 ^ m) v) (by omega)
      (by rw [show m + 1 + d + 1 = m + (d + 1) + 1 from by omega]; omega)
    rw [← iterInc_add,
        show 2 ^ (m + 1 + d + 1) - 2 ^ (m + 1) - 1 + 2 ^ m = 2 ^ (m + (d + 1)
          + 1) - 2 ^ m - 1 from by
          rw [show m + 1 + d + 1 = m + (d + 1) + 1 from by omega]; omega,
        show m + 1 + d + 1 = m + (d + 1) + 1 from by omega] at h6
    exact zSpp h1 (zSpp h2 (zPt (z02 h3 h4) (zPt h5 h6)))

private theorem cycle2_prehalt (n : Nat) (hn : 2 ≤ n) :
    (Conf (List.replicate (n + 2) false) ([1] +> (([0] : zF) ^ (4 * n + 2) +>
      ([0, 1, 1] +> default)))) [target_tm]⊢⁺
    evalCfg (preHaltSys n) := by
  set d := n - 2
  have hn_eq : n = d + 2 := by omega
  have hp_d : 1 ≤ 2 ^ d := pow2_pos d
  have hp_d2 : 4 ≤ 2 ^ (d + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  set r_end : zB := [0, 1, 1] +> default
  have h_r0 : [1] +> (([0] : zF) ^ (4 * n + 2) +> r_end) =
      [1, 0, 0, 0] +> (([0] : zF) ^ (4 * d + 7) +> r_end) := by
    rw [hn_eq, show 4 * (d + 2) + 2 = 3 + (4 * d + 7) from by omega, zPar [0] 3 (4 * d + 7)]; rfl
  have h_l0 : List.replicate (n + 2) false = false :: false :: List.replicate (d + 2) false := by
    rw [hn_eq]; rfl
  rw [h_r0, h_l0]
  have h1 := tr_1000_to_D (data (false :: false :: List.replicate (d + 2) false))
    (([0] : zF) ^ (4 * d + 7) +> r_end)
  have h_ru0 : rem (List.replicate (d + 2) false) = 2 ^ (d + 2) - 1 := rem_replicate_false (d + 2)
  have h2 := cInc_wrap false (List.replicate (d + 2) false) ([1, 0] +>
    (([0] : zF) ^ (4 * d + 7) +> r_end)) (by omega)
  have h_inc0 : incB (List.replicate (d + 2) false) = true :: List.replicate (d + 1) false := rfl
  have h_r2 : [0, 0] +> ([1, 0] +> (([0] : zF) ^ (4 * d + 7) +> r_end)) =
      [0, 0, 1, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end) := by
    rw [show 4 * d + 7 = 3 + 4 * (d + 1) from by omega, zPar [0] 3 (4 * (d + 1))]; rfl
  rw [h_inc0, h_r2] at h2
  have h3 : (Conf (false :: false :: (true :: List.replicate (d + 1) false))
    ([0, 0, 1, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end))) [target_tm]⊢⁺
      Conf (false :: true :: (false :: true :: List.replicate (d + 1) false))
        ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * (d + 1)) +> r_end)) := by
    execN 35
  set u_cur := false :: true :: List.replicate (d + 1) false
  have hu_cur_rem : rem u_cur = 2 ^ (d + 3) - 3 := by
    change rem (false :: true :: List.replicate (d + 1) false) = 2 ^ (d + 3) - 3
    simp only [rem, rem_replicate_false, Nat.pow_succ]
    omega
  have h_m1 : (Conf (false :: true :: u_cur) ([0, 0, 0, 1] +> (([0] : zF) ^
    (4 * (d + 1)) +> r_end))) [target_tm]⊢⁺
      (([1, 1, 1, 1, 1, 1] +> data (false :: true :: u_cur)) {{Q_A}}>
        ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> r_end))) := by
    rw [show 4 * (d + 1) = 4 + 4 * d from by omega, zPar [0] 4 (4 * d)]
    exact tr_A_0001 ([1, 1] +> data (false :: true :: u_cur)) ([0, 0, 0,
      0] +> (([0] : zF) ^ (4 * d) +> r_end))
  have h_m2 := tr_A_0000 (([1] : zF) ^ 6 +> data (false :: true :: u_cur))
    (([0] : zF) ^ (4 * d) +> r_end)
  have h_m3 := sweep_D 6 (data (false :: true :: u_cur)) ([0, 0, 0,
    1] +> (([0] : zF) ^ (4 * d) +> r_end))
  have h_mr3 : ([0] : zF) ^ 6 +> ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +> r_end)) =
      [0, 0, 0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) := rfl
  rw [h_mr3] at h_m3
  have h_pow_d3 : 2 ^ (d + 3) = 2 * 2 ^ (d + 2) := by rw [Nat.pow_succ]; omega
  have h_m4 := cInc_wrap true u_cur (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) (by
    omega)
  have h_mr4 : [0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end))) =
      ([0] : zF) ^ (4 * 1 + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)) := rfl
  rw [h_mr4] at h_m4
  have h_ru_cur1 := rem_incB u_cur (by omega)
  have h_m5 := loop_4m3_nosweep d 1 true (incB u_cur) r_end (le_refl 1) (by
    rw [show 1 + d + 1 = d + 2 from by omega]; simp only [Nat.pow_one]; omega)
  have h_exp : iterInc (2 ^ (1 + d + 1) - 2 ^ 1 - 1) (incB u_cur) = List.replicate n false
    ++ [true] := by
    rw [hn_eq]
    have hm_eq : (2 ^ (1 + d + 1) - 2 ^ 1 - 1) + 1 = 2 ^ (d + 2) - 2 := by
      rw [show 1 + d + 1 = d + 2 from by omega]; simp only [Nat.pow_one]; omega
    have h_it : iterInc (2 ^ (1 + d + 1) - 2 ^ 1 - 1) (incB u_cur)
      = iterInc (2 ^ (d + 2) - 2) u_cur := by
      rw [← hm_eq, iterInc_add]; rfl
    rw [h_it]
    apply eq_of_rem_eq_of_length_eq
    · rw [length_iterInc _ u_cur (by omega), List.length_append, List.length_replicate]
      simp only [u_cur, List.length_cons, List.length_replicate, List.length_nil]
    · rw [rem_iterInc _ u_cur (by omega), rem_append, List.length_replicate, rem_replicate_false]
      simp only [rem, hu_cur_rem]; omega
  rw [h_exp, show 1 + d + 1 = n from by omega] at h_m5
  have h_rm5 : ([0, 0, 0, 1] : zF) ^ n +> r_end =
      ([0, 0, 0, 1] : zF) ^ (3 * (n / 3)) +> eR (rHalt (n % 3)) := by
    conv_lhs => rw [show n = 3 * (n / 3) + n % 3 from (Nat.div_add_mod n 3).symm]
    rw [zPar [0, 0, 0, 1] (3 * (n / 3)) (n % 3)]
    exact congrArg (([0, 0, 0, 1] : zF) ^ (3 * (n / 3)) +> ·) (eR_rHalt_mod3 n)
  rw [h_rm5] at h_m5
  have h_sw := sweep_A_0001 (3 * (n / 3))
    ([1, 1] +> data (false :: true :: (List.replicate n false ++ [true])))
    (eR (rHalt (n % 3)))
  have h_lsw : ([1] ^ (4 * (3 * (n / 3))) +> ([1, 1] +> data (false :: true
    :: (List.replicate n false ++ [true])))) =
      [1, 1] +> eL (preHaltL n) := by
    rw [ones_add2, ones_split2, show 4 * (3 * (n / 3)) = 3 * (4 * (n / 3)) from by ring,
      ones_3Q, eL_preHaltL]
  rw [h_lsw] at h_sw
  change _ [target_tm]⊢* evalCfg (preHaltSys n) at h_sw
  exact zPt h1 (zPt h2 (zPt h3 (zPt h_m1 (zPt (z02 h_m2 h_m3) (zPt h_m4 (z02 h_m5 h_sw))))))

private theorem prehalt_from_n_plus_1 (n : Nat) (hn : 2 ≤ n) :
    ReachesRes (Conf (List.replicate (n + 2) false) (rdata (List.replicate (n + 1) false
      ++ [true])))
      (.preHalt n) := by
  refine ⟨?_, hn⟩
  dsimp only [evalNextSeg]
  have hp := pow2_pos n
  have h_in : rdata (List.replicate (n + 1) false ++ [true]) =
      [0, 0, 0] +> rdataOn (List.replicate n false) ([0, 1, 0, 0, 0] +> default) := by
    rw [rdata, rdataOn_append, ← zeros_4k_rdataOn,
        show 4 * (n + 1) = 3 + (4 * n + 1) from by omega,
        zPar [0] 3 (4 * n + 1), zPar [0] (4 * n) 1, zeros_4k_rdataOn]; rfl
  have h_l0 : List.replicate (n + 2) false = false :: false :: List.replicate n false := rfl
  rw [h_in, h_l0]
  have h_rem : 2 ^ n - 1 ≤ rem (List.replicate n false) := by rw [rem_replicate_false]
  have h1 := steps_inc_on (2 ^ n - 1) false (List.replicate n false) (List.replicate n false)
    ([0, 1, 0, 0, 0] +> default) h_rem h_rem
  have h_it : iterInc (2 ^ n - 1) (List.replicate n false) = List.replicate n true := by
    have h := iterInc_rem_eq (List.replicate n false)
    rw [rem_replicate_false, List.length_replicate] at h; exact h
  rw [h_it, rdataOn_replicate_true] at h1
  have h_r1 : [0, 0, 0] +> ([0, 1, 0, 0, 0] +> (default : zB)) = [0, 0, 0,
    0] +> ([1, 0, 0, 0] +> default) := rfl
  rw [h_r1, Conf] at h1
  have h2 := sweep_A_0001 n ([1, 1] +> data (false :: false :: List.replicate n true))
    ([0, 0, 0, 0] +> ([1, 0, 0, 0] +> default))
  rw [ones_add2] at h2
  have h3 := tr_A_0000 (([1] : zF) ^ (4 * n + 2) +> data (false :: false :: List.replicate n true))
    ([1, 0, 0, 0] +> default)
  have h4 := sweep_D (4 * n + 2) (data (false :: false :: List.replicate n true))
    ([0, 0, 0, 1, 1, 0, 0, 0] +> default)
  have h_r4 : ([0] : zF) ^ (4 * n + 2) +> ([0, 0, 0, 1, 1, 0, 0, 0] +> (default : zB)) =
      [0, 0, 0, 0] +> (([0] : zF) ^ (4 * n + 1) +> ([1, 1, 0, 0, 0] +> default)) := by
    have h_3 : [0, 0, 0, 1, 1, 0, 0, 0] +> (default : zB) = ([0] : zF) ^ 3 +>
      ([1, 1, 0, 0, 0] +> default) := rfl
    rw [h_3, ← zPar [0] (4 * n + 2) 3, show 4 * n + 2 + 3 = 4 + (4 * n + 1) from by
      omega, zPar [0] 4 (4 * n + 1)]; rfl
  rw [h_r4] at h4
  have h5 := drain_1n_false n (([0] : zF) ^ (4 * n + 1) +> ([1, 1, 0, 0, 0] +> default))
  have h_r5 : [1, 0, 0] +> (([0] : zF) ^ (4 * n + 1) +> ([1, 1, 0, 0, 0] +> (default : zB))) =
      [1] +> (([0] : zF) ^ (4 * n + 2) +> ([0, 1, 1] +> default)) := by
    have h_2 : [1, 0, 0] +> (([0] : zF) ^ (4 * n + 1) +> ([1, 1, 0, 0, 0] +> (default : zB))) =
        [1] +> (([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * n + 1) +> ([1, 1] +> default))) := by
      simp only [append_cons, append_nil, z00]; rfl
    rw [h_2, ← zPar [0] 2 (4 * n + 1), show 2 + (4 * n + 1) = (4 * n + 2) + 1 from by
      omega, zPar [0] (4 * n + 2) 1]; rfl
  rw [h_r5] at h5
  have h6 := cycle2_prehalt n hn
  exact zSpp h1 (zSpp h2 (zPt (z02 h3 h4) (zPt h5 h6)))

private theorem p0_post_count (k' : Nat) (b0 : Bool) (v0 s : List Bool)
    (hv_len : 1 ≤ v0.length) (hs_len : s.length ≤ v0.length)
    (hntz : NoTrailZero s) (hv_rem : 2 ^ s.length ≤ rem v0) :
    ReachesRes ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) {{Q_A}}>
      ([0, 0, 1, 0] +> rdata s))
      (p0PostCountNext k' b0 v0 s) := by
  have hmod : k' = 3 * (k' / 3) ∨ k' = 3 * (k' / 3) + 1 ∨ k' = 3 * (k' / 3) + 2 := by omega
  set q := k' / 3
  rcases s with _ | ⟨c, s'⟩
  · -- s = []
    simp only [List.length_nil, Nat.pow_zero] at hs_len hv_rem
    have h_r0 : [0, 0, 1, 0] +> rdata [] = [0, 0, 1, 0, 0, 0, 0, 0] +> (default : zB) := by
      simp only [rdata, rdataOn_nil, append_cons, append_nil, z00]
    rw [h_r0]
    have h_l_split : ([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0) =
        [1, 1] +> (([1] : zF) ^ (4 * k' + 4) +> data (false :: b0 :: v0)) := by
      rw [show 4 * k' + 6 = 2 + (4 * k' + 4) from by omega, zPar [1] 2 (4 * k' + 4)]; rfl
    have h_s0 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) {{Q_A}}>
      ([0, 0, 1, 0, 0, 0, 0, 0] +> (default : zB))) [target_tm]⊢⁺
        ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) <{{Q_B}}
          ([0, 1, 1] +> ([0, 0, 0, 1, 0] +> (default : zB)))) := by
      rw [h_l_split]; execN 21
    rcases hmod with hk' | hk' | hk'
    · have hm : 4 * k' + 6 = 3 * (4 * q + 1) + 3 := by omega
      rw [hm] at h_s0 ⊢
      have h2 := qb_to_E_sweep (4 * q + 1) 3 (b0 :: v0) ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 1 + 1) false ++ (true :: b0 :: v0) =
          false :: false :: (List.replicate (4 * q) false ++ (true :: b0 :: v0)) := by
        rw [show 4 * q + 1 + 1 = (4 * q).succ.succ from by omega]; rfl
      rw [h_rep] at h2
      have h3 := e_end_rem2 (false :: (List.replicate (4 * q) false ++ (true :: b0 :: v0)))
        ([1, 0, 0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q) false ++ (true :: b0 :: v0)))
        ([1, 0, 0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP0, false :: false :: (List.replicate (4 * q) false
            ++ (true :: b0 :: v0)), [true, true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h3
      refine reachesRes_leaf (zPt h_s0 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP0 false (List.replicate (4 * q) false ++ (true :: b0 :: v0)) [true,
        true] ?_ ?_ rfl ?_
      · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      · simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate];
        omega
      · have hr := rem_rep_false_true_cons (4 * q) b0 v0
        simp only [capExp, List.length_cons, List.length_nil]; omega
    · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
      rw [hm] at h_s0 ⊢
      have h2 := qb_to_E_sweep (4 * q + 3) 1 (b0 :: v0) ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 3 + 1) false ++ (true :: b0 :: v0) =
          false :: false :: (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0)) := by
        rw [show 4 * q + 3 + 1 = (4 * q + 2).succ.succ from by omega]; rfl
      rw [h_rep] at h2
      have h3 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0))
        ([0, 0, 1, 0] +> default)
      refine reachesRes_leaf (s' := (.modeP0010, false :: true :: (List.replicate (4 * q + 2) false
        ++ (true :: b0 :: v0)), [])) (zPt h_s0 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP0010 true (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0))
        [] ?_ ?_ trivial ?_
      · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      · simp
      · simp [capExp]
    · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
      rw [hm] at h_s0 ⊢
      have h2 := qb_to_E_sweep (4 * q + 4) 2 (b0 :: v0) ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: b0 :: v0) =
          false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)) := by
        rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
      rw [h_rep] at h2
      have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)))
        ([0, 0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)))
        ([0, 0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP3, false :: false :: (List.replicate (4 * q + 3) false
            ++ (true :: b0 :: v0)), [true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h3
      refine reachesRes_leaf (zPt h_s0 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP3 false (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0))
        [true] ?_ ?_ rfl ?_
      · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      · simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate];
        omega
      · simp [capExp]
  · -- s = c :: s'
    have hntz' : NoTrailZero s' := noTrailZero_tail hntz
    have hp_s : 1 ≤ 2 ^ s'.length := pow2_pos s'.length
    simp only [List.length_cons, Nat.pow_succ] at hs_len hv_rem
    have h_l_split : ([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0) =
        [1, 1] +> (([1] : zF) ^ (4 * k' + 4) +> data (false :: b0 :: v0)) := by
      rw [show 4 * k' + 6 = 2 + (4 * k' + 4) from by omega, zPar [1] 2 (4 * k' + 4)]; rfl
    cases c
    · -- s = false :: s'
      have hs'_ne : s' ≠ [] := noTrailZero_ne_nil_of_cons_false hntz
      have hs'_pos : 1 ≤ s'.length := by rcases s' with _ | _ <;> [contradiction; simp]
      have hp_s1 : 2 ≤ 2 ^ s'.length := by
        rcases s' with _ | ⟨_, s''⟩
        · contradiction
        · simp only [List.length_cons, Nat.pow_succ]; have := pow2_pos s''.length; omega
      have h_s0 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) {{Q_A}}>
        ([0, 0, 1, 0] +> rdata (false :: s'))) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) <{{Q_B}}
            ([0, 1, 1] +> ([0, 0, 0, 1, 0] +> rdata s'))) := by
        rw [h_l_split]; execN 21
      rcases hmod with hk' | hk' | hk'
      · have hm : 4 * k' + 6 = 3 * (4 * q + 1) + 3 := by omega
        rw [hm] at h_s0 ⊢
        have h2 := qb_to_E_sweep (4 * q + 1) 3 (b0 :: v0) ([0, 0, 0, 1, 0] +> rdata s')
        set u_mid := List.replicate (4 * q) false ++ (true :: b0 :: v0)
        have h_rep : List.replicate (4 * q + 1 + 1) false ++ (true :: b0 :: v0) = false :: false
          :: u_mid := by
          rw [show 4 * q + 1 + 1 = (4 * q).succ.succ from by omega]; rfl
        rw [h_rep] at h2
        have h3 := e_end_rem2 (false :: u_mid) ([1, 0, 0, 0, 1, 0] +> rdata s')
        have hu_mid_rem : 4 * rem v0 ≤ rem u_mid := rem_rep_false_true_cons (4 * q) b0 v0
        have h4 := tr_1000_to_D (data (false :: false :: u_mid)) ([1, 0] +> rdata s')
        have h5 := cInc_wrap false u_mid ([1, 0, 1, 0] +> rdata s') (by omega)
        have h6 : (Conf (false :: false :: incB u_mid) ([0, 0, 1, 0, 1, 0] +> rdata s'))
          [target_tm]⊢⁺
            (([1, 0] +> ([1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] +> data (incB u_mid)))
              {{Q_C}}> rdata s') := by execN 20
        have h7 := qc_inc_rdata ([1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] +> data (incB u_mid)) s'
        have h8 : ((([1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] +> data (incB u_mid)) <{{Q_B}}
          ([0, 1] +> rdata (incB s')))) [target_tm]⊢⁺
            segEvalCfg (.modeP0, false :: false :: true :: false :: incB u_mid, incB s') := by
          simp only [segEvalCfg, modePfx, append_nil]
          execN 29
        refine reachesRes_leaf (zPt h_s0 (zPt h2 (zPt h3 (zPt h4 (zPt h5 (zPt h6 (zPt h7 h8)))))))
          ?_
        refine validSeg_mk .modeP0 false (true :: false :: incB u_mid) (incB s') ?_ ?_
          (noTrailZero_incB hntz') ?_
        · simp only [List.length_cons]; omega
        · have hl_inc := length_incB_le s'
          have hl_umid := length_incB u_mid (by omega)
          simp only [List.length_cons, hl_umid, u_mid, List.length_append, List.length_replicate];
          omega
        · have hr_inc := rem_incB u_mid (by omega)
          have hp_inc := pow2_length_incB_le s'
          simp only [capExp, rem]; omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
        rw [hm] at h_s0 ⊢
        have h2 := qb_to_E_sweep (4 * q + 3) 1 (b0 :: v0) ([0, 0, 0, 1, 0] +> rdata s')
        have h_rep : List.replicate (4 * q + 3 + 1) false ++ (true :: b0 :: v0) =
            false :: false :: (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0)) := by
          rw [show 4 * q + 3 + 1 = (4 * q + 2).succ.succ from by omega]; rfl
        rw [h_rep] at h2
        have h3 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0))
          ([0, 0, 1, 0] +> rdata s')
        refine reachesRes_leaf (s' := (.modeP0010, false :: true :: (List.replicate
          (4 * q + 2) false ++ (true :: b0 :: v0)), s')) (zPt h_s0 (zPt h2 h3)) ?_
        refine validSeg_mk .modeP0010 true (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_cons (4 * q + 2) b0 v0
          have hp_le := pow2_mono (show s'.length - 1 ≤ s'.length from by omega)
          simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
        rw [hm] at h_s0 ⊢
        have h2 := qb_to_E_sweep (4 * q + 4) 2 (b0 :: v0) ([0, 0, 0, 1, 0] +> rdata s')
        have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: b0 :: v0) =
            false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)) := by
          rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
        rw [h_rep] at h2
        have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)))
          ([0, 0, 0, 1, 0] +> rdata s')
        refine reachesRes_leaf (s' := (.modeP00010, false :: false
          :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)),
            s')) (zPt h_s0 (zPt h2 h3)) ?_
        refine validSeg_mk .modeP00010 false (List.replicate (4 * q + 3) false
          ++ (true :: b0 :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_cons (4 * q + 3) b0 v0
          simp only [capExp]; split_ifs <;> omega
    · -- s = true :: s'
      have h_s1 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) {{Q_A}}>
        ([0, 0, 1, 0] +> rdata (true :: s'))) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b0 :: v0)) <{{Q_B}}
            ([0, 1, 1] +> ([1, 1, 1, 1, 0] +> rdata s'))) := by
        rw [h_l_split]; execN 39
      rcases hmod with hk' | hk' | hk'
      · have hm : 4 * k' + 6 = 3 * (4 * q + 2) + 0 := by omega
        rw [hm] at h_s1 ⊢
        have h2 := qb_to_E_sweep (4 * q + 2) 0 (b0 :: v0) ([1, 1, 1, 1, 0] +> rdata s')
        have h_e1 := tr_E_step (data (List.replicate (4 * q + 2 + 1) false ++ (true :: b0 :: v0)))
          ([1, 0] +> rdata s')
        have h_d1 : [0, 1, 1] +> data (List.replicate (4 * q + 2 + 1) false ++ (true :: b0 :: v0)) =
            data (false :: false :: (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0))) := by
          rw [show 4 * q + 2 + 1 = (4 * q + 2).succ from by omega]; rfl
        rw [h_d1] at h_e1
        have h3 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0)) (rdata s')
        refine reachesRes_leaf (s' := (.modeP0, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)), s')) (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
        refine validSeg_mk .modeP0 true (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_cons (4 * q + 2) b0 v0
          simp only [capExp]; omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
        rw [hm] at h_s1 ⊢
        have h2 := qb_to_E_sweep (4 * q + 3) 1 (b0 :: v0) ([1, 1, 1, 1, 0] +> rdata s')
        have h_e1 := tr_E_step (data (List.replicate (4 * q + 3 + 1) false ++ (true :: b0 :: v0)))
          ([1, 1, 0] +> rdata s')
        have h_d1 : [0, 1, 1] +> data (List.replicate (4 * q + 3 + 1) false ++ (true :: b0 :: v0)) =
            data (false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0))) := by
          rw [show 4 * q + 3 + 1 = (4 * q + 3).succ from by omega]; rfl
        rw [h_d1] at h_e1
        have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)))
          ([0] +> rdata s')
        refine reachesRes_leaf (s' := (.modeP1, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: b0 :: v0)), s')) (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
        refine validSeg_mk .modeP1 false (List.replicate (4 * q + 3) false
          ++ (true :: b0 :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_cons (4 * q + 3) b0 v0
          have hp_le := pow2_mono (show s'.length - 1 ≤ s'.length from by omega)
          simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
        rw [hm] at h_s1 ⊢
        have h2 := qb_to_E_sweep (4 * q + 4) 2 (b0 :: v0) ([1, 1, 1, 1, 0] +> rdata s')
        have h_e1 := tr_E_step (data (List.replicate (4 * q + 4 + 1) false ++ (true :: b0 :: v0)))
          ([1, 1, 1, 0] +> rdata s')
        have h_d1 : [0, 1, 1] +> data (List.replicate (4 * q + 4 + 1) false ++ (true :: b0 :: v0)) =
            data (false :: false :: (List.replicate (4 * q + 4) false ++ (true :: b0 :: v0))) := by
          rw [show 4 * q + 4 + 1 = (4 * q + 4).succ from by omega]; rfl
        rw [h_d1] at h_e1
        have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 4) false ++ (true :: b0 :: v0)))
          ([1, 0] +> rdata s')
        rcases s' with _ | ⟨c'', s''⟩
        · have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 4) false
            ++ (true :: b0 :: v0))) ([1, 0] +> rdata []) =
              segEvalCfg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: b0 :: v0)), [true]) := by
            simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1,
              append_cons, append_nil, z00]
          rw [h_cfg] at h3
          refine reachesRes_leaf (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
          refine validSeg_mk .modeP0 false (List.replicate (4 * q + 4) false ++ (true :: b0 :: v0))
            [true] ?_ ?_ rfl ?_
          · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
          · simp only [List.length_cons, List.length_nil, List.length_append,
              List.length_replicate];
            omega
          · have hr := rem_rep_false_true_cons (4 * q + 4) b0 v0
            simp only [capExp, List.length_cons, List.length_nil]; omega
        · refine reachesRes_leaf (s' := (.modeP10, false :: false
            :: (List.replicate (4 * q + 4) false ++ (true :: b0 :: v0)),
              c'' :: s'')) (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
          refine validSeg_mk .modeP10 false (List.replicate (4 * q + 4) false ++ (true :: b0 :: v0))
            (c'' :: s'') ?_ ?_ hntz' ?_
          · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
          · simp only [List.length_append, List.length_replicate, List.length_cons] at hs_len ⊢;
            omega
          · have hr := rem_rep_false_true_cons (4 * q + 4) b0 v0
            simp only [capExp]; split_ifs <;> omega

private theorem modeP10_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP10 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP10, false :: b :: u, z))
      (nextSeg .modeP10 b u z) := by
  rcases z with _ | ⟨c, zt⟩
  · simp only [capExp, List.length_nil, ↓reduceIte] at hcap
    have h1 := step_10 b u [] hcap
    refine reachesRes_leaf (s' := (.modeP2, false :: b :: incB u, [true])) h1 ?_
    refine validSeg_mk .modeP2 b (incB u) [true] ?_ ?_ rfl ?_
    · rw [length_incB u hcap]; omega
    · rw [length_incB u hcap]; simp only [List.length_cons, List.length_nil]; omega
    · simp [capExp]
  · have hcap_val : 2 ^ (c :: zt).length + 1 ≤ rem u := by
      simp only [capExp, List.length_cons, Nat.succ_ne_zero, ↓reduceIte] at hcap
      exact hcap
    have hp := pow2_pos (c :: zt).length
    have h_zlt : (c :: zt).length + 1 ≤ u.length := by
      refine Nat.lt_of_not_le (fun h_ge => ?_)
      have hm := pow2_mono h_ge
      have hru := rem_le u
      omega
    have h1 := step_10 b u (c :: zt) (by omega)
    refine reachesRes_leaf (s' := (.modeP2, false :: b :: incB u, incB (c :: zt))) h1 ?_
    refine validSeg_mk .modeP2 b (incB u) (incB (c :: zt)) ?_ ?_ (noTrailZero_incB hntz) ?_
    · rw [length_incB u (by omega)]; omega
    · rw [length_incB u (by omega)]
      have hl := length_incB_le (c :: zt)
      omega
    · have hr := rem_incB u (by omega)
      have hl := length_incB_le (c :: zt)
      have hm := pow2_mono (show (incB (c :: zt)).length - 1 ≤ (c :: zt).length from by omega)
      simp only [capExp]
      split_ifs with h0 h1'
      · exfalso; exact incB_ne_nil (c :: zt) (List.length_eq_zero_iff.mp h0)
      · omega
      · omega

private theorem modeP1_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP1 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP1, false :: b :: u, z))
      (nextSeg .modeP1 b u z) := by
  rcases z with _ | ⟨c, zt⟩
  · simp only [capExp, List.length_nil, ↓reduceIte] at hcap
    have h_in : segEvalCfg (.modeP1, false :: b :: u, []) = Conf (false :: b :: u)
      ([0, 0, 0] +> rdataOn [false] default) := by
      simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd0, append_cons,
        append_nil, z00]
    have h1 := step_inc_on b u [false] default hcap (by simp [rem])
    rw [← h_in] at h1
    refine reachesRes_leaf (s' := (.modeP3, false :: b :: incB u, [true])) h1 ?_
    refine validSeg_mk .modeP3 b (incB u) [true] ?_ ?_ rfl ?_
    · rw [length_incB u hcap]; omega
    · rw [length_incB u hcap]; simp only [List.length_cons, List.length_nil]; omega
    · simp [capExp]
  · have hcap_val : 2 ^ zt.length + 1 ≤ rem u := by
      simp only [capExp, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcap
      exact hcap
    have hp_zt := pow2_pos zt.length
    have hntz' := noTrailZero_tail hntz
    cases c
    · have hzt_ne := noTrailZero_ne_nil_of_cons_false hntz
      have h1 : (segEvalCfg (.modeP1, false :: b :: u, false :: zt)) [target_tm]⊢⁺
          (data (false :: b :: u) <{{Q_D}} ([0, 0, 0, 0] +> ([0, 1, 0] +> rdata zt))) := by
        simp only [segEvalCfg, modePfx]; execN 11
      have h2 := cInc_wrap b u ([0, 1, 0] +> rdata zt) (by omega)
      refine reachesRes_leaf (s' := (.modeP00010, false :: b :: incB u, zt)) (zPt h1 h2) ?_
      refine validSeg_mk .modeP00010 b (incB u) zt ?_ ?_ hntz' ?_
      · rw [length_incB u (by omega)]; omega
      · rw [length_incB u (by omega)]; simp only [List.length_cons] at hz_len; omega
      · have hr := rem_incB u (by omega)
        simp only [capExp]; split_ifs <;> omega
    · have h1 : (segEvalCfg (.modeP1, false :: b :: u, true :: zt)) [target_tm]⊢⁺
          segEvalCfg (.modeP2, false :: true :: b :: u, zt) := by
        simp only [segEvalCfg, modePfx]; execN 21
      refine reachesRes_leaf h1 ?_
      refine validSeg_mk .modeP2 true (b :: u) zt (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons] at hz_len ⊢; omega) hntz' ?_
      have hrc := rem_cons_ge b u
      have hp_le := pow2_mono (show zt.length - 1 ≤ zt.length from by omega)
      simp only [capExp]; split_ifs <;> omega

private theorem modeP0010_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP0010 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP0010, false :: b :: u, z))
      (nextSeg .modeP0010 b u z) := by
  rcases z with _ | ⟨c, zt⟩
  · have h1 : (segEvalCfg (.modeP0010, false :: b :: u, [])) [target_tm]⊢⁺
        segEvalCfg (.modeP3, false :: true :: b :: u, [true]) := by
      simp only [segEvalCfg, modePfx]; execN 35
    refine reachesRes_leaf h1 ?_
    exact validSeg_mk .modeP3 true (b :: u) [true]
      (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
      rfl (by simp [capExp])
  · have hcap_val : 2 ^ zt.length ≤ rem u := by
      simp only [capExp, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcap
      exact hcap
    have hntz' := noTrailZero_tail hntz
    have hp := pow2_pos zt.length
    cases c
    · have h1 : (segEvalCfg (.modeP0010, false :: b :: u, false :: zt)) [target_tm]⊢⁺
          segEvalCfg (.modeP00010, false :: true :: b :: u, zt) := by
        simp only [segEvalCfg, modePfx]; execN 35
      refine reachesRes_leaf h1 ?_
      refine validSeg_mk .modeP00010 true (b :: u) zt
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons] at hz_len ⊢; omega) hntz' ?_
      have hrc := rem_cons_ge b u
      simp only [capExp]; split_ifs <;> omega
    · rcases zt with _ | ⟨c', zt'⟩
      · have h1 : (segEvalCfg (.modeP0010, false :: b :: u, [true])) [target_tm]⊢⁺
            segEvalCfg (.modeP0, false :: false :: true :: b :: u, [true]) := by
          simp only [segEvalCfg, modePfx]; execN 56
        refine reachesRes_leaf h1 ?_
        refine validSeg_mk .modeP0 false (true :: b :: u) [true]
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons, List.length_nil]; omega) rfl ?_
        have hrc := rem_cons_ge b u
        simp only [List.length_nil, Nat.pow_zero] at hcap_val
        simp only [capExp, List.length_cons, List.length_nil, rem]; omega
      · have h1 : (segEvalCfg (.modeP0010, false :: b :: u, true :: c' :: zt')) [target_tm]⊢⁺
            segEvalCfg (.modeP10, false :: false :: true :: b :: u, c' :: zt') := by
          simp only [segEvalCfg, modePfx]; execN 56
        refine reachesRes_leaf h1 ?_
        refine validSeg_mk .modeP10 false (true :: b :: u) (c' :: zt')
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons] at hz_len ⊢; omega) hntz' ?_
        have hrc := rem_cons_ge b u
        simp only [capExp, rem]; split_ifs <;> omega

private theorem modeP2_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP2 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP2, false :: b :: u, z))
      (nextSeg .modeP2 b u z) := by
  rcases exists_split_noTrailZero hntz with rfl | ⟨k, s, rfl, hs_ntz⟩
  · simp only [capExp, List.length_nil, ↓reduceIte] at hcap
    have h_in : segEvalCfg (.modeP2, false :: b :: u, []) = Conf (false :: b :: u)
      ([0, 0, 0] +> rdataOn [false] default) := by
      simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd0, append_cons,
        append_nil, z00]
    have h1 := step_inc_on b u [false] default hcap (by simp [rem])
    rw [← h_in] at h1
    refine reachesRes_leaf (s' := (.modeP3, false :: b :: incB u, [true])) h1 ?_
    refine validSeg_mk .modeP3 b (incB u) [true] ?_ ?_ rfl (by simp [capExp])
    · rw [length_incB u hcap]; omega
    · rw [length_incB u hcap]; simp only [List.length_cons, List.length_nil]; omega
  · rcases k with _ | k'
    · -- k = 0: z = true :: s
      simp only [List.replicate, List.nil_append] at hz_len hcap ⊢
      have h1 := p2_to_QB (data (false :: b :: u)) s
      have h2' := qb_to_E_sweep 0 2 (b :: u) ([0, 0, 0] +> rdata (incB s))
      have h3 := e_end_rem2 (true :: b :: u) ([0, 0, 0] +> rdata (incB s))
      refine reachesRes_leaf (s' := (.modeP3, false :: true :: b :: u, incB s))
        (zPt h1 (zPt h2' h3)) ?_
      refine validSeg_mk .modeP3 true (b :: u) (incB s)
        (by simp only [List.length_cons]; omega) ?_ (noTrailZero_incB hs_ntz) (by simp [capExp])
      have hl_inc := length_incB_le s
      simp only [List.length_cons] at hz_len ⊢; omega
    · -- k = k' + 1: z = 0^{k'+1} ++ 1 :: s
      have hp_k := pow2_pos (k' + 1)
      have hp_s := pow2_pos s.length
      have h_zlen : (List.replicate (k' + 1) false ++ true :: s).length = k' + 2 + s.length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hcap_val : 2 ^ (k' + 1) * 2 ^ s.length ≤ rem u := by
        simp only [capExp, h_zlen] at hcap
        split_ifs at hcap with h0 h1'
        · omega
        · omega
        · rw [show k' + 2 + s.length - 1 = (k' + 1) + s.length from by omega, Nat.pow_add] at hcap
          exact hcap
      have hu_cnt2 : 2 ^ (k' + 1) ≤ rem u := by
        have hm : 2 ^ (k' + 1) * 1 ≤ 2 ^ (k' + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hp_s
        omega
      have hu_cnt : 2 ^ (k' + 1) - 1 ≤ rem u := by omega
      have h_in : segEvalCfg (.modeP2, false :: b :: u, List.replicate (k' + 1) false ++ true :: s)
        =
          Conf (false :: b :: u) (([0] : zF) ^ (4 * k' + 4) +> ([0, 0, 1, 0, 0,
            0] +> rdata s)) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_append, ← zeros_4k_rdataOn, rdataOn_cons,
          rblock, rd1]
        have h_2 : [0, 0] +> (([0] : zF) ^ (4 * (k' + 1)) +> ([1, 0, 0, 0] +> rdata s)) =
            ([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * (k' + 1)) +> ([1, 0, 0, 0] +> rdata s)) := rfl
        rw [h_2, ← zPar [0] 2 (4 * (k' + 1)), show 2 + 4 * (k' + 1) = (4 * k' + 4) + 2 from by
          omega,
            zPar [0] (4 * k' + 4) 2]; rfl
      have h1 := count_4plus4k k' b u ([0, 0, 1, 0, 0, 0] +> rdata s) hu_cnt
      rw [← h_in] at h1
      set v := iterInc (2 ^ (k' + 1) - 1) u
      have hv_len : v.length = u.length := length_iterInc _ u hu_cnt
      have hv_rem_eq : rem v = rem u - (2 ^ (k' + 1) - 1) := rem_iterInc _ u hu_cnt
      have h_l1 : ([1] ^ (4 * k' + 4) +> ([1, 1] +> data (false :: b :: v))) =
          ([1] : zF) ^ (4 * k' + 6) +> data (false :: b :: v) := ones_add2 (4 * k' + 4) _
      rw [h_l1] at h1
      have h2 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b :: v)) {{Q_A}}>
        ([0, 0, 1, 0, 0, 0] +> rdata s)) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 6) +> data (false :: b :: v)) <{{Q_B}}
            ([0, 1, 1, 0, 0, 0] +> rdata (incB s))) := by
        rw [ones_split2 (4 * k' + 4)]
        exact p2_to_QB _ s
      have hmod : k' = 3 * (k' / 3) ∨ k' = 3 * (k' / 3) + 1 ∨ k' = 3 * (k' / 3) + 2 := by omega
      set q := k' / 3
      rcases hmod with hk' | hk' | hk'
      · have hm : 4 * k' + 6 = 3 * (4 * q + 1) + 3 := by omega
        rw [hm] at h1 h2
        have h3 := qb_to_E_sweep (4 * q + 1) 3 (b :: v) ([0, 0, 0] +> rdata (incB s))
        have h_rep : List.replicate (4 * q + 1 + 1) false ++ (true :: b :: v) =
            false :: false :: (List.replicate (4 * q) false ++ (true :: b :: v)) := by
          rw [show 4 * q + 1 + 1 = (4 * q).succ.succ from by omega]; rfl
        rw [h_rep] at h3
        have h4 := e_end_rem2 (false :: (List.replicate (4 * q) false ++ (true :: b :: v)))
          ([1, 0, 0, 0] +> rdata (incB s))
        refine reachesRes_leaf (s' := (.modeP0, false :: false :: (List.replicate (4 * q) false
          ++ (true :: b :: v)), true :: incB s))
          (zPt h1 (zPt h2 (zPt h3 h4))) ?_
        refine validSeg_mk .modeP0 false (List.replicate (4 * q) false ++ (true :: b :: v))
          (true :: incB s)
          ?_ ?_ (noTrailZero_cons true (incB_ne_nil s) (noTrailZero_incB hs_ntz)) ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hl_inc := length_incB_le s
          simp only [List.length_cons, List.length_append, List.length_replicate, hv_len]; omega
        · have hr := rem_rep_false_true_cons (4 * q) b v
          have hp_inc := pow2_length_incB_le s
          have hp_ge2 : 2 ≤ 2 ^ (k' + 1) := by rw [Nat.pow_succ]; have := pow2_pos k'; omega
          have hm_ge : 2 * 2 ^ s.length ≤ 2 ^ (k' + 1) * 2 ^ s.length :=
            Nat.mul_le_mul_right _ hp_ge2
          rcases s with _ | ⟨c_hd, s_tl⟩
          · simp only [capExp, incB, List.length_cons, List.length_nil] at hcap_val ⊢; omega
          · have hp_s2 : 2 ≤ 2 ^ (List.length (c_hd :: s_tl)) := by
              simp only [List.length_cons, Nat.pow_succ]; have := pow2_pos s_tl.length; omega
            have := mul_ge_add_of_ge_two hp_ge2 hp_s2
            simp only [capExp, List.length_cons, Nat.pow_succ]; omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
        rw [hm] at h1 h2
        have h3 := qb_to_E_sweep (4 * q + 3) 1 (b :: v) ([0, 0, 0] +> rdata (incB s))
        have h_rep : List.replicate (4 * q + 3 + 1) false ++ (true :: b :: v) =
            false :: false :: (List.replicate (4 * q + 2) false ++ (true :: b :: v)) := by
          rw [show 4 * q + 3 + 1 = (4 * q + 2).succ.succ from by omega]; rfl
        rw [h_rep] at h3
        have h4 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: b :: v))
          ([0, 0] +> rdata (incB s))
        refine reachesRes_leaf (s' := (.modeP2, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b :: v)), incB s))
          (zPt h1 (zPt h2 (zPt h3 h4))) ?_
        refine validSeg_mk .modeP2 true (List.replicate (4 * q + 2) false ++ (true :: b :: v))
          (incB s)
          ?_ ?_ (noTrailZero_incB hs_ntz) ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hl_inc := length_incB_le s
          simp only [List.length_append, List.length_replicate, List.length_cons, hv_len]; omega
        · have hr := rem_rep_false_true_cons (4 * q + 2) b v
          have hl_inc := length_incB_le s
          have hm_inc := pow2_mono (show (incB s).length - 1 ≤ s.length from by omega)
          have hp_ge2 : 2 ≤ 2 ^ (k' + 1) := by rw [Nat.pow_succ]; have := pow2_pos k'; omega
          rcases s with _ | ⟨c_hd, s_tl⟩
          · simp [incB, capExp]
          · have hs2 : 2 ≤ 2 ^ (List.length (c_hd :: s_tl)) := by
              simp only [List.length_cons, Nat.pow_succ]; have := pow2_pos s_tl.length; omega
            have := mul_ge_add_of_ge_two hp_ge2 hs2
            simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
        rw [hm] at h1 h2
        have h3 := qb_to_E_sweep (4 * q + 4) 2 (b :: v) ([0, 0, 0] +> rdata (incB s))
        have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: b :: v) =
            false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b :: v)) := by
          rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
        rw [h_rep] at h3
        have h4 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: b :: v)))
          ([0, 0, 0] +> rdata (incB s))
        refine reachesRes_leaf (s' := (.modeP3, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: b :: v)), incB s))
          (zPt h1 (zPt h2 (zPt h3 h4))) ?_
        refine validSeg_mk .modeP3 false (List.replicate (4 * q + 3) false ++ (true :: b :: v))
          (incB s)
          ?_ ?_ (noTrailZero_incB hs_ntz) (by simp [capExp])
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hl_inc := length_incB_le s
          simp only [List.length_append, List.length_replicate, List.length_cons, hv_len]; omega

private theorem modeP00010_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP00010 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP00010, false :: b :: u, z))
      (nextSeg .modeP00010 b u z) := by
  rcases exists_split_noTrailZero hntz with rfl | ⟨k, s, rfl, hs_ntz⟩
  · simp only [capExp, List.length_nil, ↓reduceIte] at hcap
    have h_in : segEvalCfg (.modeP00010, false :: b :: u, []) =
        Conf (false :: b :: u) ([0, 0, 0] +> rdataOn [true, false] default) := by
      simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd0, rd1,
        append_cons, append_nil, z00]
    have h1 := step_inc_on b u [true, false] default hcap (by simp [rem])
    rw [← h_in] at h1
    refine reachesRes_leaf (s' := (.modeP3, false :: b :: incB u, [false, true])) h1 ?_
    refine validSeg_mk .modeP3 b (incB u) [false, true] ?_ ?_ rfl (by simp [capExp])
    · rw [length_incB u hcap]; omega
    · rw [length_incB u hcap]; simp only [List.length_cons, List.length_nil]; omega
  · rcases k with _ | k'
    · -- k = 0: z = true :: s
      simp only [List.replicate, List.nil_append] at hz_len hcap ⊢
      have hcap_val : 2 ^ (s.length + 1) - 1 ≤ rem u := by
        simp only [capExp, List.length_cons, Nat.succ_ne_zero, ↓reduceIte] at hcap
        exact hcap
      have hp_s1 : 2 ^ (s.length + 1) = 2 * 2 ^ s.length := by rw [Nat.pow_succ]; omega
      have hp_s := pow2_pos s.length
      rcases s with _ | ⟨c', s'⟩
      · have h1 : (segEvalCfg (.modeP00010, false :: b :: u, [true])) [target_tm]⊢⁺
            segEvalCfg (.modeP0, false :: false :: true :: b :: u, [true]) := by
          simp only [segEvalCfg, modePfx]; execN 42
        refine reachesRes_leaf h1 ?_
        refine validSeg_mk .modeP0 false (true :: b :: u) [true]
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons, List.length_nil]; omega) rfl ?_
        have hrc := rem_cons_ge b u
        simp only [List.length_nil, Nat.pow_zero] at hcap_val hp_s1
        simp only [capExp, List.length_cons, List.length_nil, rem]; omega
      · have h1 : (segEvalCfg (.modeP00010, false :: b :: u, true :: c' :: s')) [target_tm]⊢⁺
            segEvalCfg (.modeP100, false :: false :: true :: b :: u, c' :: s') := by
          simp only [segEvalCfg, modePfx]; execN 42
        refine reachesRes_leaf h1 ?_
        refine validSeg_mk .modeP100 false (true :: b :: u) (c' :: s')
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons] at hz_len ⊢; omega) hs_ntz ?_
        have hrc := rem_cons_ge b u
        simp only [capExp, rem]; omega
    · -- k = k' + 1: z = 0^{k'+1} ++ 1 :: s
      have hp_k := pow2_pos (k' + 2)
      have hp_s := pow2_pos s.length
      have h_zlen : (List.replicate (k' + 1) false ++ true :: s).length = k' + 2 + s.length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hcap_val : 2 ^ (k' + 2) * 2 ^ s.length - 1 ≤ rem u := by
        simp only [capExp, h_zlen, show k' + 2 + s.length ≠ 0 from by omega, ↓reduceIte] at hcap
        rw [Nat.pow_add 2 (k' + 2) s.length] at hcap; exact hcap
      have hp_ge4 : 4 ≤ 2 ^ (k' + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos k'; omega
      have hu_cnt : 2 ^ (k' + 2) - 2 ≤ rem u := by
        have hm : 2 ^ (k' + 2) * 1 ≤ 2 ^ (k' + 2) * 2 ^ s.length := Nat.mul_le_mul_left _ hp_s
        omega
      have h_in : segEvalCfg (.modeP00010, false :: b :: u, List.replicate (k' + 1) false ++ true
        :: s) =
          Conf (false :: b :: u) ([0, 0, 0, 1, 0, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * k') +>
            ([1, 0, 0, 0] +> rdata s))) := by
        simp only [segEvalCfg, modePfx, List.replicate_succ, List.cons_append, rdata, rdataOn_cons,
          rdataOn_append, ← zeros_4k_rdataOn, rblock, rd0, rd1, append_cons, append_nil]
      have h1 : (Conf (false :: b :: u) ([0, 0, 0, 1, 0, 0, 0, 0,
        0] +> (([0] : zF) ^ (4 * k') +> ([1, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
          (data (false :: b :: u) <{{Q_D}} ([0, 0, 0, 0] +> (([0] : zF) ^ 5 +>
            ([1] +> (([0] : zF) ^ (4 * k') +> ([0, 1, 0, 0, 0] +> rdata s)))))) := by
        have h1a : (Conf (false :: b :: u) ([0, 0, 0, 1, 0, 0, 0, 0,
          0] +> (([0] : zF) ^ (4 * k') +> ([1, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
            (data (false :: b :: u) <{{Q_D}} ([0, 0, 0, 0] +> (([0] : zF) ^ 5 +>
              ([1] +> ([0] +> (([0] : zF) ^ (4 * k') +> ([1, 0, 0, 0] +> rdata s))))))) := by
          execN 21
        have h1z : [0] +> (([0] : zF) ^ (4 * k') +> ([1, 0, 0, 0] +> rdata s)) =
            ([0] : zF) ^ (4 * k') +> ([0, 1, 0, 0, 0] +> rdata s) := by
          change ([0] : zF) ^ 1 +> (([0] : zF) ^ (4 * k') +> ([1, 0, 0, 0] +> rdata s)) = _
          rw [← zPar [0] 1 (4 * k'), show 1 + 4 * k' = 4 * k' + 1 from by
            omega, zPar [0] (4 * k') 1]
          rfl
        rw [h1z] at h1a
        exact h1a
      rw [← h_in] at h1
      have h2 := cInc_wrap b u (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * k') +>
        ([0, 1, 0, 0, 0] +> rdata s)))) (by omega)
      have h_r2 : [0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * k') +>
        ([0, 1, 0, 0, 0] +> rdata s)))) =
          ([0] : zF) ^ (4 * 1 + 3) +> ([1] +> (([0] : zF) ^ (4 * k') +>
            ([0, 1, 0, 0, 0] +> rdata s))) := rfl
      rw [h_r2] at h2
      have h_ru1 := rem_incB u (by omega)
      have h3 := loop_4m3 k' 1 b (incB u) ([0, 1, 0, 0, 0] +> rdata s)
        (by rw [show 1 + k' + 1 = k' + 2 from by omega]; omega)
      have h_exp : iterInc (2 ^ (1 + k' + 1) - 2 ^ 1 - 1) (incB u)
        = iterInc (2 ^ (k' + 2) - 2) u := by
        have hm_eq : 2 ^ (k' + 2) - 2 = (2 ^ (1 + k' + 1) - 2 ^ 1 - 1) + 1 := by
          rw [show 1 + k' + 1 = k' + 2 from by omega]; omega
        rw [hm_eq, iterInc_add]; rfl
      set v := iterInc (2 ^ (k' + 2) - 2) u
      have hv_len : v.length = u.length := length_iterInc _ u hu_cnt
      have hv_rem_eq : rem v = rem u - (2 ^ (k' + 2) - 2) := rem_iterInc _ u hu_cnt
      have hv_ge : 2 ^ s.length ≤ rem v := by
        rcases s with _ | ⟨c_hd, s_tl⟩
        · simp only [List.length_nil, Nat.pow_zero] at hcap_val ⊢; omega
        · have hs_ge2 : 2 ≤ 2 ^ (c_hd :: s_tl).length := by
            simp only [List.length_cons, Nat.pow_succ]; have := pow2_pos s_tl.length; omega
          have := mul_ge_add_of_ge_two (by omega : 2 ≤ 2 ^ (k' + 2)) hs_ge2
          omega
      rw [h_exp, show 4 * (1 + k') + 6 = 1 + (4 * k' + 9) from by omega,
          zPar [1] 1 (4 * k' + 9) (data (false :: b :: v))] at h3
      have h4 : ((([1] : zF) ^ 1 +> (([1] : zF) ^ (4 * k' + 9) +> data (false :: b :: v))) {{Q_A}}>
        ([0, 1, 0, 0, 0] +> rdata s)) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 10) +> data (false :: b :: v)) <{{Q_B}}
            ([0, 1, 1] +> ([0, 0] +> rdata s))) := by
        have h4a : (([1] +> (([1] : zF) ^ (4 * k' + 9) +> data (false :: b :: v))) {{Q_A}}>
          ([0, 1, 0, 0, 0] +> rdata s)) [target_tm]⊢⁺
            (([1] +> (([1] : zF) ^ (4 * k' + 9) +> data (false :: b :: v))) <{{Q_B}}
              ([0, 1, 1] +> ([0, 0] +> rdata s))) := by execN 7
        have h_l4 : ([1] : zF) ^ 1 +> (([1] : zF) ^ (4 * k' + 9) +> data (false :: b :: v)) =
            [1] +> (([1] : zF) ^ (4 * k' + 9) +> data (false :: b :: v)) := rfl
        have h_l4' : [1] +> (([1] : zF) ^ (4 * k' + 9) +> data (false :: b :: v)) =
            ([1] : zF) ^ (4 * k' + 10) +> data (false :: b :: v) := by
          rw [show 4 * k' + 10 = 1 + (4 * k' + 9) from by omega, zPar [1] 1 (4 * k' + 9)]; rfl
        rw [h_l4]; rw [h_l4'] at h4a; exact h4a
      have hmod : k' = 3 * (k' / 3) ∨ k' = 3 * (k' / 3) + 1 ∨ k' = 3 * (k' / 3) + 2 := by omega
      set q := k' / 3
      rcases hmod with hk' | hk' | hk'
      · have hm : 4 * k' + 10 = 3 * (4 * q + 3) + 1 := by omega
        rw [hm] at h4
        have h5 := qb_to_E_sweep (4 * q + 3) 1 (b :: v) ([0, 0] +> rdata s)
        have h_rep : List.replicate (4 * q + 3 + 1) false ++ (true :: b :: v) =
            false :: false :: (List.replicate (4 * q + 2) false ++ (true :: b :: v)) := by
          rw [show 4 * q + 3 + 1 = (4 * q + 2).succ.succ from by omega]; rfl
        rw [h_rep] at h5
        have h6 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: b :: v))
          ([0] +> rdata s)
        refine reachesRes_leaf (s' := (.modeP1, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b :: v)), s))
          (zPt h1 (zPt h2 (zPt h3 (zPt h4 (zPt h5 h6))))) ?_
        refine validSeg_mk .modeP1 true (List.replicate (4 * q + 2) false
          ++ (true :: b :: v)) s ?_ ?_ hs_ntz ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons,
            hv_len] at hz_len ⊢;
          omega
        · have hr := rem_rep_false_true_cons (4 * q + 2) b v
          have hp_le := pow2_mono (show s.length - 1 ≤ s.length from by omega)
          simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 10 = 3 * (4 * q + 4) + 2 := by omega
        rw [hm] at h4
        have h5 := qb_to_E_sweep (4 * q + 4) 2 (b :: v) ([0, 0] +> rdata s)
        have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: b :: v) =
            false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b :: v)) := by
          rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
        rw [h_rep] at h5
        have h6 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: b :: v)))
          ([0, 0] +> rdata s)
        refine reachesRes_leaf (s' := (.modeP2, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: b :: v)), s))
          (zPt h1 (zPt h2 (zPt h3 (zPt h4 (zPt h5 h6))))) ?_
        refine validSeg_mk .modeP2 false (List.replicate (4 * q + 3) false
          ++ (true :: b :: v)) s ?_ ?_ hs_ntz ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons,
            hv_len] at hz_len ⊢;
          omega
        · have hr := rem_rep_false_true_cons (4 * q + 3) b v
          have hp_le := pow2_mono (show s.length - 1 ≤ s.length from by omega)
          simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 10 = 3 * (4 * q + 5) + 3 := by omega
        rw [hm] at h4
        have h5 := qb_to_E_sweep (4 * q + 5) 3 (b :: v) ([0, 0] +> rdata s)
        have h_rep : List.replicate (4 * q + 5 + 1) false ++ (true :: b :: v) =
            false :: false :: (List.replicate (4 * q + 4) false ++ (true :: b :: v)) := by
          rw [show 4 * q + 5 + 1 = (4 * q + 4).succ.succ from by omega]; rfl
        rw [h_rep] at h5
        have h6 := e_end_rem2 (false :: (List.replicate (4 * q + 4) false ++ (true :: b :: v)))
          ([1, 0, 0] +> rdata s)
        rcases s with _ | ⟨c'', s''⟩
        · have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 4) false
            ++ (true :: b :: v))) ([1, 0, 0] +> rdata []) =
              segEvalCfg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: b :: v)), [true]) := by
            simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1,
              append_cons, append_nil, z00]
          rw [h_cfg] at h6
          refine reachesRes_leaf (zPt h1 (zPt h2 (zPt h3 (zPt h4 (zPt h5 h6))))) ?_
          refine validSeg_mk .modeP0 false (List.replicate (4 * q + 4) false ++ (true :: b :: v))
            [true] ?_ ?_ rfl ?_
          · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
          · simp only [List.length_cons, List.length_nil, List.length_append,
              List.length_replicate];
            omega
          · have hr := rem_rep_false_true_cons (4 * q + 4) b v
            simp only [capExp, List.length_cons, List.length_nil] at hv_ge ⊢; omega
        · refine reachesRes_leaf (s' := (.modeP100, false :: false
            :: (List.replicate (4 * q + 4) false ++ (true :: b :: v)), c'' :: s''))
            (zPt h1 (zPt h2 (zPt h3 (zPt h4 (zPt h5 h6))))) ?_
          refine validSeg_mk .modeP100 false (List.replicate (4 * q + 4) false ++ (true :: b :: v))
            (c'' :: s'') ?_ ?_ hs_ntz ?_
          · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
          · simp only [List.length_append, List.length_replicate, List.length_cons,
              hv_len] at hz_len ⊢;
            omega
          · have hr := rem_rep_false_true_cons (4 * q + 4) b v
            simp only [capExp]; omega

private theorem modeP0_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP0 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP0, false :: b :: u, z))
      (nextSeg .modeP0 b u z) := by
  rcases exists_split_noTrailZero hntz with rfl | ⟨k, s, rfl, hs_ntz⟩
  · simp only [capExp, List.length_nil, Nat.pow_zero] at hcap
    have h_in : segEvalCfg (.modeP0, false :: b :: u, []) =
        Conf (false :: b :: u) ([0, 0, 0] +> rdataOn [false] default) := by
      simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd0, append_cons,
        append_nil, z00]
    have h1 := step_inc_on b u [false] default hcap (by simp [rem])
    rw [← h_in] at h1
    refine reachesRes_leaf (s' := (.modeP3, false :: b :: incB u, [true])) h1 ?_
    refine validSeg_mk .modeP3 b (incB u) [true] ?_ ?_ rfl (by simp [capExp])
    · rw [length_incB u hcap]; omega
    · rw [length_incB u hcap]; simp only [List.length_cons, List.length_nil]; omega
  · rcases k with _ | k'
    · -- k = 0: z = true :: s
      simp only [List.replicate, List.nil_append, capExp, List.length_cons,
        Nat.pow_succ] at hz_len hcap ⊢
      have hp_s := pow2_pos s.length
      have h1 := tr_1000_to_D (data (false :: b :: u)) (rdata s)
      have h2 := cInc_wrap b u ([1, 0] +> rdata s) (by omega)
      refine reachesRes_leaf (s' := (.modeP0010, false :: b :: incB u, s)) (zPt h1 h2) ?_
      refine validSeg_mk .modeP0010 b (incB u) s ?_ ?_ hs_ntz ?_
      · rw [length_incB u (by omega)]; omega
      · rw [length_incB u (by omega)]; omega
      · have hr := rem_incB u (by omega)
        have hp_le := pow2_mono (show s.length - 1 ≤ s.length from by omega)
        simp only [capExp]; split_ifs <;> omega
    · -- k = k' + 1: z = 0^{k'+1} ++ 1 :: s
      have hp_ge4 : 4 ≤ 2 ^ (k' + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos k'; omega
      have hp_s := pow2_pos s.length
      have h_zlen : (List.replicate (k' + 1) false ++ true :: s).length = k' + 2 + s.length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hcap_val : 2 ^ (k' + 2) * 2 ^ s.length ≤ rem u := by
        simp only [capExp, h_zlen] at hcap
        rw [Nat.pow_add 2 (k' + 2) s.length] at hcap
        exact hcap
      have hu_cnt : 2 ^ (k' + 2) - 1 ≤ rem u := by
        have hm : 2 ^ (k' + 2) * 1 ≤ 2 ^ (k' + 2) * 2 ^ s.length := Nat.mul_le_mul_left _ hp_s
        omega
      have h_pow_k1 : 2 ^ (k' + 2) = 2 ^ (k' + 1) + 2 ^ (k' + 1) := by
        rw [show k' + 2 = (k' + 1) + 1 from by omega, Nat.pow_succ]; omega
      have h_in : segEvalCfg (.modeP0, false :: b :: u, List.replicate (k' + 1) false ++ true :: s)
        =
          Conf (false :: b :: u) (([0] : zF) ^ (4 * k' + 4) +> ([1, 0, 0, 0] +> rdata s)) := by
        simp only [segEvalCfg, modePfx, append_nil, rdata, rdataOn_append, ← zeros_4k_rdataOn,
          rdataOn_cons, rblock, rd1]
        rw [show 4 * (k' + 1) = 4 * k' + 4 from by omega]
      have h1 := count_4plus4k k' b u ([1, 0, 0, 0] +> rdata s) (by omega)
      rw [← h_in] at h1
      set u1 := iterInc (2 ^ (k' + 1) - 1) u
      have hu1_rem : rem u1 = rem u - (2 ^ (k' + 1) - 1) := rem_iterInc _ u (by omega)
      have h_l1 : ([1] ^ (4 * k' + 4) +> ([1, 1] +> data (false :: b :: u1))) =
          [1, 1] +> (([1] : zF) ^ (4 * k' + 4) +> data (false :: b :: u1)) := by
        rw [ones_add2, ones_split2]
      rw [h_l1] at h1
      have h2 := tr_1000_to_D (([1] : zF) ^ (4 * k' + 4) +> data (false :: b :: u1)) (rdata s)
      have h3 := sweep_D (4 * k' + 4) (data (false :: b :: u1)) ([0, 0, 0, 0, 1, 0] +> rdata s)
      have h_r3 : ([0] : zF) ^ (4 * k' + 4) +> ([0, 0, 0, 0, 1, 0] +> rdata s) =
          [0, 0, 0, 0] +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) := by
        have h_4 : [0, 0, 0, 0, 1, 0] +> rdata s = ([0] : zF) ^ 4 +> ([1, 0] +> rdata s) := rfl
        rw [h_4, ← zPar [0] (4 * k' + 4) 4, show 4 * k' + 4 + 4 = 4 + (4 * k' + 4) from by omega,
            zPar [0] 4 (4 * k' + 4)]; rfl
      rw [h_r3] at h3
      have h4 := cInc_wrap b u1 (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) (by omega)
      have h_inc1 : incB u1 = iterInc (2 ^ (k' + 1)) u := by
        have hm_eq : 2 ^ (k' + 1) = (2 ^ (k' + 1) - 1).succ := by omega
        rw [hm_eq]; rfl
      have h_r4 : [0, 0] +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) =
          ([0] : zF) ^ (4 * k' + 4) +> ([0, 0, 1, 0] +> rdata s) := by
        have h_2 : [0, 0] +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) =
            ([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) := rfl
        rw [h_2, ← zPar [0] 2 (4 * k' + 4), show 2 + (4 * k' + 4) = (4 * k' + 4) + 2 from by omega,
            zPar [0] (4 * k' + 4) 2]; rfl
      rw [h_inc1, h_r4] at h4
      have hu2_rem := rem_iterInc (2 ^ (k' + 1)) u (by omega)
      have h5 := count_4plus4k k' b (iterInc (2 ^ (k' + 1)) u) ([0, 0, 1, 0] +> rdata s) (by omega)
      rw [← iterInc_add, show 2 ^ (k' + 1) - 1 + 2 ^ (k' + 1) = 2 ^ (k' + 2) - 1 from by
        omega] at h5
      set v0 := iterInc (2 ^ (k' + 2) - 1) u
      have h_l5 : ([1] ^ (4 * k' + 4) +> ([1, 1] +> data (false :: b :: v0))) =
          ([1] : zF) ^ (4 * k' + 6) +> data (false :: b :: v0) := ones_add2 _ _
      rw [h_l5] at h5
      rw [show nextSeg .modeP0 b u (List.replicate (k' + 1) false ++ true :: s)
        = p0PostCountNext k' b v0 s from by
        dsimp only [nextSeg]; rw [splitNtz_rep_false_true]]
      refine reachesRes_trans (zPt h1 (zPt (z02 h2 h3) (zPt h4 h5))) ?_
      refine p0_post_count k' b v0 s ?_ ?_ hs_ntz ?_
      · rw [length_iterInc _ u hu_cnt]; omega
      · rw [length_iterInc _ u hu_cnt]; omega
      · rw [rem_iterInc _ u hu_cnt]
        rcases s with _ | ⟨c_hd, s_tl⟩
        · simp only [List.length_nil, Nat.pow_zero] at hcap_val ⊢; omega
        · have hs_ge2 : 2 ≤ 2 ^ (c_hd :: s_tl).length := by
            simp only [List.length_cons, Nat.pow_succ]; have := pow2_pos s_tl.length; omega
          have := mul_ge_add_of_ge_two (by omega : 2 ≤ 2 ^ (k' + 2)) hs_ge2
          omega

private theorem modeP100_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (hntz : NoTrailZero z) (hcap : capExp .modeP100 z ≤ rem u) :
    ReachesRes (segEvalCfg (.modeP100, false :: b :: u, z))
      (nextSeg .modeP100 b u z) := by
  rcases exists_split_noTrailZero hntz with rfl | ⟨k, s, rfl, hs_ntz⟩
  · simp only [capExp, List.length_nil, Nat.pow_zero] at hcap
    have h_in : segEvalCfg (.modeP100, false :: b :: u, []) = Conf (false :: b :: u)
      ([1, 0] +> rdata []) := by
      simp only [segEvalCfg, modePfx, rdata, rdataOn_nil, append_cons, append_nil, z00]
    have h1 := step_10 b u [] hcap
    rw [← h_in] at h1
    refine reachesRes_leaf (s' := (.modeP2, false :: b :: incB u, [true])) h1 ?_
    refine validSeg_mk .modeP2 b (incB u) [true] ?_ ?_ rfl (by simp [capExp])
    · rw [length_incB u hcap]; omega
    · rw [length_incB u hcap]; simp only [List.length_cons, List.length_nil]; omega
  · rcases k with _ | k'
    · -- k = 0: z = true :: s
      simp only [List.replicate, List.nil_append, capExp, List.length_cons,
        Nat.pow_succ] at hz_len hcap ⊢
      have hp_s := pow2_pos s.length
      have h1 : (segEvalCfg (.modeP100, false :: b :: u, true :: s)) [target_tm]⊢⁺
          (data (false :: b :: u) <{{Q_D}} ([0, 0, 0, 0] +> ([1, 1, 0, 0, 0] +> rdata s))) := by
        simp only [segEvalCfg, modePfx]; execN 11
      have h2 := cInc_wrap b u ([1, 1, 0, 0, 0] +> rdata s) (by omega)
      have h3 : (Conf (false :: b :: incB u) ([0, 0, 1, 1, 0, 0, 0] +> rdata s)) [target_tm]⊢⁺
          segEvalCfg (.modeP0010, false :: true :: b :: incB u, s) := by
        simp only [segEvalCfg, modePfx]; execN 35
      refine reachesRes_leaf (zPt h1 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP0010 true (b :: incB u) s ?_ ?_ hs_ntz ?_
      · simp only [List.length_cons, length_incB u (by omega)]; omega
      · simp only [List.length_cons, length_incB u (by omega)]; omega
      · have hr := rem_incB u (by omega)
        have hrc := rem_cons_ge b (incB u)
        have hp_le := pow2_mono (show s.length - 1 ≤ s.length from by omega)
        simp only [capExp]; split_ifs <;> omega
    · -- k = k' + 1: z = 0^{k'+1} ++ 1 :: s
      have hp_ge4 : 4 ≤ 2 ^ (k' + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos k'; omega
      have hp_k1 := pow2_pos (k' + 1)
      have hp_s := pow2_pos s.length
      have h_pow_k1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by
        rw [show k' + 2 = (k' + 1) + 1 from by omega, Nat.pow_succ]; omega
      have h_zlen : (List.replicate (k' + 1) false ++ true :: s).length = k' + 2 + s.length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hcap_val : 2 ^ (k' + 2) * 2 ^ s.length ≤ rem u := by
        simp only [capExp, h_zlen] at hcap
        rw [Nat.pow_add 2 (k' + 2) s.length] at hcap
        exact hcap
      have hu_cnt : 2 ^ (k' + 1) ≤ rem u := by
        have hm : 2 ^ (k' + 2) * 1 ≤ 2 ^ (k' + 2) * 2 ^ s.length := Nat.mul_le_mul_left _ hp_s
        omega
      have h1 : (segEvalCfg (.modeP100, false :: b :: u, List.replicate (k' + 1) false ++ true
        :: s)) [target_tm]⊢⁺
          (data (false :: b :: u) <{{Q_D}} ([0, 0, 0, 0] +> ([1, 0, 0, 0,
            0] +> rdata (List.replicate k' false ++ true :: s)))) := by
        simp only [segEvalCfg, modePfx, List.replicate_succ, List.cons_append]; execN 11
      have h2 := cInc_wrap b u ([1, 0, 0, 0, 0] +> rdata (List.replicate k' false ++ true :: s)) (by
        omega)
      have h3 : (Conf (false :: b :: incB u) ([0, 0, 1, 0, 0, 0, 0] +> rdata
        (List.replicate k' false ++ true :: s))) [target_tm]⊢⁺
          Conf (false :: true :: (b :: incB u)) ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * k') +>
            ([1, 0, 0, 0] +> rdata s))) := by
        rw [show rdata (List.replicate k' false ++ true :: s) = ([0] : zF) ^ (4 * k') +>
          ([1, 0, 0, 0] +> rdata s) from by
          rw [rdata, rdataOn_append, ← zeros_4k_rdataOn]; rfl]
        execN 35
      set u_cur := b :: incB u
      have hu_cur_rem : 2 * (rem u - 1) ≤ rem u_cur := by
        have hrc := rem_cons_ge b (incB u)
        rw [rem_incB u (by omega)] at hrc
        exact hrc
      have h_mid : (Conf (false :: true :: u_cur) ([0, 0, 0, 1] +>
        (([0] : zF) ^ (4 * k') +> ([1, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 6) +> data (false :: true :: iterInc (2 ^ (k' + 1) - 2) u_cur))
            {{Q_A}}> ([1, 0, 0, 0] +> rdata s)) := by
        rcases k' with _ | d
        · simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, iterInc]
          exact tr_A_0001 ([1, 1] +> data (false :: true :: u_cur)) ([1, 0, 0, 0] +> rdata s)
        · have hp_d4 : 4 ≤ 2 ^ (d + 2) := by
            rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos d; omega
          have hp_d2 : 2 ≤ 2 ^ (d + 2) := by omega
          have hu_cnt_d : 2 ^ (d + 2) ≤ rem u := by
            simpa only [show d + 1 + 1 = d + 2 from rfl] using hu_cnt
          have h_m1 : (Conf (false :: true :: u_cur) ([0, 0, 0, 1] +>
            (([0] : zF) ^ (4 * (d + 1)) +> ([1, 0, 0, 0] +> rdata s)))) [target_tm]⊢⁺
              (([1, 1, 1, 1, 1, 1] +> data (false :: true :: u_cur)) {{Q_A}}>
                ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> ([1, 0, 0, 0] +> rdata s)))) := by
            rw [show 4 * (d + 1) = 4 + 4 * d from by omega, zPar [0] 4 (4 * d)]
            exact tr_A_0001 ([1, 1] +> data (false :: true :: u_cur))
              ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * d) +> ([1, 0, 0, 0] +> rdata s)))
          have h_m2 := tr_A_0000 (([1] : zF) ^ 6 +> data (false :: true :: u_cur))
            (([0] : zF) ^ (4 * d) +> ([1, 0, 0, 0] +> rdata s))
          have h_m3 := sweep_D 6 (data (false :: true :: u_cur)) ([0, 0, 0,
            1] +> (([0] : zF) ^ (4 * d) +> ([1, 0, 0, 0] +> rdata s)))
          have h_mr3 : ([0] : zF) ^ 6 +> ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * d) +>
            ([1, 0, 0, 0] +> rdata s))) =
              [0, 0, 0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +>
                ([1, 0, 0, 0] +> rdata s)))) := rfl
          rw [h_mr3] at h_m3
          have h_m4 := cInc_wrap true u_cur (([0] : zF) ^ 5 +> ([1] +>
            (([0] : zF) ^ (4 * d) +> ([1, 0, 0, 0] +> rdata s)))) (by omega)
          have h_mr4 : [0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * d) +>
            ([1, 0, 0, 0] +> rdata s)))) =
              ([0] : zF) ^ (4 * 1 + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +>
                ([1, 0, 0, 0] +> rdata s))) := rfl
          rw [h_mr4] at h_m4
          have h_ru_cur1 := rem_incB u_cur (by omega)
          have h_m5 := loop_4m3 d 1 true (incB u_cur) ([1, 0, 0, 0] +> rdata s) (by
            rw [show 1 + d + 1 = d + 2 from by omega]; simp only [Nat.pow_one]; omega)
          have h_exp : iterInc (2 ^ (1 + d + 1) - 2 ^ 1 - 1) (incB u_cur)
            = iterInc (2 ^ (d + 1 + 1) - 2) u_cur := by
            have hm_eq : 2 ^ (d + 1 + 1) - 2 = (2 ^ (1 + d + 1) - 2 ^ 1 - 1) + 1 := by
              rw [show 1 + d + 1 = d + 2 from by omega, show d + 1 + 1 = d + 2 from by omega]
              simp only [Nat.pow_one]; omega
            rw [hm_eq, iterInc_add]; rfl
          rw [h_exp, show 4 * (1 + d) + 6 = 4 * (d + 1) + 6 from by omega] at h_m5
          exact zPt h_m1 (zPt (z02 h_m2 h_m3) (zPt h_m4 h_m5))
      have h_l_mid : ([1] : zF) ^ (4 * k' + 6) +> data (false :: true
        :: iterInc (2 ^ (k' + 1) - 2) u_cur) =
          [1, 1] +> (([1] : zF) ^ (4 * k' + 4) +> data (false :: true
            :: iterInc (2 ^ (k' + 1) - 2) u_cur)) :=
        ones_split2 (4 * k' + 4) _
      rw [h_l_mid] at h_mid
      have h4 := tr_1000_to_D (([1] : zF) ^ (4 * k' + 4) +> data (false :: true
        :: iterInc (2 ^ (k' + 1) - 2) u_cur)) (rdata s)
      have h5 := sweep_D (4 * k' + 4) (data (false :: true :: iterInc (2 ^ (k' + 1) - 2) u_cur))
        ([0, 0, 0, 0, 1, 0] +> rdata s)
      have h_r5 : ([0] : zF) ^ (4 * k' + 4) +> ([0, 0, 0, 0, 1, 0] +> rdata s) =
          [0, 0, 0, 0] +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) := by
        have h_4 : [0, 0, 0, 0, 1, 0] +> rdata s = ([0] : zF) ^ 4 +> ([1, 0] +> rdata s) := rfl
        rw [h_4, ← zPar [0] (4 * k' + 4) 4, show 4 * k' + 4 + 4 = 4 + (4 * k' + 4) from by omega,
            zPar [0] 4 (4 * k' + 4)]; rfl
      rw [h_r5] at h5
      have h_ru_mid := rem_iterInc (2 ^ (k' + 1) - 2) u_cur (by omega)
      have h6 := cInc_wrap true (iterInc (2 ^ (k' + 1) - 2) u_cur)
        (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) (by omega)
      have h_r6 : [0, 0] +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) =
          ([0] : zF) ^ (4 * k' + 4) +> ([0, 0, 1, 0] +> rdata s) := by
        have h_2 : [0, 0] +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) =
            ([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * k' + 4) +> ([1, 0] +> rdata s)) := rfl
        rw [h_2, ← zPar [0] 2 (4 * k' + 4), show 2 + (4 * k' + 4) = (4 * k' + 4) + 2 from by omega,
            zPar [0] (4 * k' + 4) 2]; rfl
      have h_inc_mid : incB (iterInc (2 ^ (k' + 1) - 2) u_cur) = iterInc
        (2 ^ (k' + 1) - 1) u_cur := by
        rcases k' with _ | d
        · simp [iterInc]
        · have hd2 : 2 ≤ 2 ^ (d + 1 + 1) := by rw [Nat.pow_succ]; have := pow2_pos (d + 1); omega
          have hm_eq : 2 ^ (d + 1 + 1) - 1 = (2 ^ (d + 1 + 1) - 2).succ := by omega
          rw [hm_eq]; rfl
      rw [h_inc_mid, h_r6] at h6
      have h_ru_mid2 := rem_iterInc (2 ^ (k' + 1) - 1) u_cur (by omega)
      have h7 := count_4plus4k k' true (iterInc (2 ^ (k' + 1) - 1) u_cur) ([0, 0, 1, 0] +> rdata s)
        (by omega)
      have h_inc1 : iterInc (2 ^ (k' + 1) - 1) (incB u) = iterInc (2 ^ (k' + 1)) u := by
        have hm_eq : 2 ^ (k' + 1) = (2 ^ (k' + 1) - 1) + 1 := by omega
        rw [hm_eq, iterInc_add]; rfl
      have h_tot : iterInc (2 ^ (k' + 1) - 1) (iterInc (2 ^ (k' + 1) - 1) u_cur) = b
        :: iterInc (2 ^ (k' + 1)) u := by
        rw [← iterInc_add, show (2 ^ (k' + 1) - 1) + (2 ^ (k' + 1) - 1)
          = 2 * (2 ^ (k' + 1) - 1) from by omega,
            iterInc_two_mul_cons, h_inc1]
      have h_l7 : ([1] ^ (4 * k' + 4) +> ([1, 1] +> data (false :: true
        :: (b :: iterInc (2 ^ (k' + 1)) u)))) =
          ([1] : zF) ^ (4 * k' + 6) +> data (false :: true :: (b :: iterInc (2 ^ (k' + 1)) u)) :=
        ones_add2 _ _
      rw [h_tot, h_l7] at h7
      rw [show nextSeg .modeP100 b u (List.replicate (k' + 1) false ++ true :: s) =
          p0PostCountNext k' true (b :: iterInc (2 ^ (k' + 1)) u) s from by
        dsimp only [nextSeg]; rw [splitNtz_rep_false_true]]
      refine reachesRes_trans (zPt h1 (zPt h2 (zPt h3 (zPt h_mid (zPt (z02 h4 h5) (zPt h6 h7))))))
        ?_
      refine p0_post_count k' true (b :: iterInc (2 ^ (k' + 1)) u) s ?_ ?_ hs_ntz ?_
      · simp
      · simp only [List.length_cons, length_iterInc _ u hu_cnt]; omega
      · have hrc := rem_cons_ge b (iterInc (2 ^ (k' + 1)) u)
        rw [rem_iterInc _ u hu_cnt] at hrc
        have hm : 2 * (2 ^ (k' + 1) * 2 ^ s.length) ≤ rem u := by
          rw [← Nat.mul_assoc, ← h_pow_k1]; exact hcap_val
        have hm1 : 1 * 2 ^ s.length ≤ 2 ^ (k' + 1) * 2 ^ s.length := Nat.mul_le_mul_right _ hp_k1
        have hm2 : 2 ^ (k' + 1) * 1 ≤ 2 ^ (k' + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hp_s
        omega


private theorem p0_post_count_b0_false (k' : Nat) (v0 s : List Bool)
    (hv_len : 2 ≤ v0.length) (hs_len : s.length ≤ v0.length + 2)
    (hntz : NoTrailZero s) (hv_rem : 2 ^ s.length ≤ 4 * rem v0 + 4)
    (hnot : ¬(k' = 0 ∧ s = [] ∧ rem v0 = 0)) :
    ReachesRes ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) {{Q_A}}>
      ([0, 0, 1, 0] +> rdata s))
      (p0PostCountNext k' false v0 s) := by
  have hmod : k' = 3 * (k' / 3) ∨ k' = 3 * (k' / 3) + 1 ∨ k' = 3 * (k' / 3) + 2 := by omega
  set q := k' / 3
  rcases s with _ | ⟨c, s'⟩
  · -- s = []
    have h_r0 : [0, 0, 1, 0] +> rdata [] = [0, 0, 1, 0, 0, 0, 0, 0] +> (default : zB) := by
      simp only [rdata, rdataOn_nil, append_cons, append_nil, z00]
    rw [h_r0]
    have h_l_split : ([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0) =
        [1, 1] +> (([1] : zF) ^ (4 * k' + 4) +> data (false :: false :: v0)) := by
      rw [show 4 * k' + 6 = 2 + (4 * k' + 4) from by omega, zPar [1] 2 (4 * k' + 4)]; rfl
    have h_s0 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) {{Q_A}}>
      ([0, 0, 1, 0, 0, 0, 0, 0] +> (default : zB))) [target_tm]⊢⁺
        ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) <{{Q_B}}
          ([0, 1, 1] +> ([0, 0, 0, 1, 0] +> (default : zB)))) := by
      rw [h_l_split]; execN 21
    rcases hmod with hk' | hk' | hk'
    · have hm : 4 * k' + 6 = 3 * (4 * q + 1) + 3 := by omega
      rw [hm] at h_s0 ⊢
      have h2 := qb_to_E_sweep (4 * q + 1) 3 (false :: v0) ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 1 + 1) false ++ (true :: false :: v0) =
          false :: false :: (List.replicate (4 * q) false ++ (true :: false :: v0)) := by
        rw [show 4 * q + 1 + 1 = (4 * q).succ.succ from by omega]; rfl
      rw [h_rep] at h2
      have h3 := e_end_rem2 (false :: (List.replicate (4 * q) false ++ (true :: false :: v0)))
        ([1, 0, 0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q) false ++ (true :: false :: v0)))
        ([1, 0, 0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP0, false :: false :: (List.replicate (4 * q) false
            ++ (true :: false :: v0)), [true, true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h3
      refine reachesRes_leaf (zPt h_s0 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP0 false (List.replicate (4 * q) false ++ (true :: false :: v0))
        [true, true] ?_ ?_ rfl ?_
      · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      · simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate];
        omega
      · have hr := rem_rep_false_true_false_cons (4 * q) v0
        have hp_q := pow2_pos (4 * q)
        rcases q with _ | q'
        · have hk0 : k' = 0 := by omega
          have hr_pos : 0 < rem v0 := Nat.pos_of_ne_zero (fun hr0 => hnot ⟨hk0, rfl, hr0⟩)
          have hm : 1 * 6 ≤ 2 ^ (4 * 0) * (4 * rem v0 + 2) := Nat.mul_le_mul hp_q (by omega)
          simp only [capExp, List.length_cons, List.length_nil]; omega
        · have hp_16 : 16 ≤ 2 ^ (4 * (q' + 1)) := by
            have := pow2_mono (show 4 ≤ 4 * (q' + 1) from by omega)
            omega
          have hm : 16 * 2 ≤ 2 ^ (4 * (q' + 1)) * (4 * rem v0 + 2) := Nat.mul_le_mul hp_16 (by
            omega)
          simp only [capExp, List.length_cons, List.length_nil]; omega
    · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
      rw [hm] at h_s0 ⊢
      have h2 := qb_to_E_sweep (4 * q + 3) 1 (false :: v0) ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 3 + 1) false ++ (true :: false :: v0) =
          false :: false :: (List.replicate (4 * q + 2) false ++ (true :: false :: v0)) := by
        rw [show 4 * q + 3 + 1 = (4 * q + 2).succ.succ from by omega]; rfl
      rw [h_rep] at h2
      have h3 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: false :: v0))
        ([0, 0, 1, 0] +> default)
      refine reachesRes_leaf (s' := (.modeP0010, false :: true :: (List.replicate (4 * q + 2) false
        ++ (true :: false :: v0)), [])) (zPt h_s0 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP0010 true (List.replicate (4 * q + 2) false ++ (true :: false :: v0))
        [] ?_ (by simp) trivial (by simp [capExp])
      simp only [List.length_append, List.length_replicate, List.length_cons]; omega
    · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
      rw [hm] at h_s0 ⊢
      have h2 := qb_to_E_sweep (4 * q + 4) 2 (false :: v0) ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: false :: v0) =
          false :: false :: (List.replicate (4 * q + 3) false ++ (true :: false :: v0)) := by
        rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
      rw [h_rep] at h2
      have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: false :: v0)))
        ([0, 0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 3) false
        ++ (true :: false :: v0))) ([0, 0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP3, false :: false :: (List.replicate (4 * q + 3) false
            ++ (true :: false :: v0)), [true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h3
      refine reachesRes_leaf (zPt h_s0 (zPt h2 h3)) ?_
      refine validSeg_mk .modeP3 false (List.replicate (4 * q + 3) false ++ (true :: false :: v0))
        [true] ?_ ?_ rfl (by simp [capExp])
      · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      · simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate];
        omega
  · -- s = c :: s'
    have hntz' : NoTrailZero s' := noTrailZero_tail hntz
    have hp_s : 1 ≤ 2 ^ s'.length := pow2_pos s'.length
    simp only [List.length_cons, Nat.pow_succ] at hs_len hv_rem
    have h_l_split : ([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0) =
        [1, 1] +> (([1] : zF) ^ (4 * k' + 4) +> data (false :: false :: v0)) := by
      rw [show 4 * k' + 6 = 2 + (4 * k' + 4) from by omega, zPar [1] 2 (4 * k' + 4)]; rfl
    cases c
    · -- s = false :: s'
      have h_s0 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) {{Q_A}}>
        ([0, 0, 1, 0] +> rdata (false :: s'))) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) <{{Q_B}}
            ([0, 1, 1] +> ([0, 0, 0, 1, 0] +> rdata s'))) := by
        rw [h_l_split]; execN 21
      rcases hmod with hk' | hk' | hk'
      · have hm : 4 * k' + 6 = 3 * (4 * q + 1) + 3 := by omega
        rw [hm] at h_s0 ⊢
        have h2 := qb_to_E_sweep (4 * q + 1) 3 (false :: v0) ([0, 0, 0, 1, 0] +> rdata s')
        set u_mid := List.replicate (4 * q) false ++ (true :: false :: v0)
        have h_rep : List.replicate (4 * q + 1 + 1) false ++ (true :: false :: v0) = false :: false
          :: u_mid := by
          rw [show 4 * q + 1 + 1 = (4 * q).succ.succ from by omega]; rfl
        rw [h_rep] at h2
        have h3 := e_end_rem2 (false :: u_mid) ([1, 0, 0, 0, 1, 0] +> rdata s')
        have hu_mid_eq := rem_rep_false_true_false_cons (4 * q) v0
        change 2 ^ (4 * q) * (4 * rem v0 + 2) + (2 ^ (4 * q) - 1) = rem u_mid at hu_mid_eq
        have hp_q := pow2_pos (4 * q)
        have hu_mid_ge : 4 * rem v0 + 2 ≤ rem u_mid := by
          have hm_q : 1 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q) * (4 * rem v0 + 2) :=
            Nat.mul_le_mul_right _ hp_q
          omega
        have h4 := tr_1000_to_D (data (false :: false :: u_mid)) ([1, 0] +> rdata s')
        have h5 := cInc_wrap false u_mid ([1, 0, 1, 0] +> rdata s') (by omega)
        have h6 : (Conf (false :: false :: incB u_mid) ([0, 0, 1, 0, 1, 0] +> rdata s'))
          [target_tm]⊢⁺
            (([1, 0] +> ([1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] +> data (incB u_mid)))
              {{Q_C}}> rdata s') := by execN 20
        have h7 := qc_inc_rdata ([1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] +> data (incB u_mid)) s'
        have h8 : ((([1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1] +> data (incB u_mid)) <{{Q_B}}
          ([0, 1] +> rdata (incB s')))) [target_tm]⊢⁺
            segEvalCfg (.modeP0, false :: false :: true :: false :: incB u_mid, incB s') := by
          simp only [segEvalCfg, modePfx, append_nil]; execN 29
        refine reachesRes_leaf (zPt h_s0 (zPt h2 (zPt h3 (zPt h4 (zPt h5 (zPt h6 (zPt h7 h8)))))))
          ?_
        refine validSeg_mk .modeP0 false (true :: false :: incB u_mid) (incB s') ?_ ?_
          (noTrailZero_incB hntz') ?_
        · simp only [List.length_cons]; omega
        · have hl_inc := length_incB_le s'
          have hl_umid := length_incB u_mid (by omega)
          simp only [List.length_cons, hl_umid, u_mid, List.length_append, List.length_replicate];
          omega
        · have hr_inc := rem_incB u_mid (by omega)
          have hp_inc := pow2_length_incB_le s'
          simp only [capExp, rem]; omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
        rw [hm] at h_s0 ⊢
        have h2 := qb_to_E_sweep (4 * q + 3) 1 (false :: v0) ([0, 0, 0, 1, 0] +> rdata s')
        have h_rep : List.replicate (4 * q + 3 + 1) false ++ (true :: false :: v0) =
            false :: false :: (List.replicate (4 * q + 2) false ++ (true :: false :: v0)) := by
          rw [show 4 * q + 3 + 1 = (4 * q + 2).succ.succ from by omega]; rfl
        rw [h_rep] at h2
        have h3 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: false :: v0))
          ([0, 0, 1, 0] +> rdata s')
        refine reachesRes_leaf (s' := (.modeP0010, false :: true :: (List.replicate
          (4 * q + 2) false ++ (true :: false :: v0)), s')) (zPt h_s0 (zPt h2 h3)) ?_
        refine validSeg_mk .modeP0010 true (List.replicate (4 * q + 2) false
          ++ (true :: false :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_false_cons (4 * q + 2) v0
          have hp_d : 4 ≤ 2 ^ (4 * q + 2) := pow2_mono (show 2 ≤ 4 * q + 2 from by omega)
          have hm_d : 4 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q + 2) * (4 * rem v0 + 2) :=
            Nat.mul_le_mul_right _ hp_d
          have hp_le := pow2_mono (show s'.length - 1 ≤ s'.length from by omega)
          simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
        rw [hm] at h_s0 ⊢
        have h2 := qb_to_E_sweep (4 * q + 4) 2 (false :: v0) ([0, 0, 0, 1, 0] +> rdata s')
        have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: false :: v0) =
            false :: false :: (List.replicate (4 * q + 3) false ++ (true :: false :: v0)) := by
          rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
        rw [h_rep] at h2
        have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: false :: v0)))
          ([0, 0, 0, 1, 0] +> rdata s')
        refine reachesRes_leaf (s' := (.modeP00010, false :: false
          :: (List.replicate (4 * q + 3) false ++ (true :: false :: v0)),
            s')) (zPt h_s0 (zPt h2 h3)) ?_
        refine validSeg_mk .modeP00010 false (List.replicate (4 * q + 3) false
          ++ (true :: false :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_false_cons (4 * q + 3) v0
          have hp_d : 8 ≤ 2 ^ (4 * q + 3) := pow2_mono (show 3 ≤ 4 * q + 3 from by omega)
          have hm_d : 8 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q + 3) * (4 * rem v0 + 2) :=
            Nat.mul_le_mul_right _ hp_d
          simp only [capExp]; split_ifs <;> omega
    · -- s = true :: s'
      have h_s1 : ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) {{Q_A}}>
        ([0, 0, 1, 0] +> rdata (true :: s'))) [target_tm]⊢⁺
          ((([1] : zF) ^ (4 * k' + 6) +> data (false :: false :: v0)) <{{Q_B}}
            ([0, 1, 1] +> ([1, 1, 1, 1, 0] +> rdata s'))) := by
        rw [h_l_split]; execN 39
      rcases hmod with hk' | hk' | hk'
      · have hm : 4 * k' + 6 = 3 * (4 * q + 2) + 0 := by omega
        rw [hm] at h_s1 ⊢
        have h2 := qb_to_E_sweep (4 * q + 2) 0 (false :: v0) ([1, 1, 1, 1, 0] +> rdata s')
        have h_e1 := tr_E_step (data (List.replicate (4 * q + 2 + 1) false
          ++ (true :: false :: v0))) ([1, 0] +> rdata s')
        have h_d1 : [0, 1, 1] +> data (List.replicate (4 * q + 2 + 1) false
          ++ (true :: false :: v0)) =
            data (false :: false :: (List.replicate (4 * q + 2) false
              ++ (true :: false :: v0))) := by
          rw [show 4 * q + 2 + 1 = (4 * q + 2).succ from by omega]; rfl
        rw [h_d1] at h_e1
        have h3 := e_end_rem1 (List.replicate (4 * q + 2) false ++ (true :: false :: v0)) (rdata s')
        refine reachesRes_leaf (s' := (.modeP0, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: false :: v0)), s')) (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
        refine validSeg_mk .modeP0 true (List.replicate (4 * q + 2) false
          ++ (true :: false :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_false_cons (4 * q + 2) v0
          have hp_d : 4 ≤ 2 ^ (4 * q + 2) := pow2_mono (show 2 ≤ 4 * q + 2 from by omega)
          have hm_d : 4 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q + 2) * (4 * rem v0 + 2) :=
            Nat.mul_le_mul_right _ hp_d
          simp only [capExp]; omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 3) + 1 := by omega
        rw [hm] at h_s1 ⊢
        have h2 := qb_to_E_sweep (4 * q + 3) 1 (false :: v0) ([1, 1, 1, 1, 0] +> rdata s')
        have h_e1 := tr_E_step (data (List.replicate (4 * q + 3 + 1) false
          ++ (true :: false :: v0))) ([1, 1, 0] +> rdata s')
        have h_d1 : [0, 1, 1] +> data (List.replicate (4 * q + 3 + 1) false
          ++ (true :: false :: v0)) =
            data (false :: false :: (List.replicate (4 * q + 3) false
              ++ (true :: false :: v0))) := by
          rw [show 4 * q + 3 + 1 = (4 * q + 3).succ from by omega]; rfl
        rw [h_d1] at h_e1
        have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false ++ (true :: false :: v0)))
          ([0] +> rdata s')
        refine reachesRes_leaf (s' := (.modeP1, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: false :: v0)), s')) (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
        refine validSeg_mk .modeP1 false (List.replicate (4 * q + 3) false
          ++ (true :: false :: v0)) s' ?_ ?_ hntz' ?_
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        · have hr := rem_rep_false_true_false_cons (4 * q + 3) v0
          have hp_d : 8 ≤ 2 ^ (4 * q + 3) := pow2_mono (show 3 ≤ 4 * q + 3 from by omega)
          have hm_d : 8 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q + 3) * (4 * rem v0 + 2) :=
            Nat.mul_le_mul_right _ hp_d
          have hp_le := pow2_mono (show s'.length - 1 ≤ s'.length from by omega)
          simp only [capExp]; split_ifs <;> omega
      · have hm : 4 * k' + 6 = 3 * (4 * q + 4) + 2 := by omega
        rw [hm] at h_s1 ⊢
        have h2 := qb_to_E_sweep (4 * q + 4) 2 (false :: v0) ([1, 1, 1, 1, 0] +> rdata s')
        have h_e1 := tr_E_step (data (List.replicate (4 * q + 4 + 1) false
          ++ (true :: false :: v0))) ([1, 1, 1, 0] +> rdata s')
        have h_d1 : [0, 1, 1] +> data (List.replicate (4 * q + 4 + 1) false
          ++ (true :: false :: v0)) =
            data (false :: false :: (List.replicate (4 * q + 4) false
              ++ (true :: false :: v0))) := by
          rw [show 4 * q + 4 + 1 = (4 * q + 4).succ from by omega]; rfl
        rw [h_d1] at h_e1
        have h3 := e_end_rem2 (false :: (List.replicate (4 * q + 4) false ++ (true :: false :: v0)))
          ([1, 0] +> rdata s')
        rcases s' with _ | ⟨c'', s''⟩
        · have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 4) false
            ++ (true :: false :: v0))) ([1, 0] +> rdata []) =
              segEvalCfg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: false :: v0)), [true]) := by
            simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1,
              append_cons, append_nil, z00]
          rw [h_cfg] at h3
          refine reachesRes_leaf (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
          refine validSeg_mk .modeP0 false (List.replicate (4 * q + 4) false
            ++ (true :: false :: v0)) [true] ?_ ?_ rfl ?_
          · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
          · simp only [List.length_cons, List.length_nil, List.length_append,
              List.length_replicate];
            omega
          · have hr := rem_rep_false_true_false_cons (4 * q + 4) v0
            have hp_d : 16 ≤ 2 ^ (4 * q + 4) := pow2_mono (show 4 ≤ 4 * q + 4 from by omega)
            have hm_d : 16 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q + 4) * (4 * rem v0 + 2) :=
              Nat.mul_le_mul_right _ hp_d
            simp only [capExp, List.length_cons, List.length_nil]; omega
        · refine reachesRes_leaf (s' := (.modeP10, false :: false
            :: (List.replicate (4 * q + 4) false ++ (true :: false :: v0)),
              c'' :: s'')) (zPt h_s1 (zPt h2 (zPt h_e1 h3))) ?_
          refine validSeg_mk .modeP10 false (List.replicate (4 * q + 4) false
            ++ (true :: false :: v0)) (c'' :: s'') ?_ ?_ hntz' ?_
          · simp only [List.length_append, List.length_replicate, List.length_cons]; omega
          · simp only [List.length_append, List.length_replicate, List.length_cons] at hs_len ⊢;
            omega
          · have hr := rem_rep_false_true_false_cons (4 * q + 4) v0
            have hp_d : 16 ≤ 2 ^ (4 * q + 4) := pow2_mono (show 4 ≤ 4 * q + 4 from by omega)
            have hm_d : 16 * (4 * rem v0 + 2) ≤ 2 ^ (4 * q + 4) * (4 * rem v0 + 2) :=
              Nat.mul_le_mul_right _ hp_d
            simp only [capExp]; split_ifs <;> omega

set_option maxRecDepth 8192 in
private theorem special_n2_k0_zt_nil :
    ReachesRes (Conf [false, false, false, false] (rdata [false, true]))
      (.seg (.modeP0010, [false, false, false, true, true, true], [true])) := by
  have hstep : (Conf [false, false, false, false] (rdata [false, true])) [target_tm]⊢⁺
      segEvalCfg (.modeP0010, [false, false, false, true, true, true], [true]) :=
    chkPlusLR 337 0 0
      [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [0, 0, 0, 0, 1]
      [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [0, 0, 1, 0, 1]
  exact reachesRes_leaf hstep
    (validSeg_mk .modeP0010 false [false, true, true, true] [true] (by decide) (by decide) rfl (by
      decide))


set_option maxRecDepth 8192 in
private theorem post_n1a (n : Nat) (hn : 2 ≤ n) :
    ReachesRes (Conf (List.replicate (n + 3) false) ([0, 0, 0, 0] +>
      ([1, 0, 0] +> ([0] +> rdataOn (List.replicate (n - 2) true) ([1, 0, 0, 1] +> default)))))
      (postN1aNext n) := by
  rcases n with _ | _ | _ | _ | _ | d'
  · omega
  · omega
  · -- n = 2
    have hstep : (Conf (List.replicate 5 false) ([0, 0, 0, 0] +> ([1, 0,
      0] +> ([0] +> rdataOn [] ([1, 0, 0, 1] +> default))))) [target_tm]⊢⁺
        segEvalCfg (.modeP0, [false, false, false, false, true, false, true, true, false], []) :=
      chkPlusLR 287 0 0
        [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1]
        [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1,
          1] []
    exact reachesRes_leaf hstep
      (validSeg_mk .modeP0 false [false, false, true, false, true, true, false] [] (by decide) (by
        decide) trivial (by decide))
  · -- n = 3
    have hstep : (Conf (List.replicate 6 false) ([0, 0, 0, 0] +> ([1, 0,
      0] +> ([0] +> rdataOn [true] ([1, 0, 0, 1] +> default))))) [target_tm]⊢⁺
        segEvalCfg (.modeP100, [false, true, false, false, true, false, true, true, false, false],
          [true]) :=
      chkPlusLR 307 0 0
        [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [0, 0, 0, 0, 1, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 1]
        [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0,
          1, 1, 1] [1, 0, 0, 1]
    exact reachesRes_leaf hstep
      (validSeg_mk .modeP100 true [false, false, true, false, true, true, false, false] [true] (by
        decide) (by decide) rfl (by decide))
  · -- n = 4
    change ReachesRes (Conf (List.replicate 7 false) ([0, 0, 0, 0] +>
      ([1, 0, 0] +> ([0] +> rdataOn [true, true] ([1, 0, 0, 1] +> default))))) (postN1aNext 4)
    have h_in : Conf (List.replicate 7 false) ([0, 0, 0, 0] +> ([1, 0,
      0] +> ([0] +> rdataOn [true, true] ([1, 0, 0, 1] +> default)))) =
        Conf (List.replicate 7 false ++ []) ([0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
          0] +> ([1, 0, 0, 1] +> default)) := rfl
    rw [h_in]
    have h1 := shared_370 [] ([1, 0, 0, 1] +> default)
    have h2 : (Conf ([false, true, true, false, true, false, true, true, false, false, false] ++ [])
      ([0, 0, 1, 0] +> ([1, 0, 0, 1] +> default))) [target_tm]⊢⁺
        segEvalCfg (.modeP0, [false, true, false, true, true, true, false, true, false, true, true,
          false, false, false], []) :=
      chkPlusLR 78 0 0
        [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0,
          1, 1, 0, 1, 1, 1] [0, 0, 1, 0, 1, 0, 0, 1]
        [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1,
          1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] []
    refine reachesRes_leaf (zPt h1 h2) ?_
    exact validSeg_mk .modeP0 true [false, true, true, true, false, true, false, true, true, false,
      false, false] [] (by decide) (by decide) trivial (by decide)
  · -- n = d' + 5
    have h_l : List.replicate (d' + 5 + 3) false = List.replicate 7 false
      ++ List.replicate (d' + 1) false := by
      rw [show d' + 5 + 3 = 7 + (d' + 1) from by omega, List.replicate_add]
    have h_r : [0, 0, 0, 0] +> ([1, 0, 0] +> ([0] +> rdataOn (List.replicate (d' + 5 - 2) true)
      ([1, 0, 0, 1] +> default))) =
        [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] +> ([1, 0, 0, 0,
          1] +> (([0, 0, 0, 1] : zF) ^ d' +> ([0, 0, 1] +> default))) := by
      rw [show d' + 5 - 2 = 2 + (d' + 1) from by omega, List.replicate_add, rdataOn_append]
      simp only [List.replicate, rdataOn_cons, rblock, rd1, append_cons, append_nil]
      change [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] +> rdataOn
        (List.replicate (d' + 1) true) ([1, 0, 0, 1] +> default) = _
      have h_tr : rdataOn (List.replicate (d' + 1) true) ([1, 0, 0, 1] +> default) =
          [1, 0, 0, 0, 1] +> (([0, 0, 0, 1] : zF) ^ d' +> ([0, 0, 1] +> default)) := by
        rw [List.replicate_succ, rdataOn_cons, rblock, rd1]
        change [1] +> ([0, 0, 0] +> rdataOn (List.replicate d' true) ([1, 0, 0, 1] +> default)) = _
        rw [rdataOn_replicate_true, show ([0, 0, 0] +> ([1, 0, 0, 1] +> (default : zB))) = [0, 0, 0,
          1] +> ([0, 0, 1] +> default) from rfl,
            zPa1 [0, 0, 0, 1] d' ([0, 0, 1] +> default), zPsr [0, 0, 0,
              1] d' ([0, 0, 1] +> default)];
            rfl
      rw [h_tr]; rfl
    rw [h_l, h_r]
    set wt := List.replicate (d' + 1) false
    have h1 := shared_370 wt ([1, 0, 0, 0, 1] +> (([0, 0, 0, 1] : zF) ^ d' +>
      ([0, 0, 1] +> default)))
    have h2 := shared_56_to_426 wt (([0, 0, 0, 1] : zF) ^ d' +> ([0, 0, 1] +> default))
    set w_rest := [false, true, true, true, false, true, false, true, true, false, false, false]
      ++ wt
    have h_w426 : ([false, false, true, true, true, false, true, false, true, true, false, false,
      false] ++ wt) = false :: w_rest := rfl
    rw [h_w426] at h2
    have h3 : (Conf (false :: w_rest) ([1, 0, 1] +> (([0, 0, 0, 1] : zF) ^ d' +>
      ([0, 0, 1] +> default)))) [target_tm]⊢⁺
        ((([1] : zF) ^ 5 +> data (false :: w_rest)) {{Q_A}}> (([0, 0, 0, 1] : zF) ^ d' +>
          ([0, 0, 1] +> default))) := by execN 7
    have h4 := sweep_A_0001 d' (([1] : zF) ^ 5 +> data (false :: w_rest)) ([0, 0, 1] +> default)
    have h_l4 : ([1] ^ (4 * d') +> (([1] : zF) ^ 5 +> data (false :: w_rest))) =
        ([1] : zF) ^ (4 * d' + 5) +> data (false :: w_rest) := by rw [← zPar [1] (4 * d') 5]
    rw [h_l4] at h4
    have h5 : (((([1] : zF) ^ (4 * d' + 5) +> data (false :: w_rest)) {{Q_A}}>
      ([0, 0, 1] +> default))) [target_tm]⊢⁺
        ((([1] : zF) ^ (4 * d' + 5) +> data (false :: w_rest)) <{{Q_B}}
          ([0, 1, 1] +> ([0, 0, 0, 1, 0] +> default))) := by
      have h_sp : ([1] : zF) ^ (4 * d' + 5) +> data (false :: w_rest) =
          [1, 1] +> (([1] : zF) ^ (4 * d' + 3) +> data (false :: w_rest)) := by
        rw [show 4 * d' + 5 = 2 + (4 * d' + 3) from by omega, zPar [1] 2 (4 * d' + 3)]; rfl
      have h_r5 : ([0, 0, 1] +> (default : zB)) = [0, 0, 1, 0, 0, 0, 0, 0] +> default := by
        simp only [append_cons, append_nil, z00]
      rw [h_sp, h_r5]; execN 21
    have hmod : d' = 3 * (d' / 3) ∨ d' = 3 * (d' / 3) + 1 ∨ d' = 3 * (d' / 3) + 2 := by omega
    set q := d' / 3
    rcases hmod with hd' | hd' | hd'
    · have hm : 4 * d' + 5 = 3 * (4 * q + 1) + 2 := by omega
      rw [hm] at h4 h5
      have h6 := qb_to_E_sweep (4 * q + 1) 2 w_rest ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 1 + 1) false ++ (true :: w_rest) =
          false :: false :: (List.replicate (4 * q) false ++ (true :: w_rest)) := by
        rw [show 4 * q + 1 + 1 = (4 * q).succ.succ from by omega]; rfl
      rw [h_rep] at h6
      have h7 := e_end_rem2 (false :: (List.replicate (4 * q) false ++ (true :: w_rest)))
        ([0, 0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q) false ++ (true :: w_rest)))
        ([0, 0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP3, false :: false :: (List.replicate (4 * q) false ++ (true :: w_rest)),
            [true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h7
      refine reachesRes_leaf (zPt h1 (zPt h2 (zPt h3 (zSpp h4 (zPt h5 (zPt h6 h7)))))) ?_
      refine validSeg_mk .modeP3 false (List.replicate (4 * q) false ++ (true :: w_rest))
        [true] ?_ ?_ rfl (by simp [capExp])
      · simp only [w_rest, List.length_append, List.length_replicate, List.length_cons]; omega
      · simp only [w_rest, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil];
        omega
    · have hm : 4 * d' + 5 = 3 * (4 * q + 2) + 3 := by omega
      rw [hm] at h4 h5
      have h6 := qb_to_E_sweep (4 * q + 2) 3 w_rest ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 2 + 1) false ++ (true :: w_rest) =
          false :: false :: (List.replicate (4 * q + 1) false ++ (true :: w_rest)) := by
        rw [show 4 * q + 2 + 1 = (4 * q + 1).succ.succ from by omega]; rfl
      rw [h_rep] at h6
      have h7 := e_end_rem2 (false :: (List.replicate (4 * q + 1) false ++ (true :: w_rest)))
        ([1, 0, 0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 1) false ++ (true :: w_rest)))
        ([1, 0, 0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP0, false :: false :: (List.replicate (4 * q + 1) false
            ++ (true :: w_rest)), [true, true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h7
      refine reachesRes_leaf (zPt h1 (zPt h2 (zPt h3 (zSpp h4 (zPt h5 (zPt h6 h7)))))) ?_
      refine validSeg_mk .modeP0 false (List.replicate (4 * q + 1) false ++ (true :: w_rest)) [true,
        true] ?_ ?_ rfl ?_
      · simp only [w_rest, List.length_append, List.length_replicate, List.length_cons]; omega
      · simp only [w_rest, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil];
        omega
      · have hr : 2 ^ (4 * q + 1) * (4 * rem ([true, true, true, false, true, false, true, true,
          false, false, false] ++ wt) + 2) + (2 ^ (4 * q + 1) - 1) =
            rem (List.replicate (4 * q + 1) false ++ (true :: w_rest)) :=
          rem_rep_false_true_false_cons (4 * q + 1) _
        have hp_d : 2 ≤ 2 ^ (4 * q + 1) := pow2_mono (show 1 ≤ 4 * q + 1 from by omega)
        have hm_d : 2 * 2 ≤ 2 ^ (4 * q + 1) * (4 * rem ([true, true, true, false, true, false, true,
          true, false, false, false] ++ wt) + 2) :=
          Nat.mul_le_mul hp_d (by omega)
        simp only [capExp, List.length_cons, List.length_nil]; omega
    · have hm : 4 * d' + 5 = 3 * (4 * q + 4) + 1 := by omega
      rw [hm] at h4 h5
      have h6 := qb_to_E_sweep (4 * q + 4) 1 w_rest ([0, 0, 0, 1, 0] +> default)
      have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: w_rest) =
          false :: false :: (List.replicate (4 * q + 3) false ++ (true :: w_rest)) := by
        rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
      rw [h_rep] at h6
      have h7 := e_end_rem1 (List.replicate (4 * q + 3) false ++ (true :: w_rest))
        ([0, 0, 1, 0] +> default)
      have h_cfg : Conf (false :: true :: (List.replicate (4 * q + 3) false ++ (true :: w_rest)))
        ([0, 0, 1, 0] +> default) =
          segEvalCfg (.modeP0010, false :: true :: (List.replicate (4 * q + 3) false
            ++ (true :: w_rest)), []) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_nil, append_cons, append_nil, z00]
      rw [h_cfg] at h7
      refine reachesRes_leaf (zPt h1 (zPt h2 (zPt h3 (zSpp h4 (zPt h5 (zPt h6 h7)))))) ?_
      refine validSeg_mk .modeP0010 true (List.replicate (4 * q + 3) false ++ (true :: w_rest))
        [] ?_ (by simp) trivial (by simp [capExp])
      simp only [w_rest, List.length_append, List.length_replicate, List.length_cons]; omega

set_option maxRecDepth 8192 in
private theorem post_n1b (n : Nat) (hn : 2 ≤ n) :
    ReachesRes (Conf (List.replicate (n + 3) false) ([0, 0, 0, 0] +>
      ([1, 0, 0, 0] +> rdataOn (List.replicate (n - 2) true) ([1, 0, 0, 0, 0, 0, 0,
        1] +> default))))
      (postN1bNext n) := by
  rcases n with _ | _ | _ | _ | _ | _ | e
  · omega
  · omega
  · -- n = 2
    have hstep : (Conf (List.replicate 5 false) ([0, 0, 0, 0] +> ([1, 0, 0,
      0] +> rdataOn [] ([1, 0, 0, 0, 0, 0, 0, 1] +> default)))) [target_tm]⊢⁺
        segEvalCfg (.modeP3, [false, true, false, false, true, false, true, true, false], [true]) :=
      chkPlusLR 307 0 0
        [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 1]
        [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1,
          1] [0, 0, 0, 1]
    exact reachesRes_leaf hstep
      (validSeg_mk .modeP3 true [false, false, true, false, true, true, false] [true] (by
        decide) (by decide) rfl (by decide))
  · -- n = 3
    have hstep : (Conf (List.replicate 6 false) ([0, 0, 0, 0] +> ([1, 0, 0,
      0] +> rdataOn [true] ([1, 0, 0, 0, 0, 0, 0, 1] +> default)))) [target_tm]⊢⁺
        segEvalCfg (.modeP100, [false, true, false, false, true, false, true, true, false, false],
          [false, true]) :=
      chkPlusLR 307 0 0
        [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [0, 0, 0, 0, 1, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]
        [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0,
          1, 1, 1] [1, 0, 0, 0, 0, 0, 0, 1]
    exact reachesRes_leaf hstep
      (validSeg_mk .modeP100 true [false, false, true, false, true, true, false, false] [false,
        true] (by decide) (by decide) rfl (by decide))
  · -- n = 4
    change ReachesRes (Conf (List.replicate 7 false) ([0, 0, 0, 0] +>
      ([1, 0, 0, 0] +> rdataOn [true, true] ([1, 0, 0, 0, 0, 0, 0, 1] +> default)))) (postN1bNext 4)
    have h_in : Conf (List.replicate 7 false) ([0, 0, 0, 0] +> ([1, 0, 0, 0] +> rdataOn [true,
      true] ([1, 0, 0, 0, 0, 0, 0, 1] +> default))) =
        Conf (List.replicate 7 false ++ []) ([0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
          0] +> ([1, 0, 0, 0, 0, 0, 0, 1] +> default)) := rfl
    rw [h_in]
    have h1 := shared_370 [] ([1, 0, 0, 0, 0, 0, 0, 1] +> default)
    have h2 : (Conf ([false, true, true, false, true, false, true, true, false, false, false] ++ [])
      ([0, 0, 1, 0] +> ([1, 0, 0, 0, 0, 0, 0, 1] +> default))) [target_tm]⊢⁺
        segEvalCfg (.modeP100, [false, false, true, false, false, false, false, true, true, false,
          true, true, false, false, false], [true]) :=
      chkPlusLR 223 0 0
        [1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0,
          1, 1, 0, 1, 1, 1] [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1]
        [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0,
          1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [1, 0, 0, 1]
    exact reachesRes_leaf (zPt h1 h2)
      (validSeg_mk .modeP100 false [true, false, false, false, false, true, true, false, true, true,
        false, false, false] [true] (by decide) (by decide) rfl (by decide))
  · -- n = 5
    change ReachesRes (Conf (List.replicate 8 false) ([0, 0, 0, 0] +>
      ([1, 0, 0, 0] +> rdataOn [true, true, true] ([1, 0, 0, 0, 0, 0, 0, 1] +> default))))
        (postN1bNext 5)
    have h_in : Conf (List.replicate 8 false) ([0, 0, 0, 0] +> ([1, 0, 0, 0] +> rdataOn [true, true,
      true] ([1, 0, 0, 0, 0, 0, 0, 1] +> default))) =
        Conf (List.replicate 7 false ++ [false]) ([0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
          0] +> ([1, 0, 0, 0, 1] +> ([0, 0, 0, 0, 0, 0, 1] +> default))) := rfl
    rw [h_in]
    have h1 := shared_370 [false] ([1, 0, 0, 0, 1] +> ([0, 0, 0, 0, 0, 0, 1] +> default))
    have h2 := shared_56_to_426 [false] ([0, 0, 0, 0, 0, 0, 1] +> default)
    have h3 : (Conf ([false, false, true, true, true, false, true, false, true, true, false, false,
      false] ++ [false]) ([1, 0, 1] +> ([0, 0, 0, 0, 0, 0, 1] +> default))) [target_tm]⊢⁺
        segEvalCfg (.modeP1, [false, true, false, false, true, false, true, false, false, true,
          true, false, true, true, false, false, false, false], [true]) :=
      chkPlusLR 283 0 0
        [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1,
          1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [1, 0, 1, 0, 0, 0, 0, 0, 0, 1]
        [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1,
          1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1] [0, 1]
    exact reachesRes_leaf (zPt h1 (zPt h2 h3))
      (validSeg_mk .modeP1 true [false, false, true, false, true, false, false, true, true, false,
        true, true, false, false, false, false] [true] (by decide) (by decide) rfl (by decide))
  · -- n = e + 6
    have h_l : List.replicate (e + 6 + 3) false = List.replicate 7 false
      ++ List.replicate (e + 2) false := by
      rw [show e + 6 + 3 = 7 + (e + 2) from by omega, List.replicate_add]
    have h_r : [0, 0, 0, 0] +> ([1, 0, 0, 0] +> rdataOn (List.replicate (e + 6 - 2) true)
      ([1, 0, 0, 0, 0, 0, 0, 1] +> default)) =
        [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] +> ([1, 0, 0, 0,
          1] +> (([0, 0, 0, 1] : zF) ^ (e + 1) +> ([0, 0, 0, 0, 0, 0, 1] +> default))) := by
      rw [show e + 6 - 2 = 2 + (e + 2) from by omega, List.replicate_add, rdataOn_append]
      simp only [List.replicate, rdataOn_cons, rblock, rd1, append_cons, append_nil]
      change [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] +> rdataOn
        (List.replicate (e + 2) true) ([1, 0, 0, 0, 0, 0, 0, 1] +> default) = _
      have h_tr : rdataOn (List.replicate (e + 2) true) ([1, 0, 0, 0, 0, 0, 0, 1] +> default) =
          [1, 0, 0, 0, 1] +> (([0, 0, 0, 1] : zF) ^ (e + 1) +> ([0, 0, 0, 0, 0, 0,
            1] +> default)) := by
        rw [List.replicate_succ, rdataOn_cons, rblock, rd1]
        change [1] +> ([0, 0, 0] +> rdataOn (List.replicate (e + 1) true)
          ([1, 0, 0, 0, 0, 0, 0, 1] +> default)) = _
        rw [rdataOn_replicate_true, show ([0, 0, 0] +> ([1, 0, 0, 0, 0, 0, 0, 1] +> (default : zB)))
          = [0, 0, 0, 1] +> ([0, 0, 0, 0, 0, 0, 1] +> default) from rfl,
            zPa1 [0, 0, 0, 1] (e + 1) ([0, 0, 0, 0, 0, 0, 1] +> default),
              zPsr [0, 0, 0, 1] (e + 1) ([0, 0, 0, 0, 0, 0, 1] +> default)];
            rfl
      rw [h_tr]; rfl
    rw [h_l, h_r]
    set wt := List.replicate (e + 2) false
    have h1 := shared_370 wt ([1, 0, 0, 0, 1] +> (([0, 0, 0, 1] : zF) ^ (e + 1) +>
      ([0, 0, 0, 0, 0, 0, 1] +> default)))
    have h2 := shared_56_to_426 wt (([0, 0, 0, 1] : zF) ^ (e + 1) +>
      ([0, 0, 0, 0, 0, 0, 1] +> default))
    set u_426 := [true, true, true, false, true, false, true, true, false, false, false] ++ wt
    have h_w426 : ([false, false, true, true, true, false, true, false, true, true, false, false,
      false] ++ wt) = false :: false :: u_426 := rfl
    rw [h_w426] at h2
    have h3 : (Conf (false :: false :: u_426) ([1, 0, 1] +> (([0, 0, 0, 1] : zF) ^ (e + 1) +>
      ([0, 0, 0, 0, 0, 0, 1] +> default)))) [target_tm]⊢⁺
        ((([1] : zF) ^ 5 +> data (false :: false :: u_426)) {{Q_A}}>
          (([0, 0, 0, 1] : zF) ^ (e + 1) +> ([0, 0, 0, 0, 0, 0, 1] +> default))) := by execN 7
    have h4 := sweep_A_0001 (e + 1) (([1] : zF) ^ 5 +> data (false :: false :: u_426))
      ([0, 0, 0, 0] +> ([0, 0, 1] +> default))
    have h_l4 : ([1] ^ (4 * (e + 1)) +> (([1] : zF) ^ 5 +> data (false :: false :: u_426))) =
        ([1] : zF) ^ (4 * e + 9) +> data (false :: false :: u_426) := by
      rw [← zPar [1] (4 * (e + 1)) 5, show 4 * (e + 1) + 5 = 4 * e + 9 from by omega]
    rw [h_l4] at h4
    have h5 := tr_A_0000 (([1] : zF) ^ (4 * e + 9) +> data (false :: false :: u_426))
      ([0, 0, 1] +> default)
    have h6 := sweep_D (4 * e + 9) (data (false :: false :: u_426))
      ([0, 0, 0, 1, 0, 0, 1] +> default)
    have h_r6 : ([0] : zF) ^ (4 * e + 9) +> ([0, 0, 0, 1, 0, 0, 1] +> (default : zB)) =
        [0, 0, 0, 0] +> (([0] : zF) ^ 6 +> (([0] : zF) ^ (4 * e) +>
          ([0, 0, 1, 0, 0, 1] +> default))) := by
      have h_3 : [0, 0, 0, 1, 0, 0, 1] +> (default : zB) = ([0] : zF) ^ 3 +>
        ([1, 0, 0, 1] +> default) := rfl
      rw [h_3, ← zPar [0] (4 * e + 9) 3, show 4 * e + 9 + 3 = 4 + (6 + (4 * e + 2)) from by omega,
          zPar [0] 4 (6 + (4 * e + 2)), zPar [0] 6 (4 * e + 2), zPar [0] (4 * e) 2]; rfl
    rw [h_r6] at h6
    have hu_426_pos : 0 < rem u_426 := by
      simp only [u_426, List.cons_append, rem]; omega
    have h7 := cInc_wrap false u_426 (([0] : zF) ^ 6 +> (([0] : zF) ^ (4 * e) +>
      ([0, 0, 1, 0, 0, 1] +> default))) hu_426_pos
    have h_inc426 : incB u_426 = [false, false, false, true, true, false, true, true, false, false,
      false] ++ wt := rfl
    rw [h_inc426] at h7
    have h8 : (Conf (false :: false :: ([false, false, false, true, true, false, true, true, false,
      false, false] ++ wt))
        ([0, 0] +> (([0] : zF) ^ 6 +> (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0, 1] +> default)))))
          [target_tm]⊢⁺
        Conf (false :: false :: ([true, false, false, true, true, false, true, true, false, false,
          false] ++ wt))
          ([0, 0, 0, 1, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0,
            1] +> default))) := by
      rw [show ([0] : zF) ^ 6 +> (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0, 1] +> default)) =
          [0, 0, 0, 0, 0, 0] +> (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0, 1] +> default)) from rfl]
      simp only [List.cons_append, List.nil_append]; execN 62
    set u_616 := [true, false, false, true, true, false, true, true, false, false, false] ++ wt
    have h9 := tr_A_0001 ([1, 1] +> data (false :: false :: u_616))
      ([0, 0, 0, 0] +> (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0, 1] +> default)))
    have h10 := tr_A_0000 (([1] : zF) ^ 6 +> data (false :: false :: u_616))
      (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0, 1] +> default))
    have h11 := sweep_D 6 (data (false :: false :: u_616)) ([0, 0, 0,
      1] +> (([0] : zF) ^ (4 * e) +> ([0, 0, 1, 0, 0, 1] +> default)))
    have h_r11 : ([0] : zF) ^ 6 +> ([0, 0, 0, 1] +> (([0] : zF) ^ (4 * e) +>
      ([0, 0, 1, 0, 0, 1] +> default))) =
        [0, 0, 0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * e) +>
          ([0, 0, 1, 0, 0, 1] +> default)))) := rfl
    rw [h_r11] at h11
    have hu_616_pos : 0 < rem u_616 := by simp only [u_616, List.cons_append, rem]; omega
    have h12 := cInc_wrap false u_616 (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * e) +>
      ([0, 0, 1, 0, 0, 1] +> default)))) hu_616_pos
    have h_r12 : [0, 0] +> (([0] : zF) ^ 5 +> ([1] +> (([0] : zF) ^ (4 * e) +>
      ([0, 0, 1, 0, 0, 1] +> default)))) =
        ([0] : zF) ^ (4 * 1 + 3) +> ([1] +> (([0] : zF) ^ (4 * e) +>
          ([0, 0, 1, 0, 0, 1] +> default))) := rfl
    rw [h_r12] at h12
    have h_inc616 : incB u_616 = [false, true, false, true, true, false, true, true, false, false,
      false] ++ wt := rfl
    rw [h_inc616] at h12
    set v_in := [false, true, false, true, true, false, true, true, false, false, false] ++ wt
    have hv_in_rem : 2 ^ (1 + e + 1) - 2 ^ 1 - 1 ≤ rem v_in := by
      have hp_e2 : 4 ≤ 2 ^ (e + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos e; omega
      have h_rem_wt : rem wt = 2 ^ (e + 2) - 1 := rem_replicate_false (e + 2)
      have h_app := rem_append [false, true, false, true, true, false, true, true, false, false,
        false] wt
      simp only [List.length_cons, List.length_nil] at h_app
      rw [show (v_in : List Bool) = [false, true, false, true, true, false, true, true, false,
        false, false] ++ wt from rfl,
          h_app, h_rem_wt, show 1 + e + 1 = e + 2 from by omega]
      simp only [Nat.pow_one]; omega
    have h13 := loop_4m3 e 1 false v_in ([0, 0, 1, 0, 0, 1] +> default) hv_in_rem
    rw [show 4 * (1 + e) + 6 = 4 * e + 10 from by omega] at h13
    set v_end := iterInc (2 ^ (1 + e + 1) - 2 ^ 1 - 1) v_in
    have hv_end_len : v_end.length = e + 13 := by
      rw [length_iterInc _ v_in hv_in_rem]
      simp only [v_in, wt, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil];
      omega
    have h14 : (((([1] : zF) ^ (4 * e + 10) +> data (false :: false :: v_end)) {{Q_A}}>
      ([0, 0, 1, 0, 0, 1] +> default))) [target_tm]⊢⁺
        ((([1] : zF) ^ (4 * e + 14) +> data (false :: false :: v_end)) <{{Q_B}}
          ([0, 1, 1] +> ([0, 0, 1] +> default))) := by
      have h_sp1 : ([1] : zF) ^ (4 * e + 10) +> data (false :: false :: v_end) =
          [1, 1] +> (([1] : zF) ^ (4 * e + 8) +> data (false :: false :: v_end)) := by
        rw [show 4 * e + 10 = 2 + (4 * e + 8) from by omega, zPar [1] 2 (4 * e + 8)]; rfl
      have h_sp2 : ([1] : zF) ^ (4 * e + 14) +> data (false :: false :: v_end) =
          [1, 1, 1, 1, 1, 1] +> (([1] : zF) ^ (4 * e + 8) +> data (false :: false :: v_end)) := by
        rw [show 4 * e + 14 = 6 + (4 * e + 8) from by omega, zPar [1] 6 (4 * e + 8)]; rfl
      have h_r14 : ([0, 0, 1, 0, 0, 1] +> (default : zB)) = [0, 0, 1, 0, 0, 1, 0, 0, 0,
        0] +> default := by
        simp only [append_cons, append_nil, z00]
      rw [h_sp1, h_sp2, h_r14]; execN 41
    have h_pre := zPt h1 (zPt h2 (zPt h3 (zSpp h4 (zPt (z02 h5 h6)
      (zPt h7 (zPt h8 (zPt h9 (zPt (z02 h10 h11) (zPt h12 (zPt h13 h14))))))))))
    have hmod : e = 3 * (e / 3) ∨ e = 3 * (e / 3) + 1 ∨ e = 3 * (e / 3) + 2 := by omega
    set q := e / 3
    rcases hmod with he | he | he
    · have hm : 4 * e + 14 = 3 * (4 * q + 4) + 2 := by omega
      rw [hm] at h_pre
      have h15 := qb_to_E_sweep (4 * q + 4) 2 (false :: v_end) ([0, 0, 1] +> default)
      have h_rep : List.replicate (4 * q + 4 + 1) false ++ (true :: false :: v_end) =
          false :: false :: (List.replicate (4 * q + 3) false ++ (true :: false :: v_end)) := by
        rw [show 4 * q + 4 + 1 = (4 * q + 3).succ.succ from by omega]; rfl
      rw [h_rep] at h15
      have h16 := e_end_rem2 (false :: (List.replicate (4 * q + 3) false
        ++ (true :: false :: v_end))) ([0, 0, 1] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 3) false
        ++ (true :: false :: v_end))) ([0, 0, 1] +> default) =
          segEvalCfg (.modeP2, false :: false :: (List.replicate (4 * q + 3) false
            ++ (true :: false :: v_end)), [true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h16
      refine reachesRes_leaf (zPt h_pre (zPt h15 h16)) ?_
      refine validSeg_mk .modeP2 false (List.replicate (4 * q + 3) false
        ++ (true :: false :: v_end)) [true] ?_ ?_ rfl (by simp [capExp])
      · simp only [List.length_append, List.length_replicate, List.length_cons, hv_end_len]; omega
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          hv_end_len];
        omega
    · have hm : 4 * e + 14 = 3 * (4 * q + 5) + 3 := by omega
      rw [hm] at h_pre
      have h15 := qb_to_E_sweep (4 * q + 5) 3 (false :: v_end) ([0, 0, 1] +> default)
      have h_rep : List.replicate (4 * q + 5 + 1) false ++ (true :: false :: v_end) =
          false :: false :: (List.replicate (4 * q + 4) false ++ (true :: false :: v_end)) := by
        rw [show 4 * q + 5 + 1 = (4 * q + 4).succ.succ from by omega]; rfl
      rw [h_rep] at h15
      have h16 := e_end_rem2 (false :: (List.replicate (4 * q + 4) false
        ++ (true :: false :: v_end))) ([1, 0, 0, 1] +> default)
      have h_cfg : Conf (false :: false :: (List.replicate (4 * q + 4) false
        ++ (true :: false :: v_end))) ([1, 0, 0, 1] +> default) =
          segEvalCfg (.modeP100, false :: false :: (List.replicate (4 * q + 4) false
            ++ (true :: false :: v_end)), [true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h16
      refine reachesRes_leaf (zPt h_pre (zPt h15 h16)) ?_
      refine validSeg_mk .modeP100 false (List.replicate (4 * q + 4) false
        ++ (true :: false :: v_end)) [true] ?_ ?_ rfl ?_
      · simp only [List.length_append, List.length_replicate, List.length_cons, hv_end_len]; omega
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          hv_end_len];
        omega
      · have hr := rem_rep_false_true_false_cons (4 * q + 4) v_end
        have hp_d : 16 ≤ 2 ^ (4 * q + 4) := pow2_mono (show 4 ≤ 4 * q + 4 from by omega)
        have hm_d : 16 * (4 * rem v_end + 2) ≤ 2 ^ (4 * q + 4) * (4 * rem v_end + 2) :=
          Nat.mul_le_mul_right _ hp_d
        simp only [capExp, List.length_cons, List.length_nil]; omega
    · have hm : 4 * e + 14 = 3 * (4 * q + 7) + 1 := by omega
      rw [hm] at h_pre
      have h15 := qb_to_E_sweep (4 * q + 7) 1 (false :: v_end) ([0, 0, 1] +> default)
      have h_rep : List.replicate (4 * q + 7 + 1) false ++ (true :: false :: v_end) =
          false :: false :: (List.replicate (4 * q + 6) false ++ (true :: false :: v_end)) := by
        rw [show 4 * q + 7 + 1 = (4 * q + 6).succ.succ from by omega]; rfl
      rw [h_rep] at h15
      have h16 := e_end_rem1 (List.replicate (4 * q + 6) false ++ (true :: false :: v_end))
        ([0, 1] +> default)
      have h_cfg : Conf (false :: true :: (List.replicate (4 * q + 6) false
        ++ (true :: false :: v_end))) ([0, 1] +> default) =
          segEvalCfg (.modeP1, false :: true :: (List.replicate (4 * q + 6) false
            ++ (true :: false :: v_end)), [true]) := by
        simp only [segEvalCfg, modePfx, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons,
          append_nil, z00]
      rw [h_cfg] at h16
      refine reachesRes_leaf (zPt h_pre (zPt h15 h16)) ?_
      refine validSeg_mk .modeP1 true (List.replicate (4 * q + 6) false ++ (true :: false :: v_end))
        [true] ?_ ?_ rfl ?_
      · simp only [List.length_append, List.length_replicate, List.length_cons, hv_end_len]; omega
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          hv_end_len];
        omega
      · have hr := rem_rep_false_true_false_cons (4 * q + 6) v_end
        have hp_d : 64 ≤ 2 ^ (4 * q + 6) := pow2_mono (show 6 ≤ 4 * q + 6 from by omega)
        have hm_d : 64 * (4 * rem v_end + 2) ≤ 2 ^ (4 * q + 6) * (4 * rem v_end + 2) :=
          Nat.mul_le_mul_right _ hp_d
        change 2 ≤ rem (List.replicate (4 * q + 6) false ++ (true :: false :: v_end)); omega

/-! ## `modeP3_step` and Full Segmented Closure -/

private theorem modeP3_step (b : Bool) (u z : List Bool)
    (hu_len : 2 ≤ u.length) (hz_len : z.length ≤ u.length)
    (_hntz : NoTrailZero z) :
    ReachesRes (segEvalCfg (.modeP3, false :: b :: u, z))
      (nextSeg .modeP3 b u z) := by
  set n := u.length
  set d := n - z.length
  set z_pad := z ++ List.replicate (d + 1) false
  have hz_pad_eq : rdata z = rdata z_pad := (rdata_append_replicate_false z (d + 1)).symm
  have hz_pad_len : z_pad.length = n + 1 := by
    simp only [z_pad, List.length_append, List.length_replicate]; omega
  have hu_le : rem u ≤ 2 ^ n - 1 := rem_le u
  have hz_pad_rem : 2 ^ n ≤ rem z_pad := by
    simp only [z_pad, rem_append, rem_replicate_false]
    have hp_d := pow2_pos d
    have hp_d1 : 2 ^ (d + 1) - 1 ≥ 2 ^ d := by rw [Nat.pow_succ]; omega
    have hm : 2 ^ z.length * 2 ^ d ≤ 2 ^ z.length * (2 ^ (d + 1) - 1) := Nat.mul_le_mul_left _ hp_d1
    have h_add : 2 ^ z.length * 2 ^ d = 2 ^ n := by
      rw [← Nat.pow_add, show z.length + d = n from by omega]
    omega
  have hp_n4 : 4 ≤ 2 ^ n := pow2_mono hu_len
  have h_in : segEvalCfg (.modeP3, false :: b :: u, z) = Conf (false :: b :: u)
    ([0, 0, 0] +> rdataOn z_pad default) := by
    simp only [segEvalCfg, modePfx, rdata] at hz_pad_eq ⊢; rw [hz_pad_eq]
  rw [h_in]
  have h_sync := steps_inc_on (rem u) b u z_pad default (le_refl _) (by omega)
  rw [iterInc_rem_eq u] at h_sync
  set z1 := iterInc (rem u) z_pad
  have hz1_len : z1.length = n + 1 := by rw [length_iterInc _ z_pad (by omega), hz_pad_len]
  have hz1_rem : 0 < rem z1 := by rw [rem_iterInc _ z_pad (by omega)]; omega
  rcases exists_split_first_false hz1_rem with ⟨k1, z1_tail, hz1_eq, hinc_z1⟩
  have h_ns_p3 : nextSeg .modeP3 b u z = nextSegP3After b n k1 (trimR z1_tail) := by
    change nextSegP3After b n (splitFirstFalse z1).1 (trimR (splitFirstFalse z1).2) = _
    rw [hz1_eq, splitFirstFalse_rep_true_false]
  have hk1_tail_len : k1 + 1 + z1_tail.length = n + 1 := by
    have := congrArg List.length hz1_eq
    simp only [List.length_append, List.length_replicate, List.length_cons] at this
    omega
  have h_r1 : [0, 0, 0] +> rdataOn z1 default =
      ([0, 0, 0, 1] : zF) ^ k1 +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata z1_tail)) := by
    rw [hz1_eq, rdataOn_append, rdataOn_replicate_true]; rfl
  rw [h_r1, Conf] at h_sync
  have h_swA := sweep_A_0001 k1 ([1, 1] +> data (false :: b :: List.replicate n true))
    ([0, 0, 0, 0] +> ([0, 0, 0] +> rdata z1_tail))
  rw [ones_add2] at h_swA
  have h_trA := tr_A_0000 (([1] : zF) ^ (4 * k1 + 2) +> data (false :: b :: List.replicate n true))
    ([0, 0, 0] +> rdata z1_tail)
  have h_swD := sweep_D (4 * k1 + 2) (data (false :: b :: List.replicate n true))
    ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata z1_tail))
  set zt := trimR z1_tail
  have hzt_ntz : NoTrailZero zt := noTrailZero_trimR z1_tail
  have hzt_len : zt.length ≤ n - k1 := le_trans (trimR_length_le z1_tail) (by omega)
  have h_rD : ([0] : zF) ^ (4 * k1 + 2) +> ([0, 0, 0, 1] +> ([0, 0, 0] +> rdata z1_tail)) =
      [0, 0, 0, 0] +> ([0] +> rdata (List.replicate k1 false ++ true :: zt)) := by
    have h_3 : [0, 0, 0, 1] +> ([0, 0, 0] +> rdata z1_tail) = ([0] : zF) ^ 3 +>
      ([1, 0, 0, 0] +> rdata z1_tail) := rfl
    rw [h_3, ← zPar [0] (4 * k1 + 2) 3, show 4 * k1 + 2 + 3 = 4 + (1 + 4 * k1) from by omega,
        zPar [0] 4 (1 + 4 * k1), zPar [0] 1 (4 * k1), ← rdata_trimR z1_tail, zeros_4k_rdataOn]
    dsimp only [rdata]; rw [rdataOn_append]; rfl
  rw [h_rD] at h_swD
  have h_to_D := zSpp h_sync (zSpp h_swA (z02 h_trA h_swD))
  rw [h_ns_p3]
  cases b
  · -- b = false
    have h_dr := drain_1n_false n ([0] +> rdata (List.replicate k1 false ++ true :: zt))
    set z_after := List.replicate k1 false ++ true :: zt
    have hz_after_ntz : NoTrailZero z_after := by
      have := noTrailZero_trimR (List.replicate k1 false ++ true :: z1_tail)
      rw [trimR_rep_false_true_cons] at this; exact this
    have hz_after_len : z_after.length ≤ n + 1 := by
      simp only [z_after, List.length_append, List.length_replicate, List.length_cons]; omega
    have h_r_dr : [1, 0, 0] +> ([0] +> rdata z_after) = [1, 0, 0, 0] +> rdata z_after := rfl
    have h_l_dr : List.replicate (n + 2) false = false :: false :: List.replicate n false := rfl
    rw [h_r_dr, h_l_dr] at h_dr
    have h_b1 := tr_1000_to_D (data (false :: false :: List.replicate n false)) (rdata z_after)
    have h_rem_0n : rem (List.replicate n false) = 2 ^ n - 1 := rem_replicate_false n
    have h_b2 := cInc_wrap false (List.replicate n false) ([1, 0] +> rdata z_after) (by omega)
    set u1 := incB (List.replicate n false)
    have hu1_len : u1.length = n := by
      rw [show u1 = incB (List.replicate n false) from rfl, length_incB (List.replicate n false) (by
        omega), List.length_replicate]
    have hu1_rem : rem u1 = 2 ^ n - 2 := by
      rw [show u1 = incB (List.replicate n false) from rfl, rem_incB (List.replicate n false) (by
        omega), h_rem_0n]; omega
    have h_dr0 := zPt h_to_D h_dr
    rcases hz_a : z_after with _ | ⟨c, z_tail⟩
    · simp only [z_after] at hz_a; cases k1 <;> simp at hz_a
    · rw [hz_a] at hz_after_ntz hz_after_len h_dr0 h_b1 h_b2
      dsimp only [nextSegP3After];
      rw [show List.replicate k1 false ++ true :: zt = c :: z_tail from hz_a]
      have h_zt_ntz : NoTrailZero z_tail := noTrailZero_tail hz_after_ntz
      simp only [List.length_cons] at hz_after_len
      cases c
      · have h_b3 : (Conf (false :: false :: u1) ([0, 0, 1, 0] +> rdata (false :: z_tail)))
          [target_tm]⊢⁺
            segEvalCfg (.modeP00010, false :: true :: false :: u1, z_tail) := by
          simp only [segEvalCfg, modePfx]; execN 35
        refine reachesRes_leaf (zPt h_dr0 (zPt h_b1 (zPt h_b2 h_b3))) ?_
        refine validSeg_mk .modeP00010 true (false :: u1) z_tail
          (by simp only [List.length_cons, hu1_len]; omega)
          (by simp only [List.length_cons, hu1_len]; omega) h_zt_ntz ?_
        have hm_zt : 2 ^ z_tail.length ≤ 2 ^ n := pow2_mono (by omega)
        simp only [capExp, rem, hu1_rem]; split_ifs <;> omega
      · rcases z_tail with _ | ⟨c', zt'⟩
        · have h_b3 : (Conf (false :: false :: u1) ([0, 0, 1, 0] +> rdata [true])) [target_tm]⊢⁺
              segEvalCfg (.modeP0, false :: false :: true :: false :: u1, [true]) := by
            simp only [segEvalCfg, modePfx]; execN 56
          refine reachesRes_leaf (zPt h_dr0 (zPt h_b1 (zPt h_b2 h_b3))) ?_
          refine validSeg_mk .modeP0 false (true :: false :: u1) [true]
            (by simp only [List.length_cons, hu1_len]; omega)
            (by simp only [List.length_cons, List.length_nil, hu1_len]; omega) rfl ?_
          simp only [capExp, List.length_cons, List.length_nil, rem, hu1_rem]; omega
        · have h_b3 : (Conf (false :: false :: u1) ([0, 0, 1, 0] +> rdata (true :: c' :: zt')))
            [target_tm]⊢⁺
              segEvalCfg (.modeP10, false :: false :: true :: false :: u1, c' :: zt') := by
            simp only [segEvalCfg, modePfx]; execN 56
          refine reachesRes_leaf (zPt h_dr0 (zPt h_b1 (zPt h_b2 h_b3))) ?_
          refine validSeg_mk .modeP10 false (true :: false :: u1) (c' :: zt')
            (by simp only [List.length_cons, hu1_len]; omega)
            (by simp only [List.length_cons, hu1_len] at hz_after_len ⊢; omega) h_zt_ntz ?_
          have hm_zt : 2 ^ (c' :: zt').length ≤ 2 ^ n := pow2_mono (by omega)
          simp only [capExp, rem, hu1_rem]; split_ifs <;> omega
  · -- b = true
    have h_dr := drain_1n_true n ([0] +> rdata (List.replicate k1 false ++ true :: zt))
    have h_r_dr : [0, 0, 0] +> ([0] +> rdata (List.replicate k1 false ++ true :: zt)) =
        rdata (List.replicate (k1 + 1) false ++ true :: zt) := by
      simp only [List.replicate_succ, List.cons_append, rdata, rdataOn_cons, rblock, rd0]; rfl
    rw [h_r_dr] at h_dr
    have h_pre := zPt h_to_D h_dr
    have hk_cases : k1 + 2 ≤ n ∨ k1 = n - 1 ∨ k1 = n := by omega
    rcases hk_cases with hk_le | hk_n1 | rfl
    · -- k1 + 2 ≤ n
      dsimp only [nextSegP3After]; rw [ite_eq_left hk_le]
      by_cases h_spec : n = 2 ∧ k1 = 0 ∧ zt = []
      · rw [ite_eq_left h_spec]
        rcases h_spec with ⟨hn2, rfl, hzt_nil⟩
        rw [hn2, hzt_nil] at h_pre
        exact reachesRes_trans h_pre special_n2_k0_zt_nil
      · rw [ite_eq_right h_spec]
        have hp_k2 : 4 ≤ 2 ^ (k1 + 2) := by
          rw [Nat.pow_succ, Nat.pow_succ]; have := pow2_pos k1; omega
        have hp_k1 := pow2_pos (k1 + 1)
        have h_pow_k1 : 2 ^ (k1 + 2) = 2 ^ (k1 + 1) + 2 ^ (k1 + 1) := by
          rw [show k1 + 2 = (k1 + 1) + 1 from by omega, Nat.pow_succ]; omega
        have h_rem_0n : rem (List.replicate n false) = 2 ^ n - 1 := rem_replicate_false n
        have hu_cnt : 2 ^ (k1 + 2) - 1 ≤ rem (List.replicate n false) := by
          have := pow2_mono hk_le; omega
        have h_l_dr : List.replicate (n + 2) false = false :: false :: List.replicate n false := rfl
        have h_r_cnt : rdata (List.replicate (k1 + 1) false ++ true :: zt) =
            ([0] : zF) ^ (4 * k1 + 4) +> ([1, 0, 0, 0] +> rdata zt) := by
          rw [rdata, rdataOn_append, ← zeros_4k_rdataOn, show 4 * (k1 + 1) = 4 * k1 + 4 from by
            omega]; rfl
        rw [h_l_dr, h_r_cnt] at h_pre
        have hc1 := count_4plus4k k1 false (List.replicate n false) ([1, 0, 0, 0] +> rdata zt) (by
          omega)
        set u_a := iterInc (2 ^ (k1 + 1) - 1) (List.replicate n false)
        have hu_a_rem : rem u_a = rem (List.replicate n false) - (2 ^ (k1 + 1) - 1) :=
          rem_iterInc _ _ (by omega)
        have h_la : ([1] ^ (4 * k1 + 4) +> ([1, 1] +> data (false :: false :: u_a))) =
            [1, 1] +> (([1] : zF) ^ (4 * k1 + 4) +> data (false :: false :: u_a)) := by
          rw [ones_add2, ones_split2]
        rw [h_la] at hc1
        have hc2 := tr_1000_to_D (([1] : zF) ^ (4 * k1 + 4) +> data (false :: false :: u_a))
          (rdata zt)
        have hc3 := sweep_D (4 * k1 + 4) (data (false :: false :: u_a))
          ([0, 0, 0, 0, 1, 0] +> rdata zt)
        have h_rc3 : ([0] : zF) ^ (4 * k1 + 4) +> ([0, 0, 0, 0, 1, 0] +> rdata zt) =
            [0, 0, 0, 0] +> (([0] : zF) ^ (4 * k1 + 4) +> ([1, 0] +> rdata zt)) := by
          have h_4 : [0, 0, 0, 0, 1, 0] +> rdata zt = ([0] : zF) ^ 4 +> ([1, 0] +> rdata zt) := rfl
          rw [h_4, ← zPar [0] (4 * k1 + 4) 4, show 4 * k1 + 4 + 4 = 4 + (4 * k1 + 4) from by
            omega, zPar [0] 4 (4 * k1 + 4)]; rfl
        rw [h_rc3] at hc3
        have hc4 := cInc_wrap false u_a (([0] : zF) ^ (4 * k1 + 4) +> ([1, 0] +> rdata zt)) (by
          omega)
        have h_inca : incB u_a = iterInc (2 ^ (k1 + 1)) (List.replicate n false) := by
          rw [show 2 ^ (k1 + 1) = (2 ^ (k1 + 1) - 1).succ from by omega]; rfl
        have h_rc4 : [0, 0] +> (([0] : zF) ^ (4 * k1 + 4) +> ([1, 0] +> rdata zt)) =
            ([0] : zF) ^ (4 * k1 + 4) +> ([0, 0, 1, 0] +> rdata zt) := by
          have h_2 : [0, 0] +> (([0] : zF) ^ (4 * k1 + 4) +> ([1, 0] +> rdata zt)) =
              ([0] : zF) ^ 2 +> (([0] : zF) ^ (4 * k1 + 4) +> ([1, 0] +> rdata zt)) := rfl
          rw [h_2, ← zPar [0] 2 (4 * k1 + 4), show 2 + (4 * k1 + 4) = (4 * k1 + 4) + 2 from by
            omega, zPar [0] (4 * k1 + 4) 2]; rfl
        rw [h_inca, h_rc4] at hc4
        have hu_b_rem := rem_iterInc (2 ^ (k1 + 1)) (List.replicate n false) (by omega)
        have hc5 := count_4plus4k k1 false (iterInc (2 ^ (k1 + 1)) (List.replicate n false))
          ([0, 0, 1, 0] +> rdata zt) (by omega)
        rw [← iterInc_add, show 2 ^ (k1 + 1) - 1 + 2 ^ (k1 + 1) = 2 ^ (k1 + 2) - 1 from by
          omega] at hc5
        set v0 := iterInc (2 ^ (k1 + 2) - 1) (List.replicate n false)
        rw [ones_add2] at hc5
        refine reachesRes_trans (zPt h_pre (zPt hc1 (zPt (z02 hc2 hc3) (zPt hc4 hc5)))) ?_
        have hv0_len : v0.length = n := by rw [length_iterInc _ _ hu_cnt, List.length_replicate]
        have hv0_rem : rem v0 = 2 ^ n - 2 ^ (k1 + 2) := by
          rw [rem_iterInc _ _ hu_cnt, h_rem_0n]
          have := pow2_mono hk_le; omega
        refine p0_post_count_b0_false k1 v0 zt (by omega) (by omega) hzt_ntz ?_ ?_
        · by_cases hk3 : k1 + 3 ≤ n
          · have hp_le1 : 2 ^ (k1 + 2) ≤ 2 ^ (n - 1) := pow2_mono (by omega)
            have hp_n_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
              rw [Nat.mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
            have hm_zt : 2 ^ zt.length ≤ 2 ^ n := pow2_mono (by omega)
            omega
          · have hk_eq : k1 + 2 = n := by omega
            have hm_zt : 2 ^ zt.length ≤ 2 ^ 2 := pow2_mono (by omega)
            omega
        · rintro ⟨rfl, hzt_nil, hr0⟩
          have hp_ge : 2 ^ 2 ≤ 2 ^ n := pow2_mono hu_len
          have hp_eq : 2 ^ n = 4 := by simp only [Nat.zero_add] at hv0_rem; omega
          rcases hn_c : n with _ | _ | _ | n'
          · omega
          · omega
          · exact h_spec ⟨hn_c, rfl, hzt_nil⟩
          · rw [hn_c] at hp_eq
            have : 8 ≤ 2 ^ (n' + 3) := pow2_mono (by omega : 3 ≤ n' + 3)
            omega
    · -- k1 = n - 1
      rw [hk_n1, show n - 1 + 1 = n from by omega] at h_pre
      rw [hk_n1] at hzt_len
      have h_r_n : rdata (List.replicate n false ++ true :: zt) =
          ([0] : zF) ^ (4 * n) +> ([1, 0, 0, 0] +> rdata zt) := by
        rw [rdata, rdataOn_append, ← zeros_4k_rdataOn]; rfl
      rw [h_r_n] at h_pre
      have hc1 := cycle1_drain n (rdata zt) hu_len
      have hc2 := cycle2_shared n ([1, 0] +> rdata zt) hu_len
      dsimp only [nextSegP3After]; rw [ite_eq_right (by omega), ite_eq_left hk_n1]
      rcases zt with _ | ⟨b_zt, zt_tl⟩
      · -- zt = [] (N-1A)
        have h_r_end : ([1, 0] +> rdata []) = [1, 0, 0, 0] +> (default : zB) := by
          simp only [rdata, rdataOn_nil, append_cons, append_nil, z00]
        rw [h_r_end] at hc1 hc2
        have h_sp : ([1] : zF) ^ (4 * n + 2) +> data (false :: true
          :: (List.replicate n false ++ [true])) =
            [1, 1] +> (([1] : zF) ^ (4 * n) +> data (false :: true
              :: (List.replicate n false ++ [true]))) :=
          ones_split2 (4 * n) _
        rw [h_sp] at hc2
        have hd1 := tr_1000_to_D (([1] : zF) ^ (4 * n) +> data (false :: true
          :: (List.replicate n false ++ [true]))) default
        have hd2 := sweep_D (4 * n) (data (false :: true :: (List.replicate n false ++ [true])))
          ([0, 0, 0, 0, 1, 0] +> default)
        have h_rd2 : ([0] : zF) ^ (4 * n) +> ([0, 0, 0, 0, 1, 0] +> (default : zB)) =
            ([0] : zF) ^ (4 * n + 4) +> ([1] +> default) := by
          have h_4 : [0, 0, 0, 0, 1, 0] +> (default : zB) = ([0] : zF) ^ 4 +> ([1] +> default) := by
            simp only [append_cons, append_nil, z00]; rfl
          rw [h_4, ← zPar [0] (4 * n) 4]
        rw [h_rd2] at hd2
        have hd3 := c2_tail n ([1] +> default) hu_len
        exact reachesRes_trans (zPt h_pre (zPt hc1 (zPt hc2 (zPt (z02 hd1 hd2) hd3))))
          (post_n1a n hu_len)
      · -- zt = [true] (N-1B)
        have hzt_nil : zt_tl = [] := by
          rcases zt_tl with _ | _
          · rfl
          · simp only [List.length_cons] at hzt_len; omega
        subst hzt_nil
        have hb_true : b_zt = true := hzt_ntz
        subst hb_true
        have h_r_end : ([1, 0] +> rdata [true]) = [1, 0, 1] +> (default : zB) := by
          simp only [rdata, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons, append_nil, z00]
        rw [h_r_end] at hc1 hc2
        have hd1 : (((([1] : zF) ^ (4 * n + 2) +> data (false :: true
          :: (List.replicate n false ++ [true]))) {{Q_A}}> ([1, 0, 1] +> default))) [target_tm]⊢⁺
            ((([1] : zF) ^ (4 * n + 5) +> data (false :: true :: (List.replicate n false
              ++ [true]))) {{Q_A}}> ([0, 0, 0, 0] +> default)) := by
          have h_sp1 : ([1] : zF) ^ (4 * n + 2) +> data (false :: true
            :: (List.replicate n false ++ [true])) =
              [1, 1] +> (([1] : zF) ^ (4 * n) +> data (false :: true
                :: (List.replicate n false ++ [true]))) :=
            ones_split2 (4 * n) _
          have h_sp2 : ([1] : zF) ^ (4 * n + 5) +> data (false :: true
            :: (List.replicate n false ++ [true])) =
              [1, 1, 1, 1, 1] +> (([1] : zF) ^ (4 * n) +> data (false :: true
                :: (List.replicate n false ++ [true]))) := by
            rw [show 4 * n + 5 = 5 + 4 * n from by omega, zPar [1] 5 (4 * n)]; rfl
          have h_r00 : ([0, 0, 0, 0] +> (default : zB)) = default := rd0_default
          have h_r101 : ([1, 0, 1] +> (default : zB)) = [1, 0, 1, 0, 0, 0] +> default := by
            simp only [append_cons, append_nil, z00]
          rw [h_sp1, h_sp2, h_r00, h_r101]; execN 7
        have hd2 := tr_A_0000 (([1] : zF) ^ (4 * n + 5) +> data (false :: true
          :: (List.replicate n false ++ [true]))) default
        have hd3 := sweep_D (4 * n + 5) (data (false :: true :: (List.replicate n false ++ [true])))
          ([0, 0, 0, 1] +> default)
        have h_rd3 : ([0] : zF) ^ (4 * n + 5) +> ([0, 0, 0, 1] +> (default : zB)) =
            ([0] : zF) ^ (4 * n + 4) +> ([0, 0, 0, 0, 1] +> default) := by
          have h_3 : [0, 0, 0, 1] +> (default : zB) = ([0] : zF) ^ 3 +> ([1] +> default) := rfl
          rw [h_3, ← zPar [0] (4 * n + 5) 3, show 4 * n + 5 + 3 = (4 * n + 4) + 4 from by
            omega, zPar [0] (4 * n + 4) 4]; rfl
        rw [h_rd3] at hd3
        have hd4 := c2_tail n ([0, 0, 0, 0, 1] +> default) hu_len
        exact reachesRes_trans (zPt h_pre (zPt hc1 (zPt hc2 (zPt hd1 (zPt (z02 hd2 hd3) hd4)))))
          (post_n1b n hu_len)
    · -- k1 = n (Halt)
      have hzt_nil : zt = [] := by
        rcases zt with _ | _
        · rfl
        · simp only [List.length_cons] at hzt_len; omega
      dsimp only [nextSegP3After]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hzt_nil] at h_pre
      exact reachesRes_trans h_pre (prehalt_from_n_plus_1 n hu_len)


/-! ## Full Word-Run Invariant, `stepMacro`, Soundness, and Halting Exits -/

private def rTailB (b : Bool) (zn : List Bool) : List (TokR × ℕ) :=
  match b with
  | false => (.R1100, 0) :: (.R0, 0) :: encRRdata zn
  | true => (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdata zn

private def pushL3AfterLF0 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L3, d) :: rest => (.LF, 0) :: (.L3, d + 1) :: rest
  | rest => (.LF, 0) :: (.L3, 0) :: rest

private def stepLF_mB (d0 : ℕ) (lr : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d0 with
  | 0 => pushL3AfterLF0 lr
  | d0' + 1 => (.LF, 0) :: (.L3, 0) :: (.LF, d0') :: lr

private def stepLF_mE_R10 (dL : ℕ) (lr : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match dL with
  | 0 | 1 => pushL3AfterLF0 lr
  | dL' + 2 => (.LF, 0) :: (.L3, 0) :: (.LF, dL') :: lr

private def dropFalse3 (u : List Bool) : Option (List Bool) :=
  if u.take 3 = [false, false, false] then some (u.drop 3) else none

private def inc2 (z : List Bool) : List Bool := incB (incB z)
private def inc4 (z : List Bool) : List Bool := inc2 (inc2 z)
private def jump7 (z : List Bool) : List Bool := inc4 (inc2 (incB z))

private def stepMacroP3Fallback (b : Bool) (u z : List Bool) : Option Sys :=
  let zn := incB z
  if 0 < rem u ∧ zn.length ≤ u.length then
    some (mkSys .mB (encodeW u) ((.R3, 0) :: rTailB b zn))
  else
    match nextSeg .modeP3 b u z with
    | .seg (m2, w2, z2) => some (mkSys .mA (encodeW w2) (encodeRmA m2 z2))
    | .preHalt n_val => some (preHaltSys n_val)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .mA =>
      let L := s.L
      let R := s.R
      if R = rHalt 0 ∨ R = rHalt 1 ∨ R = rHalt 2 then
        none
      else if L = [(.LF, 1), (.L3, 0)] ∧ R = [(.R10, 0)] then
        some (mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R1100, 0), (.R10, 0)])
      else
        match decodeW L, decodeRmA R with
        | false :: b :: u, some (m, z) =>
            if u.length < 2 then none
            else
              match m with
              | .modeP3 =>
                  match dropFalse3 u with
                  | some u_rest =>
                      let z_jump := jump7 z
                      if z_jump.length ≤ u.length then
                        let u2 := [true, true, true] ++ u_rest
                        some (mkSys .mA (encodeW (false :: b :: u2)) (encodeRmA .modeP3 z_jump))
                      else
                        stepMacroP3Fallback b u z
                  | none => stepMacroP3Fallback b u z
              | _ =>
                  match nextSeg m b u z with
                  | .seg (m2, w2, z2) => some (mkSys .mA (encodeW w2) (encodeRmA m2 z2))
                  | .preHalt n_val => some (preHaltSys n_val)
        | _, _ => none
  | .mB =>
      match s.L, s.R with
      | (.L3, d0) :: lr, (_, q) :: rt =>
          some (mkSys .mB lr ((.R3, q + d0 + 1) :: rt))
      | (.LF, d0) :: lr, R@(_ :: _) =>
          some (mkSys .mE (stepLF_mB d0 lr) R)
      | _, _ => none
  | .mE =>
      match s.R with
      | (.R3, d0) :: rt =>
          some (mkSys .mE (pushRun .LF d0 s.L) rt)
      | (.R1100, 0) :: rt =>
          some (mkSys .mA s.L ((.R0, 0) :: (.R0, 0) :: rt))
      | (_, _) :: rt =>
          match s.L with
          | (_, dL) :: lr => some (mkSys .mA (stepLF_mE_R10 dL lr) rt)
          | [] => none
      | [] => none

private def ValidMode : WordMode → List (TokL × ℕ) → List (TokR × ℕ) → Prop
  | .mA, L, R =>
      (L = [(.LF, 1), (.L3, 0)] ∧ R = [(.R10, 0)]) ∨
      (R = rHalt 0 ∨ R = rHalt 1 ∨ R = rHalt 2) ∨
      (∃ m z, R = encodeRmA m z ∧ ValidSeg (m, decodeW L, z))
  | .mB, L, R =>
      ∃ q b zn, R = (.R3, q) :: rTailB b zn ∧
        zn ≠ [] ∧ NoTrailZero zn ∧
        0 < rem (decodeW L) ∧
        2 ≤ q + (decodeW L).length ∧
        zn.length ≤ q + (decodeW L).length
  | .mE, L, R =>
      (L = [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] ∧ R = [(.R1100, 0), (.R10, 0)]) ∨
      (∃ q b zn u_e, L = encodeW (false :: u_e) ∧ R = (.R3, q) :: rTailB b zn ∧
        zn ≠ [] ∧ NoTrailZero zn ∧ 2 ≤ q + u_e.length ∧ zn.length ≤ q + u_e.length) ∨
      (∃ b zn u_new, L = encodeW (false :: false :: u_new) ∧ R = rTailB b zn ∧
        zn ≠ [] ∧ NoTrailZero zn ∧ 2 ≤ u_new.length ∧ zn.length ≤ u_new.length)

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧
  MergedRunFrames specR s.R ∧
  AnchoredFrames specR s.R ∧
  ValidMode s.mode s.L s.R

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L := by
  induction L with
  | nil => trivial
  | cons f rest ih =>
      cases rest with
      | nil => exact Or.inr ⟨1, by decide, by decide⟩
      | cons _ _ => exact ih

private theorem decodeW_pushRun (t : TokL) (k : ℕ) (L : List (TokL × ℕ)) :
    decodeW (pushRun t k L) = List.replicate (k + 1) (boolOfTok t) ++ decodeW L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t', d⟩
      dsimp only [pushRun]
      split_ifs with h
      · subst h
        simp only [decodeW, ← List.append_assoc, ← List.replicate_add]
        exact congrArg (· ++ decodeW rest) (congrArg (List.replicate · _) (by omega))
      · rfl

private theorem decodeW_encodeW : ∀ w : List Bool, decodeW (encodeW w) = w
  | [] => rfl
  | b :: w => by
      dsimp only [encodeW]
      rw [decodeW_pushRun, List.replicate_one, List.singleton_append, decodeW_encodeW w]
      cases b <;> rfl

private theorem decodeW_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    decodeW ((t, d) :: rest) = List.replicate (d + 1) (boolOfTok t) ++ decodeW rest := rfl

@[simp] private theorem frameBitLen_R0 : frameBitLen specR (.R0, 0) = 1 := rfl
@[simp] private theorem frameBitLen_R10 : frameBitLen specR (.R10, 0) = 2 := rfl
@[simp] private theorem frameBitLen_R1100 : frameBitLen specR (.R1100, 0) = 4 := rfl
@[simp] private theorem stackBitLen_cons_R (f : TokR × ℕ) (rs : List (TokR × ℕ)) :
    stackBitLen specR (f :: rs) = frameBitLen specR f + stackBitLen specR rs := rfl
@[simp] private theorem eR_nil : eR [] = default := rfl
@[simp] private theorem eR_cons_R0 (rs : List (TokR × ℕ)) : eR ((.R0, 0) :: rs) = [0] +> eR rs := by
  simp only [eR, encHalf_cons]; rfl
@[simp] private theorem eR_cons_R10 (rs : List (TokR × ℕ)) : eR ((.R10, 0) :: rs) = [1,
  0] +> eR rs := by
  simp only [eR, encHalf_cons]; rfl
@[simp] private theorem eR_cons_R1100 (rs : List (TokR × ℕ)) : eR ((.R1100, 0) :: rs) = [1, 1, 0,
  0] +> eR rs := by
  simp only [eR, encHalf_cons]; rfl

private theorem step1_to_headLeft (q q' : Fin 6) (x w : Fin 2) (rs : List (Fin 2))
    (l r : ListBlank (Fin 2))
    (hm : target_tm q x = some (some q', Stmt.write w Dir.left)) :
    ((l {{q}}> ((x :: rs) +> r)) [target_tm]⊢^{1} (l <{{q'}} ((w :: rs) +> r))) := by
  rw [zMo]
  simp [step, hm, Turing.Tape.write, Turing.Tape.move, ListBlank.append]

private theorem eL_eq_data_decodeW : ∀ L : List (TokL × ℕ), eL L = data (decodeW L)
  | [] => rfl
  | (t, d) :: rest => by
      dsimp only [eL, decodeW]
      rw [encHalf_cons, show specL.stride t * d + specL.offset t = d + 1 from by
        cases t <;> dsimp [specL] <;> omega]
      change (specL.word t) ^ (d + 1) +> eL rest = data (List.replicate (d + 1) (boolOfTok t)
        ++ decodeW rest)
      rw [eL_eq_data_decodeW rest]
      induction d with
      | zero => cases t <;> rfl
      | succ d ih =>
          rw [zPsr (specL.word t) (d + 1) (data (decodeW rest)), ih]
          cases t <;> rfl

private theorem encodeW_decodeW : ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L
    → encodeW (decodeW L) = L
  | [], _ => rfl
  | [(t, 0)], _ => by cases t <;> rfl
  | [(t, d + 1)], hm => by
      have ih := encodeW_decodeW (L := [(t, d)]) (fun h0 => by cases t <;> nomatch h0)
      have hsplit : decodeW [(t, d + 1)] = boolOfTok t :: decodeW [(t, d)] := by
        simp only [decodeW, List.replicate_succ, List.cons_append]
      rw [hsplit]
      dsimp only [encodeW]
      rw [ih]
      cases t <;> rfl
  | (t₁, 0) :: (t₂, d₂) :: rest, hm => by
      have hne : t₁ ≠ t₂ := hm.2.1 (by cases t₁ <;> decide)
      have ih := encodeW_decodeW (L := (t₂, d₂) :: rest) hm.2.2
      rw [decodeW_cons, List.replicate_one, List.singleton_append]
      dsimp only [encodeW]
      rw [ih]
      cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | rfl
  | (t₁, d₁ + 1) :: (t₂, d₂) :: rest, hm => by
      have hm' : MergedRunFrames specL ((t₁, d₁) :: (t₂, d₂) :: rest) :=
        mergedRunFrames_decrement (by cases t₁ <;> decide) hm
      have ih := encodeW_decodeW (L := (t₁, d₁) :: (t₂, d₂) :: rest) hm'
      have hsplit : decodeW ((t₁, d₁ + 1) :: (t₂, d₂) :: rest) =
          boolOfTok t₁ :: decodeW ((t₁, d₁) :: (t₂, d₂) :: rest) := by
        rw [decodeW_cons t₁ (d₁ + 1), List.replicate_succ, List.cons_append, ← decodeW_cons t₁ d₁]
      rw [hsplit]
      dsimp only [encodeW]
      rw [ih]
      cases t₁ <;> rfl
termination_by L _ => (decodeW L).length
decreasing_by
  all_goals (simp only [decodeW, List.length_append, List.length_replicate, List.length_nil]; omega)

private theorem trimR_eq_self_of_noTrailZero : ∀ {z : List Bool}, NoTrailZero z → trimR z = z
  | [], _ => rfl
  | [true], _ => rfl
  | [false], h => nomatch h
  | b₁ :: b₂ :: rest, h => by
      have ih := trimR_eq_self_of_noTrailZero (z := b₂ :: rest) h
      have hne : trimR (b₂ :: rest) ≠ [] := by rw [ih]; intro hc; nomatch hc
      cases b₁
      · rw [trimR_false_cons_of_ne_nil _ hne, ih]
      · rw [trimR_true_cons, ih]
termination_by z _ => z.length

private theorem encRRdata_eq_ntz {z : List Bool} (h : NoTrailZero z) : encRRdata z
    = encRRdataNtz z := by
  dsimp only [encRRdata]; rw [trimR_eq_self_of_noTrailZero h]

private theorem mrgR_encRRdataNtz : ∀ z : List Bool, MergedRunFrames specR (encRRdataNtz z)
  | [] => trivial
  | [true] => fun _ => rfl
  | [false] => trivial
  | false :: b₂ :: rest =>
      mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
        (mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
          (mrgR_encRRdataNtz (b₂ :: rest)))))
  | true :: b₂ :: rest =>
      mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
        (mergedRunFrames_cons_fixed rfl (mrgR_encRRdataNtz (b₂ :: rest))))

private theorem mrgR_encodeRmA (m : SegMode) (z : List Bool) : MergedRunFrames specR
    (encodeRmA m z) := by
  have hrs : MergedRunFrames specR (encRRdata z) := mrgR_encRRdataNtz (trimR z)
  cases m <;> dsimp only [encodeRmA] <;> (try split_ifs) <;>
    repeat'
      (first
        | exact hrs
        | trivial
        | exact fun _ => rfl
        | apply mergedRunFrames_cons_fixed rfl)

private theorem anchR_encRRdataNtz : ∀ {z : List Bool}, NoTrailZero z → z ≠ [] →
    AnchoredFrames specR (encRRdataNtz z)
  | [], _, hne => absurd rfl hne
  | [true], _, _ => Or.inl ⟨1, by decide, by decide⟩
  | [false], h, _ => nomatch h
  | false :: b₂ :: rest, h, _ => by
      have ih := anchR_encRRdataNtz (z := b₂ :: rest) h (by intro hc; nomatch hc)
      have hne : encRRdataNtz (b₂ :: rest) ≠ [] := by
        cases b₂ with
        | true => cases rest <;> intro hc <;> nomatch hc
        | false =>
            cases rest with
            | nil => nomatch h
            | cons _ _ => intro hc; nomatch hc
      exact anchoredFrames_cons_of_ne_nil _ (by intro hc; nomatch hc)
        (anchoredFrames_cons_of_ne_nil _ (by intro hc; nomatch hc)
          (anchoredFrames_cons_of_ne_nil _ (by intro hc; nomatch hc)
            (anchoredFrames_cons_of_ne_nil _ hne ih)))
  | true :: b₂ :: rest, h, _ => by
      have ih := anchR_encRRdataNtz (z := b₂ :: rest) h (by intro hc; nomatch hc)
      have hne : encRRdataNtz (b₂ :: rest) ≠ [] := by
        cases b₂ with
        | true => cases rest <;> intro hc <;> nomatch hc
        | false =>
            cases rest with
            | nil => nomatch h
            | cons _ _ => intro hc; nomatch hc
      exact anchoredFrames_cons_of_ne_nil _ (by intro hc; nomatch hc)
        (anchoredFrames_cons_of_ne_nil _ (by intro hc; nomatch hc)
          (anchoredFrames_cons_of_ne_nil _ hne ih))
termination_by z _ _ => z.length

private theorem anchR_encodeRmA (m : SegMode) (z : List Bool) : AnchoredFrames specR
    (encodeRmA m z) := by
  by_cases hnil : trimR z = []
  · have hrs0 : encRRdata z = [] := by dsimp only [encRRdata]; rw [hnil]; rfl
    cases m <;> simp only [encodeRmA, hrs0, ↓reduceIte] <;>
      repeat' (first | trivial | exact Or.inl ⟨1, by decide, by decide⟩)
  · have hntz : NoTrailZero (trimR z) := noTrailZero_trimR z
    have hanch : AnchoredFrames specR (encRRdata z) := anchR_encRRdataNtz hntz hnil
    have hne : encRRdata z ≠ [] := by
      dsimp only [encRRdata]
      cases htz : trimR z with
      | nil => exact absurd htz hnil
      | cons b₁ tl =>
          rw [htz] at hntz
          cases tl with
          | nil =>
              cases b₁ with
              | false => nomatch hntz
              | true => intro hc; nomatch hc
          | cons b₂ _ => cases b₁ <;> intro hc <;> nomatch hc
    cases m <;> simp only [encodeRmA, hne, ↓reduceIte] <;>
      repeat' (first | exact hanch | apply anchoredFrames_cons_of_ne_nil _ (by
        first | exact hne | (intro hc; nomatch hc)))

private theorem eR_encRRdataNtz : ∀ {z : List Bool}, NoTrailZero z → eR (encRRdataNtz z) = rdata z
  | [], _ => by simp only [encRRdataNtz, eR_nil, rdata, rdataOn_nil]
  | [true], _ => by
      simp only [encRRdataNtz, eR_cons_R10, eR_nil, rdata, rdataOn_cons, rdataOn_nil, rblock, rd1,
        append_cons, append_nil, z00]
  | [false], h => nomatch h
  | false :: b₂ :: rest, h => by
      have ih := eR_encRRdataNtz (z := b₂ :: rest) h
      simp only [encRRdataNtz, eR_cons_R0, ih, rdata, rdataOn_cons, rblock, rd0, append_cons,
        append_nil]
  | true :: b₂ :: rest, h => by
      have ih := eR_encRRdataNtz (z := b₂ :: rest) h
      simp only [encRRdataNtz, eR_cons_R10, eR_cons_R0, ih, rdata, rdataOn_cons, rblock, rd1,
        append_cons, append_nil]
termination_by z _ => z.length

private theorem eR_encRRdata (z : List Bool) : eR (encRRdata z) = rdata z := by
  dsimp only [encRRdata]
  rw [eR_encRRdataNtz (noTrailZero_trimR z), rdata_trimR]

private theorem encRRdata_eq_nil_iff (z : List Bool) : encRRdata z = [] ↔ trimR z = [] := by
  dsimp only [encRRdata]
  have hntz := noTrailZero_trimR z
  cases htz : trimR z with
  | nil => simp [encRRdataNtz]
  | cons b₁ tl =>
      rw [htz] at hntz
      cases tl with
      | nil =>
          cases b₁
          · nomatch hntz
          · simp [encRRdataNtz]
      | cons b₂ _ =>
          cases b₁ <;> simp [encRRdataNtz]

private theorem eR_encodeRmA (m : SegMode) (z : List Bool) : eR (encodeRmA m z)
    = modePfx m +> rdata z := by
  by_cases hrs : encRRdata z = []
  · have htr : trimR z = [] := (encRRdata_eq_nil_iff z).mp hrs
    have hrd : rdata z = default := by rw [← rdata_trimR, htr]; rfl
    cases m <;> simp only [encodeRmA, hrs, hrd, ↓reduceIte, modePfx,
      eR_nil, eR_cons_R0, eR_cons_R10, append_cons, append_nil, z00]
  · cases m <;> simp only [encodeRmA, hrs, ↓reduceIte, modePfx,
      eR_cons_R0, eR_cons_R10, eR_encRRdata, append_cons, append_nil]

private theorem bitLen_encRRdataNtz : ∀ {z : List Bool}, NoTrailZero z → z ≠ [] →
    stackBitLen specR (encRRdataNtz z) = 4 * z.length - 2
  | [], _, hne => absurd rfl hne
  | [true], _, _ => rfl
  | [false], h, _ => nomatch h
  | false :: b₂ :: rest, h, _ => by
      have ih := bitLen_encRRdataNtz (z := b₂ :: rest) h (by intro hc; nomatch hc)
      have hlen : 1 ≤ (b₂ :: rest).length := by simp
      simp only [encRRdataNtz, stackBitLen_cons_R, frameBitLen_R0, ih, List.length_cons] at hlen ⊢
      omega
  | true :: b₂ :: rest, h, _ => by
      have ih := bitLen_encRRdataNtz (z := b₂ :: rest) h (by intro hc; nomatch hc)
      have hlen : 1 ≤ (b₂ :: rest).length := by simp
      simp only [encRRdataNtz, stackBitLen_cons_R, frameBitLen_R10, frameBitLen_R0, ih,
        List.length_cons] at hlen ⊢
      omega
termination_by z _ _ => z.length

private theorem decRdata_encRRdataNtz : ∀ {z : List Bool}, NoTrailZero z → z ≠ [] →
    decRdata (encRRdataNtz z) = some z
  | [], _, hne => absurd rfl hne
  | [true], _, _ => rfl
  | [false], h, _ => nomatch h
  | false :: b₂ :: rest, h, _ => by
      have ih := decRdata_encRRdataNtz (z := b₂ :: rest) h (by intro hc; nomatch hc)
      change Option.map (false :: ·) (decRdata (encRRdataNtz (b₂ :: rest)))
        = some (false :: b₂ :: rest)
      rw [ih]; rfl
  | true :: b₂ :: rest, h, _ => by
      have ih := decRdata_encRRdataNtz (z := b₂ :: rest) h (by intro hc; nomatch hc)
      change Option.map (true :: ·) (decRdata (encRRdataNtz (b₂ :: rest)))
        = some (true :: b₂ :: rest)
      rw [ih]; rfl
termination_by z _ _ => z.length

private theorem decodeRmA_encodeRmA_ge2 (m : SegMode) (b₁ b₂ : Bool) (rest : List Bool)
    (hntz : NoTrailZero (b₁ :: b₂ :: rest)) :
    decodeRmA (encodeRmA m (b₁ :: b₂ :: rest)) = some (m, b₁ :: b₂ :: rest) := by
  have hntz2 : NoTrailZero (b₂ :: rest) := hntz
  have hsub_ne : encRRdataNtz (b₂ :: rest) ≠ [] := by
    cases b₂ with
    | true => cases rest <;> intro hc <;> nomatch hc
    | false =>
        cases rest with
        | nil => nomatch hntz2
        | cons _ _ => intro hc; nomatch hc
  have hrs_eq : encRRdata (b₁ :: b₂ :: rest) = encRRdataNtz (b₁ :: b₂ :: rest) :=
    encRRdata_eq_ntz hntz
  have hdec : decRdata (encRRdataNtz (b₁ :: b₂ :: rest)) = some (b₁ :: b₂ :: rest) :=
    decRdata_encRRdataNtz hntz (by intro hc; nomatch hc)
  have hbl : stackBitLen specR (encRRdataNtz (b₁ :: b₂ :: rest)) = 4 * (rest.length + 2) - 2 :=
    bitLen_encRRdataNtz hntz (by intro hc; nomatch hc)
  cases hs : encRRdataNtz (b₂ :: rest) with
  | nil => exact absurd hs hsub_ne
  | cons f₀ tl₀ =>
      cases b₁ with
      | false =>
          have hrs_form : encRRdataNtz (false :: b₂ :: rest) =
              (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: f₀ :: tl₀ := by
            simp only [encRRdataNtz, hs]
          have hbl_tl : frameBitLen specR f₀ + stackBitLen specR tl₀
            = 4 * (rest.length + 2) - 6 := by
            rw [hrs_form] at hbl
            simp only [stackBitLen_cons_R, frameBitLen_R0] at hbl
            omega
          rw [hrs_form] at hdec
          cases m <;>
          · dsimp only [encodeRmA]
            rw [hrs_eq, hrs_form]
            dsimp only [decodeRmA]
            simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and,
              ↓reduceIte]
            simp only [stackBitLen_cons_R, frameBitLen_R0, frameBitLen_R10, hbl_tl]
            split_ifs <;> first | (rw [hdec]; rfl) | omega
      | true =>
          have hrs_form : encRRdataNtz (true :: b₂ :: rest) =
              (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: f₀ :: tl₀ := by
            simp only [encRRdataNtz, hs]
          have hbl_tl : frameBitLen specR f₀ + stackBitLen specR tl₀
            = 4 * (rest.length + 2) - 6 := by
            rw [hrs_form] at hbl
            simp only [stackBitLen_cons_R, frameBitLen_R10, frameBitLen_R0] at hbl
            omega
          rw [hrs_form] at hdec
          cases m <;>
          · dsimp only [encodeRmA]
            rw [hrs_eq, hrs_form]
            dsimp only [decodeRmA]
            simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and,
              ↓reduceIte]
            simp only [stackBitLen_cons_R, frameBitLen_R0, frameBitLen_R10, hbl_tl]
            split_ifs <;> first | (rw [hdec]; rfl) | omega

private theorem decodeRmA_encodeRmA_dominates (m : SegMode) (z : List Bool) (hntz : NoTrailZero z) :
    ∃ m_c z_c,
      decodeRmA (encodeRmA m z) = some (m_c, z_c) ∧
      encodeRmA m_c z_c = encodeRmA m z ∧
      NoTrailZero z_c ∧
      z_c.length ≤ max 1 z.length ∧
      capExp m_c z_c ≤ capExp m z := by
  rcases z with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
  · cases m <;>
      first
      | exact ⟨.modeP3, [], rfl, rfl, trivial, by decide, by decide⟩
      | exact ⟨.modeP10, [], rfl, rfl, trivial, by decide, by decide⟩
      | exact ⟨.modeP0010, [], rfl, rfl, trivial, by decide, by decide⟩
      | exact ⟨.modeP3, [true], rfl, rfl, rfl, by decide, by decide⟩
  · cases b₁
    · nomatch hntz
    · cases m <;>
        first
        | exact ⟨.modeP3, [true], rfl, rfl, rfl, by decide, by decide⟩
        | exact ⟨.modeP10, [], rfl, rfl, trivial, by decide, by decide⟩
        | exact ⟨.modeP1, [true], rfl, rfl, rfl, by decide, by decide⟩
        | exact ⟨.modeP0010, [], rfl, rfl, trivial, by decide, by decide⟩
        | exact ⟨.modeP10, [true], rfl, rfl, rfl, by decide, by decide⟩
        | exact ⟨.modeP100, [true], rfl, rfl, rfl, by decide, by decide⟩
        | exact ⟨.modeP0010, [true], rfl, rfl, rfl, by decide, by decide⟩
        | exact ⟨.modeP00010, [true], rfl, rfl, rfl, by decide, by decide⟩
  · exact ⟨m, b₁ :: b₂ :: rest, decodeRmA_encodeRmA_ge2 m b₁ b₂ rest hntz,
      rfl, hntz, Nat.le_max_right 1 _, le_rfl⟩

/-! ## Step-Count & Progress Helpers -/

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem multiStep_mA_to_mA_ge_3 {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {n : ℕ}
    (hn : 0 < n)
    (hms : (evalCfg (mkSys .mA L R)) [target_tm]⊢^{n} evalCfg (mkSys .mA L' R')) :
    3 ≤ n := by
  rcases n with _ | _ | _ | n'
  · omega
  · dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView] at hms
    rw [zMo] at hms
    dsimp only [step] at hms
    rcases fin2_cases (encHalf specR Fin.elim0 R).head with h0 | h0 <;>
      simp [h0, target_tm] at hms
  · dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView] at hms
    rw [zMs, zMo] at hms
    dsimp only [step] at hms
    rcases fin2_cases (encHalf specR Fin.elim0 R).head with h0 | h0 <;>
    · simp only [h0, target_tm, Option.map_some, Option.bind_some,
        Turing.Tape.write, Turing.Tape.move, append_cons, append_nil] at hms
      rcases fin2_cases (encHalf specR Fin.elim0 R).tail.head with h1 | h1 <;>
        simp [step, h1, target_tm] at hms
  · omega

private theorem topBitLen_encodeRmA_le_2 (m : SegMode) (z : List Bool) :
    topFrameBitLen specR (encodeRmA m z) ≤ 2 := by
  have hrs : ∀ w, topFrameBitLen specR (encRRdataNtz w) ≤ 2 := by
    intro w
    rcases w with _ | ⟨b₁, _ | ⟨b₂, _⟩⟩
    · decide
    · cases b₁ <;> decide
    · cases b₁ <;> simp [encRRdataNtz, topFrameBitLen, frameBitLen_R0, frameBitLen_R10]
  by_cases h : encRRdata z = []
  · cases m <;> simp [encodeRmA, h, topFrameBitLen, frameBitLen_R0, frameBitLen_R10]
  · cases m <;> simp [encodeRmA, h, topFrameBitLen, frameBitLen_R0, frameBitLen_R10]
    exact hrs (trimR z)

private theorem not_popsTop_encodeW_false (w₁ w₂ : List Bool) :
    ¬ PopsTop (encodeW (false :: w₁)) (encodeW (false :: w₂)) := by
  rintro ⟨f, hf⟩
  have hm : MergedRunFrames specL (encodeW (false :: w₁)) := mrgL_encodeW (false :: w₁)
  have h1 : ∃ d₁ r₁, encodeW (false :: w₁) = (.LF, d₁) :: r₁ := by
    rw [show encodeW (false :: w₁) = pushRun .LF 0 (encodeW w₁) from rfl]
    cases encodeW w₁ with
    | nil => exact ⟨0, [], rfl⟩
    | cons f' r' =>
        rcases f' with ⟨t', d'⟩
        dsimp only [pushRun]
        split_ifs with heq
        · subst heq; exact ⟨d' + 1, r', rfl⟩
        · exact ⟨0, (t', d') :: r', rfl⟩
  have h2 : ∃ d₂ r₂, encodeW (false :: w₂) = (.LF, d₂) :: r₂ := by
    rw [show encodeW (false :: w₂) = pushRun .LF 0 (encodeW w₂) from rfl]
    cases encodeW w₂ with
    | nil => exact ⟨0, [], rfl⟩
    | cons f' r' =>
        rcases f' with ⟨t', d'⟩
        dsimp only [pushRun]
        split_ifs with heq
        · subst heq; exact ⟨d' + 1, r', rfl⟩
        · exact ⟨0, (t', d') :: r', rfl⟩
  rcases h1 with ⟨d₁, r₁, he1⟩
  rcases h2 with ⟨d₂, r₂, he2⟩
  rw [he1] at hm
  rw [he1, he2] at hf
  injection hf with hf_hd hf_tl
  subst hf_hd
  subst hf_tl
  exact hm.2.1 (by decide) rfl

private theorem step_inc_rdata (b : Bool) (u z : List Bool) (hu : 0 < rem u) :
    (Conf (false :: b :: u) ([0, 0, 0] +> rdata z)) [target_tm]⊢⁺
    Conf (false :: b :: incB u) ([0, 0, 0] +> rdata (incB z)) := by
  have hz0 : rdata z = rdataOn (z ++ [false]) default :=
    (rdata_append_replicate_false z 1).symm
  have hz_rem : 0 < rem (z ++ [false]) := by
    rw [rem_append]; simp only [rem]; have := pow2_pos z.length; omega
  have h1 := step_inc_on b u (z ++ [false]) default hu hz_rem
  rw [← hz0] at h1
  change _ [target_tm]⊢⁺ Conf (false :: b :: incB u) ([0, 0, 0] +> rdata
    (incB (z ++ [false]))) at h1
  rwa [rdata_incB_append_false] at h1

private def IsIncJump (k : Nat) (f : List Bool → List Bool) : Prop :=
  (∀ {z}, NoTrailZero z → NoTrailZero (f z)) ∧
  (∀ {u}, k ≤ rem u → rem (f u) = rem u - k) ∧
  (∀ b {u} z, k ≤ rem u →
    (Conf (false :: b :: u) ([0, 0, 0] +> rdata z)) [target_tm]⊢⁺
    Conf (false :: b :: f u) ([0, 0, 0] +> rdata (f z)))

private theorem isIncJump_one : IsIncJump 1 incB :=
  ⟨fun h => noTrailZero_incB h, fun hu => rem_incB _ hu, fun b {u} z hu => step_inc_rdata b u z hu⟩

private theorem isIncJump_comp {k₁ k₂ k : Nat} {f₁ f₂ g : List Bool → List Bool}
    (h₁ : IsIncJump k₁ f₁) (h₂ : IsIncJump k₂ f₂)
    (hk : k = k₂ + k₁)
    (hg : ∀ z, g z = f₂ (f₁ z)) :
    IsIncJump k g := by
  subst hk
  refine ⟨fun {z} hz => by rw [hg]; exact h₂.1 (h₁.1 hz), ?_, ?_⟩
  · intro u hu
    rw [hg]
    have hr1 := h₁.2.1 (u := u) (by omega)
    have hr2 := h₂.2.1 (u := f₁ u) (by omega)
    omega
  · intro b u z hu
    rw [hg u, hg z]
    have hr1 := h₁.2.1 (u := u) (by omega)
    exact zPt (h₁.2.2 b z (by omega)) (h₂.2.2 b (f₁ z) (by omega))

private theorem isIncJump_2 : IsIncJump 2 inc2 :=
  isIncJump_comp isIncJump_one isIncJump_one rfl (fun _ => rfl)
private theorem isIncJump_4 : IsIncJump 4 inc4 :=
  isIncJump_comp isIncJump_2 isIncJump_2 rfl (fun _ => rfl)
private theorem isIncJump_7 : IsIncJump 7 jump7 :=
  isIncJump_comp
    (isIncJump_comp isIncJump_one isIncJump_2 (k := 3) (g := fun z => inc2 (incB z)) rfl (fun _ =>
      rfl))
    isIncJump_4 rfl (fun _ => rfl)

private theorem mrgR_rTailB (b : Bool) (zn : List Bool) : MergedRunFrames specR (rTailB b zn) := by
  have hrs : MergedRunFrames specR (encRRdata zn) := mrgR_encRRdataNtz (trimR zn)
  cases b <;> dsimp only [rTailB] <;>
    repeat' (first | exact hrs | apply mergedRunFrames_cons_fixed rfl)

private theorem anchR_rTailB (b : Bool) {zn : List Bool} (hntz : NoTrailZero zn) (hne : zn ≠ []) :
    AnchoredFrames specR (rTailB b zn) := by
  have hrs : AnchoredFrames specR (encRRdata zn) := by
    rw [encRRdata_eq_ntz hntz]; exact anchR_encRRdataNtz hntz hne
  have hrs_ne : encRRdata zn ≠ [] := by
    intro hc; exact hne (by
      rw [← trimR_eq_self_of_noTrailZero hntz]; exact (encRRdata_eq_nil_iff zn).mp hc)
  cases b <;> dsimp only [rTailB] <;>
    repeat' (first | exact hrs | apply anchoredFrames_cons_of_ne_nil _ (by
      first | exact hrs_ne | (intro hc; nomatch hc)))

private theorem eR_rTailB_false (zn : List Bool) :
    eR (rTailB false zn) = [1, 1, 0, 0, 0] +> rdata zn := by
  simp only [rTailB, eR_cons_R1100, eR_cons_R0, eR_encRRdata, append_cons, append_nil]

private theorem eR_rTailB_true (zn : List Bool) :
    eR (rTailB true zn) = [1, 0, 0, 0, 0] +> rdata zn := by
  simp only [rTailB, eR_cons_R10, eR_cons_R0, eR_encRRdata, append_cons, append_nil]

private theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ := by
  rw [h₁, h₂]
  exact @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ true true target_tm
    n q ls rs q' ls' rs' default default (fun _ => rfl) (fun _ => rfl) hc

private theorem evalCfg_s0_eq :
    evalCfg (mkSys .mA [(.LF, 1), (.L3, 0)] [(.R10, 0)]) =
      ([1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] +> default) {{0}}> ([1] +> default) := by
  simp only [evalCfg, qMode, vL, vR, applyView, encHalf, encRegs_zero, specL, specR,
    Nat.mul_zero, zPz, zPsl, zAnl, List.cons_append, List.nil_append,
    append_cons, append_nil, z00]

private theorem evalCfg_s1_eq :
    evalCfg (mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R1100, 0), (.R10, 0)]) =
      ([0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1] +> default) {{4}}> ([1, 1, 0, 0, 1] +> default) := by
  simp only [evalCfg, qMode, vL, vR, applyView, encHalf, encRegs_zero, specL, specR,
    Nat.mul_zero, zPz, zPsl, zAnl,
    append_cons, append_nil, z00]

private theorem evalCfg_s2_eq :
    evalCfg (mkSys .mA [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R0, 0), (.R0, 0), (.R10, 0)]) =
      ([1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1] +> default) {{0}}> ([0, 0, 1] +> default) := by
  simp only [evalCfg, qMode, vL, vR, applyView, encHalf, encRegs_zero, specL, specR,
    Nat.mul_zero, zPz, zPsl, zAnl,
    append_cons, append_nil, z00]

private theorem step_mA_to_mB (b : Bool) (u z : List Bool) (_hu : 0 < rem u) :
    ∃ n : ℕ, 21 ≤ n ∧
      (evalCfg (mkSys .mA (encodeW (false :: b :: u)) (encodeRmA .modeP3 z))) [target_tm]⊢^{n}
        evalCfg (mkSys .mB (encodeW u) ((.R3, 0) :: rTailB b (incB z))) := by
  have hs0 : evalCfg (mkSys .mA (encodeW (false :: b :: u)) (encodeRmA .modeP3 z)) =
      Conf (false :: b :: u) ([0, 0, 0] +> rdataOn (z ++ [false]) default) := by
    dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView]
    change (([1, 1] +> eL (encodeW (false :: b :: u))) {{Q_A}}> eR (encodeRmA .modeP3 z)) = _
    rw [eL_encodeW, eR_encodeRmA, modePfx, ← rdata_append_replicate_false z 1]; rfl
  have hz_rem : 0 < rem (z ++ [false]) := by
    rw [rem_append]; simp only [rem]; have := pow2_pos z.length; omega
  rcases exists_split_first_false hz_rem with ⟨k, s, hz_eq, h_inc_z⟩
  have h_r1 : [0, 0, 0] +> rdataOn (z ++ [false]) default =
      [0, 0, 0, 1] ^ k +> ([0, 0, 0, 0] +> ([0, 0, 0] +> rdataOn s default)) := by
    rw [hz_eq, rdataOn_append, rdataOn_replicate_true]; rfl
  have h1 := sweep_A_0001 k ([1, 1] +> data (false :: b :: u)) ([0, 0, 0,
    0] +> ([0, 0, 0] +> rdataOn s default))
  have h2 := tr_A_0000 ([1] ^ (4 * k) +> ([1, 1] +> data (false :: b :: u)))
    ([0, 0, 0] +> rdataOn s default)
  have h_l_eq : ([1] ^ (4 * k) +> ([1, 1] +> data (false :: b :: u))) =
      [1] ^ (4 * k + 2) +> data (false :: b :: u) := by rw [zPar [1] (4 * k) 2]; rfl
  rw [h_l_eq] at h1 h2
  have h3 := sweep_D (4 * k + 2) (data (false :: b :: u)) ([0, 0, 0,
    1] +> ([0, 0, 0] +> rdataOn s default))
  have h_r2 : [0] ^ (4 * k + 2) +> ([0, 0, 0, 1] +> ([0, 0, 0] +> rdataOn s default)) =
      [0, 0, 0, 0] +> ([0] +> rdata (incB z)) := by
    have hm : 4 * k + 2 = 2 + 4 * k := by omega
    rw [hm, zPar [0] 2 (4 * k)]
    change [0, 0] +> ([0] ^ (4 * k) +> ([0, 0, 0, 1, 0, 0, 0] +> rdataOn s default)) = _
    have h_comm : [0] ^ (4 * k) +> ([0, 0, 0, 1, 0, 0, 0] +> rdataOn s default) =
        [0, 0, 0] +> ([0] ^ (4 * k) +> ([1, 0, 0, 0] +> rdataOn s default)) := by
      have h_3 : [0, 0, 0, 1, 0, 0, 0] +> rdataOn s default = ([0] : zF) ^ 3 +>
        ([1, 0, 0, 0] +> rdataOn s default) := rfl
      rw [h_3, ← zPar [0] (4 * k) 3, show 4 * k + 3 = 3 + 4 * k from by
        omega, zPar [0] 3 (4 * k)]; rfl
    rw [h_comm, zeros_4k_rdataOn]
    change [0, 0] +> ([0, 0, 0] +> rdataOn (List.replicate k false) (rdataOn (true :: s) default))
      = _
    rw [← rdataOn_append]
    change [0, 0, 0, 0] +> ([0] +> rdata (List.replicate k false ++ true :: s)) = _
    rw [← h_inc_z, rdata_incB_append_false]
  rw [h_r2] at h3
  have h_pre : (evalCfg (mkSys .mA (encodeW (false :: b :: u)) (encodeRmA .modeP3 z))) [target_tm]⊢⁺
      ((data (false :: b :: u)) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z))) := by
    rw [hs0, Conf, h_r1]
    exact zSpp h1 (z02 h2 h3)
  rcases h_pre with ⟨n₁, hn₁, hms₁⟩
  cases b with
  | false =>
      have h4 : (((data (false :: false :: u)) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z))))
        [target_tm]⊢^{40}
          evalCfg (mkSys .mB (encodeW u) ((.R3, 0) :: rTailB false (incB z))) := by
        dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView]
        change (((0 :: [1, 1, 0, 1, 1]) +> data u) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z)))
          [target_tm]⊢^{40}
          (eL (encodeW u) <{{Q_B}} ([0, 1, 1] +> encHalf specR Fin.elim0
            ((.R3, 0) :: rTailB false (incB z))))
        rw [eL_encodeW, encHalf_cons, show specR.stride .R3 * 0 + specR.offset .R3 = 1 from rfl,
          pow_one_list]
        change (([0, 1, 1, 0, 1, 1] +> data u) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z)))
          [target_tm]⊢^{40}
          ((data u) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1] +> eR (rTailB false (incB z)))))
        rw [eR_rTailB_false, cfg_headLeft_eq_headRight Q_D 0 [1, 1, 0, 1, 1] [0, 0, 0, 0,
          0] (data u) (rdata (incB z))]
        have hchk := @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false false target_tm
          39 Q_D [1, 1, 0, 1, 1] [0, 0, 0, 0, 0, 0] 4 [] [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0]
          (data u) (rdata (incB z)) (by intro hc; contradiction) (by intro hc; contradiction) (by
            decide)
        have hlast := step1_to_headLeft 4 Q_B 0 0 [1, 1, 1, 1, 1, 1, 1, 0, 0,
          0] (data u) (rdata (incB z)) rfl
        exact Counter.multiStep_trans target_tm _ _ _ 39 1 hchk hlast
      exact ⟨n₁ + 40, by omega, Counter.multiStep_trans target_tm _ _ _ n₁ 40 hms₁ h4⟩
  | true =>
      have h4 : (((data (false :: true :: u)) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z))))
        [target_tm]⊢^{20}
          evalCfg (mkSys .mB (encodeW u) ((.R3, 0) :: rTailB true (incB z))) := by
        dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView]
        change (((0 :: [1, 1, 1, 1, 1]) +> data u) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z)))
          [target_tm]⊢^{20}
          (eL (encodeW u) <{{Q_B}} ([0, 1, 1] +> encHalf specR Fin.elim0
            ((.R3, 0) :: rTailB true (incB z))))
        rw [eL_encodeW, encHalf_cons, show specR.stride .R3 * 0 + specR.offset .R3 = 1 from rfl,
          pow_one_list]
        change (([0, 1, 1, 1, 1, 1] +> data u) <{{Q_D}} ([0, 0, 0, 0, 0] +> rdata (incB z)))
          [target_tm]⊢^{20}
          ((data u) <{{Q_B}} ([0, 1, 1] +> ([1, 1, 1] +> eR (rTailB true (incB z)))))
        rw [eR_rTailB_true, cfg_headLeft_eq_headRight Q_D 0 [1, 1, 1, 1, 1] [0, 0, 0, 0,
          0] (data u) (rdata (incB z))]
        have hchk := @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false false target_tm
          19 Q_D [1, 1, 1, 1, 1] [0, 0, 0, 0, 0, 0] 4 [] [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]
          (data u) (rdata (incB z)) (by intro hc; contradiction) (by intro hc; contradiction) (by
            decide)
        have hlast := step1_to_headLeft 4 Q_B 0 0 [1, 1, 1, 1, 1, 1, 0, 0, 0,
          0] (data u) (rdata (incB z)) rfl
        exact Counter.multiStep_trans target_tm _ _ _ 19 1 hchk hlast
      exact ⟨n₁ + 20, by omega, Counter.multiStep_trans target_tm _ _ _ n₁ 20 hms₁ h4⟩

private theorem sweep_B_exact : ∀ (k : Nat) (l r : zB),
    (([1] ^ k +> l) <{{Q_B}} ([0] +> r)) [target_tm]⊢^{3 * k}
      (l <{{Q_B}} ([0] +> ([1] ^ k +> r)))
  | 0, l, r => by simp only [zPz, append_nil]; rfl
  | k + 1, l, r => by
      rw [zPsr [1] k l, cfg_headLeft_eq_headRight Q_B 1 [] [0] ([1] ^ k +> l) r]
      have h1 := @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false false target_tm
        2 Q_B [] [1, 0] 4 [] [0, 1] ([1] ^ k +> l) r
        (by intro hc; contradiction) (by intro hc; contradiction) (by decide)
      have h1b := step1_to_headLeft 4 Q_B 0 0 [1] ([1] ^ k +> l) r rfl
      have hstep3 := Counter.multiStep_trans target_tm _ _ _ 2 1 h1 h1b
      have h2 := sweep_B_exact k l ([1] +> r)
      rw [zPa1 [1] k r] at h2
      rw [show 3 * (k + 1) = 3 + 3 * k from by ring]
      exact Counter.multiStep_trans target_tm _ _ _ 3 (3 * k) hstep3 h2

private theorem sweep_mB_L3 (d0 q : ℕ) (lr : List (TokL × ℕ)) (rt : List (TokR × ℕ)) :
    (evalCfg (mkSys .mB ((.L3, d0) :: lr) ((.R3, q) :: rt))) [target_tm]⊢^{9 * (d0 + 1)}
      evalCfg (mkSys .mB lr ((.R3, q + d0 + 1) :: rt)) := by
  dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView]
  rw [encHalf_cons, encHalf_cons, encHalf_cons,
    show specL.stride .L3 * d0 + specL.offset .L3 = d0 + 1 from by dsimp [specL]; omega,
    show specR.stride .R3 * q + specR.offset .R3 = q + 1 from by dsimp [specR]; omega,
    show specR.stride .R3 * (q + d0 + 1) + specR.offset .R3 = q + d0 + 2 from by
      dsimp [specR]; omega]
  change ((([1, 1, 1] : zF) ^ (d0 + 1) +> eL lr) <{{Q_B}}
      ([0, 1, 1] +> (([1, 1, 1] : zF) ^ (q + 1) +> eR rt))) [target_tm]⊢^{9 * (d0 + 1)}
    ((eL lr) <{{Q_B}} ([0, 1, 1] +> (([1, 1, 1] : zF) ^ (q + d0 + 2) +> eR rt)))
  rw [← ones_3Q (d0 + 1), ← ones_3Q (q + 1), ← ones_3Q (q + d0 + 2)]
  have h := sweep_B_exact (3 * (d0 + 1)) (eL lr) ([1, 1] +> (([1] : zF) ^ (3 * (q + 1)) +> eR rt))
  have hr : [0] +> (([1] : zF) ^ (3 * (d0 + 1)) +> ([1, 1] +> (([1] : zF) ^
    (3 * (q + 1)) +> eR rt))) =
      [0, 1, 1] +> (([1] : zF) ^ (3 * (q + d0 + 2)) +> eR rt) := by
    have h2 : [1, 1] +> (([1] : zF) ^ (3 * (q + 1)) +> eR rt) = ([1] : zF) ^
      (2 + 3 * (q + 1)) +> eR rt := by
      rw [zPar [1] 2 (3 * (q + 1))]; rfl
    rw [h2, ← zPar [1] (3 * (d0 + 1)) (2 + 3 * (q + 1)),
      show 3 * (d0 + 1) + (2 + 3 * (q + 1)) = 2 + 3 * (q + d0 + 2) from by omega,
      zPar [1] 2 (3 * (q + d0 + 2))]; rfl
  rw [hr, show 3 * (3 * (d0 + 1)) = 9 * (d0 + 1) from by ring] at h
  exact h

private theorem sweep_mE_R3 (d0 : ℕ) (L : List (TokL × ℕ)) (rt : List (TokR × ℕ)) :
    (evalCfg (mkSys .mE L ((.R3, d0) :: rt))) [target_tm]⊢^{3 * (d0 + 1)}
      evalCfg (mkSys .mE (pushRun .LF d0 L) rt) := by
  dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView]
  rw [encHalf_cons, encHalf_pushRun specL rfl rfl Fin.elim0 d0 L,
    show specR.stride .R3 * d0 + specR.offset .R3 = d0 + 1 from by dsimp [specR]; omega]
  change (([] +> eL L) {{Q_E}}> ([] +> (([1, 1, 1] : zF) ^ (d0 + 1) +> eR rt)))
    [target_tm]⊢^{3 * (d0 + 1)}
    (([] +> (([0, 1, 1] : zF) ^ (d0 + 1) +> eL L)) {{Q_E}}> ([] +> eR rt))
  exact walkWordRight 3 Q_E [] [0, 1, 1] [] [1, 1, 1] (by decide) (d0 + 1) (eL L) (eR rt)

private theorem stepLF_mB_eq_encodeW (d0 : ℕ) (lr : List (TokL × ℕ))
    (hm : MergedRunFrames specL ((.LF, d0) :: lr)) :
    stepLF_mB d0 lr = encodeW (false :: incB (decodeW ((.LF, d0) :: lr))) := by
  have hm_lr : MergedRunFrames specL lr := mergedRunFrames_tail hm
  cases d0 with
  | zero =>
      rw [decodeW_cons]
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      dsimp only [stepLF_mB, boolOfTok, incB, encodeW, tokOfBool]
      rw [encodeW_decodeW hm_lr]
      cases lr with
      | nil => rfl
      | cons f₂ lr₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          have hne : TokL.LF ≠ t₂ := hm.2.1 (by decide)
          cases t₂
          · exact absurd rfl hne
          · rfl
  | succ d0' =>
      rw [decodeW_cons, List.replicate_succ, List.cons_append, ← decodeW_cons .LF d0' lr]
      dsimp only [stepLF_mB, boolOfTok, incB]
      have hm' : MergedRunFrames specL ((.LF, d0') :: lr) :=
        mergedRunFrames_decrement (by decide) hm
      change (.LF, 0) :: (.L3, 0) :: (.LF, d0') :: lr =
        encodeW (false :: true :: decodeW ((.LF, d0') :: lr))
      dsimp only [encodeW, tokOfBool]
      rw [encodeW_decodeW hm']; rfl

private theorem stepLF_mE_R10_eq_encodeW (u_new : List Bool) :
    ∀ {L : List (TokL × ℕ)} {dL : ℕ} {lr : List (TokL × ℕ)},
      L = encodeW (false :: false :: u_new) →
      L = (.LF, dL) :: lr →
      stepLF_mE_R10 dL lr = encodeW (false :: true :: u_new) := by
  intro L dL lr hL hcons
  have hm : MergedRunFrames specL ((.LF, dL) :: lr) := by
    rw [← hcons, hL]; exact mrgL_encodeW _
  have hdec : decodeW ((.LF, dL) :: lr) = false :: false :: u_new := by
    rw [← hcons, hL, decodeW_encodeW]
  cases dL with
  | zero =>
      rw [decodeW_cons] at hdec
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append] at hdec
      dsimp only [boolOfTok] at hdec
      injection hdec with _ htl
      cases lr with
      | nil => nomatch htl
      | cons f₂ lr₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂
          · exact absurd rfl (hm.2.1 (by decide))
          · rw [decodeW_cons, List.replicate_succ, List.cons_append] at htl
            dsimp only [boolOfTok] at htl
            nomatch htl
  | succ dL1 =>
      cases dL1 with
      | zero =>
          rw [decodeW_cons] at hdec
          simp only [List.replicate_succ, List.replicate_zero, List.nil_append,
            List.cons_append] at hdec
          dsimp only [boolOfTok] at hdec
          injection hdec with _ hdec2
          injection hdec2 with _ hu
          subst hu
          dsimp only [stepLF_mE_R10, encodeW, tokOfBool]
          rw [encodeW_decodeW (mergedRunFrames_tail hm)]
          cases lr with
          | nil => rfl
          | cons f₂ lr₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂
              · exact absurd rfl (hm.2.1 (by decide))
              · rfl
      | succ dL' =>
          rw [decodeW_cons, List.replicate_succ, List.cons_append, List.replicate_succ,
            List.cons_append, ← decodeW_cons .LF dL' lr] at hdec
          dsimp only [boolOfTok] at hdec
          injection hdec with _ hdec2
          injection hdec2 with _ hu
          have hm' : MergedRunFrames specL ((.LF, dL') :: lr) :=
            mergedRunFrames_decrement (by decide) hm
          change (.LF, 0) :: (.L3, 0) :: (.LF, dL') :: lr = encodeW (false :: true :: u_new)
          rw [← hu]
          dsimp only [encodeW, tokOfBool]
          rw [encodeW_decodeW hm']; rfl

private theorem mode_step_dispatch (m : SegMode) (b : Bool) (u z : List Bool)
    (hv : ValidSeg (m, false :: b :: u, z)) :
    ReachesRes (segEvalCfg (m, false :: b :: u, z)) (nextSeg m b u z) := by
  rcases hv with ⟨b', u', heq, hu_len, hz_len, hntz, hcap⟩
  injection heq with _ heq2
  injection heq2 with hb hu
  subst hb; subst hu
  dsimp only at hz_len hntz hcap
  cases m
  · exact modeP3_step b u z hu_len hz_len hntz
  · exact modeP0_step b u z hu_len hz_len hntz hcap
  · exact modeP1_step b u z hu_len hz_len hntz hcap
  · exact modeP2_step b u z hu_len hz_len hntz hcap
  · exact modeP10_step b u z hu_len hz_len hntz hcap
  · exact modeP100_step b u z hu_len hz_len hntz hcap
  · exact modeP0010_step b u z hu_len hz_len hntz hcap
  · exact modeP00010_step b u z hu_len hz_len hntz hcap

private theorem bitLen_encodeW : ∀ w : List Bool, stackBitLen specL (encodeW w) = 3 * w.length
  | [] => rfl
  | b :: w => by
      dsimp only [encodeW]
      rw [stackBitLen_pushRun_eq specL (by cases b <;> rfl) (by cases b <;> rfl) 0 (encodeW w),
        bitLen_encodeW w]
      have hw : (specL.word (tokOfBool b)).length = 3 := by cases b <;> rfl
      rw [hw, List.length_cons]; ring

private theorem posL_all (f : TokL × ℕ) : 1 ≤ frameBitLen specL f := by
  rcases f with ⟨t, d⟩; cases t <;> (dsimp [frameBitLen, specL]; omega)

private theorem posR_all (f : TokR × ℕ) : 1 ≤ frameBitLen specR f := by
  rcases f with ⟨t, d⟩; cases t <;> (dsimp [frameBitLen, specR]; omega)

private theorem mrgL_preHaltL (n : Nat) : MergedRunFrames specL (preHaltL n) := by
  dsimp only [preHaltL]
  have hb := mrgL_encodeW (false :: true :: (List.replicate n false ++ [true]))
  split_ifs with hq
  · exact hb
  · apply mergedRunFrames_cons_run (by decide) _ _ hb
    intro t' d' r' heq
    have hhd : ∃ d r, encodeW (false :: true :: (List.replicate n false ++ [true])) = (.LF, d)
      :: r := by
      rw [show encodeW (false :: true :: (List.replicate n false ++ [true])) =
        pushRun .LF 0 (encodeW (true :: (List.replicate n false ++ [true]))) from rfl]
      cases encodeW (true :: (List.replicate n false ++ [true])) with
      | nil => exact ⟨0, [], rfl⟩
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          dsimp only [pushRun]
          split_ifs with heq2
          · subst heq2; exact ⟨d₂ + 1, r₂, rfl⟩
          · exact ⟨0, (t₂, d₂) :: r₂, rfl⟩
    rcases hhd with ⟨d, r, he⟩
    rw [he] at heq
    injection heq with h1
    injection h1 with ht
    subst ht; decide

private theorem mrgR_rHalt (r : Nat) : MergedRunFrames specR (rHalt r) := by
  rcases r with _ | _ | _ <;> dsimp only [rHalt] <;>
    repeat' (first | trivial | exact (fun _ => rfl) | apply mergedRunFrames_cons_fixed rfl)

private theorem anchR_rHalt (r : Nat) : AnchoredFrames specR (rHalt r) := by
  rcases r with _ | _ | _ <;> dsimp only [rHalt] <;>
    repeat' (first | trivial | exact Or.inl ⟨1, by decide, by decide⟩)

private theorem finish_mA_to_mA_seg {L : List (TokL × ℕ)} {m : SegMode} {b : Bool} {u z : List Bool}
    {m2 : SegMode} {w2 z2 : List Bool}
    (hL_eq : L = encodeW (false :: b :: u))
    (hstep : (evalCfg (mkSys .mA L (encodeRmA m z))) [target_tm]⊢⁺
      evalCfg (mkSys .mA (encodeW w2) (encodeRmA m2 z2)))
    (hv2 : ValidSeg (m2, w2, z2)) :
    ValidState (mkSys .mA (encodeW w2) (encodeRmA m2 z2)) ∧
      ∃ n, StrictFrameProgress specL specR
        (mkSys .mA L (encodeRmA m z))
        (mkSys .mA (encodeW w2) (encodeRmA m2 z2)) n ∧
        ((evalCfg (mkSys .mA L (encodeRmA m z))) [target_tm]⊢^{n}
          evalCfg (mkSys .mA (encodeW w2) (encodeRmA m2 z2))) := by
  refine ⟨⟨mrgL_encodeW w2, mrgR_encodeRmA m2 z2, anchR_encodeRmA m2 z2,
    Or.inr (Or.inr ⟨m2, z2, rfl, ?_⟩)⟩, ?_⟩
  · rwa [decodeW_encodeW]
  · rcases hstep with ⟨n, hn_pos, hms⟩
    have hn3 : 3 ≤ n := multiStep_mA_to_mA_ge_3 hn_pos hms
    rcases hv2 with ⟨b2, u2, hw2_eq, _, _, _, _⟩
    dsimp only at hw2_eq
    refine ⟨n, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_, ?_⟩, hms⟩
    · intro hpop
      rw [hL_eq, hw2_eq] at hpop
      exact absurd hpop (not_popsTop_encodeW_false (b :: u) (b2 :: u2))
    · intro _
      have hr2 := topBitLen_encodeRmA_le_2 m z
      dsimp only [mkSys]
      omega

private theorem finish_mA_to_preHalt {L : List (TokL × ℕ)} {m : SegMode} {u z : List Bool}
    {n_val : Nat}
    (hL_eq : L = encodeW (false :: true :: u))
    (_hn_val : 2 ≤ n_val)
    (hstep : (evalCfg (mkSys .mA L (encodeRmA m z))) [target_tm]⊢⁺ evalCfg (preHaltSys n_val)) :
    ValidState (preHaltSys n_val) ∧
      ∃ n, StrictFrameProgress specL specR (mkSys .mA L (encodeRmA m z)) (preHaltSys n_val) n ∧
        ((evalCfg (mkSys .mA L (encodeRmA m z))) [target_tm]⊢^{n} evalCfg (preHaltSys n_val)) := by
  have hr_or : rHalt (n_val % 3) = rHalt 0 ∨ rHalt (n_val % 3) = rHalt 1 ∨ rHalt (n_val % 3)
    = rHalt 2 := by
    have : n_val % 3 = 0 ∨ n_val % 3 = 1 ∨ n_val % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · rw [h0]; exact Or.inl rfl
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; exact Or.inr (Or.inr rfl)
  refine ⟨⟨mrgL_preHaltL n_val, mrgR_rHalt (n_val % 3), anchR_rHalt (n_val % 3),
    Or.inr (Or.inl hr_or)⟩, ?_⟩
  rcases hstep with ⟨n, hn_pos, hms⟩
  have hn3 : 3 ≤ n := multiStep_mA_to_mA_ge_3 hn_pos hms
  have htopL : topFrameBitLen specL L = 3 := by
    rw [hL_eq]
    dsimp only [encodeW, tokOfBool]
    cases hsub : encodeW u with
    | nil => rfl
    | cons f r =>
        rcases f with ⟨t, d⟩
        cases t <;> rfl
  have htopR := topBitLen_encodeRmA_le_2 m z
  exact ⟨n, ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
    fun _ => by dsimp only [mkSys]; omega,
    fun _ => by dsimp only [mkSys]; omega⟩, hms⟩

private theorem segEvalCfg_eq_evalCfg_mA (m : SegMode) (w z : List Bool) :
    segEvalCfg (m, w, z) = evalCfg (mkSys .mA (encodeW w) (encodeRmA m z)) := by
  dsimp only [segEvalCfg, Conf, evalCfg, mkSys, qMode, vL, vR, applyView]
  rw [append_nil]
  change (([1, 1] +> data w) {{Q_A}}> (modePfx m +> rdata z)) =
    (([1, 1] +> eL (encodeW w)) {{Q_A}}> eR (encodeRmA m z))
  rw [eL_encodeW, eR_encodeRmA]

private theorem encodeRmA_ne_rHalt (m : SegMode) (z : List Bool) (k : Nat) :
    encodeRmA m z ≠ rHalt k := by
  have hno : ∀ f ∈ encodeRmA m z, f.1 ≠ .R1100 := by
    have hrs : ∀ w, ∀ f ∈ encRRdataNtz w, f.1 ≠ .R1100 := by
      intro w
      induction w with
      | nil => intro _ h; nomatch h
      | cons b₁ tl ih =>
          cases tl with
          | nil =>
              cases b₁ <;> intro f hf
              · nomatch hf
              · simp only [encRRdataNtz, List.mem_singleton] at hf; subst hf; decide
          | cons b₂ tl₂ =>
              cases b₁ <;> intro f hf <;> simp only [encRRdataNtz, List.mem_cons] at hf
              · rcases hf with rfl | rfl | rfl | rfl | hrest
                · decide
                · decide
                · decide
                · decide
                · exact ih f hrest
              · rcases hf with rfl | rfl | rfl | hrest
                · decide
                · decide
                · decide
                · exact ih f hrest
    have hcons0 : ∀ {xs : List (TokR × ℕ)}, (∀ f ∈ xs, f.1 ≠ .R1100) → ∀ f ∈ ((.R0, 0) :: xs),
      f.1 ≠ .R1100 :=
      fun h f hf => match List.mem_cons.mp hf with
        | Or.inl heq => by rw [heq]; intro hc; nomatch hc
        | Or.inr hf => h f hf
    have hcons10 : ∀ {xs : List (TokR × ℕ)}, (∀ f ∈ xs, f.1 ≠ .R1100) → ∀ f ∈ ((.R10, 0) :: xs),
      f.1 ≠ .R1100 :=
      fun h f hf => match List.mem_cons.mp hf with
        | Or.inl heq => by rw [heq]; intro hc; nomatch hc
        | Or.inr hf => h f hf
    have hnil0 : ∀ f ∈ ([] : List (TokR × ℕ)), f.1 ≠ .R1100 := fun _ h => nomatch h
    by_cases hrs_nil : encRRdata z = []
    · cases m <;> simp only [encodeRmA, hrs_nil, ↓reduceIte] <;>
        repeat' (first | exact hnil0 | apply hcons0 | apply hcons10)
    · cases m <;> simp only [encodeRmA, hrs_nil, ↓reduceIte] <;>
        repeat' (first | exact hrs (trimR z) | apply hcons0 | apply hcons10)
  intro heq
  have hmem : (.R1100, 0) ∈ rHalt k := by
    rcases k with _ | ⟨_ | k'⟩
    · decide
    · decide
    · change (TokR.R1100, 0) ∈ [(TokR.R0, 0), (TokR.R0, 0), (TokR.R0, 0), (TokR.R10, 0),
        (TokR.R0, 0), (TokR.R0, 0), (TokR.R10, 0), (TokR.R1100, 0)]
      decide
  rw [← heq] at hmem
  exact hno (.R1100, 0) hmem rfl

private theorem eq_rep3_of_dropFalse3 {u u_rest : List Bool} (h : dropFalse3 u = some u_rest) :
    u = List.replicate 3 false ++ u_rest := by
  dsimp only [dropFalse3] at h
  split_ifs at h with ht
  injection h with hr
  rw [← List.take_append_drop 3 u, ht, hr]; rfl

private theorem stepMacroP3Fallback_ne_none (b : Bool) (u z : List Bool) :
    stepMacroP3Fallback b u z ≠ none := by
  dsimp only [stepMacroP3Fallback]
  split_ifs
  · intro h; nomatch h
  · rcases nextSeg .modeP3 b u z with ⟨⟨_, _, _⟩⟩ | _ <;> intro h <;> nomatch h

private theorem matchNextSeg_ne_none (res : NextSegRes) :
    (match res with
      | .seg (m2, w2, z2) => some (mkSys .mA (encodeW w2) (encodeRmA m2 z2))
      | .preHalt n_val => some (preHaltSys n_val)) ≠ none := by
  rcases res with ⟨⟨_, _, _⟩⟩ | _ <;> intro h <;> nomatch h

private theorem mod3Branch_ne_preHalt {k : Nat} {s0 s1 s2 : NextSegRes} {n : Nat}
    (h0 : s0 ≠ .preHalt n) (h1 : s1 ≠ .preHalt n) (h2 : s2 ≠ .preHalt n) :
    mod3Branch k s0 s1 s2 ≠ .preHalt n := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h <;> simp only [mod3Branch, h] <;> assumption

private theorem p0PostCountNext_ne_preHalt (k' : Nat) (b0 : Bool) (v0 s : List Bool) (n : Nat) :
    p0PostCountNext k' b0 v0 s ≠ .preHalt n := by
  dsimp only [p0PostCountNext]
  rcases s with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;>
    exact mod3Branch_ne_preHalt (by intro h; nomatch h) (by intro h; nomatch h) (by
      intro h; nomatch h)

private theorem nextSegP3After_false_ne_preHalt (n k1 : Nat) (zt : List Bool) (n_val : Nat) :
    nextSegP3After false n k1 zt ≠ .preHalt n_val := by
  dsimp only [nextSegP3After]
  rcases List.replicate k1 false ++ true :: zt with _ | ⟨_ | _, _ | ⟨_,
    _⟩⟩ <;> intro h <;> nomatch h

private theorem nextSeg_preHalt_imp_true {mc : SegMode} {b : Bool} {u zc : List Bool} {n_val : Nat}
    (h : nextSeg mc b u zc = .preHalt n_val) : b = true := by
  cases mc with
  | modeP3 =>
      cases b with
      | true => rfl
      | false => exact absurd h (nextSegP3After_false_ne_preHalt _ _ _ _)
  | modeP0 =>
      dsimp only [nextSeg] at h
      revert h
      rcases splitNtz zc with _ | ⟨⟨_ | k', s⟩⟩ <;> intro h
      · nomatch h
      · nomatch h
      · exact absurd h (p0PostCountNext_ne_preHalt k' b _ s n_val)
  | modeP1 =>
      dsimp only [nextSeg] at h
      revert h
      rcases zc with _ | ⟨_ | _, _⟩ <;> intro h <;> nomatch h
  | modeP2 =>
      dsimp only [nextSeg] at h
      revert h
      rcases splitNtz zc with _ | ⟨⟨_ | k', s⟩⟩ <;> intro h
      · nomatch h
      · nomatch h
      · exact absurd h (mod3Branch_ne_preHalt (by intro hc; nomatch hc) (by
          intro hc; nomatch hc) (by intro hc; nomatch hc))
  | modeP10 =>
      dsimp only [nextSeg] at h
      revert h
      rcases zc with _ | ⟨_, _⟩ <;> intro h <;> nomatch h
  | modeP100 =>
      dsimp only [nextSeg] at h
      revert h
      rcases splitNtz zc with _ | ⟨⟨_ | k', s⟩⟩ <;> intro h
      · nomatch h
      · nomatch h
      · exact absurd h (p0PostCountNext_ne_preHalt k' true _ s n_val)
  | modeP0010 =>
      dsimp only [nextSeg] at h
      revert h
      rcases zc with _ | ⟨_ | _, _ | ⟨_, _⟩⟩ <;> intro h <;> nomatch h
  | modeP00010 =>
      dsimp only [nextSeg] at h
      revert h
      rcases splitNtz zc with _ | ⟨⟨_ | k', _ | ⟨_, _⟩⟩⟩ <;> intro h
      · nomatch h
      · nomatch h
      · nomatch h
      · exact absurd h (mod3Branch_ne_preHalt (by intro hc; nomatch hc) (by
          intro hc; nomatch hc) (by intro hc; nomatch hc))
      · exact absurd h (mod3Branch_ne_preHalt (by intro hc; nomatch hc) (by
          intro hc; nomatch hc) (by intro hc; nomatch hc))

private theorem jump7_rep3_false (u u_rest : List Bool) (hu : u = List.replicate 3 false
    ++ u_rest) :
    jump7 u = [true, true, true] ++ u_rest := by
  subst hu; rfl

private theorem subst_jump7 {b : Bool} {u u' z : List Bool}
    (hs : (Conf (false :: b :: u) ([0, 0, 0] +> rdata z)) [target_tm]⊢⁺
      Conf (false :: b :: jump7 u) ([0, 0, 0] +> rdata (jump7 z)))
    (hu : jump7 u = u') :
    (Conf (false :: b :: u) ([0, 0, 0] +> rdata z)) [target_tm]⊢⁺
      Conf (false :: b :: u') ([0, 0, 0] +> rdata (jump7 z)) := by
  subst hu; exact hs

private theorem step_mA_p3_jump_gen {L : List (TokL × ℕ)} (b : Bool) (u u_rest zc zj : List Bool)
    (hL_eq : L = encodeW (false :: b :: u))
    (hu_eq : u = List.replicate 3 false ++ u_rest)
    (hstep : (Conf (false :: b :: u) ([0, 0, 0] +> rdata zc)) [target_tm]⊢⁺
      Conf (false :: b :: ([true, true, true] ++ u_rest)) ([0, 0, 0] +> rdata zj))
    (hj_ntz : NoTrailZero zj)
    (hjlen : zj.length ≤ u.length) :
    ValidState (mkSys .mA (encodeW (false :: b :: ([true, true, true] ++ u_rest)))
        (encodeRmA .modeP3 zj)) ∧
      ∃ n, StrictFrameProgress specL specR (mkSys .mA L (encodeRmA .modeP3 zc))
          (mkSys .mA (encodeW (false :: b :: ([true, true, true] ++ u_rest)))
            (encodeRmA .modeP3 zj)) n ∧
        ((evalCfg (mkSys .mA L (encodeRmA .modeP3 zc))) [target_tm]⊢^{n}
          evalCfg (mkSys .mA (encodeW (false :: b :: ([true, true, true] ++ u_rest)))
            (encodeRmA .modeP3 zj))) := by
  set u_out := [true, true, true] ++ u_rest
  have hstep' : (evalCfg (mkSys .mA L (encodeRmA .modeP3 zc))) [target_tm]⊢⁺
      evalCfg (mkSys .mA (encodeW (false :: b :: u_out)) (encodeRmA .modeP3 zj)) := by
    rw [hL_eq, ← segEvalCfg_eq_evalCfg_mA .modeP3 (false :: b :: u) zc,
      ← segEvalCfg_eq_evalCfg_mA .modeP3 (false :: b :: u_out) zj]
    exact hstep
  have hlen_out : 2 ≤ u_out.length := by
    simp only [u_out, List.cons_append, List.length_cons]; omega
  have hlen_u : u_out.length = u.length := by
    have hu_eq3 : u = [false, false, false] ++ u_rest := hu_eq
    rw [hu_eq3]; simp only [u_out, List.cons_append, List.nil_append, List.length_cons]
  have hv_out : ValidSeg (.modeP3, false :: b :: u_out, zj) :=
    validSeg_mk .modeP3 b u_out zj hlen_out (by omega) hj_ntz (Nat.zero_le _)
  exact finish_mA_to_mA_seg hL_eq hstep' hv_out

private theorem step_mA_p3_jump7 {L : List (TokL × ℕ)} (b : Bool) (u u_rest zc : List Bool)
    (hL_eq : L = encodeW (false :: b :: u))
    (hdrop : dropFalse3 u = some u_rest)
    (hzc_ntz : NoTrailZero zc)
    (hjlen : (jump7 zc).length ≤ u.length) :
    ValidState (mkSys .mA (encodeW (false :: b :: ([true, true, true] ++ u_rest)))
        (encodeRmA .modeP3 (jump7 zc))) ∧
      ∃ n, StrictFrameProgress specL specR (mkSys .mA L (encodeRmA .modeP3 zc))
          (mkSys .mA (encodeW (false :: b :: ([true, true, true] ++ u_rest)))
            (encodeRmA .modeP3 (jump7 zc))) n ∧
        ((evalCfg (mkSys .mA L (encodeRmA .modeP3 zc))) [target_tm]⊢^{n}
          evalCfg (mkSys .mA (encodeW (false :: b :: ([true, true, true] ++ u_rest)))
            (encodeRmA .modeP3 (jump7 zc)))) := by
  have hu_eq : u = List.replicate 3 false ++ u_rest := eq_rep3_of_dropFalse3 hdrop
  have hu_rem : 7 ≤ rem u := by
    rw [hu_eq, rem_append, rem_replicate_false, List.length_replicate,
      show (2 ^ 3 : Nat) = 8 from rfl]
    omega
  have hstep : (Conf (false :: b :: u) ([0, 0, 0] +> rdata zc)) [target_tm]⊢⁺
      Conf (false :: b :: ([true, true, true] ++ u_rest)) ([0, 0, 0] +> rdata (jump7 zc)) :=
    subst_jump7 (isIncJump_7.2.2 b zc hu_rem) (jump7_rep3_false u u_rest hu_eq)
  exact step_mA_p3_jump_gen b u u_rest zc (jump7 zc) hL_eq hu_eq hstep (isIncJump_7.1 hzc_ntz) hjlen

private theorem word_run_step_sound_mA (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL L)
    (hvM : ValidMode .mA L R)
    (hsm : stepMacro (mkSys .mA L R) = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR (mkSys .mA L R) s' n ∧
      ((evalCfg (mkSys .mA L R)) [target_tm]⊢^{n} evalCfg s') := by
      dsimp only [stepMacro] at hsm
      have hhalt : ¬ (R = rHalt 0 ∨ R = rHalt 1 ∨ R = rHalt 2) := by
        intro h; rw [ite_eq_left h] at hsm; nomatch hsm
      rw [ite_eq_right hhalt] at hsm
      rcases hvM with ⟨rfl, rfl⟩ | hhalt' | ⟨m0, z0, rfl, hvs0⟩
      · simp only [and_self, ↓reduceIte] at hsm
        injection hsm with hs'
        subst hs'
        refine ⟨⟨mrgL_encodeW [false, true, false, true],
            mergedRunFrames_cons_fixed rfl (fun _ => rfl),
            anchoredFrames_cons_of_ne_nil _ (by intro h; nomatch h) (Or.inl ⟨1, by decide, by
              decide⟩),
            Or.inl ⟨rfl, rfl⟩⟩, 172,
          ⟨by decide, fun _ _ => by decide, fun _ _ => by decide,
            fun _ => by decide, fun _ => by decide⟩, ?_⟩
        exact chkLR 172 0 4 [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] [1]
          [0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1] [1, 1, 0, 0, 1]
          evalCfg_s0_eq evalCfg_s1_eq (by decide)
      · exact absurd hhalt' hhalt
      · rcases hvs0 with ⟨b, u, hdecL, hu_len, hz0_len, hz0_ntz, hz0_cap⟩
        dsimp only at hdecL hz0_len hz0_ntz hz0_cap
        rcases decodeRmA_encodeRmA_dominates m0 z0 hz0_ntz with
          ⟨mc, zc, hdecR, henc_eq, hzc_ntz, hzc_len, hzc_cap⟩
        have hs0 : ¬ (L = [(.LF, 1), (.L3, 0)] ∧ encodeRmA m0 z0 = [(.R10, 0)]) := by
          rintro ⟨rfl, _⟩
          have hlen3 : (decodeW [(.LF, 1), (.L3, 0)]).length = 3 := rfl
          rw [hdecL] at hlen3
          simp only [List.length_cons] at hlen3
          omega
        rw [ite_eq_right hs0] at hsm
        have hL_eq : L = encodeW (false :: b :: u) := by
          rw [← encodeW_decodeW hmL, hdecL]
        have hvs_c : ValidSeg (mc, false :: b :: u, zc) := by
          refine ⟨b, u, rfl, hu_len, ?_, hzc_ntz, le_trans hzc_cap hz0_cap⟩
          have : max 1 z0.length ≤ u.length := Nat.max_le.mpr ⟨by omega, hz0_len⟩
          exact le_trans hzc_len this
        rw [hdecL, hdecR] at hsm
        dsimp only at hsm
        have h_not_lt : ¬ u.length < 2 := by omega
        rw [ite_eq_right h_not_lt] at hsm
        rw [← henc_eq] at hhalt ⊢
        have run_ns :
            (match nextSeg mc b u zc with
              | .seg (m2, w2, z2) => some (mkSys .mA (encodeW w2) (encodeRmA m2 z2))
              | .preHalt n_val => some (preHaltSys n_val)) = some s' →
            ValidState s' ∧ ∃ n, StrictFrameProgress specL specR
              (mkSys .mA L (encodeRmA mc zc)) s' n ∧
              ((evalCfg (mkSys .mA L (encodeRmA mc zc))) [target_tm]⊢^{n} evalCfg s') := by
          intro hns
          have hres := mode_step_dispatch mc b u zc hvs_c
          cases h_out : nextSeg mc b u zc with
          | seg s2 =>
              rcases s2 with ⟨m2, w2, z2⟩
              rw [h_out] at hns hres
              injection hns with hs'
              subst hs'
              rcases hres with ⟨hstep, hv2⟩
              dsimp only [evalNextSeg] at hstep
              rw [segEvalCfg_eq_evalCfg_mA, segEvalCfg_eq_evalCfg_mA, ← hL_eq] at hstep
              exact finish_mA_to_mA_seg hL_eq hstep hv2
          | preHalt n_val =>
              rw [h_out] at hns hres
              injection hns with hs'
              subst hs'
              rcases hres with ⟨hstep, hn_val⟩
              dsimp only [evalNextSeg] at hstep
              rw [segEvalCfg_eq_evalCfg_mA, ← hL_eq] at hstep
              have hb_true : b = true := nextSeg_preHalt_imp_true h_out
              subst hb_true
              exact finish_mA_to_preHalt hL_eq hn_val hstep
        cases mc with
        | modeP3 =>
            dsimp only at hsm
            have run_mB_or_ns :
                stepMacroP3Fallback b u zc = some s' →
                ValidState s' ∧ ∃ n, StrictFrameProgress specL specR
                  (mkSys .mA L (encodeRmA .modeP3 zc)) s' n ∧
                  ((evalCfg (mkSys .mA L (encodeRmA .modeP3 zc))) [target_tm]⊢^{n} evalCfg s') := by
              intro hmB
              dsimp only [stepMacroP3Fallback] at hmB
              by_cases hcond : 0 < rem u ∧ (incB zc).length ≤ u.length
              · rw [ite_eq_left hcond] at hmB
                injection hmB with hs'
                subst hs'
                rcases hcond with ⟨hu_rem, hzn_len⟩
                rcases step_mA_to_mB b u zc hu_rem with ⟨n, hn21, hms⟩
                rw [← hL_eq] at hms
                have hzn_ne : incB zc ≠ [] := incB_ne_nil zc
                have hzn_ntz : NoTrailZero (incB zc) := noTrailZero_incB hzc_ntz
                have hmR_b : MergedRunFrames specR ((.R3, 0) :: rTailB b (incB zc)) := by
                  apply mergedRunFrames_cons_run (by decide) 0 _ (mrgR_rTailB b (incB zc))
                  intro _ _ _ heq; cases b <;> cases heq <;> decide
                have haR_b : AnchoredFrames specR ((.R3, 0) :: rTailB b (incB zc)) :=
                  anchoredFrames_cons_nonzero ⟨1, by decide, by decide⟩ 0
                    (anchR_rTailB b hzn_ntz hzn_ne)
                have hvB : ValidMode .mB (encodeW u) ((.R3, 0) :: rTailB b (incB zc)) := by
                  refine ⟨0, b, incB zc, rfl, hzn_ne, hzn_ntz, ?_, ?_, ?_⟩
                  · rwa [decodeW_encodeW]
                  · rw [decodeW_encodeW]; omega
                  · rw [decodeW_encodeW]; omega
                have htopL_le : PopsTop L (encodeW u) → topFrameBitLen specL L ≤ n := by
                  rintro ⟨f, hf⟩
                  have hbl : frameBitLen specL f + stackBitLen specL (encodeW u)
                    = stackBitLen specL L := by
                    rw [hf, stackBitLen]
                  rw [hL_eq, bitLen_encodeW, bitLen_encodeW, List.length_cons,
                    List.length_cons] at hbl
                  have hf6 : frameBitLen specL f = 6 := by omega
                  rw [hf, topFrameBitLen, hf6]; omega
                have htopR_le := topBitLen_encodeRmA_le_2 .modeP3 zc
                exact ⟨⟨mrgL_encodeW u, hmR_b, haR_b, hvB⟩, n,
                  ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, htopL_le,
                    fun _ => by dsimp only [mkSys]; omega⟩, hms⟩
              · rw [ite_eq_right hcond] at hmB
                exact run_ns hmB
            cases hdrop : dropFalse3 u with
            | none =>
                rw [hdrop] at hsm
                exact run_mB_or_ns hsm
            | some u_rest =>
                rw [hdrop] at hsm
                dsimp only at hsm
                by_cases hjlen : (jump7 zc).length ≤ u.length
                · rw [ite_eq_left hjlen] at hsm
                  injection hsm with hs'
                  subst hs'
                  exact step_mA_p3_jump7 b u u_rest zc hL_eq hdrop hzc_ntz hjlen
                · rw [ite_eq_right hjlen] at hsm
                  exact run_mB_or_ns hsm
        | modeP0 => exact run_ns hsm
        | modeP1 => exact run_ns hsm
        | modeP2 => exact run_ns hsm
        | modeP10 => exact run_ns hsm
        | modeP100 => exact run_ns hsm
        | modeP0010 => exact run_ns hsm
        | modeP00010 => exact run_ns hsm

private theorem word_run_step_sound_mB (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL L)
    (hmR : MergedRunFrames specR R)
    (haR : AnchoredFrames specR R)
    (hvM : ValidMode .mB L R)
    (hsm : stepMacro (mkSys .mB L R) = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR (mkSys .mB L R) s' n ∧
      ((evalCfg (mkSys .mB L R)) [target_tm]⊢^{n} evalCfg s') := by
      rcases hvM with ⟨q, b, zn, rfl, hzn_ne, hzn_ntz, hu_rem, hq_ge2, hzn_le⟩
      cases L with
      | nil => simp [decodeW, rem] at hu_rem
      | cons fL lr =>
          rcases fL with ⟨t0, d0⟩
          cases t0 with
          | L3 =>
              dsimp only [stepMacro] at hsm
              injection hsm with hs'
              subst hs'
              have hrem_lr : 0 < rem (decodeW lr) := by
                dsimp only [decodeW, boolOfTok] at hu_rem
                rw [rem_append, rem_replicate_true] at hu_rem
                have hp := pow2_pos (d0 + 1)
                rcases Nat.eq_zero_or_pos (rem (decodeW lr)) with h0 | hp'
                · rw [h0] at hu_rem; simp at hu_rem
                · exact hp'
              have hlen_L : (decodeW ((.L3, d0) :: lr)).length = d0 + 1 + (decodeW lr).length := by
                simp [decodeW]
              have hmR' : MergedRunFrames specR ((.R3, q + d0 + 1) :: rTailB b zn) :=
                mergedRunFrames_decrement (by decide) hmR
              have haR' : AnchoredFrames specR ((.R3, q + d0 + 1) :: rTailB b zn) :=
                anchoredFrames_cons_nonzero ⟨1, by decide, by decide⟩ _
                  (anchR_rTailB b hzn_ntz hzn_ne)
              have hvB' : ValidMode .mB lr ((.R3, q + d0 + 1) :: rTailB b zn) :=
                ⟨q + d0 + 1, b, zn, rfl, hzn_ne, hzn_ntz, hrem_lr, by omega, by omega⟩
              have hms := sweep_mB_L3 d0 q lr (rTailB b zn)
              have hprog : StrictFrameProgress specL specR
                  (mkSys .mB ((.L3, d0) :: lr) ((.R3, q) :: rTailB b zn))
                  (mkSys .mB lr ((.R3, q + d0 + 1) :: rTailB b zn)) (9 * (d0 + 1)) := by
                apply strictFrameProgress_of_growR (by omega) posR_all
                · simp [stackBitLen, frameBitLen, specR]; omega
                · intro _; simp [topFrameBitLen, frameBitLen, specL]
              exact ⟨⟨mergedRunFrames_tail hmL, hmR', haR', hvB'⟩, 9 * (d0 + 1), hprog, hms⟩
          | LF =>
              dsimp only [stepMacro] at hsm
              injection hsm with hs'
              subst hs'
              have h_eq_enc := stepLF_mB_eq_encodeW d0 lr hmL
              set u_inc := incB (decodeW ((.LF, d0) :: lr))
              have hu_inc_len : u_inc.length = (decodeW ((.LF, d0) :: lr)).length :=
                length_incB _ hu_rem
              have hvE : ValidMode .mE (stepLF_mB d0 lr) ((.R3, q) :: rTailB b zn) :=
                Or.inr (Or.inl ⟨q, b, zn, u_inc, h_eq_enc, rfl, hzn_ne, hzn_ntz,
                  by omega, by omega⟩)
              have hmL' : MergedRunFrames specL (stepLF_mB d0 lr) := by
                rw [h_eq_enc]; exact mrgL_encodeW _
              have hms : (evalCfg (mkSys .mB ((.LF, d0) :: lr) ((.R3, q) :: rTailB b zn)))
                [target_tm]⊢^{6}
                  evalCfg (mkSys .mE (stepLF_mB d0 lr) ((.R3, q) :: rTailB b zn)) := by
                dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView]
                rw [h_eq_enc]
                change (eL ((.LF, d0) :: lr) <{{Q_B}} ([0, 1, 1] +> eR ((.R3, q) :: rTailB b zn)))
                  [target_tm]⊢^{6}
                  (eL (encodeW (false :: u_inc)) {{Q_E}}> eR ((.R3, q) :: rTailB b zn))
                rw [eL_eq_data_decodeW, eL_encodeW,
                  show u_inc = incB (decodeW ((.LF, d0) :: lr)) from rfl,
                  decodeW_cons, List.replicate_succ, List.cons_append]
                dsimp only [boolOfTok, incB, data, lblock, bit]
                rw [cfg_headLeft_eq_headRight Q_B 0 [1, 1] [0, 1, 1]
                  (data (List.replicate d0 false ++ decodeW lr)) (eR ((.R3, q) :: rTailB b zn))]
                exact @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false false target_tm
                  6 Q_B [1, 1] [0, 0, 1, 1] Q_E [0, 1, 1, 1, 1, 1] []
                  (data (List.replicate d0 false ++ decodeW lr)) (eR ((.R3, q) :: rTailB b zn))
                  (by intro hc; contradiction) (by intro hc; contradiction) (by decide)
              have hgrowL : stackBitLen specL ((.LF, d0) :: lr) ≤ stackBitLen specL
                (stepLF_mB d0 lr) := by
                rw [h_eq_enc, ← encodeW_decodeW hmL, bitLen_encodeW, bitLen_encodeW,
                  List.length_cons, hu_inc_len]; omega
              have hprog : StrictFrameProgress specL specR
                  (mkSys .mB ((.LF, d0) :: lr) ((.R3, q) :: rTailB b zn))
                  (mkSys .mE (stepLF_mB d0 lr) ((.R3, q) :: rTailB b zn)) 6 :=
                strictFrameProgress_of_growL (by decide) posL_all hgrowL
                  (fun ⟨_, hf⟩ => by
                    have := congrArg List.length hf; simp at this)
              exact ⟨⟨hmL', hmR, haR, hvE⟩, 6, hprog, hms⟩

private theorem word_run_step_sound_mE (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL L)
    (hvM : ValidMode .mE L R)
    (hsm : stepMacro (mkSys .mE L R) = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR (mkSys .mE L R) s' n ∧
      ((evalCfg (mkSys .mE L R)) [target_tm]⊢^{n} evalCfg s') := by
      rcases hvM with ⟨rfl, rfl⟩ | ⟨q, b, zn, u_e, hL_eq, rfl, hzn_ne, hzn_ntz, hq_ge2, hzn_le⟩ |
          ⟨b, zn, u_new, hL_eq, hR_eq, hzn_ne, hzn_ntz, hu_ge2, hzn_le⟩
      · -- s1 -> s2 (2 steps!)
        dsimp only [stepMacro] at hsm
        injection hsm with hs'
        subst hs'
        have hv2 : ValidSeg (.modeP0010, [false, true, false, true], []) :=
          validSeg_mk .modeP0010 true [false, true] [] (by decide) (by decide) trivial (by decide)
        have hms : (evalCfg (mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R1100, 0),
          (.R10, 0)])) [target_tm]⊢^{2}
            evalCfg (mkSys .mA [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R0, 0), (.R0, 0),
              (.R10, 0)]) :=
          chkLR 2 4 0 [0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1] [1, 1, 0, 0, 1]
            [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1] [0, 0, 1]
            evalCfg_s1_eq evalCfg_s2_eq (by decide)
        have hnoL : ¬ PopsTop ([(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] : List (TokL × ℕ))
          [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] := by
          rintro ⟨_, hf⟩; have := congrArg List.length hf; simp at this
        have hnoR : ¬ PopsTop ([(.R1100, 0), (.R10, 0)] : List (TokR × ℕ)) [(.R0, 0), (.R0, 0),
          (.R10, 0)] := by
          rintro ⟨_, hf⟩; have := congrArg List.length hf; simp at this
        exact ⟨⟨mrgL_encodeW [false, true, false, true],
            mrgR_encodeRmA .modeP0010 [],
            anchR_encodeRmA .modeP0010 [],
            Or.inr (Or.inr ⟨.modeP0010, [], rfl, hv2⟩)⟩,
          2, ⟨by decide, fun _ _ => by decide, fun _ _ => by decide,
            fun h => absurd h hnoL, fun h => absurd h hnoR⟩, hms⟩
      · -- R = (.R3, q) :: rTailB b zn
        dsimp only [stepMacro] at hsm
        injection hsm with hs'
        subst hs'
        have hpush_eq : pushRun .LF q (encodeW (false :: u_e)) =
            encodeW (false :: false :: (List.replicate q false ++ u_e)) := by
          have hrep : ∀ k w, pushRun .LF k (encodeW w) = encodeW (List.replicate (k + 1) false
            ++ w) := by
            intro k w
            rw [← encodeW_decodeW (mergedRunFrames_pushRun (by decide) k (mrgL_encodeW w)),
              decodeW_pushRun, decodeW_encodeW]
            rfl
          rw [hrep q (false :: u_e)]
          have hcomm : ∀ k, List.replicate (k + 1) false ++ (false :: u_e) =
              false :: false :: (List.replicate k false ++ u_e) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
                rw [List.replicate_succ, List.cons_append, ih, List.replicate_succ,
                  List.cons_append]
          rw [hcomm q]
        have hmL' : MergedRunFrames specL (pushRun .LF q L) :=
          mergedRunFrames_pushRun (by decide) q hmL
        have hvE' : ValidMode .mE (pushRun .LF q L) (rTailB b zn) := by
          rw [hL_eq, hpush_eq]
          exact Or.inr (Or.inr ⟨b, zn, List.replicate q false ++ u_e, rfl, rfl,
            hzn_ne, hzn_ntz, by simp; omega, by simp; omega⟩)
        have hms := sweep_mE_R3 q L (rTailB b zn)
        have hprog : StrictFrameProgress specL specR
            (mkSys .mE L ((.R3, q) :: rTailB b zn))
            (mkSys .mE (pushRun .LF q L) (rTailB b zn)) (3 * (q + 1)) :=
          strictFrameProgress_of_growL (by omega) posL_all
            (stackBitLen_pushRun_ge specL rfl rfl q L)
            (fun _ => by simp [topFrameBitLen, frameBitLen, specR])
        exact ⟨⟨hmL', mrgR_rTailB b zn, anchR_rTailB b hzn_ntz hzn_ne, hvE'⟩,
          3 * (q + 1), hprog, hms⟩
      · -- R = rTailB b zn
        subst hR_eq
        cases b with
        | false =>
            dsimp only [rTailB, stepMacro] at hsm
            injection hsm with hs'
            subst hs'
            have hR'_eq : (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdata zn
              = encodeRmA .modeP3 zn := by
              dsimp only [encodeRmA]
              have hrs_ne : encRRdata zn ≠ [] := by
                intro hc; exact hzn_ne (by
                  rw [← trimR_eq_self_of_noTrailZero hzn_ntz];
                  exact (encRRdata_eq_nil_iff zn).mp hc)
              rw [ite_eq_right hrs_ne]
            have hv_seg : ValidSeg (.modeP3, decodeW L, zn) := by
              rw [hL_eq, decodeW_encodeW]
              exact validSeg_mk .modeP3 false u_new zn hu_ge2 hzn_le hzn_ntz (by simp [capExp])
            have hms : (evalCfg (mkSys .mE L (rTailB false zn))) [target_tm]⊢^{2}
                evalCfg (mkSys .mA L ((.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdata zn)) := by
              dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView, rTailB]
              change (([] +> eL L) {{Q_E}}> ([1, 1, 0, 0, 0] +> eR (encRRdata zn))) [target_tm]⊢^{2}
                (([1, 1] +> eL L) {{Q_A}}> ([0, 0, 0] +> eR (encRRdata zn)))
              exact @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false false target_tm
                2 Q_E [] [1, 1, 0, 0, 0] Q_A [1, 1] [0, 0, 0] (eL L) (eR (encRRdata zn))
                (by intro hc; contradiction) (by intro hc; contradiction) (by decide)
            have hprog : StrictFrameProgress specL specR
                (mkSys .mE L (rTailB false zn))
                (mkSys .mA L ((.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdata zn)) 2 :=
              strictFrameProgress_of_growL (by decide) posL_all le_rfl
                (fun ⟨_, hf⟩ => by
                  have := congrArg List.length hf; simp [rTailB] at this)
            rw [hR'_eq] at hms hprog ⊢
            exact ⟨⟨hmL, mrgR_encodeRmA .modeP3 zn, anchR_encodeRmA .modeP3 zn,
              Or.inr (Or.inr ⟨.modeP3, zn, rfl, hv_seg⟩)⟩, 2, hprog, hms⟩
        | true =>
            have hL_ne : L ≠ [] := by
              rw [hL_eq]; exact pushRun_ne_nil TokL.LF 0 _
            cases hL_cons : L with
            | nil => exact absurd hL_cons hL_ne
            | cons fL lr =>
                rcases fL with ⟨tL, dL⟩
                dsimp only [rTailB, stepMacro] at hsm
                rw [hL_cons] at hsm
                injection hsm with hs'
                subst hs'
                have htL : tL = .LF := by
                  have hd : decodeW ((tL, dL) :: lr) = false :: false :: u_new := by
                    rw [← hL_cons, hL_eq, decodeW_encodeW]
                  rw [decodeW_cons, List.replicate_succ, List.cons_append] at hd
                  injection hd with hb _
                  cases tL <;> cases hb; rfl
                subst htL
                have h_eq_enc : stepLF_mE_R10 dL lr = encodeW (false :: true :: u_new) :=
                  stepLF_mE_R10_eq_encodeW u_new hL_eq hL_cons
                have hR'_eq : (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdata zn
                  = encodeRmA .modeP3 zn := by
                  dsimp only [encodeRmA]
                  have hrs_ne : encRRdata zn ≠ [] := by
                    intro hc; exact hzn_ne (by
                      rw [← trimR_eq_self_of_noTrailZero hzn_ntz];
                      exact (encRRdata_eq_nil_iff zn).mp hc)
                  rw [ite_eq_right hrs_ne]
                have hv_seg : ValidSeg (.modeP3, decodeW (stepLF_mE_R10 dL lr), zn) := by
                  rw [h_eq_enc, decodeW_encodeW]
                  exact validSeg_mk .modeP3 true u_new zn hu_ge2 hzn_le hzn_ntz (by simp [capExp])
                have hmL' : MergedRunFrames specL (stepLF_mE_R10 dL lr) := by
                  rw [h_eq_enc]; exact mrgL_encodeW _
                have hms : (evalCfg (mkSys .mE ((.LF, dL) :: lr) (rTailB true zn)))
                  [target_tm]⊢^{22}
                    evalCfg (mkSys .mA (stepLF_mE_R10 dL lr) ((.R0, 0) :: (.R0, 0) :: (.R0, 0)
                      :: encRRdata zn)) := by
                  rw [← hL_cons, hL_eq, h_eq_enc]
                  dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView, rTailB]
                  change (([] +> eL (encodeW (false :: false :: u_new))) {{Q_E}}>
                    ([1, 0] +> ([0, 0, 0] +> eR (encRRdata zn)))) [target_tm]⊢^{22}
                    (([1, 1] +> eL (encodeW (false :: true :: u_new))) {{Q_A}}>
                      ([] +> ([0, 0, 0] +> eR (encRRdata zn))))
                  rw [eL_encodeW, eL_encodeW]
                  change (([0, 1, 1, 0, 1, 1] +> data u_new) {{Q_E}}>
                    ([1, 0] +> ([0, 0, 0] +> eR (encRRdata zn)))) [target_tm]⊢^{22}
                    (([1, 1, 0, 1, 1, 1, 1, 1] +> data u_new) {{Q_A}}>
                      ([] +> ([0, 0, 0] +> eR (encRRdata zn))))
                  exact @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false false target_tm
                    22 Q_E [0, 1, 1, 0, 1, 1] [1, 0] Q_A [1, 1, 0, 1, 1, 1, 1, 1] []
                    (data u_new) ([0, 0, 0] +> eR (encRRdata zn))
                    (by intro hc; contradiction) (by intro hc; contradiction) (by decide)
                have hgrowL : stackBitLen specL ((.LF, dL) :: lr)
                  ≤ stackBitLen specL (stepLF_mE_R10 dL lr) := by
                  rw [← hL_cons, hL_eq, h_eq_enc, bitLen_encodeW, bitLen_encodeW]
                  simp only [List.length_cons]; omega
                have hprog : StrictFrameProgress specL specR
                    (mkSys .mE ((.LF, dL) :: lr) (rTailB true zn))
                    (mkSys .mA (stepLF_mE_R10 dL lr) ((.R0, 0) :: (.R0, 0) :: (.R0, 0)
                      :: encRRdata zn)) 22 :=
                  strictFrameProgress_of_growL (by decide) posL_all hgrowL
                    (fun _ => by simp only [rTailB, topFrameBitLen, frameBitLen, specR]; decide)
                rw [hR'_eq] at hms hprog ⊢
                exact ⟨⟨hmL', mrgR_encodeRmA .modeP3 zn, anchR_encodeRmA .modeP3 zn,
                  Or.inr (Or.inr ⟨.modeP3, zn, rfl, hv_seg⟩)⟩, 22, hprog, hms⟩

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨mode, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR]
  rcases hv with ⟨hmL, hmR, haR, hvM⟩
  dsimp only at hmL hmR haR hvM
  cases mode with
  | mA => exact word_run_step_sound_mA L R s' hmL hvM hsm
  | mB => exact word_run_step_sound_mB L R s' hmL hmR haR hvM hsm
  | mE => exact word_run_step_sound_mE L R s' hmL hvM hsm

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨mode, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR]
  rcases hv with ⟨hmL, _, _, hvM⟩
  dsimp only at hmL hvM
  cases mode with
  | mB =>
      rcases hvM with ⟨q, b, zn, rfl, _, _, hu_rem, _, _⟩
      cases L with
      | nil => simp [decodeW, rem] at hu_rem
      | cons f _ => rcases f with ⟨t0, _⟩; cases t0 <;> nomatch hsm
  | mE =>
      rcases hvM with ⟨rfl, rfl⟩ | ⟨q, b, zn, _, _, rfl, _, _, _, _⟩ | ⟨b, zn, u_new, hL_eq, rfl, _,
        _, _, _⟩
      · nomatch hsm
      · nomatch hsm
      · cases b
        · nomatch hsm
        · have hL_ne : L ≠ [] := by rw [hL_eq]; exact pushRun_ne_nil TokL.LF 0 _
          cases hL : L with
          | nil => exact absurd hL hL_ne
          | cons _ _ => rw [hL] at hsm; nomatch hsm
  | mA =>
      rcases hvM with ⟨rfl, rfl⟩ | hhalt | ⟨m0, z0, rfl, hvs0⟩
      · dsimp only [stepMacro] at hsm
        have hnot : ¬ ([(.R10, 0)] = rHalt 0 ∨ [(.R10, 0)] = rHalt 1 ∨ [(.R10, 0)] = rHalt 2) := by
          decide
        rw [ite_eq_right hnot] at hsm
        nomatch hsm
      · rcases hhalt with rfl | rfl | rfl
        · refine ⟨2, ([0, 1, 1, 1] +> eL L) {{Q_F}}> ([1, 0, 0] +> default), by decide, by
            decide, ?_, rfl⟩
          dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView, rHalt]
          change (([1, 1] +> eL L) {{Q_A}}> ([0, 1, 1, 0, 0] +> default)) [target_tm]⊢^{2} _
          have h := @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false true target_tm
            2 Q_A [1, 1] [0, 1, 1, 0, 0] Q_F [0, 1, 1, 1] [1, 0, 0]
            (eL L) default (by intro hc; contradiction) (fun _ => rfl) (by decide)
          simpa [append_cons, append_nil, z00] using h
        · refine ⟨8, ([0, 1, 1, 1, 1, 1, 1, 1] +> eL L) {{Q_F}}> ([1, 0, 0] +> default), by
            decide, by decide, ?_, rfl⟩
          dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView, rHalt]
          change (([1, 1] +> eL L) {{Q_A}}> ([0, 0, 0, 1, 0, 1, 1, 0, 0] +> default))
            [target_tm]⊢^{8} _
          have h := @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false true target_tm
            8 Q_A [1, 1] [0, 0, 0, 1, 0, 1, 1, 0, 0] Q_F [0, 1, 1, 1, 1, 1, 1, 1] [1, 0, 0]
            (eL L) default (by intro hc; contradiction) (fun _ => rfl) (by decide)
          simpa [append_cons, append_nil, z00] using h
        · refine ⟨14, ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] +> eL L) {{Q_F}}>
            ([1, 0, 0] +> default), by decide, by decide, ?_, rfl⟩
          dsimp only [evalCfg, mkSys, qMode, vL, vR, applyView, rHalt]
          change (([1, 1] +> eL L) {{Q_A}}> ([0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0] +> default))
            [target_tm]⊢^{14} _
          have h := @checkHeadRight_sound (Fin 2) (Fin 6) _ _ _ _ false true target_tm
            14 Q_A [1, 1] [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0] Q_F [0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
              1, 1] [1, 0, 0]
            (eL L) default (by intro hc; contradiction) (fun _ => rfl) (by decide)
          simpa [append_cons, append_nil, z00] using h
      · exfalso
        dsimp only [stepMacro] at hsm
        have hnot_halt : ¬ (encodeRmA m0 z0 = rHalt 0 ∨ encodeRmA m0 z0 = rHalt 1 ∨ encodeRmA m0 z0
          = rHalt 2) := by
          rintro (h0 | h1 | h2)
          · exact encodeRmA_ne_rHalt m0 z0 0 h0
          · exact encodeRmA_ne_rHalt m0 z0 1 h1
          · exact encodeRmA_ne_rHalt m0 z0 2 h2
        rw [ite_eq_right hnot_halt] at hsm
        rcases hvs0 with ⟨b, u, hdecL, hu_len, _, hz0_ntz, _⟩
        dsimp only at hdecL hz0_ntz
        have hnot_s0 : ¬ (L = [(.LF, 1), (.L3, 0)] ∧ encodeRmA m0 z0 = [(.R10, 0)]) := by
          rintro ⟨rfl, _⟩
          have hlen3 : (decodeW [(.LF, 1), (.L3, 0)]).length = 3 := rfl
          rw [hdecL] at hlen3
          simp only [List.length_cons] at hlen3
          omega
        rw [ite_eq_right hnot_s0] at hsm
        rcases decodeRmA_encodeRmA_dominates m0 z0 hz0_ntz with ⟨mc, zc, hdecR, _, _, _, _⟩
        rw [hdecL, hdecR] at hsm
        dsimp only at hsm
        rw [ite_eq_right (by omega)] at hsm
        cases mc with
        | modeP3 =>
            dsimp only at hsm
            cases hdrop : dropFalse3 u with
            | none =>
                rw [hdrop] at hsm
                exact stepMacroP3Fallback_ne_none b u zc hsm
            | some u_rest =>
                rw [hdrop] at hsm
                dsimp only at hsm
                by_cases hj : (jump7 zc).length ≤ u.length
                · rw [ite_eq_left hj] at hsm; nomatch hsm
                · rw [ite_eq_right hj] at hsm; exact stepMacroP3Fallback_ne_none b u zc hsm
        | modeP0 => exact matchNextSeg_ne_none _ hsm
        | modeP1 => exact matchNextSeg_ne_none _ hsm
        | modeP2 => exact matchNextSeg_ne_none _ hsm
        | modeP10 => exact matchNextSeg_ne_none _ hsm
        | modeP100 => exact matchNextSeg_ne_none _ hsm
        | modeP0010 => exact matchNextSeg_ne_none _ hsm
        | modeP00010 => exact matchNextSeg_ne_none _ hsm

/-! ## Depth Family, Orbit Checkpoints, and Run-Drain Family -/

private def altFrames : ℕ → List (TokL × ℕ)
  | 0 => [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)]
  | D + 1 => (.LF, 0) :: (.L3, 0) :: altFrames D

private theorem len_altFrames : ∀ D : ℕ, (altFrames D).length = 2 * D + 4
  | 0 => rfl
  | D + 1 => by simp only [altFrames, List.length_cons, len_altFrames D]; omega

private theorem mrgL_altFrames : ∀ D : ℕ, MergedRunFrames specL (altFrames D)
  | 0 => mrgL_encodeW [false, true, false, true]
  | D + 1 => by
      have ih := mrgL_altFrames D
      have hhead : ∃ r, altFrames D = (.LF, 0) :: r := by
        cases D <;> exact ⟨_, rfl⟩
      rcases hhead with ⟨r, hr⟩
      have h2 : MergedRunFrames specL ((.L3, 0) :: altFrames D) := by
        apply mergedRunFrames_cons_run (by decide) 0 _ ih
        rw [hr]; intro _ _ _ h; cases h; decide
      dsimp only [altFrames]
      apply mergedRunFrames_cons_run (by decide) 0 _ h2
      intro _ _ _ h; cases h; decide

private theorem validSeg_altFrames (D : ℕ) : ValidSeg (.modeP3, decodeW (altFrames D), []) := by
  have hex : ∃ u_D, decodeW (altFrames D) = false :: true :: u_D ∧ u_D.length = 2 * D + 2 := by
    induction D with
    | zero => exact ⟨[false, true], rfl, rfl⟩
    | succ D ih =>
        rcases ih with ⟨u_D, hdec, hlen⟩
        refine ⟨false :: true :: u_D, ?_, by simp [hlen]; omega⟩
        dsimp only [altFrames]
        rw [decodeW_cons, decodeW_cons, hdec]
        rfl
  rcases hex with ⟨u_D, hdec, hlen⟩
  exact ⟨true, u_D, hdec, by omega, by simp, trivial, by simp [capExp]⟩

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s₀ : Sys := mkSys .mA [(.LF, 1), (.L3, 0)] [(.R10, 0)]
private def s1 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R1100, 0), (.R10, 0)]
private def s2 : Sys := mkSys .mA [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R0, 0), (.R0, 0),
    (.R10, 0)]
private def s4 : Sys := mkSys .mB [(.L3, 0), (.LF, 0), (.L3, 0)] [(.R3, 0), (.R10, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s24 : Sys := mkSys .mE [(.LF, 0), (.L3, 2), (.LF, 1)] [(.R3, 5), (.R10, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s44 : Sys := mkSys .mA [(.LF, 0), (.L3, 0), (.LF, 2), (.L3, 4), (.LF, 1)] [(.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s64 : Sys := mkSys .mB [(.L3, 2), (.LF, 0), (.L3, 0), (.LF, 2), (.L3, 0),
    (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0)]
private def s94 : Sys := mkSys .mB [(.L3, 5), (.LF, 1), (.L3, 0), (.LF, 0)] [(.R3, 0), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s124 : Sys := mkSys .mB [(.L3, 2), (.LF, 1), (.L3, 1), (.LF, 0), (.L3, 0),
    (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s154 : Sys := mkSys .mB [(.L3, 3), (.LF, 2), (.L3, 1), (.LF, 0)] [(.R3, 0), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R10, 0)]
private def s184 : Sys := mkSys .mB [(.L3, 2), (.LF, 0), (.L3, 1), (.LF, 0), (.L3, 1),
    (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s214 : Sys := mkSys .mB [(.L3, 4), (.LF, 0), (.L3, 2), (.LF, 0)] [(.R3, 0), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s238 : Sys := mkSys .mB [(.L3, 8), (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s239 : Sys := mkSys .mB [(.LF, 0)] [(.R3, 9), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0)]
private def s240 : Sys := mkSys .mE [(.LF, 0), (.L3, 0)] [(.R3, 9), (.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s241 : Sys := mkSys .mE [(.LF, 10), (.L3, 0)] [(.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0)]
private def s270 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 2),
    (.L3, 0)] [(.R3, 3), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R10, 0)]
private def s300 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 1),
    (.L3, 0)] [(.R3, 4), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s330 : Sys := mkSys .mE [(.LF, 0), (.L3, 3), (.LF, 1), (.L3, 0)] [(.R3, 3), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s360 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 0),
    (.L3, 0)] [(.R3, 5), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s390 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 1), (.L3, 1), (.LF, 0),
    (.L3, 0)] [(.R3, 3), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
          (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s420 : Sys := mkSys .mE [(.LF, 0), (.L3, 3), (.LF, 0), (.L3, 0)] [(.R3, 4), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R10, 0)]
private def s450 : Sys := mkSys .mE [(.LF, 0), (.L3, 1), (.LF, 2), (.L3, 1)] [(.R3, 3), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R0, 0), (.R10, 0)]
private def s480 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 1)] [(.R3, 6), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s510 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 1), (.LF, 0),
    (.L3, 1)] [(.R3, 3), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s540 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 1), (.L3, 2)] [(.R3, 4), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s570 : Sys := mkSys .mE [(.LF, 0), (.L3, 2), (.LF, 0), (.L3, 2)] [(.R3, 3), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R10, 0)]
private def s600 : Sys := mkSys .mE [(.LF, 0), (.L3, 4)] [(.R3, 5), (.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s630 : Sys := mkSys .mE [(.LF, 5), (.L3, 1), (.LF, 0), (.L3, 2), (.LF, 6)] [(.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s660 : Sys := mkSys .mE [(.LF, 4), (.L3, 1), (.LF, 0), (.L3, 3), (.LF, 6)] [(.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s690 : Sys := mkSys .mE [(.LF, 11), (.L3, 0), (.LF, 5)] [(.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s720 : Sys := mkSys .mE [(.LF, 4), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 3), (.L3, 0),
    (.LF, 5)] [(.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s750 : Sys := mkSys .mE [(.LF, 5), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 2), (.L3, 0),
    (.LF, 5)] [(.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]
private def s780 : Sys := mkSys .mE [(.LF, 4), (.L3, 3), (.LF, 2), (.L3, 0), (.LF, 5)] [(.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
          (.R10, 0)]
private def s797 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 1), (.L3, 0), (.LF, 1), (.L3, 0),
    (.LF, 5)] [(.R3, 4), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R0, 0), (.R10, 0)]
private theorem r1 : iterWordMacro stepMacro 1 s₀ = some s1 := rfl
private theorem r2 : iterWordMacro stepMacro 2 s₀ = some s2 := iterChunk (n := 1) r1 rfl
private theorem r4 : iterWordMacro stepMacro 4 s₀ = some s4 := iterChunk (n := 2) r2 rfl
private theorem r24 : iterWordMacro stepMacro 24 s₀ = some s24 := iterChunk (n := 20) r4 rfl
private theorem r44 : iterWordMacro stepMacro 44 s₀ = some s44 := iterChunk (n := 20) r24 rfl
private theorem r64 : iterWordMacro stepMacro 64 s₀ = some s64 := iterChunk (n := 20) r44 rfl
private theorem r94 : iterWordMacro stepMacro 94 s₀ = some s94 := iterChunk (n := 30) r64 rfl
private theorem r124 : iterWordMacro stepMacro 124 s₀ = some s124 := iterChunk (n := 30) r94 rfl
private theorem r154 : iterWordMacro stepMacro 154 s₀ = some s154 := iterChunk (n := 30) r124 rfl
private theorem r184 : iterWordMacro stepMacro 184 s₀ = some s184 := iterChunk (n := 30) r154 rfl
private theorem r214 : iterWordMacro stepMacro 214 s₀ = some s214 := iterChunk (n := 30) r184 rfl
private theorem r238 : iterWordMacro stepMacro 238 s₀ = some s238 := iterChunk (n := 24) r214 rfl
private theorem r239 : iterWordMacro stepMacro 239 s₀ = some s239 := iterChunk (n := 1) r238 rfl
private theorem r240 : iterWordMacro stepMacro 240 s₀ = some s240 := iterChunk (n := 1) r239 rfl
private theorem r241 : iterWordMacro stepMacro 241 s₀ = some s241 := iterChunk (n := 1) r240 rfl
private theorem r270 : iterWordMacro stepMacro 270 s₀ = some s270 := iterChunk (n := 29) r241 rfl
private theorem r300 : iterWordMacro stepMacro 300 s₀ = some s300 := iterChunk (n := 30) r270 rfl
private theorem r330 : iterWordMacro stepMacro 330 s₀ = some s330 := iterChunk (n := 30) r300 rfl
private theorem r360 : iterWordMacro stepMacro 360 s₀ = some s360 := iterChunk (n := 30) r330 rfl
private theorem r390 : iterWordMacro stepMacro 390 s₀ = some s390 := iterChunk (n := 30) r360 rfl
private theorem r420 : iterWordMacro stepMacro 420 s₀ = some s420 := iterChunk (n := 30) r390 rfl
private theorem r450 : iterWordMacro stepMacro 450 s₀ = some s450 := iterChunk (n := 30) r420 rfl
private theorem r480 : iterWordMacro stepMacro 480 s₀ = some s480 := iterChunk (n := 30) r450 rfl
private theorem r510 : iterWordMacro stepMacro 510 s₀ = some s510 := iterChunk (n := 30) r480 rfl
private theorem r540 : iterWordMacro stepMacro 540 s₀ = some s540 := iterChunk (n := 30) r510 rfl
private theorem r570 : iterWordMacro stepMacro 570 s₀ = some s570 := iterChunk (n := 30) r540 rfl
private theorem r600 : iterWordMacro stepMacro 600 s₀ = some s600 := iterChunk (n := 30) r570 rfl
private theorem r630 : iterWordMacro stepMacro 630 s₀ = some s630 := iterChunk (n := 30) r600 rfl
private theorem r660 : iterWordMacro stepMacro 660 s₀ = some s660 := iterChunk (n := 30) r630 rfl
private theorem r690 : iterWordMacro stepMacro 690 s₀ = some s690 := iterChunk (n := 30) r660 rfl
private theorem r720 : iterWordMacro stepMacro 720 s₀ = some s720 := iterChunk (n := 30) r690 rfl
private theorem r750 : iterWordMacro stepMacro 750 s₀ = some s750 := iterChunk (n := 30) r720 rfl
private theorem r780 : iterWordMacro stepMacro 780 s₀ = some s780 := iterChunk (n := 30) r750 rfl
private theorem r797 : iterWordMacro stepMacro 797 s₀ = some s797 := iterChunk (n := 17) r780 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.mA, .mB, .mE], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.LF, .L3], [.R0, .R10, .R3, .R1100],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .LF =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .L3 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩),
      (fun t => match t with
        | .R0 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R10 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R3 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .R1100 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      match m with
      | .mA => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .mB => Or.inr (Or.inl fun _ _ _ _ => rfl)
      | .mE => Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, hv.2.2.1⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.LF, .L3] 3
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.R0, .R10, .R3, .R1100] 4
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .mA (altFrames D) [],
      fun D => ⟨⟨mrgL_altFrames D, trivial, trivial,
        Or.inr (Or.inr ⟨.modeP3, [], rfl, validSeg_altFrames D⟩)⟩,
        by simp [len_altFrames]; omega⟩⟩,
    ⟨s₀, ⟨mrgL_encodeW [false, false, true], (fun _ => rfl), Or.inl ⟨1, by decide, by decide⟩,
      Or.inl ⟨rfl, rfl⟩⟩,
    by decide,
    ⟨132, by decide,
      chkLR 132 0 0 [] [] [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] [1]
        rfl evalCfg_s0_eq (by decide)⟩,
    ⟨64, 797, s64, s797, by decide, by decide, by decide, r64, r797,
      by decide, by decide, by decide, by decide⟩,
    ⟨238, 240, 27, 30, s238, s239, s240, s241,
      by decide, by decide, by decide, by decide, by decide, r238, rfl, r240, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.L3, 8), rfl⟩, by decide⟩,
      Or.inr ⟨fin0_eq _, ⟨(.R3, 9), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨238, s238, s239, by decide, by decide, r238, rfl,
      fin0_eq _, ⟨(.L3, 8), rfl⟩, by decide⟩),
    (fun _ => ⟨240, s240, s241, by decide, by decide, r240, rfl,
      fin0_eq _, ⟨(.R3, 9), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .mA => ⟨0, s₀, by decide, rfl, rfl⟩
      | .mE => ⟨1, s1, by decide, r1, rfl⟩
      | .mB => ⟨4, s4, by decide, r4, rfl⟩),
    (fun t => match t with
      | .LF => ⟨0, s₀, 1, by decide, rfl, by decide⟩
      | .L3 => ⟨0, s₀, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .R10 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .R1100 => ⟨1, s1, 0, by decide, r1, by decide⟩
      | .R0 => ⟨2, s2, 0, by decide, r2, by decide⟩
      | .R3 => ⟨4, s4, 0, by decide, r4, by decide⟩),
    Or.inl ⟨.L3, fun d => mkSys .mB [(.L3, d), (.LF, 0)] [(.R3, 0), (.R1100, 0), (.R0, 0),
      (.R10, 0)],
      by decide,
      ⟨238, s238, 8, by decide, r238, by decide, by decide⟩,
      fun d => ⟨⟨mergedRunFrames_cons_run (by decide) d
          (fun _ _ _ h => by cases h; decide)
          (fun h => nomatch h),
        mergedRunFrames_cons_run (by decide) 0
          (fun _ _ _ h => by cases h; decide)
          (mrgR_rTailB false [true]),
        anchoredFrames_cons_nonzero ⟨1, by decide, by decide⟩ 0 (anchR_rTailB false (zn :=
          [true]) rfl (by decide)),
        ⟨0, false, [true], rfl, by decide, rfl,
          by simp [decodeW, boolOfTok, rem_append, rem_replicate_true, rem],
          by simp [decodeW],
          by simp [decodeW]⟩⟩,
        ⟨d, [(.LF, 0)], le_rfl, rfl⟩,
        ⟨mkSys .mB [(.LF, 0)] [(.R3, 0 + d + 1), (.R1100, 0), (.R0, 0), (.R10, 0)],
          rfl, ⟨(.L3, d), rfl⟩, by
            simp [topFrameBitLen, totalSystemBitLen, stackBitLen,
              frameBitLen, regsBitLenAux, specL, specR]; omega⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH
