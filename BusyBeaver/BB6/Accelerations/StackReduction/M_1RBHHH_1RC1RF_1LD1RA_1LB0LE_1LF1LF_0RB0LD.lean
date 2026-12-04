/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`

Formal `HasStackReduction` proof for `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`,
an asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 4
private def B : Fin 6 := 5
private def C : Fin 6 := 1
private def D : Fin 6 := 2
private def E : Fin 6 := 3
private def F : Fin 6 := 0

@[simp] private theorem multiStep_zero (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 0 = some c :=
  rfl
@[simp] private theorem multiStep_one (M : Machine Γ Λ) (c : Cfg Γ Λ) : multiStep M c 1 = step M c
  := rfl

private theorem multiStep_succ (M : Machine Γ Λ) (c : Cfg Γ Λ) (n : ℕ) :
    multiStep M c (n + 1) = (multiStep M c n).bind (step M) := by
  simp only [multiStep, Function.iterate_succ_apply']

private theorem multiStep_add (M : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : ℕ) :
    multiStep M c₁ (n + m) = (multiStep M c₁ n).bind (fun c₂ => multiStep M c₂ m) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Nat.add_succ, multiStep_succ, ih, Option.bind_assoc]
    simp_rw [multiStep_succ]

private theorem multiStep_trans (M : Machine Γ Λ) (c₁ c₂ c₃ : Cfg Γ Λ) (n m : ℕ)
    (h₁ : c₁ [M]⊢^{n} c₂) (h₂ : c₂ [M]⊢^{m} c₃) :
    c₁ [M]⊢^{n+m} c₃ := by
  rw [multiStep_add, h₁]; simp [h₂]

@[simp] private theorem pow_zero_list (u : List (Fin 2)) : u ^ (0 : Nat) = [] := rfl
@[simp] private theorem pow_succ_list (u : List (Fin 2)) (n : Nat) : u ^ (n + 1) = u ++ u ^ n := rfl
@[simp] private theorem nil_append_list (l : List (Fin 2)) : ([] : List (Fin 2)) ++ l = l := rfl
@[simp] private theorem cons_append_list (x : Fin 2) (xs ys : List (Fin 2)) : (x :: xs) ++ ys = x
  :: (xs ++ ys) := rfl
@[simp] private theorem append_nil_list (l : List (Fin 2)) : l ++ [] = l := List.append_nil l
@[simp] private theorem listblank_append_nil (b : ListBlank (Fin 2)) : ([] : List (Fin 2)) +>
  b = b := rfl
@[simp] private theorem listblank_append_cons (x : Fin 2) (xs : List (Fin 2)) (b : ListBlank (Fin
  2)) :
    (x :: xs) +> b = x >> (xs +> b) := rfl
@[simp] private theorem zero_cons_default : (0 : Fin 2) >> default = default := by
  apply Turing.ListBlank.ext; intro i; cases i <;> rfl
@[simp] private theorem default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
@[simp] private theorem default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
@[simp] private theorem init_nil : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) =
  ⟨some 0, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

@[simp] private theorem pow_zero_append_default :
    ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | n + 1 => by
    rw [Nat.add_comm n 1, list_pow_add, listblank_append_right_assoc, pow_zero_append_default n]
    exact zero_cons_default

-- ============================================================================
-- Digit-Stack Encodings (`dSym = 1, sSym = 0, maxSepL = 2, maxSepR = 1`)
-- ============================================================================

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encLeft R)

@[simp] private theorem encLeft_nil : encRight [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encLeft [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encLeft R) := rfl

private def encL_pair (a s : ℕ) (W : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (W <+ (([0] : List (Fin 2)) ^ (1 + s))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encR : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encR R)

@[simp] private theorem encR_nil : encR [] = default := rfl
@[simp] private theorem encR_cons (d : ℕ) (R : List ℕ) :
    encR (d :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
      ((([0] : List (Fin 2)) ^ 1) +> encR R) := rfl

private theorem encLeft_eq_encL_pair (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a, b) :: L) = encL_pair a (b % 2) (encRight L) := rfl

private theorem encRight_eq_encR (R : List (ℕ × ℕ)) :
    encLeft R = encR (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    simp only [encRight_cons, Nat.mod_one, Nat.add_zero, List.map_cons, encR_cons, ih]

private theorem encR_eq_encRight (R : List ℕ) :
    encR R = encLeft (R.map (fun d => (d, 0))) := by
  induction R with
  | nil => rfl
  | cons d R' ih =>
    simp only [encR_cons, List.map_cons, encRight_cons, Nat.mod_one, Nat.add_zero, ih]


private theorem encL_pair_zero_zero (W : ListBlank (Fin 2)) :
    encL_pair 0 0 W = (1 : Fin 2) >> (0 : Fin 2) >> W := rfl

private theorem encL_pair_zero_one (W : ListBlank (Fin 2)) :
    encL_pair 0 1 W = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W := rfl

private theorem encL_pair_zero_two (W : ListBlank (Fin 2)) :
    encL_pair 0 2 W = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W := rfl

private theorem encL_pair_zero_three (W : ListBlank (Fin 2)) :
    encL_pair 0 3 W = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W
      := rfl

private theorem encL_pair_zero_s (s : ℕ) (W : ListBlank (Fin 2)) :
    encL_pair 0 s W = (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (1 + s)) +> W) := rfl

private theorem encL_pair_succ (a s : ℕ) (W : ListBlank (Fin 2)) :
    encL_pair (a + 1) s W = (1 : Fin 2) >> encL_pair a s W := by
  simp only [encL_pair, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encL_pair_one_s (s : ℕ) (W : ListBlank (Fin 2)) :
    encL_pair 1 s W = (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (1 + s)) +> W) := by
  rw [encL_pair_succ 0 s W, encL_pair_zero_s]

private theorem encL_pair_zero_add2 (s : ℕ) (W : ListBlank (Fin 2)) :
    encL_pair 0 (s + 2) W = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^
      (1 + s)) +> W) := by
  rw [encL_pair_zero_s, show 1 + (s + 2) = 2 + (1 + s) by omega, list_pow_add,
    listblank_append_right_assoc]
  rfl

private theorem encL_pair_zero_add3 (s : ℕ) (W : ListBlank (Fin 2)) :
    encL_pair 0 (s + 3) W = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] :
      List (Fin 2)) ^ (1 + s)) +> W) := by
  rw [encL_pair_zero_s, show 1 + (s + 3) = 3 + (1 + s) by omega, list_pow_add,
    listblank_append_right_assoc]
  rfl

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encRight ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) :=
  encL_pair_succ a (b % 2) (encRight L)

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (1 : Fin 2) >> ((encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a, b) :: L) = encRight ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encRight_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d, b) :: R) = encLeft ((d, 0) :: R) := by
  simp only [encRight_cons, Nat.mod_one]

private theorem encRight_zero (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d + 1, b) :: R) = (1 : Fin 2) >> encLeft ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ 1) +> encLeft R)) := by
  simp only [encRight_cons, Nat.one_mul, Nat.mod_one, Nat.add_zero]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encR_zero (R : List ℕ) :
    encR (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encR R := rfl

private theorem encR_one (R : List ℕ) :
    encR (1 :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encR R := rfl

private theorem encR_two (R : List ℕ) :
    encR (2 :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encR R := rfl

private theorem encR_succ (d : ℕ) (R : List ℕ) :
    encR ((d + 1) :: R) = (1 : Fin 2) >> encR (d :: R) := by
  simp only [encR_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def bumpR : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R

private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight L = encRight (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

private theorem encR_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encR R = encR (bumpR R) := by
  rcases R with _ | ⟨d, R'⟩
  · simp [bumpR]
  · exact (encR_succ d R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, default_head, default_tail, encLeft_nil, encRight_nil, encR_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
  try rfl))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

-- ============================================================================
-- Canonical Stack Modes (`ER, DL, CL, C0L`) and Internal Modes
-- ============================================================================

private def cfg_ER (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{E}} (encRight L)

private def cfg_DL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{D}}> (encRight L)

private def cfg_CL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{C}}> (encRight L)

private def cfg_C0L (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encLeft R) {{C}}> (encRight L)

private inductive StackMode
  | ER
  | DL
  | CL
  | C0L
  deriving DecidableEq

private def evalStackCfgMir : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .ER, L, R => cfg_ER L R
  | .DL, L, R => cfg_DL L R
  | .CL, L, R => cfg_CL L R
  | .C0L, L, R => cfg_C0L L R

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfgMir m R L

private def IsInStackSystemMir (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfgMir m L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private inductive RetMode
  | DL
  | CL
  | C0L
  deriving DecidableEq

private def modeCfg : RetMode → ListBlank (Fin 2) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .DL, U, R => (encR R) {{D}}> U
  | .CL, U, R => (encR R) {{C}}> U
  | .C0L, U, R => ((0 : Fin 2) >> encR R) {{C}}> U

private def brCfg (U : ListBlank (Fin 2)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encR R) <{{B}} U

private theorem modeCfg_in_stack (m : RetMode) (L : List (ℕ × ℕ)) (R : List ℕ) :
    IsInStackSystemMir (modeCfg m (encRight L) R) := by
  cases m with
  | DL =>
    exact
      ⟨.DL, L, R.map (fun d => (d, 0)),
        by simp [evalStackCfgMir, cfg_DL, modeCfg, ← encR_eq_encRight]⟩
  | CL =>
    exact
      ⟨.CL, L, R.map (fun d => (d, 0)),
        by simp [evalStackCfgMir, cfg_CL, modeCfg, ← encR_eq_encRight]⟩
  | C0L =>
    exact
      ⟨.C0L, L, R.map (fun d => (d, 0)),
        by simp [evalStackCfgMir, cfg_C0L, modeCfg, ← encR_eq_encRight]⟩

private def Halts (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone

private theorem halts_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : Halts
  c₂) :
    Halts c₁ := by
  rcases h₂ with ⟨cfg', hstep, hnone⟩
  exact ⟨cfg', stepPlus_trans h₁ hstep, hnone⟩

private theorem halts_or_stack_of_halts {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hs, hn⟩
  exact ⟨cfg', hs, Or.inr hn⟩

-- ============================================================================
-- Clean Predicates, Weights, and Elementary Step Lemmas
-- ============================================================================

private def c_mode : RetMode → ℕ
  | .DL => 2
  | .CL => 1
  | .C0L => 0

private def b_val (k : ℕ) : ℕ :=
  if k = 0 then 0 else 2 * k - 1

private theorem b_val_zero : b_val 0 = 0 := rfl
private theorem b_val_one : b_val 1 = 1 := rfl

private theorem b_val_succ_le (k : ℕ) : b_val (k + 1) ≤ b_val k + 2 := by
  rcases k with _ | k' <;> (simp [b_val]; try omega)

private theorem b_val_add_ge_two (a k2 : ℕ) :
    b_val (a + k2) + 3 ≤ b_val (a + 2) + b_val k2 := by
  rcases a with _ | a' <;> rcases k2 with _ | k2' <;> (simp [b_val]; try omega)

private theorem b_val_ge_three (a : ℕ) : b_val (a + 2) ≥ 3 := by
  simp [b_val]; omega

private def AllMod3 (R : List ℕ) : Prop :=
  ∀ x ∈ R, x % 3 = 0

private theorem allMod3_nil : AllMod3 [] := by
  intro x hx; cases hx

private theorem allMod3_cons {d : ℕ} {R : List ℕ} (hd : d % 3 = 0) (hR : AllMod3 R) :
    AllMod3 (d :: R) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hd
  · exact hR x hx'

private theorem allMod3_tail {d : ℕ} {R : List ℕ} (h : AllMod3 (d :: R)) : AllMod3 R := by
  intro x hx; exact h x (List.mem_cons_of_mem d hx)

private theorem allMod3_head {d : ℕ} {R : List ℕ} (h : AllMod3 (d :: R)) : d % 3 = 0 :=
  h d (List.Mem.head _)

private def CleanR : RetMode → List ℕ → Prop
  | .DL, R => ∃ d tail, R = d :: tail ∧ d % 3 = 0 ∧ AllMod3 tail
  | .CL, R => ∃ d tail, R = d :: tail ∧ d % 3 = 2 ∧ AllMod3 tail
  | .C0L, R => AllMod3 R

private def CleanBR (R : List ℕ) : Prop :=
  AllMod3 R.tail ∧ ∀ d tail, R = d :: tail → d % 3 = 0 ∨ d % 3 = 1

private def w_clean : List ℕ → ℕ
  | [] => 0
  | d :: tail => (if d % 3 = 1 then 0 else 1) + tail.length

private theorem w_clean_le_length (R : List ℕ) : w_clean R ≤ R.length := by
  cases R with
  | nil => rfl
  | cons d tail =>
    simp only [w_clean, List.length_cons]
    split_ifs <;> omega

private theorem cleanBR_of_allMod3 {R : List ℕ} (h : AllMod3 R) : CleanBR R := by
  rcases R with _ | ⟨d, tail⟩
  · exact ⟨allMod3_nil, by intro _ _ h'; cases h'⟩
  · refine ⟨allMod3_tail h, ?_⟩
    intro d' tail' heq
    injection heq with hd _
    subst hd
    exact Or.inl (allMod3_head h)

private theorem step_pop_0_0 (m : RetMode) (W : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    ∃ m_out R_out,
      ((modeCfg m (encL_pair 0 0 W) R) [target_tm]⊢⁺ modeCfg m_out W R_out) ∧
      CleanR m_out R_out ∧
      R_out.length + c_mode m = R.length + 1 + c_mode m_out := by
  cases m with
  | DL =>
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    refine ⟨.CL, (d + 2) :: tail, ?_, ⟨d + 2, tail, rfl, by omega, htail⟩, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_succ (d + 1), encR_succ d]
    execute 2
  | CL =>
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    refine ⟨.C0L, (d + 1) :: tail, ?_, allMod3_cons (by omega) htail, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_succ d]
    execute 2
  | C0L =>
    refine ⟨.C0L, 0 :: R, ?_, allMod3_cons rfl hclean, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_zero]
    execute 2

private theorem step_pop_0_1 (m : RetMode) (W : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    ∃ R_out,
      ((modeCfg m (encL_pair 0 1 W) R) [target_tm]⊢⁺ modeCfg .DL W R_out) ∧
      CleanR .DL R_out ∧
      R_out.length + c_mode m = R.length + c_mode .DL := by
  cases m with
  | DL =>
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    refine ⟨(d + 3) :: tail, ?_, ⟨d + 3, tail, rfl, by omega, htail⟩, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_succ (d + 2), encR_succ (d + 1), encR_succ d]
    execute 3
  | CL =>
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    refine ⟨0 :: (d + 1) :: tail, ?_, ⟨0, (d + 1) :: tail, rfl, rfl, allMod3_cons
      (by omega) htail⟩, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_zero, encR_succ d]
    execute 3
  | C0L =>
    refine ⟨0 :: 0 :: R, ?_, ⟨0, 0 :: R, rfl, rfl, allMod3_cons rfl hclean⟩, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_zero, encR_zero]
    execute 3

private theorem step_four_left (m : RetMode) (V : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR
  m R) :
    ∃ R_next,
      ((modeCfg m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R) [target_tm]⊢⁺
        brCfg (encL_pair 0 0 ((1 : Fin 2) >> V)) R_next) ∧
      CleanBR R_next ∧
      w_clean R_next + c_mode m = R.length + 1 := by
  cases m with
  | DL =>
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    have hd1 : (d + 1) % 3 = 1 := by omega
    refine ⟨(d + 1) :: tail, ?_, ⟨htail, ?_⟩, ?_⟩
    · dsimp only [modeCfg, brCfg]
      rw [encL_pair_zero_zero, encR_succ d]
      execute 6
    · intro d' tail' heq; injection heq with h1 _; subst h1; exact Or.inr hd1
    · simp [w_clean, hd1, c_mode]
  | CL =>
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    have hd1 : (d + 1) % 3 = 0 := by omega
    refine ⟨(d + 1) :: tail, ?_, ⟨htail, ?_⟩, ?_⟩
    · dsimp only [modeCfg, brCfg]
      rw [encL_pair_zero_zero, encR_succ d]
      execute 6
    · intro d' tail' heq; injection heq with h1 _; subst h1; exact Or.inl hd1
    · simp [w_clean, hd1, c_mode]; omega
  | C0L =>
    refine ⟨0 :: R, ?_, ⟨hclean, ?_⟩, ?_⟩
    · dsimp only [modeCfg, brCfg]
      rw [encL_pair_zero_zero, encR_zero]
      execute 6
    · intro d' tail' heq; injection heq with h1 _; subst h1; exact Or.inl rfl
    · simp [w_clean, c_mode]; omega

private theorem step_two_ones (m : RetMode) (V : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    Halts (modeCfg m ((1 : Fin 2) >> (1 : Fin 2) >> V) R) ∨
    ∃ R_next,
      ((modeCfg m ((1 : Fin 2) >> (1 : Fin 2) >> V) R) [target_tm]⊢⁺
        brCfg ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R_next) ∧
      CleanBR R_next ∧
      w_clean R_next + c_mode m ≤ R.length := by
  cases m with
  | DL =>
    left
    refine ⟨⟨some F, ⟨1, (1 : Fin 2) >> encR R, V⟩⟩, ?_, rfl⟩
    dsimp only [modeCfg]
    execute 1
  | CL =>
    right
    rcases hclean with ⟨d, tail, rfl, hd, htail⟩
    rcases d with _ | d'
    · omega
    · have hd' : d' % 3 = 1 := by omega
      refine ⟨d' :: tail, ?_, ⟨htail, ?_⟩, ?_⟩
      · dsimp only [modeCfg, brCfg]
        rw [encR_succ d']
        execute 4
      · intro d1 t1 heq; injection heq with h1 _; subst h1; exact Or.inr hd'
      · simp [w_clean, hd', c_mode]
  | C0L =>
    right
    refine ⟨R, ?_, cleanBR_of_allMod3 hclean, ?_⟩
    · dsimp only [modeCfg, brCfg]
      execute 4
    · simpa [c_mode] using w_clean_le_length R

-- Step lemmas for `brCfg`
private theorem step_br_nil (U : ListBlank (Fin 2)) :
    ((brCfg U []) [target_tm]⊢⁺ modeCfg .C0L U []) := by
  dsimp only [brCfg, modeCfg]; execute 1

private theorem step_br_zero_nil (U : ListBlank (Fin 2)) :
    ((brCfg U [0]) [target_tm]⊢⁺ modeCfg .CL U [2]) := by
  dsimp only [brCfg, modeCfg]
  rw [encR_zero, encR_two, encR_nil]
  execute 5

private theorem step_br_one_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((brCfg U (1 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) tail) := by
  dsimp only [brCfg]
  rw [encR_one, encL_pair_zero_one]
  execute 3

private theorem step_br_two_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((brCfg U (2 :: tail)) [target_tm]⊢⁺ modeCfg .DL U (0 :: 0 :: tail)) := by
  dsimp only [brCfg, modeCfg]
  rw [encR_two, encR_zero, encR_zero]
  execute 7

private theorem step_br_add3_cons (U : ListBlank (Fin 2)) (d : ℕ) (tail : List ℕ) :
    ((brCfg U ((d + 3) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) (d :: tail)) := by
  dsimp only [brCfg]
  rw [encR_succ (d + 2), encR_succ (d + 1), encR_succ d, encL_pair_zero_one]
  execute 3

private theorem step_br_zero_zero_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((brCfg U (0 :: 0 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 2 U) tail) := by
  dsimp only [brCfg]
  rw [encR_zero, encR_zero, encL_pair_zero_two]
  execute 6

private theorem step_br_zero_one_cons (a s : ℕ) (W : ListBlank (Fin 2)) (tail : List ℕ) :
    ((brCfg (encL_pair a s W) (0 :: 1 :: tail)) [target_tm]⊢⁺
      brCfg (encL_pair 0 0 (encL_pair (a + 1) s W)) (0 :: tail)) := by
  dsimp only [brCfg]
  rw [encR_zero, encR_one, encR_zero, encL_pair_zero_zero, encL_pair_succ]
  execute 13

private theorem step_br_zero_add2_cons (U : ListBlank (Fin 2)) (d2 : ℕ) (tail : List ℕ) :
    ((brCfg U (0 :: (d2 + 2) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 2 U) (d2 :: tail)) := by
  dsimp only [brCfg]
  rw [encR_zero ((d2 + 2) :: tail), encR_succ (d2 + 1), encR_succ d2, encL_pair_zero_two]
  execute 6

-- ============================================================================
-- Stage 1: Coupled Induction for `CleanBrout` and `PopOut`
-- ============================================================================

private def CleanBrout (n a s : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Halts cfg ∨
  ∃ m_out k_out R_out,
    (cfg [target_tm]⊢⁺ modeCfg m_out (encL_pair (a + k_out) s W) R_out) ∧
    CleanR m_out R_out ∧
    R_out.length + b_val k_out ≤ 2 * n + c_mode m_out

private def PopOut (m_bound s a_bot s_bot : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6))
  : Prop :=
  Halts cfg ∨
  ∃ m_out k_out R_out,
    (cfg [target_tm]⊢⁺ modeCfg m_out (encL_pair (a_bot + k_out) s_bot W) R_out) ∧
    CleanR m_out R_out ∧
    (if s = 0 then
       (k_out = 0 ∧ R_out.length ≤ 2 * m_bound + 1 + c_mode m_out) ∨
       R_out.length + b_val k_out ≤ 2 * m_bound + c_mode m_out
     else
       R_out.length + b_val k_out ≤ 2 * (m_bound + (s + 1) / 3) + c_mode m_out)

private theorem pop_clean_zero_at_K (K : ℕ)
    (ih_br : ∀ n < K, ∀ R a s W, CleanBR R → w_clean R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R))
    (ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ s m R m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → R.length ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair 0 s (encL_pair a_bot s_bot W)) R) := by
  intro s
  refine Nat.strong_induction_on s ?_
  intro s ih_s m R m_bound a_bot s_bot W hclean hK hlen
  rcases s with _ | _ | _ | s'
  · -- s = 0
    obtain ⟨m_out, R_out, hstep, hclean_out, hlen_out⟩ :=
      step_pop_0_0 m (encL_pair a_bot s_bot W) R hclean
    right
    refine ⟨m_out, 0, R_out, ?_, hclean_out, ?_⟩
    · simpa using hstep
    · rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, by omega⟩
  · -- s = 1
    obtain ⟨R_out, hstep, hclean_out, hlen_out⟩ :=
      step_pop_0_1 m (encL_pair a_bot s_bot W) R hclean
    right
    refine ⟨.DL, 0, R_out, ?_, hclean_out, ?_⟩
    · simpa using hstep
    · rw [ite_eq_right (by decide)]
      simp only [b_val_zero]
      omega
  · -- s = 2
    obtain ⟨R_next, hstep1, hclean_next, hw_next⟩ :=
      step_four_left m (encL_pair a_bot s_bot W) R hclean
    rw [← encL_pair_succ a_bot s_bot W, ← encL_pair_zero_two] at hstep1
    have hn_lt : w_clean R_next / 2 < K := by omega
    have hbr :=
      ih_br (w_clean R_next / 2) hn_lt R_next 0 0 (encL_pair (a_bot + 1) s_bot W) hclean_next rfl
    rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
    · exact Or.inl (halts_stepPlus hstep1 hhalt)
    · rw [Nat.zero_add] at hstep2
      have hK1 : m_bound < K := by omega
      have hlen1' : R1.length + b_val k1 ≤ 2 * m_bound + c_mode m1 := by omega
      have hpop1 := ih_pop m_bound hK1 m1 R1 k1 0 m_bound (a_bot + 1) s_bot W hclean1
        (by omega) hlen1'
      rcases hpop1 with hhalt2 | ⟨m2, k2, R2, hstep3, hclean2, hbound2⟩
      · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
      · rw [ite_eq_left rfl] at hbound2
        right
        refine ⟨m2, k2 + 1, R2, ?_, hclean2, ?_⟩
        · rw [show a_bot + (k2 + 1) = a_bot + 1 + k2 by omega]
          exact stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
        · rw [ite_eq_right (by decide)]
          have hb_succ := b_val_succ_le k2
          have hb1 : b_val 1 = 1 := rfl
          rcases hbound2 with ⟨rfl, hlen2⟩ | hlen2
          · rw [Nat.zero_add, hb1]; omega
          · omega
  · -- s = s' + 3
    have hdiv_s : (s' + 1 + 1 + 1 + 1) / 3 = (s' + 1) / 3 + 1 := by
      rw [show s' + 1 + 1 + 1 + 1 = (s' + 1) + 3 by omega, Nat.add_div_right _ (by decide)]
    rw [hdiv_s] at hK
    obtain ⟨R_next, hstep1, hclean_next, hw_next⟩ :=
      step_four_left m ((([0] : List (Fin 2)) ^ (1 + s')) +> encL_pair a_bot s_bot W) R hclean
    rw [← encL_pair_zero_s s', ← encL_pair_zero_add3 s'] at hstep1
    have hn_lt : w_clean R_next / 2 < K := by omega
    have hbr :=
      ih_br (w_clean R_next / 2) hn_lt R_next 0 0 (encL_pair 0 s' (encL_pair a_bot s_bot W))
        hclean_next rfl
    rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
    · exact Or.inl (halts_stepPlus hstep1 hhalt)
    · rw [Nat.zero_add] at hstep2
      have hK1 : m_bound < K := by omega
      have hlen1' : R1.length + b_val k1 ≤ 2 * m_bound + c_mode m1 := by omega
      have hpop1 := ih_pop m_bound hK1 m1 R1 k1 0 m_bound 0 s' (encL_pair a_bot s_bot W) hclean1
        (by omega) hlen1'
      rcases hpop1 with hhalt2 | ⟨m2, k2, R2, hstep3, hclean2, hbound2⟩
      · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
      · rw [Nat.zero_add] at hstep3
        rw [ite_eq_left rfl] at hbound2
        have hstep123 := stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
        rcases hbound2 with ⟨rfl, hlen2⟩ | hlen2
        · -- k2 = 0, R2.length ≤ 2 * m_bound + 1 + c_mode m2
          rcases s' with _ | s''
          · -- s' = 0
            obtain ⟨m_out, R_out, hstep4, hclean_out, hlen_out⟩ :=
              step_pop_0_0 m2 (encL_pair a_bot s_bot W) R2 hclean2
            right
            refine ⟨m_out, 0, R_out, ?_, hclean_out, ?_⟩
            · simpa using stepPlus_trans hstep123 hstep4
            · rw [ite_eq_right (by decide)]
              simp only [b_val_zero]
              omega
          · -- s' = s'' + 1 ≥ 1
            have hs_lt : s'' + 1 < s'' + 1 + 3 := by omega
            have hK_eq : (m_bound + 1) + (s'' + 1 + 1) / 3 = K := by omega
            have hlen2' : R2.length ≤ 2 * (m_bound + 1) + c_mode m2 := by omega
            have hsub := ih_s (s'' + 1) hs_lt m2 R2 (m_bound + 1) a_bot s_bot W hclean2 hK_eq hlen2'
            rcases hsub with hhalt3 | ⟨m_out, k_out, R_out, hstep4, hclean_out, hbound_out⟩
            · exact Or.inl (halts_stepPlus hstep123 hhalt3)
            · rw [ite_eq_right (by omega)] at hbound_out
              right
              refine ⟨m_out, k_out, R_out, stepPlus_trans hstep123 hstep4, hclean_out, ?_⟩
              have hdiv_s'' : (s'' + 1 + 1 + 1 + 1 + 1) / 3 = (s'' + 1 + 1) / 3 + 1 := by
                rw [show s'' + 1 + 1 + 1 + 1 + 1 = (s'' + 1 + 1) + 3 by omega, Nat.add_div_right _
                  (by decide)]
              rw [ite_eq_right (by omega), hdiv_s'']
              omega
        · -- R2.length + b_val k2 ≤ 2 * m_bound + c_mode m2
          have hK2 : m_bound + (s' + 1) / 3 < K := by omega
          have hpop2 :=
            ih_pop (m_bound + (s' + 1) / 3) hK2 m2 R2 k2 s' m_bound a_bot s_bot W hclean2 rfl hlen2
          rcases hpop2 with hhalt3 | ⟨m_out, k_out, R_out, hstep4, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus hstep123 hhalt3)
          · right
            refine ⟨m_out, k_out, R_out, stepPlus_trans hstep123 hstep4, hclean_out, ?_⟩
            rw [ite_eq_right (by omega), hdiv_s]
            by_cases hs' : s' = 0
            · subst hs'
              rw [ite_eq_left rfl] at hbound_out
              rcases hbound_out with ⟨rfl, h1⟩ | h1
              · simp only [b_val_zero]; omega
              · omega
            · rw [ite_eq_right hs'] at hbound_out
              omega

private theorem pop_clean_at_K (K : ℕ)
    (ih_br : ∀ n < K, ∀ R a s W, CleanBR R → w_clean R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R))
    (ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ m_bound a s m R a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) := by
  intro m_bound
  refine Nat.strong_induction_on m_bound ?_
  intro m_bound ih_m a s m R a_bot s_bot W hclean hK hlen
  rcases a with _ | _ | a'
  · -- a = 0
    rw [b_val_zero, Nat.add_zero] at hlen
    exact pop_clean_zero_at_K K ih_br ih_pop s m R m_bound a_bot s_bot W hclean hK hlen
  · -- a = 1
    rw [b_val_one] at hlen
    have hstep :=
      step_two_ones m ((([0] : List (Fin 2)) ^ (1 + s)) +> encL_pair a_bot s_bot W) R hclean
    rw [← encL_pair_one_s s, ← encL_pair_zero_add2 s] at hstep
    rcases hstep with hhalt | ⟨R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt
    · have hm_pos : m_bound ≥ 1 := by omega
      have hn_lt : w_clean R_next / 2 < K := by omega
      have hbr :=
        ih_br (w_clean R_next / 2) hn_lt R_next 0 (s + 2) (encL_pair a_bot s_bot W) hclean_next rfl
      rcases hbr with hhalt2 | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt2)
      · rw [Nat.zero_add] at hstep2
        have hlen1' : R1.length + b_val k1 ≤ 2 * (m_bound - 1) + c_mode m1 := by omega
        have hsub : PopOut (m_bound - 1) (s + 2) a_bot s_bot W
            (modeCfg m1 (encL_pair k1 (s + 2) (encL_pair a_bot s_bot W)) R1) := by
          by_cases hK_lt : (m_bound - 1) + (s + 2 + 1) / 3 < K
          · exact ih_pop ((m_bound - 1) + (s + 2 + 1) / 3) hK_lt m1 R1 k1 (s + 2) (m_bound - 1)
              a_bot s_bot W hclean1 rfl hlen1'
          · have hm_lt : m_bound - 1 < m_bound := by omega
            have hK_eq : (m_bound - 1) + (s + 2 + 1) / 3 = K := by omega
            exact ih_m (m_bound - 1) hm_lt k1 (s + 2) m1 R1 a_bot s_bot W hclean1 hK_eq hlen1'
        rcases hsub with hhalt3 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
        · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt3)
        · rw [ite_eq_right (by omega)] at hbound_out
          right
          refine
            ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3, hclean_out,
              ?_⟩
          by_cases hs : s = 0
          · subst hs
            rw [ite_eq_left rfl]
            exact Or.inr (by omega)
          · rw [ite_eq_right hs]
            omega
  · -- a = a' + 2
    change R.length + b_val (a' + 2) ≤ 2 * m_bound + c_mode m at hlen
    have hb_ge3 := b_val_ge_three a'
    have hstep := step_two_ones m (encL_pair a' s (encL_pair a_bot s_bot W)) R hclean
    rw [← encL_pair_succ a' s, ← encL_pair_succ (a' + 1) s, ← encL_pair_zero_one] at hstep
    rcases hstep with hhalt | ⟨R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt
    · have hm_ge2 : m_bound ≥ 2 := by omega
      have hn_lt : w_clean R_next / 2 < K := by omega
      have hbr :=
        ih_br (w_clean R_next / 2) hn_lt R_next 0 1 (encL_pair a' s (encL_pair a_bot s_bot W))
          hclean_next rfl
      rcases hbr with hhalt2 | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt2)
      · rw [Nat.zero_add] at hstep2
        have hpop1 :=
          ih_pop (w_clean R_next / 2) hn_lt m1 R1 k1 1 (w_clean R_next / 2) a' s (encL_pair a_bot
            s_bot W) hclean1 (by omega) hlen1
        rcases hpop1 with hhalt3 | ⟨m2, k2, R2, hstep3, hclean2, hbound2⟩
        · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt3)
        · rw [ite_eq_right (by decide)] at hbound2
          have hbound2' : R2.length + b_val k2 ≤ 2 * (w_clean R_next / 2) + c_mode m2 := by
            simpa using hbound2
          have hstep123 := stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
          have hK2 : (m_bound - 1) + (s + 1) / 3 < K := by omega
          have hb_add := b_val_add_ge_two a' k2
          have hlen2' : R2.length + b_val (a' + k2) ≤ 2 * (m_bound - 1) + c_mode m2 := by omega
          have hpop2 :=
            ih_pop ((m_bound - 1) + (s + 1) / 3) hK2 m2 R2 (a' + k2) s (m_bound - 1) a_bot s_bot W
              hclean2 rfl hlen2'
          rcases hpop2 with hhalt4 | ⟨m_out, k_out, R_out, hstep4, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus hstep123 hhalt4)
          · right
            refine ⟨m_out, k_out, R_out, stepPlus_trans hstep123 hstep4, hclean_out, ?_⟩
            by_cases hs : s = 0
            · subst hs
              rw [ite_eq_left rfl] at hbound_out ⊢
              rcases hbound_out with ⟨rfl, h1⟩ | h1
              · exact Or.inr (by simp only [b_val_zero]; omega)
              · exact Or.inr (by omega)
            · rw [ite_eq_right hs] at hbound_out ⊢
              omega

private theorem br_clean_at_K (K : ℕ)
    (ih_br : ∀ n < K, ∀ R a s W, CleanBR R → w_clean R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R))
    (pop_le_K : ∀ K' ≤ K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ len R a s W, R.length = len → CleanBR R → w_clean R / 2 = K →
      CleanBrout K a s W (brCfg (encL_pair a s W) R) := by
  intro len
  refine Nat.strong_induction_on len ?_
  intro len ih_len R a s W hlen_eq hclean hK
  rcases R with _ | ⟨d, tail⟩
  · -- R = []
    have hK0 : K = 0 := by simp [w_clean] at hK; omega
    subst hK0
    right
    refine ⟨.C0L, 0, [], ?_, allMod3_nil, by simp [b_val_zero, c_mode]⟩
    simpa using step_br_nil (encL_pair a s W)
  · -- R = d :: tail
    have hhead : ∀ d0 a0 s0 W0, CleanBR (d0 :: tail) → w_clean (d0 :: tail) / 2 = K →
        CleanBrout K a0 s0 W0 (brCfg (encL_pair a0 s0 W0) (d0 :: tail)) := by
      intro d0
      refine Nat.strong_induction_on d0 ?_
      intro d0 ih_d a0 s0 W0 hclean0 hK0
      rcases d0 with _ | _ | _ | d'
      · -- d0 = 0
        rcases tail with _ | ⟨_ | _ | d2, tail'⟩
        · -- R = [0]
          have hK0' : K = 0 := by simp [w_clean] at hK0; omega
          subst hK0'
          right
          refine ⟨.CL, 0, [2], ?_, ⟨2, [], rfl, rfl, allMod3_nil⟩, by simp [b_val_zero, c_mode]⟩
          simpa using step_br_zero_nil (encL_pair a0 s0 W0)
        · -- R = 0 :: 0 :: tail'
          have hstep1 := step_br_zero_zero_cons (encL_pair a0 s0 W0) tail'
          have htail_mod3 : AllMod3 tail' := allMod3_tail hclean0.1
          have hclean_sub : CleanBR tail' := cleanBR_of_allMod3 htail_mod3
          have hw_le : w_clean tail' ≤ tail'.length := w_clean_le_length tail'
          have hK0' : (w_clean tail' + 2) / 2 = K ∨ w_clean tail' / 2 + 1 ≤ K := by
            simp [w_clean] at hK0; omega
          have hn_lt : w_clean tail' / 2 < K := by omega
          have hbr := ih_br (w_clean tail' / 2) hn_lt tail' 0 2 (encL_pair a0 s0 W0) hclean_sub rfl
          rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
          · exact Or.inl (halts_stepPlus hstep1 hhalt)
          · rw [Nat.zero_add] at hstep2
            have hK_pop : (w_clean tail' / 2) + 1 ≤ K := by omega
            have hpop :=
              pop_le_K ((w_clean tail' / 2) + 1) hK_pop m1 R1 k1 2 (w_clean tail' / 2) a0 s0 W0
                hclean1 rfl hlen1
            rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
            · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
            · rw [ite_eq_right (by decide)] at hbound_out
              have hbound_out' : R_out.length + b_val k_out ≤ 2 * (w_clean tail' / 2 + 1) + c_mode
                m_out := by simpa using hbound_out
              right
              exact
                ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                  hclean_out, by omega⟩
        · -- R = 0 :: 1 :: tail' (impossible since AllMod3 (1 :: tail'))
          have h1 := allMod3_head hclean0.1
          omega
        · -- R = 0 :: (d2 + 2) :: tail'
          have hstep1 := step_br_zero_add2_cons (encL_pair a0 s0 W0) d2 tail'
          have hd2_mod : (d2 + 2) % 3 = 0 := allMod3_head hclean0.1
          have hd2_1 : d2 % 3 = 1 := by omega
          have htail_mod3 : AllMod3 tail' := allMod3_tail hclean0.1
          have hclean_sub : CleanBR (d2 :: tail') := ⟨htail_mod3, by
            intro d1 t1 heq; injection heq with h1 _; subst h1; exact Or.inr hd2_1⟩
          have hw_sub : w_clean (d2 :: tail') = tail'.length := by simp [w_clean, hd2_1]
          have hK0' : w_clean (d2 :: tail') / 2 + 1 ≤ K := by
            simp [w_clean] at hK0; omega
          have hn_lt : w_clean (d2 :: tail') / 2 < K := by omega
          have hbr :=
            ih_br (w_clean (d2 :: tail') / 2) hn_lt (d2 :: tail') 0 2 (encL_pair a0 s0 W0)
              hclean_sub rfl
          rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
          · exact Or.inl (halts_stepPlus hstep1 hhalt)
          · rw [Nat.zero_add] at hstep2
            have hK_pop : (w_clean (d2 :: tail') / 2) + 1 ≤ K := by omega
            have hpop :=
              pop_le_K ((w_clean (d2 :: tail') / 2) + 1) hK_pop m1 R1 k1 2 (w_clean (d2 :: tail') /
                2) a0 s0 W0 hclean1 rfl hlen1
            rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
            · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
            · rw [ite_eq_right (by decide)] at hbound_out
              have hbound_out' : R_out.length + b_val k_out ≤ 2 * (w_clean (d2 :: tail') / 2 + 1) +
                c_mode m_out := by simpa using hbound_out
              right
              exact
                ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                  hclean_out, by omega⟩
      · -- d0 = 1
        have hstep1 := step_br_one_cons (encL_pair a0 s0 W0) tail
        have hclean_sub : CleanBR tail := cleanBR_of_allMod3 hclean0.1
        have hw_le : w_clean tail ≤ tail.length := w_clean_le_length tail
        simp only [w_clean] at hK0
        have hn_le : w_clean tail / 2 ≤ K := by omega
        have hbr : CleanBrout (w_clean tail / 2) 0 1 (encL_pair a0 s0 W0) (brCfg (encL_pair 0 1
          (encL_pair a0 s0 W0)) tail) := by
          rcases Nat.lt_or_eq_of_le hn_le with hlt | heq
          · exact ih_br (w_clean tail / 2) hlt tail 0 1 (encL_pair a0 s0 W0) hclean_sub rfl
          · rw [heq]
            exact ih_len tail.length
              (by simp [← hlen_eq]) tail 0 1 (encL_pair a0 s0 W0) rfl hclean_sub heq
        rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
        · exact Or.inl (halts_stepPlus hstep1 hhalt)
        · rw [Nat.zero_add] at hstep2
          have hpop :=
            pop_le_K (w_clean tail / 2) hn_le m1 R1 k1 1 (w_clean tail / 2) a0 s0 W0 hclean1
              (by omega) hlen1
          rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
          · rw [ite_eq_right (by decide)] at hbound_out
            right
            exact
              ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                hclean_out, by omega⟩
      · -- d0 = 2 (impossible since CleanBR (2 :: tail))
        have h2 := hclean0.2 2 tail rfl
        omega
      · -- d0 = d' + 3
        have hstep1 := step_br_add3_cons (encL_pair a0 s0 W0) d' tail
        have hd_mod : (d' + 3) % 3 = 0 ∨ (d' + 3) % 3 = 1 := hclean0.2 (d' + 3) tail rfl
        have hd'_mod : d' % 3 = 0 ∨ d' % 3 = 1 := by omega
        have hclean_sub : CleanBR (d' :: tail) := ⟨hclean0.1, by
          intro d1 t1 heq; injection heq with h1 _; subst h1; exact hd'_mod⟩
        have hw_eq : w_clean (d' :: tail) = w_clean ((d' + 1 + 1 + 1) :: tail) := by
          simp only [w_clean]
          have : (d' % 3 = 1) ↔ ((d' + 1 + 1 + 1) % 3 = 1) := by omega
          by_cases h1 : d' % 3 = 1
          · rw [ite_eq_left h1, ite_eq_left (this.mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (mt this.mpr h1)]
        have hK_sub : w_clean (d' :: tail) / 2 = K := by rw [hw_eq]; exact hK0
        have hbr := ih_d d' (by omega) 0 1 (encL_pair a0 s0 W0) hclean_sub hK_sub
        rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
        · exact Or.inl (halts_stepPlus hstep1 hhalt)
        · rw [Nat.zero_add] at hstep2
          have hpop := pop_le_K K (Nat.le_refl K) m1 R1 k1 1 K a0 s0 W0 hclean1 (by omega) hlen1
          rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
          · rw [ite_eq_right (by decide)] at hbound_out
            right
            exact
              ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                hclean_out, by omega⟩
    exact hhead d a s W hclean hK

private theorem stage1_coupled (K : ℕ) :
    (∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) ∧
    (∀ R a s W, CleanBR R → w_clean R / 2 = K →
      CleanBrout K a s W (brCfg (encL_pair a s W) R)) := by
  refine Nat.strong_induction_on K ?_
  intro K ih
  have ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) :=
    fun K' hlt => (ih K' hlt).1
  have ih_br : ∀ n < K, ∀ R a s W, CleanBR R → w_clean R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R) :=
    fun n hlt => (ih n hlt).2
  have hpop_K : ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) :=
    fun m R a s m_bound a_bot s_bot W hc hK hl =>
      pop_clean_at_K K ih_br ih_pop m_bound a s m R a_bot s_bot W hc hK hl
  have pop_le_K : ∀ K' ≤ K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → R.length + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) := by
    intro K' hle
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact ih_pop K' hlt
    · exact hpop_K
  exact ⟨hpop_K, fun R a s W hc hK => br_clean_at_K K ih_br pop_le_K R.length R a s W rfl hc hK⟩

-- ============================================================================
-- Stage 2: General `R : List ℕ` Induction (`CleanOut` and `br_general`)
-- ============================================================================

private def CleanOut (a s : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Halts cfg ∨
  ∃ m_out k_out R_out,
    (cfg [target_tm]⊢⁺ modeCfg m_out (encL_pair (a + k_out) s W) R_out) ∧
    CleanR m_out R_out

private theorem pop_any_clean (m : RetMode) (R : List ℕ) (hclean : CleanR m R)
    (a s a_bot s_bot : ℕ) (W : ListBlank (Fin 2)) :
    CleanOut a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) := by
  have hpop := (stage1_coupled ((R.length + b_val a) + (s + 1) / 3)).1
    m R a s (R.length + b_val a) a_bot s_bot W hclean rfl (by omega)
  rcases hpop with hhalt | ⟨m_out, k_out, R_out, hstep, hclean_out, _⟩
  · exact Or.inl hhalt
  · exact Or.inr ⟨m_out, k_out, R_out, hstep, hclean_out⟩

private theorem cleanOut_stepPlus {a s : ℕ} {W : ListBlank (Fin 2)} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : CleanOut a s W c₂) :
    CleanOut a s W c₁ := by
  rcases h₂ with hhalt | ⟨m_out, k_out, R_out, hstep, hclean⟩
  · exact Or.inl (halts_stepPlus h₁ hhalt)
  · exact Or.inr ⟨m_out, k_out, R_out, stepPlus_trans h₁ hstep, hclean⟩

private theorem cleanOut_pop {a s a_bot s_bot : ℕ} {W : ListBlank (Fin 2)} {cfg : Cfg (Fin 2) (Fin
  6)}
    (h : CleanOut a s (encL_pair a_bot s_bot W) cfg) :
    CleanOut a_bot s_bot W cfg := by
  rcases h with hhalt | ⟨m1, k1, R1, hstep1, hclean1⟩
  · exact Or.inl hhalt
  · exact cleanOut_stepPlus hstep1 (pop_any_clean m1 R1 hclean1 (a + k1) s a_bot s_bot W)

private theorem cleanOut_3q_plus_1 (R_tail : List ℕ)
    (hzero : ∀ a s W, CleanOut a s W (brCfg (encL_pair a s W) (0 :: R_tail))) :
    ∀ q a s W, CleanOut a s W (brCfg (encL_pair a s W) ((3 * q + 1) :: 0 :: R_tail)) := by
  intro q
  induction q with
  | zero =>
    intro a s W
    have hstep := step_br_one_cons (encL_pair a s W) (0 :: R_tail)
    exact cleanOut_stepPlus hstep (cleanOut_pop (hzero 0 1 (encL_pair a s W)))
  | succ q' ih =>
    intro a s W
    have hstep : ((brCfg (encL_pair a s W) ((3 * (q' + 1) + 1) :: 0 :: R_tail)) [target_tm]⊢⁺
        brCfg (encL_pair 0 1 (encL_pair a s W)) ((3 * q' + 1) :: 0 :: R_tail)) := by
      rw [show 3 * (q' + 1) + 1 = (3 * q' + 1) + 3 by omega]
      exact step_br_add3_cons (encL_pair a s W) (3 * q' + 1) (0 :: R_tail)
    exact cleanOut_stepPlus hstep (cleanOut_pop (ih 0 1 (encL_pair a s W)))

private theorem step_dl_zero_two_dirty (a s : ℕ) (W : ListBlank (Fin 2)) (q : ℕ) (R_tail : List ℕ) :
    ((modeCfg .DL (encL_pair 0 2 (encL_pair a s W)) ((3 * q) :: 0 :: R_tail)) [target_tm]⊢⁺
      brCfg (encL_pair 0 0 (encL_pair (a + 1) s W)) ((3 * q + 1) :: 0 :: R_tail)) := by
  dsimp only [modeCfg, brCfg]
  rw [encL_pair_zero_two, encL_pair_zero_zero, encL_pair_succ, encR_succ (3 * q)]
  execute 6

private theorem step_dl_zero_one_dirty (U : ListBlank (Fin 2)) (q : ℕ) (R_tail : List ℕ) :
    ((modeCfg .DL (encL_pair 0 1 U) ((3 * q) :: 0 :: R_tail)) [target_tm]⊢⁺
      modeCfg .DL U ((3 * (q + 1)) :: 0 :: R_tail)) := by
  dsimp only [modeCfg]
  rw [encL_pair_zero_one, show 3 * (q + 1) = 3 * q + 3 by omega,
      encR_succ (3 * q + 2), encR_succ (3 * q + 1), encR_succ (3 * q)]
  execute 3

private def GeneralBrout (R : List ℕ) (a s : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6))
  : Prop :=
  CleanOut a s W cfg ∨
  ∃ q R_tail,
    (cfg [target_tm]⊢⁺ modeCfg .DL (encL_pair a s W) ((3 * q) :: 0 :: R_tail)) ∧
    R_tail.length < R.length

private theorem br_general_aux (len : ℕ) :
    ∀ R : List ℕ, R.length = len →
      (∀ a s W, GeneralBrout R a s W (brCfg (encL_pair a s W) R)) ∧
      (∀ R_rest, R = 0 :: R_rest → ∀ a s W, CleanOut a s W (brCfg (encL_pair a s W) R)) := by
  refine Nat.strong_induction_on len ?_
  intro len ih_len R hlen_eq
  have hzero_From_ih : ∀ R_tail : List ℕ, R_tail.length + 1 < len →
      ∀ a s W, CleanOut a s W (brCfg (encL_pair a s W) (0 :: R_tail)) := by
    intro R_tail hlt a s W
    exact (ih_len (R_tail.length + 1) hlt (0 :: R_tail) rfl).2 R_tail rfl a s W
  rcases R with _ | ⟨d, tail⟩
  · -- R = []
    refine ⟨?_, by intro _ h; cases h⟩
    intro a s W
    left; right
    exact ⟨.C0L, 0, [], by simpa using step_br_nil (encL_pair a s W), allMod3_nil⟩
  · -- R = d :: tail
    have hzero_case : ∀ a0 s0 W0, CleanOut a0 s0 W0 (brCfg (encL_pair a0 s0 W0) (0 :: tail)) := by
      intro a0 s0 W0
      rcases tail with _ | ⟨_ | _ | d2, tail'⟩
      · -- R = [0]
        right
        exact
          ⟨.CL, 0, [2], by simpa using step_br_zero_nil (encL_pair a0 s0 W0),
            ⟨2, [], rfl, rfl, allMod3_nil⟩⟩
      · -- R = 0 :: 0 :: tail'
        have hstep1 := step_br_zero_zero_cons (encL_pair a0 s0 W0) tail'
        have hsub := (ih_len tail'.length
          (by simp [← hlen_eq]) tail' rfl).1 0 2 (encL_pair a0 s0 W0)
        rcases hsub with hclean_sub | ⟨q, R_tail, hstep2, hlt_tail⟩
        · exact cleanOut_stepPlus hstep1 (cleanOut_pop hclean_sub)
        · have hstep3 := step_dl_zero_two_dirty a0 s0 W0 q R_tail
          have hstep123 := stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
          have h3q := cleanOut_3q_plus_1 R_tail (hzero_From_ih R_tail (by simp [← hlen_eq]; omega))
            q 0 0 (encL_pair (a0 + 1) s0 W0)
          have hpop := cleanOut_pop (cleanOut_stepPlus hstep123 h3q)
          rcases hpop with hhalt | ⟨m_out, k_out, R_out, hstep_out, hclean_out⟩
          · exact Or.inl hhalt
          · right
            refine ⟨m_out, k_out + 1, R_out, ?_, hclean_out⟩
            rw [show a0 + (k_out + 1) = a0 + 1 + k_out by omega]
            exact hstep_out
      · -- R = 0 :: 1 :: tail'
        have hstep1 := step_br_zero_one_cons a0 s0 W0 tail'
        have hsub := hzero_From_ih tail' (by simp [← hlen_eq]) 0 0 (encL_pair (a0 + 1) s0 W0)
        have hpop := cleanOut_pop (cleanOut_stepPlus hstep1 hsub)
        rcases hpop with hhalt | ⟨m_out, k_out, R_out, hstep_out, hclean_out⟩
        · exact Or.inl hhalt
        · right
          refine ⟨m_out, k_out + 1, R_out, ?_, hclean_out⟩
          rw [show a0 + (k_out + 1) = a0 + 1 + k_out by omega]
          exact hstep_out
      · -- R = 0 :: (d2 + 2) :: tail'
        have hstep1 := step_br_zero_add2_cons (encL_pair a0 s0 W0) d2 tail'
        have hsub := (ih_len (tail'.length + 1)
          (by simp [← hlen_eq]) (d2 :: tail') rfl).1 0 2 (encL_pair a0 s0 W0)
        rcases hsub with hclean_sub | ⟨q, R_tail, hstep2, hlt_tail⟩
        · exact cleanOut_stepPlus hstep1 (cleanOut_pop hclean_sub)
        · have hstep3 := step_dl_zero_two_dirty a0 s0 W0 q R_tail
          have hstep123 := stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
          have h3q := cleanOut_3q_plus_1 R_tail (hzero_From_ih R_tail
            (by simp [← hlen_eq] at hlt_tail ⊢; omega))
            q 0 0 (encL_pair (a0 + 1) s0 W0)
          have hpop := cleanOut_pop (cleanOut_stepPlus hstep123 h3q)
          rcases hpop with hhalt | ⟨m_out, k_out, R_out, hstep_out, hclean_out⟩
          · exact Or.inl hhalt
          · right
            refine ⟨m_out, k_out + 1, R_out, ?_, hclean_out⟩
            rw [show a0 + (k_out + 1) = a0 + 1 + k_out by omega]
            exact hstep_out
    have hhead : ∀ d0 a0 s0 W0,
      GeneralBrout (d0 :: tail) a0 s0 W0 (brCfg (encL_pair a0 s0 W0) (d0 :: tail)) := by
      intro d0
      refine Nat.strong_induction_on d0 ?_
      intro d0 ih_d a0 s0 W0
      rcases d0 with _ | _ | _ | d'
      · -- d0 = 0
        exact Or.inl (hzero_case a0 s0 W0)
      · -- d0 = 1
        have hstep1 := step_br_one_cons (encL_pair a0 s0 W0) tail
        have hsub := (ih_len tail.length (by simp [← hlen_eq]) tail rfl).1 0 1 (encL_pair a0 s0 W0)
        rcases hsub with hclean_sub | ⟨q, R_tail, hstep2, hlt_tail⟩
        · exact Or.inl (cleanOut_stepPlus hstep1 (cleanOut_pop hclean_sub))
        · right
          refine ⟨q + 1, R_tail, ?_, by simp; omega⟩
          exact stepPlus_trans (stepPlus_trans hstep1 hstep2) (step_dl_zero_one_dirty (encL_pair a0
            s0 W0) q R_tail)
      · -- d0 = 2
        right
        exact ⟨0, tail, step_br_two_cons (encL_pair a0 s0 W0) tail, by simp⟩
      · -- d0 = d' + 3
        have hstep1 := step_br_add3_cons (encL_pair a0 s0 W0) d' tail
        have hsub := ih_d d' (by omega) 0 1 (encL_pair a0 s0 W0)
        rcases hsub with hclean_sub | ⟨q, R_tail, hstep2, hlt_tail⟩
        · exact Or.inl (cleanOut_stepPlus hstep1 (cleanOut_pop hclean_sub))
        · right
          refine ⟨q + 1, R_tail, ?_, by simpa using hlt_tail⟩
          exact stepPlus_trans (stepPlus_trans hstep1 hstep2) (step_dl_zero_one_dirty (encL_pair a0
            s0 W0) q R_tail)
    refine ⟨hhead d, ?_⟩
    intro R_rest heq a0 s0 W0
    injection heq with hd htail
    subst hd htail
    exact hzero_case a0 s0 W0

private theorem br_general (R : List ℕ) (a s : ℕ) (W : ListBlank (Fin 2)) :
    GeneralBrout R a s W (brCfg (encL_pair a s W) R) :=
  (br_general_aux R.length R rfl).1 a s W

-- ============================================================================
-- Top-Level Closure of `StackMode` (`ER, DL, CL, C0L`)
-- ============================================================================

private theorem generalBrout_closes (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2)
  (Fin 6)}
    (hstep : cfg [target_tm]⊢⁺ brCfg (encL_pair a (b % 2) (encRight L)) R) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases br_general R a (b % 2) (encRight L) with (hhalt | ⟨m_out, k_out, R_out, hstep2, _⟩) |
    ⟨q, R_tail, hstep2, _⟩
  · exact halts_or_stack_of_halts (halts_stepPlus hstep hhalt)
  · rw [← encLeft_eq_encL_pair (a + k_out) b L] at hstep2
    exact
      ⟨_, stepPlus_trans hstep hstep2, Or.inl (modeCfg_in_stack m_out ((a + k_out, b) :: L) R_out)⟩
  · rw [← encLeft_eq_encL_pair a b L] at hstep2
    exact
      ⟨_, stepPlus_trans hstep hstep2,
        Or.inl (modeCfg_in_stack .DL ((a, b) :: L) ((3 * q) :: 0 :: R_tail))⟩

private theorem mode_ER_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | d'', c⟩, R'⟩
  · refine ⟨cfg_DL (bumpHead L) [(0, 0)], ?_, Or.inl ⟨.DL, bumpHead L, [(0, 0)], rfl⟩⟩
    unfold cfg_ER cfg_DL
    rw [encRight_nil, ← encLeft_cons_one L, encRight_zero, encRight_nil]
    execute 2
  · refine generalBrout_closes (R'.map Prod.fst) 0 0 L ?_
    unfold cfg_ER brCfg
    rw [encRight_mod1 0 c R', encRight_zero, encRight_eq_encR R', encL_pair_zero_zero]
    execute 2
  · refine ⟨cfg_C0L ((0, 0) :: L) R', ?_, Or.inl ⟨.C0L, (0, 0) :: L, R', rfl⟩⟩
    unfold cfg_ER cfg_C0L
    rw [encRight_mod1 1 c R', encRight_succ 0 0 R', encRight_zero, encLeft_zero_sep0]
    execute 3
  · refine generalBrout_closes (d'' :: R'.map Prod.fst) 0 0 L ?_
    unfold cfg_ER brCfg
    rw [encRight_mod1 (d'' + 2) c R', encRight_succ (d'' + 1) 0 R', encRight_succ d'' 0 R',
        encRight_eq_encR ((d'', 0) :: R'), List.map_cons, encL_pair_zero_zero]
    execute 2

private theorem mode_DL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨cfg_ER [(0, 0)] R, ?_, Or.inl ⟨.ER, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DL cfg_ER
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
    execute 1
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_CL L' ((bumpR (bumpR (R.map Prod.fst))).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.CL, L', (bumpR (bumpR (R.map Prod.fst))).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_DL cfg_CL
      rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_eq_encR R, ← encR_eq_encRight,
        ← encR_cons_one, ← encR_cons_one]
      execute 2
    · refine ⟨cfg_DL L' ((bumpR (bumpR (bumpR (R.map Prod.fst)))).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.DL, L', (bumpR (bumpR (bumpR (R.map Prod.fst)))).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_DL
      rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_eq_encR R, ← encR_eq_encRight,
        ← encR_cons_one, ← encR_cons_one, ← encR_cons_one]
      execute 3
  · refine
      ⟨⟨some F,
        ⟨1, (1 : Fin 2) >> encLeft R,
          ((encRight L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a'))⟩⟩,
            ?_, Or.inr rfl⟩
    unfold cfg_DL
    rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']
    execute 1

private theorem close_from_one_bot (b a_bot s_bot : ℕ) (L'' : List (ℕ × ℕ)) (R_sub : List ℕ)
    {cfg : Cfg (Fin 2) (Fin 6)}
    (hstep1 : cfg [target_tm]⊢⁺ brCfg (encL_pair 0 (b % 2 + 2) (encRight ((a_bot,
      s_bot) :: L''))) R_sub) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rw [encLeft_eq_encL_pair a_bot s_bot L''] at hstep1
  rcases br_general R_sub 0 (b % 2 + 2) (encL_pair a_bot (s_bot % 2) (encRight L'')) with hclean |
    ⟨q, R_tail, hstep2, _⟩
  · rcases cleanOut_pop (cleanOut_stepPlus hstep1 hclean) with hhalt |
      ⟨m_out, k_out, R_out, hstep_out, _⟩
    · exact halts_or_stack_of_halts hhalt
    · rw [← encLeft_eq_encL_pair (a_bot + k_out) s_bot L''] at hstep_out
      exact ⟨_, hstep_out, Or.inl (modeCfg_in_stack m_out ((a_bot + k_out, s_bot) :: L'') R_out)⟩
  · have hstep12 := stepPlus_trans hstep1 hstep2
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0] at hstep12
      have hstep3 : ((modeCfg .DL (encL_pair 0 2 (encL_pair a_bot (s_bot % 2) (encRight L''))) ((3
        * q) :: 0 :: R_tail)) [target_tm]⊢⁺
          cfg_ER ((a_bot + 1,
            s_bot) :: L'') (((3 * q + 3) :: 0 :: R_tail).map (fun d => (d, 0)))) := by
        dsimp only [modeCfg, cfg_ER]
        rw [encL_pair_zero_two, ← encLeft_eq_encL_pair a_bot s_bot L'',
          encLeft_succ a_bot s_bot L'',
            ← encR_eq_encRight, encR_succ (3 * q + 2), encR_succ (3 * q + 1), encR_succ (3 * q)]
        execute 4
      exact ⟨_, stepPlus_trans hstep12 hstep3, Or.inl ⟨.ER, (a_bot + 1, s_bot) :: L'', _, rfl⟩⟩
    · rw [hb1] at hstep12
      have hstep3 : ((modeCfg .DL (encL_pair 0 3 (encL_pair a_bot (s_bot % 2) (encRight L''))) ((3
        * q) :: 0 :: R_tail)) [target_tm]⊢⁺
          cfg_ER ((0, 0) :: (a_bot,
            s_bot) :: L'') (((3 * q + 3) :: 0 :: R_tail).map (fun d => (d, 0)))) := by
        dsimp only [modeCfg, cfg_ER]
        rw [encL_pair_zero_three, ← encLeft_eq_encL_pair a_bot s_bot L'', encLeft_zero_sep0,
            ← encR_eq_encRight, encR_succ (3 * q + 2), encR_succ (3 * q + 1), encR_succ (3 * q)]
        execute 4
      exact
        ⟨_, stepPlus_trans hstep12 hstep3, Or.inl ⟨.ER, (0, 0) :: (a_bot, s_bot) :: L'', _, rfl⟩⟩

private theorem mode_CL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · -- L = []
    rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
    · refine generalBrout_closes [] 0 0 [(0, 0)] ?_
      unfold cfg_CL brCfg
      rw [encLeft_nil, encRight_nil, encL_pair_zero_zero, encLeft_zero_sep0, encLeft_nil, encR_nil]
      execute 4
    · refine ⟨cfg_C0L [(0, 0), (0, 0)] R', ?_, Or.inl ⟨.C0L, [(0, 0), (0, 0)], R', rfl⟩⟩
      unfold cfg_CL cfg_C0L
      rw [encLeft_nil, encRight_mod1 0 c R', encRight_zero, encLeft_zero_sep0, encLeft_zero_sep0,
        encLeft_nil]
      execute 5
    · refine generalBrout_closes (d' :: R'.map Prod.fst) 0 0 [(0, 0)] ?_
      unfold cfg_CL brCfg
      rw [encLeft_nil, encRight_mod1 (d' + 1) c R', encRight_succ d' 0 R',
          encRight_eq_encR ((d', 0) :: R'), List.map_cons, encL_pair_zero_zero, encLeft_zero_sep0,
            encLeft_nil]
      execute 4
  · -- L = (0, b) :: L'
    rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.C0L, L', (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_CL cfg_C0L
      rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_eq_encR R, ← encR_eq_encRight,
        ← encR_cons_one]
      execute 2
    · refine ⟨cfg_DL L' ((0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.DL, L', (0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_CL cfg_DL
      rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_eq_encR R,
        ← encR_eq_encRight, ← encR_cons_one]
      execute 3
  · -- L = (1, b) :: L'
    rcases L' with _ | ⟨⟨a_bot, s_bot⟩, L''⟩
    · -- L' = []
      refine ⟨cfg_ER [] ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.ER, [], (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_CL cfg_ER
      rw [encLeft_eq_encL_pair 1 b [], encL_pair_one_s, encLeft_nil, pow_zero_append_default,
          encRight_eq_encR R, ← encR_eq_encRight, ← encR_cons_one]
      execute 2
    · -- L' = (a_bot, s_bot) :: L''
      rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
      · refine close_from_one_bot b a_bot s_bot L'' [] ?_
        unfold cfg_CL brCfg
        rw [encLeft_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2, encRight_nil,
          encR_nil]
        execute 4
      · rcases mod2_cases b with hb0 | hb1
        · refine ⟨cfg_ER ((a_bot + 1, s_bot) :: L'') ((0, 0) :: (0, 0) :: R'), ?_,
            Or.inl ⟨.ER, (a_bot + 1, s_bot) :: L'', (0, 0) :: (0, 0) :: R', rfl⟩⟩
          unfold cfg_CL cfg_ER
          rw [encLeft_mod2 1 b _, hb0, encLeft_succ 0 0 _, encLeft_zero_sep0,
            encLeft_succ a_bot s_bot L'',
              encRight_mod1 0 c R', encRight_zero, encRight_zero, encRight_zero]
          execute 9
        · refine ⟨cfg_ER ((0, 0) :: (a_bot, s_bot) :: L'') ((0, 0) :: (0, 0) :: R'), ?_,
            Or.inl ⟨.ER, (0, 0) :: (a_bot, s_bot) :: L'', (0, 0) :: (0, 0) :: R', rfl⟩⟩
          unfold cfg_CL cfg_ER
          rw [encLeft_mod2 1 b _, hb1, encLeft_succ 0 1 _, encLeft_zero_sep1, encLeft_zero_sep0,
              encRight_mod1 0 c R', encRight_zero, encRight_zero, encRight_zero]
          execute 9
      · refine close_from_one_bot b a_bot s_bot L'' (d' :: R'.map Prod.fst) ?_
        unfold cfg_CL brCfg
        rw [encLeft_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2,
            encRight_mod1 (d' + 1) c R', encRight_succ d' 0 R', encRight_eq_encR ((d', 0) :: R'),
              List.map_cons]
        execute 4
  · -- L = (a' + 2, b) :: L'
    rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
    · refine generalBrout_closes [] 0 1 ((a', b) :: L') ?_
      unfold cfg_CL brCfg
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encL_pair_zero_one, encRight_nil,
        encR_nil]
      execute 4
    · refine
        ⟨cfg_C0L ((0, 1) :: (a', b) :: L') R', ?_, Or.inl ⟨.C0L, (0, 1) :: (a', b) :: L', R', rfl⟩⟩
      unfold cfg_CL cfg_C0L
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encLeft_zero_sep1,
          encRight_mod1 0 c R', encRight_zero]
      execute 5
    · refine generalBrout_closes (d' :: R'.map Prod.fst) 0 1 ((a', b) :: L') ?_
      unfold cfg_CL brCfg
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encL_pair_zero_one,
          encRight_mod1 (d' + 1) c R', encRight_succ d' 0 R', encRight_eq_encR ((d', 0) :: R'),
            List.map_cons]
      execute 4

private theorem mode_C0L_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · -- L = []
    refine generalBrout_closes (R.map Prod.fst) 0 0 [(0, 0)] ?_
    unfold cfg_C0L brCfg
    rw [encLeft_nil, encRight_eq_encR R, encL_pair_zero_zero, encLeft_zero_sep0, encLeft_nil]
    execute 4
  · -- L = (0, b) :: L'
    rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((0, 0) :: R), ?_, Or.inl ⟨.C0L, L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_C0L
      rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_zero]
      execute 2
    · refine ⟨cfg_DL L' ((0, 0) :: (0, 0) :: R), ?_, Or.inl ⟨.DL, L', (0, 0) :: (0, 0) :: R, rfl⟩⟩
      unfold cfg_C0L cfg_DL
      rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_zero]
      execute 3
  · -- L = (1, b) :: L'
    rcases L' with _ | ⟨⟨a_bot, s_bot⟩, L''⟩
    · -- L' = []
      refine ⟨cfg_ER [] ((0, 0) :: R), ?_, Or.inl ⟨.ER, [], (0, 0) :: R, rfl⟩⟩
      unfold cfg_C0L cfg_ER
      rw [encLeft_eq_encL_pair 1 b [], encL_pair_one_s, encLeft_nil, pow_zero_append_default,
        encRight_zero]
      execute 2
    · -- L' = (a_bot, s_bot) :: L''
      refine close_from_one_bot b a_bot s_bot L'' (R.map Prod.fst) ?_
      unfold cfg_C0L brCfg
      rw [encLeft_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2, encRight_eq_encR R]
      execute 4
  · -- L = (a' + 2, b) :: L'
    refine generalBrout_closes (R.map Prod.fst) 0 1 ((a', b) :: L') ?_
    unfold cfg_C0L brCfg
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encL_pair_zero_one, encRight_eq_encR R]
    execute 4

private theorem stack_system_closedMir (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystemMir cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | ER => exact mode_ER_closed L R
  | DL => exact mode_DL_closed L R
  | CL => exact mode_CL_closed L R
  | C0L => exact mode_C0L_closed L R

-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.C0L, [], [(1, 0), (0, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg, evalStackCfgMir]
  rw [init_nil]
  unfold cfg_C0L
  rw [encRight_nil, encLeft_succ 0 0 [(0, 0), (0, 0)], encLeft_zero_sep0 [(0, 0), (0, 0)],
      encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 [], encLeft_nil]
  execute 16

private theorem audit_encRight_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encRight ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encLeft ((d, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ, encLeft_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod1, encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encLeft_head d' b' R''] at h1; contradiction
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | ER => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DL => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CL => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | C0L => exact ⟨C, .id [0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have h1 : IsInStackSystemMir cfg := by
    rcases h with ⟨m, L, R, rfl⟩
    exact ⟨m, R, L, rfl⟩
  obtain ⟨cfg', hstep, h2 | hnone⟩ := stack_system_closedMir cfg h1
  · rcases h2 with ⟨m', R', L', rfl⟩
    exact ⟨_, hstep, Or.inl ⟨m', L', R', rfl⟩⟩
  · exact ⟨_, hstep, Or.inr hnone⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.ER, .DL, .CL, .C0L], by decide, fun m => by cases m <;> decide⟩
private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
          := by
  refine Or.inl ⟨.ER, .C0L, (1, 0), id, fun R => (0, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, evalStackCfgMir]
  unfold cfg_ER cfg_C0L
  rw [encRight_succ 0 0 (z :: L), encRight_zero (z :: L), encLeft_zero_sep0 R]
  execute 3

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD
