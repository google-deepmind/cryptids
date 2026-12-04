/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`

Formal `HasStackReduction` proof for `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`,
an asymmetric `(2, 1)`-separator pair-stack (`dSym = 1, sSym = 0`), paired in its E1
class with `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 4
private def B : Fin 6 := 5
private def C : Fin 6 := 1
private def D : Fin 6 := 2
private def E : Fin 6 := 0
private def F : Fin 6 := 3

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

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl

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
    encLeft ((a, b) :: L) = encL_pair a (b % 2) (encLeft L) := rfl

private theorem encRight_eq_encR (R : List (ℕ × ℕ)) :
    encRight R = encR (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    simp only [encRight_cons, Nat.mod_one, Nat.add_zero, List.map_cons, encR_cons, ih]

private theorem encR_eq_encRight (R : List ℕ) :
    encR R = encRight (R.map (fun d => (d, 0))) := by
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
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) :=
  encL_pair_succ a (b % 2) (encLeft L)

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (1 : Fin 2) >> ((encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encRight_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, 0) :: R) := by
  simp only [encRight_cons, Nat.mod_one]

private theorem encRight_zero (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ 1) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul, Nat.mod_one, Nat.add_zero]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encR_zero (R : List ℕ) :
    encR (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encR R := rfl

private theorem encR_one (R : List ℕ) :
    encR (1 :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encR R := rfl

private theorem encR_succ (d : ℕ) (R : List ℕ) :
    encR ((d + 1) :: R) = (1 : Fin 2) >> encR (d :: R) := by
  simp only [encR_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encR_cons_head_one (d : ℕ) (R : List ℕ) :
    encR (d :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
      ((([0] : List (Fin 2)) ^ 1) +> encR R)) := by
  simp only [encR_cons, Nat.one_mul]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def bumpR : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R

private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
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
-- Canonical Stack Modes (`ER, DL, C0L`) and Internal Modes
-- ============================================================================

private def cfg_ER (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{E}}> (encRight R)

private def cfg_DL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private def cfg_C0L (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} ((0 : Fin 2) >> encRight R)

private inductive StackMode
  | ER
  | DL
  | C0L
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .ER, L, R => cfg_ER L R
  | .DL, L, R => cfg_DL L R
  | .C0L, L, R => cfg_C0L L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private inductive RetMode
  | DL
  | C0L
  deriving DecidableEq

private def modeCfg : RetMode → ListBlank (Fin 2) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .DL, U, R => U <{{D}} (encR R)
  | .C0L, U, R => U <{{C}} ((0 : Fin 2) >> encR R)

private def brCfg (U : ListBlank (Fin 2)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  U {{B}}> (encR R)

private theorem modeCfg_in_stack (m : RetMode) (L : List (ℕ × ℕ)) (R : List ℕ) :
    IsInStackSystem (modeCfg m (encLeft L) R) := by
  cases m with
  | DL =>
    exact
      ⟨.DL, L, R.map (fun d => (d, 0)), by simp [evalStackCfg, cfg_DL, modeCfg, ← encR_eq_encRight]⟩
  | C0L =>
    exact
      ⟨.C0L, L, R.map (fun d => (d, 0)),
        by simp [evalStackCfg, cfg_C0L, modeCfg, ← encR_eq_encRight]⟩

private def Halts (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone

private theorem halts_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : Halts
  c₂) :
    Halts c₁ := by
  rcases h₂ with ⟨cfg', hstep, hnone⟩
  exact ⟨cfg', stepPlus_trans h₁ hstep, hnone⟩

private theorem halts_or_stack_of_halts {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hs, hn⟩
  exact ⟨cfg', hs, Or.inr hn⟩

-- ============================================================================
-- Binary Predicates, Zero-Count Weight (`count0`), and Elementary Step Lemmas
-- ============================================================================

private def c_mode : RetMode → ℕ
  | .DL => 2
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

private def AllBin (R : List ℕ) : Prop :=
  ∀ x ∈ R, x ≤ 1

private theorem allBin_nil : AllBin [] := by
  intro x hx; cases hx

private theorem allBin_cons {d : ℕ} {R : List ℕ} (hd : d ≤ 1) (hR : AllBin R) :
    AllBin (d :: R) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hd
  · exact hR x hx'

private theorem allBin_tail {d : ℕ} {R : List ℕ} (h : AllBin (d :: R)) : AllBin R := by
  intro x hx; exact h x (List.mem_cons_of_mem d hx)

private theorem allBin_head {d : ℕ} {R : List ℕ} (h : AllBin (d :: R)) : d ≤ 1 :=
  h d (List.Mem.head _)

private def CleanR : RetMode → List ℕ → Prop
  | .DL, R => ∃ tail, R = 0 :: tail ∧ AllBin tail
  | .C0L, R => AllBin R

private def CleanBR (R : List ℕ) : Prop :=
  AllBin R

private def count0 : List ℕ → ℕ
  | [] => 0
  | 0 :: tail => 1 + count0 tail
  | (_ + 1) :: tail => count0 tail

@[simp] private theorem count0_nil : count0 [] = 0 := rfl
@[simp] private theorem count0_zero_cons (tail : List ℕ) : count0 (0 :: tail) = 1 + count0 tail :=
  rfl
@[simp] private theorem count0_succ_cons (d : ℕ) (tail : List ℕ) : count0 ((d + 1) :: tail) =
  count0 tail := rfl

private theorem step_pop_0_0 (m : RetMode) (W : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    ∃ R_out,
      ((modeCfg m (encL_pair 0 0 W) R) [target_tm]⊢⁺ modeCfg .C0L W R_out) ∧
      CleanR .C0L R_out ∧
      count0 R_out + c_mode m = count0 R + 1 + c_mode .C0L := by
  cases m with
  | DL =>
    rcases hclean with ⟨tail, rfl, htail⟩
    refine ⟨1 :: tail, ?_, allBin_cons (by decide) htail, by simp [c_mode]; omega⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_one, encR_zero]
    execute 2
  | C0L =>
    refine ⟨0 :: R, ?_, allBin_cons (by decide) hclean, by simp [c_mode]; omega⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_zero]
    execute 2

private theorem step_pop_0_1 (m : RetMode) (W : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    ∃ R_out,
      ((modeCfg m (encL_pair 0 1 W) R) [target_tm]⊢⁺ modeCfg .DL W R_out) ∧
      CleanR .DL R_out ∧
      count0 R_out + c_mode m = count0 R + c_mode .DL := by
  cases m with
  | DL =>
    rcases hclean with ⟨tail, rfl, htail⟩
    refine ⟨0 :: 1 :: tail, ?_, ⟨1 :: tail, rfl, allBin_cons (by decide) htail⟩, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_zero (1 :: tail), encR_one tail, encR_zero tail]
    execute 3
  | C0L =>
    refine ⟨0 :: 0 :: R, ?_, ⟨0 :: R, rfl, allBin_cons (by decide) hclean⟩, by simp [c_mode]; omega⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_zero, encR_zero]
    execute 3

private theorem step_four_left (m : RetMode) (V : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR
  m R) :
    ∃ R_next,
      ((modeCfg m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R) [target_tm]⊢⁺
        brCfg (encL_pair 0 0 ((1 : Fin 2) >> V)) R_next) ∧
      CleanBR R_next ∧
      count0 R_next + c_mode m = count0 R + 1 := by
  cases m with
  | DL =>
    rcases hclean with ⟨tail, rfl, htail⟩
    refine ⟨1 :: tail, ?_, allBin_cons (by decide) htail, by simp [c_mode]; omega⟩
    dsimp only [modeCfg, brCfg]
    rw [encL_pair_zero_zero, encR_one tail, encR_zero tail]
    execute 6
  | C0L =>
    refine ⟨0 :: R, ?_, allBin_cons (by decide) hclean, by simp [c_mode]; omega⟩
    dsimp only [modeCfg, brCfg]
    rw [encL_pair_zero_zero, encR_zero]
    execute 6

private theorem step_two_ones (m : RetMode) (V : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    Halts (modeCfg m ((1 : Fin 2) >> (1 : Fin 2) >> V) R) ∨
    ∃ R_next,
      ((modeCfg m ((1 : Fin 2) >> (1 : Fin 2) >> V) R) [target_tm]⊢⁺
        brCfg ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R_next) ∧
      CleanBR R_next ∧
      count0 R_next + c_mode m ≤ count0 R := by
  cases m with
  | DL =>
    left
    refine ⟨⟨some F, ⟨1, V, (1 : Fin 2) >> encR R⟩⟩, ?_, rfl⟩
    dsimp only [modeCfg]
    execute 1
  | C0L =>
    right
    refine ⟨R, ?_, hclean, by simp [c_mode]⟩
    dsimp only [modeCfg, brCfg]
    execute 4

-- Step lemmas for `brCfg`
private theorem step_br_nil (U : ListBlank (Fin 2)) :
    ((brCfg U []) [target_tm]⊢⁺ modeCfg .C0L U []) := by
  dsimp only [brCfg, modeCfg]; execute 1

private theorem step_br_zero_nil (U : ListBlank (Fin 2)) :
    ((brCfg U [0]) [target_tm]⊢⁺ modeCfg .C0L U [1]) := by
  dsimp only [brCfg, modeCfg]
  rw [encR_zero, encR_one, encR_nil]
  execute 5

private theorem step_br_one_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((brCfg U (1 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) tail) := by
  dsimp only [brCfg]
  rw [encR_one, encL_pair_zero_one]
  execute 3

private theorem step_br_add2_cons (U : ListBlank (Fin 2)) (d : ℕ) (tail : List ℕ) :
    ((brCfg U ((d + 2) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 0 U) (d :: tail)) := by
  dsimp only [brCfg]
  rw [encR_succ (d + 1), encR_succ d, encR_cons_head_one d tail, encL_pair_zero_zero]
  execute 4

private theorem step_br_zero_zero_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((brCfg U (0 :: 0 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 2 U) tail) := by
  dsimp only [brCfg]
  rw [encR_zero, encR_zero, encL_pair_zero_two]
  execute 6

private theorem step_br_zero_succ_cons (U : ListBlank (Fin 2)) (d2 : ℕ) (tail : List ℕ) :
    ((brCfg U (0 :: (d2 + 1) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) (d2 :: tail)) := by
  dsimp only [brCfg]
  rw [encR_zero ((d2 + 1) :: tail), encR_succ d2, encR_cons_head_one d2 tail, encL_pair_zero_one]
  execute 7

-- ============================================================================
-- Stage 1: Coupled Induction for `CleanBrout` and `PopOut`
-- ============================================================================

private def CleanBrout (n a s : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Halts cfg ∨
  ∃ m_out k_out R_out,
    (cfg [target_tm]⊢⁺ modeCfg m_out (encL_pair (a + k_out) s W) R_out) ∧
    CleanR m_out R_out ∧
    count0 R_out + b_val k_out ≤ 2 * n + c_mode m_out

private def PopOut (m_bound s a_bot s_bot : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6))
  : Prop :=
  Halts cfg ∨
  ∃ m_out k_out R_out,
    (cfg [target_tm]⊢⁺ modeCfg m_out (encL_pair (a_bot + k_out) s_bot W) R_out) ∧
    CleanR m_out R_out ∧
    (if s = 0 then
       (k_out = 0 ∧ count0 R_out ≤ 2 * m_bound + 1 + c_mode m_out) ∨
       count0 R_out + b_val k_out ≤ 2 * m_bound + c_mode m_out
     else
       count0 R_out + b_val k_out ≤ 2 * (m_bound + (s + 1) / 3) + c_mode m_out)

private theorem pop_clean_zero_at_K (K : ℕ)
    (ih_br : ∀ n < K, ∀ R a s W, CleanBR R → count0 R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R))
    (ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ s m R m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → count0 R ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair 0 s (encL_pair a_bot s_bot W)) R) := by
  intro s
  refine Nat.strong_induction_on s ?_
  intro s ih_s m R m_bound a_bot s_bot W hclean hK hlen
  rcases s with _ | _ | _ | s'
  · -- s = 0
    obtain ⟨R_out, hstep, hclean_out, hlen_out⟩ :=
      step_pop_0_0 m (encL_pair a_bot s_bot W) R hclean
    right
    refine ⟨.C0L, 0, R_out, ?_, hclean_out, ?_⟩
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
    have hn_lt : count0 R_next / 2 < K := by omega
    have hbr :=
      ih_br (count0 R_next / 2) hn_lt R_next 0 0 (encL_pair (a_bot + 1) s_bot W) hclean_next rfl
    rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
    · exact Or.inl (halts_stepPlus hstep1 hhalt)
    · rw [Nat.zero_add] at hstep2
      have hK1 : m_bound < K := by omega
      have hlen1' : count0 R1 + b_val k1 ≤ 2 * m_bound + c_mode m1 := by omega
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
    have hn_lt : count0 R_next / 2 < K := by omega
    have hbr :=
      ih_br (count0 R_next / 2) hn_lt R_next 0 0 (encL_pair 0 s' (encL_pair a_bot s_bot W))
        hclean_next rfl
    rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
    · exact Or.inl (halts_stepPlus hstep1 hhalt)
    · rw [Nat.zero_add] at hstep2
      have hK1 : m_bound < K := by omega
      have hlen1' : count0 R1 + b_val k1 ≤ 2 * m_bound + c_mode m1 := by omega
      have hpop1 := ih_pop m_bound hK1 m1 R1 k1 0 m_bound 0 s' (encL_pair a_bot s_bot W) hclean1
        (by omega) hlen1'
      rcases hpop1 with hhalt2 | ⟨m2, k2, R2, hstep3, hclean2, hbound2⟩
      · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
      · rw [Nat.zero_add] at hstep3
        rw [ite_eq_left rfl] at hbound2
        have hstep123 := stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
        rcases hbound2 with ⟨rfl, hlen2⟩ | hlen2
        · -- k2 = 0, count0 R2 ≤ 2 * m_bound + 1 + c_mode m2
          rcases s' with _ | s''
          · -- s' = 0
            obtain ⟨R_out, hstep4, hclean_out, hlen_out⟩ :=
              step_pop_0_0 m2 (encL_pair a_bot s_bot W) R2 hclean2
            right
            refine ⟨.C0L, 0, R_out, ?_, hclean_out, ?_⟩
            · simpa using stepPlus_trans hstep123 hstep4
            · rw [ite_eq_right (by decide)]
              simp only [b_val_zero]
              omega
          · -- s' = s'' + 1 ≥ 1
            have hs_lt : s'' + 1 < s'' + 1 + 3 := by omega
            have hK_eq : (m_bound + 1) + (s'' + 1 + 1) / 3 = K := by omega
            have hlen2' : count0 R2 ≤ 2 * (m_bound + 1) + c_mode m2 := by omega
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
        · -- count0 R2 + b_val k2 ≤ 2 * m_bound + c_mode m2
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
    (ih_br : ∀ n < K, ∀ R a s W, CleanBR R → count0 R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R))
    (ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ m_bound a s m R a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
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
      have hn_lt : count0 R_next / 2 < K := by omega
      have hbr :=
        ih_br (count0 R_next / 2) hn_lt R_next 0 (s + 2) (encL_pair a_bot s_bot W) hclean_next rfl
      rcases hbr with hhalt2 | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt2)
      · rw [Nat.zero_add] at hstep2
        have hlen1' : count0 R1 + b_val k1 ≤ 2 * (m_bound - 1) + c_mode m1 := by omega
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
    change count0 R + b_val (a' + 2) ≤ 2 * m_bound + c_mode m at hlen
    have hb_ge3 := b_val_ge_three a'
    have hstep := step_two_ones m (encL_pair a' s (encL_pair a_bot s_bot W)) R hclean
    rw [← encL_pair_succ a' s, ← encL_pair_succ (a' + 1) s, ← encL_pair_zero_one] at hstep
    rcases hstep with hhalt | ⟨R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt
    · have hm_ge2 : m_bound ≥ 2 := by omega
      have hn_lt : count0 R_next / 2 < K := by omega
      have hbr :=
        ih_br (count0 R_next / 2) hn_lt R_next 0 1 (encL_pair a' s (encL_pair a_bot s_bot W))
          hclean_next rfl
      rcases hbr with hhalt2 | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt2)
      · rw [Nat.zero_add] at hstep2
        have hpop1 :=
          ih_pop (count0 R_next / 2) hn_lt m1 R1 k1 1 (count0 R_next / 2) a' s (encL_pair a_bot
            s_bot W) hclean1 (by omega) hlen1
        rcases hpop1 with hhalt3 | ⟨m2, k2, R2, hstep3, hclean2, hbound2⟩
        · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt3)
        · rw [ite_eq_right (by decide)] at hbound2
          have hbound2' : count0 R2 + b_val k2 ≤ 2 * (count0 R_next / 2) + c_mode m2 := by
            simpa using hbound2
          have hstep123 := stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3
          have hK2 : (m_bound - 1) + (s + 1) / 3 < K := by omega
          have hb_add := b_val_add_ge_two a' k2
          have hlen2' : count0 R2 + b_val (a' + k2) ≤ 2 * (m_bound - 1) + c_mode m2 := by omega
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
    (ih_br : ∀ n < K, ∀ R a s W, CleanBR R → count0 R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R))
    (pop_le_K : ∀ K' ≤ K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ len R a s W, R.length = len → CleanBR R → count0 R / 2 = K →
      CleanBrout K a s W (brCfg (encL_pair a s W) R) := by
  intro len
  refine Nat.strong_induction_on len ?_
  intro len ih_len R a s W hlen_eq hclean hK
  rcases R with _ | ⟨_ | _ | d', tail⟩
  · -- R = []
    have hK0 : K = 0 := by simp [count0] at hK; omega
    subst hK0
    right
    refine ⟨.C0L, 0, [], ?_, allBin_nil, by simp [b_val_zero, c_mode]⟩
    simpa using step_br_nil (encL_pair a s W)
  · -- R = 0 :: tail
    rcases tail with _ | ⟨_ | _ | d2, tail'⟩
    · -- R = [0]
      have hK0 : K = 0 := by simp [count0] at hK; omega
      subst hK0
      right
      refine ⟨.C0L, 0, [1], ?_, allBin_cons (by decide) allBin_nil, by simp [b_val_zero, c_mode]⟩
      simpa using step_br_zero_nil (encL_pair a s W)
    · -- R = 0 :: 0 :: tail'
      have hstep1 := step_br_zero_zero_cons (encL_pair a s W) tail'
      have hclean_sub : CleanBR tail' := allBin_tail (allBin_tail hclean)
      simp only [count0_zero_cons] at hK
      have hn_lt : count0 tail' / 2 < K := by omega
      have hbr := ih_br (count0 tail' / 2) hn_lt tail' 0 2 (encL_pair a s W) hclean_sub rfl
      rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt)
      · rw [Nat.zero_add] at hstep2
        have hK_pop : (count0 tail' / 2) + 1 ≤ K := by omega
        have hpop :=
          pop_le_K ((count0 tail' / 2) + 1) hK_pop m1 R1 k1 2 (count0 tail' / 2) a s W hclean1 rfl
            hlen1
        rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
        · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
        · rw [ite_eq_right (by decide)] at hbound_out
          have hbound_out' : count0 R_out + b_val k_out ≤ 2 * (count0 tail' / 2 + 1) + c_mode m_out
            := by simpa using hbound_out
          right
          exact
            ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3, hclean_out,
              by omega⟩
    · -- R = 0 :: 1 :: tail'
      have hstep1 := step_br_zero_succ_cons (encL_pair a s W) 0 tail'
      have hclean_sub : CleanBR (0 :: tail') := allBin_cons
        (by decide) (allBin_tail (allBin_tail hclean))
      have hK_sub : count0 (0 :: tail') / 2 = K := by simpa [count0] using hK
      have hbr := ih_len (tail'.length + 1)
        (by simp [← hlen_eq]) (0 :: tail') 0 1 (encL_pair a s W) rfl hclean_sub hK_sub
      rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt)
      · rw [Nat.zero_add] at hstep2
        have hpop := pop_le_K K (Nat.le_refl K) m1 R1 k1 1 K a s W hclean1 (by omega) hlen1
        rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
        · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
        · rw [ite_eq_right (by decide)] at hbound_out
          right
          exact
            ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3, hclean_out,
              by omega⟩
    · -- R = 0 :: (d2 + 2) :: tail' (impossible by AllBin)
      have hbad := allBin_head (allBin_tail hclean)
      omega
  · -- R = 1 :: tail
    have hstep1 := step_br_one_cons (encL_pair a s W) tail
    have hclean_sub : CleanBR tail := allBin_tail hclean
    have hK_sub : count0 tail / 2 = K := by simpa [count0] using hK
    have hbr := ih_len tail.length
      (by simp [← hlen_eq]) tail 0 1 (encL_pair a s W) rfl hclean_sub hK_sub
    rcases hbr with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
    · exact Or.inl (halts_stepPlus hstep1 hhalt)
    · rw [Nat.zero_add] at hstep2
      have hpop := pop_le_K K (Nat.le_refl K) m1 R1 k1 1 K a s W hclean1 (by omega) hlen1
      rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
      · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
      · rw [ite_eq_right (by decide)] at hbound_out
        right
        exact
          ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3, hclean_out,
            by omega⟩
  · -- R = (d' + 2) :: tail (impossible by AllBin)
    have hbad := allBin_head hclean
    omega

private theorem stage1_coupled (K : ℕ) :
    (∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) ∧
    (∀ R a s W, CleanBR R → count0 R / 2 = K →
      CleanBrout K a s W (brCfg (encL_pair a s W) R)) := by
  refine Nat.strong_induction_on K ?_
  intro K ih
  have ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) :=
    fun K' hlt => (ih K' hlt).1
  have ih_br : ∀ n < K, ∀ R a s W, CleanBR R → count0 R / 2 = n →
      CleanBrout n a s W (brCfg (encL_pair a s W) R) :=
    fun n hlt => (ih n hlt).2
  have hpop_K : ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) :=
    fun m R a s m_bound a_bot s_bot W hc hK hl =>
      pop_clean_at_K K ih_br ih_pop m_bound a s m R a_bot s_bot W hc hK hl
  have pop_le_K : ∀ K' ≤ K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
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
  have hpop := (stage1_coupled ((count0 R + b_val a) + (s + 1) / 3)).1
    m R a s (count0 R + b_val a) a_bot s_bot W hclean rfl (by omega)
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

private theorem br_general_aux (len : ℕ) :
    ∀ R : List ℕ, R.length = len →
      ∀ a s W, CleanOut a s W (brCfg (encL_pair a s W) R) := by
  refine Nat.strong_induction_on len ?_
  intro len ih_len R hlen_eq
  rcases R with _ | ⟨d, tail⟩
  · -- R = []
    intro a s W
    right
    exact ⟨.C0L, 0, [], by simpa using step_br_nil (encL_pair a s W), allBin_nil⟩
  · -- R = d :: tail
    intro a s W
    have hhead : ∀ d0 a0 s0 W0, CleanOut a0 s0 W0 (brCfg (encL_pair a0 s0 W0) (d0 :: tail)) := by
      intro d0
      refine Nat.strong_induction_on d0 ?_
      intro d0 ih_d a0 s0 W0
      rcases d0 with _ | _ | d'
      · -- d0 = 0
        rcases tail with _ | ⟨_ | d2, tail'⟩
        · -- R = [0]
          right
          exact ⟨.C0L, 0, [1], by simpa using step_br_zero_nil (encL_pair a0 s0 W0), allBin_cons
            (by decide) allBin_nil⟩
        · -- R = 0 :: 0 :: tail'
          have hstep1 := step_br_zero_zero_cons (encL_pair a0 s0 W0) tail'
          have hsub := ih_len tail'.length (by simp [← hlen_eq]) tail' rfl 0 2 (encL_pair a0 s0 W0)
          exact cleanOut_stepPlus hstep1 (cleanOut_pop hsub)
        · -- R = 0 :: (d2 + 1) :: tail'
          have hstep1 := step_br_zero_succ_cons (encL_pair a0 s0 W0) d2 tail'
          have hsub := ih_len (tail'.length + 1)
            (by simp [← hlen_eq]) (d2 :: tail') rfl 0 1 (encL_pair a0 s0 W0)
          exact cleanOut_stepPlus hstep1 (cleanOut_pop hsub)
      · -- d0 = 1
        have hstep1 := step_br_one_cons (encL_pair a0 s0 W0) tail
        have hsub := ih_len tail.length (by simp [← hlen_eq]) tail rfl 0 1 (encL_pair a0 s0 W0)
        exact cleanOut_stepPlus hstep1 (cleanOut_pop hsub)
      · -- d0 = d' + 2
        have hstep1 := step_br_add2_cons (encL_pair a0 s0 W0) d' tail
        have hsub := ih_d d' (by omega) 0 0 (encL_pair a0 s0 W0)
        exact cleanOut_stepPlus hstep1 (cleanOut_pop hsub)
    exact hhead d a s W

private theorem br_general (R : List ℕ) (a s : ℕ) (W : ListBlank (Fin 2)) :
    CleanOut a s W (brCfg (encL_pair a s W) R) :=
  br_general_aux R.length R rfl a s W

-- ============================================================================
-- Top-Level Closure of `StackMode` (`ER, DL, C0L`)
-- ============================================================================

private theorem cleanOut_closes (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin
  6)}
    (hstep : cfg [target_tm]⊢⁺ brCfg (encL_pair a (b % 2) (encLeft L)) R) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases br_general R a (b % 2) (encLeft L) with hhalt | ⟨m_out, k_out, R_out, hstep2, _⟩
  · exact halts_or_stack_of_halts (halts_stepPlus hstep hhalt)
  · rw [← encLeft_eq_encL_pair (a + k_out) b L] at hstep2
    exact
      ⟨_, stepPlus_trans hstep hstep2, Or.inl (modeCfg_in_stack m_out ((a + k_out, b) :: L) R_out)⟩

private theorem bumpHead_nonempty (L : List (ℕ × ℕ)) :
    ∃ a b L', bumpHead L = (a, b) :: L' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨0, 0, [], rfl⟩
  · exact ⟨a + 1, b, L', rfl⟩

private theorem mode_ER_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
  · refine ⟨cfg_DL (bumpHead L) [(0, 0)], ?_, Or.inl ⟨.DL, bumpHead L, [(0, 0)], rfl⟩⟩
    unfold cfg_ER cfg_DL
    rw [encRight_nil, ← encLeft_cons_one L, encRight_zero, encRight_nil]
    execute 2
  · refine cleanOut_closes (R'.map Prod.fst) 0 0 L ?_
    unfold cfg_ER brCfg
    rw [encRight_mod1 0 c R', encRight_zero, encRight_eq_encR R', encL_pair_zero_zero]
    execute 2
  · obtain ⟨a1, b1, L1, hbump⟩ := bumpHead_nonempty L
    refine cleanOut_closes (d' :: R'.map Prod.fst) a1 b1 L1 ?_
    rw [← encLeft_eq_encL_pair a1 b1 L1, ← hbump, ← encLeft_cons_one L]
    unfold cfg_ER brCfg
    rw [encRight_mod1 (d' + 1) c R', encRight_succ d' 0 R',
        encRight_eq_encR ((d', 0) :: R'), List.map_cons, encR_cons_head_one d' (R'.map Prod.fst)]
    execute 3

private theorem mode_DL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨cfg_ER [(0, 0)] R, ?_, Or.inl ⟨.ER, [(0, 0)], R, rfl⟩⟩
    unfold cfg_DL cfg_ER
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
    execute 1
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.C0L, L', (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_DL cfg_C0L
      rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_eq_encR R, ← encR_eq_encRight,
        ← encR_cons_one]
      execute 2
    · refine ⟨cfg_DL L' ((0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.DL, L', (0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
      unfold cfg_DL
      rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_eq_encR R,
        ← encR_eq_encRight, ← encR_cons_one]
      execute 3
  · refine
      ⟨⟨some F,
        ⟨1, ((encLeft L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a')),
          (1 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_DL
    rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']
    execute 1

private theorem mode_C0L_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · -- L = []
    refine cleanOut_closes (R.map Prod.fst) 0 0 [(0, 0)] ?_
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
      have hstep1 : ((cfg_C0L ((1, b) :: (a_bot, s_bot) :: L'') R) [target_tm]⊢⁺
          brCfg (encL_pair 0 (b % 2 + 2) (encL_pair a_bot (s_bot % 2) (encLeft L''))) (R.map
            Prod.fst)) := by
        unfold cfg_C0L brCfg
        rw [encLeft_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2,
            ← encLeft_eq_encL_pair a_bot s_bot L'', encRight_eq_encR R]
        execute 4
      have hclean :=
        cleanOut_pop (cleanOut_stepPlus hstep1 (br_general (R.map Prod.fst) 0 (b % 2 + 2)
          (encL_pair a_bot (s_bot % 2) (encLeft L''))))
      rcases hclean with hhalt | ⟨m_out, k_out, R_out, hstep_out, _⟩
      · exact halts_or_stack_of_halts hhalt
      · rw [← encLeft_eq_encL_pair (a_bot + k_out) s_bot L''] at hstep_out
        exact ⟨_, hstep_out, Or.inl (modeCfg_in_stack m_out ((a_bot + k_out, s_bot) :: L'') R_out)⟩
  · -- L = (a' + 2, b) :: L'
    refine cleanOut_closes (R.map Prod.fst) 0 1 ((a', b) :: L') ?_
    unfold cfg_C0L brCfg
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encL_pair_zero_one, encRight_eq_encR R]
    execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | ER => exact mode_ER_closed L R
  | DL => exact mode_DL_closed L R
  | C0L => exact mode_C0L_closed L R

-- ============================================================================
-- Audit Obligations for `HasStackReduction`
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.ER, [(0, 0)], [(0, 0), (1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_ER
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_zero, encRight_succ 0 0 [],
    encRight_zero, encRight_nil, zero_cons_default]
  execute 6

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
  refine Or.inl ⟨.C0L, .C0L, (0, 0), id, fun R => (0, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, id]
  unfold cfg_C0L
  rw [encLeft_zero_sep0, encRight_zero]
  execute 2

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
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
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ, encLeft_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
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
    · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | ER => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | DL => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | C0L => exact ⟨C, .id [], .id [0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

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
  ⟨1, 1, 1, 2, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.ER, .DL, .C0L], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Wave 15: Multi-Step Contractions, Non-Halting Mode Closures, and ValidStack598 Shield
-- ============================================================================

private theorem c0l_pop_zero_zero_step (L R : List (ℕ × ℕ)) :
    (cfg_C0L ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0L L ((0, 0) :: R) := by
  unfold cfg_C0L
  rw [encLeft_zero_sep0, encRight_zero]
  execute 2

private theorem c0l_pop_zero_zero_steps (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_C0L (List.replicate k (0, 0) ++ L) R) [target_tm]⊢*
      cfg_C0L L (List.replicate k (0, 0) ++ R) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have s1 := stepPlus_stepStar (c0l_pop_zero_zero_step (List.replicate k (0, 0) ++ L) R)
    have s2 := ih ((0, 0) :: R)
    have hrep : List.replicate (k + 1) (0, 0) ++ R =
        List.replicate k (0, 0) ++ ((0, 0) :: R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [List.replicate_succ, List.cons_append] at hrep
    rw [← hrep] at s2
    exact stepStar_trans s1 s2

private theorem br_drain_one_steps (k : ℕ) (U : ListBlank (Fin 2)) (tail : List ℕ) :
    (brCfg U (List.replicate k 1 ++ tail)) [target_tm]⊢*
      brCfg ((encL_pair 0 1)^[k] U) tail := by
  induction k generalizing U with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (step_br_one_cons U (List.replicate k 1 ++ tail)))
      (ih (encL_pair 0 1 U))

private theorem br_drain_add2_steps (k d : ℕ) (U : ListBlank (Fin 2)) (tail : List ℕ) :
    (brCfg U ((2 * k + d) :: tail)) [target_tm]⊢*
      brCfg ((encL_pair 0 0)^[k] U) (d :: tail) := by
  induction k generalizing U with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + d = (2 * k + d) + 2 := by omega
    rw [h1, Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (step_br_add2_cons U (2 * k + d) tail))
      (ih (encL_pair 0 0 U))

private theorem mode_ER_nil_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_DL (bumpHead L) [(0, 0)], ?_, ⟨.DL, bumpHead L, [(0, 0)], rfl⟩⟩
  unfold cfg_ER cfg_DL
  rw [encRight_nil, ← encLeft_cons_one L, encRight_zero, encRight_nil]
  execute 2

private theorem mode_DL_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_ER [(0, 0)] R, ?_, ⟨.ER, [(0, 0)], R, rfl⟩⟩
  unfold cfg_DL cfg_ER
  rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
  execute 1

private theorem mode_DL_head_zero_nonhalting (b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases mod2_cases b with hb0 | hb1
  · refine ⟨cfg_C0L L' ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
      ⟨.C0L, L', (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
    unfold cfg_DL cfg_C0L
    rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_eq_encR R,
      ← encR_eq_encRight, ← encR_cons_one]
    execute 2
  · refine ⟨cfg_DL L' ((0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
      ⟨.DL, L', (0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl⟩⟩
    unfold cfg_DL
    rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_eq_encR R,
      ← encR_eq_encRight, ← encR_cons_one]
    execute 3

private theorem mode_C0L_head_zero_nonhalting (b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0L ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases mod2_cases b with hb0 | hb1
  · refine ⟨cfg_C0L L' ((0, 0) :: R), ?_, ⟨.C0L, L', (0, 0) :: R, rfl⟩⟩
    unfold cfg_C0L
    rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_zero]
    execute 2
  · refine ⟨cfg_DL L' ((0, 0) :: (0, 0) :: R), ?_, ⟨.DL, L', (0, 0) :: (0, 0) :: R, rfl⟩⟩
    unfold cfg_C0L cfg_DL
    rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_zero]
    execute 3

private def ValidStack598 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ (L ≠ [] ∨ R ≠ [])

private theorem validStack598_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack598 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem init_reaches_validStack598 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack598 cfg₀ := by
  refine
    ⟨cfg_DL [(0, 0)] [(0, 0)], ?_, ⟨.DL, [(0, 0)], [(0, 0)], rfl, Or.inl (List.cons_ne_nil _ _)⟩⟩
  rw [init_nil]
  unfold cfg_DL
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_zero, encRight_nil,
    zero_cons_default]
  execute 2

private theorem map_bumpR_ne_nil (R : List ℕ) : (bumpR R).map (fun d => (d, 0)) ≠ [] := by
  rcases R with _ | ⟨d, R'⟩ <;> simp [bumpR]

private theorem modeCfg_in_validStack598_left (m : RetMode) {L : List (ℕ × ℕ)} (R : List ℕ) (hL : L
  ≠ []) :
    ValidStack598 (modeCfg m (encLeft L) R) := by
  cases m with
  | DL =>
    exact
      ⟨.DL, L, R.map (fun d => (d, 0)), by simp [evalStackCfg, cfg_DL, modeCfg, ← encR_eq_encRight],
        Or.inl hL⟩
  | C0L =>
    exact
      ⟨.C0L, L, R.map (fun d => (d, 0)),
        by simp [evalStackCfg, cfg_C0L, modeCfg, ← encR_eq_encRight], Or.inl hL⟩

private theorem halts_or_validStack598_of_halts {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hs, hn⟩
  exact ⟨cfg', hs, Or.inr hn⟩

private theorem cleanOut_valid_closes (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2)
  (Fin 6)}
    (hstep : cfg [target_tm]⊢⁺ brCfg (encL_pair a (b % 2) (encLeft L)) R) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases br_general R a (b % 2) (encLeft L) with hhalt | ⟨m_out, k_out, R_out, hstep2, _⟩
  · exact halts_or_validStack598_of_halts (halts_stepPlus hstep hhalt)
  · rw [← encLeft_eq_encL_pair (a + k_out) b L] at hstep2
    exact ⟨_, stepPlus_trans hstep hstep2,
      Or.inl (modeCfg_in_validStack598_left m_out R_out (List.cons_ne_nil _ _))⟩

private theorem mode_ER_valid_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER L R) [target_tm]⊢⁺ cfg') ∧
            (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
  · refine ⟨cfg_DL (bumpHead L) [(0, 0)], ?_,
      Or.inl ⟨.DL, bumpHead L, [(0, 0)], rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
    unfold cfg_ER cfg_DL
    rw [encRight_nil, ← encLeft_cons_one L, encRight_zero, encRight_nil]
    execute 2
  · refine cleanOut_valid_closes (R'.map Prod.fst) 0 0 L ?_
    unfold cfg_ER brCfg
    rw [encRight_mod1 0 c R', encRight_zero, encRight_eq_encR R', encL_pair_zero_zero]
    execute 2
  · obtain ⟨a1, b1, L1, hbump⟩ := bumpHead_nonempty L
    refine cleanOut_valid_closes (d' :: R'.map Prod.fst) a1 b1 L1 ?_
    rw [← encLeft_eq_encL_pair a1 b1 L1, ← hbump, ← encLeft_cons_one L]
    unfold cfg_ER brCfg
    rw [encRight_mod1 (d' + 1) c R', encRight_succ d' 0 R',
        encRight_eq_encR ((d', 0) :: R'), List.map_cons, encR_cons_head_one d' (R'.map Prod.fst)]
    execute 3

private theorem mode_DL_valid_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧
            (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨cfg_ER [(0, 0)] R, ?_, Or.inl ⟨.ER, [(0, 0)], R, rfl, Or.inl (List.cons_ne_nil _ _)⟩⟩
    unfold cfg_DL cfg_ER
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
    execute 1
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.C0L, L', (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl,
          Or.inr (map_bumpR_ne_nil _)⟩⟩
      unfold cfg_DL cfg_C0L
      rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_eq_encR R,
        ← encR_eq_encRight, ← encR_cons_one]
      execute 2
    · refine ⟨cfg_DL L' ((0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.DL, L', (0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), rfl,
          Or.inr (List.cons_ne_nil _ _)⟩⟩
      unfold cfg_DL
      rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_eq_encR R,
        ← encR_eq_encRight, ← encR_cons_one]
      execute 3
  · refine
      ⟨⟨some F,
        ⟨1, ((encLeft L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a')),
          (1 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_DL
    rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']
    execute 1

private theorem mode_C0L_valid_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧
            (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · refine cleanOut_valid_closes (R.map Prod.fst) 0 0 [(0, 0)] ?_
    unfold cfg_C0L brCfg
    rw [encLeft_nil, encRight_eq_encR R, encL_pair_zero_zero, encLeft_zero_sep0, encLeft_nil]
    execute 4
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((0, 0) :: R), ?_,
        Or.inl ⟨.C0L, L', (0, 0) :: R, rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
      unfold cfg_C0L
      rw [encLeft_mod2 0 b L', hb0, encLeft_zero_sep0, encRight_zero]
      execute 2
    · refine ⟨cfg_DL L' ((0, 0) :: (0, 0) :: R), ?_,
        Or.inl ⟨.DL, L', (0, 0) :: (0, 0) :: R, rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
      unfold cfg_C0L cfg_DL
      rw [encLeft_mod2 0 b L', hb1, encLeft_zero_sep1, encRight_zero, encRight_zero]
      execute 3
  · rcases L' with _ | ⟨⟨a_bot, s_bot⟩, L''⟩
    · refine ⟨cfg_ER [] ((0, 0) :: R), ?_,
        Or.inl ⟨.ER, [], (0, 0) :: R, rfl, Or.inr (List.cons_ne_nil _ _)⟩⟩
      unfold cfg_C0L cfg_ER
      rw [encLeft_eq_encL_pair 1 b [], encL_pair_one_s, encLeft_nil, pow_zero_append_default,
        encRight_zero]
      execute 2
    · have hstep1 : ((cfg_C0L ((1, b) :: (a_bot, s_bot) :: L'') R) [target_tm]⊢⁺
          brCfg (encL_pair 0 (b % 2 + 2) (encL_pair a_bot (s_bot % 2) (encLeft L''))) (R.map
            Prod.fst)) := by
        unfold cfg_C0L brCfg
        rw [encLeft_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2,
            ← encLeft_eq_encL_pair a_bot s_bot L'', encRight_eq_encR R]
        execute 4
      have hclean :=
        cleanOut_pop (cleanOut_stepPlus hstep1 (br_general (R.map Prod.fst) 0 (b % 2 + 2)
          (encL_pair a_bot (s_bot % 2) (encLeft L''))))
      rcases hclean with hhalt | ⟨m_out, k_out, R_out, hstep_out, _⟩
      · exact halts_or_validStack598_of_halts hhalt
      · rw [← encLeft_eq_encL_pair (a_bot + k_out) s_bot L''] at hstep_out
        exact
          ⟨_, hstep_out, Or.inl (modeCfg_in_validStack598_left m_out R_out (List.cons_ne_nil _ _))⟩
  · refine cleanOut_valid_closes (R.map Prod.fst) 0 1 ((a', b) :: L') ?_
    unfold cfg_C0L brCfg
    rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encL_pair_zero_one, encRight_eq_encR R]
    execute 4

private theorem stack_system_steps_to_validStack598 (cfg : Cfg (Fin 2) (Fin 6)) (h :
  IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | ER => exact mode_ER_valid_closed L R
  | DL => exact mode_DL_valid_closed L R
  | C0L => exact mode_C0L_valid_closed L R

private theorem validStack598_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack598 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack598 cfg' ∨ (step target_tm cfg').isNone) :=
  stack_system_steps_to_validStack598 cfg (validStack598_subset cfg h)

private theorem mode_DL_succ_halts (a' b : ℕ) (L' R : List (ℕ × ℕ)) :
    Halts (cfg_DL ((a' + 1, b) :: L') R) := by
  refine
    ⟨⟨some F,
      ⟨1, ((encLeft L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a')),
        (1 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_DL
  rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']
  execute 1

private theorem mode_ER_nonempty_nil_step (a b : ℕ) (L' : List (ℕ × ℕ)) :
    ((cfg_ER ((a, b) :: L') []) [target_tm]⊢⁺ cfg_DL ((a + 1, b) :: L') [(0, 0)]) := by
  change ((cfg_ER ((a, b) :: L') []) [target_tm]⊢⁺ cfg_DL (bumpHead ((a, b) :: L')) [(0, 0)])
  unfold cfg_ER cfg_DL
  rw [encRight_nil, ← encLeft_cons_one ((a, b) :: L'), encRight_zero, encRight_nil]
  execute 2

private theorem mode_ER_nonempty_nil_halts (a b : ℕ) (L' : List (ℕ × ℕ)) :
    Halts (cfg_ER ((a, b) :: L') []) :=
  halts_stepPlus (mode_ER_nonempty_nil_step a b L') (mode_DL_succ_halts a b L' [(0, 0)])

private theorem mode_ER_nil_nil_step :
    ((cfg_ER [] []) [target_tm]⊢⁺ cfg_DL [(0, 0)] [(0, 0)]) := by
  unfold cfg_ER cfg_DL
  rw [encLeft_nil, encRight_nil, encLeft_zero_sep0, encLeft_nil, encRight_zero, encRight_nil]
  execute 2

private theorem mode_C0L_single_one_step (b : ℕ) (R : List (ℕ × ℕ)) :
    ((cfg_C0L [(1, b)] R) [target_tm]⊢⁺ cfg_ER [] ((0, 0) :: R)) := by
  unfold cfg_C0L cfg_ER
  rw [encLeft_eq_encL_pair 1 b [], encL_pair_one_s, encLeft_nil, pow_zero_append_default,
    encRight_zero]
  execute 2
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA
