/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`

Formal `HasStackReduction` proof for `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`,
an asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

-- Transported from the E1 sibling `1RB1RE_0LC0RE_1LD1LB_1RE0LF_1RC0RA_1LC---` :
-- state map sibling->anchor {'A': 'C', 'B': 'D', 'C': 'E', 'D': 'A', 'E': 'B', 'F': 'F'}, mirror =
-- true.
-- Same closed pair-stack family; only the blank-tape entry helper is new (1 steps).

private def A : Fin 6 := 0

private def B : Fin 6 := 1

private def C : Fin 6 := 2

private def D : Fin 6 := 3

private def E : Fin 6 := 4

private def F : Fin 6 := 5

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
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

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

-- ============================================================================

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encLeft R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl

@[simp] private theorem encRight_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl

@[simp] private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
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

private theorem encRight_eq_encL_pair (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a, b) :: L) = encL_pair a (b % 2) (encRight L) := rfl

private theorem encLeft_eq_encR (R : List (ℕ × ℕ)) :
    encLeft R = encR (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    simp only [encLeft_cons, Nat.mod_one, Nat.add_zero, List.map_cons, encR_cons, ih]

private theorem encR_eq_encLeft (R : List ℕ) :
    encR R = encLeft (R.map (fun d => (d, 0))) := by
  induction R with
  | nil => rfl
  | cons d R' ih =>
    simp only [encR_cons, List.map_cons, encLeft_cons, Nat.mod_one, Nat.add_zero, ih]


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

private theorem encRight_zero_sep0 (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_zero_sep1 (L : List (ℕ × ℕ)) :
    encRight ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) :=
  encL_pair_succ a (b % 2) (encRight L)

private theorem encRight_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (1 : Fin 2) >> ((encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a, b) :: L) = encRight ((a, b % 2) :: L) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encLeft_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d, b) :: R) = encLeft ((d, 0) :: R) := by
  simp only [encLeft_cons, Nat.mod_one]

private theorem encLeft_zero (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d + 1, b) :: R) = (1 : Fin 2) >> encLeft ((d, b) :: R) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ 1) +> encLeft R)) := by
  simp only [encLeft_cons, Nat.one_mul, Nat.mod_one, Nat.add_zero]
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

private theorem encR_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encR R = encR (bumpR R) := by
  rcases R with _ | ⟨d, R'⟩
  · simp [bumpR]
  · exact (encR_succ d R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, default_head, default_tail, encRight_nil, encLeft_nil, encR_nil,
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

-- Canonical Stack Modes (`CL, BR, AR, C0L`) and Internal Modes

-- ============================================================================

private def cfg_CL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{C}} (encRight L)

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{B}}> (encRight L)

private def cfg_AR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{A}}> (encRight L)

private def cfg_C0L (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encLeft R) {{A}}> (encRight L)

private inductive StackMode
  | CL
  | BR
  | AR
  | C0L
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CL, L, R => cfg_CL R L
  | .BR, L, R => cfg_BR R L
  | .AR, L, R => cfg_AR R L
  | .C0L, L, R => cfg_C0L R L

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private inductive RetMode
  | BR
  | AR
  | C0L
  deriving DecidableEq

private def modeCfg : RetMode → ListBlank (Fin 2) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .BR, U, R => (encR R) {{B}}> U
  | .AR, U, R => (encR R) {{A}}> U
  | .C0L, U, R => ((0 : Fin 2) >> encR R) {{A}}> U

private inductive ScanMode
  | EL
  | AL
  | CL
  deriving DecidableEq

private def scanCfg : ScanMode → ListBlank (Fin 2) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .EL, U, R => (encR R) <{{E}} U
  | .AL, U, R => (encR R) <{{A}} ((1 : Fin 2) >> U)
  | .CL, U, R => (encR R) <{{C}} U

private theorem modeCfg_in_stack (m : RetMode) (L : List (ℕ × ℕ)) (R : List ℕ) :
    IsInStackSystem (modeCfg m (encRight L) R) := by
  cases m with
  | BR =>
    exact
      ⟨.BR, R.map (fun d => (d, 0)), L, by simp [evalStackCfg, cfg_BR, modeCfg, ← encR_eq_encLeft]⟩
  | AR =>
    exact
      ⟨.AR, R.map (fun d => (d, 0)), L, by simp [evalStackCfg, cfg_AR, modeCfg, ← encR_eq_encLeft]⟩
  | C0L =>
    exact
      ⟨.C0L, R.map (fun d => (d, 0)),
        L, by simp [evalStackCfg, cfg_C0L, modeCfg, ← encR_eq_encLeft]⟩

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

-- Clean Predicates, Weights, and Elementary Step Lemmas

-- ============================================================================

private def c_mode : RetMode → ℕ
  | .BR => 2
  | .AR => 2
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

private def count0 : List ℕ → ℕ
  | [] => 0
  | d :: R => (if d = 0 then 1 else 0) + count0 R

@[simp] private theorem count0_nil : count0 [] = 0 := rfl

@[simp] private theorem count0_zero_cons (R : List ℕ) : count0 (0 :: R) = count0 R + 1 := by
  simp [count0]; omega

@[simp] private theorem count0_one_cons (R : List ℕ) : count0 (1 :: R) = count0 R := by
  simp [count0]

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

private theorem allBin_head {d : ℕ} {R : List ℕ} (h : AllBin (d :: R)) : d = 0 ∨ d = 1 := by
  have hd : d ≤ 1 := h d (List.Mem.head _)
  omega

private def CleanR : RetMode → List ℕ → Prop
  | .BR, R => AllBin R
  | .AR, R => ∃ tail, R = 0 :: tail ∧ AllBin tail
  | .C0L, R => AllBin R

private def CleanScan : ScanMode → List ℕ → Prop
  | .EL, R => AllBin R
  | .AL, R => AllBin R ∧ count0 R ≥ 1
  | .CL, _ => False

private def w_scan : ScanMode → List ℕ → ℕ
  | .EL, R => count0 R
  | .AL, R => count0 R - 1
  | .CL, _ => 0

-- Step lemmas for `scanCfg`

private theorem step_br_nil (U : ListBlank (Fin 2)) :
    ((scanCfg .EL U []) [target_tm]⊢⁺ modeCfg .C0L U []) := by
  dsimp only [scanCfg, modeCfg]; execute 1

private theorem step_br_zero_nil (U : ListBlank (Fin 2)) :
    ((scanCfg .EL U [0]) [target_tm]⊢⁺ modeCfg .AR U [0, 0]) := by
  dsimp only [scanCfg, modeCfg]
  rw [encR_zero [0], encR_zero [], encR_nil]
  execute 5

private theorem step_br_zero_zero_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .EL U (0 :: 0 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 2 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_zero, encR_zero, encL_pair_zero_two]
  execute 6

private theorem step_br_zero_one_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .EL U (0 :: 1 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 2 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_zero, encR_one, encL_pair_zero_two]
  execute 7

private theorem step_br_zero_add2_cons (U : ListBlank (Fin 2)) (d2 : ℕ) (tail : List ℕ) :
    ((scanCfg .EL U (0 :: (d2 + 2) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 2 U) (d2 ::
      tail)) := by
  dsimp only [scanCfg]
  rw [encR_zero ((d2 + 2) :: tail), encR_succ (d2 + 1), encR_succ d2, encL_pair_zero_two]
  execute 6

private theorem step_br_one_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .EL U (1 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 1 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_one, encL_pair_zero_one]
  execute 3

private theorem step_br_two_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .EL U (2 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 1 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_two, encL_pair_zero_one]
  execute 4

private theorem step_br_add3_cons (U : ListBlank (Fin 2)) (d : ℕ) (tail : List ℕ) :
    ((scanCfg .EL U ((d + 3) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 1 U) (d :: tail)) :=
      by
  dsimp only [scanCfg]
  rw [encR_succ (d + 2), encR_succ (d + 1), encR_succ d, encL_pair_zero_one]
  execute 3

private theorem step_cr_nil (V : ListBlank (Fin 2)) :
    Halts (scanCfg .AL ((1 : Fin 2) >> V) []) := by
  refine ⟨⟨some F, ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> default, V⟩⟩, ?_, rfl⟩
  dsimp only [scanCfg]
  rw [encR_nil]
  execute 2

private theorem step_cr_zero_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .AL U (0 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 1 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_zero, encL_pair_zero_one]
  execute 4

private theorem step_cr_one_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .AL U (1 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 1 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_one, encL_pair_zero_one]
  execute 5

private theorem step_cr_add2_cons (U : ListBlank (Fin 2)) (d : ℕ) (tail : List ℕ) :
    ((scanCfg .AL U ((d + 2) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 1 U) (d :: tail)) :=
      by
  dsimp only [scanCfg]
  rw [encR_succ (d + 1), encR_succ d, encL_pair_zero_one]
  execute 4

private theorem step_er_nil (V : ListBlank (Fin 2)) :
    Halts (scanCfg .CL ((1 : Fin 2) >> V) []) := by
  refine ⟨⟨some F, ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> default, V⟩⟩, ?_, rfl⟩
  dsimp only [scanCfg]
  rw [encR_nil]
  execute 3

private theorem step_er_zero_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .CL U (0 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 0 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_zero, encL_pair_zero_zero]
  execute 2

private theorem step_er_one_cons (U : ListBlank (Fin 2)) (tail : List ℕ) :
    ((scanCfg .CL U (1 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 0 U) tail) := by
  dsimp only [scanCfg]
  rw [encR_one, encL_pair_zero_zero]
  execute 3

private theorem step_er_add2_cons (U : ListBlank (Fin 2)) (d : ℕ) (tail : List ℕ) :
    ((scanCfg .CL U ((d + 2) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 0 U) (d :: tail)) :=
      by
  dsimp only [scanCfg]
  rw [encR_succ (d + 1), encR_succ d, encL_pair_zero_zero]
  execute 2

private theorem cr_halts_of_count0_zero (R : List ℕ) (hbin : AllBin R) (h0 : count0 R = 0) :
    ∀ V : ListBlank (Fin 2), Halts (scanCfg .AL ((1 : Fin 2) >> V) R) := by
  induction R with
  | nil =>
    intro V
    exact step_cr_nil V
  | cons d tail ih =>
    intro V
    rcases allBin_head hbin with rfl | rfl
    · simp at h0
    · simp only [count0_one_cons] at h0
      have hstep := step_cr_one_cons ((1 : Fin 2) >> V) tail
      rw [encL_pair_zero_one] at hstep
      exact halts_stepPlus hstep (ih (allBin_tail hbin) h0 ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin
        2) >> V))

-- Right-popping elementary step lemmas

private theorem step_pop_0_0 (m : RetMode) (W : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    ∃ m_out R_out,
      ((modeCfg m (encL_pair 0 0 W) R) [target_tm]⊢⁺ modeCfg m_out W R_out) ∧
      CleanR m_out R_out ∧
      count0 R_out + c_mode m = count0 R + 1 + c_mode m_out := by
  cases m with
  | BR =>
    refine ⟨.AR, 0 :: R, ?_, ⟨R, rfl, hclean⟩, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_zero]
    execute 2
  | AR =>
    rcases hclean with ⟨tail, rfl, htail⟩
    refine ⟨.C0L, 1 :: tail, ?_, allBin_cons (by decide) htail, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_zero, encR_one]
    execute 2
  | C0L =>
    refine ⟨.C0L, 0 :: R, ?_, allBin_cons (by decide) hclean, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_zero, encR_zero]
    execute 2

private theorem step_pop_0_1 (m : RetMode) (W : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    ∃ R_out,
      ((modeCfg m (encL_pair 0 1 W) R) [target_tm]⊢⁺ modeCfg .BR W R_out) ∧
      CleanR .BR R_out ∧
      count0 R_out + c_mode m = count0 R + c_mode .BR := by
  cases m with
  | BR =>
    refine ⟨1 :: R, ?_, allBin_cons (by decide) hclean, by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_one]
    execute 3
  | AR =>
    rcases hclean with ⟨tail, rfl, htail⟩
    refine ⟨0 :: 1 :: tail, ?_, allBin_cons
      (by decide) (allBin_cons (by decide) htail), by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_zero, encR_zero, encR_one]
    execute 3
  | C0L =>
    refine ⟨0 :: 0 :: R, ?_, allBin_cons
      (by decide) (allBin_cons (by decide) hclean), by simp [c_mode]⟩
    dsimp only [modeCfg]
    rw [encL_pair_zero_one, encR_zero, encR_zero]
    execute 3

private theorem step_four_left (m : RetMode) (V : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR
  m R) :
    Halts (modeCfg m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R) ∨
    ∃ sc R_next,
      ((modeCfg m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R) [target_tm]⊢⁺
        scanCfg sc (encL_pair 0 0 ((1 : Fin 2) >> V)) R_next) ∧
      CleanScan sc R_next ∧
      w_scan sc R_next + c_mode m = count0 R + 1 := by
  cases m with
  | BR =>
    have hstep : ((modeCfg .BR ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R)
      [target_tm]⊢⁺
        scanCfg .AL (encL_pair 0 0 ((1 : Fin 2) >> V)) R) := by
      dsimp only [modeCfg, scanCfg]
      rw [encL_pair_zero_zero]
      execute 7
    by_cases h0 : count0 R = 0
    · left
      rw [encL_pair_zero_zero] at hstep
      exact halts_stepPlus hstep (cr_halts_of_count0_zero R hclean h0 ((0 : Fin 2) >> (1 : Fin 2)
        >> V))
    · right
      refine ⟨.AL, R, hstep, ⟨hclean, by omega⟩, ?_⟩
      simp [w_scan, c_mode]; omega
  | AR =>
    right
    rcases hclean with ⟨tail, rfl, htail⟩
    refine ⟨.EL, 1 :: tail, ?_, allBin_cons (by decide) htail, ?_⟩
    · dsimp only [modeCfg, scanCfg]
      rw [encL_pair_zero_zero, encR_zero, encR_one]
      execute 6
    · simp [w_scan, c_mode]
  | C0L =>
    right
    refine ⟨.EL, 0 :: R, ?_, allBin_cons (by decide) hclean, ?_⟩
    · dsimp only [modeCfg, scanCfg]
      rw [encL_pair_zero_zero, encR_zero]
      execute 6
    · simp [w_scan, c_mode]

private theorem step_two_ones (m : RetMode) (V : ListBlank (Fin 2)) (R : List ℕ) (hclean : CleanR m
  R) :
    Halts (modeCfg m ((1 : Fin 2) >> (1 : Fin 2) >> V) R) ∨
    ∃ sc R_next,
      ((modeCfg m ((1 : Fin 2) >> (1 : Fin 2) >> V) R) [target_tm]⊢⁺
        scanCfg sc ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) R_next) ∧
      CleanScan sc R_next ∧
      w_scan sc R_next + c_mode m = count0 R := by
  cases m with
  | BR =>
    left
    refine ⟨⟨some F, ⟨1, (0 : Fin 2) >> encR R, V⟩⟩, ?_, rfl⟩
    dsimp only [modeCfg]
    execute 1
  | AR =>
    rcases hclean with ⟨tail, rfl, htail⟩
    have hstep : ((modeCfg .AR ((1 : Fin 2) >> (1 : Fin 2) >> V) (0 :: tail)) [target_tm]⊢⁺
        scanCfg .AL ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> V) tail) := by
      dsimp only [modeCfg, scanCfg]
      rw [encR_zero]
      execute 5
    by_cases h0 : count0 tail = 0
    · left
      exact halts_stepPlus hstep (cr_halts_of_count0_zero tail htail h0 ((0 : Fin 2) >> (0 : Fin 2)
        >> V))
    · right
      refine ⟨.AL, tail, hstep, ⟨htail, by omega⟩, ?_⟩
      simp [w_scan, c_mode]; omega
  | C0L =>
    right
    refine ⟨.EL, R, ?_, hclean, ?_⟩
    · dsimp only [modeCfg, scanCfg]
      execute 4
    · simp [w_scan, c_mode]

-- ============================================================================

-- ============================================================================

private def CleanScanOut (n a s : ℕ) (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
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
    (ih_scan : ∀ n < K, ∀ sc R a s W, CleanScan sc R → w_scan sc R / 2 = n →
      CleanScanOut n a s W (scanCfg sc (encL_pair a s W) R))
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
  · obtain ⟨m_out, R_out, hstep, hclean_out, hlen_out⟩ :=
      step_pop_0_0 m (encL_pair a_bot s_bot W) R hclean
    right
    refine ⟨m_out, 0, R_out, ?_, hclean_out, ?_⟩
    · simpa using hstep
    · rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, by omega⟩
  · obtain ⟨R_out, hstep, hclean_out, hlen_out⟩ :=
      step_pop_0_1 m (encL_pair a_bot s_bot W) R hclean
    right
    refine ⟨.BR, 0, R_out, ?_, hclean_out, ?_⟩
    · simpa using hstep
    · rw [ite_eq_right (by decide)]
      simp only [b_val_zero]
      omega
  · have hstep0 := step_four_left m (encL_pair a_bot s_bot W) R hclean
    rw [← encL_pair_succ a_bot s_bot W, ← encL_pair_zero_two] at hstep0
    rcases hstep0 with hhalt0 | ⟨sc, R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt0
    · have hn_lt : w_scan sc R_next / 2 < K := by omega
      have hsc :=
        ih_scan (w_scan sc R_next / 2) hn_lt sc R_next 0 0 (encL_pair (a_bot + 1) s_bot W)
          hclean_next rfl
      rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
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
  · have hdiv_s : (s' + 1 + 1 + 1 + 1) / 3 = (s' + 1) / 3 + 1 := by
      rw [show s' + 1 + 1 + 1 + 1 = (s' + 1) + 3 by omega, Nat.add_div_right _ (by decide)]
    rw [hdiv_s] at hK
    have hstep0 :=
      step_four_left m ((([0] : List (Fin 2)) ^ (1 + s')) +> encL_pair a_bot s_bot W) R hclean
    rw [← encL_pair_zero_s s', ← encL_pair_zero_add3 s'] at hstep0
    rcases hstep0 with hhalt0 | ⟨sc, R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt0
    · have hn_lt : w_scan sc R_next / 2 < K := by omega
      have hsc :=
        ih_scan (w_scan sc R_next / 2) hn_lt sc R_next 0 0 (encL_pair 0 s' (encL_pair a_bot s_bot
          W)) hclean_next rfl
      rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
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
          · rcases s' with _ | s''
            · obtain ⟨m_out, R_out, hstep4, hclean_out, hlen_out⟩ :=
                step_pop_0_0 m2 (encL_pair a_bot s_bot W) R2 hclean2
              right
              refine ⟨m_out, 0, R_out, ?_, hclean_out, ?_⟩
              · simpa using stepPlus_trans hstep123 hstep4
              · rw [ite_eq_right (by decide)]
                simp only [b_val_zero]
                omega
            · have hs_lt : s'' + 1 < s'' + 1 + 3 := by omega
              have hK_eq : (m_bound + 1) + (s'' + 1 + 1) / 3 = K := by omega
              have hlen2' : count0 R2 ≤ 2 * (m_bound + 1) + c_mode m2 := by omega
              have hsub :=
                ih_s (s'' + 1) hs_lt m2 R2 (m_bound + 1) a_bot s_bot W hclean2 hK_eq hlen2'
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
          · have hK2 : m_bound + (s' + 1) / 3 < K := by omega
            have hpop2 :=
              ih_pop (m_bound + (s' + 1) / 3) hK2 m2 R2 k2 s' m_bound a_bot s_bot W hclean2 rfl
                hlen2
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
    (ih_scan : ∀ n < K, ∀ sc R a s W, CleanScan sc R → w_scan sc R / 2 = n →
      CleanScanOut n a s W (scanCfg sc (encL_pair a s W) R))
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
  · rw [b_val_zero, Nat.add_zero] at hlen
    exact pop_clean_zero_at_K K ih_scan ih_pop s m R m_bound a_bot s_bot W hclean hK hlen
  · rw [b_val_one] at hlen
    have hstep :=
      step_two_ones m ((([0] : List (Fin 2)) ^ (1 + s)) +> encL_pair a_bot s_bot W) R hclean
    rw [← encL_pair_one_s s, ← encL_pair_zero_add2 s] at hstep
    rcases hstep with hhalt | ⟨sc, R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt
    · have hm_pos : m_bound ≥ 1 := by omega
      have hn_lt : w_scan sc R_next / 2 < K := by omega
      have hsc :=
        ih_scan (w_scan sc R_next / 2) hn_lt sc R_next 0 (s + 2) (encL_pair a_bot s_bot W)
          hclean_next rfl
      rcases hsc with hhalt2 | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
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
  · change count0 R + b_val (a' + 2) ≤ 2 * m_bound + c_mode m at hlen
    have hb_ge3 := b_val_ge_three a'
    have hstep := step_two_ones m (encL_pair a' s (encL_pair a_bot s_bot W)) R hclean
    rw [← encL_pair_succ a' s, ← encL_pair_succ (a' + 1) s, ← encL_pair_zero_one] at hstep
    rcases hstep with hhalt | ⟨sc, R_next, hstep1, hclean_next, hw_next⟩
    · exact Or.inl hhalt
    · have hm_ge2 : m_bound ≥ 2 := by omega
      have hn_lt : w_scan sc R_next / 2 < K := by omega
      have hsc :=
        ih_scan (w_scan sc R_next / 2) hn_lt sc R_next 0 1 (encL_pair a' s (encL_pair a_bot s_bot
          W)) hclean_next rfl
      rcases hsc with hhalt2 | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
      · exact Or.inl (halts_stepPlus hstep1 hhalt2)
      · rw [Nat.zero_add] at hstep2
        have hpop1 :=
          ih_pop (w_scan sc R_next / 2) hn_lt m1 R1 k1 1 (w_scan sc R_next / 2) a' s (encL_pair
            a_bot s_bot W) hclean1 (by omega) hlen1
        rcases hpop1 with hhalt3 | ⟨m2, k2, R2, hstep3, hclean2, hbound2⟩
        · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt3)
        · rw [ite_eq_right (by decide)] at hbound2
          have hbound2' : count0 R2 + b_val k2 ≤ 2 * (w_scan sc R_next / 2) + c_mode m2 := by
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

private theorem scan_clean_at_K (K : ℕ)
    (ih_scan : ∀ n < K, ∀ sc R a s W, CleanScan sc R → w_scan sc R / 2 = n →
      CleanScanOut n a s W (scanCfg sc (encL_pair a s W) R))
    (pop_le_K : ∀ K' ≤ K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) :
    ∀ len sc R a s W, R.length = len → CleanScan sc R → w_scan sc R / 2 = K →
      CleanScanOut K a s W (scanCfg sc (encL_pair a s W) R) := by
  intro len
  refine Nat.strong_induction_on len ?_
  intro len ih_len sc R a s W hlen_eq hclean hK
  cases sc with
  | CL => cases hclean
  | AL =>
    rcases hclean with ⟨hbin, hpos⟩
    rcases R with _ | ⟨d, tail⟩
    · simp at hpos
    · rcases allBin_head hbin with rfl | rfl
      · have hstep1 := step_cr_zero_cons (encL_pair a s W) tail
        have hclean_sub : CleanScan .EL tail := allBin_tail hbin
        have hK_sub : w_scan .EL tail / 2 = K := by
          simp only [w_scan, count0_zero_cons] at hK ⊢
          omega
        have hsc := ih_len tail.length
          (by simp [← hlen_eq]) .EL tail 0 1 (encL_pair a s W) rfl hclean_sub hK_sub
        rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
        · exact Or.inl (halts_stepPlus hstep1 hhalt)
        · rw [Nat.zero_add] at hstep2
          have hpop := pop_le_K K (Nat.le_refl K) m1 R1 k1 1 K a s W hclean1 (by omega) hlen1
          rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
          · rw [ite_eq_right (by decide)] at hbound_out
            right
            exact
              ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                hclean_out, by omega⟩
      · have hstep1 := step_cr_one_cons (encL_pair a s W) tail
        simp only [count0_one_cons] at hpos
        have hclean_sub : CleanScan .AL tail := ⟨allBin_tail hbin, hpos⟩
        have hK_sub : w_scan .AL tail / 2 = K := by
          simp only [w_scan, count0_one_cons] at hK ⊢
          exact hK
        have hsc := ih_len tail.length
          (by simp [← hlen_eq]) .AL tail 0 1 (encL_pair a s W) rfl hclean_sub hK_sub
        rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
        · exact Or.inl (halts_stepPlus hstep1 hhalt)
        · rw [Nat.zero_add] at hstep2
          have hpop := pop_le_K K (Nat.le_refl K) m1 R1 k1 1 K a s W hclean1 (by omega) hlen1
          rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
          · rw [ite_eq_right (by decide)] at hbound_out
            right
            exact
              ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                hclean_out, by omega⟩
  | EL =>
    rcases R with _ | ⟨d, tail⟩
    · have hK0 : K = 0 := by simp [w_scan] at hK; omega
      subst hK0
      right
      refine ⟨.C0L, 0, [], ?_, allBin_nil, by simp [b_val_zero, c_mode]⟩
      simpa using step_br_nil (encL_pair a s W)
    · rcases allBin_head hclean with rfl | rfl
      · rcases tail with _ | ⟨d2, tail'⟩
        · have hK0 : K = 0 := by simp [w_scan] at hK; omega
          subst hK0
          right
          refine ⟨.AR, 0, [0, 0], ?_, ⟨[0], rfl, allBin_cons
            (by decide) allBin_nil⟩, by simp [b_val_zero, c_mode]⟩
          simpa using step_br_zero_nil (encL_pair a s W)
        · rcases allBin_head (allBin_tail hclean) with rfl | rfl
          · have hstep1 := step_br_zero_zero_cons (encL_pair a s W) tail'
            have hclean_sub : CleanScan .EL tail' := allBin_tail (allBin_tail hclean)
            simp only [w_scan, count0_zero_cons] at hK
            have hn_lt : w_scan .EL tail' / 2 < K := by simp [w_scan]; omega
            have hsc :=
              ih_scan (w_scan .EL tail' / 2) hn_lt .EL tail' 0 2 (encL_pair a s W) hclean_sub rfl
            rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
            · exact Or.inl (halts_stepPlus hstep1 hhalt)
            · rw [Nat.zero_add] at hstep2
              have hK_pop : (w_scan .EL tail' / 2) + 1 ≤ K := by simp [w_scan]; omega
              have hpop :=
                pop_le_K ((w_scan .EL tail' / 2) + 1) hK_pop m1 R1 k1 2 (w_scan .EL tail' / 2) a s
                  W hclean1 rfl hlen1
              rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
              · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
              · rw [ite_eq_right (by decide)] at hbound_out
                have hbound_out' : count0 R_out + b_val k_out ≤ 2 * (w_scan .EL tail' / 2 + 1) +
                  c_mode m_out := by simpa using hbound_out
                right
                exact
                  ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                    hclean_out, by simp [w_scan] at hbound_out' ⊢; omega⟩
          · have hstep1 := step_br_zero_one_cons (encL_pair a s W) tail'
            have hbin_sub : AllBin tail' := allBin_tail (allBin_tail hclean)
            by_cases h0 : count0 tail' = 0
            · left
              have hstep1' := hstep1
              rw [encL_pair_zero_two] at hstep1'
              exact halts_stepPlus hstep1' (cr_halts_of_count0_zero tail' hbin_sub h0 ((0 : Fin 2)
                >> (0 : Fin 2) >> (0 : Fin 2) >> encL_pair a s W))
            · have hclean_sub : CleanScan .AL tail' := ⟨hbin_sub, by omega⟩
              simp only [w_scan, count0_zero_cons, count0_one_cons] at hK
              have hn_lt : w_scan .AL tail' / 2 < K := by simp [w_scan]; omega
              have hsc :=
                ih_scan (w_scan .AL tail' / 2) hn_lt .AL tail' 0 2 (encL_pair a s W) hclean_sub rfl
              rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
              · exact Or.inl (halts_stepPlus hstep1 hhalt)
              · rw [Nat.zero_add] at hstep2
                have hK_pop : (w_scan .AL tail' / 2) + 1 ≤ K := by simp [w_scan]; omega
                have hpop :=
                  pop_le_K ((w_scan .AL tail' / 2) + 1) hK_pop m1 R1 k1 2 (w_scan .AL tail' / 2) a
                    s W hclean1 rfl hlen1
                rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
                · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
                · rw [ite_eq_right (by decide)] at hbound_out
                  have hbound_out' : count0 R_out + b_val k_out ≤ 2 * (w_scan .AL tail' / 2 + 1) +
                    c_mode m_out := by simpa using hbound_out
                  right
                  exact
                    ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                      hclean_out, by simp [w_scan] at hbound_out' ⊢; omega⟩
      · have hstep1 := step_br_one_cons (encL_pair a s W) tail
        have hclean_sub : CleanScan .EL tail := allBin_tail hclean
        have hK_sub : w_scan .EL tail / 2 = K := by
          simp only [w_scan, count0_one_cons] at hK ⊢
          exact hK
        have hsc := ih_len tail.length
          (by simp [← hlen_eq]) .EL tail 0 1 (encL_pair a s W) rfl hclean_sub hK_sub
        rcases hsc with hhalt | ⟨m1, k1, R1, hstep2, hclean1, hlen1⟩
        · exact Or.inl (halts_stepPlus hstep1 hhalt)
        · rw [Nat.zero_add] at hstep2
          have hpop := pop_le_K K (Nat.le_refl K) m1 R1 k1 1 K a s W hclean1 (by omega) hlen1
          rcases hpop with hhalt2 | ⟨m_out, k_out, R_out, hstep3, hclean_out, hbound_out⟩
          · exact Or.inl (halts_stepPlus (stepPlus_trans hstep1 hstep2) hhalt2)
          · rw [ite_eq_right (by decide)] at hbound_out
            right
            exact
              ⟨m_out, k_out, R_out, stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3,
                hclean_out, by omega⟩

private theorem stage1_coupled (K : ℕ) :
    (∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R)) ∧
    (∀ sc R a s W, CleanScan sc R → w_scan sc R / 2 = K →
      CleanScanOut K a s W (scanCfg sc (encL_pair a s W) R)) := by
  refine Nat.strong_induction_on K ?_
  intro K ih
  have ih_pop : ∀ K' < K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) :=
    fun K' hlt => (ih K' hlt).1
  have ih_scan : ∀ n < K, ∀ sc R a s W, CleanScan sc R → w_scan sc R / 2 = n →
      CleanScanOut n a s W (scanCfg sc (encL_pair a s W) R) :=
    fun n hlt => (ih n hlt).2
  have hpop_K : ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) :=
    fun m R a s m_bound a_bot s_bot W hc hK hl =>
      pop_clean_at_K K ih_scan ih_pop m_bound a s m R a_bot s_bot W hc hK hl
  have pop_le_K : ∀ K' ≤ K, ∀ m R a s m_bound a_bot s_bot W,
      CleanR m R → m_bound + (s + 1) / 3 = K' → count0 R + b_val a ≤ 2 * m_bound + c_mode m →
      PopOut m_bound s a_bot s_bot W (modeCfg m (encL_pair a s (encL_pair a_bot s_bot W)) R) := by
    intro K' hle
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact ih_pop K' hlt
    · exact hpop_K
  exact
    ⟨hpop_K,
      fun sc R a s W hc hK => scan_clean_at_K K ih_scan pop_le_K R.length sc R a s W rfl hc hK⟩

-- ============================================================================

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

private theorem scan_general_aux (len : ℕ) :
    ∀ R : List ℕ, R.length = len →
      ∀ sc a s W, CleanOut a s W (scanCfg sc (encL_pair a s W) R) := by
  refine Nat.strong_induction_on len ?_
  intro len ih_len R hlen_eq
  rcases R with _ | ⟨d, tail⟩
  · intro sc a s W
    cases sc with
    | EL =>
      right
      exact ⟨.C0L, 0, [], by simpa using step_br_nil (encL_pair a s W), allBin_nil⟩
    | AL =>
      left
      rcases a with _ | a'
      · rw [encL_pair_zero_s]; exact step_cr_nil _
      · rw [encL_pair_succ]; exact step_cr_nil _
    | CL =>
      left
      rcases a with _ | a'
      · rw [encL_pair_zero_s]; exact step_er_nil _
      · rw [encL_pair_succ]; exact step_er_nil _
  · have hhead : ∀ d0 sc a0 s0 W0,
      CleanOut a0 s0 W0 (scanCfg sc (encL_pair a0 s0 W0) (d0 :: tail)) := by
      intro d0
      refine Nat.strong_induction_on d0 ?_
      intro d0 ih_d sc a0 s0 W0
      cases sc with
      | AL =>
        rcases d0 with _ | _ | d'
        · have hstep := step_cr_zero_cons (encL_pair a0 s0 W0) tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail.length
            (by simp [← hlen_eq]) tail rfl .EL 0 1 (encL_pair a0 s0 W0)))
        · have hstep := step_cr_one_cons (encL_pair a0 s0 W0) tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail.length
            (by simp [← hlen_eq]) tail rfl .AL 0 1 (encL_pair a0 s0 W0)))
        · have hstep := step_cr_add2_cons (encL_pair a0 s0 W0) d' tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_d d'
            (by omega) .CL 0 1 (encL_pair a0 s0 W0)))
      | CL =>
        rcases d0 with _ | _ | d'
        · have hstep := step_er_zero_cons (encL_pair a0 s0 W0) tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail.length
            (by simp [← hlen_eq]) tail rfl .EL 0 0 (encL_pair a0 s0 W0)))
        · have hstep := step_er_one_cons (encL_pair a0 s0 W0) tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail.length
            (by simp [← hlen_eq]) tail rfl .AL 0 0 (encL_pair a0 s0 W0)))
        · have hstep := step_er_add2_cons (encL_pair a0 s0 W0) d' tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_d d'
            (by omega) .CL 0 0 (encL_pair a0 s0 W0)))
      | EL =>
        rcases d0 with _ | _ | _ | d'
        · rcases tail with _ | ⟨_ | _ | d2, tail'⟩
          · right
            exact
              ⟨.AR, 0, [0, 0], by simpa using step_br_zero_nil (encL_pair a0 s0 W0),
                ⟨[0], rfl, allBin_cons (by decide) allBin_nil⟩⟩
          · have hstep := step_br_zero_zero_cons (encL_pair a0 s0 W0) tail'
            exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail'.length
              (by simp [← hlen_eq]) tail' rfl .EL 0 2 (encL_pair a0 s0 W0)))
          · have hstep := step_br_zero_one_cons (encL_pair a0 s0 W0) tail'
            exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail'.length
              (by simp [← hlen_eq]) tail' rfl .AL 0 2 (encL_pair a0 s0 W0)))
          · have hstep := step_br_zero_add2_cons (encL_pair a0 s0 W0) d2 tail'
            exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len (tail'.length + 1)
              (by simp [← hlen_eq]) (d2 :: tail') rfl .CL 0 2 (encL_pair a0 s0 W0)))
        · have hstep := step_br_one_cons (encL_pair a0 s0 W0) tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail.length
            (by simp [← hlen_eq]) tail rfl .EL 0 1 (encL_pair a0 s0 W0)))
        · have hstep := step_br_two_cons (encL_pair a0 s0 W0) tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_len tail.length
            (by simp [← hlen_eq]) tail rfl .AL 0 1 (encL_pair a0 s0 W0)))
        · have hstep := step_br_add3_cons (encL_pair a0 s0 W0) d' tail
          exact cleanOut_stepPlus hstep (cleanOut_pop (ih_d d'
            (by omega) .CL 0 1 (encL_pair a0 s0 W0)))
    exact hhead d

private theorem scan_general (sc : ScanMode) (R : List ℕ) (a s : ℕ) (W : ListBlank (Fin 2)) :
    CleanOut a s W (scanCfg sc (encL_pair a s W) R) :=
  scan_general_aux R.length R rfl sc a s W

-- ============================================================================

-- Top-Level Closure of `StackMode` (`CL, BR, AR, C0L`)

-- ============================================================================

private theorem scan_closes (sc : ScanMode) (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg
  (Fin 2) (Fin 6)}
    (hstep : cfg [target_tm]⊢⁺ scanCfg sc (encL_pair a (b % 2) (encRight L)) R) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases scan_general sc R a (b % 2) (encRight L) with hhalt | ⟨m_out, k_out, R_out, hstep2, _⟩
  · exact halts_or_stack_of_halts (halts_stepPlus hstep hhalt)
  · rw [← encRight_eq_encL_pair (a + k_out) b L] at hstep2
    exact
      ⟨_, stepPlus_trans hstep hstep2, Or.inl (modeCfg_in_stack m_out ((a + k_out, b) :: L) R_out)⟩

private theorem close_from_one_bot (sc : ScanMode) (b a_bot s_bot : ℕ) (L'' : List (ℕ × ℕ)) (R_sub
  : List ℕ)
    {cfg : Cfg (Fin 2) (Fin 6)}
    (hstep1 : cfg [target_tm]⊢⁺ scanCfg sc (encL_pair 0 (b % 2 + 2) (encRight ((a_bot,
      s_bot) :: L''))) R_sub) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rw [encRight_eq_encL_pair a_bot s_bot L''] at hstep1
  have hclean := scan_general sc R_sub 0 (b % 2 + 2) (encL_pair a_bot (s_bot % 2) (encRight L''))
  rcases cleanOut_pop (cleanOut_stepPlus hstep1 hclean) with hhalt |
    ⟨m_out, k_out, R_out, hstep_out, _⟩
  · exact halts_or_stack_of_halts hhalt
  · rw [← encRight_eq_encL_pair (a_bot + k_out) s_bot L''] at hstep_out
    exact ⟨_, hstep_out, Or.inl (modeCfg_in_stack m_out ((a_bot + k_out, s_bot) :: L'') R_out)⟩

private theorem mode_CL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | d'', c⟩, R'⟩
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_BR [(0, 0)] [(0, 0)], ?_, Or.inl ⟨.BR, [(0, 0)], [(0, 0)], rfl⟩⟩
      unfold cfg_CL cfg_BR
      rw [encRight_nil, encLeft_nil, encRight_zero_sep0, encRight_nil, encLeft_zero, encLeft_nil]
      execute 2
    · refine
        ⟨⟨some F,
          ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> default,
            ((encRight L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a))⟩⟩,
              ?_, Or.inr rfl⟩
      unfold cfg_CL
      rw [encLeft_nil, encRight_cons_simp a b L']
      execute 3
  · refine scan_closes .EL (R'.map Prod.fst) 0 0 L ?_
    dsimp only [cfg_CL, scanCfg]
    rw [encLeft_mod1 0 c R', encLeft_zero, encLeft_eq_encR R', encL_pair_zero_zero]
    execute 2
  · refine scan_closes .AL (R'.map Prod.fst) 0 0 L ?_
    dsimp only [cfg_CL, scanCfg]
    rw [encLeft_mod1 1 c R', encLeft_succ 0 0 R', encLeft_zero, encLeft_eq_encR R',
      encL_pair_zero_zero]
    execute 3
  · refine
      ⟨cfg_CL ((0, 0) :: L) ((d'', 0) :: R'), ?_, Or.inl ⟨.CL, (d'', 0) :: R', (0, 0) :: L, rfl⟩⟩
    unfold cfg_CL
    rw [encLeft_mod1 (d'' + 2) c R', encLeft_succ (d'' + 1) 0 R', encLeft_succ d'' 0 R',
      encRight_zero_sep0]
    execute 2

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨cfg_CL [(0, 0)] R, ?_, Or.inl ⟨.CL, R, [(0, 0)], rfl⟩⟩
    unfold cfg_BR cfg_CL
    rw [encRight_nil, encRight_zero_sep0, encRight_nil]
    execute 1
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_AR L' ((0, 0) :: R), ?_, Or.inl ⟨.AR, (0, 0) :: R, L', rfl⟩⟩
      unfold cfg_BR cfg_AR
      rw [encRight_mod2 0 b L', hb0, encRight_zero_sep0, encLeft_zero]
      execute 2
    · refine ⟨cfg_BR L' ((1, 0) :: R), ?_, Or.inl ⟨.BR, (1, 0) :: R, L', rfl⟩⟩
      unfold cfg_BR
      rw [encRight_mod2 0 b L', hb1, encRight_zero_sep1, encLeft_succ 0 0 R, encLeft_zero]
      execute 3
  · refine
      ⟨⟨some F,
        ⟨1, (0 : Fin 2) >> encLeft R,
          ((encRight L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a'))⟩⟩,
            ?_, Or.inr rfl⟩
    unfold cfg_BR
    rw [encRight_succ a' b L', encRight_cons_simp a' b L']
    execute 1

private theorem mode_AR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
    · refine scan_closes .EL [] 0 0 [(0, 0)] ?_
      dsimp only [cfg_AR, scanCfg]
      rw [encRight_nil, encLeft_nil, encL_pair_zero_zero, encRight_zero_sep0, encRight_nil,
        encR_nil]
      execute 4
    · refine scan_closes .AL (R'.map Prod.fst) 0 0 [(0, 0)] ?_
      dsimp only [cfg_AR, scanCfg]
      rw [encRight_nil, encLeft_mod1 0 c R', encLeft_zero, encLeft_eq_encR R', encL_pair_zero_zero,
        encRight_zero_sep0, encRight_nil]
      execute 5
    · refine
        ⟨cfg_CL [(0, 0), (0, 0)] ((d', 0) :: R'), ?_, Or.inl
          ⟨.CL, (d', 0) :: R', [(0, 0), (0, 0)], rfl⟩⟩
      unfold cfg_AR cfg_CL
      rw [encRight_nil, encLeft_mod1 (d' + 1) c R', encLeft_succ d' 0 R', encRight_zero_sep0,
        encRight_zero_sep0, encRight_nil]
      execute 4
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.C0L, (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), L', rfl⟩⟩
      unfold cfg_AR cfg_C0L
      rw [encRight_mod2 0 b L', hb0, encRight_zero_sep0, encLeft_eq_encR R, ← encR_eq_encLeft,
        ← encR_cons_one]
      execute 2
    · refine ⟨cfg_BR L' ((0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.BR, (0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), L', rfl⟩⟩
      unfold cfg_AR cfg_BR
      rw [encRight_mod2 0 b L', hb1, encRight_zero_sep1, encLeft_zero, encLeft_eq_encR R,
        ← encR_eq_encLeft, ← encR_cons_one]
      execute 3
  · rcases L' with _ | ⟨⟨a_bot, s_bot⟩, L''⟩
    · refine ⟨cfg_CL [] ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        Or.inl ⟨.CL, (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), [], rfl⟩⟩
      unfold cfg_AR cfg_CL
      rw [encRight_eq_encL_pair 1 b [], encL_pair_one_s, encRight_nil, pow_zero_append_default,
          encLeft_eq_encR R, ← encR_eq_encLeft, ← encR_cons_one]
      execute 2
    · rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
      · refine close_from_one_bot .EL b a_bot s_bot L'' [] ?_
        dsimp only [cfg_AR, scanCfg]
        rw [encRight_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2, encLeft_nil,
          encR_nil]
        execute 4
      · refine close_from_one_bot .AL b a_bot s_bot L'' (R'.map Prod.fst) ?_
        dsimp only [cfg_AR, scanCfg]
        rw [encRight_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2,
            encLeft_mod1 0 c R', encLeft_zero, encLeft_eq_encR R']
        execute 5
      · refine close_from_one_bot .CL b a_bot s_bot L'' (d' :: R'.map Prod.fst) ?_
        dsimp only [cfg_AR, scanCfg]
        rw [encRight_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2,
            encLeft_mod1 (d' + 1) c R', encLeft_succ d' 0 R', encLeft_eq_encR ((d', 0) :: R'),
              List.map_cons]
        execute 4
  · rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
    · refine scan_closes .EL [] 0 1 ((a', b) :: L') ?_
      dsimp only [cfg_AR, scanCfg]
      rw [encRight_succ (a' + 1) b L', encRight_succ a' b L', encL_pair_zero_one, encLeft_nil,
        encR_nil]
      execute 4
    · refine scan_closes .AL (R'.map Prod.fst) 0 1 ((a', b) :: L') ?_
      dsimp only [cfg_AR, scanCfg]
      rw [encRight_succ (a' + 1) b L', encRight_succ a' b L', encL_pair_zero_one,
          encLeft_mod1 0 c R', encLeft_zero, encLeft_eq_encR R']
      execute 5
    · refine
        ⟨cfg_CL ((0, 1) :: (a', b) :: L') ((d', 0) :: R'), ?_, Or.inl
          ⟨.CL, (d', 0) :: R', (0, 1) :: (a', b) :: L', rfl⟩⟩
      unfold cfg_AR cfg_CL
      rw [encRight_succ (a' + 1) b L', encRight_succ a' b L', encRight_zero_sep1,
          encLeft_mod1 (d' + 1) c R', encLeft_succ d' 0 R']
      execute 4

private theorem mode_C0L_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · refine scan_closes .EL (R.map Prod.fst) 0 0 [(0, 0)] ?_
    dsimp only [cfg_C0L, scanCfg]
    rw [encRight_nil, encLeft_eq_encR R, encL_pair_zero_zero, encRight_zero_sep0, encRight_nil]
    execute 4
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((0, 0) :: R), ?_, Or.inl ⟨.C0L, (0, 0) :: R, L', rfl⟩⟩
      unfold cfg_C0L
      rw [encRight_mod2 0 b L', hb0, encRight_zero_sep0, encLeft_zero]
      execute 2
    · refine ⟨cfg_BR L' ((0, 0) :: (0, 0) :: R), ?_, Or.inl ⟨.BR, (0, 0) :: (0, 0) :: R, L', rfl⟩⟩
      unfold cfg_C0L cfg_BR
      rw [encRight_mod2 0 b L', hb1, encRight_zero_sep1, encLeft_zero, encLeft_zero]
      execute 3
  · rcases L' with _ | ⟨⟨a_bot, s_bot⟩, L''⟩
    · refine ⟨cfg_CL [] ((0, 0) :: R), ?_, Or.inl ⟨.CL, (0, 0) :: R, [], rfl⟩⟩
      unfold cfg_C0L cfg_CL
      rw [encRight_eq_encL_pair 1 b [], encL_pair_one_s, encRight_nil, pow_zero_append_default,
        encLeft_zero]
      execute 2
    · refine close_from_one_bot .EL b a_bot s_bot L'' (R.map Prod.fst) ?_
      dsimp only [cfg_C0L, scanCfg]
      rw [encRight_eq_encL_pair 1 b _, encL_pair_one_s, encL_pair_zero_add2, encLeft_eq_encR R]
      execute 4
  · refine scan_closes .EL (R.map Prod.fst) 0 1 ((a', b) :: L') ?_
    dsimp only [cfg_C0L, scanCfg]
    rw [encRight_succ (a' + 1) b L', encRight_succ a' b L', encL_pair_zero_one, encLeft_eq_encR R]
    execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, R, L, rfl⟩
  cases m with
  | CL => exact mode_CL_closed L R
  | BR => exact mode_BR_closed L R
  | AR => exact mode_AR_closed L R
  | C0L => exact mode_C0L_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.C0L, [], [(1, 0), (0, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_C0L
  rw [encLeft_nil, encRight_succ 0 0 [(0, 0), (0, 0)], encRight_zero_sep0 [(0, 0), (0, 0)],
      encRight_zero_sep0 [(0, 0)], encRight_zero_sep0 [], encRight_nil]
  execute 15

-- ============================================================================

-- Audit Obligations for `IsStackCryptid`

-- ============================================================================

private theorem audit_encRight_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encRight ((a, b) :: L)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encLeft ((d, b) :: R)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' L''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' L''] at h1; contradiction
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1, encLeft_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encLeft_head d' b' R''] at h1; contradiction
  · rw [encLeft_succ, encLeft_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | CL => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AR => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | C0L => exact ⟨A, .id [0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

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
  ⟨[.CL, .BR, .AR, .C0L], by decide, fun m => by cases m <;> decide⟩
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
  refine Or.inr ⟨.BR, .AR, (0, 0), id, fun L => (0, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_BR cfg_AR
  rw [encRight_zero_sep0 (z :: R), encLeft_zero L]
  execute 2

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode,
    (1 : Fin 2),
    (0 : Fin 2),
    encLeft,
    encRight,
    evalStackCfg,
    IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl,
    rfl,
    audit_encLeft_head,
    audit_encRight_head,
    audit_encLeft_not_surjective,
    audit_encRight_not_surjective,
    audit_block_encoding,
    audit_modes_bounded,
    audit_valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

-- ============================================================================
-- Wave 15: Return-Mode Non-Halting Closures, Trajectory Shield, and Contractions
-- ============================================================================

private def HeadZero (L : List (ℕ × ℕ)) : Prop :=
  ∀ a b L', L = (a, b) :: L' → a = 0

private theorem mode_BR_headZero_nonhalting (L R : List (ℕ × ℕ)) (hL : HeadZero L) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · refine ⟨cfg_CL [(0, 0)] R, ?_, ⟨.CL, R, [(0, 0)], rfl⟩⟩
    unfold cfg_BR cfg_CL
    rw [encRight_nil, encRight_zero_sep0, encRight_nil]
    execute 1
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_AR L' ((0, 0) :: R), ?_, ⟨.AR, (0, 0) :: R, L', rfl⟩⟩
      unfold cfg_BR cfg_AR
      rw [encRight_mod2 0 b L', hb0, encRight_zero_sep0, encLeft_zero]
      execute 2
    · refine ⟨cfg_BR L' ((1, 0) :: R), ?_, ⟨.BR, (1, 0) :: R, L', rfl⟩⟩
      unfold cfg_BR
      rw [encRight_mod2 0 b L', hb1, encRight_zero_sep1, encLeft_succ 0 0 R, encLeft_zero]
      execute 3
  · exfalso
    have h0 := hL (a' + 1) b L' rfl
    omega

private theorem mode_AR_zero_or_single_one_nonhalting (b : ℕ) (L' R : List (ℕ × ℕ)) :
    (∃ cfg', ((cfg_AR ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') ∧
    (∃ cfg', ((cfg_AR [(1, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') := by
  refine ⟨?_, ?_⟩
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        ⟨.C0L, (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), L', rfl⟩⟩
      unfold cfg_AR cfg_C0L
      rw [encRight_mod2 0 b L', hb0, encRight_zero_sep0, encLeft_eq_encR R, ← encR_eq_encLeft,
        ← encR_cons_one]
      execute 2
    · refine ⟨cfg_BR L' ((0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
        ⟨.BR, (0, 0) :: (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), L', rfl⟩⟩
      unfold cfg_AR cfg_BR
      rw [encRight_mod2 0 b L', hb1, encRight_zero_sep1, encLeft_zero, encLeft_eq_encR R,
        ← encR_eq_encLeft, ← encR_cons_one]
      execute 3
  · refine ⟨cfg_CL [] ((bumpR (R.map Prod.fst)).map (fun d => (d, 0))), ?_,
      ⟨.CL, (bumpR (R.map Prod.fst)).map (fun d => (d, 0)), [], rfl⟩⟩
    unfold cfg_AR cfg_CL
    rw [encRight_eq_encL_pair 1 b [], encL_pair_one_s, encRight_nil, pow_zero_append_default,
        encLeft_eq_encR R, ← encR_eq_encLeft, ← encR_cons_one]
    execute 2

private theorem mode_C0L_zero_or_single_one_nonhalting (b : ℕ) (L' R : List (ℕ × ℕ)) :
    (∃ cfg', ((cfg_C0L ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') ∧
    (∃ cfg', ((cfg_C0L [(1, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') := by
  refine ⟨?_, ?_⟩
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_C0L L' ((0, 0) :: R), ?_, ⟨.C0L, (0, 0) :: R, L', rfl⟩⟩
      unfold cfg_C0L
      rw [encRight_mod2 0 b L', hb0, encRight_zero_sep0, encLeft_zero]
      execute 2
    · refine ⟨cfg_BR L' ((0, 0) :: (0, 0) :: R), ?_, ⟨.BR, (0, 0) :: (0, 0) :: R, L', rfl⟩⟩
      unfold cfg_C0L cfg_BR
      rw [encRight_mod2 0 b L', hb1, encRight_zero_sep1, encLeft_zero, encLeft_zero]
      execute 3
  · refine ⟨cfg_CL [] ((0, 0) :: R), ?_, ⟨.CL, (0, 0) :: R, [], rfl⟩⟩
    unfold cfg_C0L cfg_CL
    rw [encRight_eq_encL_pair 1 b [], encL_pair_one_s, encRight_nil, pow_zero_append_default,
      encLeft_zero]
    execute 2

private theorem replicate_cons_append {α : Type*} (k : ℕ) (x : α) (R : List α) :
    List.replicate k x ++ (x :: R) = List.replicate (k + 1) x ++ R := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (x :: ·) ih

private theorem c0l_zero_sep0_step (L R : List (ℕ × ℕ)) :
    ((cfg_C0L ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0L L ((0, 0) :: R)) := by
  unfold cfg_C0L
  rw [encRight_zero_sep0, encLeft_zero]
  execute 2

private theorem c0l_zero_sep0_drain (k : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_C0L (List.replicate k (0, 0) ++ L) R) [target_tm]⊢*
      cfg_C0L L (List.replicate k (0, 0) ++ R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 := c0l_zero_sep0_step (List.replicate k (0, 0) ++ L) R
    have h2 := ih ((0, 0) :: R)
    rw [replicate_cons_append k (0, 0) R] at h2
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)

private theorem br_zero_sep1_step (L R : List (ℕ × ℕ)) :
    ((cfg_BR ((0, 1) :: L) R) [target_tm]⊢⁺ cfg_BR L ((1, 0) :: R)) := by
  unfold cfg_BR
  rw [encRight_zero_sep1, encLeft_succ 0 0 R, encLeft_zero]
  execute 3

private theorem br_zero_sep1_drain (k : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_BR (List.replicate k (0, 1) ++ L) R) [target_tm]⊢*
      cfg_BR L (List.replicate k (1, 0) ++ R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 := br_zero_sep1_step (List.replicate k (0, 1) ++ L) R
    have h2 := ih ((1, 0) :: R)
    rw [replicate_cons_append k (1, 0) R] at h2
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)

private theorem cl_peel2_step (d : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_CL L ((d + 2, 0) :: R)) [target_tm]⊢⁺ cfg_CL ((0, 0) :: L) ((d, 0) :: R)) := by
  unfold cfg_CL
  rw [encLeft_succ (d + 1) 0 R, encLeft_succ d 0 R, encRight_zero_sep0]
  execute 2

private theorem cl_peel2_drain (k d : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_CL L ((d + 2 * k, 0) :: R)) [target_tm]⊢*
      cfg_CL (List.replicate k (0, 0) ++ L) ((d, 0) :: R)) := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega]
    have h1 := cl_peel2_step (d + 2 * k) L R
    have h2 := ih ((0, 0) :: L)
    rw [replicate_cons_append k (0, 0) L] at h2
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)

private def AllZeroSepL (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 = 0

private def zeroSepL (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (p.1, 0))

private theorem allZeroSepL_zeroSepL (L : List (ℕ × ℕ)) : AllZeroSepL (zeroSepL L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  rfl

private theorem encLeft_zeroSepL (L : List (ℕ × ℕ)) :
    encLeft (zeroSepL L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨d, b⟩
    change encLeft ((d, 0) :: zeroSepL L') = encLeft ((d, b) :: L')
    rw [encLeft_mod1 d b L', encLeft_cons, encLeft_cons, ih]

private theorem evalStackCfg_zeroSepL (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (zeroSepL L) R = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_CL, cfg_BR, cfg_AR, cfg_C0L, encLeft_zeroSepL]

private def ValidStack781 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, AllZeroSepL L ∧ cfg = evalStackCfg m L R

private theorem validStack781_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack781 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem validStack781_iff_isInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) :
    ValidStack781 cfg ↔ IsInStackSystem cfg := by
  refine ⟨validStack781_subset cfg, ?_⟩
  rintro ⟨m, L, R, rfl⟩
  exact ⟨m, zeroSepL L, R, allZeroSepL_zeroSepL L, (evalStackCfg_zeroSepL m L R).symm⟩

private theorem init_reaches_validStack781 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack781 cfg₀ := by
  obtain ⟨m, L, R, hstep, _⟩ := init_reaches_stack_system
  exact ⟨_, hstep, (validStack781_iff_isInStackSystem _).mpr ⟨m, L, R, rfl⟩⟩

private theorem validStack781_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack781 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack781 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hin | hnone⟩ := stack_system_closed cfg (validStack781_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl ((validStack781_iff_isInStackSystem cfg').mpr hin)⟩
  · exact ⟨cfg', hstep, Or.inr hnone⟩

private theorem mode_BR_succ_halts (a' b : ℕ) (L' R : List (ℕ × ℕ)) :
    Halts (cfg_BR ((a' + 1, b) :: L') R) := by
  refine
    ⟨⟨some F,
      ⟨1, (0 : Fin 2) >> encLeft R,
        ((encRight L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a'))⟩⟩,
          ?_, rfl⟩
  unfold cfg_BR
  rw [encRight_succ a' b L', encRight_cons_simp a' b L']
  execute 1

private theorem mode_CL_nonempty_nil_halts (a b : ℕ) (L' : List (ℕ × ℕ)) :
    Halts (cfg_CL ((a, b) :: L') []) := by
  refine
    ⟨⟨some F,
      ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> default,
        ((encRight L' <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ a))⟩⟩,
          ?_, rfl⟩
  unfold cfg_CL
  rw [encLeft_nil, encRight_cons_simp a b L']
  execute 3

private theorem mode_CL_nil_nil_step :
    ((cfg_CL [] []) [target_tm]⊢⁺ cfg_BR [(0, 0)] [(0, 0)]) := by
  unfold cfg_CL cfg_BR
  rw [encRight_nil, encLeft_nil, encRight_zero_sep0, encRight_nil, encLeft_zero, encLeft_nil]
  execute 2

private theorem mode_CL_single_one_halts (c : ℕ) (L : List (ℕ × ℕ)) :
    Halts (cfg_CL L [(1, c)]) := by
  have hstep : ((cfg_CL L [(1,
    c)]) [target_tm]⊢⁺ scanCfg .AL ((1 : Fin 2) >> (0 : Fin 2) >> encRight L) []) := by
    dsimp only [cfg_CL, scanCfg]
    rw [encLeft_mod1 1 c [], encLeft_succ 0 0 [], encLeft_zero, encLeft_nil, encR_nil]
    execute 3
  exact halts_stepPlus hstep (step_cr_nil ((0 : Fin 2) >> encRight L))

private theorem mode_AR_nil_single_zero_halts (c : ℕ) :
    Halts (cfg_AR [] [(0, c)]) := by
  have hstep : ((cfg_AR [] [(0,
    c)]) [target_tm]⊢⁺ scanCfg .AL ((1 : Fin 2) >> (0 : Fin 2) >> encRight [(0, 0)]) []) := by
    dsimp only [cfg_AR, scanCfg]
    rw [encRight_nil, encLeft_mod1 0 c [], encLeft_zero, encLeft_nil, encR_nil, encRight_zero_sep0,
      encRight_nil]
    execute 5
  exact halts_stepPlus hstep (step_cr_nil ((0 : Fin 2) >> encRight [(0, 0)]))

private theorem mode_BR_zero_zero_nil_halts :
    Halts (cfg_BR [(0, 0)] []) := by
  have hstep : ((cfg_BR [(0, 0)] []) [target_tm]⊢⁺ cfg_AR [] [(0, 0)]) := by
    unfold cfg_BR cfg_AR
    rw [encRight_zero_sep0, encLeft_zero]
    execute 2
  exact halts_stepPlus hstep (mode_AR_nil_single_zero_halts 0)

private theorem mode_AR_nil_add1_step (d' c : ℕ) (R' : List (ℕ × ℕ)) :
    ((cfg_AR [] ((d' + 1, c) :: R')) [target_tm]⊢⁺ cfg_CL [(0, 0), (0, 0)] ((d', 0) :: R')) := by
  unfold cfg_AR cfg_CL
  rw [encRight_nil, encLeft_mod1 (d' + 1) c R', encLeft_succ d' 0 R', encRight_zero_sep0,
    encRight_zero_sep0, encRight_nil]
  execute 4

private theorem mode_AR_succ2_add1_step (a' b d' c : ℕ) (L' R' : List (ℕ × ℕ)) :
    ((cfg_AR ((a' + 2, b) :: L') ((d' + 1, c) :: R')) [target_tm]⊢⁺ cfg_CL ((0, 1) :: (a',
      b) :: L') ((d', 0) :: R')) := by
  unfold cfg_AR cfg_CL
  rw [encRight_succ (a' + 1) b L', encRight_succ a' b L', encRight_zero_sep1,
      encLeft_mod1 (d' + 1) c R', encLeft_succ d' 0 R']
  execute 4

end BusyBeaver.M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH
