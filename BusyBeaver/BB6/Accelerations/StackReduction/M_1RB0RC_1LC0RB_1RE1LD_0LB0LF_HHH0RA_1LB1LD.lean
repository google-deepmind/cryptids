/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`.

Five-mode bounded-digit (`d <= 3`) stack counter closed under token sweeps and peel loops
(`tok_ER_ones_sweep`, `tok_CL_ones_sweep`, `tok_DL_peel2_loop`, `bl_peel_step`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
private def E : Fin 6 := 4
private def F : Fin 6 := 5

open BusyBeaver.PairStack Counter

local macro "normalize" : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "normalize_at" h:ident : tactic => `(tactic| (
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one] at $h:ident))
local macro "walk" t:term : tactic => `(tactic| (
  (first | refine stepStar_trans $t ?_ | refine stepStar_stepPlus_stepPlus $t ?_)
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
      pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
        zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
          Nat.mul_one]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list, cons_append_list,
        ones_append_cons_one, zeros_append_cons_zero, pow_append_pow, zeros_append_default,
          Nat.mul_zero, Nat.mul_add, Nat.mul_one]))

-- ============================================================================
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 1;
-- right: stride 1, offset 1, maxSep 1)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl

private theorem encLeft_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 1) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod1 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 1) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one, multiStep_zero,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  try rfl))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_BL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{B}} (encRight R)

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_AR_0_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([0] +> encLeft L) {{A}}> (encRight R)

private def cfg_CL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_DL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private inductive StackMode
  | BL_n_n
  | BR_n_n
  | AR_0_n
  | CL_n_n
  | DL_n_n
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BL_n_n, L, R => cfg_BL_n_n L R
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .AR_0_n, L, R => cfg_AR_0_n L R
  | .CL_n_n, L, R => cfg_CL_n_n L R
  | .DL_n_n, L, R => cfg_DL_n_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Inner Token-Stack System for
-- ============================================================================

private def cfg_BR_00_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) {{B}}> (encRight R)

private def cfg_CB_00_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R⟩⟩

private def encTokens : List ℕ → List (ℕ × ℕ) → ListBlank (Fin 2)
  | [], L3 => encLeft L3
  | k :: K, L3 => (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encTokens K L3)

@[simp] private theorem encTokens_nil (L3 : List (ℕ × ℕ)) : encTokens [] L3 = encLeft L3 := rfl
@[simp] private theorem encTokens_zero (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    encTokens (0 :: K) L3 = (0 : Fin 2) >> encTokens K L3 := rfl
@[simp] private theorem encTokens_succ (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    encTokens ((k + 1) :: K) L3 = (1 : Fin 2) >> encTokens (k :: K) L3 := by
  simp only [encTokens, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private def encRightNat : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: R => (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRightNat R)

@[simp] private theorem encRightNat_nil : encRightNat [] = default := rfl
@[simp] private theorem encRightNat_zero (R : List ℕ) :
    encRightNat (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRightNat R := rfl
@[simp] private theorem encRightNat_succ (a : ℕ) (R : List ℕ) :
    encRightNat ((a + 1) :: R) = (1 : Fin 2) >> encRightNat (a :: R) := by
  simp only [encRightNat, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private theorem encRight_eq_nat (R : List (ℕ × ℕ)) : encRight R = encRightNat (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨a, b⟩
    rw [encRight_mod1 a b R, Nat.mod_one b, encRight_run_s0 a R, ih]
    rfl

private theorem encRightNat_eq (R : List ℕ) : encRightNat R = encRight (R.map (fun x => (x,
  0))) := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    simp only [List.map_cons, encRightNat, ih, encRight_run_s0]

private def bumpHeadNat : List ℕ → List ℕ
  | [] => [0]
  | b :: R => (b + 1) :: R

private theorem encRightNat_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encRightNat R = encRightNat (bumpHeadNat R) := by
  rcases R with _ | ⟨b, R'⟩ <;> simp [bumpHeadNat]

local macro "tstep" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [encTokens_nil, encTokens_zero, encTokens_succ, encRightNat_nil, encRightNat_zero,
    encRightNat_succ, listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, encTokens_nil, encTokens_zero, encTokens_succ,
    encRightNat_nil, encRightNat_zero, encRightNat_succ, listblank_append_cons,
      listblank_append_nil, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head,
        default_tail, zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list,
          cons_append_list, ones_append_cons_one, zeros_append_cons_zero, pow_append_pow,
            zeros_append_default, Nat.mul_zero, Nat.mul_add, Nat.mul_one]))

local macro "tfinish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encTokens_nil, encTokens_zero, encTokens_succ, encRightNat_nil, encRightNat_zero,
    encRightNat_succ, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
      multiStep_zero, listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
          pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
            zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
              Nat.mul_one]
  try rfl))

local macro "texecute" n:num : tactic => `(tactic| (
  iterate $n tstep
  tfinish))

private def tok_ER (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encTokens K L3) {{E}}> (encRightNat R)

private def tok_BR (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encTokens K L3) {{B}}> (encRightNat R)

private def tok_CL (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encTokens K L3) <{{C}} (encRightNat R)

private def tok_DL (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encTokens K L3) <{{D}} (encRightNat R)

-- Atomic Step Lemmas for tok_ER
private theorem tok_ER_nil_isNone (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (step target_tm (tok_ER K L3 [])).isNone := rfl

private theorem tok_ER_0 (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) :
    (tok_ER K L3 (0 :: R1)) [target_tm]⊢⁺ tok_BR (1 :: K) L3 R1 := by
  unfold tok_ER tok_BR; texecute 2

private theorem tok_ER_1 (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) :
    (tok_ER K L3 (1 :: R1)) [target_tm]⊢⁺ tok_ER (1 :: 0 :: K) L3 R1 := by
  unfold tok_ER; texecute 3

private theorem tok_ER_add2 (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_ER K L3 ((a + 2) :: R1)) [target_tm]⊢⁺ tok_CL K L3 (0 :: a :: R1) := by
  unfold tok_ER tok_CL
  rw [encRightNat_succ (a + 1) R1, encRightNat_succ a R1, encRightNat_zero (a :: R1),
    show encRightNat (a :: R1) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
      ((0 : Fin 2) >> encRightNat R1) from rfl]
  texecute 5

-- Atomic Step Lemmas for tok_BR
private theorem tok_BR_nil (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_BR K L3 []) [target_tm]⊢⁺ tok_CL K L3 [0] := by
  unfold tok_BR tok_CL; texecute 1

private theorem tok_BR_0 (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) :
    (tok_BR K L3 (0 :: R1)) [target_tm]⊢⁺ tok_CL (0 :: K) L3 (bumpHeadNat R1) := by
  unfold tok_BR tok_CL
  rw [← encRightNat_cons_one R1]
  texecute 2

private theorem tok_BR_succ (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_BR K L3 ((a + 1) :: R1)) [target_tm]⊢⁺ tok_BR (0 :: K) L3 (a :: R1) := by
  unfold tok_BR; texecute 1

-- Atomic Step Lemmas for tok_CL
private theorem tok_CL_nil_exit (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    tok_CL [] L3 R = cfg_CL_n_n L3 (R.map (fun x => (x, 0))) := by
  unfold tok_CL cfg_CL_n_n
  rw [encTokens_nil, encRightNat_eq]

private theorem tok_CL_single_succ_exit (k : ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    tok_CL [k + 1] L3 R = cfg_CL_n_n ((k, 0) :: L3) (R.map (fun x => (x, 0))) := by
  unfold tok_CL cfg_CL_n_n
  rw [encLeft_run_s0 k L3, ← encRightNat_eq R]
  rfl

private theorem tok_CL_0_cons (k1 : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    (tok_CL (0 :: k1 :: K2) L3 R) [target_tm]⊢⁺ tok_ER ((k1 + 1) :: K2) L3 R := by
  unfold tok_CL tok_ER; texecute 1

private theorem tok_CL_succ (k0 : ℕ) (K1 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL ((k0 + 1) :: K1) L3 (a :: R1)) [target_tm]⊢⁺ tok_DL (k0 :: K1) L3 ((a + 1) :: R1) := by
  unfold tok_CL tok_DL; texecute 1

-- Atomic Step Lemmas for tok_DL
private theorem tok_DL_add2 (k : ℕ) (K1 : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R1 : List ℕ) :
    (tok_DL ((k + 2) :: K1) L3 (b :: R1)) [target_tm]⊢⁺ tok_DL (k :: K1) L3 (0 :: b :: R1) := by
  unfold tok_DL; texecute 2

private theorem tok_DL_0_succ (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R1 : List ℕ) :
    (tok_DL (0 :: (m + 1) :: K2) L3 (b :: R1)) [target_tm]⊢⁺ tok_ER ((m + 1) :: K2) L3 ((b + 1) ::
      R1) := by
  unfold tok_DL tok_ER; texecute 4

-- Direct CL transitions for small tokens (k0 = 1, 2)
private theorem tok_CL_1_0 (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (1 :: 0 :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL K2 L3 (0 :: (a + 1) :: R1) := by
  unfold tok_CL; texecute 3

private theorem tok_CL_1_succ (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (1 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_ER ((m + 1) :: K2) L3 ((a + 2) ::
      R1) := by
  unfold tok_CL tok_ER; texecute 5

private theorem tok_CL_2_0 (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (2 :: 0 :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL K2 L3 (1 :: (a + 1) :: R1) := by
  unfold tok_CL; texecute 4

private theorem tok_CL_2_succ (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (2 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_ER (1 :: m :: K2) L3 ((a + 2) ::
      R1) := by
  unfold tok_CL tok_ER; texecute 7

-- Direct CL exits for [0] and [0, 0]
private theorem tok_CL_0_single_zero (L3 : List (ℕ × ℕ)) (R1 : List ℕ) :
    (tok_CL [0] L3 (0 :: R1)) [target_tm]⊢⁺
      cfg_BR_n_n ((0, 0) :: bumpHead L3) (R1.map (fun x => (x, 0))) := by
  unfold tok_CL cfg_BR_n_n
  rw [encTokens_zero, encTokens_nil, encRightNat_zero R1, encRightNat_eq R1,
    encLeft_d0_s0 (bumpHead L3), ← encLeft_cons_one L3]
  iterate 3 step
  finish

private theorem tok_CL_1_succ_cl (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (1 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL ((m + 1) :: K2) L3 (0 :: a ::
      R1) :=
  stepPlus_trans (tok_CL_1_succ m K2 L3 a R1) (tok_ER_add2 ((m + 1) :: K2) L3 a R1)

private theorem tok_CL_2_succ_cl (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (2 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL (1 :: m :: K2) L3 (0 :: a ::
      R1) :=
  stepPlus_trans (tok_CL_2_succ m K2 L3 a R1) (tok_ER_add2 (1 :: m :: K2) L3 a R1)

private theorem tok_CL_3_succ_er (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    (tok_CL (3 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺
      tok_ER (1 :: 0 :: (m + 1) :: K2) L3 ((a + 1) :: R1) :=
  stepPlus_trans (tok_CL_succ 2 ((m + 1) :: K2) L3 a R1)
    (stepPlus_trans (tok_DL_add2 0 ((m + 1) :: K2) L3 (a + 1) R1)
      (stepPlus_trans (tok_DL_0_succ m K2 L3 0 ((a + 1) :: R1))
        (tok_ER_1 ((m + 1) :: K2) L3 ((a + 1) :: R1))))

private def pushZeros : ℕ → List ℕ → List ℕ
  | 0, K => K
  | m + 1, K => 0 :: pushZeros m K

@[simp] private theorem pushZeros_zero (K : List ℕ) : pushZeros 0 K = K := rfl
@[simp] private theorem pushZeros_succ (m : ℕ) (K : List ℕ) : pushZeros (m + 1) K = 0 :: pushZeros
  m K := rfl

private theorem pushZeros_zero_right (m : ℕ) (K : List ℕ) : pushZeros m (0 :: K) = pushZeros (m +
  1) K := by
  induction m with
  | zero => rfl
  | succ m' ih => simp only [pushZeros_succ, ih]

private theorem tok_BR_drain (a : ℕ) : ∀ (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ),
    (tok_BR K L3 (a :: R1)) [target_tm]⊢⁺ tok_CL (pushZeros (a + 1) K) L3 (bumpHeadNat R1) := by
  induction a with
  | zero =>
    intro K L3 R1
    exact tok_BR_0 K L3 R1
  | succ a' ih =>
    intro K L3 R1
    have h1 := tok_BR_succ K L3 a' R1
    have h2 := ih (0 :: K) L3 R1
    rw [pushZeros_zero_right (a' + 1) K] at h2
    exact stepPlus_trans h1 h2

-- Entry Lemmas from cfg_CB_00_n and cfg_BR_00_n
private theorem cfg_CB_00_n_step (L R3 : List (ℕ × ℕ)) :
    (cfg_CB_00_n L R3) [target_tm]⊢⁺ tok_ER [1, 0] L (R3.map Prod.fst) := by
  unfold cfg_CB_00_n tok_ER
  rw [encRight_eq_nat R3]
  texecute 1

-- Unconditional ER / CL helper lemmas
private theorem tok_ER_1_nil (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    ∃ cfg_, ((tok_ER K L3 [1]) [target_tm]⊢⁺ cfg_) ∧ (step target_tm cfg_).isNone :=
  ⟨tok_ER (1 :: 0 :: K) L3 [], tok_ER_1 K L3 [], tok_ER_nil_isNone (1 :: 0 :: K) L3⟩

private theorem tok_ER_single_zero (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_ER ((p + 1) :: K2) L3 [0]) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 [0, 0] :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 [])
    (stepPlus_trans (tok_BR_nil (1 :: (p + 1) :: K2) L3)
      (tok_CL_1_succ_cl p K2 L3 0 []))

private theorem tok_ER_0_1_to_er (q : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (R1p : List ℕ) :
    (tok_ER ((q + 1) :: K2) L3 (0 :: 1 :: R1p)) [target_tm]⊢⁺
    tok_ER (1 :: 1 :: (q + 1) :: K2) L3 (bumpHeadNat R1p) :=
  stepPlus_trans (tok_ER_0 ((q + 1) :: K2) L3 (1 :: R1p))
    (stepPlus_trans (tok_BR_succ (1 :: (q + 1) :: K2) L3 0 R1p)
      (stepPlus_trans (tok_BR_0 (0 :: 1 :: (q + 1) :: K2) L3 R1p)
        (tok_CL_0_cons 0 (1 :: (q + 1) :: K2) L3 (bumpHeadNat R1p))))

private theorem tok_ER_0_0_nil (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_ER ((p + 1) :: K2) L3 [0, 0]) [target_tm]⊢⁺
    tok_CL (1 :: p :: K2) L3 [0, 0, 0] :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 [0])
    (stepPlus_trans (tok_BR_0 (1 :: (p + 1) :: K2) L3 [])
      (stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 [0])
        (stepPlus_trans (tok_ER_single_zero 1 ((p + 1) :: K2) L3)
          (tok_CL_2_succ_cl p K2 L3 0 [0]))))

private theorem tok_ER_0_1_nil (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_ER ((p + 1) :: K2) L3 [0, 1]) [target_tm]⊢⁺
    tok_CL ((p + 1) :: K2) L3 [0, 0, 0, 0] :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 [1])
    (stepPlus_trans (tok_BR_succ (1 :: (p + 1) :: K2) L3 0 [])
      (stepPlus_trans (tok_BR_0 (0 :: 1 :: (p + 1) :: K2) L3 [])
        (stepPlus_trans (tok_CL_0_cons 0 (1 :: (p + 1) :: K2) L3 [0])
          (stepPlus_trans (tok_ER_single_zero 0 (1 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_1_succ_cl 0 ((p + 1) :: K2) L3 0 [0])
              (tok_CL_1_succ_cl p K2 L3 0 [0, 0]))))))

private theorem tok_ER_0_0_succ (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (d : ℕ) (R3 : List ℕ) :
    (tok_ER ((p + 1) :: K2) L3 (0 :: 0 :: (d + 1) :: R3)) [target_tm]⊢⁺
    tok_CL (1 :: p :: K2) L3 (0 :: 0 :: d :: R3) :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 (0 :: (d + 1) :: R3))
    (stepPlus_trans (tok_BR_0 (1 :: (p + 1) :: K2) L3 ((d + 1) :: R3))
      (stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 ((d + 2) :: R3))
        (stepPlus_trans (tok_ER_add2 (2 :: (p + 1) :: K2) L3 d R3)
          (tok_CL_2_succ_cl p K2 L3 0 (d :: R3)))))

private theorem tok_ER_0_1_succ (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (d : ℕ) (R3 : List ℕ) :
    (tok_ER ((p + 1) :: K2) L3 (0 :: 1 :: (d + 1) :: R3)) [target_tm]⊢⁺
    tok_CL ((p + 1) :: K2) L3 (0 :: 0 :: 0 :: d :: R3) :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 (1 :: (d + 1) :: R3))
    (stepPlus_trans (tok_BR_succ (1 :: (p + 1) :: K2) L3 0 ((d + 1) :: R3))
      (stepPlus_trans (tok_BR_0 (0 :: 1 :: (p + 1) :: K2) L3 ((d + 1) :: R3))
        (stepPlus_trans (tok_CL_0_cons 0 (1 :: (p + 1) :: K2) L3 ((d + 2) :: R3))
          (stepPlus_trans (tok_ER_add2 (1 :: 1 :: (p + 1) :: K2) L3 d R3)
            (stepPlus_trans (tok_CL_1_succ_cl 0 ((p + 1) :: K2) L3 0 (d :: R3))
              (tok_CL_1_succ_cl p K2 L3 0 (0 :: d :: R3)))))))

private theorem tok_ER_0_2_succ (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (d : ℕ) (R3 : List ℕ) :
    (tok_ER ((p + 1) :: K2) L3 (0 :: 2 :: (d + 1) :: R3)) [target_tm]⊢⁺
    tok_CL ((p + 1) :: K2) L3 (0 :: 0 :: 1 :: d :: R3) :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 (2 :: (d + 1) :: R3))
    (stepPlus_trans (tok_BR_succ (1 :: (p + 1) :: K2) L3 1 ((d + 1) :: R3))
      (stepPlus_trans (tok_BR_succ (0 :: 1 :: (p + 1) :: K2) L3 0 ((d + 1) :: R3))
        (stepPlus_trans (tok_BR_0 (0 :: 0 :: 1 :: (p + 1) :: K2) L3 ((d + 1) :: R3))
          (stepPlus_trans (tok_CL_0_cons 0 (0 :: 1 :: (p + 1) :: K2) L3 ((d + 2) :: R3))
            (stepPlus_trans (tok_ER_add2 (1 :: 0 :: 1 :: (p + 1) :: K2) L3 d R3)
              (stepPlus_trans (tok_CL_1_0 (1 :: (p + 1) :: K2) L3 0 (d :: R3))
                (tok_CL_1_succ_cl p K2 L3 0 (1 :: d :: R3))))))))

private theorem tok_ER_1_0_nil (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_ER ((p + 1) :: K2) L3 [1, 0]) [target_tm]⊢⁺
    tok_CL ((p + 1) :: K2) L3 [0, 1, 0] :=
  stepPlus_trans (tok_ER_1 ((p + 1) :: K2) L3 [0])
    (stepPlus_trans (tok_ER_single_zero 0 (0 :: (p + 1) :: K2) L3)
      (tok_CL_1_0 ((p + 1) :: K2) L3 0 [0]))

private theorem tok_ER_0_2_nil (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_ER ((p + 1) :: K2) L3 [0, 2]) [target_tm]⊢⁺
    tok_CL ((p + 1) :: K2) L3 [0, 0, 1, 0] :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 [2])
    (stepPlus_trans (tok_BR_succ (1 :: (p + 1) :: K2) L3 1 [])
      (stepPlus_trans (tok_BR_succ (0 :: 1 :: (p + 1) :: K2) L3 0 [])
        (stepPlus_trans (tok_BR_0 (0 :: 0 :: 1 :: (p + 1) :: K2) L3 [])
          (stepPlus_trans (tok_CL_0_cons 0 (0 :: 1 :: (p + 1) :: K2) L3 [0])
            (stepPlus_trans (tok_ER_single_zero 0 (0 :: 1 :: (p + 1) :: K2) L3)
              (stepPlus_trans (tok_CL_1_0 (1 :: (p + 1) :: K2) L3 0 [0])
                (tok_CL_1_succ_cl p K2 L3 0 [1, 0])))))))

private theorem tok_ER_0_add3_succ (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (b d : ℕ) (R3 : List
  ℕ) :
    (tok_ER ((p + 1) :: K2) L3 (0 :: (b + 3) :: (d + 1) :: R3)) [target_tm]⊢⁺
    tok_CL (pushZeros (b + 1) (1 :: (p + 1) :: K2)) L3 (0 :: 1 :: d :: R3) :=
  stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 ((b + 3) :: (d + 1) :: R3))
    (stepPlus_trans (tok_BR_drain (b + 3) (1 :: (p + 1) :: K2) L3 ((d + 1) :: R3))
      (stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros (b + 1) (1 :: (p + 1) :: K2)) L3 ((d + 2) ::
        R3))
        (stepPlus_trans (tok_ER_add2 (1 :: 0 :: pushZeros (b + 1) (1 :: (p + 1) :: K2)) L3 d R3)
          (tok_CL_1_0 (pushZeros (b + 1) (1 :: (p + 1) :: K2)) L3 0 (d :: R3)))))

private def wTok : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | b + 3 => 20 * (b + 1)

private def wList : List ℕ → ℕ
  | [] => 0
  | [a] => wTok a + (if a = 0 then 0 else 1)
  | a :: b :: R => wTok a + wList (b :: R)

@[simp] private theorem wTok_zero : wTok 0 = 2 := rfl
@[simp] private theorem wTok_one : wTok 1 = 1 := rfl
@[simp] private theorem wTok_two : wTok 2 = 0 := rfl
@[simp] private theorem wTok_add3 (b : ℕ) : wTok (b + 3) = 20 * (b + 1) := rfl
@[simp] private theorem wList_nil : wList [] = 0 := rfl
@[simp] private theorem wList_single_zero : wList [0] = 2 := rfl
@[simp] private theorem wList_single_succ (a : ℕ) : wList [a + 1] = wTok (a + 1) + 1 := rfl
@[simp] private theorem wList_zero_cons (R : List ℕ) : wList (0 :: R) = 2 + wList R := by
  rcases R with _ | ⟨b, R1⟩ <;> rfl

@[simp] private theorem wList_one_cons (b : ℕ) (R : List ℕ) : wList (1 :: b :: R) = 1 + wList (b ::
  R) := rfl
@[simp] private theorem wList_zero_add_one_cons (b : ℕ) (R : List ℕ) : wList ((0 + 1) :: b :: R) =
  1 + wList (b :: R) := rfl
@[simp] private theorem wList_two_cons (b : ℕ) (R : List ℕ) : wList (2 :: b :: R) = wList (b :: R)
  := by
  change 0 + wList (b :: R) = wList (b :: R); omega
@[simp] private theorem wList_zero_add_two_cons (b : ℕ) (R : List ℕ) : wList ((0 + 1 + 1) :: b ::
  R) = wList (b :: R) := by
  change 0 + wList (b :: R) = wList (b :: R); omega
@[simp] private theorem wList_add3_cons (b c : ℕ) (R : List ℕ) : wList ((b + 3) :: c :: R) = 20 *
  (b + 1) + wList (c :: R) := rfl
@[simp] private theorem wList_add111_cons (b c : ℕ) (R : List ℕ) : wList ((b + 1 + 1 + 1) :: c ::
  R) = 20 * (b + 1) + wList (c :: R) := rfl
@[simp] private theorem wList_zero_add3_nil (b : ℕ) : wList [0, b + 3] = 20 * (b + 1) + 3 := by
  change 2 + (20 * (b + 1) + 1) = 20 * (b + 1) + 3; omega
@[simp] private theorem wList_zero_add111_nil (b : ℕ) : wList [0,
  b + 1 + 1 + 1] = 20 * (b + 1) + 3 := by
  change 2 + (20 * (b + 1) + 1) = 20 * (b + 1) + 3; omega

@[simp] private theorem wList_single_add3 (b : ℕ) : wList [b + 3] = 20 * (b + 1) + 1 := rfl
@[simp] private theorem wList_single_add111 (b : ℕ) : wList [b + 1 + 1 + 1] = 20 * (b + 1) + 1 :=
  rfl

local macro "wsimp" : tactic => `(tactic| (
  try simp only [wList_zero_add3_nil, wList_zero_add111_nil, wList_single_add3, wList_single_add111,
    wList_zero_cons, wList_one_cons, wList_zero_add_one_cons, wList_two_cons,
      wList_zero_add_two_cons, wList_add3_cons, wList_add111_cons, wList_single_zero,
        wList_nil] at *))

private theorem wList_bump_cons (a' b' : ℕ) (R2' : List ℕ) (ha' : a' ≤ 1) :
    wList ((a' + 1) :: b' :: R2') + 1 = wList (a' :: b' :: R2') := by
  rcases a' with _ | ⟨_ | a2⟩
  · change (1 + wList (b' :: R2')) + 1 = 2 + wList (b' :: R2'); omega
  · change (0 + wList (b' :: R2')) + 1 = 1 + wList (b' :: R2'); omega
  · omega

private theorem wList_zero_succ_cons (a' b' : ℕ) (R2' : List ℕ) (ha' : a' ≤ 1) :
    wList (0 :: (a' + 1) :: b' :: R2') = wList (a' :: b' :: R2') + 1 := by
  have hb := wList_bump_cons a' b' R2' ha'
  wsimp; omega

private theorem wList_succ_ge (d : ℕ) (R3 : List ℕ) :
    wList (d :: R3) ≤ wList ((d + 1) :: R3) + 1 := by
  rcases R3 with _ | ⟨e, R4⟩
  · rcases d with _ | ⟨_ | ⟨_ | d3⟩⟩
    · decide
    · decide
    · decide
    · change 20 * (d3 + 1) + 1 ≤ 20 * (d3 + 1 + 1) + 1 + 1; omega
  · rcases d with _ | ⟨_ | ⟨_ | d3⟩⟩
    · change 2 + wList (e :: R4) ≤ 1 + wList (e :: R4) + 1; omega
    · change 1 + wList (e :: R4) ≤ 0 + wList (e :: R4) + 1; omega
    · change 0 + wList (e :: R4) ≤ 20 * (0 + 1) + wList (e :: R4) + 1; omega
    · change 20 * (d3 + 1) + wList (e :: R4) ≤ 20 * (d3 + 1 + 1) + wList (e :: R4) + 1; omega

private theorem wList_add2_ge (a : ℕ) (R1 : List ℕ) :
    wList (a :: R1) ≤ wList ((a + 2) :: R1) + 2 := by
  have h1 := wList_succ_ge a R1
  have h2 : wList ((a + 1) :: R1) ≤ wList ((a + 2) :: R1) + 1 := wList_succ_ge (a + 1) R1
  omega

private theorem wList_01d_le (d : ℕ) (R3 : List ℕ) :
    wList (0 :: 1 :: d :: R3) ≤ wList ((d + 1) :: R3) + 4 := by
  have h := wList_succ_ge d R3
  wsimp; omega

-- Exact wList bounds for EROutcome and CLZerosOutcome
private def EROutcome (R : List ℕ) : Prop :=
  (∀ p K2 L3, ∃ cfg_, ((tok_ER ((p + 1) :: K2) L3 R) [target_tm]⊢* cfg_) ∧
    (step target_tm cfg_).isNone) ∨
  (∃ a' b' R2', a' ≤ 1 ∧ wList (a' :: b' :: R2') ≤ wList R + 4 ∧
    ∀ p K2 L3,
      (tok_ER ((p + 1) :: K2) L3 R) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 (a' :: b' :: R2')) ∨
  (∃ a' R1', wList (a' :: R1') ≤ wList R + 3 ∧
    ∀ p K2 L3,
      (tok_ER ((p + 1) :: K2) L3 R) [target_tm]⊢⁺ tok_CL ((p + 2) :: K2) L3 (0 :: a' :: R1')) ∨
  (∃ a' b' R2', a' ≤ 1 ∧
    ((R = [0, 0] ∧ a' = 0 ∧ b' = 0 ∧ R2' = []) ∨ wList (a' :: b' :: R2') + 1 ≤ wList R) ∧
    ∀ p K2 L3,
      (tok_ER ((p + 1) :: K2) L3 R) [target_tm]⊢⁺ tok_CL (1 :: p :: K2) L3 (0 :: a' :: b' :: R2'))

private def CLZerosOutcome (m W : ℕ) (R_cur : List ℕ) : Prop :=
  (∀ p K2 L3, ∃ cfg_, ((tok_CL (pushZeros m (1 :: (p + 1) :: K2)) L3 R_cur) [target_tm]⊢* cfg_) ∧
    (step target_tm cfg_).isNone) ∨
  (∃ a' b' R2', a' ≤ 1 ∧ wList (a' :: b' :: R2') ≤ W + 4 ∧
    ∀ p K2 L3,
      (tok_CL (pushZeros m (1 :: (p + 1) :: K2)) L3 R_cur) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3
        (a' :: b' :: R2')) ∨
  (∃ a' b' R2', a' ≤ 1 ∧ wList (a' :: b' :: R2') + 1 ≤ W ∧
    ∀ p K2 L3,
      (tok_CL (pushZeros m (1 :: (p + 1) :: K2)) L3 R_cur) [target_tm]⊢⁺ tok_CL (1 :: p :: K2) L3
        (0 :: a' :: b' :: R2'))

private theorem cl001_step (n : ℕ) (ih_er : ∀ R : List ℕ, wList R < n → EROutcome R)
    (R_next : List ℕ) (h_lt : wList R_next < n) :
    (∀ q K2 L3, ∃ cfg_, ((tok_ER (1 :: 1 :: (q + 1) :: K2) L3 R_next) [target_tm]⊢* cfg_) ∧
      (step target_tm cfg_).isNone) ∨
    (∃ a_c b_c R_c, wList (a_c :: b_c :: R_c) ≤ wList R_next + 6 ∧
      ∀ q K2 L3,
        (tok_ER (1 :: 1 :: (q + 1) :: K2) L3 R_next) [target_tm]⊢⁺ tok_CL ((q + 1) :: K2) L3 (0 ::
          a_c :: b_c :: R_c)) := by
  rcases ih_er R_next h_lt with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', R1', hw, hout⟩ |
    ⟨a', b', R2', ha', hcases, hout⟩
  · exact Or.inl (fun q K2 L3 => hhalt 0 (1 :: (q + 1) :: K2) L3)
  · refine Or.inr ⟨0, a', b' :: R2', by wsimp; omega, fun q K2 L3 => ?_⟩
    exact stepPlus_trans (hout 0 (1 :: (q + 1) :: K2) L3)
      (stepPlus_trans (tok_CL_1_succ_cl 0 ((q + 1) :: K2) L3 a' (b' :: R2'))
        (tok_CL_1_succ_cl q K2 L3 0 (a' :: b' :: R2')))
  · refine Or.inr ⟨1, 0, a' :: R1', by wsimp; omega, fun q K2 L3 => ?_⟩
    exact stepPlus_trans (hout 0 (1 :: (q + 1) :: K2) L3)
      (stepPlus_trans (tok_CL_2_succ_cl 0 ((q + 1) :: K2) L3 0 (a' :: R1'))
        (tok_CL_1_0 ((q + 1) :: K2) L3 0 (0 :: a' :: R1')))
  · have hw' : wList (a' :: b' :: R2') ≤ wList R_next := by
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | hle <;> omega
    refine Or.inr ⟨0, 1, a' :: b' :: R2', by wsimp; omega, fun q K2 L3 => ?_⟩
    exact stepPlus_trans (hout 0 (1 :: (q + 1) :: K2) L3)
      (stepPlus_trans (tok_CL_1_0 (1 :: (q + 1) :: K2) L3 0 (a' :: b' :: R2'))
        (tok_CL_1_succ_cl q K2 L3 0 (1 :: a' :: b' :: R2')))

private theorem cl001_bump_step (n : ℕ) (ih_er : ∀ R : List ℕ, wList R < n → EROutcome R)
    (R_sub : List ℕ) (h_le_n : wList R_sub ≤ n)
    (a' b' : ℕ) (R2' : List ℕ) (ha' : a' ≤ 1)
    (hcases : (R_sub = [0, 0] ∧ a' = 0 ∧ b' = 0 ∧ R2' = []) ∨
      wList (a' :: b' :: R2') + 1 ≤ wList R_sub) :
    (∀ q K2 L3, ∃ cfg_,
      ((tok_ER (1 :: 1 :: (q + 1) :: K2) L3 ((a' + 1) :: b' :: R2')) [target_tm]⊢* cfg_) ∧
        (step target_tm cfg_).isNone) ∨
    (∃ a_c b_c R_c, wList (a_c :: b_c :: R_c) ≤ wList R_sub + 4 ∧
      ∀ q K2 L3,
        (tok_ER (1 :: 1 :: (q + 1) :: K2) L3 ((a' + 1) :: b' :: R2')) [target_tm]⊢⁺ tok_CL ((q + 1)
          :: K2) L3 (0 :: a_c :: b_c :: R_c)) := by
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | hle
  · refine Or.inr ⟨0, 0, [1, 0], by decide, fun q K2 L3 => ?_⟩
    exact stepPlus_trans (tok_ER_1_0_nil 0 (1 :: (q + 1) :: K2) L3)
      (stepPlus_trans (tok_CL_1_succ_cl 0 ((q + 1) :: K2) L3 0 [1, 0])
        (tok_CL_1_succ_cl q K2 L3 0 [0, 1, 0]))
  · have hbump := wList_bump_cons a' b' R2' ha'
    rcases cl001_step n ih_er ((a' + 1) :: b' :: R2') (by
      omega) with hhalt | ⟨a_c, b_c, R_c, hwc, houtc⟩
    · exact Or.inl hhalt
    · exact Or.inr ⟨a_c, b_c, R_c, by omega, houtc⟩

private theorem cl_zeros_drain_step (n : ℕ) (ih_er : ∀ R : List ℕ, wList R < n → EROutcome R)
    (W : ℕ) (hWn : W < n) (m : ℕ) :
    ∀ (R_cur : List ℕ), R_cur ≠ [] → wList R_cur + 5 * m ≤ W → CLZerosOutcome m W R_cur := by
  induction m using Nat.strong_induction_on with
  | h m ih_m =>
    intro R_cur hne hW
    rcases m with _ | m1
    · -- m = 0
      rcases R_cur with _ | ⟨a_cur, R_cur_tail⟩
      · contradiction
      · refine Or.inr (Or.inl ⟨0, a_cur, R_cur_tail, by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
        exact tok_CL_1_succ_cl p K2 L3 a_cur R_cur_tail
    · rcases m1 with _ | m2
      · -- m = 1
        have hlt_cur : wList R_cur < n := by omega
        rcases ih_er R_cur hlt_cur with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', R1', hw, hout⟩ |
          ⟨a', b', R2', ha', hcases, hout⟩
        · refine Or.inl (fun p K2 L3 => ?_)
          obtain ⟨cfg_, hst, his⟩ := hhalt 1 ((p + 1) :: K2) L3
          exact
            ⟨cfg_,
              stepStar_trans (stepPlus_stepStar (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)) hst,
                his⟩
        · refine Or.inr (Or.inr ⟨a', b', R2', ha', by omega, fun p K2 L3 => ?_⟩)
          exact stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
            (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
              (tok_CL_2_succ_cl p K2 L3 a' (b' :: R2')))
        · -- R_cur -> P2
          have hlt_r1p : wList (a' :: R1') < n := by omega
          rcases ih_er (a' :: R1') hlt_r1p with hhalt2 | ⟨a2, b2, R3', ha2, hw2, hout2⟩ |
            ⟨a2, R2', hw2, hout2⟩ | ⟨a2, b2, R3', ha2, hcases2, hout2⟩
          · refine Or.inl (fun p K2 L3 => ?_)
            obtain ⟨cfg_, hst, his⟩ := hhalt2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3
            have hpre := stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
              (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
                (stepPlus_trans (tok_CL_3_succ_er p K2 L3 0 (a' :: R1'))
                  (tok_ER_1 (1 :: 0 :: (p + 1) :: K2) L3 (a' :: R1'))))
            exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, his⟩
          · have hb := wList_bump_cons a2 b2 R3' ha2
            refine Or.inr (Or.inl
              ⟨0, 1, (a2 + 1) :: b2 :: R3', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
            exact stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
              (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
                (stepPlus_trans (tok_CL_3_succ_er p K2 L3 0 (a' :: R1'))
                  (stepPlus_trans (tok_ER_1 (1 :: 0 :: (p + 1) :: K2) L3 (a' :: R1'))
                    (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
                      (stepPlus_trans (tok_CL_1_0 (1 :: 0 :: (p + 1) :: K2) L3 a2 (b2 :: R3'))
                        (tok_CL_1_0 ((p + 1) :: K2) L3 0 ((a2 + 1) :: b2 :: R3')))))))
          · refine Or.inr (Or.inl
              ⟨0, 2, 1 :: a2 :: R2', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
            exact stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
              (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
                (stepPlus_trans (tok_CL_3_succ_er p K2 L3 0 (a' :: R1'))
                  (stepPlus_trans (tok_ER_1 (1 :: 0 :: (p + 1) :: K2) L3 (a' :: R1'))
                    (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
                      (stepPlus_trans (tok_CL_2_0 (1 :: 0 :: (p + 1) :: K2) L3 0 (a2 :: R2'))
                        (tok_CL_1_0 ((p + 1) :: K2) L3 1 (1 :: a2 :: R2')))))))
          · rcases cl001_bump_step n ih_er (a' :: R1') (by
              omega) a2 b2 R3' ha2 hcases2 with hhaltc | ⟨a_c, b_c, R_c, hwc, houtc⟩
            · refine Or.inl (fun p K2 L3 => ?_)
              obtain ⟨cfg_, hst, his⟩ := hhaltc 1 (0 :: (p + 1) :: K2) L3
              have hpre := stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
                (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
                  (stepPlus_trans (tok_CL_3_succ_er p K2 L3 0 (a' :: R1'))
                    (stepPlus_trans (tok_ER_1 (1 :: 0 :: (p + 1) :: K2) L3 (a' :: R1'))
                      (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
                        (stepPlus_trans (tok_CL_1_0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3 0 (a2 :: b2
                          :: R3'))
                          (stepPlus_trans (tok_CL_0_cons 1 (0 :: (p + 1) :: K2) L3 (0 :: 1 :: a2 ::
                            b2 :: R3'))
                            (tok_ER_0_1_to_er 1 (0 :: (p + 1) :: K2) L3 (a2 :: b2 :: R3'))))))))
              exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, his⟩
            · refine Or.inr (Or.inl
                ⟨1, 1, a_c :: b_c :: R_c, by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
                (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
                  (stepPlus_trans (tok_CL_3_succ_er p K2 L3 0 (a' :: R1'))
                    (stepPlus_trans (tok_ER_1 (1 :: 0 :: (p + 1) :: K2) L3 (a' :: R1'))
                      (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
                        (stepPlus_trans (tok_CL_1_0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3 0 (a2 :: b2
                          :: R3'))
                          (stepPlus_trans (tok_CL_0_cons 1 (0 :: (p + 1) :: K2) L3 (0 :: 1 :: a2 ::
                            b2 :: R3'))
                            (stepPlus_trans (tok_ER_0_1_to_er 1 (0 :: (p + 1) :: K2) L3 (a2 :: b2
                              :: R3'))
                              (stepPlus_trans (houtc 1 (0 :: (p + 1) :: K2) L3)
                                (tok_CL_2_0 ((p + 1) :: K2) L3 0 (a_c :: b_c :: R_c))))))))))
        · -- R_cur -> 1P
          have hw' : wList (a' :: b' :: R2') ≤ wList R_cur := by
            rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | hle <;> omega
          refine Or.inr (Or.inl
            ⟨0, 0, 0 :: a' :: b' :: R2', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
          exact stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 R_cur)
            (stepPlus_trans (hout 1 ((p + 1) :: K2) L3)
              (stepPlus_trans (tok_CL_1_succ_cl 0 ((p + 1) :: K2) L3 0 (a' :: b' :: R2'))
                (tok_CL_1_succ_cl p K2 L3 0 (0 :: a' :: b' :: R2'))))
      · rcases m2 with _ | m3
        · -- m = 2
          rcases cl001_step n ih_er R_cur (by omega) with hhalt | ⟨a_c, b_c, R_c, hwc, houtc⟩
          · refine Or.inl (fun p K2 L3 => ?_)
            obtain ⟨cfg_, hst, his⟩ := hhalt p K2 L3
            exact
              ⟨cfg_,
                stepStar_trans (stepPlus_stepStar (tok_CL_0_cons 0 (1 :: (p + 1) :: K2) L3 R_cur))
                  hst, his⟩
          · refine Or.inr (Or.inl
              ⟨0, a_c, b_c :: R_c, by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
            exact stepPlus_trans (tok_CL_0_cons 0 (1 :: (p + 1) :: K2) L3 R_cur) (houtc p K2 L3)
        · -- m = m3 + 3
          have hlt_cur : wList R_cur < n := by omega
          rcases ih_er R_cur hlt_cur with hhalt | ⟨a', b', R2', ha', hw, hout⟩ |
            ⟨a', R1', hw, hout⟩ | ⟨a', b', R2', ha', hcases, hout⟩
          · refine Or.inl (fun p K2 L3 => ?_)
            obtain ⟨cfg_, hst, his⟩ := hhalt 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
            exact
              ⟨cfg_,
                stepStar_trans (stepPlus_stepStar (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1)
                  :: K2)) L3 R_cur)) hst, his⟩
          · have hzs := wList_zero_succ_cons a' b' R2' ha'
            have hm_ih := ih_m m3 (by omega) (0 :: (a' + 1) :: b' :: R2') (by simp) (by omega)
            rcases hm_ih with hhalt_m | ⟨a'', b'', R2'', ha'', hw_m, hout_m⟩ |
              ⟨a'', b'', R2'', ha'', hw_m, hout_m⟩
            · refine Or.inl (fun p K2 L3 => ?_)
              obtain ⟨cfg_, hst, his⟩ := hhalt_m p K2 L3
              have hpre :=
                stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3 R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (tok_CL_1_0 (pushZeros m3 (1 :: (p + 1) :: K2)) L3 a' (b' :: R2')))
              exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, his⟩
            · refine Or.inr (Or.inl ⟨a'', b'', R2'', ha'', hw_m, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
                R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (stepPlus_trans (tok_CL_1_0 (pushZeros m3 (1 :: (p + 1) :: K2)) L3 a' (b' :: R2'))
                    (hout_m p K2 L3)))
            · refine Or.inr (Or.inr ⟨a'', b'', R2'', ha'', hw_m, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
                R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (stepPlus_trans (tok_CL_1_0 (pushZeros m3 (1 :: (p + 1) :: K2)) L3 a' (b' :: R2'))
                    (hout_m p K2 L3)))
          · -- P2 in m3 + 3
            have hw_next : wList (1 :: 1 :: a' :: R1') ≤ wList R_cur + 5 := by
              wsimp; omega
            have hm_ih := ih_m m3 (by omega) (1 :: 1 :: a' :: R1') (by simp) (by omega)
            rcases hm_ih with hhalt_m | ⟨a'', b'', R2'', ha'', hw_m, hout_m⟩ |
              ⟨a'', b'', R2'', ha'', hw_m, hout_m⟩
            · refine Or.inl (fun p K2 L3 => ?_)
              obtain ⟨cfg_, hst, his⟩ := hhalt_m p K2 L3
              have hpre :=
                stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3 R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (tok_CL_2_0 (pushZeros m3 (1 :: (p + 1) :: K2)) L3 0 (a' :: R1')))
              exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, his⟩
            · refine Or.inr (Or.inl ⟨a'', b'', R2'', ha'', hw_m, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
                R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (stepPlus_trans (tok_CL_2_0 (pushZeros m3 (1 :: (p + 1) :: K2)) L3 0 (a' :: R1'))
                    (hout_m p K2 L3)))
            · refine Or.inr (Or.inr ⟨a'', b'', R2'', ha'', hw_m, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
                R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (stepPlus_trans (tok_CL_2_0 (pushZeros m3 (1 :: (p + 1) :: K2)) L3 0 (a' :: R1'))
                    (hout_m p K2 L3)))
          · -- 1P in m3 + 3
            have hw' : wList (a' :: b' :: R2') ≤ wList R_cur := by
              rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | hle <;> omega
            have hw_next : wList (0 :: 1 :: a' :: b' :: R2') ≤ wList R_cur + 3 := by
              wsimp; omega
            have hm_ih := ih_m (m3 + 1) (by omega) (0 :: 1 :: a' :: b' :: R2') (by simp) (by omega)
            rcases hm_ih with hhalt_m | ⟨a'', b'', R2'', ha'', hw_m, hout_m⟩ |
              ⟨a'', b'', R2'', ha'', hw_m, hout_m⟩
            · refine Or.inl (fun p K2 L3 => ?_)
              obtain ⟨cfg_, hst, his⟩ := hhalt_m p K2 L3
              have hpre :=
                stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3 R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (tok_CL_1_0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3 0 (a' :: b' :: R2')))
              exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, his⟩
            · refine Or.inr (Or.inl ⟨a'', b'', R2'', ha'', hw_m, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
                R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (stepPlus_trans (tok_CL_1_0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3 0 (a' ::
                    b' :: R2'))
                    (hout_m p K2 L3)))
            · refine Or.inr (Or.inr ⟨a'', b'', R2'', ha'', hw_m, fun p K2 L3 => ?_⟩)
              exact stepPlus_trans (tok_CL_0_cons 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3
                R_cur)
                (stepPlus_trans (hout 0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3)
                  (stepPlus_trans (tok_CL_1_0 (0 :: pushZeros m3 (1 :: (p + 1) :: K2)) L3 0 (a' ::
                    b' :: R2'))
                    (hout_m p K2 L3)))

private theorem er_case_000 (R3 : List ℕ)
    (ih_er : ∀ R' : List ℕ, wList R' < wList (0 :: 0 :: 0 :: R3) → EROutcome R') :
    EROutcome (0 :: 0 :: 0 :: R3) := by
  have hpre000 : ∀ p K2 L3, (tok_ER ((p + 1) :: K2) L3 (0 :: 0 :: 0 :: R3)) [target_tm]⊢⁺
      tok_ER (1 :: 0 :: 2 :: (p + 1) :: K2) L3 R3 := fun p K2 L3 =>
    stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 (0 :: 0 :: R3))
      (stepPlus_trans (tok_BR_0 (1 :: (p + 1) :: K2) L3 (0 :: R3))
        (stepPlus_trans (tok_CL_0_cons 1 ((p + 1) :: K2) L3 (1 :: R3))
          (tok_ER_1 (2 :: (p + 1) :: K2) L3 R3)))
  have hR3lt : wList R3 < wList (0 :: 0 :: 0 :: R3) := by wsimp; omega
  rcases ih_er R3 hR3lt with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', R1', hw, hout⟩ |
    ⟨a', b', R2', ha', hcases, hout⟩
  · refine Or.inl (fun p K2 L3 => ?_)
    obtain ⟨cfg_, hst, his⟩ := hhalt 0 (0 :: 2 :: (p + 1) :: K2) L3
    exact ⟨cfg_, stepStar_trans (stepPlus_stepStar (hpre000 p K2 L3)) hst, his⟩
  · have hb := wList_bump_cons a' b' R2' ha'
    refine Or.inr (Or.inr (Or.inr ⟨0, a' + 1, b' :: R2', by omega, Or.inr (by
      wsimp; omega), fun p K2 L3 => ?_⟩))
    exact stepPlus_trans (hpre000 p K2 L3)
      (stepPlus_trans (hout 0 (0 :: 2 :: (p + 1) :: K2) L3)
        (stepPlus_trans (tok_CL_1_0 (2 :: (p + 1) :: K2) L3 a' (b' :: R2'))
          (tok_CL_2_succ_cl p K2 L3 0 ((a' + 1) :: b' :: R2'))))
  · refine Or.inr (Or.inr (Or.inr ⟨1, 1, a' :: R1', by omega, Or.inr (by
      wsimp; omega), fun p K2 L3 => ?_⟩))
    exact stepPlus_trans (hpre000 p K2 L3)
      (stepPlus_trans (hout 0 (0 :: 2 :: (p + 1) :: K2) L3)
        (stepPlus_trans (tok_CL_2_0 (2 :: (p + 1) :: K2) L3 0 (a' :: R1'))
          (tok_CL_2_succ_cl p K2 L3 1 (1 :: a' :: R1'))))
  · rcases cl001_bump_step (wList (0 :: 0 :: 0 :: R3)) ih_er R3 (by
      wsimp; omega) a' b' R2' ha' hcases with hhaltc | ⟨a_c, b_c, R_c, hwc, houtc⟩
    · refine Or.inl (fun p K2 L3 => ?_)
      obtain ⟨cfg_, hst, his⟩ := hhaltc 2 ((p + 1) :: K2) L3
      have hpre2 := stepPlus_trans (hpre000 p K2 L3)
        (stepPlus_trans (hout 0 (0 :: 2 :: (p + 1) :: K2) L3)
          (stepPlus_trans (tok_CL_1_0 (0 :: 2 :: (p + 1) :: K2) L3 0 (a' :: b' :: R2'))
            (stepPlus_trans (tok_CL_0_cons 2 ((p + 1) :: K2) L3 (0 :: 1 :: a' :: b' :: R2'))
              (tok_ER_0_1_to_er 2 ((p + 1) :: K2) L3 (a' :: b' :: R2')))))
      exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre2) hst, his⟩
    · have hlt_c : wList (a_c :: b_c :: R_c) < wList (0 :: 0 :: 0 :: R3) := by wsimp; omega
      have hpre_c : ∀ p K2 L3, (tok_ER ((p + 1) :: K2) L3 (0 :: 0 :: 0 :: R3)) [target_tm]⊢⁺
          tok_ER (1 :: 0 :: 1 :: 0 :: (p + 1) :: K2) L3 (a_c :: b_c :: R_c) := fun p K2 L3 =>
        stepPlus_trans (hpre000 p K2 L3)
          (stepPlus_trans (hout 0 (0 :: 2 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_1_0 (0 :: 2 :: (p + 1) :: K2) L3 0 (a' :: b' :: R2'))
              (stepPlus_trans (tok_CL_0_cons 2 ((p + 1) :: K2) L3 (0 :: 1 :: a' :: b' :: R2'))
                (stepPlus_trans (tok_ER_0_1_to_er 2 ((p + 1) :: K2) L3 (a' :: b' :: R2'))
                  (stepPlus_trans (houtc 2 ((p + 1) :: K2) L3)
                    (stepPlus_trans (tok_CL_3_succ_er p K2 L3 0 (a_c :: b_c :: R_c))
                      (tok_ER_1 (1 :: 0 :: (p + 1) :: K2) L3 (a_c :: b_c :: R_c))))))))
      rcases ih_er (a_c :: b_c :: R_c) hlt_c with hhalt2 | ⟨a2, b2, R4', ha2, hw2, hout2⟩ |
        ⟨a2, R4', hw2, hout2⟩ | ⟨a2, b2, R4', ha2, hcases2, hout2⟩
      · refine Or.inl (fun p K2 L3 => ?_)
        obtain ⟨cfg_, hst, his⟩ := hhalt2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3
        exact ⟨cfg_, stepStar_trans (stepPlus_stepStar (hpre_c p K2 L3)) hst, his⟩
      · have hb := wList_bump_cons a2 b2 R4' ha2
        refine Or.inr (Or.inl
          ⟨0, 1, (a2 + 1) :: b2 :: R4', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
        exact stepPlus_trans (hpre_c p K2 L3)
          (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_1_0 (1 :: 0 :: (p + 1) :: K2) L3 a2 (b2 :: R4'))
              (tok_CL_1_0 ((p + 1) :: K2) L3 0 ((a2 + 1) :: b2 :: R4'))))
      · refine Or.inr (Or.inl ⟨0, 2, 1 :: a2 :: R4', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
        exact stepPlus_trans (hpre_c p K2 L3)
          (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_2_0 (1 :: 0 :: (p + 1) :: K2) L3 0 (a2 :: R4'))
              (tok_CL_1_0 ((p + 1) :: K2) L3 1 (1 :: a2 :: R4'))))
      · rcases cl001_bump_step (wList (0 :: 0 :: 0 :: R3)) ih_er (a_c :: b_c :: R_c) (by
          omega) a2 b2 R4' ha2 hcases2 with hhaltd | ⟨a_d, b_d, R_d, hwd, houtd⟩
        · refine Or.inl (fun p K2 L3 => ?_)
          obtain ⟨cfg_, hst, his⟩ := hhaltd 1 (0 :: (p + 1) :: K2) L3
          have hpre_d := stepPlus_trans (hpre_c p K2 L3)
            (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
              (stepPlus_trans (tok_CL_1_0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3 0 (a2 :: b2 :: R4'))
                (stepPlus_trans (tok_CL_0_cons 1 (0 :: (p + 1) :: K2) L3 (0 :: 1 :: a2 :: b2 ::
                  R4'))
                  (tok_ER_0_1_to_er 1 (0 :: (p + 1) :: K2) L3 (a2 :: b2 :: R4')))))
          exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre_d) hst, his⟩
        · refine Or.inr (Or.inl
            ⟨1, 1, a_d :: b_d :: R_d, by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
          exact stepPlus_trans (hpre_c p K2 L3)
            (stepPlus_trans (hout2 0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3)
              (stepPlus_trans (tok_CL_1_0 (0 :: 1 :: 0 :: (p + 1) :: K2) L3 0 (a2 :: b2 :: R4'))
                (stepPlus_trans (tok_CL_0_cons 1 (0 :: (p + 1) :: K2) L3 (0 :: 1 :: a2 :: b2 ::
                  R4'))
                  (stepPlus_trans (tok_ER_0_1_to_er 1 (0 :: (p + 1) :: K2) L3 (a2 :: b2 :: R4'))
                    (stepPlus_trans (houtd 1 (0 :: (p + 1) :: K2) L3)
                      (tok_CL_2_0 ((p + 1) :: K2) L3 0 (a_d :: b_d :: R_d)))))))

private theorem er_case_01 (R2 : List ℕ)
    (ih_er : ∀ R' : List ℕ, wList R' < wList (0 :: 1 :: R2) → EROutcome R') :
    EROutcome (0 :: 1 :: R2) := by
  rcases R2 with _ | ⟨d0, R3⟩
  · exact Or.inr (Or.inl ⟨0, 0, [0, 0], by omega, by decide, fun p K2 L3 => tok_ER_0_1_nil p K2 L3⟩)
  · rcases d0 with _ | d
    · rcases R3 with _ | ⟨e, R4⟩
      · refine Or.inl (fun p K2 L3 => ?_)
        obtain ⟨cfg_, hst, his⟩ := tok_ER_1_nil (1 :: 1 :: (p + 1) :: K2) L3
        exact
          ⟨cfg_,
            stepStar_trans (stepPlus_stepStar (tok_ER_0_1_to_er p K2 L3 [0])) (stepPlus_stepStar
              hst), his⟩
      · rcases cl001_step (wList (0 :: 1 :: 0 :: e :: R4)) ih_er (1 :: e :: R4) (by
          wsimp; omega) with hhalt | ⟨a_c, b_c, R_c, hwc, houtc⟩
        · refine Or.inl (fun p K2 L3 => ?_)
          obtain ⟨cfg_, hst, his⟩ := hhalt p K2 L3
          exact
            ⟨cfg_, stepStar_trans (stepPlus_stepStar (tok_ER_0_1_to_er p K2 L3 (0 :: e :: R4))) hst,
              his⟩
        · refine Or.inr (Or.inl ⟨0, a_c, b_c :: R_c, by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
          exact stepPlus_trans (tok_ER_0_1_to_er p K2 L3 (0 :: e :: R4)) (houtc p K2 L3)
    · have hsg := wList_succ_ge d R3
      exact Or.inr (Or.inl
        ⟨0, 0, 0 :: d :: R3, by omega, by wsimp; omega,
          fun p K2 L3 => tok_ER_0_1_succ p K2 L3 d R3⟩)

private theorem er_case_02 (R2 : List ℕ)
    (ih_er : ∀ R' : List ℕ, wList R' < wList (0 :: 2 :: R2) → EROutcome R') :
    EROutcome (0 :: 2 :: R2) := by
  rcases R2 with _ | ⟨d0, R3⟩
  · exact Or.inr (Or.inl ⟨0, 0, [1, 0], by omega, by decide, fun p K2 L3 => tok_ER_0_2_nil p K2 L3⟩)
  · rcases d0 with _ | d
    · have hpre020 : ∀ p K2 L3, (tok_ER ((p + 1) :: K2) L3 (0 :: 2 :: 0 :: R3)) [target_tm]⊢⁺
          tok_ER (1 :: 0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3 R3 := fun p K2 L3 =>
        stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 (2 :: 0 :: R3))
          (stepPlus_trans (tok_BR_drain 2 (1 :: (p + 1) :: K2) L3 (0 :: R3))
            (stepPlus_trans (tok_CL_0_cons 0 (0 :: 1 :: (p + 1) :: K2) L3 (1 :: R3))
              (tok_ER_1 (1 :: 0 :: 1 :: (p + 1) :: K2) L3 R3)))
      have hR3lt : wList R3 < wList (0 :: 2 :: 0 :: R3) := by wsimp; omega
      rcases ih_er R3 hR3lt with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', R1', hw, hout⟩ |
        ⟨a', b', R2', ha', hcases, hout⟩
      · refine Or.inl (fun p K2 L3 => ?_)
        obtain ⟨cfg_, hst, his⟩ := hhalt 0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3
        exact ⟨cfg_, stepStar_trans (stepPlus_stepStar (hpre020 p K2 L3)) hst, his⟩
      · have hb := wList_bump_cons a' b' R2' ha'
        refine Or.inr (Or.inl
          ⟨0, 0, 1 :: (a' + 1) :: b' :: R2', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
        exact stepPlus_trans (hpre020 p K2 L3)
          (stepPlus_trans (hout 0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_1_0 (1 :: 0 :: 1 :: (p + 1) :: K2) L3 a' (b' :: R2'))
              (stepPlus_trans (tok_CL_1_0 (1 :: (p + 1) :: K2) L3 0 ((a' + 1) :: b' :: R2'))
                (tok_CL_1_succ_cl p K2 L3 0 (1 :: (a' + 1) :: b' :: R2')))))
      · refine Or.inr (Or.inl
          ⟨0, 0, 2 :: 1 :: a' :: R1', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
        exact stepPlus_trans (hpre020 p K2 L3)
          (stepPlus_trans (hout 0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_2_0 (1 :: 0 :: 1 :: (p + 1) :: K2) L3 0 (a' :: R1'))
              (stepPlus_trans (tok_CL_1_0 (1 :: (p + 1) :: K2) L3 1 (1 :: a' :: R1'))
                (tok_CL_1_succ_cl p K2 L3 0 (2 :: 1 :: a' :: R1')))))
      · rcases cl001_bump_step (wList (0 :: 2 :: 0 :: R3)) ih_er R3 (by
          wsimp; omega) a' b' R2' ha' hcases with hhaltc | ⟨a_c, b_c, R_c, hwc, houtc⟩
        · refine Or.inl (fun p K2 L3 => ?_)
          obtain ⟨cfg_, hst, his⟩ := hhaltc 1 (0 :: 1 :: (p + 1) :: K2) L3
          have hpre2 := stepPlus_trans (hpre020 p K2 L3)
            (stepPlus_trans (hout 0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3)
              (stepPlus_trans (tok_CL_1_0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3 0 (a' :: b' ::
                R2'))
                (stepPlus_trans (tok_CL_0_cons 1 (0 :: 1 :: (p + 1) :: K2) L3 (0 :: 1 :: a' :: b'
                  :: R2'))
                  (tok_ER_0_1_to_er 1 (0 :: 1 :: (p + 1) :: K2) L3 (a' :: b' :: R2')))))
          exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre2) hst, his⟩
        · refine Or.inr (Or.inl
            ⟨0, 1, 1 :: a_c :: b_c :: R_c, by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
          exact stepPlus_trans (hpre020 p K2 L3)
            (stepPlus_trans (hout 0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3)
              (stepPlus_trans (tok_CL_1_0 (0 :: 1 :: 0 :: 1 :: (p + 1) :: K2) L3 0 (a' :: b' ::
                R2'))
                (stepPlus_trans (tok_CL_0_cons 1 (0 :: 1 :: (p + 1) :: K2) L3 (0 :: 1 :: a' :: b'
                  :: R2'))
                  (stepPlus_trans (tok_ER_0_1_to_er 1 (0 :: 1 :: (p + 1) :: K2) L3 (a' :: b' ::
                    R2'))
                    (stepPlus_trans (houtc 1 (0 :: 1 :: (p + 1) :: K2) L3)
                      (stepPlus_trans (tok_CL_2_0 (1 :: (p + 1) :: K2) L3 0 (a_c :: b_c :: R_c))
                        (tok_CL_1_succ_cl p K2 L3 1 (1 :: a_c :: b_c :: R_c))))))))
    · have hsg := wList_succ_ge d R3
      exact Or.inr (Or.inl
        ⟨0, 0, 1 :: d :: R3, by omega, by wsimp; omega,
          fun p K2 L3 => tok_ER_0_2_succ p K2 L3 d R3⟩)

private theorem er_case_0_add3 (b : ℕ) (R2 : List ℕ)
    (ih_er : ∀ R' : List ℕ, wList R' < wList (0 :: (b + 3) :: R2) → EROutcome R') :
    EROutcome (0 :: (b + 3) :: R2) := by
  rcases R2 with _ | ⟨d0, R3⟩
  · have hcl := cl_zeros_drain_step (wList [0, b + 3]) ih_er (wList [0, b + 3] - 1)
      (by wsimp; omega) (b + 4) [0] (by simp) (by wsimp; omega)
    have hpre : ∀ p K2 L3, (tok_ER ((p + 1) :: K2) L3 [0, b + 3]) [target_tm]⊢⁺
        tok_CL (pushZeros (b + 4) (1 :: (p + 1) :: K2)) L3 [0] := fun p K2 L3 =>
      stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 [b + 3])
        (tok_BR_drain (b + 3) (1 :: (p + 1) :: K2) L3 [])
    rcases hcl with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', b', R2', ha', hw, hout⟩
    · refine Or.inl (fun p K2 L3 => ?_)
      obtain ⟨cfg_, hst, his⟩ := hhalt p K2 L3
      exact ⟨cfg_, stepStar_trans (stepPlus_stepStar (hpre p K2 L3)) hst, his⟩
    · exact Or.inr (Or.inl
        ⟨a', b', R2', ha', by omega, fun p K2 L3 => stepPlus_trans (hpre p K2 L3) (hout p K2 L3)⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨a', b', R2', ha', Or.inr (by
        omega), fun p K2 L3 => stepPlus_trans (hpre p K2 L3) (hout p K2 L3)⟩))
  · rcases d0 with _ | d
    · have h1le : wList (1 :: R3) ≤ 2 + wList R3 := by
        rcases R3 with _ | ⟨e, R4⟩
        · decide
        · wsimp; omega
      have hcl :=
        cl_zeros_drain_step (wList (0 :: (b + 3) :: 0 :: R3)) ih_er (wList (0 :: (b + 3) :: 0 ::
          R3) - 1)
        (by wsimp; omega) (b + 4) (1 :: R3) (by simp) (by wsimp; omega)
      have hpre : ∀ p K2 L3, (tok_ER ((p + 1) :: K2) L3 (0 :: (b + 3) :: 0 :: R3)) [target_tm]⊢⁺
          tok_CL (pushZeros (b + 4) (1 :: (p + 1) :: K2)) L3 (1 :: R3) := fun p K2 L3 =>
        stepPlus_trans (tok_ER_0 ((p + 1) :: K2) L3 ((b + 3) :: 0 :: R3))
          (tok_BR_drain (b + 3) (1 :: (p + 1) :: K2) L3 (0 :: R3))
      rcases hcl with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', b', R2', ha', hw, hout⟩
      · refine Or.inl (fun p K2 L3 => ?_)
        obtain ⟨cfg_, hst, his⟩ := hhalt p K2 L3
        exact ⟨cfg_, stepStar_trans (stepPlus_stepStar (hpre p K2 L3)) hst, his⟩
      · exact Or.inr (Or.inl
          ⟨a', b', R2', ha', by omega, fun p K2 L3 => stepPlus_trans (hpre p K2 L3) (hout p K2 L3)⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨a', b', R2', ha', Or.inr (by
          omega), fun p K2 L3 => stepPlus_trans (hpre p K2 L3) (hout p K2 L3)⟩))
    · have h01d := wList_01d_le d R3
      have hcl :=
        cl_zeros_drain_step (wList (0 :: (b + 3) :: (d + 1) :: R3)) ih_er (wList (0 :: (b + 3) ::
          (d + 1) :: R3) - 1)
        (by wsimp; omega) (b + 1) (0 :: 1 :: d :: R3) (by simp) (by wsimp; omega)
      rcases hcl with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', b', R2', ha', hw, hout⟩
      · refine Or.inl (fun p K2 L3 => ?_)
        obtain ⟨cfg_, hst, his⟩ := hhalt p K2 L3
        exact
          ⟨cfg_, stepStar_trans (stepPlus_stepStar (tok_ER_0_add3_succ p K2 L3 b d R3)) hst, his⟩
      · exact Or.inr (Or.inl
          ⟨a', b', R2', ha', by omega,
            fun p K2 L3 => stepPlus_trans (tok_ER_0_add3_succ p K2 L3 b d R3) (hout p K2 L3)⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨a', b', R2', ha', Or.inr (by
          omega),
            fun p K2 L3 => stepPlus_trans (tok_ER_0_add3_succ p K2 L3 b d R3) (hout p K2 L3)⟩))

private theorem er_case_1 (R1 : List ℕ)
    (ih_er : ∀ R' : List ℕ, wList R' < wList (1 :: R1) → EROutcome R') :
    EROutcome (1 :: R1) := by
  rcases R1 with _ | ⟨b0, R2⟩
  · refine Or.inl (fun p K2 L3 => ?_)
    obtain ⟨cfg_, hst, his⟩ := tok_ER_1_nil ((p + 1) :: K2) L3
    exact ⟨cfg_, stepPlus_stepStar hst, his⟩
  · have hR1lt : wList (b0 :: R2) < wList (1 :: b0 :: R2) := by wsimp; omega
    rcases ih_er (b0 :: R2) hR1lt with hhalt | ⟨a', b', R2', ha', hw, hout⟩ | ⟨a', R1', hw, hout⟩ |
      ⟨a', b', R2', ha', hcases, hout⟩
    · refine Or.inl (fun p K2 L3 => ?_)
      obtain ⟨cfg_, hst, his⟩ := hhalt 0 (0 :: (p + 1) :: K2) L3
      exact
        ⟨cfg_, stepStar_trans (stepPlus_stepStar (tok_ER_1 ((p + 1) :: K2) L3 (b0 :: R2))) hst, his⟩
    · have hb := wList_bump_cons a' b' R2' ha'
      refine Or.inr (Or.inl ⟨0, a' + 1, b' :: R2', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
      exact stepPlus_trans (tok_ER_1 ((p + 1) :: K2) L3 (b0 :: R2))
        (stepPlus_trans (hout 0 (0 :: (p + 1) :: K2) L3) (tok_CL_1_0 ((p + 1) :: K2) L3 a' (b' ::
          R2')))
    · refine Or.inr (Or.inl ⟨1, 1, a' :: R1', by omega, by wsimp; omega, fun p K2 L3 => ?_⟩)
      exact stepPlus_trans (tok_ER_1 ((p + 1) :: K2) L3 (b0 :: R2))
        (stepPlus_trans (hout 0 (0 :: (p + 1) :: K2) L3) (tok_CL_2_0 ((p + 1) :: K2) L3 0 (a' ::
          R1')))
    · rcases cl001_bump_step (wList (1 :: b0 :: R2)) ih_er (b0 :: R2) (by
        wsimp; omega) a' b' R2' ha' hcases with hhaltc | ⟨a_c, b_c, R_c, hwc, houtc⟩
      · refine Or.inl (fun p K2 L3 => ?_)
        obtain ⟨cfg_, hst, his⟩ := hhaltc (p + 1) K2 L3
        have hpre := stepPlus_trans (tok_ER_1 ((p + 1) :: K2) L3 (b0 :: R2))
          (stepPlus_trans (hout 0 (0 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_1_0 (0 :: (p + 1) :: K2) L3 0 (a' :: b' :: R2'))
              (stepPlus_trans (tok_CL_0_cons (p + 1) K2 L3 (0 :: 1 :: a' :: b' :: R2'))
                (tok_ER_0_1_to_er (p + 1) K2 L3 (a' :: b' :: R2')))))
        exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, his⟩
      · refine Or.inr (Or.inr (Or.inl ⟨a_c, b_c :: R_c, by wsimp; omega, fun p K2 L3 => ?_⟩))
        exact stepPlus_trans (tok_ER_1 ((p + 1) :: K2) L3 (b0 :: R2))
          (stepPlus_trans (hout 0 (0 :: (p + 1) :: K2) L3)
            (stepPlus_trans (tok_CL_1_0 (0 :: (p + 1) :: K2) L3 0 (a' :: b' :: R2'))
              (stepPlus_trans (tok_CL_0_cons (p + 1) K2 L3 (0 :: 1 :: a' :: b' :: R2'))
                (stepPlus_trans (tok_ER_0_1_to_er (p + 1) K2 L3 (a' :: b' :: R2'))
                  (houtc (p + 1) K2 L3)))))

private theorem er_by_rank (n : ℕ) : ∀ R : List ℕ, wList R < n → EROutcome R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hRn
    have ih_er : ∀ R' : List ℕ,
      wList R' < wList R → EROutcome R' := fun R' hlt => ih (wList R) hRn R' hlt
    rcases R with _ | ⟨a0, R1⟩
    · exact Or.inl (fun p K2 L3 => ⟨tok_ER ((p + 1) :: K2) L3 [], ⟨0, rfl⟩, tok_ER_nil_isNone _ _⟩)
    · rcases a0 with _ | a1
      · rcases R1 with _ | ⟨b0, R2⟩
        · exact Or.inr (Or.inl
            ⟨0, 0, [], by omega, by decide, fun p K2 L3 => tok_ER_single_zero p K2 L3⟩)
        · rcases b0 with _ | b1
          · rcases R2 with _ | ⟨d0, R3⟩
            · exact Or.inr (Or.inr (Or.inr
                ⟨0, 0, [], by omega, Or.inl
                  ⟨rfl, rfl, rfl, rfl⟩, fun p K2 L3 => tok_ER_0_0_nil p K2 L3⟩))
            · rcases d0 with _ | d
              · exact er_case_000 R3 ih_er
              · have hsg := wList_succ_ge d R3
                exact Or.inr (Or.inr (Or.inr ⟨0, d, R3, by omega, Or.inr (by
                  wsimp; omega), fun p K2 L3 => tok_ER_0_0_succ p K2 L3 d R3⟩))
          · rcases b1 with _ | b2
            · exact er_case_01 R2 ih_er
            · rcases b2 with _ | b
              · exact er_case_02 R2 ih_er
              · exact er_case_0_add3 b R2 ih_er
      · rcases a1 with _ | a2
        · exact er_case_1 R1 ih_er
        · have had2 : wList (a2 :: R1) ≤ wList ((a2 + 1 + 1) :: R1) + 2 := wList_add2_ge a2 R1
          exact Or.inr (Or.inl
            ⟨0, a2, R1, by omega, by wsimp; omega,
              fun p K2 L3 => tok_ER_add2 ((p + 1) :: K2) L3 a2 R1⟩)

private theorem er_all (R : List ℕ) : EROutcome R :=
  er_by_rank (wList R + 1) R (Nat.lt_succ_self _)

private theorem cfg_CB_00_n_closed (L R3 : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_CB_00_n L R3) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  have hstep1 := cfg_CB_00_n_step L R3
  rcases er_all (R3.map Prod.fst) with hhalt | ⟨a', b', R2', _, _, hout⟩ | ⟨a', R1', _, hout⟩ |
    ⟨a', b', R2', _, _, hout⟩
  · obtain ⟨cfg_, hst, his⟩ := hhalt 0 [0] L
    exact ⟨cfg_, stepPlus_stepStar_stepPlus hstep1 hst, Or.inr his⟩
  · refine
      ⟨cfg_CL_n_n L ((0 :: (a' + 1) :: b' :: R2').map (fun x => (x, 0))), ?_, Or.inl
        ⟨.CL_n_n, L, _, rfl⟩⟩
    rw [← tok_CL_nil_exit L (0 :: (a' + 1) :: b' :: R2')]
    exact stepPlus_trans hstep1 (stepPlus_trans (hout 0 [0] L) (tok_CL_1_0 [] L a' (b' :: R2')))
  · refine
      ⟨cfg_CL_n_n L ((1 :: 1 :: a' :: R1').map (fun x => (x, 0))), ?_, Or.inl ⟨.CL_n_n, L, _, rfl⟩⟩
    rw [← tok_CL_nil_exit L (1 :: 1 :: a' :: R1')]
    exact stepPlus_trans hstep1 (stepPlus_trans (hout 0 [0] L) (tok_CL_2_0 [] L 0 (a' :: R1')))
  · refine
      ⟨cfg_BR_n_n ((0, 0) :: bumpHead L) ((1 :: a' :: b' :: R2').map (fun x => (x, 0))), ?_, Or.inl
        ⟨.BR_n_n, _, _, rfl⟩⟩
    exact stepPlus_trans hstep1
      (stepPlus_trans (hout 0 [0] L)
        (stepPlus_trans (tok_CL_1_0 [0] L 0 (a' :: b' :: R2'))
          (tok_CL_0_single_zero L (1 :: a' :: b' :: R2'))))

private theorem tok_CL_1_d_exit (d : ℕ) (L4 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) :
    ∃ cfg_, ((tok_CL [1, d] L4 (a :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases d with _ | d'
  · refine ⟨cfg_CL_n_n L4 ((0 :: (a + 1) :: R1).map (fun x => (x, 0))), ?_, ⟨.CL_n_n, L4, _, rfl⟩⟩
    rw [← tok_CL_nil_exit L4 (0 :: (a + 1) :: R1)]
    exact tok_CL_1_0 [] L4 a R1
  · refine
      ⟨cfg_CL_n_n ((d', 0) :: L4) ((0 :: a :: R1).map (fun x => (x, 0))), ?_,
        ⟨.CL_n_n, (d', 0) :: L4, _, rfl⟩⟩
    rw [← tok_CL_single_succ_exit d' L4 (0 :: a :: R1)]
    exact tok_CL_1_succ_cl d' [] L4 a R1

private theorem cl_zeros_exit (d : ℕ) (L4 : List (ℕ × ℕ)) (m : ℕ) :
    ∀ R_cur : List ℕ, R_cur ≠ [] →
      ∃ cfg_, ((tok_CL (pushZeros m [d + 1]) L4 R_cur) [target_tm]⊢* cfg_) ∧
              (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  induction m using Nat.strong_induction_on with
  | h m ih_m =>
    intro R_cur hne
    rcases m with _ | m1
    · refine
        ⟨cfg_CL_n_n ((d, 0) :: L4) (R_cur.map (fun x => (x, 0))), ⟨0, ?_⟩, Or.inl
          ⟨.CL_n_n, (d, 0) :: L4, _, rfl⟩⟩
      exact congrArg some (tok_CL_single_succ_exit d L4 R_cur)
    · rcases m1 with _ | m2
      · -- m = 1: tok_CL [0, d + 1] L4 R_cur
        have hstep0 := tok_CL_0_cons (d + 1) [] L4 R_cur
        rcases er_all R_cur with hhalt | ⟨a', b', R2', _, _, hout⟩ | ⟨a', R1', _, hout⟩ |
          ⟨a', b', R2', _, _, hout⟩
        · obtain ⟨cfg_, hst, his⟩ := hhalt (d + 1) [] L4
          exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hstep0) hst, Or.inr his⟩
        · refine
            ⟨cfg_CL_n_n ((d + 1, 0) :: L4) ((a' :: b' :: R2').map (fun x => (x, 0))), ?_, Or.inl
              ⟨.CL_n_n, (d + 1, 0) :: L4, _, rfl⟩⟩
          rw [← tok_CL_single_succ_exit (d + 1) L4 (a' :: b' :: R2')]
          exact stepPlus_stepStar (stepPlus_trans hstep0 (hout (d + 1) [] L4))
        · refine
            ⟨cfg_CL_n_n ((d + 2, 0) :: L4) ((0 :: a' :: R1').map (fun x => (x, 0))), ?_, Or.inl
              ⟨.CL_n_n, (d + 2, 0) :: L4, _, rfl⟩⟩
          rw [← tok_CL_single_succ_exit (d + 2) L4 (0 :: a' :: R1')]
          exact stepPlus_stepStar (stepPlus_trans hstep0 (hout (d + 1) [] L4))
        · obtain ⟨cfg_, hst, hin⟩ := tok_CL_1_d_exit (d + 1) L4 0 (a' :: b' :: R2')
          exact
            ⟨cfg_,
              stepPlus_stepStar (stepPlus_trans hstep0 (stepPlus_trans (hout (d + 1) [] L4) hst)),
                Or.inl hin⟩
      · rcases m2 with _ | m3
        · -- m = 2: tok_CL [0, 0, d + 1] L4 R_cur
          have hstep0 := tok_CL_0_cons 0 [d + 1] L4 R_cur
          rcases er_all R_cur with hhalt | ⟨a', b', R2', _, _, hout⟩ | ⟨a', R1', _, hout⟩ |
            ⟨a', b', R2', _, _, hout⟩
          · obtain ⟨cfg_, hst, his⟩ := hhalt 0 [d + 1] L4
            exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hstep0) hst, Or.inr his⟩
          · refine
              ⟨cfg_CL_n_n ((d, 0) :: L4) ((0 :: a' :: b' :: R2').map (fun x => (x, 0))), ?_, Or.inl
                ⟨.CL_n_n, (d, 0) :: L4, _, rfl⟩⟩
            rw [← tok_CL_single_succ_exit d L4 (0 :: a' :: b' :: R2')]
            exact stepPlus_stepStar (stepPlus_trans hstep0 (stepPlus_trans (hout 0 [d + 1] L4)
              (tok_CL_1_succ_cl d [] L4 a' (b' :: R2'))))
          · obtain ⟨cfg_, hst, hin⟩ := tok_CL_1_d_exit d L4 0 (0 :: a' :: R1')
            exact
              ⟨cfg_,
                stepPlus_stepStar (stepPlus_trans hstep0 (stepPlus_trans (hout 0 [d + 1] L4)
                  (stepPlus_trans (tok_CL_2_succ_cl d [] L4 0 (a' :: R1')) hst))), Or.inl hin⟩
          · refine
              ⟨cfg_CL_n_n ((d, 0) :: L4) ((0 :: 1 :: a' :: b' :: R2').map (fun x => (x, 0))),
                ?_, Or.inl ⟨.CL_n_n, (d, 0) :: L4, _, rfl⟩⟩
            rw [← tok_CL_single_succ_exit d L4 (0 :: 1 :: a' :: b' :: R2')]
            exact stepPlus_stepStar (stepPlus_trans hstep0 (stepPlus_trans (hout 0 [d + 1] L4)
              (tok_CL_1_0 [d + 1] L4 0 (a' :: b' :: R2'))))
        · -- m = m3 + 3
          have hstep0 := tok_CL_0_cons 0 (0 :: pushZeros m3 [d + 1]) L4 R_cur
          rcases er_all R_cur with hhalt | ⟨a', b', R2', _, _, hout⟩ | ⟨a', R1', _, hout⟩ |
            ⟨a', b', R2', _, _, hout⟩
          · obtain ⟨cfg_, hst, his⟩ := hhalt 0 (0 :: pushZeros m3 [d + 1]) L4
            exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hstep0) hst, Or.inr his⟩
          · obtain ⟨cfg_, hst, hdone⟩ := ih_m m3 (by omega) (0 :: (a' + 1) :: b' :: R2') (by simp)
            have hpre :=
              stepPlus_trans hstep0 (stepPlus_trans (hout 0 (0 :: pushZeros m3 [d + 1]) L4)
                (tok_CL_1_0 (pushZeros m3 [d + 1]) L4 a' (b' :: R2')))
            exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, hdone⟩
          · obtain ⟨cfg_, hst, hdone⟩ := ih_m m3 (by omega) (1 :: 1 :: a' :: R1') (by simp)
            have hpre :=
              stepPlus_trans hstep0 (stepPlus_trans (hout 0 (0 :: pushZeros m3 [d + 1]) L4)
                (tok_CL_2_0 (pushZeros m3 [d + 1]) L4 0 (a' :: R1')))
            exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, hdone⟩
          · obtain ⟨cfg_, hst, hdone⟩ := ih_m (m3 + 1) (by omega) (0 :: 1 :: a' :: b' :: R2') (by
              simp)
            have hpre :=
              stepPlus_trans hstep0 (stepPlus_trans (hout 0 (0 :: pushZeros m3 [d + 1]) L4)
                (tok_CL_1_0 (0 :: pushZeros m3 [d + 1]) L4 0 (a' :: b' :: R2')))
            exact ⟨cfg_, stepStar_trans (stepPlus_stepStar hpre) hst, hdone⟩

private theorem cfg_BR_00_n_nonempty_closed (L : List (ℕ × ℕ)) (a5 b6 : ℕ) (R7 : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BR_00_n L ((a5, b6) :: R7)) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨d, b⟩, L4⟩
  · have heq : cfg_BR_00_n [] ((a5, b6) :: R7) = tok_BR [] [] (a5 :: (R7.map Prod.fst)) := by
      unfold cfg_BR_00_n tok_BR
      rw [encRight_eq_nat ((a5, b6) :: R7)]
      simp
    rw [heq]
    have hbr := tok_BR_drain a5 [] [] (R7.map Prod.fst)
    have hpush_empty : ∀ m : ℕ, encTokens (pushZeros m []) [] = default := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih => simp only [pushZeros_succ, encTokens_zero, ih, zero_cons_default]
    refine
      ⟨cfg_CL_n_n [] ((bumpHeadNat (R7.map Prod.fst)).map (fun x => (x, 0))), ?_, Or.inl
        ⟨.CL_n_n, [], _, rfl⟩⟩
    have hcl_eq : tok_CL (pushZeros (a5 + 1) []) [] (bumpHeadNat (R7.map Prod.fst)) =
        cfg_CL_n_n [] ((bumpHeadNat (R7.map Prod.fst)).map (fun x => (x, 0))) := by
      unfold tok_CL cfg_CL_n_n
      rw [hpush_empty (a5 + 1), encLeft_nil, encRightNat_eq]
    rw [← hcl_eq]
    exact hbr
  · have heq : cfg_BR_00_n ((d, b) :: L4) ((a5, b6) :: R7) =
        tok_BR (0 :: 0 :: (d + 1) :: []) L4 (a5 :: (R7.map Prod.fst)) := by
      unfold cfg_BR_00_n tok_BR
      rw [encLeft_mod1 d b L4, Nat.mod_one b, encLeft_run_s0 d L4, encRight_eq_nat ((a5, b6) :: R7)]
      rfl
    rw [heq]
    have hbr := tok_BR_drain a5 (0 :: 0 :: (d + 1) :: []) L4 (R7.map Prod.fst)
    have hrep : pushZeros (a5 + 1) (0 :: 0 :: (d + 1) :: []) =
        pushZeros (a5 + 3) ((d + 1) :: []) := by
      rw [pushZeros_zero_right (a5 + 1), pushZeros_zero_right (a5 + 2)]
    rw [hrep] at hbr
    have hne : bumpHeadNat (R7.map Prod.fst) ≠ [] := by
      rcases R7 with _ | ⟨p, R8⟩ <;> simp [bumpHeadNat]
    obtain ⟨cfg_, hst, hdone⟩ := cl_zeros_exit d L4 (a5 + 3) (bumpHeadNat (R7.map Prod.fst)) hne
    exact ⟨cfg_, stepPlus_stepStar_stepPlus hbr hst, hdone⟩

-- Mode Closure Lemmas

private theorem mode_BL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_CL_n_n [] (bumpHead R), ?_, Or.inl ⟨.CL_n_n, [], bumpHead R, rfl⟩⟩
    unfold cfg_BL_n_n cfg_CL_n_n
    rw [← encRight_cons_one R]
    iterate 1 step
    finish
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_AR_0_n ((a1, 0) :: L3) [], ?_, Or.inl ⟨.AR_0_n, (a1, 0) :: L3, [], rfl⟩⟩
      unfold cfg_BL_n_n cfg_AR_0_n
      rw [encLeft_mod1 a1 b2 L3, Nat.mod_one b2, encLeft_run_s0 a1 L3]
      iterate 4 step
      finish
    · rcases a1 with _ | a9
      · obtain ⟨cfg_, hstep, hdone⟩ := cfg_BR_00_n_nonempty_closed L3 a5 0 R7
        refine ⟨cfg_, stepPlus_trans ?_ hstep, hdone⟩
        unfold cfg_BL_n_n cfg_BR_00_n
        rw [encLeft_mod1 0 b2 L3, Nat.mod_one b2, encLeft_d0_s0 L3, encRight_mod1 a5 b6 R7,
          Nat.mod_one b6, encRight_run_s0 a5 R7]
        iterate 1 step
        finish
      · rcases a5 with _ | a10
        · rcases R7 with _ | ⟨⟨a11, b12⟩, R13⟩
          · refine
              ⟨cfg_AR_0_n ((0, 0) :: (a9, 0) :: L3) [], ?_, Or.inl
                ⟨.AR_0_n, (0, 0) :: (a9, 0) :: L3, [], rfl⟩⟩
            unfold cfg_BL_n_n cfg_AR_0_n
            rw [encLeft_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a9 0 L3,
              encLeft_run_s0 a9 L3, encRight_mod1 0 b6 [], Nat.mod_one b6, encRight_d0_s0 [],
                encLeft_d0_s0 ((a9, 0) :: L3), encLeft_run_s0 a9 L3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_AR_0_n ((0, 0) :: (a9, 0) :: L3) ((a11, 0) :: R13), ?_, Or.inl
                ⟨.AR_0_n, (0, 0) :: (a9, 0) :: L3, (a11, 0) :: R13, rfl⟩⟩
            unfold cfg_BL_n_n cfg_AR_0_n
            rw [encLeft_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a9 0 L3,
              encLeft_run_s0 a9 L3, encRight_mod1 0 b6 ((a11, b12) :: R13), Nat.mod_one b6,
                encRight_d0_s0 ((a11, b12) :: R13), encRight_mod1 a11 b12 R13, Nat.mod_one b12,
                  encRight_run_s0 a11 R13, encLeft_d0_s0 ((a9, 0) :: L3), encLeft_run_s0 a9 L3]
            iterate 5 step
            finish
        · refine
            ⟨cfg_BL_n_n ((0, 0) :: (a9, 0) :: L3) ((a10, 0) :: R7), ?_, Or.inl
              ⟨.BL_n_n, (0, 0) :: (a9, 0) :: L3, (a10, 0) :: R7, rfl⟩⟩
          unfold cfg_BL_n_n
          rw [encLeft_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a9 0 L3,
            encLeft_run_s0 a9 L3, encRight_mod1 (a10 + 1) b6 R7, Nat.mod_one b6,
              encRight_succ a10 0 R7, encRight_run_s0 a10 R7, encLeft_d0_s0 ((a9, 0) :: L3),
                encLeft_run_s0 a9 L3]
          iterate 1 step
          finish

private theorem mode_BR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · refine ⟨cfg_CL_n_n [] [(0, 0)], ?_, Or.inl ⟨.CL_n_n, [], [(0, 0)], rfl⟩⟩
      unfold cfg_BR_n_n cfg_CL_n_n
      rw [encRight_d0_s0 []]
      iterate 1 step
      finish
    · refine
        ⟨cfg_CL_n_n ((a5, 0) :: L7) [(0, 0)], ?_, Or.inl ⟨.CL_n_n, (a5, 0) :: L7, [(0, 0)], rfl⟩⟩
      unfold cfg_BR_n_n cfg_CL_n_n
      rw [encLeft_mod1 a5 b6 L7, Nat.mod_one b6, encLeft_run_s0 a5 L7, encRight_d0_s0 []]
      iterate 1 step
      finish
  · rcases a1 with _ | a9
    · rcases R3 with _ | ⟨⟨a10, b11⟩, R12⟩
      · refine ⟨cfg_AR_0_n (bumpHead L) [], ?_, Or.inl ⟨.AR_0_n, bumpHead L, [], rfl⟩⟩
        unfold cfg_BR_n_n cfg_AR_0_n
        rw [encRight_mod1 0 b2 [], Nat.mod_one b2, encRight_d0_s0 [], ← encLeft_cons_one L]
        iterate 4 step
        finish
      · refine
          ⟨cfg_AR_0_n (bumpHead L) ((a10, 0) :: R12), ?_, Or.inl
            ⟨.AR_0_n, bumpHead L, (a10, 0) :: R12, rfl⟩⟩
        unfold cfg_BR_n_n cfg_AR_0_n
        rw [encRight_mod1 0 b2 ((a10, b11) :: R12), Nat.mod_one b2,
          encRight_d0_s0 ((a10, b11) :: R12), encRight_mod1 a10 b11 R12, Nat.mod_one b11,
            encRight_run_s0 a10 R12, ← encLeft_cons_one L]
        iterate 4 step
        finish
    · rcases a9 with _ | a14
      · rcases R3 with _ | ⟨⟨a15, b16⟩, R17⟩
        · refine ⟨cfg_AR_0_n ((0, 0) :: L) [], ?_, Or.inl ⟨.AR_0_n, (0, 0) :: L, [], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AR_0_n
          rw [encRight_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encRight_d1_s0 [], encLeft_d0_s0 L]
          iterate 5 step
          finish
        · refine
            ⟨cfg_AR_0_n ((0, 0) :: L) ((a15, 0) :: R17), ?_, Or.inl
              ⟨.AR_0_n, (0, 0) :: L, (a15, 0) :: R17, rfl⟩⟩
          unfold cfg_BR_n_n cfg_AR_0_n
          rw [encRight_mod1 ((0) + 1) b2 ((a15, b16) :: R17), Nat.mod_one b2,
            encRight_d1_s0 ((a15, b16) :: R17), encRight_mod1 a15 b16 R17, Nat.mod_one b16,
              encRight_run_s0 a15 R17, encLeft_d0_s0 L]
          iterate 5 step
          finish
      · refine
          ⟨cfg_BL_n_n ((0, 0) :: L) ((a14, 0) :: R3), ?_, Or.inl
            ⟨.BL_n_n, (0, 0) :: L, (a14, 0) :: R3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_BL_n_n
        rw [encRight_mod1 ((a14 + 1) + 1) b2 R3, Nat.mod_one b2, encRight_succ (a14 + 1) 0 R3,
          encRight_succ a14 0 R3, encRight_run_s0 a14 R3, encLeft_d0_s0 L]
        iterate 1 step
        finish

private theorem mode_AR_0_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AR_0_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_BR_n_n ((0, 0) :: L) [], ?_, Or.inl ⟨.BR_n_n, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_AR_0_n cfg_BR_n_n
    rw [encLeft_d0_s0 L]
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · obtain ⟨cfg_, hstep, hdone⟩ := cfg_CB_00_n_closed L R3
      refine ⟨cfg_, stepPlus_trans ?_ hstep, hdone⟩
      unfold cfg_AR_0_n cfg_CB_00_n
      rw [encRight_mod1 0 b2 R3, Nat.mod_one b2, encRight_d0_s0 R3]
      iterate 1 step
      finish
    · rcases L with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine
          ⟨cfg_CL_n_n [] ((0, 0) :: (a5, 0) :: R3), ?_, Or.inl
            ⟨.CL_n_n, [], (0, 0) :: (a5, 0) :: R3, rfl⟩⟩
        unfold cfg_AR_0_n cfg_CL_n_n
        rw [encRight_mod1 (a5 + 1) b2 R3, Nat.mod_one b2, encRight_succ a5 0 R3,
          encRight_run_s0 a5 R3, encRight_d0_s0 ((a5, 0) :: R3), encRight_run_s0 a5 R3]
        iterate 4 step
        finish
      · refine
          ⟨cfg_CL_n_n ((a6, 0) :: L8) ((0, 0) :: (a5, 0) :: R3), ?_, Or.inl
            ⟨.CL_n_n, (a6, 0) :: L8, (0, 0) :: (a5, 0) :: R3, rfl⟩⟩
        unfold cfg_AR_0_n cfg_CL_n_n
        rw [encRight_mod1 (a5 + 1) b2 R3, Nat.mod_one b2, encRight_succ a5 0 R3,
          encRight_run_s0 a5 R3, encLeft_mod1 a6 b7 L8, Nat.mod_one b7, encLeft_run_s0 a6 L8,
            encRight_d0_s0 ((a5, 0) :: R3), encRight_run_s0 a5 R3]
        iterate 4 step
        finish

private theorem mode_CL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨⟨some E, ⟨0, (1 : Fin 2) >> default, default⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_CL_n_n
      iterate 1 step
      finish
    · rcases a5 with _ | a9
      · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
        · refine ⟨cfg_BR_n_n [(0, 0), (0, 0)] [], ?_, Or.inl ⟨.BR_n_n, [(0, 0), (0, 0)], [], rfl⟩⟩
          unfold cfg_CL_n_n cfg_BR_n_n
          rw [encRight_mod1 0 b6 [], Nat.mod_one b6, encRight_d0_s0 [], encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          iterate 3 step
          finish
        · rcases a10 with _ | a14
          · refine
              ⟨cfg_BR_n_n [(0, 0), (0, 0)] ((0, 0) :: R12), ?_, Or.inl
                ⟨.BR_n_n, [(0, 0), (0, 0)], (0, 0) :: R12, rfl⟩⟩
            unfold cfg_CL_n_n cfg_BR_n_n
            rw [encRight_mod1 0 b6 (((0), b11) :: R12), Nat.mod_one b6,
              encRight_d0_s0 (((0), b11) :: R12), encRight_mod1 0 b11 R12, Nat.mod_one b11,
                encRight_d0_s0 R12, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
            iterate 3 step
            finish
          · refine
              ⟨cfg_BL_n_n [(1, 0), (0, 0)] ((a14, 0) :: R12), ?_, Or.inl
                ⟨.BL_n_n, [(1, 0), (0, 0)], (a14, 0) :: R12, rfl⟩⟩
            unfold cfg_CL_n_n cfg_BL_n_n
            rw [encRight_mod1 0 b6 (((a14 + 1), b11) :: R12), Nat.mod_one b6,
              encRight_d0_s0 (((a14 + 1), b11) :: R12), encRight_mod1 (a14 + 1) b11 R12,
                Nat.mod_one b11, encRight_succ a14 0 R12, encRight_run_s0 a14 R12,
                  encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
            iterate 3 step
            finish
      · refine
          ⟨cfg_AR_0_n [(0, 0)] ((a9, 0) :: R7), ?_, Or.inl ⟨.AR_0_n, [(0, 0)], (a9, 0) :: R7, rfl⟩⟩
        unfold cfg_CL_n_n cfg_AR_0_n
        rw [encRight_mod1 (a9 + 1) b6 R7, Nat.mod_one b6, encRight_succ a9 0 R7,
          encRight_run_s0 a9 R7, encLeft_d0_s0 []]
        iterate 2 step
        finish
  · rcases a1 with _ | a15
    · rcases L3 with _ | ⟨⟨a16, b17⟩, L18⟩
      · refine
          ⟨cfg_CL_n_n [] ((0, 0) :: bumpHead R), ?_, Or.inl
            ⟨.CL_n_n, [], (0, 0) :: bumpHead R, rfl⟩⟩
        unfold cfg_CL_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d0_s0 (bumpHead R),
          ← encRight_cons_one R]
        iterate 3 step
        finish
      · rcases a16 with _ | a20
        · refine
            ⟨cfg_AR_0_n ((0, 0) :: L18) (bumpHead R), ?_, Or.inl
              ⟨.AR_0_n, (0, 0) :: L18, bumpHead R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_AR_0_n
          rw [encLeft_mod1 0 b2 (((0), b17) :: L18), Nat.mod_one b2,
            encLeft_d0_s0 (((0), b17) :: L18), encLeft_mod1 0 b17 L18, Nat.mod_one b17,
              encLeft_d0_s0 L18, ← encRight_cons_one R]
          iterate 6 step
          finish
        · refine
            ⟨cfg_BR_n_n ((a20, 0) :: L18) ((0, 0) :: bumpHead R), ?_, Or.inl
              ⟨.BR_n_n, (a20, 0) :: L18, (0, 0) :: bumpHead R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_BR_n_n
          rw [encLeft_mod1 0 b2 (((a20 + 1), b17) :: L18), Nat.mod_one b2,
            encLeft_d0_s0 (((a20 + 1), b17) :: L18), encLeft_mod1 (a20 + 1) b17 L18,
              Nat.mod_one b17, encLeft_succ a20 0 L18, encLeft_run_s0 a20 L18,
                encRight_d0_s0 (bumpHead R), ← encRight_cons_one R]
          iterate 2 step
          finish
    · refine
        ⟨cfg_DL_n_n ((a15, 0) :: L3) (bumpHead R), ?_, Or.inl
          ⟨.DL_n_n, (a15, 0) :: L3, bumpHead R, rfl⟩⟩
      unfold cfg_CL_n_n cfg_DL_n_n
      rw [encLeft_mod1 (a15 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a15 0 L3,
        encLeft_run_s0 a15 L3, ← encRight_cons_one R]
      iterate 1 step
      finish

private theorem mode_DL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_CL_n_n [] ((0, 0) :: R), ?_, Or.inl ⟨.CL_n_n, [], (0, 0) :: R, rfl⟩⟩
    unfold cfg_DL_n_n cfg_CL_n_n
    rw [encRight_d0_s0 R]
    iterate 2 step
    finish
  · rcases a1 with _ | a5
    · rcases L3 with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine ⟨cfg_BL_n_n [] ((0, 0) :: R), ?_, Or.inl ⟨.BL_n_n, [], (0, 0) :: R, rfl⟩⟩
        unfold cfg_DL_n_n cfg_BL_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d0_s0 R]
        iterate 2 step
        finish
      · refine
          ⟨cfg_BL_n_n ((a6, 0) :: L8) ((0, 0) :: R), ?_, Or.inl
            ⟨.BL_n_n, (a6, 0) :: L8, (0, 0) :: R, rfl⟩⟩
        unfold cfg_DL_n_n cfg_BL_n_n
        rw [encLeft_mod1 0 b2 ((a6, b7) :: L8), Nat.mod_one b2, encLeft_d0_s0 ((a6, b7) :: L8),
          encLeft_mod1 a6 b7 L8, Nat.mod_one b7, encLeft_run_s0 a6 L8, encRight_d0_s0 R]
        iterate 2 step
        finish
    · rcases a5 with _ | a10
      · rcases L3 with _ | ⟨⟨a11, b12⟩, L13⟩
        · refine
            ⟨cfg_CL_n_n [] ((0, 0) :: (0, 0) :: R), ?_, Or.inl
              ⟨.CL_n_n, [], (0, 0) :: (0, 0) :: R, rfl⟩⟩
          unfold cfg_DL_n_n cfg_CL_n_n
          rw [encLeft_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encLeft_d1_s0 [],
            encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
          iterate 4 step
          finish
        · rcases a11 with _ | a15
          · refine
              ⟨cfg_AR_0_n ((0, 0) :: L13) ((0, 0) :: R), ?_, Or.inl
                ⟨.AR_0_n, (0, 0) :: L13, (0, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_n cfg_AR_0_n
            rw [encLeft_mod1 ((0) + 1) b2 (((0), b12) :: L13), Nat.mod_one b2,
              encLeft_d1_s0 (((0), b12) :: L13), encLeft_mod1 0 b12 L13, Nat.mod_one b12,
                encLeft_d0_s0 L13, encRight_d0_s0 R]
            iterate 7 step
            finish
          · refine
              ⟨cfg_BR_n_n ((a15, 0) :: L13) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.BR_n_n, (a15, 0) :: L13, (0, 0) :: (0, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_n cfg_BR_n_n
            rw [encLeft_mod1 ((0) + 1) b2 (((a15 + 1), b12) :: L13), Nat.mod_one b2,
              encLeft_d1_s0 (((a15 + 1), b12) :: L13), encLeft_mod1 (a15 + 1) b12 L13,
                Nat.mod_one b12, encLeft_succ a15 0 L13, encLeft_run_s0 a15 L13,
                  encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
            iterate 3 step
            finish
      · refine
          ⟨cfg_DL_n_n ((a10, 0) :: L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.DL_n_n, (a10, 0) :: L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_DL_n_n
        rw [encLeft_mod1 ((a10 + 1) + 1) b2 L3, Nat.mod_one b2, encLeft_succ (a10 + 1) 0 L3,
          encLeft_succ a10 0 L3, encLeft_run_s0 a10 L3, encRight_d0_s0 R]
        iterate 2 step
        finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg_, (cfg [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BL_n_n => exact mode_BL_n_n_closed L R
  | BR_n_n => exact mode_BR_n_n_closed L R
  | AR_0_n => exact mode_AR_0_n_closed L R
  | CL_n_n => exact mode_CL_n_n_closed L R
  | DL_n_n => exact mode_DL_n_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR_n_n, [(0, 0), (0, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR_n_n
  rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 [], encLeft_nil, encRight_succ 0 0 [],
    encRight_d0_s0 [], encRight_nil]
  execute 8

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
  refine Or.inl ⟨.DL_n_n, .BL_n_n, (0, 0), id, fun R => (0, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_DL_n_n cfg_BL_n_n
  rw [encLeft_d0_s0 (z :: L), encRight_d0_s0 R]
  execute 2

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encLeft_run_s0] at h
    rcases a with _ | a'
    · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encRight_run_s0] at h
    rcases a with _ | a'
    · rcases R' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encRight_head a' b' L''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | BL_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AR_0_n => exact ⟨A, .id [0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CL_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DL_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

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
  ⟨1, 1, 1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.BL_n_n, .BR_n_n, .AR_0_n, .CL_n_n, .DL_n_n], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Multi-Step Stack Contractions, Non-Halting Closures & Invariant (`ValidStack558`)
-- ============================================================================

private theorem replicate_succ_append {α : Type*} (m : ℕ) (x : α) (xs : List α) :
    List.replicate (m + 1) x ++ xs = List.replicate m x ++ (x :: xs) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (x :: ·) ih

private def pushOneZero : ℕ → List ℕ → List ℕ
  | 0, K => K
  | m + 1, K => 1 :: 0 :: pushOneZero m K

private theorem pushOneZero_succ_right (m : ℕ) (K : List ℕ) :
    pushOneZero (m + 1) K = pushOneZero m (1 :: 0 :: K) := by
  induction m generalizing K with
  | zero => rfl
  | succ k ih => exact congrArg (fun xs => 1 :: 0 :: xs) (ih K)

private theorem tok_ER_ones_sweep (m : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) :
    (tok_ER K L3 (List.replicate m 1 ++ R1)) [target_tm]⊢*
    tok_ER (pushOneZero m K) L3 R1 := by
  induction m generalizing K with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, pushOneZero]
    exact ⟨0, rfl⟩
  | succ m ih =>
    rw [pushOneZero_succ_right m K]
    simp only [List.replicate_succ, List.cons_append]
    exact stepStar_trans
      (stepPlus_stepStar (tok_ER_1 K L3 (List.replicate m 1 ++ R1)))
      (ih (1 :: 0 :: K))

private theorem tok_CL_ones_sweep (m k : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ)
  :
    (tok_CL (List.replicate m 1 ++ ((k + 1) :: K2)) L3 (a :: R1)) [target_tm]⊢*
    tok_CL ((k + 1) :: K2) L3 (List.replicate m 0 ++ (a :: R1)) := by
  induction m generalizing a R1 with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ m ih =>
    rw [replicate_succ_append m 0 (a :: R1)]
    simp only [List.replicate_succ, List.cons_append]
    rcases m with _ | m'
    · simp only [List.replicate_zero, List.nil_append]
      exact stepPlus_stepStar (tok_CL_1_succ_cl k K2 L3 a R1)
    · simp only [List.replicate_succ, List.cons_append]
      exact stepStar_trans
        (stepPlus_stepStar (tok_CL_1_succ_cl 0 (List.replicate m' 1 ++ ((k + 1) :: K2)) L3 a R1))
        (ih 0 (a :: R1))

private theorem tok_DL_peel2_loop (m k : ℕ) (K1 : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R1 : List ℕ)
  :
    (tok_DL ((k + 2 * m) :: K1) L3 (b :: R1)) [target_tm]⊢*
    tok_DL (k :: K1) L3 (List.replicate m 0 ++ (b :: R1)) := by
  induction m generalizing k b R1 with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ m ih =>
    have hk : k + 2 * (m + 1) = (k + 2 * m) + 2 := by omega
    rw [hk, replicate_succ_append m 0 (b :: R1)]
    exact stepStar_trans
      (stepPlus_stepStar (tok_DL_add2 (k + 2 * m) K1 L3 b R1))
      (ih k 0 (b :: R1))

private theorem bl_peel_step (a bL r bR : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BL_n_n ((a + 1, bL) :: L) ((r + 1, bR) :: R)) [target_tm]⊢⁺
    cfg_BL_n_n ((0, 0) :: (a, 0) :: L) ((r, 0) :: R) := by
  unfold cfg_BL_n_n
  rw [encLeft_mod1 (a + 1) bL L, Nat.mod_one bL, encLeft_succ a 0 L, encLeft_run_s0 a L,
      encRight_mod1 (r + 1) bR R, Nat.mod_one bR, encRight_succ r 0 R, encRight_run_s0 r R,
      encLeft_d0_s0 ((a, 0) :: L), encLeft_run_s0 a L]
  execute 1

private theorem bl_one_peel_step (r : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_BL_n_n ((1, 0) :: L) ((r + 1, 0) :: R)) [target_tm]⊢⁺
    cfg_BL_n_n ((0, 0) :: (0, 0) :: L) ((r, 0) :: R) :=
  bl_peel_step 0 0 r 0 L R

private theorem dl_peel2_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_n_n ((a + 2, b) :: L) R) [target_tm]⊢⁺
    cfg_DL_n_n ((a, 0) :: L) ((0, 0) :: R) := by
  unfold cfg_DL_n_n
  rw [encLeft_mod1 ((a + 1) + 1) b L, Nat.mod_one b, encLeft_succ (a + 1) 0 L,
      encLeft_succ a 0 L, encLeft_run_s0 a L, encRight_d0_s0 R]
  execute 2

private theorem dl_peel2_s0 (a : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺
    cfg_DL_n_n ((a, 0) :: L) ((0, 0) :: R) :=
  dl_peel2_step a 0 L R

private theorem dl_peel2_loop (m a : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_n_n ((a + 2 * m, 0) :: L) R) [target_tm]⊢*
    cfg_DL_n_n ((a, 0) :: L) (List.replicate m (0, 0) ++ R) := by
  induction m generalizing a R with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ m ih =>
    have ha : a + 2 * (m + 1) = (a + 2 * m) + 2 := by omega
    rw [ha, replicate_succ_append m (0, 0) R]
    exact stepStar_trans
      (stepPlus_stepStar (dl_peel2_s0 (a + 2 * m) L R))
      (ih a ((0, 0) :: R))

private theorem mode_BR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · refine ⟨cfg_CL_n_n [] [(0, 0)], ?_, ⟨.CL_n_n, [], [(0, 0)], rfl⟩⟩
      unfold cfg_BR_n_n cfg_CL_n_n
      rw [encRight_d0_s0 []]
      execute 1
    · refine ⟨cfg_CL_n_n ((a5, 0) :: L7) [(0, 0)], ?_, ⟨.CL_n_n, (a5, 0) :: L7, [(0, 0)], rfl⟩⟩
      unfold cfg_BR_n_n cfg_CL_n_n
      rw [encLeft_mod1 a5 b6 L7, Nat.mod_one b6, encLeft_run_s0 a5 L7, encRight_d0_s0 []]
      execute 1
  · rcases a1 with _ | a9
    · rcases R3 with _ | ⟨⟨a10, b11⟩, R12⟩
      · refine ⟨cfg_AR_0_n (bumpHead L) [], ?_, ⟨.AR_0_n, bumpHead L, [], rfl⟩⟩
        unfold cfg_BR_n_n cfg_AR_0_n
        rw [encRight_mod1 0 b2 [], Nat.mod_one b2, encRight_d0_s0 [], ← encLeft_cons_one L]
        execute 4
      · refine
          ⟨cfg_AR_0_n (bumpHead L) ((a10, 0) :: R12), ?_,
            ⟨.AR_0_n, bumpHead L, (a10, 0) :: R12, rfl⟩⟩
        unfold cfg_BR_n_n cfg_AR_0_n
        rw [encRight_mod1 0 b2 ((a10, b11) :: R12), Nat.mod_one b2,
          encRight_d0_s0 ((a10, b11) :: R12),
            encRight_mod1 a10 b11 R12, Nat.mod_one b11, encRight_run_s0 a10 R12,
              ← encLeft_cons_one L]
        execute 4
    · rcases a9 with _ | a14
      · rcases R3 with _ | ⟨⟨a15, b16⟩, R17⟩
        · refine ⟨cfg_AR_0_n ((0, 0) :: L) [], ?_, ⟨.AR_0_n, (0, 0) :: L, [], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AR_0_n
          rw [encRight_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encRight_d1_s0 [], encLeft_d0_s0 L]
          execute 5
        · refine
            ⟨cfg_AR_0_n ((0, 0) :: L) ((a15, 0) :: R17), ?_,
              ⟨.AR_0_n, (0, 0) :: L, (a15, 0) :: R17, rfl⟩⟩
          unfold cfg_BR_n_n cfg_AR_0_n
          rw [encRight_mod1 ((0) + 1) b2 ((a15, b16) :: R17), Nat.mod_one b2,
            encRight_d1_s0 ((a15, b16) :: R17),
              encRight_mod1 a15 b16 R17, Nat.mod_one b16, encRight_run_s0 a15 R17, encLeft_d0_s0 L]
          execute 5
      · refine
          ⟨cfg_BL_n_n ((0, 0) :: L) ((a14, 0) :: R3), ?_,
            ⟨.BL_n_n, (0, 0) :: L, (a14, 0) :: R3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_BL_n_n
        rw [encRight_mod1 ((a14 + 1) + 1) b2 R3, Nat.mod_one b2, encRight_succ (a14 + 1) 0 R3,
            encRight_succ a14 0 R3, encRight_run_s0 a14 R3, encLeft_d0_s0 L]
        execute 1

private theorem mode_DL_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_CL_n_n [] ((0, 0) :: R), ?_, ⟨.CL_n_n, [], (0, 0) :: R, rfl⟩⟩
    unfold cfg_DL_n_n cfg_CL_n_n
    rw [encRight_d0_s0 R]
    execute 2
  · rcases a1 with _ | a5
    · rcases L3 with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine ⟨cfg_BL_n_n [] ((0, 0) :: R), ?_, ⟨.BL_n_n, [], (0, 0) :: R, rfl⟩⟩
        unfold cfg_DL_n_n cfg_BL_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d0_s0 R]
        execute 2
      · refine
          ⟨cfg_BL_n_n ((a6, 0) :: L8) ((0, 0) :: R), ?_, ⟨.BL_n_n, (a6, 0) :: L8, (0, 0) :: R, rfl⟩⟩
        unfold cfg_DL_n_n cfg_BL_n_n
        rw [encLeft_mod1 0 b2 ((a6, b7) :: L8), Nat.mod_one b2, encLeft_d0_s0 ((a6, b7) :: L8),
            encLeft_mod1 a6 b7 L8, Nat.mod_one b7, encLeft_run_s0 a6 L8, encRight_d0_s0 R]
        execute 2
    · rcases a5 with _ | a10
      · rcases L3 with _ | ⟨⟨a11, b12⟩, L13⟩
        · refine
            ⟨cfg_CL_n_n [] ((0, 0) :: (0, 0) :: R), ?_, ⟨.CL_n_n, [], (0, 0) :: (0, 0) :: R, rfl⟩⟩
          unfold cfg_DL_n_n cfg_CL_n_n
          rw [encLeft_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encLeft_d1_s0 [],
              encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
          execute 4
        · rcases a11 with _ | a15
          · refine
              ⟨cfg_AR_0_n ((0, 0) :: L13) ((0, 0) :: R), ?_,
                ⟨.AR_0_n, (0, 0) :: L13, (0, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_n cfg_AR_0_n
            rw [encLeft_mod1 ((0) + 1) b2 (((0), b12) :: L13), Nat.mod_one b2,
              encLeft_d1_s0 (((0), b12) :: L13),
                encLeft_mod1 0 b12 L13, Nat.mod_one b12, encLeft_d0_s0 L13, encRight_d0_s0 R]
            execute 7
          · refine
              ⟨cfg_BR_n_n ((a15, 0) :: L13) ((0, 0) :: (0, 0) :: R), ?_,
                ⟨.BR_n_n, (a15, 0) :: L13, (0, 0) :: (0, 0) :: R, rfl⟩⟩
            unfold cfg_DL_n_n cfg_BR_n_n
            rw [encLeft_mod1 ((0) + 1) b2 (((a15 + 1), b12) :: L13), Nat.mod_one b2,
              encLeft_d1_s0 (((a15 + 1), b12) :: L13),
                encLeft_mod1 (a15 + 1) b12 L13, Nat.mod_one b12, encLeft_succ a15 0 L13,
                  encLeft_run_s0 a15 L13,
                encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
            execute 3
      · exact
          ⟨cfg_DL_n_n ((a10, 0) :: L3) ((0, 0) :: R), dl_peel2_step a10 b2 L3 R,
            ⟨.DL_n_n, (a10, 0) :: L3, (0, 0) :: R, rfl⟩⟩

/-- Guard predicate on `(L, R)` guaranteeing that `cfg_CL_n_n L R` does not hit the halting leaf `L
  = [], R = []`. -/
private def CLSafe (L R : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∨ R ≠ []

private theorem mode_CL_n_n_safe_nonhalting (L R : List (ℕ × ℕ)) (h : CLSafe L R) :
    ∃ cfg_, ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · rcases h with hL | hR
      · exact False.elim (hL rfl)
      · exact False.elim (hR rfl)
    · rcases a5 with _ | a9
      · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
        · refine ⟨cfg_BR_n_n [(0, 0), (0, 0)] [], ?_, ⟨.BR_n_n, [(0, 0), (0, 0)], [], rfl⟩⟩
          unfold cfg_CL_n_n cfg_BR_n_n
          rw [encRight_mod1 0 b6 [], Nat.mod_one b6, encRight_d0_s0 [], encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          execute 3
        · rcases a10 with _ | a14
          · refine
              ⟨cfg_BR_n_n [(0, 0), (0, 0)] ((0, 0) :: R12), ?_,
                ⟨.BR_n_n, [(0, 0), (0, 0)], (0, 0) :: R12, rfl⟩⟩
            unfold cfg_CL_n_n cfg_BR_n_n
            rw [encRight_mod1 0 b6 (((0), b11) :: R12), Nat.mod_one b6,
              encRight_d0_s0 (((0), b11) :: R12),
                encRight_mod1 0 b11 R12, Nat.mod_one b11, encRight_d0_s0 R12,
                  encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
            execute 3
          · refine
              ⟨cfg_BL_n_n [(1, 0), (0, 0)] ((a14, 0) :: R12), ?_,
                ⟨.BL_n_n, [(1, 0), (0, 0)], (a14, 0) :: R12, rfl⟩⟩
            unfold cfg_CL_n_n cfg_BL_n_n
            rw [encRight_mod1 0 b6 (((a14 + 1), b11) :: R12), Nat.mod_one b6,
              encRight_d0_s0 (((a14 + 1), b11) :: R12),
                encRight_mod1 (a14 + 1) b11 R12, Nat.mod_one b11, encRight_succ a14 0 R12,
                  encRight_run_s0 a14 R12,
                encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
            execute 3
      · refine ⟨cfg_AR_0_n [(0, 0)] ((a9, 0) :: R7), ?_, ⟨.AR_0_n, [(0, 0)], (a9, 0) :: R7, rfl⟩⟩
        unfold cfg_CL_n_n cfg_AR_0_n
        rw [encRight_mod1 (a9 + 1) b6 R7, Nat.mod_one b6, encRight_succ a9 0 R7,
          encRight_run_s0 a9 R7, encLeft_d0_s0 []]
        execute 2
  · rcases a1 with _ | a15
    · rcases L3 with _ | ⟨⟨a16, b17⟩, L18⟩
      · refine ⟨cfg_CL_n_n [] ((0, 0) :: bumpHead R), ?_, ⟨.CL_n_n, [], (0, 0) :: bumpHead R, rfl⟩⟩
        unfold cfg_CL_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d0_s0 (bumpHead R),
          ← encRight_cons_one R]
        execute 3
      · rcases a16 with _ | a20
        · refine
            ⟨cfg_AR_0_n ((0, 0) :: L18) (bumpHead R), ?_, ⟨.AR_0_n, (0, 0) :: L18, bumpHead R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_AR_0_n
          rw [encLeft_mod1 0 b2 (((0), b17) :: L18), Nat.mod_one b2,
            encLeft_d0_s0 (((0), b17) :: L18),
              encLeft_mod1 0 b17 L18, Nat.mod_one b17, encLeft_d0_s0 L18, ← encRight_cons_one R]
          execute 6
        · refine
            ⟨cfg_BR_n_n ((a20, 0) :: L18) ((0, 0) :: bumpHead R), ?_,
              ⟨.BR_n_n, (a20, 0) :: L18, (0, 0) :: bumpHead R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_BR_n_n
          rw [encLeft_mod1 0 b2 (((a20 + 1), b17) :: L18), Nat.mod_one b2,
            encLeft_d0_s0 (((a20 + 1), b17) :: L18),
              encLeft_mod1 (a20 + 1) b17 L18, Nat.mod_one b17, encLeft_succ a20 0 L18,
                encLeft_run_s0 a20 L18,
              encRight_d0_s0 (bumpHead R), ← encRight_cons_one R]
          execute 2
    · refine
        ⟨cfg_DL_n_n ((a15, 0) :: L3) (bumpHead R), ?_, ⟨.DL_n_n, (a15, 0) :: L3, bumpHead R, rfl⟩⟩
      unfold cfg_CL_n_n cfg_DL_n_n
      rw [encLeft_mod1 (a15 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a15 0 L3,
        encLeft_run_s0 a15 L3, ← encRight_cons_one R]
      execute 1

private def normStack : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, _) :: S => (a, 0) :: normStack S

private theorem normStack_snd_zero (S : List (ℕ × ℕ)) :
    ∀ p ∈ normStack S, p.2 = 0 := by
  induction S with
  | nil => intro p hp; cases hp
  | cons q S' ih =>
    rcases q with ⟨a, b⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact ih p hp'

private theorem encLeft_normStack (L : List (ℕ × ℕ)) :
    encLeft (normStack L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    rw [normStack, encLeft_mod1 a b L', Nat.mod_one b, encLeft_cons, encLeft_cons, ih]

private theorem encRight_normStack (R : List (ℕ × ℕ)) :
    encRight (normStack R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    rw [normStack, encRight_mod1 d b R', Nat.mod_one b, encRight_cons, encRight_cons, ih]

private theorem evalStackCfg_normStack (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStack L) (normStack R) = evalStackCfg m L R := by
  cases m <;> simp only [evalStackCfg, cfg_BL_n_n, cfg_BR_n_n, cfg_AR_0_n, cfg_CL_n_n,
    cfg_DL_n_n, encLeft_normStack, encRight_normStack]

/-- Canonical zero-separator stack invariant for `IsInStackSystem`. -/
private def ValidStack558 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, (∀ p ∈ L, p.2 = 0) ∧ (∀ p ∈ R, p.2 = 0) ∧ cfg = evalStackCfg m L R

private theorem validStack558_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack558 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack558 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack558 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normStack L, normStack R, normStack_snd_zero L, normStack_snd_zero R,
    (evalStackCfg_normStack m L R).symm⟩

private theorem init_reaches_validStack558 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack558 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack558 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack558_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack558 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack558 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hsys | hhalt⟩ := stack_system_closed cfg (validStack558_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack558 cfg' hsys)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

-- ============================================================================
-- Safe Boundary Non-Halting Closures & Halting Preimage Theorems (`ValidStack558`)
-- ============================================================================

private theorem mode_BL_n_n_nil_left_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BL_n_n [] R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  refine ⟨cfg_CL_n_n [] (bumpHead R), ?_, ⟨.CL_n_n, [], bumpHead R, rfl⟩⟩
  unfold cfg_BL_n_n cfg_CL_n_n
  rw [← encRight_cons_one R]
  execute 1

private theorem mode_BL_n_n_nil_right_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BL_n_n L []) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · exact mode_BL_n_n_nil_left_nonhalting []
  · refine ⟨cfg_AR_0_n ((a1, 0) :: L3) [], ?_, ⟨.AR_0_n, (a1, 0) :: L3, [], rfl⟩⟩
    unfold cfg_BL_n_n cfg_AR_0_n
    rw [encLeft_mod1 a1 b2 L3, Nat.mod_one b2, encLeft_run_s0 a1 L3]
    execute 4

private theorem mode_BL_n_n_succ_left_nonhalting (a9 b2 : ℕ) (L3 R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BL_n_n ((a9 + 1, b2) :: L3) R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
  · exact mode_BL_n_n_nil_right_nonhalting ((a9 + 1, b2) :: L3)
  · rcases a5 with _ | a10
    · rcases R7 with _ | ⟨⟨a11, b12⟩, R13⟩
      · refine
          ⟨cfg_AR_0_n ((0, 0) :: (a9, 0) :: L3) [], ?_, ⟨.AR_0_n, (0, 0) :: (a9, 0) :: L3, [], rfl⟩⟩
        unfold cfg_BL_n_n cfg_AR_0_n
        rw [encLeft_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a9 0 L3, encLeft_run_s0 a9 L3,
            encRight_mod1 0 b6 [], Nat.mod_one b6, encRight_d0_s0 [],
            encLeft_d0_s0 ((a9, 0) :: L3), encLeft_run_s0 a9 L3]
        execute 5
      · refine
          ⟨cfg_AR_0_n ((0, 0) :: (a9, 0) :: L3) ((a11, 0) :: R13), ?_,
            ⟨.AR_0_n, (0, 0) :: (a9, 0) :: L3, (a11, 0) :: R13, rfl⟩⟩
        unfold cfg_BL_n_n cfg_AR_0_n
        rw [encLeft_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encLeft_succ a9 0 L3, encLeft_run_s0 a9 L3,
            encRight_mod1 0 b6 ((a11, b12) :: R13), Nat.mod_one b6,
              encRight_d0_s0 ((a11, b12) :: R13),
            encRight_mod1 a11 b12 R13, Nat.mod_one b12, encRight_run_s0 a11 R13,
            encLeft_d0_s0 ((a9, 0) :: L3), encLeft_run_s0 a9 L3]
        execute 5
    · exact ⟨cfg_BL_n_n ((0, 0) :: (a9, 0) :: L3) ((a10, 0) :: R7),
        bl_peel_step a9 b2 a10 b6 L3 R7,
        ⟨.BL_n_n, (0, 0) :: (a9, 0) :: L3, (a10, 0) :: R7, rfl⟩⟩

private theorem mode_BL_n_n_zero_singleton_nonhalting (b2 a5 b6 : ℕ) (R7 : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BL_n_n [(0, b2)] ((a5, b6) :: R7)) [target_tm]⊢⁺ cfg_) ∧
      IsInStackSystem cfg_ := by
  have h1 : (cfg_BL_n_n [(0, b2)] ((a5, b6) :: R7)) [target_tm]⊢⁺ cfg_BR_00_n [] ((a5,
    0) :: R7) := by
    unfold cfg_BL_n_n cfg_BR_00_n
    rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [],
        encRight_mod1 a5 b6 R7, Nat.mod_one b6, encRight_run_s0 a5 R7]
    execute 1
  have heq : cfg_BR_00_n [] ((a5, 0) :: R7) = tok_BR [] [] (a5 :: (R7.map Prod.fst)) := by
    unfold cfg_BR_00_n tok_BR
    rw [encRight_eq_nat ((a5, 0) :: R7)]
    simp
  rw [heq] at h1
  have hbr := tok_BR_drain a5 [] [] (R7.map Prod.fst)
  have hpush_empty : ∀ m : ℕ, encTokens (pushZeros m []) [] = default := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih => simp only [pushZeros_succ, encTokens_zero, ih, zero_cons_default]
  have hcl_eq : tok_CL (pushZeros (a5 + 1) []) [] (bumpHeadNat (R7.map Prod.fst)) =
      cfg_CL_n_n [] ((bumpHeadNat (R7.map Prod.fst)).map (fun x => (x, 0))) := by
    unfold tok_CL cfg_CL_n_n
    rw [hpush_empty (a5 + 1), encLeft_nil, encRightNat_eq]
  rw [hcl_eq] at hbr
  exact ⟨cfg_CL_n_n [] ((bumpHeadNat (R7.map Prod.fst)).map (fun x => (x, 0))),
    stepPlus_trans h1 hbr, ⟨.CL_n_n, [], _, rfl⟩⟩

private theorem mode_AR_0_n_nil_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AR_0_n L []) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  refine ⟨cfg_BR_n_n ((0, 0) :: L) [], ?_, ⟨.BR_n_n, (0, 0) :: L, [], rfl⟩⟩
  unfold cfg_AR_0_n cfg_BR_n_n
  rw [encLeft_d0_s0 L]
  execute 1

private theorem mode_AR_0_n_succ_nonhalting (a5 b2 : ℕ) (L R3 : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AR_0_n L ((a5 + 1, b2) :: R3)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a6, b7⟩, L8⟩
  · refine
      ⟨cfg_CL_n_n [] ((0, 0) :: (a5, 0) :: R3), ?_, ⟨.CL_n_n, [], (0, 0) :: (a5, 0) :: R3, rfl⟩⟩
    unfold cfg_AR_0_n cfg_CL_n_n
    rw [encRight_mod1 (a5 + 1) b2 R3, Nat.mod_one b2, encRight_succ a5 0 R3, encRight_run_s0 a5 R3,
        encRight_d0_s0 ((a5, 0) :: R3), encRight_run_s0 a5 R3]
    execute 4
  · refine
      ⟨cfg_CL_n_n ((a6, 0) :: L8) ((0, 0) :: (a5, 0) :: R3), ?_,
        ⟨.CL_n_n, (a6, 0) :: L8, (0, 0) :: (a5, 0) :: R3, rfl⟩⟩
    unfold cfg_AR_0_n cfg_CL_n_n
    rw [encRight_mod1 (a5 + 1) b2 R3, Nat.mod_one b2, encRight_succ a5 0 R3, encRight_run_s0 a5 R3,
        encLeft_mod1 a6 b7 L8, Nat.mod_one b7, encLeft_run_s0 a6 L8,
        encRight_d0_s0 ((a5, 0) :: R3), encRight_run_s0 a5 R3]
    execute 4

/-- Explicit halting `ValidStack558` configuration in Mode `CL_n_n` (`L = [], R = []`). -/
private theorem validStack558_halt_CL_nil_nil :
    ValidStack558 (cfg_CL_n_n [] []) ∧
    ∃ cfg_halt, ((cfg_CL_n_n [] []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone := by
  refine ⟨isInStackSystem_to_validStack558 _ ⟨.CL_n_n, [], [], rfl⟩,
    ⟨⟨some E, ⟨0, Turing.ListBlank.cons (1 : Fin 2) default, default⟩⟩, ?_, rfl⟩⟩
  unfold cfg_CL_n_n
  execute 1

/-- Multi-step halting preimage in `ValidStack558`: `cfg_AR_0_n L [(0, 0)]` steps via
 `cfg_CB_00_n L []` to `tok_ER [1, 0] L []` and halts. -/
private theorem validStack558_halt_AR_0_n_zero_nil (L : List (ℕ × ℕ)) :
    ValidStack558 (cfg_AR_0_n L [(0, 0)]) ∧
    ∃ cfg_halt, ((cfg_AR_0_n L [(0, 0)]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have hV : ValidStack558 (cfg_AR_0_n L [(0, 0)]) :=
    isInStackSystem_to_validStack558 _ ⟨.AR_0_n, L, [(0, 0)], rfl⟩
  have h1 : (cfg_AR_0_n L [(0, 0)]) [target_tm]⊢⁺ cfg_CB_00_n L [] := by
    unfold cfg_AR_0_n cfg_CB_00_n
    rw [encRight_d0_s0 []]
    execute 1
  exact
    ⟨hV, tok_ER [1, 0] L [], stepPlus_trans h1 (cfg_CB_00_n_step L []), tok_ER_nil_isNone [1, 0] L⟩

/-- Multi-step halting preimage in `ValidStack558`: `cfg_AR_0_n L [(0, 0), (1, 0)]` steps via
 `cfg_CB_00_n L [(1, 0)]` and `tok_ER [1, 0] L [1]` to `tok_ER [1, 0, 1, 0] L []` and halts. -/
private theorem validStack558_halt_AR_0_n_zero_one (L : List (ℕ × ℕ)) :
    ValidStack558 (cfg_AR_0_n L [(0, 0), (1, 0)]) ∧
    ∃ cfg_halt, ((cfg_AR_0_n L [(0, 0), (1, 0)]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have hV : ValidStack558 (cfg_AR_0_n L [(0, 0), (1, 0)]) :=
    isInStackSystem_to_validStack558 _ ⟨.AR_0_n, L, [(0, 0), (1, 0)], rfl⟩
  have h1 : (cfg_AR_0_n L [(0, 0), (1, 0)]) [target_tm]⊢⁺ cfg_CB_00_n L [(1, 0)] := by
    unfold cfg_AR_0_n cfg_CB_00_n
    rw [encRight_d0_s0 [(1, 0)]]
    execute 1
  have h2 : (cfg_CB_00_n L [(1, 0)]) [target_tm]⊢⁺ tok_ER [1,
    0] L [1] := cfg_CB_00_n_step L [(1, 0)]
  exact ⟨hV, tok_ER [1, 0, 1, 0] L [],
    stepPlus_trans h1 (stepPlus_trans h2 (tok_ER_1 [1, 0] L [])),
    tok_ER_nil_isNone [1, 0, 1, 0] L⟩

/-- Multi-step halting preimage in `ValidStack558`: `cfg_BR_n_n L [(0, 0), (0, 0)]` steps via
 `cfg_AR_0_n (bumpHead L) [(0, 0)]` and `cfg_CB_00_n (bumpHead L) []` to `tok_ER [1,
   0] (bumpHead L) []` and halts. -/
private theorem validStack558_halt_BR_zero_zero (L : List (ℕ × ℕ)) :
    ValidStack558 (cfg_BR_n_n L [(0, 0), (0, 0)]) ∧
    ∃ cfg_halt, ((cfg_BR_n_n L [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have hV : ValidStack558 (cfg_BR_n_n L [(0, 0), (0, 0)]) :=
    isInStackSystem_to_validStack558 _ ⟨.BR_n_n, L, [(0, 0), (0, 0)], rfl⟩
  have h1 : (cfg_BR_n_n L [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg_AR_0_n (bumpHead L) [(0, 0)] := by
    unfold cfg_BR_n_n cfg_AR_0_n
    rw [encRight_d0_s0 [(0, 0)], ← encLeft_cons_one L]
    execute 4
  have h2 : (cfg_AR_0_n (bumpHead L) [(0, 0)]) [target_tm]⊢⁺ cfg_CB_00_n (bumpHead L) [] := by
    unfold cfg_AR_0_n cfg_CB_00_n
    rw [encRight_d0_s0 []]
    execute 1
  exact ⟨hV, tok_ER [1, 0] (bumpHead L) [],
    stepPlus_trans h1 (stepPlus_trans h2 (cfg_CB_00_n_step (bumpHead L) [])),
    tok_ER_nil_isNone [1, 0] (bumpHead L)⟩

/-- Multi-step halting preimage in `ValidStack558`: `cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []` steps
  via `cfg_AR_0_n ((0, 0) :: L) [(0, 0)]` to `tok_ER [1, 0] ((0, 0) :: L) []` and halts. -/
private theorem validStack558_halt_DL_one_zero_nil (L : List (ℕ × ℕ)) :
    ValidStack558 (cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []) ∧
    ∃ cfg_halt, ((cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have hV : ValidStack558 (cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []) :=
    isInStackSystem_to_validStack558 _ ⟨.DL_n_n, (1, 0) :: (0, 0) :: L, [], rfl⟩
  have h1 : (cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []) [target_tm]⊢⁺ cfg_AR_0_n ((0, 0) :: L) [(0,
    0)] := by
    unfold cfg_DL_n_n cfg_AR_0_n
    rw [encLeft_d1_s0 ((0, 0) :: L), encLeft_d0_s0 L, encRight_d0_s0 []]
    execute 7
  have h2 : (cfg_AR_0_n ((0, 0) :: L) [(0, 0)]) [target_tm]⊢⁺ cfg_CB_00_n ((0, 0) :: L) [] := by
    unfold cfg_AR_0_n cfg_CB_00_n
    rw [encRight_d0_s0 []]
    execute 1
  exact ⟨hV, tok_ER [1, 0] ((0, 0) :: L) [],
    stepPlus_trans h1 (stepPlus_trans h2 (cfg_CB_00_n_step ((0, 0) :: L) [])),
    tok_ER_nil_isNone [1, 0] ((0, 0) :: L)⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD
