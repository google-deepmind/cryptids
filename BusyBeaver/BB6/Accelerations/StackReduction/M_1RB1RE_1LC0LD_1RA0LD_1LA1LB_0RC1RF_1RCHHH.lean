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
# Busy Beaver Holdout `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`

Formal `HasStackReduction` proof for `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`,
a `(1, 1)` pair-stack (`dSym = 1, sSym = 0`), E1 sibling of
`1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 5, 1 => none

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

private theorem listblank_append_left_assoc (l₁ l₂ : List Γ) (s : ListBlank Γ) :
    (l₁ ++ l₂) +> s = l₁ +> (l₂ +> s) :=
  listblank_append_right_assoc l₁ l₂ s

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

-- ============================================================================

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encLeft R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl

@[simp] private theorem encRight_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl

@[simp] private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encLeft R) := rfl

private theorem encRight_mod1 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a, b) :: L) = encRight ((a, b % 1) :: L) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_left_assoc]
  rfl

private theorem encRight_d0_s0 (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_d1_s0 (L : List (ℕ × ℕ)) :
    encRight ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_d2_s0 (L : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRight L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_cons (n a b : ℕ) (L : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encRight ((a, b) :: L) = encRight ((a + n, b) :: L) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih];
      rw [← Nat.add_assoc, encRight_succ]

private theorem encLeft_mod1 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a, b) :: R) = encLeft ((a, b % 1) :: R) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: R) = (1 : Fin 2) >> encLeft ((a, b) :: R) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_left_assoc]
  rfl

private theorem encLeft_d0_s0 (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_d1_s0 (R : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_cons (n a b : ℕ) (R : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encLeft ((a, b) :: R) = encLeft ((a + n, b) :: R) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih];
      rw [← Nat.add_assoc, encLeft_succ]

private def bumpN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | n + 1, L => bumpHead (bumpN n L)

@[simp] private theorem encRight_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight L = encRight (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b L').symm

private theorem encRight_bumpN (n : ℕ) (L : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encRight L = encRight (bumpN n L) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih,
      bumpN, encRight_cons_one]

@[simp] private theorem encLeft_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft R = encLeft (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b R').symm

private theorem encLeft_bumpN (n : ℕ) (R : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encLeft R = encLeft (bumpN n R) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih,
      bumpN, encLeft_cons_one]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encRight_nil, encLeft_nil, encRight_cons_one, encLeft_cons_one, multiStep_zero,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  try rfl))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{A}}> (encRight L)

private def cfg_AL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{A}} (encRight L)

private def cfg_DL_0_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{D}} ([0] +> encRight L)

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{B}}> (encRight L)

private def cfg_CR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{C}}> (encRight L)

private inductive StackMode
  | AR_n_n
  | AL_n_n
  | DL_0_n
  | BR_n_n
  | CR_n_n
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR_n_n, L, R => cfg_AR_n_n R L
  | .AL_n_n, L, R => cfg_AL_n_n R L
  | .DL_0_n, L, R => cfg_DL_0_n R L
  | .BR_n_n, L, R => cfg_BR_n_n R L
  | .CR_n_n, L, R => cfg_CR_n_n R L

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def cfg_DL_00_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) <{{D}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight L)

private def encTokens : List ℕ → List (ℕ × ℕ) → ListBlank (Fin 2)
  | [], L3 => encRight L3
  | k :: K, L3 => (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encTokens K L3)

@[simp] private theorem encTokens_nil (L3 : List (ℕ × ℕ)) : encTokens [] L3 = encRight L3 := rfl

@[simp] private theorem encTokens_zero (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    encTokens (0 :: K) L3 = (0 : Fin 2) >> encTokens K L3 := rfl

@[simp] private theorem encTokens_succ (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    encTokens ((k + 1) :: K) L3 = (1 : Fin 2) >> encTokens (k :: K) L3 := by
  simp only [encTokens, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private def encLeftNat : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: R => (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeftNat R)

@[simp] private theorem encLeftNat_nil : encLeftNat [] = default := rfl

@[simp] private theorem encLeftNat_zero (R : List ℕ) :
    encLeftNat (0 :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encLeftNat R := rfl

@[simp] private theorem encLeftNat_succ (a : ℕ) (R : List ℕ) :
    encLeftNat ((a + 1) :: R) = (1 : Fin 2) >> encLeftNat (a :: R) := by
  simp only [encLeftNat, pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]

private theorem encLeft_eq_nat (R : List (ℕ × ℕ)) : encLeft R = encLeftNat (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨a, b⟩
    rw [encLeft_mod1 a b R, Nat.mod_one b, encLeft_run_s0 a R, ih]
    rfl

private theorem encLeftNat_eq (R : List ℕ) : encLeftNat R = encLeft (R.map (fun x => (x, 0))) := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    simp only [List.map_cons, encLeftNat, ih, encLeft_run_s0]

local macro "tstep" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [encTokens_nil, encTokens_zero, encTokens_succ, encLeftNat_nil, encLeftNat_zero,
    encLeftNat_succ, listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
        pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
          zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
            Nat.mul_one]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, Tape.write, encTokens_nil, encTokens_zero, encTokens_succ,
    encLeftNat_nil, encLeftNat_zero, encLeftNat_succ, listblank_append_cons, listblank_append_nil,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
        zero_cons_default, pow_zero_list, pow_succ_list, nil_append_list, cons_append_list,
          ones_append_cons_one, zeros_append_cons_zero, pow_append_pow, zeros_append_default,
            Nat.mul_zero, Nat.mul_add, Nat.mul_one]))

local macro "tfinish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [encTokens_nil, encTokens_zero, encTokens_succ, encLeftNat_nil, encLeftNat_zero,
    encLeftNat_succ, encRight_nil, encLeft_nil, encRight_cons_one, encLeft_cons_one, multiStep_zero,
      listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
        Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default, pow_zero_list,
          pow_succ_list, nil_append_list, cons_append_list, ones_append_cons_one,
            zeros_append_cons_zero, pow_append_pow, zeros_append_default, Nat.mul_zero, Nat.mul_add,
              Nat.mul_one]
  try rfl))

local macro "texecute" n:num : tactic => `(tactic| (
  iterate $n tstep
  tfinish))

private def tok_DL0 (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeftNat R) <{{D}} ((0 : Fin 2) >> encTokens K L3)

private def tok_AR (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeftNat R) {{A}}> (encTokens K L3)

private theorem tok_DL0_nil (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_DL0 K L3 []) [target_tm]⊢⁺ tok_AR K L3 [4] := by
  unfold tok_DL0 tok_AR; texecute 10

private theorem tok_DL0_0_nil (L3 : List (ℕ × ℕ)) :
    (tok_DL0 [] L3 [0]) [target_tm]⊢⁺ cfg_CR_n_n L3 [(3, 0)] := by
  change (tok_DL0 [] L3 [0]) [target_tm]⊢⁺ (encLeftNat [3]) {{C}}> (encRight L3)
  unfold tok_DL0; texecute 6

private theorem tok_DL0_0_zero (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_DL0 (0 :: K) L3 [0]) [target_tm]⊢⁺ tok_AR K L3 [4] := by
  unfold tok_DL0 tok_AR; texecute 7

private theorem tok_DL0_0_succ (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_DL0 ((k + 1) :: K) L3 [0]) [target_tm]⊢⁺ tok_AR (1 :: 1 :: k :: K) L3 [4] := by
  unfold tok_DL0 tok_AR; texecute 21

private theorem tok_DL0_00_nil (L3 : List (ℕ × ℕ)) :
    (tok_DL0 [] L3 [0, 0]) [target_tm]⊢⁺ cfg_CR_n_n L3 [(7, 0)] := by
  change (tok_DL0 [] L3 [0, 0]) [target_tm]⊢⁺ (encLeftNat [7]) {{C}}> (encRight L3)
  unfold tok_DL0; texecute 16

private theorem tok_DL0_00_zero (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_DL0 (0 :: K) L3 [0, 0]) [target_tm]⊢⁺ tok_AR K L3 [8] := by
  unfold tok_DL0 tok_AR; texecute 17

private theorem tok_DL0_00_succ (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_DL0 ((k + 1) :: K) L3 [0,
      0]) [target_tm]⊢⁺ tok_AR (1 :: 1 :: 1 :: 1 :: k :: K) L3 [4] := by
  unfold tok_DL0 tok_AR; texecute 35

private theorem tok_DL0_00c (K : List ℕ) (L3 : List (ℕ × ℕ)) (c : ℕ) (R : List ℕ) :
    (tok_DL0 K L3 (0 :: 0 :: c :: R)) [target_tm]⊢⁺ tok_DL0 (1 :: K) L3 ((c + 2) :: R) := by
  rcases c with _ | c <;> (unfold tok_DL0; texecute 8)

private theorem tok_DL0_0_succ_r (K : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R : List ℕ) :
    (tok_DL0 K L3 (0 :: (b + 1) :: R)) [target_tm]⊢⁺ tok_DL0 (2 :: K) L3 (b :: R) := by
  unfold tok_DL0; texecute 3

private theorem tok_DL0_1_nil (K : List ℕ) (L3 : List (ℕ × ℕ)) :
    (tok_DL0 K L3 [1]) [target_tm]⊢⁺ tok_AR (1 :: K) L3 [4] := by
  unfold tok_DL0 tok_AR; texecute 12

private theorem tok_DL0_1_cons (K : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R : List ℕ) :
    (tok_DL0 K L3 (1 :: b :: R)) [target_tm]⊢⁺ tok_DL0 (0 :: K) L3 ((b + 2) :: R) := by
  rcases b with _ | b <;> (unfold tok_DL0; texecute 7)

private theorem tok_DL0_add2 (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_DL0 K L3 ((a + 2) :: R)) [target_tm]⊢⁺ tok_DL0 (1 :: K) L3 (a :: R) := by
  unfold tok_DL0; texecute 2

private theorem tok_AR_single_0 (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR [0] L3 (a :: R)) [target_tm]⊢⁺ cfg_BR_n_n L3 (((a + 1) :: R).map (fun x => (x,
      0))) := by
  unfold tok_AR cfg_BR_n_n
  rw [ ← encLeftNat_eq ((a + 1) :: R) ]
  texecute 1

private theorem tok_AR_double_0 (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR [0,
      0] L3 (a :: R)) [target_tm]⊢⁺ cfg_DL_0_n (bumpHead L3) ((a :: R).map (fun x => (x, 0))) := by
  unfold tok_AR cfg_DL_0_n
  rw [ ← encLeftNat_eq (a :: R) ]
  texecute 3

private theorem tok_AR_00k (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (0 :: 0 :: k :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_DL0 ((k + 1) :: K) L3 (a :: R) := by
  unfold tok_AR tok_DL0; texecute 3

private theorem tok_AR_0_succ (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (0 :: (k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_DL0 (k :: K) L3 ((a + 1) :: R) := by
  unfold tok_AR tok_DL0; texecute 2

private theorem tok_AR_10 (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (1 :: 0 :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR K L3 (0 :: (a + 1) :: R) := by
  unfold tok_AR; texecute 3

private theorem tok_AR_11 (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (1 :: 1 :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR K L3 ((a + 4) :: R) := by
  unfold tok_AR; texecute 8

private theorem tok_AR_1_add2 (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (1 :: (k + 2) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_DL0 (k :: K) L3 ((a + 3) :: R) := by
  unfold tok_AR tok_DL0; texecute 8

private theorem tok_AR_20 (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (2 :: 0 :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR K L3 ((a + 4) :: R) := by
  unfold tok_AR; texecute 4

private theorem tok_AR_2_succ (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    (tok_AR (2 :: (k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_DL0 (k :: K) L3 ((a + 3) :: R) := by
  unfold tok_AR tok_DL0; texecute 4

private theorem tok_AR_add3_halts (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) :
    ∃ cfg_, ((tok_AR ((k + 3) :: K) L3 (a :: R)) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  refine
    ⟨⟨some F,
      ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> encLeftNat (a :: R), encTokens (k :: K) L3⟩⟩,
        ?_, Or.inr rfl⟩
  unfold tok_AR; texecute 2

private def wt : ℕ → ℕ
  | 0 => 1
  | k + 1 => k

private def W : List ℕ → ℕ
  | [] => 0
  | k :: K => wt k + W K

@[simp] private theorem wt_zero : wt 0 = 1 := rfl

@[simp] private theorem wt_succ (k : ℕ) : wt (k + 1) = k := rfl

@[simp] private theorem W_nil : W [] = 0 := rfl

@[simp] private theorem W_cons (k : ℕ) (K : List ℕ) : W (k :: K) = wt k + W K := rfl

private def countPos : List ℕ → ℕ
  | [] => 0
  | 0 :: K => countPos K
  | (_ + 1) :: K => countPos K + 1

@[simp] private theorem countPos_nil : countPos [] = 0 := rfl

@[simp] private theorem countPos_zero (K : List ℕ) : countPos (0 :: K) = countPos K := rfl

@[simp] private theorem countPos_succ (k : ℕ) (K : List ℕ) : countPos ((k + 1) :: K) = countPos K +
  1 := rfl

private def tokenScores (c : ℕ) : ℕ → List ℕ
  | 0 => [2 * c]
  | 1 => []
  | k + 2 => List.replicate (k + 1) (2 * c + 1)

@[simp] private theorem tokenScores_zero (c : ℕ) : tokenScores c 0 = [2 * c] := rfl

@[simp] private theorem tokenScores_one (c : ℕ) : tokenScores c 1 = [] := rfl

@[simp] private theorem tokenScores_add2 (c k : ℕ) : tokenScores c (k + 2) = List.replicate (k + 1)
  (2 * c + 1) := rfl

private def scores : List ℕ → List ℕ
  | [] => []
  | k :: K => scores K ++ tokenScores (countPos K) k

@[simp] private theorem scores_nil : scores [] = [] := rfl

@[simp] private theorem scores_zero (K : List ℕ) : scores (0 :: K) = scores K ++ [2 * countPos K] :=
  rfl

@[simp] private theorem scores_one (K : List ℕ) : scores (1 :: K) = scores K := by
  simp [scores]

@[simp] private theorem scores_add2 (k : ℕ) (K : List ℕ) :
    scores ((k + 2) :: K) = scores K ++ List.replicate (k + 1) (2 * countPos K + 1) := rfl

private theorem replicate_succ_r (k v : ℕ) : List.replicate (k + 1) v = List.replicate k v ++ [v] :=
  by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (v :: ·) ih

private theorem scores_add2_eq (k : ℕ) (K : List ℕ) :
    scores ((k + 2) :: K) = scores ((k + 1) :: K) ++ [2 * countPos K + 1] := by
  rcases k with _ | m
  · simp [scores]
  · simp only [scores_add2, replicate_succ_r (m + 1), List.append_assoc]

private theorem scores_length (K : List ℕ) : (scores K).length = W K := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    rcases k with _ | _ | k
    · simp [ih]; omega
    · simp [ih]
    · simp [ih]; omega

private inductive BoundedLex : ℕ → List ℕ → List ℕ → Prop
  | head {m x y : ℕ} {xs ys : List ℕ} :
      x < y → BoundedLex (m + 1) (x :: xs) (y :: ys)
  | cons {m z : ℕ} {xs ys : List ℕ} :
      BoundedLex m xs ys → BoundedLex (m + 1) (z :: xs) (z :: ys)

private theorem boundedLex_append (P : List ℕ) {m x y : ℕ} (rest ext : List ℕ)
    (hxy : x < y) (hlen : P.length < m) :
    BoundedLex m (P ++ (x :: ext)) (P ++ (y :: rest)) := by
  induction P generalizing m with
  | nil =>
    rcases m with _ | m'
    · omega
    · exact BoundedLex.head hxy
  | cons z P' ih =>
    rcases m with _ | m'
    · simp at hlen
    · simp only [List.cons_append]
      exact BoundedLex.cons (ih (by simp at hlen; omega))

private theorem boundedLex_acc_le (m : ℕ) (ih_m : ∀ xs, Acc (BoundedLex m) xs) (n : ℕ) :
    ∀ y ≤ n, ∀ ys, Acc (BoundedLex (m + 1)) (y :: ys) := by
  induction n with
  | zero =>
    intro y hy ys
    have hy0 : y = 0 := by omega
    subst hy0
    induction (ih_m ys) with
    | intro ys _ ih_ys =>
      refine Acc.intro (0 :: ys) (fun zs h => ?_)
      cases h with
      | head hlt => omega
      | cons hsub => exact ih_ys _ hsub
  | succ n ih_n =>
    intro y hy ys
    rcases Nat.of_le_succ hy with hle | rfl
    · exact ih_n y hle ys
    · induction (ih_m ys) with
      | intro ys _ ih_ys =>
        refine Acc.intro ((n + 1) :: ys) (fun zs h => ?_)
        cases h with
        | head hlt => exact ih_n _ (by omega) _
        | cons hsub => exact ih_ys _ hsub

private theorem boundedLex_acc (m : ℕ) (xs : List ℕ) : Acc (BoundedLex m) xs := by
  induction m generalizing xs with
  | zero => exact Acc.intro xs (fun _ h => nomatch h)
  | succ m ih_m =>
    rcases xs with _ | ⟨y, ys⟩
    · exact Acc.intro [] (fun _ h => nomatch h)
    · exact boundedLex_acc_le m ih_m y y (Nat.le_refl y) ys

private def OddList (R : List ℕ) : Prop := ∀ x ∈ R, x % 2 = 1

private theorem oddList_nil : OddList [] := fun _ h => nomatch h

private theorem ar0_odd_sweep_le (L3 : List (ℕ × ℕ)) (R : List ℕ)
    (h1 : ∀ (K : List ℕ),
      ∃ K', ((tok_DL0 K L3 (1 :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
            W K' = W K + R.length ∧
            ∃ ext, scores K' = scores K ++ ext)
    (n : ℕ) :
    ∀ (K : List ℕ) (a : ℕ), a ≤ n → a % 2 = 1 →
      ∃ K', ((tok_DL0 K L3 (a :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
            W K' = W K + R.length ∧
            ∃ ext, scores K' = scores K ++ ext := by
  induction n with
  | zero =>
    intro K a ha hodd; omega
  | succ n ih_n =>
    intro K a ha hodd
    rcases Nat.of_le_succ ha with hle | rfl
    · exact ih_n K a hle hodd
    · rcases n with _ | a'
      · exact h1 K
      · have hstep1 := tok_DL0_add2 K L3 a' R
        obtain ⟨K', hstep2, hW, ext, hsc⟩ := ih_n (1 :: K) a' (by omega) (by omega)
        refine ⟨K', stepPlus_trans hstep1 hstep2, by simp at hW ⊢; omega, ext, ?_⟩
        simpa using hsc

private theorem ar0_odd_sweep (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    ∀ (K : List ℕ) (a : ℕ), a % 2 = 1 → OddList R →
      ∃ K', ((tok_DL0 K L3 (a :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
            W K' = W K + R.length ∧
            ∃ ext, scores K' = scores K ++ ext := by
  induction R with
  | nil =>
    intro K a ha _
    refine ar0_odd_sweep_le L3 [] (fun K0 => ?_) a K a (Nat.le_refl a) ha
    exact ⟨1 :: K0, tok_DL0_1_nil K0 L3, by simp, [], by simp⟩
  | cons b R2 ih_R =>
    intro K a ha hR
    have hb : b % 2 = 1 := hR b (by simp)
    have hR2 : OddList R2 := fun x hx => hR x (by simp [hx])
    refine ar0_odd_sweep_le L3 (b :: R2) (fun K0 => ?_) a K a (Nat.le_refl a) ha
    have hstep1 := tok_DL0_1_cons K0 L3 b R2
    obtain ⟨K', hstep2, hW, ext, hsc⟩ := ih_R (0 :: K0) (b + 2) (by omega) hR2
    refine ⟨K', stepPlus_trans hstep1 hstep2, by simp at hW ⊢; omega, 2 * countPos K0 :: ext, ?_⟩
    simpa [List.append_assoc] using hsc

private theorem ar0_even_sweep_le (L3 : List (ℕ × ℕ)) (R : List ℕ)
    (h0 : ∀ (k : ℕ) (K : List ℕ),
      ∃ K', ((tok_DL0 ((k + 1) :: K) L3 (0 :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
            (W K' < W ((k + 1) :: K) + R.length + 1 ∨
             (W K' = W ((k + 1) :: K) + R.length + 1 ∧
              ∃ ext, scores K' = scores ((k + 1) :: K) ++ ext)))
    (n : ℕ) :
    ∀ (k : ℕ) (K : List ℕ) (a : ℕ), a ≤ n → a % 2 = 0 →
      ∃ K', ((tok_DL0 ((k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
            (W K' < W ((k + 1) :: K) + R.length + 1 ∨
             (W K' = W ((k + 1) :: K) + R.length + 1 ∧
              ∃ ext, scores K' = scores ((k + 1) :: K) ++ ext)) := by
  induction n with
  | zero =>
    intro k K a ha _
    have ha0 : a = 0 := by omega
    subst ha0
    exact h0 k K
  | succ n ih_n =>
    intro k K a ha heven
    rcases Nat.of_le_succ ha with hle | rfl
    · exact ih_n k K a hle heven
    · rcases n with _ | a'
      · omega
      · have hstep1 := tok_DL0_add2 ((k + 1) :: K) L3 a' R
        obtain ⟨K', hstep2, hres⟩ := ih_n 0 ((k + 1) :: K) a' (by omega) (by omega)
        refine ⟨K', stepPlus_trans hstep1 hstep2, ?_⟩
        rcases hres with hlt | ⟨heq, ext, hsc⟩
        · exact Or.inl (by simp at hlt ⊢; omega)
        · exact Or.inr ⟨by simp at heq ⊢; omega, ext, by simpa using hsc⟩

private theorem ar0_even_sweep (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    ∀ (k : ℕ) (K : List ℕ) (a : ℕ), a % 2 = 0 → OddList R →
      ∃ K', ((tok_DL0 ((k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
            (W K' < W ((k + 1) :: K) + R.length + 1 ∨
             (W K' = W ((k + 1) :: K) + R.length + 1 ∧
              ∃ ext, scores K' = scores ((k + 1) :: K) ++ ext)) := by
  induction R with
  | nil =>
    intro k K a ha _
    refine ar0_even_sweep_le L3 [] (fun k0 K0 => ?_) a k K a (Nat.le_refl a) ha
    refine ⟨1 :: 1 :: k0 :: K0, tok_DL0_0_succ k0 K0 L3, ?_⟩
    rcases k0 with _ | m
    · exact Or.inr ⟨by simp; omega, [2 * countPos K0], by simp⟩
    · exact Or.inl (by simp)
  | cons b R2 ih_R =>
    intro k K a ha hR
    have hb : b % 2 = 1 := hR b (by simp)
    have hR2 : OddList R2 := fun x hx => hR x (by simp [hx])
    refine ar0_even_sweep_le L3 (b :: R2) (fun k0 K0 => ?_) a k K a (Nat.le_refl a) ha
    rcases b with _ | b'
    · omega
    · have hstep1 := tok_DL0_0_succ_r ((k0 + 1) :: K0) L3 b' R2
      obtain ⟨K', hstep2, hres⟩ := ih_R 1 ((k0 + 1) :: K0) b' (by omega) hR2
      refine ⟨K', stepPlus_trans hstep1 hstep2, ?_⟩
      rcases hres with hlt | ⟨heq, ext, hsc⟩
      · exact Or.inl (by simp at hlt ⊢; omega)
      · refine Or.inr ⟨by simp at heq ⊢; omega, (2 * countPos ((k0 + 1) :: K0) + 1) :: ext, ?_⟩
        simpa [List.append_assoc] using hsc

private theorem ar0_initial_sweep_head (L3 : List (ℕ × ℕ)) (R1 : List ℕ)
    (h0 : ∀ (K : List ℕ),
      (∃ cfg_, ((tok_DL0 K L3 (0 :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨
      (∃ K' a', ((tok_DL0 K L3 (0 :: R1)) [target_tm]⊢⁺ tok_AR K' L3 [a']) ∧ a' % 2 = 0))
    (h1 : ∀ (K : List ℕ),
      (∃ cfg_, ((tok_DL0 K L3 (1 :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨
      (∃ K' a', ((tok_DL0 K L3 (1 :: R1)) [target_tm]⊢⁺ tok_AR K' L3 [a']) ∧ a' % 2 = 0))
    (m : ℕ) :
    ∀ (K : List ℕ) (a : ℕ), a ≤ m →
      (∃ cfg_, ((tok_DL0 K L3 (a :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨
      (∃ K' a', ((tok_DL0 K L3 (a :: R1)) [target_tm]⊢⁺ tok_AR K' L3 [a']) ∧ a' % 2 = 0) := by
  induction m with
  | zero =>
    intro K a ha
    have ha0 : a = 0 := by omega
    subst ha0
    exact h0 K
  | succ m ih_m =>
    intro K a ha
    rcases Nat.of_le_succ ha with hle | rfl
    · exact ih_m K a hle
    · rcases m with _ | a'
      · exact h1 K
      · have hstep1 := tok_DL0_add2 K L3 a' R1
        rcases ih_m (1 :: K) a' (by omega) with ⟨cfg_, hstep2, hsys⟩ | ⟨K', a'', hstep2, heven⟩
        · exact Or.inl ⟨cfg_, stepPlus_trans hstep1 hstep2, hsys⟩
        · exact Or.inr ⟨K', a'', stepPlus_trans hstep1 hstep2, heven⟩

private theorem ar0_initial_sweep_len (L3 : List (ℕ × ℕ)) (n : ℕ) :
    ∀ (R : List ℕ), R.length ≤ n → ∀ (K : List ℕ),
      (∃ cfg_, ((tok_DL0 K L3 R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨
      (∃ K' a', ((tok_DL0 K L3 R) [target_tm]⊢⁺ tok_AR K' L3 [a']) ∧ a' % 2 = 0) := by
  induction n with
  | zero =>
    intro R hlen K
    cases R with
    | nil => exact Or.inr ⟨K, 4, tok_DL0_nil K L3, by decide⟩
    | cons _ _ => simp at hlen
  | succ n ih_n =>
    intro R hlen K
    rcases R with _ | ⟨a, R1⟩
    · exact Or.inr ⟨K, 4, tok_DL0_nil K L3, by decide⟩
    · refine ar0_initial_sweep_head L3 R1 (fun K0 => ?_) (fun K0 => ?_) a K a (Nat.le_refl a)
      · rcases R1 with _ | ⟨b, R2⟩
        · rcases K0 with _ | ⟨k, K'⟩
          · exact Or.inl ⟨cfg_CR_n_n L3 [(3, 0)], tok_DL0_0_nil L3, ⟨.CR_n_n, [(3, 0)], L3, rfl⟩⟩
          · rcases k with _ | k'
            · exact Or.inr ⟨K', 4, tok_DL0_0_zero K' L3, by decide⟩
            · exact Or.inr ⟨1 :: 1 :: k' :: K', 4, tok_DL0_0_succ k' K' L3, by decide⟩
        · rcases b with _ | b'
          · rcases R2 with _ | ⟨c, R3⟩
            · rcases K0 with _ | ⟨k, K'⟩
              · exact Or.inl
                  ⟨cfg_CR_n_n L3 [(7, 0)], tok_DL0_00_nil L3, ⟨.CR_n_n, [(7, 0)], L3, rfl⟩⟩
              · rcases k with _ | k'
                · exact Or.inr ⟨K', 8, tok_DL0_00_zero K' L3, by decide⟩
                · exact Or.inr
                    ⟨1 :: 1 :: 1 :: 1 :: k' :: K', 4, tok_DL0_00_succ k' K' L3, by decide⟩
            · have hstep1 := tok_DL0_00c K0 L3 c R3
              rcases ih_n ((c + 2) :: R3)
                (by simp at hlen ⊢; omega) (1 :: K0) with ⟨cfg_, hstep2, hsys⟩ |
                  ⟨K', a', hstep2, heven⟩
              · exact Or.inl ⟨cfg_, stepPlus_trans hstep1 hstep2, hsys⟩
              · exact Or.inr ⟨K', a', stepPlus_trans hstep1 hstep2, heven⟩
          · have hstep1 := tok_DL0_0_succ_r K0 L3 b' R2
            rcases ih_n (b' :: R2)
              (by simp at hlen ⊢; omega) (2 :: K0) with ⟨cfg_, hstep2, hsys⟩ |
                ⟨K', a', hstep2, heven⟩
            · exact Or.inl ⟨cfg_, stepPlus_trans hstep1 hstep2, hsys⟩
            · exact Or.inr ⟨K', a', stepPlus_trans hstep1 hstep2, heven⟩
      · rcases R1 with _ | ⟨b, R2⟩
        · exact Or.inr ⟨1 :: K0, 4, tok_DL0_1_nil K0 L3, by decide⟩
        · have hstep1 := tok_DL0_1_cons K0 L3 b R2
          rcases ih_n ((b + 2) :: R2)
            (by simp at hlen ⊢; omega) (0 :: K0) with ⟨cfg_, hstep2, hsys⟩ | ⟨K', a', hstep2, heven⟩
          · exact Or.inl ⟨cfg_, stepPlus_trans hstep1 hstep2, hsys⟩
          · exact Or.inr ⟨K', a', stepPlus_trans hstep1 hstep2, heven⟩

private theorem bl_step_macro_len (L3 : List (ℕ × ℕ)) (n : ℕ) :
    ∀ (K : List ℕ), K.length ≤ n → ∀ (a : ℕ) (R : List ℕ), a % 2 = 0 → OddList R →
      (∃ cfg_, ((tok_AR K L3 (a :: R)) [target_tm]⊢* cfg_) ∧
               (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)) ∨
      (∃ K' a' R', ((tok_AR K L3 (a :: R)) [target_tm]⊢⁺ tok_AR K' L3 (a' :: R')) ∧
                   a' % 2 = 0 ∧ OddList R' ∧ W K' + R'.length < W K + R.length) ∨
      (∃ K' P x y rest ext, ((tok_AR K L3 (a :: R)) [target_tm]⊢⁺ tok_AR K' L3 [4]) ∧
                            W K' = W K + R.length ∧ x < y ∧
                            scores K = P ++ (y :: rest) ∧ scores K' = P ++ (x :: ext)) := by
  induction n with
  | zero =>
    intro K hlen a R _ _
    cases K with
    | nil =>
      refine Or.inl ⟨cfg_AR_n_n L3 ((a :: R).map (fun x => (x, 0))), ⟨0, ?_⟩,
        Or.inl ⟨.AR_n_n, (a :: R).map (fun x => (x, 0)), L3, rfl⟩⟩
      unfold tok_AR cfg_AR_n_n
      rw [encTokens_nil, encLeftNat_eq]
      rfl
    | cons _ _ => simp at hlen
  | succ n ih_n =>
    intro K hlen a R ha hR
    rcases K with _ | ⟨k1, K1⟩
    · refine Or.inl ⟨cfg_AR_n_n L3 ((a :: R).map (fun x => (x, 0))), ⟨0, ?_⟩,
        Or.inl ⟨.AR_n_n, (a :: R).map (fun x => (x, 0)), L3, rfl⟩⟩
      unfold tok_AR cfg_AR_n_n
      rw [encTokens_nil, encLeftNat_eq]
      rfl
    · rcases k1 with _ | _ | _ | k1'
      · rcases K1 with _ | ⟨k2, K2⟩
        · exact Or.inl ⟨cfg_BR_n_n L3 (((a + 1) :: R).map (fun x => (x, 0))),
            stepPlus_stepStar (tok_AR_single_0 L3 a R),
            Or.inl ⟨.BR_n_n, ((a + 1) :: R).map (fun x => (x, 0)), L3, rfl⟩⟩
        · rcases k2 with _ | k2'
          · rcases K2 with _ | ⟨k3, K3⟩
            · exact Or.inl ⟨cfg_DL_0_n (bumpHead L3) ((a :: R).map (fun x => (x, 0))),
                stepPlus_stepStar (tok_AR_double_0 L3 a R),
                Or.inl ⟨.DL_0_n, (a :: R).map (fun x => (x, 0)), bumpHead L3, rfl⟩⟩
            · have hstep1 := tok_AR_00k k3 K3 L3 a R
              obtain ⟨K', hstep2, hres⟩ := ar0_even_sweep L3 R k3 K3 a ha hR
              have hstep := stepPlus_trans hstep1 hstep2
              rcases k3 with _ | m
              · refine Or.inr (Or.inl ⟨K', 4, [], hstep, by decide, oddList_nil, ?_⟩)
                rcases hres with hlt | ⟨heq, _⟩
                · simp at hlt ⊢; omega
                · simp at heq ⊢; omega
              · rcases hres with hlt | ⟨heq, ext, hsc⟩
                · refine Or.inr (Or.inl ⟨K', 4, [], hstep, by decide, oddList_nil, ?_⟩)
                  simp at hlt ⊢; omega
                · refine Or.inr (Or.inr ⟨K', scores ((m + 1) :: K3), 2 * countPos K3 + 1,
                    2 * (countPos K3 + 1), [2 * (countPos K3 + 1)], ext, hstep,
                    by simp at heq ⊢; omega, by omega, ?_, ?_⟩)
                  · simp [List.append_assoc]
                  · rw [scores_add2_eq m K3] at hsc
                    simpa [List.append_assoc] using hsc
          · have hstep1 := tok_AR_0_succ k2' K2 L3 a R
            obtain ⟨K', hstep2, hW, ext, hsc⟩ := ar0_odd_sweep L3 R (k2' :: K2) (a + 1)
              (by omega) hR
            have hstep := stepPlus_trans hstep1 hstep2
            rcases k2' with _ | m
            · refine Or.inr (Or.inr ⟨K', scores K2, 2 * countPos K2, 2 * (countPos K2 + 1),
                [], ext, hstep, by simp at hW ⊢; omega, by omega, by simp, ?_⟩)
              simpa [List.append_assoc] using hsc
            · refine Or.inr (Or.inl ⟨K', 4, [], hstep, by decide, oddList_nil, ?_⟩)
              simp at hW ⊢; omega
      · rcases K1 with _ | ⟨k2, K2⟩
        · refine Or.inl ⟨cfg_AR_n_n ((0, 0) :: L3) ((a :: R).map (fun x => (x, 0))), ⟨0, ?_⟩,
            Or.inl ⟨.AR_n_n, (a :: R).map (fun x => (x, 0)), (0, 0) :: L3, rfl⟩⟩
          unfold tok_AR cfg_AR_n_n
          rw [encTokens_succ, encTokens_zero, encTokens_nil, encRight_d0_s0, encLeftNat_eq]
          rfl
        · rcases k2 with _ | _ | k2'
          · have hstep1 := tok_AR_10 K2 L3 a R
            have hR' : OddList ((a + 1) :: R) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hR x hx'
            rcases ih_n K2 (by simp at hlen; omega) 0 ((a + 1) :: R) (by decide) hR' with
              ⟨cfg_, hstep2, hsys⟩ |
              ⟨K', a', R', hstep2, ha', hR'', hW⟩ |
              ⟨K', P, x, y, rest, ext, hstep2, hW, hxy, hsc1, hsc2⟩
            · exact Or.inl
                ⟨cfg_, stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep1 hstep2), hsys⟩
            · refine Or.inr (Or.inl ⟨K', a', R', stepPlus_trans hstep1 hstep2, ha', hR'', ?_⟩)
              simp at hW ⊢; omega
            · refine Or.inr (Or.inr ⟨K', P, x, y, rest ++ [2 * countPos K2], ext,
                stepPlus_trans hstep1 hstep2, by simp at hW ⊢; omega, hxy, ?_, hsc2⟩)
              simp [hsc1, List.append_assoc]
          · have hstep1 := tok_AR_11 K2 L3 a R
            rcases ih_n K2 (by simp at hlen; omega) (a + 4) R (by omega) hR with
              ⟨cfg_, hstep2, hsys⟩ |
              ⟨K', a', R', hstep2, ha', hR'', hW⟩ |
              ⟨K', P, x, y, rest, ext, hstep2, hW, hxy, hsc1, hsc2⟩
            · exact Or.inl
                ⟨cfg_, stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep1 hstep2), hsys⟩
            · refine Or.inr (Or.inl ⟨K', a', R', stepPlus_trans hstep1 hstep2, ha', hR'', ?_⟩)
              simp at hW ⊢; omega
            · refine Or.inr (Or.inr ⟨K', P, x, y, rest, ext,
                stepPlus_trans hstep1 hstep2, by simp at hW ⊢; omega, hxy, ?_, hsc2⟩)
              simpa using hsc1
          · have hstep1 := tok_AR_1_add2 k2' K2 L3 a R
            obtain ⟨K', hstep2, hW, ext, hsc⟩ := ar0_odd_sweep L3 R (k2' :: K2) (a + 3)
              (by omega) hR
            have hstep := stepPlus_trans hstep1 hstep2
            rcases k2' with _ | m
            · refine Or.inr (Or.inr ⟨K', scores K2, 2 * countPos K2, 2 * countPos K2 + 1,
                [], ext, hstep, by simp at hW ⊢; omega, by omega, by simp, ?_⟩)
              simpa [List.append_assoc] using hsc
            · refine Or.inr (Or.inl ⟨K', 4, [], hstep, by decide, oddList_nil, ?_⟩)
              simp at hW ⊢; omega
      · rcases K1 with _ | ⟨k2, K2⟩
        · refine Or.inl ⟨cfg_AR_n_n ((1, 0) :: L3) ((a :: R).map (fun x => (x, 0))), ⟨0, ?_⟩,
            Or.inl ⟨.AR_n_n, (a :: R).map (fun x => (x, 0)), (1, 0) :: L3, rfl⟩⟩
          unfold tok_AR cfg_AR_n_n
          rw [encTokens_succ, encTokens_succ, encTokens_zero, encTokens_nil, encRight_d1_s0,
            encLeftNat_eq]
          rfl
        · rcases k2 with _ | k2'
          · refine Or.inr (Or.inl ⟨K2, a + 4, R, tok_AR_20 K2 L3 a R, by omega, hR, ?_⟩)
            simp; omega
          · have hstep1 := tok_AR_2_succ k2' K2 L3 a R
            obtain ⟨K', hstep2, hW, ext, hsc⟩ := ar0_odd_sweep L3 R (k2' :: K2) (a + 3)
              (by omega) hR
            have hstep := stepPlus_trans hstep1 hstep2
            rcases k2' with _ | m
            · refine Or.inr (Or.inr ⟨K', scores K2, 2 * countPos K2, 2 * (countPos K2 + 1) + 1,
                [], ext, hstep, by simp at hW ⊢; omega, by omega, by simp, ?_⟩)
              simpa [List.append_assoc] using hsc
            · refine Or.inr (Or.inl ⟨K', 4, [], hstep, by decide, oddList_nil, ?_⟩)
              simp at hW ⊢; omega
      · obtain ⟨cfg_, hstep, hsys⟩ := tok_AR_add3_halts k1' K1 L3 a R
        exact Or.inl ⟨cfg_, stepPlus_stepStar hstep, hsys⟩

private theorem bl_terminates_acc (L3 : List (ℕ × ℕ)) (m : ℕ)
    (ih_m : ∀ (K : List ℕ) (a : ℕ) (R : List ℕ),
      W K + R.length < m → a % 2 = 0 → OddList R →
      ∃ cfg_, ((tok_AR K L3 (a :: R)) [target_tm]⊢* cfg_) ∧
              (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone))
    (S : List ℕ) (hacc : Acc (BoundedLex m) S) :
    ∀ (K : List ℕ) (a : ℕ) (R : List ℕ),
      scores K = S → W K + R.length = m → a % 2 = 0 → OddList R →
      ∃ cfg_, ((tok_AR K L3 (a :: R)) [target_tm]⊢* cfg_) ∧
              (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  induction hacc with
  | intro S _ ih_acc =>
    intro K a R hS hm ha hR
    rcases bl_step_macro_len L3 K.length K (Nat.le_refl K.length) a R ha hR with
      ⟨cfg_, hstep, hsys⟩ |
      ⟨K', a', R', hstep, ha', hR', hlt⟩ |
      ⟨K', P, x, y, rest, ext, hstep, hW, hxy, hsc1, hsc2⟩
    · exact ⟨cfg_, hstep, hsys⟩
    · obtain ⟨cfg_, hstep2, hsys⟩ := ih_m K' a' R' (by omega) ha' hR'
      exact ⟨cfg_, stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hstep2), hsys⟩
    · have hlenP : P.length < m := by
        have hlenK := scores_length K
        rw [hsc1, List.length_append, List.length_cons] at hlenK
        omega
      have hlex : BoundedLex m (scores K') S := by
        rw [← hS, hsc1, hsc2]
        exact boundedLex_append P rest ext hxy hlenP
      obtain ⟨cfg_, hstep2, hsys⟩ := ih_acc (scores K') hlex K' 4 [] rfl (by simp; omega)
        (by decide) oddList_nil
      exact ⟨cfg_, stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hstep2), hsys⟩

private theorem bl_terminates_le (L3 : List (ℕ × ℕ)) (n : ℕ) :
    ∀ (m : ℕ), m ≤ n → ∀ (K : List ℕ) (a : ℕ) (R : List ℕ),
      W K + R.length = m → a % 2 = 0 → OddList R →
      ∃ cfg_, ((tok_AR K L3 (a :: R)) [target_tm]⊢* cfg_) ∧
              (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  induction n with
  | zero =>
    intro m hm K a R hW ha hR
    have hm0 : m = 0 := by omega
    subst hm0
    exact bl_terminates_acc L3 0 (fun _ _ _ hlt => by
      omega) (scores K) (boundedLex_acc 0 (scores K)) K a R rfl hW ha hR
  | succ n ih_n =>
    intro m hm K a R hW ha hR
    rcases Nat.of_le_succ hm with hle | rfl
    · exact ih_n m hle K a R hW ha hR
    · refine bl_terminates_acc L3 (n + 1) (fun K' a' R' hlt ha' hR' => ?_)
        (scores K) (boundedLex_acc (n + 1) (scores K)) K a R rfl hW ha hR
      exact ih_n (W K' + R'.length) (by omega) K' a' R' rfl ha' hR'

private theorem mode_DL_00_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_DL_00_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  have hinit : cfg_DL_00_n L R = tok_DL0 [0] L (R.map Prod.fst) := by
    unfold cfg_DL_00_n tok_DL0
    rw [encTokens_zero, encTokens_nil, encLeft_eq_nat]
  rw [hinit]
  rcases ar0_initial_sweep_len L (R.map Prod.fst).length (R.map Prod.fst) (Nat.le_refl _) [0] with
    ⟨cfg_, hstep, hsys⟩ | ⟨K', a', hstep, heven⟩
  · exact ⟨cfg_, hstep, Or.inl hsys⟩
  · obtain ⟨cfg_, hstep2, hsys⟩ := bl_terminates_le L (W K' + [].length) (W K' + [].length)
      (Nat.le_refl _) K' a' [] rfl heven oddList_nil
    exact ⟨cfg_, stepPlus_stepStar_stepPlus hstep hstep2, hsys⟩

-- ============================================================================

-- Mode Closure Lemmas

-- ============================================================================

private theorem mode_AR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_BR_n_n [] (bumpHead R), ?_, Or.inl ⟨.BR_n_n, bumpHead R, [], rfl⟩⟩
    unfold cfg_AR_n_n cfg_BR_n_n
    rw [← encLeft_cons_one R]
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · rcases L3 with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine
          ⟨cfg_AR_n_n [] ((0, 0) :: bumpHead R), ?_, Or.inl
            ⟨.AR_n_n, (0, 0) :: bumpHead R, [], rfl⟩⟩
        unfold cfg_AR_n_n
        rw [encRight_mod1 0 b2 [], Nat.mod_one b2, encRight_d0_s0 [], encLeft_d0_s0 (bumpHead R),
          ← encLeft_cons_one R]
        iterate 3 step
        finish
      · rcases a6 with _ | a10
        · rcases L8 with _ | ⟨⟨a11, b12⟩, L13⟩
          · refine
              ⟨cfg_AR_n_n [] (bumpHead (bumpHead (bumpHead (bumpHead R)))), ?_, Or.inl
                ⟨.AR_n_n, bumpHead (bumpHead (bumpHead (bumpHead R))), [], rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod1 0 b2 (((0), b7) :: []), Nat.mod_one b2,
              encRight_d0_s0 (((0), b7) :: []), encRight_mod1 0 b7 [], Nat.mod_one b7,
                encRight_d0_s0 [], ← encLeft_cons_one (bumpHead (bumpHead (bumpHead R))),
                  ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
                    ← encLeft_cons_one R]
            iterate 8 step
            finish
          · refine
              ⟨cfg_AR_n_n ((a11, 0) :: L13) (bumpHead (bumpHead (bumpHead (bumpHead R)))), ?_,
                Or.inl ⟨.AR_n_n, bumpHead (bumpHead (bumpHead (bumpHead R))), (a11, 0) :: L13, rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod1 0 b2 (((0), b7) :: ((a11, b12) :: L13)), Nat.mod_one b2,
              encRight_d0_s0 (((0), b7) :: ((a11, b12) :: L13)),
                encRight_mod1 0 b7 ((a11, b12) :: L13), Nat.mod_one b7,
                  encRight_d0_s0 ((a11, b12) :: L13), encRight_mod1 a11 b12 L13, Nat.mod_one b12,
                    encRight_run_s0 a11 L13, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead R))),
                      ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
                        ← encLeft_cons_one R]
            iterate 8 step
            finish
        · refine
            ⟨cfg_AR_n_n ((1, 0) :: (a10, 0) :: L8) R, ?_, Or.inl
              ⟨.AR_n_n, R, (1, 0) :: (a10, 0) :: L8, rfl⟩⟩
          unfold cfg_AR_n_n
          rw [encRight_mod1 0 b2 (((a10 + 1), b7) :: L8), Nat.mod_one b2,
            encRight_d0_s0 (((a10 + 1), b7) :: L8), encRight_mod1 (a10 + 1) b7 L8, Nat.mod_one b7,
              encRight_succ a10 0 L8, encRight_run_s0 a10 L8, encRight_d1_s0 ((a10, 0) :: L8),
                encRight_run_s0 a10 L8]
          iterate 4 step
          finish
    · rcases a5 with _ | a15
      · rcases L3 with _ | ⟨⟨a16, b17⟩, L18⟩
        · refine
            ⟨cfg_CR_n_n [] (bumpHead (bumpHead (bumpHead R))), ?_, Or.inl
              ⟨.CR_n_n, bumpHead (bumpHead (bumpHead R)), [], rfl⟩⟩
          unfold cfg_AR_n_n cfg_CR_n_n
          rw [encRight_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encRight_d1_s0 [],
            ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
              ← encLeft_cons_one R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_CR_n_n ((a16, 0) :: L18) (bumpHead (bumpHead (bumpHead R))), ?_, Or.inl
              ⟨.CR_n_n, bumpHead (bumpHead (bumpHead R)), (a16, 0) :: L18, rfl⟩⟩
          unfold cfg_AR_n_n cfg_CR_n_n
          rw [encRight_mod1 ((0) + 1) b2 ((a16, b17) :: L18), Nat.mod_one b2,
            encRight_d1_s0 ((a16, b17) :: L18), encRight_mod1 a16 b17 L18, Nat.mod_one b17,
              encRight_run_s0 a16 L18, ← encLeft_cons_one (bumpHead (bumpHead R)),
                ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
          iterate 3 step
          finish
      · refine
          ⟨⟨some F,
            ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> encLeft R,
              (([1] : List (Fin 2)) ^ a15) +> ((0 : Fin 2) >> encRight L3)⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_AR_n_n
        rw [encRight_mod1 ((a15 + 1) + 1) b2 L3, Nat.mod_one b2, encRight_succ (a15 + 1) 0 L3,
          encRight_succ a15 0 L3, encRight_run_s0 a15 L3]
        iterate 2 step
        finish

private theorem mode_AL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · refine ⟨cfg_BR_n_n [] [(0, 0)], ?_, Or.inl ⟨.BR_n_n, [(0, 0)], [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]
      iterate 1 step
      finish
    · refine
        ⟨cfg_BR_n_n ((a5, 0) :: L7) [(0, 0)], ?_, Or.inl ⟨.BR_n_n, [(0, 0)], (a5, 0) :: L7, rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encRight_mod1 a5 b6 L7, Nat.mod_one b6, encRight_run_s0 a5 L7, encLeft_d0_s0 []]
      iterate 1 step
      finish
  · rcases L with _ | ⟨⟨a9, b10⟩, L11⟩
    · refine
        ⟨cfg_AR_n_n [] ((0, 0) :: (a1, 0) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 0) :: (a1, 0) :: R3, [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_AR_n_n
      rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3,
        encLeft_d0_s0 ((a1, 0) :: R3), encLeft_run_s0 a1 R3]
      iterate 3 step
      finish
    · rcases a9 with _ | a13
      · rcases L11 with _ | ⟨⟨a14, b15⟩, L16⟩
        · refine
            ⟨cfg_CR_n_n [] ((a1 + 1 + 1, 0) :: R3), ?_, Or.inl
              ⟨.CR_n_n, (a1 + 1 + 1, 0) :: R3, [], rfl⟩⟩
          unfold cfg_AL_n_n cfg_CR_n_n
          rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3, encRight_mod1 0 b10 [],
            Nat.mod_one b10, encRight_d0_s0 [], encLeft_succ (a1 + 1) 0 R3, encLeft_succ a1 0 R3,
              encLeft_run_s0 a1 R3]
          iterate 3 step
          finish
        · refine
            ⟨cfg_CR_n_n ((a14, 0) :: L16) ((a1 + 1 + 1, 0) :: R3), ?_, Or.inl
              ⟨.CR_n_n, (a1 + 1 + 1, 0) :: R3, (a14, 0) :: L16, rfl⟩⟩
          unfold cfg_AL_n_n cfg_CR_n_n
          rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3,
            encRight_mod1 0 b10 ((a14, b15) :: L16), Nat.mod_one b10,
              encRight_d0_s0 ((a14, b15) :: L16), encRight_mod1 a14 b15 L16, Nat.mod_one b15,
                encRight_run_s0 a14 L16, encLeft_succ (a1 + 1) 0 R3, encLeft_succ a1 0 R3,
                  encLeft_run_s0 a1 R3]
          iterate 3 step
          finish
      · refine
          ⟨⟨some F,
            ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a1) +>
              ((0 : Fin 2) >> encLeft R3),
                (([1] : List (Fin 2)) ^ a13) +> ((0 : Fin 2) >> encRight L11)⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_AL_n_n
        rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3,
          encRight_mod1 (a13 + 1) b10 L11, Nat.mod_one b10, encRight_succ a13 0 L11,
            encRight_run_s0 a13 L11]
        iterate 2 step
        finish

private theorem mode_DL_0_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_DL_0_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_AL_n_n ((0, 0) :: L) [], ?_, Or.inl ⟨.AL_n_n, [], (0, 0) :: L, rfl⟩⟩
    unfold cfg_DL_0_n cfg_AL_n_n
    rw [encRight_d0_s0 L]
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
      · refine ⟨cfg_AR_n_n ((1, 0) :: L) [(0, 0)], ?_, Or.inl ⟨.AR_n_n, [(0, 0)], (1, 0) :: L, rfl⟩⟩
        unfold cfg_DL_0_n cfg_AR_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d1_s0 L]
        iterate 3 step
        finish
      · rcases a6 with _ | a10
        · rcases R8 with _ | ⟨⟨a11, b12⟩, R13⟩
          · refine
              ⟨cfg_AL_n_n ((0, 0) :: (1, 0) :: L) [], ?_, Or.inl
                ⟨.AL_n_n, [], (0, 0) :: (1, 0) :: L, rfl⟩⟩
            unfold cfg_DL_0_n cfg_AL_n_n
            rw [encLeft_mod1 0 b2 (((0), b7) :: []), Nat.mod_one b2,
              encLeft_d0_s0 (((0), b7) :: []), encLeft_mod1 0 b7 [], Nat.mod_one b7,
                encLeft_d0_s0 [], encRight_d0_s0 ((1, 0) :: L), encRight_d1_s0 L]
            iterate 4 step
            finish
          · refine
              ⟨cfg_AL_n_n ((0, 0) :: (1, 0) :: L) ((a11, 0) :: R13), ?_, Or.inl
                ⟨.AL_n_n, (a11, 0) :: R13, (0, 0) :: (1, 0) :: L, rfl⟩⟩
            unfold cfg_DL_0_n cfg_AL_n_n
            rw [encLeft_mod1 0 b2 (((0), b7) :: ((a11, b12) :: R13)), Nat.mod_one b2,
              encLeft_d0_s0 (((0), b7) :: ((a11, b12) :: R13)),
                encLeft_mod1 0 b7 ((a11, b12) :: R13), Nat.mod_one b7,
                  encLeft_d0_s0 ((a11, b12) :: R13), encLeft_mod1 a11 b12 R13, Nat.mod_one b12,
                    encLeft_run_s0 a11 R13, encRight_d0_s0 ((1, 0) :: L), encRight_d1_s0 L]
            iterate 4 step
            finish
        · refine
            ⟨cfg_CR_n_n ((2, 0) :: L) ((a10, 0) :: R8), ?_, Or.inl
              ⟨.CR_n_n, (a10, 0) :: R8, (2, 0) :: L, rfl⟩⟩
          unfold cfg_DL_0_n cfg_CR_n_n
          rw [encLeft_mod1 0 b2 (((a10 + 1), b7) :: R8), Nat.mod_one b2,
            encLeft_d0_s0 (((a10 + 1), b7) :: R8), encLeft_mod1 (a10 + 1) b7 R8, Nat.mod_one b7,
              encLeft_succ a10 0 R8, encLeft_run_s0 a10 R8, encRight_d2_s0 L]
          iterate 2 step
          finish
    · rcases a5 with _ | a15
      · rcases R3 with _ | ⟨⟨a16, b17⟩, R18⟩
        · refine
            ⟨cfg_AL_n_n ((0, 0) :: (0, 0) :: L) [], ?_, Or.inl
              ⟨.AL_n_n, [], (0, 0) :: (0, 0) :: L, rfl⟩⟩
          unfold cfg_DL_0_n cfg_AL_n_n
          rw [encLeft_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encLeft_d1_s0 [],
            encRight_d0_s0 ((0, 0) :: L), encRight_d0_s0 L]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((0, 0) :: (0, 0) :: L) ((a16, 0) :: R18), ?_, Or.inl
              ⟨.AL_n_n, (a16, 0) :: R18, (0, 0) :: (0, 0) :: L, rfl⟩⟩
          unfold cfg_DL_0_n cfg_AL_n_n
          rw [encLeft_mod1 ((0) + 1) b2 ((a16, b17) :: R18), Nat.mod_one b2,
            encLeft_d1_s0 ((a16, b17) :: R18), encLeft_mod1 a16 b17 R18, Nat.mod_one b17,
              encLeft_run_s0 a16 R18, encRight_d0_s0 ((0, 0) :: L), encRight_d0_s0 L]
          iterate 3 step
          finish
      · refine
          ⟨cfg_DL_0_n ((0, 0) :: L) ((a15, 0) :: R3), ?_, Or.inl
            ⟨.DL_0_n, (a15, 0) :: R3, (0, 0) :: L, rfl⟩⟩
        unfold cfg_DL_0_n
        rw [encLeft_mod1 ((a15 + 1) + 1) b2 R3, Nat.mod_one b2, encLeft_succ (a15 + 1) 0 R3,
          encLeft_succ a15 0 R3, encLeft_run_s0 a15 R3, encRight_d0_s0 L]
        iterate 2 step
        finish

private theorem mode_BR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_AR_n_n [(0, 0)] [(0, 0)], ?_, Or.inl ⟨.AR_n_n, [(0, 0)], [(0, 0)], rfl⟩⟩
      unfold cfg_BR_n_n cfg_AR_n_n
      rw [encRight_d0_s0 [], encLeft_d0_s0 []]
      iterate 2 step
      finish
    · rcases a5 with _ | a9
      · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
        · refine ⟨cfg_AL_n_n [(0, 0), (0, 0)] [], ?_, Or.inl ⟨.AL_n_n, [], [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod1 0 b6 [], Nat.mod_one b6, encLeft_d0_s0 [], encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n [(0, 0), (0, 0)] ((a10, 0) :: R12), ?_, Or.inl
              ⟨.AL_n_n, (a10, 0) :: R12, [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod1 0 b6 ((a10, b11) :: R12), Nat.mod_one b6,
            encLeft_d0_s0 ((a10, b11) :: R12), encLeft_mod1 a10 b11 R12, Nat.mod_one b11,
              encLeft_run_s0 a10 R12, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
          iterate 3 step
          finish
      · refine
          ⟨cfg_CR_n_n [(1, 0)] ((a9, 0) :: R7), ?_, Or.inl ⟨.CR_n_n, (a9, 0) :: R7, [(1, 0)], rfl⟩⟩
        unfold cfg_BR_n_n cfg_CR_n_n
        rw [encLeft_mod1 (a9 + 1) b6 R7, Nat.mod_one b6, encLeft_succ a9 0 R7, encLeft_run_s0 a9 R7,
          encRight_d1_s0 []]
        iterate 1 step
        finish
  · rcases R with _ | ⟨⟨a14, b15⟩, R16⟩
    · rcases a1 with _ | a18
      · obtain ⟨cfg_, hstep, hmem⟩ := mode_DL_00_n_closed L3 []
        refine ⟨cfg_, stepPlus_trans ?_ hstep, hmem⟩
        unfold cfg_BR_n_n cfg_DL_00_n
        rw [encRight_mod1 0 b2 L3, Nat.mod_one b2, encRight_d0_s0 L3]
        iterate 1 step
        finish
      · refine ⟨cfg_DL_0_n ((a18, 0) :: L3) [], ?_, Or.inl ⟨.DL_0_n, [], (a18, 0) :: L3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a18 + 1) b2 L3, Nat.mod_one b2, encRight_succ a18 0 L3,
          encRight_run_s0 a18 L3]
        iterate 1 step
        finish
    · rcases a1 with _ | a19
      · obtain ⟨cfg_, hstep, hmem⟩ := mode_DL_00_n_closed L3 ((a14, 0) :: R16)
        refine ⟨cfg_, stepPlus_trans ?_ hstep, hmem⟩
        unfold cfg_BR_n_n cfg_DL_00_n
        rw [encRight_mod1 0 b2 L3, Nat.mod_one b2, encRight_d0_s0 L3, encLeft_mod1 a14 b15 R16,
          Nat.mod_one b15, encLeft_run_s0 a14 R16]
        iterate 1 step
        finish
      · refine
          ⟨cfg_DL_0_n ((a19, 0) :: L3) ((a14, 0) :: R16), ?_, Or.inl
            ⟨.DL_0_n, (a14, 0) :: R16, (a19, 0) :: L3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a19 + 1) b2 L3, Nat.mod_one b2, encRight_succ a19 0 L3,
          encRight_run_s0 a19 L3, encLeft_mod1 a14 b15 R16, Nat.mod_one b15, encLeft_run_s0 a14 R16]
        iterate 1 step
        finish

private theorem mode_CR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_AR_n_n [] (bumpHead R), ?_, Or.inl ⟨.AR_n_n, bumpHead R, [], rfl⟩⟩
    unfold cfg_CR_n_n cfg_AR_n_n
    rw [← encLeft_cons_one R]
    iterate 1 step
    finish
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · rcases a1 with _ | a9
      · obtain ⟨cfg_, hstep, hmem⟩ := mode_DL_00_n_closed L3 []
        refine ⟨cfg_, stepPlus_trans ?_ hstep, hmem⟩
        unfold cfg_CR_n_n cfg_DL_00_n
        rw [encRight_mod1 0 b2 L3, Nat.mod_one b2, encRight_d0_s0 L3]
        iterate 1 step
        finish
      · refine ⟨cfg_DL_0_n ((a9, 0) :: L3) [], ?_, Or.inl ⟨.DL_0_n, [], (a9, 0) :: L3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encRight_succ a9 0 L3,
          encRight_run_s0 a9 L3]
        iterate 1 step
        finish
    · rcases a1 with _ | a10
      · obtain ⟨cfg_, hstep, hmem⟩ := mode_DL_00_n_closed L3 ((a5, 0) :: R7)
        refine ⟨cfg_, stepPlus_trans ?_ hstep, hmem⟩
        unfold cfg_CR_n_n cfg_DL_00_n
        rw [encRight_mod1 0 b2 L3, Nat.mod_one b2, encRight_d0_s0 L3, encLeft_mod1 a5 b6 R7,
          Nat.mod_one b6, encLeft_run_s0 a5 R7]
        iterate 1 step
        finish
      · refine
          ⟨cfg_DL_0_n ((a10, 0) :: L3) ((a5, 0) :: R7), ?_, Or.inl
            ⟨.DL_0_n, (a5, 0) :: R7, (a10, 0) :: L3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a10 + 1) b2 L3, Nat.mod_one b2, encRight_succ a10 0 L3,
          encRight_run_s0 a10 L3, encLeft_mod1 a5 b6 R7, Nat.mod_one b6, encLeft_run_s0 a5 R7]
        iterate 1 step
        finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg_, (cfg [target_tm]⊢⁺ cfg_) ∧
            (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone) := by
  rcases h with ⟨m, R, L, rfl⟩
  cases m with
  | AR_n_n => exact mode_AR_n_n_closed L R
  | AL_n_n => exact mode_AL_n_n_closed L R
  | DL_0_n => exact mode_DL_0_n_closed L R
  | BR_n_n => exact mode_BR_n_n_closed L R
  | CR_n_n => exact mode_CR_n_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.CR_n_n, [(0, 0), (5, 0)], [(1, 0)], ?_, by decide, ⟨(5, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_CR_n_n
  rw [encLeft_d0_s0 [(5, 0)], encLeft_succ 4 0 [], encLeft_succ 3 0 [], encLeft_succ 2 0 [],
    encLeft_succ 1 0 [], encLeft_succ 0 0 [], encLeft_d0_s0 [], encLeft_nil, encRight_succ 0 0 [],
      encRight_d0_s0 [], encRight_nil]
  execute 18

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
  refine Or.inl ⟨.DL_0_n, .AL_n_n, (1, 0), id, fun R => (0, 0) :: (0, 0) :: R, fun s => by
    simp; omega, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_DL_0_n cfg_AL_n_n
  rw [encLeft_d1_s0 (z :: L), encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
  execute 3

private theorem audit_encRight_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encRight ((a, b) :: L)).head = 1 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encRight_run_s0] at h
    rcases a with _ | a'
    · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encRight_head a' b' L''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem audit_encLeft_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: R)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1] at h
    have hb0 : b % 1 = 0 := Nat.mod_one b
    rw [hb0, encLeft_run_s0] at h
    rcases a with _ | a'
    · rcases R' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        normalize_at h1
        rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · have h1 := congrArg (fun s => s.tail.head) h
      normalize_at h1
      contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AL_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DL_0_n => exact ⟨D, .id [], .id [0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CR_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Wave 17: Multi-Step Contractions, Non-Halting Closures, and Trajectory Shield
-- ============================================================================

private theorem stepStar_refl (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c :=
  ⟨0, rfl⟩

private theorem tok_DL0_add2_drain (k a : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    (tok_DL0 K L3 ((a + 2 * k) :: R)) [target_tm]⊢*
      tok_DL0 (List.replicate k 1 ++ K) L3 (a :: R) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 : a + 2 * (k + 1) = (a + 2) + 2 * k := by omega
    rw [h1, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih (a + 2))
      (stepPlus_stepStar (tok_DL0_add2 (List.replicate k 1 ++ K) L3 a R))

private theorem tok_AR_11_drain (k a : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) :
    (tok_AR (List.replicate (2 * k) 1 ++ K) L3 (a :: R)) [target_tm]⊢*
      tok_AR K L3 ((a + 4 * k) :: R) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have h2 : a + 4 * (k + 1) = (a + 4) + 4 * k := by omega
    rw [h1, h2]
    simp only [List.replicate_succ, List.cons_append]
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus
      (tok_AR_11 (List.replicate (2 * k) 1 ++ K) L3 a R) (ih (a + 4)))

private theorem dl_0_n_add2_step (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_DL_0_n L ((a + 2, b) :: R)) [target_tm]⊢⁺ cfg_DL_0_n ((0, 0) :: L) ((a, 0) :: R) := by
  unfold cfg_DL_0_n
  rw [encLeft_mod1 ((a + 1) + 1) b R, Nat.mod_one b, encLeft_succ (a + 1) 0 R,
    encLeft_succ a 0 R, encLeft_run_s0 a R, encRight_d0_s0 L]
  iterate 2 step
  finish

private theorem dl_0_n_add2_drain (k a : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_0_n L ((a + 2 * k, 0) :: R)) [target_tm]⊢*
      cfg_DL_0_n (List.replicate k (0, 0) ++ L) ((a, 0) :: R) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 : a + 2 * (k + 1) = (a + 2) + 2 * k := by omega
    rw [h1, List.replicate_succ, List.cons_append]
    exact stepStar_trans (ih (a + 2))
      (stepPlus_stepStar (dl_0_n_add2_step (List.replicate k (0, 0) ++ L) a 0 R))

private theorem mode_DL_0_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_DL_0_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_AL_n_n ((0, 0) :: L) [], ?_, ⟨.AL_n_n, [], (0, 0) :: L, rfl⟩⟩
    unfold cfg_DL_0_n cfg_AL_n_n
    rw [encRight_d0_s0 L]
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
      · refine ⟨cfg_AR_n_n ((1, 0) :: L) [(0, 0)], ?_, ⟨.AR_n_n, [(0, 0)], (1, 0) :: L, rfl⟩⟩
        unfold cfg_DL_0_n cfg_AR_n_n
        rw [encLeft_mod1 0 b2 [], Nat.mod_one b2, encLeft_d0_s0 [], encRight_d1_s0 L]
        iterate 3 step
        finish
      · rcases a6 with _ | a10
        · rcases R8 with _ | ⟨⟨a11, b12⟩, R13⟩
          · refine
              ⟨cfg_AL_n_n ((0, 0) :: (1, 0) :: L) [], ?_, ⟨.AL_n_n, [], (0, 0) :: (1, 0) :: L, rfl⟩⟩
            unfold cfg_DL_0_n cfg_AL_n_n
            rw [encLeft_mod1 0 b2 (((0), b7) :: []), Nat.mod_one b2,
              encLeft_d0_s0 (((0), b7) :: []), encLeft_mod1 0 b7 [], Nat.mod_one b7,
                encLeft_d0_s0 [], encRight_d0_s0 ((1, 0) :: L), encRight_d1_s0 L]
            iterate 4 step
            finish
          · refine
              ⟨cfg_AL_n_n ((0, 0) :: (1, 0) :: L) ((a11, 0) :: R13), ?_,
                ⟨.AL_n_n, (a11, 0) :: R13, (0, 0) :: (1, 0) :: L, rfl⟩⟩
            unfold cfg_DL_0_n cfg_AL_n_n
            rw [encLeft_mod1 0 b2 (((0), b7) :: ((a11, b12) :: R13)), Nat.mod_one b2,
              encLeft_d0_s0 (((0), b7) :: ((a11, b12) :: R13)),
                encLeft_mod1 0 b7 ((a11, b12) :: R13), Nat.mod_one b7,
                  encLeft_d0_s0 ((a11, b12) :: R13), encLeft_mod1 a11 b12 R13, Nat.mod_one b12,
                    encLeft_run_s0 a11 R13, encRight_d0_s0 ((1, 0) :: L), encRight_d1_s0 L]
            iterate 4 step
            finish
        · refine
            ⟨cfg_CR_n_n ((2, 0) :: L) ((a10, 0) :: R8), ?_,
              ⟨.CR_n_n, (a10, 0) :: R8, (2, 0) :: L, rfl⟩⟩
          unfold cfg_DL_0_n cfg_CR_n_n
          rw [encLeft_mod1 0 b2 (((a10 + 1), b7) :: R8), Nat.mod_one b2,
            encLeft_d0_s0 (((a10 + 1), b7) :: R8), encLeft_mod1 (a10 + 1) b7 R8, Nat.mod_one b7,
              encLeft_succ a10 0 R8, encLeft_run_s0 a10 R8, encRight_d2_s0 L]
          iterate 2 step
          finish
    · rcases a5 with _ | a15
      · rcases R3 with _ | ⟨⟨a16, b17⟩, R18⟩
        · refine
            ⟨cfg_AL_n_n ((0, 0) :: (0, 0) :: L) [], ?_, ⟨.AL_n_n, [], (0, 0) :: (0, 0) :: L, rfl⟩⟩
          unfold cfg_DL_0_n cfg_AL_n_n
          rw [encLeft_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encLeft_d1_s0 [],
            encRight_d0_s0 ((0, 0) :: L), encRight_d0_s0 L]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((0, 0) :: (0, 0) :: L) ((a16, 0) :: R18), ?_,
              ⟨.AL_n_n, (a16, 0) :: R18, (0, 0) :: (0, 0) :: L, rfl⟩⟩
          unfold cfg_DL_0_n cfg_AL_n_n
          rw [encLeft_mod1 ((0) + 1) b2 ((a16, b17) :: R18), Nat.mod_one b2,
            encLeft_d1_s0 ((a16, b17) :: R18), encLeft_mod1 a16 b17 R18, Nat.mod_one b17,
              encLeft_run_s0 a16 R18, encRight_d0_s0 ((0, 0) :: L), encRight_d0_s0 L]
          iterate 3 step
          finish
      · refine
          ⟨cfg_DL_0_n ((0, 0) :: L) ((a15, 0) :: R3), ?_,
            ⟨.DL_0_n, (a15, 0) :: R3, (0, 0) :: L, rfl⟩⟩
        unfold cfg_DL_0_n
        rw [encLeft_mod1 ((a15 + 1) + 1) b2 R3, Nat.mod_one b2, encLeft_succ (a15 + 1) 0 R3,
          encLeft_succ a15 0 R3, encLeft_run_s0 a15 R3, encRight_d0_s0 L]
        iterate 2 step
        finish

private theorem mode_AR_n_n_le_one_nonhalting (L R : List (ℕ × ℕ))
    (hL : ∀ a b L', L ≠ (a + 2, b) :: L') :
    ∃ cfg_, ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_BR_n_n [] (bumpHead R), ?_, ⟨.BR_n_n, bumpHead R, [], rfl⟩⟩
    unfold cfg_AR_n_n cfg_BR_n_n
    rw [← encLeft_cons_one R]
    iterate 1 step
    finish
  · rcases a1 with _ | a5
    · rcases L3 with _ | ⟨⟨a6, b7⟩, L8⟩
      · refine ⟨cfg_AR_n_n [] ((0, 0) :: bumpHead R), ?_, ⟨.AR_n_n, (0, 0) :: bumpHead R, [], rfl⟩⟩
        unfold cfg_AR_n_n
        rw [encRight_mod1 0 b2 [], Nat.mod_one b2, encRight_d0_s0 [], encLeft_d0_s0 (bumpHead R),
          ← encLeft_cons_one R]
        iterate 3 step
        finish
      · rcases a6 with _ | a10
        · rcases L8 with _ | ⟨⟨a11, b12⟩, L13⟩
          · refine
              ⟨cfg_AR_n_n [] (bumpHead (bumpHead (bumpHead (bumpHead R)))), ?_,
                ⟨.AR_n_n, bumpHead (bumpHead (bumpHead (bumpHead R))), [], rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod1 0 b2 (((0), b7) :: []), Nat.mod_one b2,
              encRight_d0_s0 (((0), b7) :: []), encRight_mod1 0 b7 [], Nat.mod_one b7,
                encRight_d0_s0 [], ← encLeft_cons_one (bumpHead (bumpHead (bumpHead R))),
                  ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
                    ← encLeft_cons_one R]
            iterate 8 step
            finish
          · refine
              ⟨cfg_AR_n_n ((a11, 0) :: L13) (bumpHead (bumpHead (bumpHead (bumpHead R)))), ?_,
                ⟨.AR_n_n, bumpHead (bumpHead (bumpHead (bumpHead R))), (a11, 0) :: L13, rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod1 0 b2 (((0), b7) :: ((a11, b12) :: L13)), Nat.mod_one b2,
              encRight_d0_s0 (((0), b7) :: ((a11, b12) :: L13)),
                encRight_mod1 0 b7 ((a11, b12) :: L13), Nat.mod_one b7,
                  encRight_d0_s0 ((a11, b12) :: L13), encRight_mod1 a11 b12 L13, Nat.mod_one b12,
                    encRight_run_s0 a11 L13, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead R))),
                      ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
                        ← encLeft_cons_one R]
            iterate 8 step
            finish
        · refine
            ⟨cfg_AR_n_n ((1, 0) :: (a10, 0) :: L8) R, ?_,
              ⟨.AR_n_n, R, (1, 0) :: (a10, 0) :: L8, rfl⟩⟩
          unfold cfg_AR_n_n
          rw [encRight_mod1 0 b2 (((a10 + 1), b7) :: L8), Nat.mod_one b2,
            encRight_d0_s0 (((a10 + 1), b7) :: L8), encRight_mod1 (a10 + 1) b7 L8, Nat.mod_one b7,
              encRight_succ a10 0 L8, encRight_run_s0 a10 L8, encRight_d1_s0 ((a10, 0) :: L8),
                encRight_run_s0 a10 L8]
          iterate 4 step
          finish
    · rcases a5 with _ | a15
      · rcases L3 with _ | ⟨⟨a16, b17⟩, L18⟩
        · refine
            ⟨cfg_CR_n_n [] (bumpHead (bumpHead (bumpHead R))), ?_,
              ⟨.CR_n_n, bumpHead (bumpHead (bumpHead R)), [], rfl⟩⟩
          unfold cfg_AR_n_n cfg_CR_n_n
          rw [encRight_mod1 ((0) + 1) b2 [], Nat.mod_one b2, encRight_d1_s0 [],
            ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
              ← encLeft_cons_one R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_CR_n_n ((a16, 0) :: L18) (bumpHead (bumpHead (bumpHead R))), ?_,
              ⟨.CR_n_n, bumpHead (bumpHead (bumpHead R)), (a16, 0) :: L18, rfl⟩⟩
          unfold cfg_AR_n_n cfg_CR_n_n
          rw [encRight_mod1 ((0) + 1) b2 ((a16, b17) :: L18), Nat.mod_one b2,
            encRight_d1_s0 ((a16, b17) :: L18), encRight_mod1 a16 b17 L18, Nat.mod_one b17,
              encRight_run_s0 a16 L18, ← encLeft_cons_one (bumpHead (bumpHead R)),
                ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
          iterate 3 step
          finish
      · exact (hL a15 b2 L3 rfl).elim

private theorem mode_AL_n_n_le_zero_or_nil_nonhalting (L R : List (ℕ × ℕ))
    (hLR : R = [] ∨ ∀ a b L', L ≠ (a + 1, b) :: L') :
    ∃ cfg_, ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a5, b6⟩, L7⟩
    · refine ⟨cfg_BR_n_n [] [(0, 0)], ?_, ⟨.BR_n_n, [(0, 0)], [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]
      iterate 1 step
      finish
    · refine ⟨cfg_BR_n_n ((a5, 0) :: L7) [(0, 0)], ?_, ⟨.BR_n_n, [(0, 0)], (a5, 0) :: L7, rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encRight_mod1 a5 b6 L7, Nat.mod_one b6, encRight_run_s0 a5 L7, encLeft_d0_s0 []]
      iterate 1 step
      finish
  · rcases L with _ | ⟨⟨a9, b10⟩, L11⟩
    · refine
        ⟨cfg_AR_n_n [] ((0, 0) :: (a1, 0) :: R3), ?_, ⟨.AR_n_n, (0, 0) :: (a1, 0) :: R3, [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_AR_n_n
      rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3,
        encLeft_d0_s0 ((a1, 0) :: R3), encLeft_run_s0 a1 R3]
      iterate 3 step
      finish
    · rcases a9 with _ | a13
      · rcases L11 with _ | ⟨⟨a14, b15⟩, L16⟩
        · refine
            ⟨cfg_CR_n_n [] ((a1 + 1 + 1, 0) :: R3), ?_, ⟨.CR_n_n, (a1 + 1 + 1, 0) :: R3, [], rfl⟩⟩
          unfold cfg_AL_n_n cfg_CR_n_n
          rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3, encRight_mod1 0 b10 [],
            Nat.mod_one b10, encRight_d0_s0 [], encLeft_succ (a1 + 1) 0 R3, encLeft_succ a1 0 R3,
              encLeft_run_s0 a1 R3]
          iterate 3 step
          finish
        · refine
            ⟨cfg_CR_n_n ((a14, 0) :: L16) ((a1 + 1 + 1, 0) :: R3), ?_,
              ⟨.CR_n_n, (a1 + 1 + 1, 0) :: R3, (a14, 0) :: L16, rfl⟩⟩
          unfold cfg_AL_n_n cfg_CR_n_n
          rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3,
            encRight_mod1 0 b10 ((a14, b15) :: L16), Nat.mod_one b10,
              encRight_d0_s0 ((a14, b15) :: L16), encRight_mod1 a14 b15 L16, Nat.mod_one b15,
                encRight_run_s0 a14 L16, encLeft_succ (a1 + 1) 0 R3, encLeft_succ a1 0 R3,
                  encLeft_run_s0 a1 R3]
          iterate 3 step
          finish
      · rcases hLR with hR | hL
        · nomatch hR
        · exact (hL a13 b10 L11 rfl).elim

private theorem mode_BR_n_n_non_zero_nonhalting (L R : List (ℕ × ℕ))
    (hL : ∀ b L', L ≠ (0, b) :: L') :
    ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_AR_n_n [(0, 0)] [(0, 0)], ?_, ⟨.AR_n_n, [(0, 0)], [(0, 0)], rfl⟩⟩
      unfold cfg_BR_n_n cfg_AR_n_n
      rw [encRight_d0_s0 [], encLeft_d0_s0 []]
      iterate 2 step
      finish
    · rcases a5 with _ | a9
      · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
        · refine ⟨cfg_AL_n_n [(0, 0), (0, 0)] [], ?_, ⟨.AL_n_n, [], [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod1 0 b6 [], Nat.mod_one b6, encLeft_d0_s0 [], encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n [(0, 0), (0, 0)] ((a10, 0) :: R12), ?_,
              ⟨.AL_n_n, (a10, 0) :: R12, [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod1 0 b6 ((a10, b11) :: R12), Nat.mod_one b6,
            encLeft_d0_s0 ((a10, b11) :: R12), encLeft_mod1 a10 b11 R12, Nat.mod_one b11,
              encLeft_run_s0 a10 R12, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
          iterate 3 step
          finish
      · refine ⟨cfg_CR_n_n [(1, 0)] ((a9, 0) :: R7), ?_, ⟨.CR_n_n, (a9, 0) :: R7, [(1, 0)], rfl⟩⟩
        unfold cfg_BR_n_n cfg_CR_n_n
        rw [encLeft_mod1 (a9 + 1) b6 R7, Nat.mod_one b6, encLeft_succ a9 0 R7, encLeft_run_s0 a9 R7,
          encRight_d1_s0 []]
        iterate 1 step
        finish
  · rcases a1 with _ | a18
    · exact (hL b2 L3 rfl).elim
    · rcases R with _ | ⟨⟨a14, b15⟩, R16⟩
      · refine ⟨cfg_DL_0_n ((a18, 0) :: L3) [], ?_, ⟨.DL_0_n, [], (a18, 0) :: L3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a18 + 1) b2 L3, Nat.mod_one b2, encRight_succ a18 0 L3,
          encRight_run_s0 a18 L3]
        iterate 1 step
        finish
      · refine
          ⟨cfg_DL_0_n ((a18, 0) :: L3) ((a14, 0) :: R16), ?_,
            ⟨.DL_0_n, (a14, 0) :: R16, (a18, 0) :: L3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a18 + 1) b2 L3, Nat.mod_one b2, encRight_succ a18 0 L3,
          encRight_run_s0 a18 L3, encLeft_mod1 a14 b15 R16, Nat.mod_one b15, encLeft_run_s0 a14 R16]
        iterate 1 step
        finish

private theorem mode_CR_n_n_non_zero_nonhalting (L R : List (ℕ × ℕ))
    (hL : ∀ b L', L ≠ (0, b) :: L') :
    ∃ cfg_, ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_ := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_AR_n_n [] (bumpHead R), ?_, ⟨.AR_n_n, bumpHead R, [], rfl⟩⟩
    unfold cfg_CR_n_n cfg_AR_n_n
    rw [← encLeft_cons_one R]
    iterate 1 step
    finish
  · rcases a1 with _ | a9
    · exact (hL b2 L3 rfl).elim
    · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
      · refine ⟨cfg_DL_0_n ((a9, 0) :: L3) [], ?_, ⟨.DL_0_n, [], (a9, 0) :: L3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encRight_succ a9 0 L3,
          encRight_run_s0 a9 L3]
        iterate 1 step
        finish
      · refine
          ⟨cfg_DL_0_n ((a9, 0) :: L3) ((a5, 0) :: R7), ?_,
            ⟨.DL_0_n, (a5, 0) :: R7, (a9, 0) :: L3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_DL_0_n
        rw [encRight_mod1 (a9 + 1) b2 L3, Nat.mod_one b2, encRight_succ a9 0 L3,
          encRight_run_s0 a9 L3, encLeft_mod1 a5 b6 R7, Nat.mod_one b6, encLeft_run_s0 a5 R7]
        iterate 1 step
        finish

private def normStack1 (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, 0))

private theorem encLeft_normStack1 (L : List (ℕ × ℕ)) :
    encLeft (normStack1 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, 0) :: normStack1 L) = encLeft ((a, b) :: L)
    rw [encLeft_mod1 a b L, Nat.mod_one b, encLeft_cons, encLeft_cons, ih]

private theorem encRight_normStack1 (R : List (ℕ × ℕ)) :
    encRight (normStack1 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨a, b⟩
    change encRight ((a, 0) :: normStack1 R) = encRight ((a, b) :: R)
    rw [encRight_mod1 a b R, Nat.mod_one b, encRight_cons, encRight_cons, ih]

private theorem evalStackCfg_normStack1 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normStack1 L) (normStack1 R) = evalStackCfg m L R := by
  cases m <;>
    simp only [evalStackCfg, cfg_AR_n_n, cfg_AL_n_n, cfg_DL_0_n, cfg_BR_n_n, cfg_CR_n_n,
      encLeft_normStack1, encRight_normStack1]

private def AllSep1 (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.2 = 0

private theorem allSep1_normStack1 (S : List (ℕ × ℕ)) : AllSep1 (normStack1 S) := by
  intro p hp
  rw [normStack1, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  rfl

private def ValidStack648 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, AllSep1 L ∧ AllSep1 R ∧ cfg = evalStackCfg m L R

private theorem validStack648_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack648 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack648 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack648 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normStack1 L, normStack1 R, allSep1_normStack1 L, allSep1_normStack1 R,
    (evalStackCfg_normStack1 m L R).symm⟩

private theorem validStack648_iff_isInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) :
    ValidStack648 cfg ↔ IsInStackSystem cfg :=
  ⟨validStack648_subset cfg, isInStackSystem_to_validStack648 cfg⟩

private theorem init_reaches_validStack648 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack648 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack648 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack648_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack648 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack648 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hnext⟩ := stack_system_closed cfg (validStack648_subset cfg h)
  refine ⟨cfg', hstep, ?_⟩
  rcases hnext with hin | hhalt
  · exact Or.inl (isInStackSystem_to_validStack648 cfg' hin)
  · exact Or.inr hhalt

-- ============================================================================
-- Section 7B: Sub-Alphabet Non-Halting Shields and Halting Counterexamples
-- ============================================================================

private def AllLeOne (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.1 ≤ 1

private def AllZeroFirst (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.1 = 0

private def AllPosFirst (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, 1 ≤ p.1

private theorem mode_AR_n_n_allLeOne_validStack648 (L R : List (ℕ × ℕ)) (h : AllLeOne L) :
    ∃ cfg_, ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack648 cfg_ := by
  have hL : ∀ a b L', L ≠ (a + 2, b) :: L' := by
    intro a b L' heq; subst heq
    have h1 : a + 2 ≤ 1 := h (a + 2, b) (List.mem_cons.mpr (Or.inl rfl))
    omega
  obtain ⟨cfg_, hstep, hin⟩ := mode_AR_n_n_le_one_nonhalting L R hL
  exact ⟨cfg_, hstep, isInStackSystem_to_validStack648 cfg_ hin⟩

private theorem mode_AL_n_n_allZeroFirst_validStack648 (L R : List (ℕ × ℕ)) (h : AllZeroFirst L) :
    ∃ cfg_, ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack648 cfg_ := by
  have hLR : R = [] ∨ ∀ a b L', L ≠ (a + 1, b) :: L' := by
    refine Or.inr (fun a b L' heq => ?_); subst heq
    have h0 : a + 1 = 0 := h (a + 1, b) (List.mem_cons.mpr (Or.inl rfl))
    omega
  obtain ⟨cfg_, hstep, hin⟩ := mode_AL_n_n_le_zero_or_nil_nonhalting L R hLR
  exact ⟨cfg_, hstep, isInStackSystem_to_validStack648 cfg_ hin⟩

private theorem mode_DL_0_n_validStack648 (L R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_DL_0_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack648 cfg_ := by
  obtain ⟨cfg_, hstep, hin⟩ := mode_DL_0_n_nonhalting L R
  exact ⟨cfg_, hstep, isInStackSystem_to_validStack648 cfg_ hin⟩

private theorem mode_BR_n_n_allPosFirst_validStack648 (L R : List (ℕ × ℕ)) (h : AllPosFirst L) :
    ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack648 cfg_ := by
  have hL : ∀ b L', L ≠ (0, b) :: L' := by
    intro b L' heq; subst heq
    have h1 : 1 ≤ 0 := h (0, b) (List.mem_cons.mpr (Or.inl rfl))
    omega
  obtain ⟨cfg_, hstep, hin⟩ := mode_BR_n_n_non_zero_nonhalting L R hL
  exact ⟨cfg_, hstep, isInStackSystem_to_validStack648 cfg_ hin⟩

private theorem mode_CR_n_n_allPosFirst_validStack648 (L R : List (ℕ × ℕ)) (h : AllPosFirst L) :
    ∃ cfg_, ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack648 cfg_ := by
  have hL : ∀ b L', L ≠ (0, b) :: L' := by
    intro b L' heq; subst heq
    have h1 : 1 ≤ 0 := h (0, b) (List.mem_cons.mpr (Or.inl rfl))
    omega
  obtain ⟨cfg_, hstep, hin⟩ := mode_CR_n_n_non_zero_nonhalting L R hL
  exact ⟨cfg_, hstep, isInStackSystem_to_validStack648 cfg_ hin⟩

private theorem turnaround_DL_0_n_0_succ_pushes_two (L : List (ℕ × ℕ)) (b2 a10 b7 : ℕ)
    (R8 : List (ℕ × ℕ)) :
    (cfg_DL_0_n L ((0, b2) :: (a10 + 1, b7) :: R8)) [target_tm]⊢⁺
      cfg_CR_n_n ((2, 0) :: L) ((a10, 0) :: R8) := by
  unfold cfg_DL_0_n cfg_CR_n_n
  rw [encLeft_mod1 0 b2 (((a10 + 1), b7) :: R8), Nat.mod_one b2,
    encLeft_d0_s0 (((a10 + 1), b7) :: R8), encLeft_mod1 (a10 + 1) b7 R8, Nat.mod_one b7,
    encLeft_succ a10 0 R8, encLeft_run_s0 a10 R8, encRight_d2_s0 L]
  iterate 2 step
  finish

private theorem step_AR_n_n_00_cons (b2 b7 a11 b12 : ℕ) (L13 R : List (ℕ × ℕ)) :
    (cfg_AR_n_n ((0, b2) :: (0, b7) :: (a11, b12) :: L13) R) [target_tm]⊢⁺
      cfg_AR_n_n ((a11, 0) :: L13) (bumpHead (bumpHead (bumpHead (bumpHead R)))) := by
  unfold cfg_AR_n_n
  rw [encRight_mod1 0 b2 (((0), b7) :: ((a11, b12) :: L13)), Nat.mod_one b2,
    encRight_d0_s0 (((0), b7) :: ((a11, b12) :: L13)), encRight_mod1 0 b7 ((a11, b12) :: L13),
    Nat.mod_one b7, encRight_d0_s0 ((a11, b12) :: L13), encRight_mod1 a11 b12 L13, Nat.mod_one b12,
    encRight_run_s0 a11 L13, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead R))),
    ← encLeft_cons_one (bumpHead (bumpHead R)), ← encLeft_cons_one (bumpHead R),
    ← encLeft_cons_one R]
  iterate 8 step
  finish

private theorem mode_AR_n_n_ge2_halts (a15 b2 : ℕ) (L3 R : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AR_n_n ((a15 + 2, b2) :: L3) R) [target_tm]⊢⁺ cfg_) ∧
            (step target_tm cfg_).isNone := by
  refine ⟨⟨some F, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> encLeft R,
    (([1] : List (Fin 2)) ^ a15) +> ((0 : Fin 2) >> encRight L3)⟩⟩, ?_, rfl⟩
  unfold cfg_AR_n_n
  rw [encRight_mod1 ((a15 + 1) + 1) b2 L3, Nat.mod_one b2, encRight_succ (a15 + 1) 0 L3,
    encRight_succ a15 0 L3, encRight_run_s0 a15 L3]
  iterate 2 step
  finish

private theorem mode_AL_n_n_ge1_cons_halts (a13 b10 a1 b2 : ℕ) (L11 R3 : List (ℕ × ℕ)) :
    ∃ cfg_, ((cfg_AL_n_n ((a13 + 1, b10) :: L11) ((a1, b2) :: R3)) [target_tm]⊢⁺ cfg_) ∧
            (step target_tm cfg_).isNone := by
  refine ⟨⟨some F, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a1) +>
    ((0 : Fin 2) >> encLeft R3), (([1] : List (Fin 2)) ^ a13) +> ((0 : Fin 2) >> encRight L11)⟩⟩,
    ?_, rfl⟩
  unfold cfg_AL_n_n
  rw [encLeft_mod1 a1 b2 R3, Nat.mod_one b2, encLeft_run_s0 a1 R3,
    encRight_mod1 (a13 + 1) b10 L11, Nat.mod_one b10, encRight_succ a13 0 L11,
    encRight_run_s0 a13 L11]
  iterate 2 step
  finish

private theorem counterexample_validStack_AR_ge2_halts (a : ℕ) (L R : List (ℕ × ℕ)) :
    ValidStack648 (cfg_AR_n_n ((a + 2, 0) :: L) R) ∧
    ∃ cfg_, ((cfg_AR_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_) ∧
            (step target_tm cfg_).isNone :=
  ⟨isInStackSystem_to_validStack648 _ ⟨.AR_n_n, R, (a + 2, 0) :: L, rfl⟩,
   mode_AR_n_n_ge2_halts a 0 L R⟩

private theorem counterexample_validStack_AL_ge1_cons_halts (a13 a1 : ℕ) (L11 R3 : List (ℕ × ℕ)) :
    ValidStack648 (cfg_AL_n_n ((a13 + 1, 0) :: L11) ((a1, 0) :: R3)) ∧
    ∃ cfg_, ((cfg_AL_n_n ((a13 + 1, 0) :: L11) ((a1, 0) :: R3)) [target_tm]⊢⁺ cfg_) ∧
            (step target_tm cfg_).isNone :=
  ⟨isInStackSystem_to_validStack648 _ ⟨.AL_n_n, (a1, 0) :: R3, (a13 + 1, 0) :: L11, rfl⟩,
   mode_AL_n_n_ge1_cons_halts a13 0 a1 0 L11 R3⟩

private theorem counterexample_validStack_AR_00_ge2_halts (a : ℕ) (L R : List (ℕ × ℕ)) :
    ValidStack648 (cfg_AR_n_n ((0, 0) :: (0, 0) :: (a + 2, 0) :: L) R) ∧
    ∃ cfg', ((cfg_AR_n_n ((0, 0) :: (0, 0) :: (a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧
            ValidStack648 cfg' ∧
            ∃ cfg_, (cfg' [target_tm]⊢⁺ cfg_) ∧ (step target_tm cfg_).isNone :=
  ⟨isInStackSystem_to_validStack648 _ ⟨.AR_n_n, R, (0, 0) :: (0, 0) :: (a + 2, 0) :: L, rfl⟩,
   cfg_AR_n_n ((a + 2, 0) :: L) (bumpHead (bumpHead (bumpHead (bumpHead R)))),
   step_AR_n_n_00_cons 0 0 (a + 2) 0 L R,
   isInStackSystem_to_validStack648 _
     ⟨.AR_n_n, bumpHead (bumpHead (bumpHead (bumpHead R))), (a + 2, 0) :: L, rfl⟩,
   mode_AR_n_n_ge2_halts a 0 L (bumpHead (bumpHead (bumpHead (bumpHead R))))⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode,
    1,
    0,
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
    ⟨1, 1, 1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.AR_n_n, .AL_n_n, .DL_0_n, .BR_n_n, .CR_n_n], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RCHHH
