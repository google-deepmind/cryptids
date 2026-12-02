/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`

Formal `HasStackReduction` proof for `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`,
a 5-mode (`CR_n_n`, `EL_00_0`, `BL_n_n`, `EL_0_n`, `AR_n_n`) `(1, 4)`-separator pair-stack
(`dSym = 1, sSym = 0`), E1 sibling of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 1
private def B : Fin 6 := 2
private def C : Fin 6 := 0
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
-- Digit-Stack Encodings (`dSym = 1, sSym = 0, maxSepL = 1, maxSepR = 4`)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * d + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * a + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (d b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * d + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * a + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight R) := rfl


private theorem encRight_mod4 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 4) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep2 (R : List (ℕ × ℕ)) :
    encRight ((0,
      2) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep3 (R : List (ℕ × ℕ)) :
    encRight ((0,
      3) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_mod1 (d b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((d, b) :: L) = encLeft ((d, 0) :: L) := by
  simp only [encLeft_cons, Nat.mod_one]

private theorem encLeft_zero (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_two (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (d b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((d + 1, b) :: L) = (1 : Fin 2) >> encLeft ((d, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_cons_simp (d b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: L) = (1 : Fin 2) >> ((encLeft L <+ (([0] : List (Fin 2)) ^ 1)) <+
        (([1] : List (Fin 2)) ^ d)) := by
  simp only [encLeft_cons, Nat.one_mul, Nat.mod_one, Nat.add_zero]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ a b R').symm

private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨d, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ d b L').symm

private def encTok : List ℕ → List (ℕ × ℕ) → ListBlank (Fin 2)
  | [], L => encLeft L
  | k :: K, L => (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encTok K L)

@[simp] private theorem encTok_nil (L : List (ℕ × ℕ)) : encTok [] L = encLeft L := rfl
@[simp] private theorem encTok_zero (K : List ℕ) (L : List (ℕ × ℕ)) :
    encTok (0 :: K) L = (0 : Fin 2) >> encTok K L := rfl

private theorem encTok_succ (k : ℕ) (K : List ℕ) (L : List (ℕ × ℕ)) :
    encTok ((k + 1) :: K) L = (1 : Fin 2) >> encTok (k :: K) L := by
  simp only [encTok]
  rw [Nat.add_comm k 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encTok_one (K : List ℕ) (L : List (ℕ × ℕ)) :
    encTok (1 :: K) L = (1 : Fin 2) >> (0 : Fin 2) >> encTok K L := rfl

private theorem encTok_two (K : List ℕ) (L : List (ℕ × ℕ)) :
    encTok (2 :: K) L = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok K L := rfl

private theorem encTok_three (K : List ℕ) (L : List (ℕ × ℕ)) :
    encTok (3 :: K) L = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok K L :=
      rfl

private theorem encTok_four (K : List ℕ) (L : List (ℕ × ℕ)) :
    encTok (4 :: K) L = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
      encTok K L := rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, default_head, default_tail, encLeft_nil, encRight_nil, encTok_nil,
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
-- Canonical Stack Modes (`CR_n_n, EL_00_0, BL_n_n, EL_0_n, AR_n_n`)
-- ============================================================================

private def cfg_CR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{C}}> (encRight R)

private def cfg_EL_00_0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩

private def cfg_BL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{B}} (encRight R)

private def cfg_EL_0_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R)

private inductive StackMode
  | CR_n_n
  | EL_00_0
  | BL_n_n
  | EL_0_n
  | AR_n_n
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CR_n_n, L, R => cfg_CR_n_n L R
  | .EL_00_0, L, R => cfg_EL_00_0 L R
  | .BL_n_n, L, R => cfg_BL_n_n L R
  | .EL_0_n, L, R => cfg_EL_0_n L R
  | .AR_n_n, L, R => cfg_AR_n_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

-- ============================================================================
-- Inner Token Modes (`TokMode`) and 5-Tuple Ranking Function (`R1..R5`)
-- ============================================================================

private inductive TokMode
  | AR
  | EL
  | EL0_2
  | EL0_0
  | BL0
  deriving DecidableEq

private def tok_cfg : TokMode → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR, [], L, R => (encLeft L) {{A}}> (encRight R)
  | .AR, k :: K1, L, R => (encTok ((k + 1) :: K1) L) {{A}}> (encRight R)
  | .EL, P, L, R => ⟨some E, ⟨0, encTok P L, (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩
  | .EL0_2, P, L, R => ⟨some E, ⟨0, encTok P L, encRight ((0, 2) :: R)⟩⟩
  | .EL0_0, P, L, R => ⟨some E, ⟨0, encTok P L, encRight ((0, 0) :: R)⟩⟩
  | .BL0, P, L, R => (encTok P L) <{{B}} (encRight ((0, 0) :: R))

private def ValidTok : TokMode → List ℕ → Prop
  | .AR, P => ∃ kp K1, P = (kp + 1) :: K1
  | _, _ => True

private def wP1 : ℕ → ℕ
  | 0 => 100
  | 1 => 0
  | 2 => 100
  | kp + 3 => 50 * kp + 101

@[simp] private theorem wP1_zero : wP1 0 = 100 := rfl
@[simp] private theorem wP1_one : wP1 1 = 0 := rfl
@[simp] private theorem wP1_two : wP1 2 = 100 := rfl

private def sumP1 : List ℕ → ℕ
  | [] => 0
  | p :: P => wP1 p + sumP1 P

@[simp] private theorem sumP1_nil : sumP1 [] = 0 := rfl
@[simp] private theorem sumP1_cons (p : ℕ) (P : List ℕ) : sumP1 (p :: P) = wP1 p + sumP1 P := rfl

private def wR1 (a b : ℕ) : ℕ :=
  if a = 0 then
    if b % 4 = 1 ∨ b % 4 = 3 then 100 else 0
  else if a = 1 then
    if b % 4 = 0 ∨ b % 4 = 2 then 100
    else if b % 4 = 1 then 200
    else 110
  else 0

private def sumR1 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: R => wR1 a b + sumR1 R

@[simp] private theorem sumR1_nil : sumR1 [] = 0 := rfl
@[simp] private theorem sumR1_cons (a b : ℕ) (R : List (ℕ × ℕ)) : sumR1 ((a,
  b) :: R) = wR1 a b + sumR1 R := rfl

private def mode1 : TokMode → ℕ
  | .BL0 => 1
  | _ => 0

private def R1 (m : TokMode) (P : List ℕ) (R : List (ℕ × ℕ)) : ℕ :=
  sumP1 P + sumR1 R + mode1 m

private def count0 : List ℕ → ℕ
  | [] => 0
  | 0 :: P => 1 + count0 P
  | (_ + 1) :: P => count0 P

@[simp] private theorem count0_nil : count0 [] = 0 := rfl
@[simp] private theorem count0_zero (P : List ℕ) : count0 (0 :: P) = 1 + count0 P := rfl
@[simp] private theorem count0_succ (k : ℕ) (P : List ℕ) : count0 ((k + 1) :: P) = count0 P := rfl

private def inv30 : List ℕ → ℕ
  | [] => 0
  | 3 :: P => count0 P + inv30 P
  | _ :: P => inv30 P

@[simp] private theorem inv30_nil : inv30 [] = 0 := rfl
@[simp] private theorem inv30_zero (P : List ℕ) : inv30 (0 :: P) = inv30 P := rfl
@[simp] private theorem inv30_one (P : List ℕ) : inv30 (1 :: P) = inv30 P := rfl
@[simp] private theorem inv30_two (P : List ℕ) : inv30 (2 :: P) = inv30 P := rfl
@[simp] private theorem inv30_three (P : List ℕ) : inv30 (3 :: P) = count0 P + inv30 P := rfl

private def R2 (m : TokMode) (P : List ℕ) (_ : List (ℕ × ℕ)) : ℕ :=
  inv30 P + (if m = .BL0 then count0 P else 0)

private def wP3 : ℕ → ℕ
  | 1 => 2
  | 2 => 30
  | 3 => 160
  | _ => 0

private def sumP3 : List ℕ → ℕ
  | [] => 0
  | p :: P => wP3 p + sumP3 P

@[simp] private theorem sumP3_nil : sumP3 [] = 0 := rfl
@[simp] private theorem sumP3_cons (p : ℕ) (P : List ℕ) : sumP3 (p :: P) = wP3 p + sumP3 P := rfl

private def wR3 (a b : ℕ) : ℕ :=
  if a = 0 then
    if b % 4 = 0 then 2
    else if b % 4 = 1 then 80
    else if b % 4 = 2 then 1
    else 90
  else if a = 1 then
    if b % 4 = 0 then 30
    else if b % 4 = 1 then 40
    else if b % 4 = 2 then 20
    else 0
  else 0

private def sumR3 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: R => wR3 a b + sumR3 R

@[simp] private theorem sumR3_nil : sumR3 [] = 0 := rfl
@[simp] private theorem sumR3_cons (a b : ℕ) (R : List (ℕ × ℕ)) : sumR3 ((a,
  b) :: R) = wR3 a b + sumR3 R := rfl

private def phi_m : TokMode → ℕ
  | .AR => 1
  | .EL => 0
  | .EL0_2 => 2
  | .EL0_0 => 3
  | .BL0 => 1

private def R3 (m : TokMode) (P : List ℕ) (R : List (ℕ × ℕ)) : ℕ :=
  sumP3 P + sumR3 R + phi_m m

private def wP4 : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | _ => 0

@[simp] private theorem wP4_zero : wP4 0 = 0 := rfl
@[simp] private theorem wP4_one : wP4 1 = 1 := rfl
@[simp] private theorem wP4_two : wP4 2 = 1 := rfl

private def count12 : List ℕ → ℕ
  | [] => 0
  | k :: P => wP4 k + count12 P

@[simp] private theorem count12_nil : count12 [] = 0 := rfl
@[simp] private theorem count12_cons (k : ℕ) (P : List ℕ) : count12 (k :: P) = wP4 k + count12 P :=
  rfl
@[simp] private theorem count12_zero (P : List ℕ) : count12 (0 :: P) = count12 P := by simp
@[simp] private theorem count12_one (P : List ℕ) : count12 (1 :: P) = 1 + count12 P := rfl
@[simp] private theorem count12_two (P : List ℕ) : count12 (2 :: P) = 1 + count12 P := rfl

private def count02 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: R => (if a = 0 ∧ b % 4 = 2 then 1 else 0) + count02 R

@[simp] private theorem count02_nil : count02 [] = 0 := rfl
@[simp] private theorem count02_cons (a b : ℕ) (R : List (ℕ × ℕ)) :
    count02 ((a, b) :: R) = (if a = 0 ∧ b % 4 = 2 then 1 else 0) + count02 R := rfl

private def inv02_10 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: R => (if (a = 0 ∨ a = 1) ∧ b % 4 = 0 then count02 R else 0) + inv02_10 R

@[simp] private theorem inv02_10_nil : inv02_10 [] = 0 := rfl
@[simp] private theorem inv02_10_cons (a b : ℕ) (R : List (ℕ × ℕ)) :
    inv02_10 ((a, b) :: R) = (if (a = 0 ∨ a = 1) ∧
      b % 4 = 0 then count02 R else 0) + inv02_10 R := rfl

private def b_m : TokMode → ℕ
  | .EL => 1
  | .EL0_2 => 1
  | _ => 0

private def d_m : TokMode → ℕ
  | .AR => 4
  | .EL0_2 => 4
  | .EL0_0 => 8
  | _ => 0

private def e_m : TokMode → ℕ
  | .AR => 2
  | .EL => 5
  | .EL0_2 => 8
  | .EL0_0 => 3
  | .BL0 => 0

private def R4 (m : TokMode) (P : List ℕ) (R : List (ℕ × ℕ)) : ℕ :=
  4 * inv02_10 R + 4 * count12 P * (count02 R + b_m m) + d_m m * count02 R + e_m m

private def R5 (m : TokMode) (P : List ℕ) (R : List (ℕ × ℕ)) : ℕ :=
  if m = .AR then R.length else P.length

private theorem wP1_pos_diff_2 (kp : ℕ) : wP1 (kp + 1) < wP1 (kp + 1 + 1 + 1) := by
  rcases kp with _ | _ | kp' <;> (simp [wP1]; try omega)

private theorem wP1_pos_diff_3 (kp : ℕ) : wP1 kp ≤ wP1 (kp + 1 + 1 + 1) := by
  rcases kp with _ | _ | _ | kp' <;> (simp [wP1]; try omega)

private theorem wP1_pos_diff_5 (kp : ℕ) : wP1 kp + 100 < wP1 (kp + 1 + 1 + 1 + 1 + 1) := by
  rcases kp with _ | _ | _ | kp' <;> (simp [wP1]; try omega)

private theorem wP1_br0_0_2 (k2p : ℕ) : wP1 (k2p + 4) < wP1 (k2p + 1 + 1) + 101 := by
  rcases k2p with _ | k2p' <;> (simp [wP1]; try omega)

private theorem bumpHead_weights (R : List (ℕ × ℕ)) :
    (sumR1 (bumpHead R) ≤ sumR1 R + 10 ∧ sumR3 (bumpHead R) ≤ sumR3 R + 2) ∨
    (sumR1 (bumpHead R) = sumR1 R + 100 ∧ sumR3 (bumpHead R) ≤ sumR3 R + 19) ∨
    (∃ b R', R = (0, b) :: R' ∧ b % 4 = 0 ∧
      sumR1 (bumpHead R) = sumR1 R + 100 ∧ sumR3 (bumpHead R) = sumR3 R + 28) := by
  rcases R with _ | ⟨⟨_ | _ | a', b⟩, R'⟩
  · left; simp [bumpHead, sumR1, sumR3, wR1, wR3]
  · rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · right; right; refine
        ⟨b, R', rfl, hb0, ?_, ?_⟩ <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb0] <;> omega
    · right; left; constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb1] <;> omega
    · right; left; constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb2] <;> omega
    · left; constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb3] <;> omega
  · left
    rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb0] <;> omega
    · constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb1] <;> omega
    · constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb2] <;> omega
    · (constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3, hb3]); omega
  · left; constructor <;> simp [bumpHead, sumR1, sumR3, wR1, wR3]

private theorem bumpHead_sumR1_le (R : List (ℕ × ℕ)) : sumR1 (bumpHead R) ≤ sumR1 R + 100 := by
  rcases bumpHead_weights R with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, h1, _⟩ <;> omega

private def ReachesStackOrHalt (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢* cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem reaches_of_in_stack {cfg : Cfg (Fin 2) (Fin 6)} (h : IsInStackSystem cfg) :
    ReachesStackOrHalt cfg :=
  ⟨cfg, ⟨0, rfl⟩, Or.inl h⟩

private theorem reaches_of_stepPlus_halt {cfg cfg' : Cfg (Fin 2) (Fin 6)}
    (h₁ : cfg [target_tm]⊢⁺ cfg') (h₂ : (step target_tm cfg').isNone) :
    ReachesStackOrHalt cfg :=
  ⟨cfg', stepPlus_stepStar h₁, Or.inr h₂⟩

private theorem reaches_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesStackOrHalt c₂) :
    ReachesStackOrHalt c₁ := by
  rcases h₂ with ⟨cfg', hs, hend⟩
  exact ⟨cfg', stepPlus_stepStar (stepPlus_stepStar_stepPlus h₁ hs), hend⟩

private theorem closes_of_stepPlus_reaches {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesStackOrHalt c₂) :
    Closes c₁ := by
  rcases h₂ with ⟨cfg', hs, hend⟩
  exact ⟨cfg', stepPlus_stepStar_stepPlus h₁ hs, hend⟩

-- ============================================================================
-- Step Lemmas for `tok_cfg`
-- ============================================================================

private theorem step_AR_nil_1 (K1 : List ℕ) (L : List (ℕ × ℕ)) :
    (tok_cfg .AR (1 :: K1) L []) [target_tm]⊢⁺ tok_cfg .EL K1 L [(0, 0)] := by
  dsimp only [tok_cfg]
  rw [encRight_nil, encTok_two, encRight_zero_sep0, encRight_nil]
  execute 3

private theorem step_AR_nil_2 (K1 : List ℕ) (L : List (ℕ × ℕ)) :
    (tok_cfg .AR (2 :: K1) L []) [target_tm]⊢⁺ tok_cfg .BL0 K1 L [(0, 0), (0, 0), (0, 0)] := by
  dsimp only [tok_cfg]
  rw [encRight_nil, encTok_three, encRight_zero_sep0, encRight_zero_sep0, encRight_zero_sep0,
    encRight_zero_sep0, encRight_nil]
  execute 31

private theorem step_AR_nil_ge3 (kpp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) :
    (tok_cfg .AR ((kpp + 3) :: K1) L []) [target_tm]⊢⁺ tok_cfg .EL (1 :: (kpp + 1) :: K1) L [(0,
      0)] := by
  dsimp only [tok_cfg]
  rw [encRight_nil, encTok_succ (kpp + 3), encTok_succ (kpp + 2), encTok_succ (kpp + 1),
      encTok_one, encRight_zero_sep0, encRight_nil]
  execute 13

private theorem step_AR_0_0 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 0) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((0,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (1 :: (kp + 1) :: K1) L Rp := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 0 b Rp, hb, encRight_zero_sep0, encTok_succ (kp + 1), encTok_two]
  execute 4

private theorem step_AR_0_1 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 1) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((0,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .EL ((kp + 1) :: K1) L (bumpHead Rp) := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 0 b Rp, hb, encRight_zero_sep1, encTok_succ (kp + 1), ← encRight_cons_one Rp]
  execute 7

private theorem step_AR_0_2 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 2) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((0,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .EL ((kp + 1) :: K1) L ((0, 0) :: Rp) := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 0 b Rp, hb, encRight_zero_sep2, encTok_succ (kp + 1), encRight_zero_sep0]
  execute 7

private theorem step_AR_0_3 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 3) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((0,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .EL ((kp + 1) :: K1) L ((0, 1) :: Rp) := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 0 b Rp, hb, encRight_zero_sep3, encTok_succ (kp + 1), encRight_zero_sep1]
  execute 7

private theorem step_AR_1_0 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 0) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((1,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (2 :: (kp + 1) :: K1) L Rp := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 1 b Rp, hb, encRight_succ, encRight_zero_sep0, encTok_succ (kp + 1),
    encTok_three]
  execute 5

private theorem step_AR_1_1 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 1) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((1,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (1 :: 0 :: (kp + 1) :: K1) L (bumpHead Rp) := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 1 b Rp, hb, encRight_succ, encRight_zero_sep1, encTok_succ (kp + 1), encTok_two,
    encTok_zero, ← encRight_cons_one Rp]
  execute 11

private theorem step_AR_1_2 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 2) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((1,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (1 :: 1 :: 0 :: (kp + 1) :: K1) L Rp := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 1 b Rp, hb, encRight_succ, encRight_zero_sep2, encTok_succ (kp + 1), encTok_two,
    encTok_one, encTok_zero]
  execute 15

private theorem step_AR_1_3 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ))
  (hb : b % 4 = 3) :
    (tok_cfg .AR ((kp + 1) :: K1) L ((1,
      b) :: Rp)) [target_tm]⊢⁺ tok_cfg .BL0 ((kp + 1) :: K1) L ((0, 0) :: (0,
        0) :: bumpHead Rp) := by
  dsimp only [tok_cfg]
  rw [encRight_mod4 1 b Rp, hb, encRight_succ, encRight_zero_sep3, encTok_succ (kp + 1),
      encRight_zero_sep0, encRight_zero_sep0, encRight_zero_sep0, ← encRight_cons_one Rp]
  execute 36

private theorem step_AR_ge2 (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (a b : ℕ) (Rp : List (ℕ × ℕ))
  :
    ReachesStackOrHalt (tok_cfg .AR ((kp + 1) :: K1) L ((a + 2, b) :: Rp)) := by
  refine reaches_of_stepPlus_halt (cfg' :=
    ⟨some D, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok ((kp + 1) :: K1) L,
      (([1] : List (Fin 2)) ^ a) +> ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight Rp)⟩⟩) ?_ rfl
  dsimp only [tok_cfg]
  rw [encRight_succ (a + 1) b Rp, encRight_succ a b Rp, encRight_cons_simp a b Rp,
    encTok_succ (kp + 1)]
  execute 4

private theorem step_EL_0 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL (0 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encRight_zero_sep0, encRight_zero_sep0]
  execute 6

private theorem step_EL_1 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_2 K1 L R := by
  dsimp only [tok_cfg]
  rw [encTok_one, encRight_zero_sep2]
  execute 2

private theorem step_EL_2 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_2 K1 L (bumpHead R) := by
  dsimp only [tok_cfg]
  rw [encTok_two, encRight_zero_sep2, ← encRight_cons_one R]
  execute 23

private theorem step_EL_3 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL (3 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 3) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_three, encRight_zero_sep0, encRight_zero_sep3]
  execute 7

private theorem step_EL_4 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL (4 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 3) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_four, encRight_zero_sep3]
  execute 7

private theorem step_EL_ge5 (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL ((kp + 5) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: kp :: K1) L ((0,
      3) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 4), encTok_succ (kp + 3), encTok_succ (kp + 2), encTok_succ (kp + 1),
    encTok_succ kp,
      encTok_two, encRight_zero_sep3]
  execute 10

private theorem step_EL0_2_0 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_2 (0 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 0) :: (0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encRight_zero_sep2, encRight_zero_sep0, encRight_zero_sep0, encRight_zero_sep0]
  execute 16

private theorem step_EL0_2_1 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_2 (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_0 K1 L ((0, 2) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_one, encRight_zero_sep0]
  execute 2

private theorem step_EL0_2_2 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_2 (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: 1 :: 0 :: 1 :: K1) L R := by
  dsimp only [tok_cfg]
  rw [encTok_two, encRight_zero_sep2, encTok_two, encTok_one, encTok_zero, encTok_one]
  execute 29

private theorem step_EL0_2_3 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_2 (3 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 1) :: (0, 2) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_three, encRight_zero_sep0, encRight_zero_sep1]
  execute 7

private theorem step_EL0_2_4 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_2 (4 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 1) :: (0, 2) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_four, encRight_zero_sep1]
  execute 7

private theorem step_EL0_2_ge5 (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_2 ((kp + 5) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: kp :: K1) L ((0, 1) :: (0,
      2) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 4), encTok_succ (kp + 3), encTok_succ (kp + 2), encTok_succ (kp + 1),
    encTok_succ kp,
      encTok_two, encRight_zero_sep1]
  execute 10

private theorem step_EL0_0_0 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_0 (0 :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: 0 :: K1) L R := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encRight_zero_sep0, encTok_two, encTok_zero]
  execute 7

private theorem step_EL0_0_1 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_0 (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_0 K1 L ((0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_one, encRight_zero_sep0]
  execute 2

private theorem step_EL0_0_2 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_0 (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (2 :: 1 :: K1) L R := by
  dsimp only [tok_cfg]
  rw [encTok_two, encRight_zero_sep0, encTok_three, encTok_one]
  execute 19

private theorem step_EL0_0_3 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_0 (3 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 1) :: (0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_three, encRight_zero_sep0 ((0, 1) :: (0, 0) :: R), encRight_zero_sep1]
  execute 7

private theorem step_EL0_0_4 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_0 (4 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 1) :: (0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_four, encRight_zero_sep1]
  execute 7

private theorem step_EL0_0_ge5 (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .EL0_0 ((kp + 5) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: kp :: K1) L ((0, 1) :: (0,
      0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 4), encTok_succ (kp + 3), encTok_succ (kp + 2), encTok_succ (kp + 1),
    encTok_succ kp,
      encTok_two, encRight_zero_sep1]
  execute 10

private theorem step_BL0_single_0 (L R : List (ℕ × ℕ)) :
    (tok_cfg .BL0 [0] L R) [target_tm]⊢⁺ cfg_CR_n_n (bumpHead L) ((0, 0) :: R) := by
  dsimp only [tok_cfg, cfg_CR_n_n]
  rw [encTok_zero, encTok_nil, ← encLeft_cons_one L]
  execute 1

private theorem step_BL0_0_k2 (k2 : ℕ) (K2 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .BL0 (0 :: k2 :: K2) L R) [target_tm]⊢⁺ tok_cfg .AR ((k2 + 2) :: K2) L R := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encRight_zero_sep0, encTok_succ (k2 + 2), encTok_succ (k2 + 1), encTok_succ k2]
  execute 3

private theorem step_BL0_1 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .BL0 (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_one, encRight_zero_sep0]
  execute 2

private theorem step_BL0_2 (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .BL0 (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 0) :: R) := by
  dsimp only [tok_cfg]
  rw [encTok_two]
  execute 2

private theorem step_BL0_ge3 (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) :
    (tok_cfg .BL0 ((kp + 3) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: 1 :: kp :: K1) L R := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 2), encTok_succ (kp + 1), encTok_succ kp, encRight_zero_sep0, encTok_two,
    encTok_one]
  execute 9

-- ============================================================================
-- Lexicographic Termination Proof for `tok_cfg`
-- ============================================================================

private theorem tok_closes_aux :
    ∀ r1 r2 r3 r4 r5 m P L R,
      ValidTok m P →
      R1 m P R = r1 → R2 m P R = r2 → R3 m P R = r3 → R4 m P R = r4 → R5 m P R = r5 →
      ReachesStackOrHalt (tok_cfg m P L R) := by
  intro r1
  refine Nat.strong_induction_on r1 ?_
  intro r1 ih1 r2
  refine Nat.strong_induction_on r2 ?_
  intro r2 ih2 r3
  refine Nat.strong_induction_on r3 ?_
  intro r3 ih3 r4
  refine Nat.strong_induction_on r4 ?_
  intro r4 ih4 r5
  refine Nat.strong_induction_on r5 ?_
  intro r5 ih5 m P L R hval hr1 hr2 hr3 hr4 hr5
  subst hr1; subst hr2; subst hr3; subst hr4; subst hr5
  cases m with
  | AR =>
    rcases hval with ⟨kp, K1, rfl⟩
    rcases R with _ | ⟨⟨_ | _ | a, b⟩, Rp⟩
    · -- R = []
      rcases kp with _ | _ | kpp
      · -- kp = 0 (P = 1 :: K1)
        refine reaches_stepPlus (step_AR_nil_1 K1 L) ?_
        refine ih3 (R3 .EL K1 [(0, 0)]) ?_ _ _ .EL K1 L [(0, 0)] trivial ?_ ?_ rfl rfl rfl
        · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
        · simp [R1, sumP1, wP1, sumR1, wR1, mode1]
        · simp [R2, inv30_one]
      · -- kp = 1 (P = 2 :: K1)
        refine reaches_stepPlus (step_AR_nil_2 K1 L) ?_
        refine ih1 (R1 .BL0 K1 [(0, 0), (0, 0), (0, 0)]) ?_ _ _ _ _ .BL0 K1 L [(0, 0), (0, 0),
          (0, 0)] trivial rfl rfl rfl rfl rfl
        simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
      · -- kp = kpp + 2 (P = (kpp + 3) :: K1)
        refine reaches_stepPlus (step_AR_nil_ge3 kpp K1 L) ?_
        refine ih1 (R1 .EL (1 :: (kpp + 1) :: K1) [(0,
          0)]) ?_ _ _ _ _ .EL (1 :: (kpp + 1) :: K1) L [(0, 0)] trivial rfl rfl rfl rfl rfl
        have hw := wP1_pos_diff_2 kpp
        simp [R1, sumP1, sumR1, wR1, mode1]; omega
    · -- R = (0, b) :: Rp
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · -- b % 4 = 0
        refine reaches_stepPlus (step_AR_0_0 kp K1 L b Rp hb0) ?_
        refine ih5 (R5 .AR (1 :: (kp + 1) :: K1) Rp) ?_ .AR (1 :: (kp + 1) :: K1) L Rp
          ⟨0, (kp + 1) :: K1, rfl⟩ ?_ ?_ ?_ ?_ rfl
        · simp [R5]
        · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb0]
        · simp [R2, inv30_one]
        · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb0]; omega
        · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, hb0, Nat.add_mul,
            Nat.mul_add]; omega
      · -- b % 4 = 1
        refine reaches_stepPlus (step_AR_0_1 kp K1 L b Rp hb1) ?_
        rcases bumpHead_weights Rp with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨b', R'', _, hb', h1, h3⟩
        · refine ih1 (R1 .EL ((kp + 1) :: K1) (bumpHead Rp)) ?_ _ _ _ _ .EL ((kp + 1) :: K1) L
            (bumpHead Rp) trivial rfl rfl rfl rfl rfl
          simp [R1, sumP1, sumR1, wR1, mode1, hb1]; omega
        · refine ih3 (R3 .EL ((kp + 1) :: K1) (bumpHead Rp)) ?_ _ _ .EL ((kp + 1) :: K1) L
            (bumpHead Rp) trivial ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, sumR3, wR3, phi_m, hb1]; omega
          · simp [R1, sumP1, sumR1, wR1, mode1, hb1]; omega
          · simp [R2]
        · refine ih3 (R3 .EL ((kp + 1) :: K1) (bumpHead Rp)) ?_ _ _ .EL ((kp + 1) :: K1) L
            (bumpHead Rp) trivial ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, sumR3, wR3, phi_m, hb1]; omega
          · simp [R1, sumP1, sumR1, wR1, mode1, hb1]; omega
          · simp [R2]
      · -- b % 4 = 2
        refine reaches_stepPlus (step_AR_0_2 kp K1 L b Rp hb2) ?_
        refine ih4 (R4 .EL ((kp + 1) :: K1) ((0, 0) :: Rp)) ?_ _ .EL ((kp + 1) :: K1) L ((0,
          0) :: Rp) trivial ?_ ?_ ?_ rfl rfl
        · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, hb2, Nat.add_mul,
            Nat.mul_add]; omega
        · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb2]
        · simp [R2]
        · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb2]; omega
      · -- b % 4 = 3
        refine reaches_stepPlus (step_AR_0_3 kp K1 L b Rp hb3) ?_
        refine ih3 (R3 .EL ((kp + 1) :: K1) ((0, 1) :: Rp)) ?_ _ _ .EL ((kp + 1) :: K1) L ((0,
          1) :: Rp) trivial ?_ ?_ rfl rfl rfl
        · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb3]
        · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb3]
        · simp [R2]
    · -- R = (1, b) :: Rp
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · -- b % 4 = 0
        refine reaches_stepPlus (step_AR_1_0 kp K1 L b Rp hb0) ?_
        refine ih5 (R5 .AR (2 :: (kp + 1) :: K1) Rp) ?_ .AR (2 :: (kp + 1) :: K1) L Rp
          ⟨1, (kp + 1) :: K1, rfl⟩ ?_ ?_ ?_ ?_ rfl
        · simp [R5]
        · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb0]; omega
        · simp [R2, inv30_two]
        · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb0]; omega
        · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, hb0, Nat.add_mul,
            Nat.mul_add]; omega
      · -- b % 4 = 1
        refine reaches_stepPlus (step_AR_1_1 kp K1 L b Rp hb1) ?_
        rcases bumpHead_weights Rp with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨b', R'', _, hb', h1, h3⟩
        · refine ih1 (R1 .AR (1 :: 0 :: (kp + 1) :: K1) (bumpHead Rp)) ?_ _ _ _ _ .AR (1 :: 0 ::
            (kp + 1) :: K1) L (bumpHead Rp) ⟨0, 0 :: (kp + 1) :: K1, rfl⟩ rfl rfl rfl rfl rfl
          simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb1]; omega
        · refine ih3 (R3 .AR (1 :: 0 :: (kp + 1) :: K1) (bumpHead Rp)) ?_ _ _ .AR (1 :: 0 :: (kp +
            1) :: K1) L (bumpHead Rp) ⟨0, 0 :: (kp + 1) :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb1]; omega
          · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb1]; omega
          · simp [R2, inv30_one, inv30_zero]
        · refine ih3 (R3 .AR (1 :: 0 :: (kp + 1) :: K1) (bumpHead Rp)) ?_ _ _ .AR (1 :: 0 :: (kp +
            1) :: K1) L (bumpHead Rp) ⟨0, 0 :: (kp + 1) :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb1]; omega
          · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb1]; omega
          · simp [R2, inv30_one, inv30_zero]
      · -- b % 4 = 2
        refine reaches_stepPlus (step_AR_1_2 kp K1 L b Rp hb2) ?_
        refine ih3 (R3 .AR (1 :: 1 :: 0 :: (kp + 1) :: K1) Rp) ?_ _ _ .AR (1 :: 1 :: 0 :: (kp + 1)
          :: K1) L Rp ⟨0, 1 :: 0 :: (kp + 1) :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
        · simp [R3, sumP3, wP3, sumR3, wR3, phi_m, hb2]; omega
        · simp [R1, sumP1, wP1, sumR1, wR1, mode1, hb2]; omega
        · simp [R2, inv30_one, inv30_zero]
      · -- b % 4 = 3
        refine reaches_stepPlus (step_AR_1_3 kp K1 L b Rp hb3) ?_
        refine ih1 (R1 .BL0 ((kp + 1) :: K1) ((0, 0) :: (0,
          0) :: bumpHead Rp)) ?_ _ _ _ _ .BL0 ((kp + 1) :: K1) L ((0, 0) :: (0,
            0) :: bumpHead Rp) trivial rfl rfl rfl rfl rfl
        have h1 := bumpHead_sumR1_le Rp
        simp [R1, sumP1, sumR1, wR1, mode1, hb3]; omega
    · -- R = (a + 2, b) :: Rp
      exact step_AR_ge2 kp K1 L a b Rp
  | EL =>
    rcases P with _ | ⟨_ | _ | _ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.EL_00_0, L, R, rfl⟩
    · -- P = 0 :: K1
      refine reaches_stepPlus (step_EL_0 K1 L R) ?_
      refine ih1 (R1 .BL0 K1 ((0, 0) :: R)) ?_ _ _ _ _ .BL0 K1 L ((0,
        0) :: R) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_EL_1 K1 L R) ?_
      refine ih4 (R4 .EL0_2 K1 R) ?_ _ .EL0_2 K1 L R trivial ?_ ?_ ?_ rfl rfl
      · simp [R4, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul, Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_one]
      · simp [R3, sumP3, wP3, phi_m]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_EL_2 K1 L R) ?_
      rcases bumpHead_weights R with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨b, Rp, rfl, hb0, h1, h3⟩
      · refine ih1 (R1 .EL0_2 K1 (bumpHead R)) ?_ _ _ _ _ .EL0_2 K1 L (bumpHead R) trivial rfl rfl
          rfl rfl rfl
        simp [R1, sumP1, wP1, mode1]; omega
      · refine ih3 (R3 .EL0_2 K1 (bumpHead R)) ?_ _ _ .EL0_2 K1 L (bumpHead R) trivial ?_ ?_ rfl
          rfl rfl
        · simp [R3, sumP3, wP3, phi_m]; omega
        · simp [R1, sumP1, wP1, mode1]; omega
        · simp [R2, inv30_two]
      · refine ih4 (R4 .EL0_2 K1 (bumpHead ((0, b) :: Rp))) ?_ _ .EL0_2 K1 L (bumpHead ((0,
          b) :: Rp)) trivial ?_ ?_ ?_ rfl rfl
        · simp [bumpHead, R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m,
            hb0, Nat.add_mul, Nat.mul_add]; omega
        · simp [bumpHead, R1, sumP1, wP1, sumR1, wR1, mode1, hb0]; omega
        · simp [R2, inv30_two]
        · simp [bumpHead, R3, sumP3, wP3, sumR3, wR3, phi_m, hb0]; omega
    · -- P = 3 :: K1
      refine reaches_stepPlus (step_EL_3 K1 L R) ?_
      refine ih3 (R3 .BL0 K1 ((0, 3) :: R)) ?_ _ _ .BL0 K1 L ((0, 3) :: R) trivial ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
      · simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
      · simp [R2, inv30_three]; omega
    · -- P = 4 :: K1
      refine reaches_stepPlus (step_EL_4 K1 L R) ?_
      refine ih1 (R1 .EL K1 ((0, 3) :: R)) ?_ _ _ _ _ .EL K1 L ((0,
        3) :: R) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
    · -- P = (kp + 5) :: K1
      refine reaches_stepPlus (step_EL_ge5 kp K1 L R) ?_
      refine ih1 (R1 .AR (1 :: kp :: K1) ((0, 3) :: R)) ?_ _ _ _ _ .AR (1 :: kp :: K1) L ((0,
        3) :: R) ⟨0, kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_5 kp
      simp [R1, sumP1, sumR1, wR1, mode1]; omega
  | EL0_2 =>
    rcases P with _ | ⟨_ | _ | _ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.EL_0_n, L, (0, 2) :: R, rfl⟩
    · -- P = 0 :: K1
      refine reaches_stepPlus (step_EL0_2_0 K1 L R) ?_
      refine ih1 (R1 .BL0 K1 ((0, 0) :: (0, 0) :: R)) ?_ _ _ _ _ .BL0 K1 L ((0, 0) :: (0,
        0) :: R) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_EL0_2_1 K1 L R) ?_
      refine ih4 (R4 .EL0_0 K1 ((0, 2) :: R)) ?_ _ .EL0_0 K1 L ((0,
        2) :: R) trivial ?_ ?_ ?_ rfl rfl
      · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul,
          Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, sumR1, wR1, mode1]
      · simp [R2, inv30_one]
      · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_EL0_2_2 K1 L R) ?_
      refine ih3 (R3 .AR (1 :: 1 :: 0 :: 1 :: K1) R) ?_ _ _ .AR (1 :: 1 :: 0 :: 1 :: K1) L R
        ⟨0, 1 :: 0 :: 1 :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, phi_m]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_two, inv30_one, inv30_zero]
    · -- P = 3 :: K1
      refine reaches_stepPlus (step_EL0_2_3 K1 L R) ?_
      refine ih3 (R3 .BL0 K1 ((0, 1) :: (0, 2) :: R)) ?_ _ _ .BL0 K1 L ((0, 1) :: (0,
        2) :: R) trivial ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
      · simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
      · simp [R2, inv30_three]; omega
    · -- P = 4 :: K1
      refine reaches_stepPlus (step_EL0_2_4 K1 L R) ?_
      refine ih1 (R1 .EL K1 ((0, 1) :: (0, 2) :: R)) ?_ _ _ _ _ .EL K1 L ((0, 1) :: (0,
        2) :: R) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
    · -- P = (kp + 5) :: K1
      refine reaches_stepPlus (step_EL0_2_ge5 kp K1 L R) ?_
      refine ih1 (R1 .AR (1 :: kp :: K1) ((0, 1) :: (0,
        2) :: R)) ?_ _ _ _ _ .AR (1 :: kp :: K1) L ((0, 1) :: (0, 2) :: R)
          ⟨0, kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_5 kp
      simp [R1, sumP1, sumR1, wR1, mode1]; omega
  | EL0_0 =>
    rcases P with _ | ⟨_ | _ | _ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.EL_0_n, L, (0, 0) :: R, rfl⟩
    · -- P = 0 :: K1
      refine reaches_stepPlus (step_EL0_0_0 K1 L R) ?_
      refine ih4 (R4 .AR (1 :: 0 :: K1) R) ?_ _ .AR (1 :: 0 :: K1) L R
        ⟨0, 0 :: K1, rfl⟩ ?_ ?_ ?_ rfl rfl
      · simp [R4, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul, Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_one, inv30_zero]
      · simp [R3, sumP3, wP3, phi_m]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_EL0_0_1 K1 L R) ?_
      refine ih5 (R5 .EL0_0 K1 ((0, 0) :: R)) ?_ .EL0_0 K1 L ((0, 0) :: R) trivial ?_ ?_ ?_ ?_ rfl
      · simp [R5]
      · simp [R1, sumP1, wP1, sumR1, wR1, mode1]
      · simp [R2, inv30_one]
      · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
      · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul,
          Nat.mul_add]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_EL0_0_2 K1 L R) ?_
      refine ih4 (R4 .AR (2 :: 1 :: K1) R) ?_ _ .AR (2 :: 1 :: K1) L R
        ⟨1, 1 :: K1, rfl⟩ ?_ ?_ ?_ rfl rfl
      · simp [R4, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul, Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_two, inv30_one]
      · simp [R3, sumP3, wP3, phi_m]; omega
    · -- P = 3 :: K1
      refine reaches_stepPlus (step_EL0_0_3 K1 L R) ?_
      refine ih3 (R3 .BL0 K1 ((0, 1) :: (0, 0) :: R)) ?_ _ _ .BL0 K1 L ((0, 1) :: (0,
        0) :: R) trivial ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
      · simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
      · simp [R2, inv30_three]; omega
    · -- P = 4 :: K1
      refine reaches_stepPlus (step_EL0_0_4 K1 L R) ?_
      refine ih1 (R1 .EL K1 ((0, 1) :: (0, 0) :: R)) ?_ _ _ _ _ .EL K1 L ((0, 1) :: (0,
        0) :: R) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumR1, wR1, mode1]; omega
    · -- P = (kp + 5) :: K1
      refine reaches_stepPlus (step_EL0_0_ge5 kp K1 L R) ?_
      refine ih1 (R1 .AR (1 :: kp :: K1) ((0, 1) :: (0,
        0) :: R)) ?_ _ _ _ _ .AR (1 :: kp :: K1) L ((0, 1) :: (0, 0) :: R)
          ⟨0, kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_5 kp
      simp [R1, sumP1, sumR1, wR1, mode1]; omega
  | BL0 =>
    rcases P with _ | ⟨_ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.BL_n_n, L, (0, 0) :: R, rfl⟩
    · -- P = 0 :: K1
      rcases K1 with _ | ⟨_ | _ | k2p, K2⟩
      · -- P = [0]
        exact reaches_stepPlus (step_BL0_single_0 L R) (reaches_of_in_stack
          ⟨.CR_n_n, bumpHead L, (0, 0) :: R, rfl⟩)
      · -- P = 0 :: 0 :: K2
        refine reaches_stepPlus (step_BL0_0_k2 0 K2 L R) ?_
        refine ih1 (R1 .AR (2 :: K2) R) ?_ _ _ _ _ .AR (2 :: K2) L R
          ⟨1, K2, rfl⟩ rfl rfl rfl rfl rfl
        simp [R1, sumP1, wP1, mode1]
      · -- P = 0 :: 1 :: K2
        refine reaches_stepPlus (step_BL0_0_k2 1 K2 L R) ?_
        refine ih2 (R2 .AR (3 :: K2) R) ?_ _ _ _ .AR (3 :: K2) L R ⟨2, K2, rfl⟩ ?_ rfl rfl rfl rfl
        · simp [R2, inv30_zero, inv30_one, inv30_three, count0_zero, count0_succ 0]; omega
        · simp [R1, sumP1, wP1, mode1]; omega
      · -- P = 0 :: (k2p + 2) :: K2
        refine reaches_stepPlus (step_BL0_0_k2 (k2p + 2) K2 L R) ?_
        refine ih1 (R1 .AR ((k2p + 4) :: K2) R) ?_ _ _ _ _ .AR ((k2p + 4) :: K2) L R
          ⟨k2p + 3, K2, rfl⟩ rfl rfl rfl rfl rfl
        have hw := wP1_br0_0_2 k2p
        simp [R1, sumP1, mode1]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_BL0_1 K1 L R) ?_
      refine ih5 (R5 .BL0 K1 ((0, 0) :: R)) ?_ .BL0 K1 L ((0, 0) :: R) trivial ?_ ?_ ?_ ?_ rfl
      · simp [R5]
      · simp [R1, sumP1, wP1, sumR1, wR1, mode1]
      · simp [R2, inv30_one, count0_succ 0]
      · simp [R3, sumP3, wP3, sumR3, wR3, phi_m]; omega
      · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul,
          Nat.mul_add]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_BL0_2 K1 L R) ?_
      refine ih1 (R1 .EL K1 ((0, 0) :: R)) ?_ _ _ _ _ .EL K1 L ((0,
        0) :: R) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumR1, wR1, mode1]
    · -- P = (kp + 3) :: K1
      refine reaches_stepPlus (step_BL0_ge3 kp K1 L R) ?_
      refine ih1 (R1 .AR (1 :: 1 :: kp :: K1) R) ?_ _ _ _ _ .AR (1 :: 1 :: kp :: K1) L R
        ⟨0, 1 :: kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_3 kp
      simp [R1, sumP1, mode1]; omega

private theorem tok_closes (m : TokMode) (P : List ℕ) (L R : List (ℕ × ℕ)) (hval : ValidTok m P) :
    ReachesStackOrHalt (tok_cfg m P L R) :=
  tok_closes_aux (R1 m P R) (R2 m P R) (R3 m P R) (R4 m P R) (R5 m P R) m P L R hval rfl rfl rfl
    rfl rfl

-- ============================================================================
-- Outer Mode Closure Lemmas (`CR_n_n, EL_00_0, EL_0_n, BL_n_n, AR_n_n`)
-- ============================================================================

private theorem mode_CR_closed (L R : List (ℕ × ℕ)) : Closes (cfg_CR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | a, b⟩, Rp⟩
  · refine ⟨cfg_AR_n_n (bumpHead L) [], ?_, Or.inl ⟨.AR_n_n, bumpHead L, [], rfl⟩⟩
    dsimp only [cfg_CR_n_n, cfg_AR_n_n]
    rw [encRight_nil, ← encLeft_cons_one L]
    execute 1
  · rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · refine
        ⟨cfg_AR_n_n (bumpHead (bumpHead L)) Rp, ?_, Or.inl
          ⟨.AR_n_n, bumpHead (bumpHead L), Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_AR_n_n]
      rw [encRight_mod4 0 b Rp, hb0, encRight_zero_sep0, ← encLeft_cons_one (bumpHead L),
        ← encLeft_cons_one L]
      execute 2
    · refine
        ⟨cfg_BL_n_n (bumpHead (bumpHead L)) (bumpHead Rp), ?_, Or.inl
          ⟨.BL_n_n, bumpHead (bumpHead L), bumpHead Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_BL_n_n]
      rw [encRight_mod4 0 b Rp, hb1, encRight_zero_sep1, ← encRight_cons_one Rp,
        ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
      execute 3
    · refine
        ⟨cfg_BL_n_n (bumpHead (bumpHead L)) ((0, 0) :: Rp), ?_, Or.inl
          ⟨.BL_n_n, bumpHead (bumpHead L), (0, 0) :: Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_BL_n_n]
      rw [encRight_mod4 0 b Rp, hb2, encRight_zero_sep2, encRight_zero_sep0,
        ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
      execute 3
    · refine
        ⟨cfg_BL_n_n (bumpHead (bumpHead L)) ((0, 1) :: Rp), ?_, Or.inl
          ⟨.BL_n_n, bumpHead (bumpHead L), (0, 1) :: Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_BL_n_n]
      rw [encRight_mod4 0 b Rp, hb3, encRight_zero_sep3, encRight_zero_sep1,
        ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
      execute 3
  · refine ⟨⟨some D, ⟨1, (1 : Fin 2) >> encLeft L,
        (([1] : List (Fin 2)) ^ a) +> ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight Rp)⟩⟩,
          ?_, Or.inr rfl⟩
    dsimp only [cfg_CR_n_n]
    rw [encRight_succ a b Rp, encRight_cons_simp a b Rp]
    execute 1

private theorem mode_EL_00_closed (L R : List (ℕ × ℕ)) : Closes (cfg_EL_00_0 L R) := by
  rcases L with _ | ⟨⟨_ | _ | d, c⟩, L3⟩
  · refine
      ⟨cfg_BL_n_n [] ((0, 0) :: (0, 0) :: R), ?_, Or.inl ⟨.BL_n_n, [], (0, 0) :: (0, 0) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_BL_n_n]
    rw [encLeft_nil, encRight_zero_sep0, encRight_zero_sep0]
    execute 6
  · refine ⟨cfg_EL_0_n L3 ((0, 2) :: R), ?_, Or.inl ⟨.EL_0_n, L3, (0, 2) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_EL_0_n]
    rw [encLeft_mod1 0 c L3, encLeft_zero, encRight_zero_sep2]
    execute 2
  · refine
      ⟨cfg_CR_n_n (bumpHead L3) ((0, 3) :: R), ?_, Or.inl ⟨.CR_n_n, bumpHead L3, (0, 3) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_CR_n_n]
    rw [encLeft_mod1 1 c L3, encLeft_one, encRight_zero_sep3, ← encLeft_cons_one L3]
    execute 6
  · refine
      ⟨cfg_BL_n_n ((d, 0) :: L3) ((0, 3) :: R), ?_, Or.inl
        ⟨.BL_n_n, (d, 0) :: L3, (0, 3) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_BL_n_n]
    rw [encLeft_mod1 (d + 2) c L3, encLeft_succ (d + 1) 0 L3, encLeft_succ d 0 L3,
        encLeft_cons_simp d 0 L3, encRight_zero_sep3]
    execute 5

private theorem mode_EL_0_closed (L R : List (ℕ × ℕ)) : Closes (cfg_EL_0_n L R) := by
  rcases L with _ | ⟨⟨_ | _ | d, c⟩, L3⟩
  · refine ⟨cfg_AR_n_n [(0, 0)] R, ?_, Or.inl ⟨.AR_n_n, [(0, 0)], R, rfl⟩⟩
    dsimp only [cfg_EL_0_n, cfg_AR_n_n]
    rw [encLeft_nil, encLeft_zero, encLeft_nil]
    execute 3
  · refine ⟨cfg_EL_0_n L3 ((0, 0) :: R), ?_, Or.inl ⟨.EL_0_n, L3, (0, 0) :: R, rfl⟩⟩
    dsimp only [cfg_EL_0_n]
    rw [encLeft_mod1 0 c L3, encLeft_zero, encRight_zero_sep0]
    execute 2
  · refine
      ⟨cfg_CR_n_n (bumpHead L3) ((0, 1) :: R), ?_, Or.inl ⟨.CR_n_n, bumpHead L3, (0, 1) :: R, rfl⟩⟩
    dsimp only [cfg_EL_0_n, cfg_CR_n_n]
    rw [encLeft_mod1 1 c L3, encLeft_one, encRight_zero_sep1, ← encLeft_cons_one L3]
    execute 6
  · refine
      ⟨cfg_BL_n_n ((d, 0) :: L3) ((0, 1) :: R), ?_, Or.inl
        ⟨.BL_n_n, (d, 0) :: L3, (0, 1) :: R, rfl⟩⟩
    dsimp only [cfg_EL_0_n, cfg_BL_n_n]
    rw [encLeft_mod1 (d + 2) c L3, encLeft_succ (d + 1) 0 L3, encLeft_succ d 0 L3,
        encLeft_cons_simp d 0 L3, encRight_zero_sep1]
    execute 5

private theorem mode_BL_closed (L R : List (ℕ × ℕ)) : Closes (cfg_BL_n_n L R) := by
  rcases L with _ | ⟨⟨_ | _ | _ | d, c⟩, L3⟩
  · refine ⟨cfg_CR_n_n [(0, 0)] R, ?_, Or.inl ⟨.CR_n_n, [(0, 0)], R, rfl⟩⟩
    dsimp only [cfg_BL_n_n, cfg_CR_n_n]
    rw [encLeft_nil, encLeft_zero, encLeft_nil]
    execute 1
  · refine ⟨cfg_BL_n_n L3 ((0, 0) :: R), ?_, Or.inl ⟨.BL_n_n, L3, (0, 0) :: R, rfl⟩⟩
    dsimp only [cfg_BL_n_n]
    rw [encLeft_mod1 0 c L3, encLeft_zero, encRight_zero_sep0]
    execute 2
  · refine ⟨cfg_EL_00_0 L3 R, ?_, Or.inl ⟨.EL_00_0, L3, R, rfl⟩⟩
    dsimp only [cfg_BL_n_n, cfg_EL_00_0]
    rw [encLeft_mod1 1 c L3, encLeft_one]
    execute 2
  · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AR [1, 0] L3 R) ?_ (tok_closes .AR [1, 0] L3 R
      ⟨0, [0], rfl⟩)
    dsimp only [cfg_BL_n_n, tok_cfg]
    rw [encLeft_mod1 2 c L3, encLeft_two, encTok_two, encTok_zero, encTok_nil]
    execute 5
  · refine
      ⟨cfg_AR_n_n ((1, 0) :: (d, 0) :: L3) R, ?_, Or.inl ⟨.AR_n_n, (1, 0) :: (d, 0) :: L3, R, rfl⟩⟩
    dsimp only [cfg_BL_n_n, cfg_AR_n_n]
    rw [encLeft_mod1 (d + 3) c L3, encLeft_succ (d + 2) 0 L3, encLeft_succ (d + 1) 0 L3,
        encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_one, encLeft_cons_simp d 0 L3]
    execute 5

private theorem mode_AR_closed (L R : List (ℕ × ℕ)) : Closes (cfg_AR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | _ | a, b⟩, Rp⟩
  · -- R = []
    refine ⟨cfg_BL_n_n L [(0, 0)], ?_, Or.inl ⟨.BL_n_n, L, [(0, 0)], rfl⟩⟩
    dsimp only [cfg_AR_n_n, cfg_BL_n_n]
    rw [encRight_nil, encRight_zero_sep0, encRight_nil]
    execute 1
  · -- R = (0, b) :: Rp
    rcases L with _ | ⟨⟨_ | d, c⟩, L3⟩
    · refine ⟨cfg_BL_n_n [(0, 0)] ((0, b) :: Rp), ?_, Or.inl ⟨.BL_n_n, [(0, 0)], (0, b) :: Rp, rfl⟩⟩
      dsimp only [cfg_AR_n_n, cfg_BL_n_n]
      rw [encLeft_nil, encRight_cons_simp 0 b Rp, encLeft_zero, encLeft_nil]
      execute 5
    · -- L = (0, c) :: L3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AR [1, 0] L3 Rp) ?_ (tok_closes .AR [1,
          0] L3 Rp ⟨0, [0], rfl⟩)
        dsimp only [cfg_AR_n_n, tok_cfg]
        rw [encRight_mod4 0 b Rp, hb0, encRight_zero_sep0, encLeft_mod1 0 c L3, encLeft_zero,
            encTok_two, encTok_zero, encTok_nil]
        execute 4
      · refine
          ⟨cfg_BL_n_n L3 ((0, 0) :: (0, 0) :: bumpHead Rp), ?_, Or.inl
            ⟨.BL_n_n, L3, (0, 0) :: (0, 0) :: bumpHead Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 0 b Rp, hb1, encRight_zero_sep1, encLeft_mod1 0 c L3, encLeft_zero,
            encRight_zero_sep0, encRight_zero_sep0, ← encRight_cons_one Rp]
        execute 13
      · refine
          ⟨cfg_BL_n_n L3 ((0, 0) :: (0, 0) :: (0, 0) :: Rp), ?_, Or.inl
            ⟨.BL_n_n, L3, (0, 0) :: (0, 0) :: (0, 0) :: Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 0 b Rp, hb2, encRight_zero_sep2, encLeft_mod1 0 c L3, encLeft_zero,
            encRight_zero_sep0, encRight_zero_sep0, encRight_zero_sep0]
        execute 13
      · refine
          ⟨cfg_BL_n_n L3 ((0, 0) :: (0, 0) :: (0, 1) :: Rp), ?_, Or.inl
            ⟨.BL_n_n, L3, (0, 0) :: (0, 0) :: (0, 1) :: Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 0 b Rp, hb3, encRight_zero_sep3, encLeft_mod1 0 c L3, encLeft_zero,
            encRight_zero_sep0, encRight_zero_sep0, encRight_zero_sep1]
        execute 13
    · -- L = (d + 1, c) :: L3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine
          ⟨cfg_AR_n_n ((1, 0) :: (d, 0) :: L3) Rp, ?_, Or.inl
            ⟨.AR_n_n, (1, 0) :: (d, 0) :: L3, Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n]
        rw [encRight_mod4 0 b Rp, hb0, encRight_zero_sep0, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_one, encLeft_cons_simp d 0 L3]
        execute 4
      · refine
          ⟨cfg_BL_n_n ((1, 0) :: (d, 0) :: L3) (bumpHead Rp), ?_, Or.inl
            ⟨.BL_n_n, (1, 0) :: (d, 0) :: L3, bumpHead Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 0 b Rp, hb1, encRight_zero_sep1, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_one, encLeft_cons_simp d 0 L3,
              ← encRight_cons_one Rp]
        execute 5
      · refine
          ⟨cfg_BL_n_n ((1, 0) :: (d, 0) :: L3) ((0, 0) :: Rp), ?_, Or.inl
            ⟨.BL_n_n, (1, 0) :: (d, 0) :: L3, (0, 0) :: Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 0 b Rp, hb2, encRight_zero_sep2, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_one, encLeft_cons_simp d 0 L3,
              encRight_zero_sep0]
        execute 5
      · refine
          ⟨cfg_BL_n_n ((1, 0) :: (d, 0) :: L3) ((0, 1) :: Rp), ?_, Or.inl
            ⟨.BL_n_n, (1, 0) :: (d, 0) :: L3, (0, 1) :: Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 0 b Rp, hb3, encRight_zero_sep3, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_one, encLeft_cons_simp d 0 L3,
              encRight_zero_sep1]
        execute 5
  · -- R = (1, b) :: Rp
    rcases L with _ | ⟨⟨_ | d, c⟩, L3⟩
    · refine ⟨cfg_BL_n_n [(0, 0)] ((1, b) :: Rp), ?_, Or.inl ⟨.BL_n_n, [(0, 0)], (1, b) :: Rp, rfl⟩⟩
      dsimp only [cfg_AR_n_n, cfg_BL_n_n]
      rw [encLeft_nil, encRight_cons_simp 1 b Rp, encLeft_zero, encLeft_nil]
      execute 5
    · -- L = (0, c) :: L3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AR [2, 0] L3 Rp) ?_ (tok_closes .AR [2,
          0] L3 Rp ⟨1, [0], rfl⟩)
        dsimp only [cfg_AR_n_n, tok_cfg]
        rw [encRight_mod4 1 b Rp, hb0, encRight_succ, encRight_zero_sep0, encLeft_mod1 0 c L3,
            encLeft_zero, encTok_three, encTok_zero, encTok_nil]
        execute 5
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AR [1,
          0, 0] L3 (bumpHead Rp)) ?_ (tok_closes .AR [1, 0, 0] L3 (bumpHead Rp) ⟨0, [0, 0], rfl⟩)
        dsimp only [cfg_AR_n_n, tok_cfg]
        rw [encRight_mod4 1 b Rp, hb1, encRight_succ, encRight_zero_sep1, encLeft_mod1 0 c L3,
            encLeft_zero, encTok_two, encTok_zero, encTok_zero, encTok_nil, ← encRight_cons_one Rp]
        execute 11
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AR [1,
          0, 0] L3 ((0, 0) :: Rp)) ?_ (tok_closes .AR [1, 0, 0] L3 ((0, 0) :: Rp) ⟨0, [0, 0], rfl⟩)
        dsimp only [cfg_AR_n_n, tok_cfg]
        rw [encRight_mod4 1 b Rp, hb2, encRight_succ, encRight_zero_sep2, encLeft_mod1 0 c L3,
            encLeft_zero, encTok_two, encTok_zero, encTok_zero, encTok_nil, encRight_zero_sep0]
        execute 11
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AR [1,
          0, 0] L3 ((0, 1) :: Rp)) ?_ (tok_closes .AR [1, 0, 0] L3 ((0, 1) :: Rp) ⟨0, [0, 0], rfl⟩)
        dsimp only [cfg_AR_n_n, tok_cfg]
        rw [encRight_mod4 1 b Rp, hb3, encRight_succ, encRight_zero_sep3, encLeft_mod1 0 c L3,
            encLeft_zero, encTok_two, encTok_zero, encTok_zero, encTok_nil, encRight_zero_sep1]
        execute 11
    · -- L = (d + 1, c) :: L3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine
          ⟨cfg_AR_n_n ((2, 0) :: (d, 0) :: L3) Rp, ?_, Or.inl
            ⟨.AR_n_n, (2, 0) :: (d, 0) :: L3, Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n]
        rw [encRight_mod4 1 b Rp, hb0, encRight_succ, encRight_zero_sep0, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_two, encLeft_cons_simp d 0 L3]
        execute 5
      · refine
          ⟨cfg_BL_n_n ((2, 0) :: (d, 0) :: L3) (bumpHead Rp), ?_, Or.inl
            ⟨.BL_n_n, (2, 0) :: (d, 0) :: L3, bumpHead Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 1 b Rp, hb1, encRight_succ, encRight_zero_sep1, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_two, encLeft_cons_simp d 0 L3,
              ← encRight_cons_one Rp]
        execute 6
      · refine
          ⟨cfg_BL_n_n ((2, 0) :: (d, 0) :: L3) ((0, 0) :: Rp), ?_, Or.inl
            ⟨.BL_n_n, (2, 0) :: (d, 0) :: L3, (0, 0) :: Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 1 b Rp, hb2, encRight_succ, encRight_zero_sep2, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_two, encLeft_cons_simp d 0 L3,
              encRight_zero_sep0]
        execute 6
      · refine
          ⟨cfg_BL_n_n ((2, 0) :: (d, 0) :: L3) ((0, 1) :: Rp), ?_, Or.inl
            ⟨.BL_n_n, (2, 0) :: (d, 0) :: L3, (0, 1) :: Rp, rfl⟩⟩
        dsimp only [cfg_AR_n_n, cfg_BL_n_n]
        rw [encRight_mod4 1 b Rp, hb3, encRight_succ, encRight_zero_sep3, encLeft_mod1 (d + 1) c L3,
            encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_two, encLeft_cons_simp d 0 L3,
              encRight_zero_sep1]
        execute 6
  · -- R = (a + 2, b) :: Rp
    rcases L with _ | ⟨⟨d, c⟩, L3⟩
    · refine
        ⟨cfg_BL_n_n [(0, 0)] ((a + 2, b) :: Rp), ?_, Or.inl
          ⟨.BL_n_n, [(0, 0)], (a + 2, b) :: Rp, rfl⟩⟩
      dsimp only [cfg_AR_n_n, cfg_BL_n_n]
      rw [encLeft_nil, encRight_cons_simp (a + 2) b Rp, encLeft_zero, encLeft_nil]
      execute 5
    · refine
        ⟨⟨some D,
          ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((encLeft L3 <+
            (([0] : List (Fin 2)) ^ 1)) <+ (([1] : List (Fin 2)) ^ d)),
          (([1] : List (Fin 2)) ^ a) +> ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight Rp)⟩⟩,
            ?_, Or.inr rfl⟩
      dsimp only [cfg_AR_n_n]
      rw [encRight_succ (a + 1) b Rp, encRight_succ a b Rp, encRight_cons_simp a b Rp,
          encLeft_mod1 d c L3, encLeft_cons_simp d 0 L3]
      execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | CR_n_n => exact mode_CR_closed L R
  | EL_00_0 => exact mode_EL_00_closed L R
  | BL_n_n => exact mode_BL_closed L R
  | EL_0_n => exact mode_EL_0_closed L R
  | AR_n_n => exact mode_AR_closed L R


-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.CR_n_n, [(0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0)], ?_, by decide,
    ⟨(1, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_CR_n_n]
  rw [encLeft_zero, encLeft_nil,
      encRight_zero_sep0 [(0, 0), (0, 0), (1, 0)],
      encRight_zero_sep0 [(0, 0), (1, 0)],
      encRight_zero_sep0 [(1, 0)],
      encRight_succ 0 0 [], encRight_zero_sep0 [], encRight_nil]
  execute 54

private theorem audit_encLeft_head (d b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((d, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | d, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod1, encLeft_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases L' with _ | ⟨⟨d', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encLeft_head d' b' L''] at h1; contradiction
  · rw [encLeft_succ, encLeft_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 :
      Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod4] at h
    rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
    · rw [hb2, encRight_zero_sep2] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
    · rw [hb3, encRight_zero_sep3] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | CR_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | EL_00_0 => exact ⟨E, .id [], .id [0, 0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | BL_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | EL_0_n => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ d b L, encLeft ((d, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * d + offsetL))) ∧
      (∀ a b R, encRight ((a, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * a + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, 4, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.CR_n_n, .EL_00_0, .BL_n_n, .EL_0_n, .AR_n_n], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Section 7B: Non-Halting Mode Closures, Turnarounds, `ValidStack504` & Halting Witnesses
-- ============================================================================

private theorem mode_EL_00_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL_00_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | d, c⟩, L3⟩
  · refine ⟨cfg_BL_n_n [] ((0, 0) :: (0, 0) :: R), ?_, ⟨.BL_n_n, [], (0, 0) :: (0, 0) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_BL_n_n]
    rw [encLeft_nil, encRight_zero_sep0, encRight_zero_sep0]
    execute 6
  · refine ⟨cfg_EL_0_n L3 ((0, 2) :: R), ?_, ⟨.EL_0_n, L3, (0, 2) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_EL_0_n]
    rw [encLeft_mod1 0 c L3, encLeft_zero, encRight_zero_sep2]
    execute 2
  · refine ⟨cfg_CR_n_n (bumpHead L3) ((0, 3) :: R), ?_, ⟨.CR_n_n, bumpHead L3, (0, 3) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_CR_n_n]
    rw [encLeft_mod1 1 c L3, encLeft_one, encRight_zero_sep3, ← encLeft_cons_one L3]
    execute 6
  · refine ⟨cfg_BL_n_n ((d, 0) :: L3) ((0, 3) :: R), ?_, ⟨.BL_n_n, (d, 0) :: L3, (0, 3) :: R, rfl⟩⟩
    dsimp only [cfg_EL_00_0, cfg_BL_n_n]
    rw [encLeft_mod1 (d + 2) c L3, encLeft_succ (d + 1) 0 L3, encLeft_succ d 0 L3,
        encLeft_cons_simp d 0 L3, encRight_zero_sep3]
    execute 5

private theorem mode_EL_0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL_0_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | d, c⟩, L3⟩
  · refine ⟨cfg_AR_n_n [(0, 0)] R, ?_, ⟨.AR_n_n, [(0, 0)], R, rfl⟩⟩
    dsimp only [cfg_EL_0_n, cfg_AR_n_n]
    rw [encLeft_nil, encLeft_zero, encLeft_nil]
    execute 3
  · refine ⟨cfg_EL_0_n L3 ((0, 0) :: R), ?_, ⟨.EL_0_n, L3, (0, 0) :: R, rfl⟩⟩
    dsimp only [cfg_EL_0_n]
    rw [encLeft_mod1 0 c L3, encLeft_zero, encRight_zero_sep0]
    execute 2
  · refine ⟨cfg_CR_n_n (bumpHead L3) ((0, 1) :: R), ?_, ⟨.CR_n_n, bumpHead L3, (0, 1) :: R, rfl⟩⟩
    dsimp only [cfg_EL_0_n, cfg_CR_n_n]
    rw [encLeft_mod1 1 c L3, encLeft_one, encRight_zero_sep1, ← encLeft_cons_one L3]
    execute 6
  · refine ⟨cfg_BL_n_n ((d, 0) :: L3) ((0, 1) :: R), ?_, ⟨.BL_n_n, (d, 0) :: L3, (0, 1) :: R, rfl⟩⟩
    dsimp only [cfg_EL_0_n, cfg_BL_n_n]
    rw [encLeft_mod1 (d + 2) c L3, encLeft_succ (d + 1) 0 L3, encLeft_succ d 0 L3,
        encLeft_cons_simp d 0 L3, encRight_zero_sep1]
    execute 5

private def SafeBL (L : List (ℕ × ℕ)) : Prop :=
  ∀ c L3, L ≠ (2, c) :: L3

private theorem mode_BL_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeBL L) :
    ∃ cfg', ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | _ | d, c⟩, L3⟩
  · refine ⟨cfg_CR_n_n [(0, 0)] R, ?_, ⟨.CR_n_n, [(0, 0)], R, rfl⟩⟩
    dsimp only [cfg_BL_n_n, cfg_CR_n_n]
    rw [encLeft_nil, encLeft_zero, encLeft_nil]
    execute 1
  · refine ⟨cfg_BL_n_n L3 ((0, 0) :: R), ?_, ⟨.BL_n_n, L3, (0, 0) :: R, rfl⟩⟩
    dsimp only [cfg_BL_n_n]
    rw [encLeft_mod1 0 c L3, encLeft_zero, encRight_zero_sep0]
    execute 2
  · refine ⟨cfg_EL_00_0 L3 R, ?_, ⟨.EL_00_0, L3, R, rfl⟩⟩
    dsimp only [cfg_BL_n_n, cfg_EL_00_0]
    rw [encLeft_mod1 1 c L3, encLeft_one]
    execute 2
  · exact False.elim (hsafe c L3 rfl)
  · refine ⟨cfg_AR_n_n ((1, 0) :: (d, 0) :: L3) R, ?_, ⟨.AR_n_n, (1, 0) :: (d, 0) :: L3, R, rfl⟩⟩
    dsimp only [cfg_BL_n_n, cfg_AR_n_n]
    rw [encLeft_mod1 (d + 3) c L3, encLeft_succ (d + 2) 0 L3, encLeft_succ (d + 1) 0 L3,
        encLeft_succ d 0 L3, encLeft_cons_simp d 0 L3, encLeft_one, encLeft_cons_simp d 0 L3]
    execute 5

private def SafeCR (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ ∃ b Rp, R = (0, b) :: Rp

private theorem mode_CR_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeCR R) :
    ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases hsafe with rfl | ⟨b, Rp, rfl⟩
  · refine ⟨cfg_AR_n_n (bumpHead L) [], ?_, ⟨.AR_n_n, bumpHead L, [], rfl⟩⟩
    dsimp only [cfg_CR_n_n, cfg_AR_n_n]
    rw [encRight_nil, ← encLeft_cons_one L]
    execute 1
  · rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · refine ⟨cfg_AR_n_n (bumpHead (bumpHead L)) Rp, ?_, ⟨.AR_n_n, bumpHead (bumpHead L), Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_AR_n_n]
      rw [encRight_mod4 0 b Rp, hb0, encRight_zero_sep0, ← encLeft_cons_one (bumpHead L),
        ← encLeft_cons_one L]
      execute 2
    · refine
        ⟨cfg_BL_n_n (bumpHead (bumpHead L)) (bumpHead Rp), ?_,
          ⟨.BL_n_n, bumpHead (bumpHead L), bumpHead Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_BL_n_n]
      rw [encRight_mod4 0 b Rp, hb1, encRight_zero_sep1, ← encRight_cons_one Rp,
        ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
      execute 3
    · refine
        ⟨cfg_BL_n_n (bumpHead (bumpHead L)) ((0, 0) :: Rp), ?_,
          ⟨.BL_n_n, bumpHead (bumpHead L), (0, 0) :: Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_BL_n_n]
      rw [encRight_mod4 0 b Rp, hb2, encRight_zero_sep2, encRight_zero_sep0,
        ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
      execute 3
    · refine
        ⟨cfg_BL_n_n (bumpHead (bumpHead L)) ((0, 1) :: Rp), ?_,
          ⟨.BL_n_n, bumpHead (bumpHead L), (0, 1) :: Rp, rfl⟩⟩
      dsimp only [cfg_CR_n_n, cfg_BL_n_n]
      rw [encRight_mod4 0 b Rp, hb3, encRight_zero_sep3, encRight_zero_sep1,
        ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
      execute 3

private theorem turnaround_CR_nil_R (L : List (ℕ × ℕ)) :
    (cfg_CR_n_n L []) [target_tm]⊢⁺ cfg_AR_n_n (bumpHead L) [] := by
  dsimp only [cfg_CR_n_n, cfg_AR_n_n]
  rw [encRight_nil, ← encLeft_cons_one L]
  execute 1

private theorem turnaround_BL_nil_L (R : List (ℕ × ℕ)) :
    (cfg_BL_n_n [] R) [target_tm]⊢⁺ cfg_CR_n_n [(0, 0)] R := by
  dsimp only [cfg_BL_n_n, cfg_CR_n_n]
  rw [encLeft_nil, encLeft_zero, encLeft_nil]
  execute 1

private theorem turnaround_AR_nil_R (L : List (ℕ × ℕ)) :
    (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_BL_n_n L [(0, 0)] := by
  dsimp only [cfg_AR_n_n, cfg_BL_n_n]
  rw [encRight_nil, encRight_zero_sep0, encRight_nil]
  execute 1

private theorem mode_CR_ge1_halt (L : List (ℕ × ℕ)) (a b : ℕ) (Rp : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CR_n_n L ((a + 1, b) :: Rp)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨some D, ⟨1, (1 : Fin 2) >> encLeft L,
        (([1] : List (Fin 2)) ^ a) +> ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight Rp)⟩⟩,
          ?_, rfl⟩
  dsimp only [cfg_CR_n_n]
  rw [encRight_succ a b Rp, encRight_cons_simp a b Rp]
  execute 1

private theorem mode_AR_ge2_cons_halt (d c a b : ℕ) (L3 Rp : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n ((d, c) :: L3) ((a + 2, b) :: Rp)) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine
    ⟨⟨some D,
      ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((encLeft L3 <+
        (([0] : List (Fin 2)) ^ 1)) <+ (([1] : List (Fin 2)) ^ d)),
        (([1] : List (Fin 2)) ^ a) +> ((([0] : List (Fin 2)) ^ (1 + b % 4)) +> encRight Rp)⟩⟩,
          ?_, rfl⟩
  dsimp only [cfg_AR_n_n]
  rw [encRight_succ (a + 1) b Rp, encRight_succ a b Rp, encRight_cons_simp a b Rp,
      encLeft_mod1 d c L3, encLeft_cons_simp d 0 L3]
  execute 4

private theorem preimage_BL_nil_ge1_halt (a b : ℕ) (Rp : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BL_n_n [] ((a + 1, b) :: Rp)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 := turnaround_BL_nil_L ((a + 1, b) :: Rp)
  obtain ⟨cfg', h2, hhalt⟩ := mode_CR_ge1_halt [(0, 0)] a b Rp
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

private def normStackL1 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (d, _) :: xs => (d, 0) :: normStackL1 xs

private def normStackR4 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: xs => (a, b % 4) :: normStackR4 xs

private theorem encLeft_normStackL1 (L : List (ℕ × ℕ)) :
    encLeft (normStackL1 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons hd L' ih =>
    rcases hd with ⟨d, b⟩
    simp only [normStackL1, encLeft_cons, Nat.mod_one, ih]

private theorem encRight_normStackR4 (R : List (ℕ × ℕ)) :
    encRight (normStackR4 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons hd R' ih =>
    rcases hd with ⟨a, b⟩
    simp only [normStackR4, encRight_cons, Nat.mod_mod, ih]

private theorem normStackL1_valid (L : List (ℕ × ℕ)) :
    ∀ p ∈ normStackL1 L, p.2 = 0 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons hd L' ih =>
    rcases hd with ⟨d, b⟩
    intro p hp
    simp only [normStackL1, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rfl
    · exact ih p hp'

private theorem normStackR4_valid (R : List (ℕ × ℕ)) :
    ∀ p ∈ normStackR4 R, p.2 < 4 := by
  induction R with
  | nil => intro p hp; cases hp
  | cons hd R' ih =>
    rcases hd with ⟨a, b⟩
    intro p hp
    simp only [normStackR4, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact Nat.mod_lt b (by decide)
    · exact ih p hp'

private def ValidStack504 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ (m : StackMode) (L R : List (ℕ × ℕ)),
    cfg = evalStackCfg m L R ∧
    (∀ p ∈ L, p.2 = 0) ∧ (∀ p ∈ R, p.2 < 4)

private theorem validStack504_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack504 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack504 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack504 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStackL1 L, normStackR4 R, ?_, normStackL1_valid L, normStackR4_valid R⟩
    cases m <;> dsimp only [evalStackCfg, cfg_CR_n_n, cfg_EL_00_0, cfg_BL_n_n, cfg_EL_0_n,
      cfg_AR_n_n] <;>
      rw [encLeft_normStackL1, encRight_normStackR4]
  · exact validStack504_subset cfg

private theorem init_reaches_validStack504 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack504 cfg₀ := by
  obtain ⟨m₀, L₀, R₀, hreach, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m₀ L₀ R₀, hreach, (isInStackSystem_iff_validStack504 _).mp ⟨m₀, L₀, R₀, rfl⟩⟩

private theorem validStack504_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack504 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack504 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hplus, hsys | hhalt⟩ := stack_system_closed cfg (validStack504_subset cfg h)
  · exact ⟨cfg', hplus, Or.inl ((isInStackSystem_iff_validStack504 cfg').mp hsys)⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩

private theorem counterexample_validStack504_CR_halts :
    ValidStack504 (cfg_CR_n_n [] [(1, 0)]) ∧
    ∃ cfg', ((cfg_CR_n_n [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.CR_n_n, [], [(1, 0)], rfl, by decide, by decide⟩, ?_⟩
  exact mode_CR_ge1_halt [] 0 0 []

private theorem counterexample_validStack504_AR_halts :
    ValidStack504 (cfg_AR_n_n [(0, 0)] [(2, 0)]) ∧
    ∃ cfg', ((cfg_AR_n_n [(0, 0)] [(2, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.AR_n_n, [(0, 0)], [(2, 0)], rfl, by decide, by decide⟩, ?_⟩
  exact mode_AR_ge2_cons_halt 0 0 0 0 [] []

private theorem counterexample_validStack504_BL_nil_halts :
    ValidStack504 (cfg_BL_n_n [] [(1, 0)]) ∧
    ∃ cfg', ((cfg_BL_n_n [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.BL_n_n, [], [(1, 0)], rfl, by decide, by decide⟩, ?_⟩
  exact preimage_BL_nil_ge1_halt 0 0 []

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inl ⟨.EL_0_n, .EL_0_n, (0, 0), id, (fun R => (0, 0) :: R), by intro s; simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, cfg_EL_0_n, id_eq]
  rw [encLeft_mod1 0 0 (z :: L), encLeft_zero, encRight_zero_sep0]
  execute 2
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE
