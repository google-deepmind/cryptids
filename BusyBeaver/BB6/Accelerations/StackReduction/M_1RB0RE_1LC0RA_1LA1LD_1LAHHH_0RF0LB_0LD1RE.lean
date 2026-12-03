/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`

Formal `HasStackReduction` proof for `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`,
an asymmetric `(4, 1)`-separator pair-stack (`dSym = 1, sSym = 0`), mirrored E1 sibling
of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` and
`1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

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
-- Digit-Stack Encodings (`dSym = 1, sSym = 0, maxSepL = 4, maxSepR = 1`)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl


private theorem encLeft_mod4 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 4) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep3 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      3) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (1 : Fin 2) >> ((encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, 0) :: R) := by
  simp only [encRight_cons, Nat.mod_one]

private theorem encRight_zero (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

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

private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ d b R').symm

private def encTok : List ℕ → List (ℕ × ℕ) → ListBlank (Fin 2)
  | [], R => encRight R
  | k :: K, R => (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encTok K R)

@[simp] private theorem encTok_nil (R : List (ℕ × ℕ)) : encTok [] R = encRight R := rfl
@[simp] private theorem encTok_zero (K : List ℕ) (R : List (ℕ × ℕ)) :
    encTok (0 :: K) R = (0 : Fin 2) >> encTok K R := rfl

private theorem encTok_succ (k : ℕ) (K : List ℕ) (R : List (ℕ × ℕ)) :
    encTok ((k + 1) :: K) R = (1 : Fin 2) >> encTok (k :: K) R := by
  simp only [encTok]
  rw [Nat.add_comm k 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encTok_one (K : List ℕ) (R : List (ℕ × ℕ)) :
    encTok (1 :: K) R = (1 : Fin 2) >> (0 : Fin 2) >> encTok K R := rfl

private theorem encTok_two (K : List ℕ) (R : List (ℕ × ℕ)) :
    encTok (2 :: K) R = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok K R := rfl

private theorem encTok_three (K : List ℕ) (R : List (ℕ × ℕ)) :
    encTok (3 :: K) R = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok K R :=
      rfl

private theorem encTok_four (K : List ℕ) (R : List (ℕ × ℕ)) :
    encTok (4 :: K) R = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
      encTok K R := rfl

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
-- Canonical Stack Modes (`CL_n_n, ER_00_0, BR_n_n, ER_n_0, AL_n_n`)
-- ============================================================================

private def cfg_CL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_ER_00_0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R⟩⟩

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_ER_n_0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_AL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private inductive StackMode
  | CL_n_n
  | ER_00_0
  | BR_n_n
  | ER_n_0
  | AL_n_n
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CL_n_n, L, R => cfg_CL_n_n L R
  | .ER_00_0, L, R => cfg_ER_00_0 L R
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .ER_n_0, L, R => cfg_ER_n_0 L R
  | .AL_n_n, L, R => cfg_AL_n_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

-- ============================================================================
-- Inner Token Modes (`TokMode`) and 5-Tuple Ranking Function (`R1..R5`)
-- ============================================================================

private inductive TokMode
  | AL
  | ER
  | ER0_2
  | ER0_0
  | BR0
  deriving DecidableEq

private def tok_cfg : TokMode → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AL, [], R, L => (encLeft L) <{{A}} (encRight R)
  | .AL, k :: K1, R, L => (encLeft L) <{{A}} (encTok ((k + 1) :: K1) R)
  | .ER, P, R, L => ⟨some E, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encTok P R⟩⟩
  | .ER0_2, P, R, L => ⟨some E, ⟨0, encLeft ((0, 2) :: L), encTok P R⟩⟩
  | .ER0_0, P, R, L => ⟨some E, ⟨0, encLeft ((0, 0) :: L), encTok P R⟩⟩
  | .BR0, P, R, L => (encLeft ((0, 0) :: L)) {{B}}> (encTok P R)

private def ValidTok : TokMode → List ℕ → Prop
  | .AL, P => ∃ kp K1, P = (kp + 1) :: K1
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

private def wL1 (a b : ℕ) : ℕ :=
  if a = 0 then
    if b % 4 = 1 ∨ b % 4 = 3 then 100 else 0
  else if a = 1 then
    if b % 4 = 0 ∨ b % 4 = 2 then 100
    else if b % 4 = 1 then 200
    else 110
  else 0

private def sumL1 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: L => wL1 a b + sumL1 L

@[simp] private theorem sumL1_nil : sumL1 [] = 0 := rfl
@[simp] private theorem sumL1_cons (a b : ℕ) (L : List (ℕ × ℕ)) : sumL1 ((a,
  b) :: L) = wL1 a b + sumL1 L := rfl

private def mode1 : TokMode → ℕ
  | .BR0 => 1
  | _ => 0

private def R1 (m : TokMode) (P : List ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  sumP1 P + sumL1 L + mode1 m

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
  inv30 P + (if m = .BR0 then count0 P else 0)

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

private def wL3 (a b : ℕ) : ℕ :=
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

private def sumL3 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: L => wL3 a b + sumL3 L

@[simp] private theorem sumL3_nil : sumL3 [] = 0 := rfl
@[simp] private theorem sumL3_cons (a b : ℕ) (L : List (ℕ × ℕ)) : sumL3 ((a,
  b) :: L) = wL3 a b + sumL3 L := rfl

private def phi_m : TokMode → ℕ
  | .AL => 1
  | .ER => 0
  | .ER0_2 => 2
  | .ER0_0 => 3
  | .BR0 => 1

private def R3 (m : TokMode) (P : List ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  sumP3 P + sumL3 L + phi_m m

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
  | (a, b) :: L => (if a = 0 ∧ b % 4 = 2 then 1 else 0) + count02 L

@[simp] private theorem count02_nil : count02 [] = 0 := rfl
@[simp] private theorem count02_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    count02 ((a, b) :: L) = (if a = 0 ∧ b % 4 = 2 then 1 else 0) + count02 L := rfl

private def inv02_10 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: L => (if (a = 0 ∨ a = 1) ∧ b % 4 = 0 then count02 L else 0) + inv02_10 L

@[simp] private theorem inv02_10_nil : inv02_10 [] = 0 := rfl
@[simp] private theorem inv02_10_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    inv02_10 ((a, b) :: L) = (if (a = 0 ∨ a = 1) ∧
      b % 4 = 0 then count02 L else 0) + inv02_10 L := rfl

private def b_m : TokMode → ℕ
  | .ER => 1
  | .ER0_2 => 1
  | _ => 0

private def d_m : TokMode → ℕ
  | .AL => 4
  | .ER0_2 => 4
  | .ER0_0 => 8
  | _ => 0

private def e_m : TokMode → ℕ
  | .AL => 2
  | .ER => 5
  | .ER0_2 => 8
  | .ER0_0 => 3
  | .BR0 => 0

private def R4 (m : TokMode) (P : List ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  4 * inv02_10 L + 4 * count12 P * (count02 L + b_m m) + d_m m * count02 L + e_m m

private def R5 (m : TokMode) (P : List ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  if m = .AL then L.length else P.length

private theorem wP1_pos_diff_2 (kp : ℕ) : wP1 (kp + 1) < wP1 (kp + 1 + 1 + 1) := by
  rcases kp with _ | _ | kp' <;> (simp [wP1]; try omega)

private theorem wP1_pos_diff_3 (kp : ℕ) : wP1 kp ≤ wP1 (kp + 1 + 1 + 1) := by
  rcases kp with _ | _ | _ | kp' <;> (simp [wP1]; try omega)

private theorem wP1_pos_diff_5 (kp : ℕ) : wP1 kp + 100 < wP1 (kp + 1 + 1 + 1 + 1 + 1) := by
  rcases kp with _ | _ | _ | kp' <;> (simp [wP1]; try omega)

private theorem wP1_br0_0_2 (k2p : ℕ) : wP1 (k2p + 4) < wP1 (k2p + 1 + 1) + 101 := by
  rcases k2p with _ | k2p' <;> (simp [wP1]; try omega)

private theorem bumpHead_weights (L : List (ℕ × ℕ)) :
    (sumL1 (bumpHead L) ≤ sumL1 L + 10 ∧ sumL3 (bumpHead L) ≤ sumL3 L + 2) ∨
    (sumL1 (bumpHead L) = sumL1 L + 100 ∧ sumL3 (bumpHead L) ≤ sumL3 L + 19) ∨
    (∃ b L', L = (0, b) :: L' ∧ b % 4 = 0 ∧
      sumL1 (bumpHead L) = sumL1 L + 100 ∧ sumL3 (bumpHead L) = sumL3 L + 28) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · left; simp [bumpHead, sumL1, sumL3, wL1, wL3]
  · rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · right; right; refine
        ⟨b, L', rfl, hb0, ?_, ?_⟩ <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb0] <;> omega
    · right; left; constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb1] <;> omega
    · right; left; constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb2] <;> omega
    · left; constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb3] <;> omega
  · left
    rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb0] <;> omega
    · constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb1] <;> omega
    · constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb2] <;> omega
    · (constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3, hb3]); omega
  · left; constructor <;> simp [bumpHead, sumL1, sumL3, wL1, wL3]

private theorem bumpHead_sumL1_le (L : List (ℕ × ℕ)) : sumL1 (bumpHead L) ≤ sumL1 L + 100 := by
  rcases bumpHead_weights L with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, h1, _⟩ <;> omega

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

private theorem step_AL_nil_1 (K1 : List ℕ) (R : List (ℕ × ℕ)) :
    (tok_cfg .AL (1 :: K1) R []) [target_tm]⊢⁺ tok_cfg .ER K1 R [(0, 0)] := by
  dsimp only [tok_cfg]
  rw [encLeft_nil, encTok_two, encLeft_zero_sep0, encLeft_nil]
  execute 3

private theorem step_AL_nil_2 (K1 : List ℕ) (R : List (ℕ × ℕ)) :
    (tok_cfg .AL (2 :: K1) R []) [target_tm]⊢⁺ tok_cfg .BR0 K1 R [(0, 0), (0, 0), (0, 0)] := by
  dsimp only [tok_cfg]
  rw [encLeft_nil, encTok_three, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_zero_sep0,
    encLeft_zero_sep0, encLeft_nil]
  execute 31

private theorem step_AL_nil_ge3 (kpp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) :
    (tok_cfg .AL ((kpp + 3) :: K1) R []) [target_tm]⊢⁺ tok_cfg .ER (1 :: (kpp + 1) :: K1) R [(0,
      0)] := by
  dsimp only [tok_cfg]
  rw [encLeft_nil, encTok_succ (kpp + 3), encTok_succ (kpp + 2), encTok_succ (kpp + 1),
      encTok_one, encLeft_zero_sep0, encLeft_nil]
  execute 13

private theorem step_AL_0_0 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 0) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((0,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (1 :: (kp + 1) :: K1) R Lp := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 0 b Lp, hb, encLeft_zero_sep0, encTok_succ (kp + 1), encTok_two]
  execute 4

private theorem step_AL_0_1 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 1) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((0,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .ER ((kp + 1) :: K1) R (bumpHead Lp) := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 0 b Lp, hb, encLeft_zero_sep1, encTok_succ (kp + 1), ← encLeft_cons_one Lp]
  execute 7

private theorem step_AL_0_2 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 2) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((0,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .ER ((kp + 1) :: K1) R ((0, 0) :: Lp) := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 0 b Lp, hb, encLeft_zero_sep2, encTok_succ (kp + 1), encLeft_zero_sep0]
  execute 7

private theorem step_AL_0_3 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 3) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((0,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .ER ((kp + 1) :: K1) R ((0, 1) :: Lp) := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 0 b Lp, hb, encLeft_zero_sep3, encTok_succ (kp + 1), encLeft_zero_sep1]
  execute 7

private theorem step_AL_1_0 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 0) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((1,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (2 :: (kp + 1) :: K1) R Lp := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 1 b Lp, hb, encLeft_succ, encLeft_zero_sep0, encTok_succ (kp + 1), encTok_three]
  execute 5

private theorem step_AL_1_1 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 1) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((1,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (1 :: 0 :: (kp + 1) :: K1) R (bumpHead Lp) := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 1 b Lp, hb, encLeft_succ, encLeft_zero_sep1, encTok_succ (kp + 1), encTok_two,
    encTok_zero, ← encLeft_cons_one Lp]
  execute 11

private theorem step_AL_1_2 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 2) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((1,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (1 :: 1 :: 0 :: (kp + 1) :: K1) R Lp := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 1 b Lp, hb, encLeft_succ, encLeft_zero_sep2, encTok_succ (kp + 1), encTok_two,
    encTok_one, encTok_zero]
  execute 15

private theorem step_AL_1_3 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ))
  (hb : b % 4 = 3) :
    (tok_cfg .AL ((kp + 1) :: K1) R ((1,
      b) :: Lp)) [target_tm]⊢⁺ tok_cfg .BR0 ((kp + 1) :: K1) R ((0, 0) :: (0,
        0) :: bumpHead Lp) := by
  dsimp only [tok_cfg]
  rw [encLeft_mod4 1 b Lp, hb, encLeft_succ, encLeft_zero_sep3, encTok_succ (kp + 1),
      encLeft_zero_sep0, encLeft_zero_sep0, encLeft_zero_sep0, ← encLeft_cons_one Lp]
  execute 36

private theorem step_AL_ge2 (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (a b : ℕ) (Lp : List (ℕ × ℕ))
  :
    ReachesStackOrHalt (tok_cfg .AL ((kp + 1) :: K1) R ((a + 2, b) :: Lp)) := by
  refine reaches_of_stepPlus_halt (cfg' :=
    ⟨some D,
      ⟨1, ((encLeft Lp <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ a)),
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok ((kp + 1) :: K1) R⟩⟩) ?_ rfl
  dsimp only [tok_cfg]
  rw [encLeft_succ (a + 1) b Lp, encLeft_succ a b Lp, encLeft_cons_simp a b Lp,
    encTok_succ (kp + 1)]
  execute 4

private theorem step_ER_0 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER (0 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encLeft_zero_sep0, encLeft_zero_sep0]
  execute 6

private theorem step_ER_1 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_2 K1 R L := by
  dsimp only [tok_cfg]
  rw [encTok_one, encLeft_zero_sep2]
  execute 2

private theorem step_ER_2 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_2 K1 R (bumpHead L) := by
  dsimp only [tok_cfg]
  rw [encTok_two, encLeft_zero_sep2, ← encLeft_cons_one L]
  execute 23

private theorem step_ER_3 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER (3 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 3) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_three, encLeft_zero_sep0, encLeft_zero_sep3]
  execute 7

private theorem step_ER_4 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER (4 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 3) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_four, encLeft_zero_sep3]
  execute 7

private theorem step_ER_ge5 (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER ((kp + 5) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: kp :: K1) R ((0,
      3) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 4), encTok_succ (kp + 3), encTok_succ (kp + 2), encTok_succ (kp + 1),
    encTok_succ kp,
      encTok_two, encLeft_zero_sep3]
  execute 10

private theorem step_ER0_2_0 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_2 (0 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 0) :: (0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encLeft_zero_sep2, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_zero_sep0]
  execute 16

private theorem step_ER0_2_1 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_2 (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_0 K1 R ((0, 2) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_one, encLeft_zero_sep0]
  execute 2

private theorem step_ER0_2_2 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_2 (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: 1 :: 0 :: 1 :: K1) R L := by
  dsimp only [tok_cfg]
  rw [encTok_two, encLeft_zero_sep2, encTok_two, encTok_one, encTok_zero, encTok_one]
  execute 29

private theorem step_ER0_2_3 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_2 (3 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 1) :: (0, 2) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_three, encLeft_zero_sep0, encLeft_zero_sep1]
  execute 7

private theorem step_ER0_2_4 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_2 (4 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 1) :: (0, 2) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_four, encLeft_zero_sep1]
  execute 7

private theorem step_ER0_2_ge5 (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_2 ((kp + 5) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: kp :: K1) R ((0, 1) :: (0,
      2) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 4), encTok_succ (kp + 3), encTok_succ (kp + 2), encTok_succ (kp + 1),
    encTok_succ kp,
      encTok_two, encLeft_zero_sep1]
  execute 10

private theorem step_ER0_0_0 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_0 (0 :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: 0 :: K1) R L := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encLeft_zero_sep0, encTok_two, encTok_zero]
  execute 7

private theorem step_ER0_0_1 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_0 (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_0 K1 R ((0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_one, encLeft_zero_sep0]
  execute 2

private theorem step_ER0_0_2 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_0 (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (2 :: 1 :: K1) R L := by
  dsimp only [tok_cfg]
  rw [encTok_two, encLeft_zero_sep0, encTok_three, encTok_one]
  execute 19

private theorem step_ER0_0_3 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_0 (3 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 1) :: (0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_three, encLeft_zero_sep0 ((0, 1) :: (0, 0) :: L), encLeft_zero_sep1]
  execute 7

private theorem step_ER0_0_4 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_0 (4 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 1) :: (0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_four, encLeft_zero_sep1]
  execute 7

private theorem step_ER0_0_ge5 (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .ER0_0 ((kp + 5) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: kp :: K1) R ((0, 1) :: (0,
      0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 4), encTok_succ (kp + 3), encTok_succ (kp + 2), encTok_succ (kp + 1),
    encTok_succ kp,
      encTok_two, encLeft_zero_sep1]
  execute 10

private theorem step_BR0_single_0 (R L : List (ℕ × ℕ)) :
    (tok_cfg .BR0 [0] R L) [target_tm]⊢⁺ cfg_CL_n_n ((0, 0) :: L) (bumpHead R) := by
  dsimp only [tok_cfg, cfg_CL_n_n]
  rw [encTok_zero, encTok_nil, ← encRight_cons_one R]
  execute 1

private theorem step_BR0_0_k2 (k2 : ℕ) (K2 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .BR0 (0 :: k2 :: K2) R L) [target_tm]⊢⁺ tok_cfg .AL ((k2 + 2) :: K2) R L := by
  dsimp only [tok_cfg]
  rw [encTok_zero, encLeft_zero_sep0, encTok_succ (k2 + 2), encTok_succ (k2 + 1), encTok_succ k2]
  execute 3

private theorem step_BR0_1 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .BR0 (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_one, encLeft_zero_sep0]
  execute 2

private theorem step_BR0_2 (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .BR0 (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 0) :: L) := by
  dsimp only [tok_cfg]
  rw [encTok_two]
  execute 2

private theorem step_BR0_ge3 (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) :
    (tok_cfg .BR0 ((kp + 3) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: 1 :: kp :: K1) R L := by
  dsimp only [tok_cfg]
  rw [encTok_succ (kp + 2), encTok_succ (kp + 1), encTok_succ kp, encLeft_zero_sep0, encTok_two,
    encTok_one]
  execute 9

-- ============================================================================
-- Lexicographic Termination Proof for `tok_cfg`
-- ============================================================================

private theorem tok_closes_aux :
    ∀ r1 r2 r3 r4 r5 m P R L,
      ValidTok m P →
      R1 m P L = r1 → R2 m P L = r2 → R3 m P L = r3 → R4 m P L = r4 → R5 m P L = r5 →
      ReachesStackOrHalt (tok_cfg m P R L) := by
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
  intro r5 ih5 m P R L hval hr1 hr2 hr3 hr4 hr5
  subst hr1; subst hr2; subst hr3; subst hr4; subst hr5
  cases m with
  | AL =>
    rcases hval with ⟨kp, K1, rfl⟩
    rcases L with _ | ⟨⟨_ | _ | a, b⟩, Lp⟩
    · -- L = []
      rcases kp with _ | _ | kpp
      · -- kp = 0 (P = 1 :: K1)
        refine reaches_stepPlus (step_AL_nil_1 K1 R) ?_
        refine ih3 (R3 .ER K1 [(0, 0)]) ?_ _ _ .ER K1 R [(0, 0)] trivial ?_ ?_ rfl rfl rfl
        · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
        · simp [R1, sumP1, wP1, sumL1, wL1, mode1]
        · simp [R2, inv30_one]
      · -- kp = 1 (P = 2 :: K1)
        refine reaches_stepPlus (step_AL_nil_2 K1 R) ?_
        refine ih1 (R1 .BR0 K1 [(0, 0), (0, 0), (0, 0)]) ?_ _ _ _ _ .BR0 K1 R [(0, 0), (0, 0),
          (0, 0)] trivial rfl rfl rfl rfl rfl
        simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
      · -- kp = kpp + 2 (P = (kpp + 3) :: K1)
        refine reaches_stepPlus (step_AL_nil_ge3 kpp K1 R) ?_
        refine ih1 (R1 .ER (1 :: (kpp + 1) :: K1) [(0,
          0)]) ?_ _ _ _ _ .ER (1 :: (kpp + 1) :: K1) R [(0, 0)] trivial rfl rfl rfl rfl rfl
        have hw := wP1_pos_diff_2 kpp
        simp [R1, sumP1, sumL1, wL1, mode1]; omega
    · -- L = (0, b) :: Lp
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · -- b % 4 = 0
        refine reaches_stepPlus (step_AL_0_0 kp K1 R b Lp hb0) ?_
        refine ih5 (R5 .AL (1 :: (kp + 1) :: K1) Lp) ?_ .AL (1 :: (kp + 1) :: K1) R Lp
          ⟨0, (kp + 1) :: K1, rfl⟩ ?_ ?_ ?_ ?_ rfl
        · simp [R5]
        · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb0]
        · simp [R2, inv30_one]
        · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb0]; omega
        · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, hb0, Nat.add_mul,
            Nat.mul_add]; omega
      · -- b % 4 = 1
        refine reaches_stepPlus (step_AL_0_1 kp K1 R b Lp hb1) ?_
        rcases bumpHead_weights Lp with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨b', L'', _, hb', h1, h3⟩
        · refine ih1 (R1 .ER ((kp + 1) :: K1) (bumpHead Lp)) ?_ _ _ _ _ .ER ((kp + 1) :: K1) R
            (bumpHead Lp) trivial rfl rfl rfl rfl rfl
          simp [R1, sumP1, sumL1, wL1, mode1, hb1]; omega
        · refine ih3 (R3 .ER ((kp + 1) :: K1) (bumpHead Lp)) ?_ _ _ .ER ((kp + 1) :: K1) R
            (bumpHead Lp) trivial ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, sumL3, wL3, phi_m, hb1]; omega
          · simp [R1, sumP1, sumL1, wL1, mode1, hb1]; omega
          · simp [R2]
        · refine ih3 (R3 .ER ((kp + 1) :: K1) (bumpHead Lp)) ?_ _ _ .ER ((kp + 1) :: K1) R
            (bumpHead Lp) trivial ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, sumL3, wL3, phi_m, hb1]; omega
          · simp [R1, sumP1, sumL1, wL1, mode1, hb1]; omega
          · simp [R2]
      · -- b % 4 = 2
        refine reaches_stepPlus (step_AL_0_2 kp K1 R b Lp hb2) ?_
        refine ih4 (R4 .ER ((kp + 1) :: K1) ((0, 0) :: Lp)) ?_ _ .ER ((kp + 1) :: K1) R ((0,
          0) :: Lp) trivial ?_ ?_ ?_ rfl rfl
        · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, hb2, Nat.add_mul,
            Nat.mul_add]; omega
        · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb2]
        · simp [R2]
        · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb2]; omega
      · -- b % 4 = 3
        refine reaches_stepPlus (step_AL_0_3 kp K1 R b Lp hb3) ?_
        refine ih3 (R3 .ER ((kp + 1) :: K1) ((0, 1) :: Lp)) ?_ _ _ .ER ((kp + 1) :: K1) R ((0,
          1) :: Lp) trivial ?_ ?_ rfl rfl rfl
        · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb3]
        · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb3]
        · simp [R2]
    · -- L = (1, b) :: Lp
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · -- b % 4 = 0
        refine reaches_stepPlus (step_AL_1_0 kp K1 R b Lp hb0) ?_
        refine ih5 (R5 .AL (2 :: (kp + 1) :: K1) Lp) ?_ .AL (2 :: (kp + 1) :: K1) R Lp
          ⟨1, (kp + 1) :: K1, rfl⟩ ?_ ?_ ?_ ?_ rfl
        · simp [R5]
        · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb0]; omega
        · simp [R2, inv30_two]
        · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb0]; omega
        · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, hb0, Nat.add_mul,
            Nat.mul_add]; omega
      · -- b % 4 = 1
        refine reaches_stepPlus (step_AL_1_1 kp K1 R b Lp hb1) ?_
        rcases bumpHead_weights Lp with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨b', L'', _, hb', h1, h3⟩
        · refine ih1 (R1 .AL (1 :: 0 :: (kp + 1) :: K1) (bumpHead Lp)) ?_ _ _ _ _ .AL (1 :: 0 ::
            (kp + 1) :: K1) R (bumpHead Lp) ⟨0, 0 :: (kp + 1) :: K1, rfl⟩ rfl rfl rfl rfl rfl
          simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb1]; omega
        · refine ih3 (R3 .AL (1 :: 0 :: (kp + 1) :: K1) (bumpHead Lp)) ?_ _ _ .AL (1 :: 0 :: (kp +
            1) :: K1) R (bumpHead Lp) ⟨0, 0 :: (kp + 1) :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb1]; omega
          · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb1]; omega
          · simp [R2, inv30_one, inv30_zero]
        · refine ih3 (R3 .AL (1 :: 0 :: (kp + 1) :: K1) (bumpHead Lp)) ?_ _ _ .AL (1 :: 0 :: (kp +
            1) :: K1) R (bumpHead Lp) ⟨0, 0 :: (kp + 1) :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
          · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb1]; omega
          · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb1]; omega
          · simp [R2, inv30_one, inv30_zero]
      · -- b % 4 = 2
        refine reaches_stepPlus (step_AL_1_2 kp K1 R b Lp hb2) ?_
        refine ih3 (R3 .AL (1 :: 1 :: 0 :: (kp + 1) :: K1) Lp) ?_ _ _ .AL (1 :: 1 :: 0 :: (kp + 1)
          :: K1) R Lp ⟨0, 1 :: 0 :: (kp + 1) :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
        · simp [R3, sumP3, wP3, sumL3, wL3, phi_m, hb2]; omega
        · simp [R1, sumP1, wP1, sumL1, wL1, mode1, hb2]; omega
        · simp [R2, inv30_one, inv30_zero]
      · -- b % 4 = 3
        refine reaches_stepPlus (step_AL_1_3 kp K1 R b Lp hb3) ?_
        refine ih1 (R1 .BR0 ((kp + 1) :: K1) ((0, 0) :: (0,
          0) :: bumpHead Lp)) ?_ _ _ _ _ .BR0 ((kp + 1) :: K1) R ((0, 0) :: (0,
            0) :: bumpHead Lp) trivial rfl rfl rfl rfl rfl
        have h1 := bumpHead_sumL1_le Lp
        simp [R1, sumP1, sumL1, wL1, mode1, hb3]; omega
    · -- L = (a + 2, b) :: Lp
      exact step_AL_ge2 kp K1 R a b Lp
  | ER =>
    rcases P with _ | ⟨_ | _ | _ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.ER_00_0, L, R, rfl⟩
    · -- P = 0 :: K1
      refine reaches_stepPlus (step_ER_0 K1 R L) ?_
      refine ih1 (R1 .BR0 K1 ((0, 0) :: L)) ?_ _ _ _ _ .BR0 K1 R ((0,
        0) :: L) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_ER_1 K1 R L) ?_
      refine ih4 (R4 .ER0_2 K1 L) ?_ _ .ER0_2 K1 R L trivial ?_ ?_ ?_ rfl rfl
      · simp [R4, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul, Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_one]
      · simp [R3, sumP3, wP3, phi_m]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_ER_2 K1 R L) ?_
      rcases bumpHead_weights L with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨b, Lp, rfl, hb0, h1, h3⟩
      · refine ih1 (R1 .ER0_2 K1 (bumpHead L)) ?_ _ _ _ _ .ER0_2 K1 R (bumpHead L) trivial rfl rfl
          rfl rfl rfl
        simp [R1, sumP1, wP1, mode1]; omega
      · refine ih3 (R3 .ER0_2 K1 (bumpHead L)) ?_ _ _ .ER0_2 K1 R (bumpHead L) trivial ?_ ?_ rfl
          rfl rfl
        · simp [R3, sumP3, wP3, phi_m]; omega
        · simp [R1, sumP1, wP1, mode1]; omega
        · simp [R2, inv30_two]
      · refine ih4 (R4 .ER0_2 K1 (bumpHead ((0, b) :: Lp))) ?_ _ .ER0_2 K1 R (bumpHead ((0,
          b) :: Lp)) trivial ?_ ?_ ?_ rfl rfl
        · simp [bumpHead, R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m,
            hb0, Nat.add_mul, Nat.mul_add]; omega
        · simp [bumpHead, R1, sumP1, wP1, sumL1, wL1, mode1, hb0]; omega
        · simp [R2, inv30_two]
        · simp [bumpHead, R3, sumP3, wP3, sumL3, wL3, phi_m, hb0]; omega
    · -- P = 3 :: K1
      refine reaches_stepPlus (step_ER_3 K1 R L) ?_
      refine ih3 (R3 .BR0 K1 ((0, 3) :: L)) ?_ _ _ .BR0 K1 R ((0, 3) :: L) trivial ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
      · simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
      · simp [R2, inv30_three]; omega
    · -- P = 4 :: K1
      refine reaches_stepPlus (step_ER_4 K1 R L) ?_
      refine ih1 (R1 .ER K1 ((0, 3) :: L)) ?_ _ _ _ _ .ER K1 R ((0,
        3) :: L) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
    · -- P = (kp + 5) :: K1
      refine reaches_stepPlus (step_ER_ge5 kp K1 R L) ?_
      refine ih1 (R1 .AL (1 :: kp :: K1) ((0, 3) :: L)) ?_ _ _ _ _ .AL (1 :: kp :: K1) R ((0,
        3) :: L) ⟨0, kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_5 kp
      simp [R1, sumP1, sumL1, wL1, mode1]; omega
  | ER0_2 =>
    rcases P with _ | ⟨_ | _ | _ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.ER_n_0, (0, 2) :: L, R, rfl⟩
    · -- P = 0 :: K1
      refine reaches_stepPlus (step_ER0_2_0 K1 R L) ?_
      refine ih1 (R1 .BR0 K1 ((0, 0) :: (0, 0) :: L)) ?_ _ _ _ _ .BR0 K1 R ((0, 0) :: (0,
        0) :: L) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_ER0_2_1 K1 R L) ?_
      refine ih4 (R4 .ER0_0 K1 ((0, 2) :: L)) ?_ _ .ER0_0 K1 R ((0,
        2) :: L) trivial ?_ ?_ ?_ rfl rfl
      · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul,
          Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, sumL1, wL1, mode1]
      · simp [R2, inv30_one]
      · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_ER0_2_2 K1 R L) ?_
      refine ih3 (R3 .AL (1 :: 1 :: 0 :: 1 :: K1) L) ?_ _ _ .AL (1 :: 1 :: 0 :: 1 :: K1) R L
        ⟨0, 1 :: 0 :: 1 :: K1, rfl⟩ ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, phi_m]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_two, inv30_one, inv30_zero]
    · -- P = 3 :: K1
      refine reaches_stepPlus (step_ER0_2_3 K1 R L) ?_
      refine ih3 (R3 .BR0 K1 ((0, 1) :: (0, 2) :: L)) ?_ _ _ .BR0 K1 R ((0, 1) :: (0,
        2) :: L) trivial ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
      · simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
      · simp [R2, inv30_three]; omega
    · -- P = 4 :: K1
      refine reaches_stepPlus (step_ER0_2_4 K1 R L) ?_
      refine ih1 (R1 .ER K1 ((0, 1) :: (0, 2) :: L)) ?_ _ _ _ _ .ER K1 R ((0, 1) :: (0,
        2) :: L) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
    · -- P = (kp + 5) :: K1
      refine reaches_stepPlus (step_ER0_2_ge5 kp K1 R L) ?_
      refine ih1 (R1 .AL (1 :: kp :: K1) ((0, 1) :: (0,
        2) :: L)) ?_ _ _ _ _ .AL (1 :: kp :: K1) R ((0, 1) :: (0, 2) :: L)
          ⟨0, kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_5 kp
      simp [R1, sumP1, sumL1, wL1, mode1]; omega
  | ER0_0 =>
    rcases P with _ | ⟨_ | _ | _ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.ER_n_0, (0, 0) :: L, R, rfl⟩
    · -- P = 0 :: K1
      refine reaches_stepPlus (step_ER0_0_0 K1 R L) ?_
      refine ih4 (R4 .AL (1 :: 0 :: K1) L) ?_ _ .AL (1 :: 0 :: K1) R L
        ⟨0, 0 :: K1, rfl⟩ ?_ ?_ ?_ rfl rfl
      · simp [R4, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul, Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_one, inv30_zero]
      · simp [R3, sumP3, wP3, phi_m]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_ER0_0_1 K1 R L) ?_
      refine ih5 (R5 .ER0_0 K1 ((0, 0) :: L)) ?_ .ER0_0 K1 R ((0, 0) :: L) trivial ?_ ?_ ?_ ?_ rfl
      · simp [R5]
      · simp [R1, sumP1, wP1, sumL1, wL1, mode1]
      · simp [R2, inv30_one]
      · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
      · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul,
          Nat.mul_add]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_ER0_0_2 K1 R L) ?_
      refine ih4 (R4 .AL (2 :: 1 :: K1) L) ?_ _ .AL (2 :: 1 :: K1) R L
        ⟨1, 1 :: K1, rfl⟩ ?_ ?_ ?_ rfl rfl
      · simp [R4, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul, Nat.mul_add]; omega
      · simp [R1, sumP1, wP1, mode1]
      · simp [R2, inv30_two, inv30_one]
      · simp [R3, sumP3, wP3, phi_m]; omega
    · -- P = 3 :: K1
      refine reaches_stepPlus (step_ER0_0_3 K1 R L) ?_
      refine ih3 (R3 .BR0 K1 ((0, 1) :: (0, 0) :: L)) ?_ _ _ .BR0 K1 R ((0, 1) :: (0,
        0) :: L) trivial ?_ ?_ rfl rfl rfl
      · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
      · simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
      · simp [R2, inv30_three]; omega
    · -- P = 4 :: K1
      refine reaches_stepPlus (step_ER0_0_4 K1 R L) ?_
      refine ih1 (R1 .ER K1 ((0, 1) :: (0, 0) :: L)) ?_ _ _ _ _ .ER K1 R ((0, 1) :: (0,
        0) :: L) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumL1, wL1, mode1]; omega
    · -- P = (kp + 5) :: K1
      refine reaches_stepPlus (step_ER0_0_ge5 kp K1 R L) ?_
      refine ih1 (R1 .AL (1 :: kp :: K1) ((0, 1) :: (0,
        0) :: L)) ?_ _ _ _ _ .AL (1 :: kp :: K1) R ((0, 1) :: (0, 0) :: L)
          ⟨0, kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_5 kp
      simp [R1, sumP1, sumL1, wL1, mode1]; omega
  | BR0 =>
    rcases P with _ | ⟨_ | _ | _ | kp, K1⟩
    · exact reaches_of_in_stack ⟨.BR_n_n, (0, 0) :: L, R, rfl⟩
    · -- P = 0 :: K1
      rcases K1 with _ | ⟨_ | _ | k2p, K2⟩
      · -- P = [0]
        exact reaches_stepPlus (step_BR0_single_0 R L) (reaches_of_in_stack
          ⟨.CL_n_n, (0, 0) :: L, bumpHead R, rfl⟩)
      · -- P = 0 :: 0 :: K2
        refine reaches_stepPlus (step_BR0_0_k2 0 K2 R L) ?_
        refine ih1 (R1 .AL (2 :: K2) L) ?_ _ _ _ _ .AL (2 :: K2) R L
          ⟨1, K2, rfl⟩ rfl rfl rfl rfl rfl
        simp [R1, sumP1, wP1, mode1]
      · -- P = 0 :: 1 :: K2
        refine reaches_stepPlus (step_BR0_0_k2 1 K2 R L) ?_
        refine ih2 (R2 .AL (3 :: K2) L) ?_ _ _ _ .AL (3 :: K2) R L ⟨2, K2, rfl⟩ ?_ rfl rfl rfl rfl
        · simp [R2, inv30_zero, inv30_one, inv30_three, count0_zero, count0_succ 0]; omega
        · simp [R1, sumP1, wP1, mode1]; omega
      · -- P = 0 :: (k2p + 2) :: K2
        refine reaches_stepPlus (step_BR0_0_k2 (k2p + 2) K2 R L) ?_
        refine ih1 (R1 .AL ((k2p + 4) :: K2) L) ?_ _ _ _ _ .AL ((k2p + 4) :: K2) R L
          ⟨k2p + 3, K2, rfl⟩ rfl rfl rfl rfl rfl
        have hw := wP1_br0_0_2 k2p
        simp [R1, sumP1, mode1]; omega
    · -- P = 1 :: K1
      refine reaches_stepPlus (step_BR0_1 K1 R L) ?_
      refine ih5 (R5 .BR0 K1 ((0, 0) :: L)) ?_ .BR0 K1 R ((0, 0) :: L) trivial ?_ ?_ ?_ ?_ rfl
      · simp [R5]
      · simp [R1, sumP1, wP1, sumL1, wL1, mode1]
      · simp [R2, inv30_one, count0_succ 0]
      · simp [R3, sumP3, wP3, sumL3, wL3, phi_m]; omega
      · simp [R4, inv02_10_cons, count02_cons, count12_cons, wP4, b_m, d_m, e_m, Nat.add_mul,
          Nat.mul_add]; omega
    · -- P = 2 :: K1
      refine reaches_stepPlus (step_BR0_2 K1 R L) ?_
      refine ih1 (R1 .ER K1 ((0, 0) :: L)) ?_ _ _ _ _ .ER K1 R ((0,
        0) :: L) trivial rfl rfl rfl rfl rfl
      simp [R1, sumP1, wP1, sumL1, wL1, mode1]
    · -- P = (kp + 3) :: K1
      refine reaches_stepPlus (step_BR0_ge3 kp K1 R L) ?_
      refine ih1 (R1 .AL (1 :: 1 :: kp :: K1) L) ?_ _ _ _ _ .AL (1 :: 1 :: kp :: K1) R L
        ⟨0, 1 :: kp :: K1, rfl⟩ rfl rfl rfl rfl rfl
      have hw := wP1_pos_diff_3 kp
      simp [R1, sumP1, mode1]; omega

private theorem tok_closes (m : TokMode) (P : List ℕ) (R L : List (ℕ × ℕ)) (hval : ValidTok m P) :
    ReachesStackOrHalt (tok_cfg m P R L) :=
  tok_closes_aux (R1 m P L) (R2 m P L) (R3 m P L) (R4 m P L) (R5 m P L) m P R L hval rfl rfl rfl
    rfl rfl

-- ============================================================================
-- Outer Mode Closure Lemmas (`CL_n_n, ER_00_0, ER_n_0, BR_n_n, AL_n_n`)
-- ============================================================================

private theorem mode_CL_closed (L R : List (ℕ × ℕ)) : Closes (cfg_CL_n_n L R) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, Lp⟩
  · refine ⟨cfg_AL_n_n [] (bumpHead R), ?_, Or.inl ⟨.AL_n_n, [], bumpHead R, rfl⟩⟩
    dsimp only [cfg_CL_n_n, cfg_AL_n_n]
    rw [encLeft_nil, ← encRight_cons_one R]
    execute 1
  · rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · refine
        ⟨cfg_AL_n_n Lp (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.AL_n_n, Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_AL_n_n]
      rw [encLeft_mod4 0 b Lp, hb0, encLeft_zero_sep0, ← encRight_cons_one (bumpHead R),
        ← encRight_cons_one R]
      execute 2
    · refine
        ⟨cfg_BR_n_n (bumpHead Lp) (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.BR_n_n, bumpHead Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_BR_n_n]
      rw [encLeft_mod4 0 b Lp, hb1, encLeft_zero_sep1, ← encLeft_cons_one Lp,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 3
    · refine
        ⟨cfg_BR_n_n ((0, 0) :: Lp) (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.BR_n_n, (0, 0) :: Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_BR_n_n]
      rw [encLeft_mod4 0 b Lp, hb2, encLeft_zero_sep2, encLeft_zero_sep0,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 3
    · refine
        ⟨cfg_BR_n_n ((0, 1) :: Lp) (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.BR_n_n, (0, 1) :: Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_BR_n_n]
      rw [encLeft_mod4 0 b Lp, hb3, encLeft_zero_sep3, encLeft_zero_sep1,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 3
  · refine
      ⟨⟨some D,
        ⟨1, ((encLeft Lp <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ a)),
        (1 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
    dsimp only [cfg_CL_n_n]
    rw [encLeft_succ a b Lp, encLeft_cons_simp a b Lp]
    execute 1

private theorem mode_ER_00_closed (L R : List (ℕ × ℕ)) : Closes (cfg_ER_00_0 L R) := by
  rcases R with _ | ⟨⟨_ | _ | d, c⟩, R3⟩
  · refine
      ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: L) [], ?_, Or.inl ⟨.BR_n_n, (0, 0) :: (0, 0) :: L, [], rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_BR_n_n]
    rw [encRight_nil, encLeft_zero_sep0, encLeft_zero_sep0]
    execute 6
  · refine ⟨cfg_ER_n_0 ((0, 2) :: L) R3, ?_, Or.inl ⟨.ER_n_0, (0, 2) :: L, R3, rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_ER_n_0]
    rw [encRight_mod1 0 c R3, encRight_zero, encLeft_zero_sep2]
    execute 2
  · refine
      ⟨cfg_CL_n_n ((0, 3) :: L) (bumpHead R3), ?_, Or.inl ⟨.CL_n_n, (0, 3) :: L, bumpHead R3, rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_CL_n_n]
    rw [encRight_mod1 1 c R3, encRight_one, encLeft_zero_sep3, ← encRight_cons_one R3]
    execute 6
  · refine
      ⟨cfg_BR_n_n ((0, 3) :: L) ((d, 0) :: R3), ?_, Or.inl
        ⟨.BR_n_n, (0, 3) :: L, (d, 0) :: R3, rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_BR_n_n]
    rw [encRight_mod1 (d + 2) c R3, encRight_succ (d + 1) 0 R3, encRight_succ d 0 R3,
        encRight_cons_simp d 0 R3, encLeft_zero_sep3]
    execute 5

private theorem mode_ER_n_closed (L R : List (ℕ × ℕ)) : Closes (cfg_ER_n_0 L R) := by
  rcases R with _ | ⟨⟨_ | _ | d, c⟩, R3⟩
  · refine ⟨cfg_AL_n_n L [(0, 0)], ?_, Or.inl ⟨.AL_n_n, L, [(0, 0)], rfl⟩⟩
    dsimp only [cfg_ER_n_0, cfg_AL_n_n]
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 3
  · refine ⟨cfg_ER_n_0 ((0, 0) :: L) R3, ?_, Or.inl ⟨.ER_n_0, (0, 0) :: L, R3, rfl⟩⟩
    dsimp only [cfg_ER_n_0]
    rw [encRight_mod1 0 c R3, encRight_zero, encLeft_zero_sep0]
    execute 2
  · refine
      ⟨cfg_CL_n_n ((0, 1) :: L) (bumpHead R3), ?_, Or.inl ⟨.CL_n_n, (0, 1) :: L, bumpHead R3, rfl⟩⟩
    dsimp only [cfg_ER_n_0, cfg_CL_n_n]
    rw [encRight_mod1 1 c R3, encRight_one, encLeft_zero_sep1, ← encRight_cons_one R3]
    execute 6
  · refine
      ⟨cfg_BR_n_n ((0, 1) :: L) ((d, 0) :: R3), ?_, Or.inl
        ⟨.BR_n_n, (0, 1) :: L, (d, 0) :: R3, rfl⟩⟩
    dsimp only [cfg_ER_n_0, cfg_BR_n_n]
    rw [encRight_mod1 (d + 2) c R3, encRight_succ (d + 1) 0 R3, encRight_succ d 0 R3,
        encRight_cons_simp d 0 R3, encLeft_zero_sep1]
    execute 5

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) : Closes (cfg_BR_n_n L R) := by
  rcases R with _ | ⟨⟨_ | _ | _ | d, c⟩, R3⟩
  · refine ⟨cfg_CL_n_n L [(0, 0)], ?_, Or.inl ⟨.CL_n_n, L, [(0, 0)], rfl⟩⟩
    dsimp only [cfg_BR_n_n, cfg_CL_n_n]
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 1
  · refine ⟨cfg_BR_n_n ((0, 0) :: L) R3, ?_, Or.inl ⟨.BR_n_n, (0, 0) :: L, R3, rfl⟩⟩
    dsimp only [cfg_BR_n_n]
    rw [encRight_mod1 0 c R3, encRight_zero, encLeft_zero_sep0]
    execute 2
  · refine ⟨cfg_ER_00_0 L R3, ?_, Or.inl ⟨.ER_00_0, L, R3, rfl⟩⟩
    dsimp only [cfg_BR_n_n, cfg_ER_00_0]
    rw [encRight_mod1 1 c R3, encRight_one]
    execute 2
  · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AL [1, 0] R3 L) ?_ (tok_closes .AL [1, 0] R3 L
      ⟨0, [0], rfl⟩)
    dsimp only [cfg_BR_n_n, tok_cfg]
    rw [encRight_mod1 2 c R3, encRight_two, encTok_two, encTok_zero, encTok_nil]
    execute 5
  · refine
      ⟨cfg_AL_n_n L ((1, 0) :: (d, 0) :: R3), ?_, Or.inl ⟨.AL_n_n, L, (1, 0) :: (d, 0) :: R3, rfl⟩⟩
    dsimp only [cfg_BR_n_n, cfg_AL_n_n]
    rw [encRight_mod1 (d + 3) c R3, encRight_succ (d + 2) 0 R3, encRight_succ (d + 1) 0 R3,
        encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_one, encRight_cons_simp d 0 R3]
    execute 5

private theorem mode_AL_closed (L R : List (ℕ × ℕ)) : Closes (cfg_AL_n_n L R) := by
  rcases L with _ | ⟨⟨_ | _ | a, b⟩, Lp⟩
  · -- L = []
    refine ⟨cfg_BR_n_n [(0, 0)] R, ?_, Or.inl ⟨.BR_n_n, [(0, 0)], R, rfl⟩⟩
    dsimp only [cfg_AL_n_n, cfg_BR_n_n]
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
    execute 1
  · -- L = (0, b) :: Lp
    rcases R with _ | ⟨⟨_ | d, c⟩, R3⟩
    · refine ⟨cfg_BR_n_n ((0, b) :: Lp) [(0, 0)], ?_, Or.inl ⟨.BR_n_n, (0, b) :: Lp, [(0, 0)], rfl⟩⟩
      dsimp only [cfg_AL_n_n, cfg_BR_n_n]
      rw [encRight_nil, encLeft_cons_simp 0 b Lp, encRight_zero, encRight_nil]
      execute 5
    · -- R = (0, c) :: R3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AL [1, 0] R3 Lp) ?_ (tok_closes .AL [1,
          0] R3 Lp ⟨0, [0], rfl⟩)
        dsimp only [cfg_AL_n_n, tok_cfg]
        rw [encLeft_mod4 0 b Lp, hb0, encLeft_zero_sep0, encRight_mod1 0 c R3, encRight_zero,
            encTok_two, encTok_zero, encTok_nil]
        execute 4
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: bumpHead Lp) R3, ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: (0, 0) :: bumpHead Lp, R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 0 b Lp, hb1, encLeft_zero_sep1, encRight_mod1 0 c R3, encRight_zero,
            encLeft_zero_sep0, encLeft_zero_sep0, ← encLeft_cons_one Lp]
        execute 13
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: (0, 0) :: Lp) R3, ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: (0, 0) :: (0, 0) :: Lp, R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 0 b Lp, hb2, encLeft_zero_sep2, encRight_mod1 0 c R3, encRight_zero,
            encLeft_zero_sep0, encLeft_zero_sep0, encLeft_zero_sep0]
        execute 13
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: (0, 1) :: Lp) R3, ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: (0, 0) :: (0, 1) :: Lp, R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 0 b Lp, hb3, encLeft_zero_sep3, encRight_mod1 0 c R3, encRight_zero,
            encLeft_zero_sep0, encLeft_zero_sep0, encLeft_zero_sep1]
        execute 13
    · -- R = (d + 1, c) :: R3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine
          ⟨cfg_AL_n_n Lp ((1, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.AL_n_n, Lp, (1, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n]
        rw [encLeft_mod4 0 b Lp, hb0, encLeft_zero_sep0, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_one,
              encRight_cons_simp d 0 R3]
        execute 4
      · refine
          ⟨cfg_BR_n_n (bumpHead Lp) ((1, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.BR_n_n, bumpHead Lp, (1, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 0 b Lp, hb1, encLeft_zero_sep1, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_one,
              encRight_cons_simp d 0 R3, ← encLeft_cons_one Lp]
        execute 5
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: Lp) ((1, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: Lp, (1, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 0 b Lp, hb2, encLeft_zero_sep2, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_one,
              encRight_cons_simp d 0 R3, encLeft_zero_sep0]
        execute 5
      · refine
          ⟨cfg_BR_n_n ((0, 1) :: Lp) ((1, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.BR_n_n, (0, 1) :: Lp, (1, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 0 b Lp, hb3, encLeft_zero_sep3, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_one,
              encRight_cons_simp d 0 R3, encLeft_zero_sep1]
        execute 5
  · -- L = (1, b) :: Lp
    rcases R with _ | ⟨⟨_ | d, c⟩, R3⟩
    · refine ⟨cfg_BR_n_n ((1, b) :: Lp) [(0, 0)], ?_, Or.inl ⟨.BR_n_n, (1, b) :: Lp, [(0, 0)], rfl⟩⟩
      dsimp only [cfg_AL_n_n, cfg_BR_n_n]
      rw [encRight_nil, encLeft_cons_simp 1 b Lp, encRight_zero, encRight_nil]
      execute 5
    · -- R = (0, c) :: R3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AL [2, 0] R3 Lp) ?_ (tok_closes .AL [2,
          0] R3 Lp ⟨1, [0], rfl⟩)
        dsimp only [cfg_AL_n_n, tok_cfg]
        rw [encLeft_mod4 1 b Lp, hb0, encLeft_succ, encLeft_zero_sep0, encRight_mod1 0 c R3,
            encRight_zero, encTok_three, encTok_zero, encTok_nil]
        execute 5
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AL [1,
          0, 0] R3 (bumpHead Lp)) ?_ (tok_closes .AL [1, 0, 0] R3 (bumpHead Lp) ⟨0, [0, 0], rfl⟩)
        dsimp only [cfg_AL_n_n, tok_cfg]
        rw [encLeft_mod4 1 b Lp, hb1, encLeft_succ, encLeft_zero_sep1, encRight_mod1 0 c R3,
            encRight_zero, encTok_two, encTok_zero, encTok_zero, encTok_nil, ← encLeft_cons_one Lp]
        execute 11
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AL [1,
          0, 0] R3 ((0, 0) :: Lp)) ?_ (tok_closes .AL [1, 0, 0] R3 ((0, 0) :: Lp) ⟨0, [0, 0], rfl⟩)
        dsimp only [cfg_AL_n_n, tok_cfg]
        rw [encLeft_mod4 1 b Lp, hb2, encLeft_succ, encLeft_zero_sep2, encRight_mod1 0 c R3,
            encRight_zero, encTok_two, encTok_zero, encTok_zero, encTok_nil, encLeft_zero_sep0]
        execute 11
      · refine closes_of_stepPlus_reaches (c₂ := tok_cfg .AL [1,
          0, 0] R3 ((0, 1) :: Lp)) ?_ (tok_closes .AL [1, 0, 0] R3 ((0, 1) :: Lp) ⟨0, [0, 0], rfl⟩)
        dsimp only [cfg_AL_n_n, tok_cfg]
        rw [encLeft_mod4 1 b Lp, hb3, encLeft_succ, encLeft_zero_sep3, encRight_mod1 0 c R3,
            encRight_zero, encTok_two, encTok_zero, encTok_zero, encTok_nil, encLeft_zero_sep1]
        execute 11
    · -- R = (d + 1, c) :: R3
      rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
      · refine
          ⟨cfg_AL_n_n Lp ((2, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.AL_n_n, Lp, (2, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n]
        rw [encLeft_mod4 1 b Lp, hb0, encLeft_succ, encLeft_zero_sep0, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_two,
              encRight_cons_simp d 0 R3]
        execute 5
      · refine
          ⟨cfg_BR_n_n (bumpHead Lp) ((2, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.BR_n_n, bumpHead Lp, (2, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 1 b Lp, hb1, encLeft_succ, encLeft_zero_sep1, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_two,
              encRight_cons_simp d 0 R3, ← encLeft_cons_one Lp]
        execute 6
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: Lp) ((2, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: Lp, (2, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 1 b Lp, hb2, encLeft_succ, encLeft_zero_sep2, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_two,
              encRight_cons_simp d 0 R3, encLeft_zero_sep0]
        execute 6
      · refine
          ⟨cfg_BR_n_n ((0, 1) :: Lp) ((2, 0) :: (d, 0) :: R3), ?_, Or.inl
            ⟨.BR_n_n, (0, 1) :: Lp, (2, 0) :: (d, 0) :: R3, rfl⟩⟩
        dsimp only [cfg_AL_n_n, cfg_BR_n_n]
        rw [encLeft_mod4 1 b Lp, hb3, encLeft_succ, encLeft_zero_sep3, encRight_mod1 (d + 1) c R3,
            encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_two,
              encRight_cons_simp d 0 R3, encLeft_zero_sep1]
        execute 6
  · -- L = (a + 2, b) :: Lp
    rcases R with _ | ⟨⟨d, c⟩, R3⟩
    · refine
        ⟨cfg_BR_n_n ((a + 2, b) :: Lp) [(0, 0)], ?_, Or.inl
          ⟨.BR_n_n, (a + 2, b) :: Lp, [(0, 0)], rfl⟩⟩
      dsimp only [cfg_AL_n_n, cfg_BR_n_n]
      rw [encRight_nil, encLeft_cons_simp (a + 2) b Lp, encRight_zero, encRight_nil]
      execute 5
    · refine
        ⟨⟨some D,
          ⟨1, ((encLeft Lp <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ a)),
          (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
            ((([0] : List (Fin 2)) ^ 1) +> encRight R3))⟩⟩, ?_, Or.inr rfl⟩
      dsimp only [cfg_AL_n_n]
      rw [encLeft_succ (a + 1) b Lp, encLeft_succ a b Lp, encLeft_cons_simp a b Lp,
          encRight_mod1 d c R3, encRight_cons_simp d 0 R3]
      execute 4

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | CL_n_n => exact mode_CL_closed L R
  | ER_00_0 => exact mode_ER_00_closed L R
  | BR_n_n => exact mode_BR_closed L R
  | ER_n_0 => exact mode_ER_n_closed L R
  | AL_n_n => exact mode_AL_closed L R

-- ============================================================================
-- Audit Obligations for `HasStackReduction`
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR_n_n, [(0, 0)], [(1, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR_n_n
  rw [encLeft_zero_sep0, encLeft_nil, encRight_succ 0 0 [(0, 0)], encRight_zero, encRight_zero,
    encRight_nil]
  execute 15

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
  refine Or.inl ⟨.CL_n_n, .AL_n_n, (0, 0), id, fun R => bumpHead (bumpHead R), ?_, ?_⟩
  · intro s; rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> simp [bumpHead]
  · intro z L R
    dsimp only [evalStackCfg, id]
    unfold cfg_CL_n_n cfg_AL_n_n
    rw [encLeft_zero_sep0, ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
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
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 :
      Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod4] at h
    rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb2, encLeft_zero_sep2] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb3, encLeft_zero_sep3] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.tail.head) h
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
  | CL_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | ER_00_0 => exact ⟨E, .id [0, 0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | ER_n_0 => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | AL_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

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
  ⟨1, 1, 1, 4, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.CL_n_n, .ER_00_0, .BR_n_n, .ER_n_0, .AL_n_n], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Section 7B: Non-Halting Mode Closures, Turnarounds, `ValidStack588` & Halting Witnesses
-- ============================================================================

private theorem mode_ER_00_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER_00_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | _ | d, c⟩, R3⟩
  · refine ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: L) [], ?_, ⟨.BR_n_n, (0, 0) :: (0, 0) :: L, [], rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_BR_n_n]
    rw [encRight_nil, encLeft_zero_sep0, encLeft_zero_sep0]
    execute 6
  · refine ⟨cfg_ER_n_0 ((0, 2) :: L) R3, ?_, ⟨.ER_n_0, (0, 2) :: L, R3, rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_ER_n_0]
    rw [encRight_mod1 0 c R3, encRight_zero, encLeft_zero_sep2]
    execute 2
  · refine ⟨cfg_CL_n_n ((0, 3) :: L) (bumpHead R3), ?_, ⟨.CL_n_n, (0, 3) :: L, bumpHead R3, rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_CL_n_n]
    rw [encRight_mod1 1 c R3, encRight_one, encLeft_zero_sep3, ← encRight_cons_one R3]
    execute 6
  · refine ⟨cfg_BR_n_n ((0, 3) :: L) ((d, 0) :: R3), ?_, ⟨.BR_n_n, (0, 3) :: L, (d, 0) :: R3, rfl⟩⟩
    dsimp only [cfg_ER_00_0, cfg_BR_n_n]
    rw [encRight_mod1 (d + 2) c R3, encRight_succ (d + 1) 0 R3, encRight_succ d 0 R3,
        encRight_cons_simp d 0 R3, encLeft_zero_sep3]
    execute 5

private theorem mode_ER_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ER_n_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | _ | d, c⟩, R3⟩
  · refine ⟨cfg_AL_n_n L [(0, 0)], ?_, ⟨.AL_n_n, L, [(0, 0)], rfl⟩⟩
    dsimp only [cfg_ER_n_0, cfg_AL_n_n]
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 3
  · refine ⟨cfg_ER_n_0 ((0, 0) :: L) R3, ?_, ⟨.ER_n_0, (0, 0) :: L, R3, rfl⟩⟩
    dsimp only [cfg_ER_n_0]
    rw [encRight_mod1 0 c R3, encRight_zero, encLeft_zero_sep0]
    execute 2
  · refine ⟨cfg_CL_n_n ((0, 1) :: L) (bumpHead R3), ?_, ⟨.CL_n_n, (0, 1) :: L, bumpHead R3, rfl⟩⟩
    dsimp only [cfg_ER_n_0, cfg_CL_n_n]
    rw [encRight_mod1 1 c R3, encRight_one, encLeft_zero_sep1, ← encRight_cons_one R3]
    execute 6
  · refine ⟨cfg_BR_n_n ((0, 1) :: L) ((d, 0) :: R3), ?_, ⟨.BR_n_n, (0, 1) :: L, (d, 0) :: R3, rfl⟩⟩
    dsimp only [cfg_ER_n_0, cfg_BR_n_n]
    rw [encRight_mod1 (d + 2) c R3, encRight_succ (d + 1) 0 R3, encRight_succ d 0 R3,
        encRight_cons_simp d 0 R3, encLeft_zero_sep1]
    execute 5

private def SafeBR (R : List (ℕ × ℕ)) : Prop :=
  ∀ c R3, R ≠ (2, c) :: R3

private theorem mode_BR_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeBR R) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | _ | _ | d, c⟩, R3⟩
  · refine ⟨cfg_CL_n_n L [(0, 0)], ?_, ⟨.CL_n_n, L, [(0, 0)], rfl⟩⟩
    dsimp only [cfg_BR_n_n, cfg_CL_n_n]
    rw [encRight_nil, encRight_zero, encRight_nil]
    execute 1
  · refine ⟨cfg_BR_n_n ((0, 0) :: L) R3, ?_, ⟨.BR_n_n, (0, 0) :: L, R3, rfl⟩⟩
    dsimp only [cfg_BR_n_n]
    rw [encRight_mod1 0 c R3, encRight_zero, encLeft_zero_sep0]
    execute 2
  · refine ⟨cfg_ER_00_0 L R3, ?_, ⟨.ER_00_0, L, R3, rfl⟩⟩
    dsimp only [cfg_BR_n_n, cfg_ER_00_0]
    rw [encRight_mod1 1 c R3, encRight_one]
    execute 2
  · exact False.elim (hsafe c R3 rfl)
  · refine ⟨cfg_AL_n_n L ((1, 0) :: (d, 0) :: R3), ?_, ⟨.AL_n_n, L, (1, 0) :: (d, 0) :: R3, rfl⟩⟩
    dsimp only [cfg_BR_n_n, cfg_AL_n_n]
    rw [encRight_mod1 (d + 3) c R3, encRight_succ (d + 2) 0 R3, encRight_succ (d + 1) 0 R3,
        encRight_succ d 0 R3, encRight_cons_simp d 0 R3, encRight_one, encRight_cons_simp d 0 R3]
    execute 5

private def SafeCL (L : List (ℕ × ℕ)) : Prop :=
  L = [] ∨ ∃ b Lp, L = (0, b) :: Lp

private theorem mode_CL_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeCL L) :
    ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases hsafe with rfl | ⟨b, Lp, rfl⟩
  · refine ⟨cfg_AL_n_n [] (bumpHead R), ?_, ⟨.AL_n_n, [], bumpHead R, rfl⟩⟩
    dsimp only [cfg_CL_n_n, cfg_AL_n_n]
    rw [encLeft_nil, ← encRight_cons_one R]
    execute 1
  · rcases mod4_cases b with hb0 | hb1 | hb2 | hb3
    · refine ⟨cfg_AL_n_n Lp (bumpHead (bumpHead R)), ?_, ⟨.AL_n_n, Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_AL_n_n]
      rw [encLeft_mod4 0 b Lp, hb0, encLeft_zero_sep0, ← encRight_cons_one (bumpHead R),
        ← encRight_cons_one R]
      execute 2
    · refine
        ⟨cfg_BR_n_n (bumpHead Lp) (bumpHead (bumpHead R)), ?_,
          ⟨.BR_n_n, bumpHead Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_BR_n_n]
      rw [encLeft_mod4 0 b Lp, hb1, encLeft_zero_sep1, ← encLeft_cons_one Lp,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 3
    · refine
        ⟨cfg_BR_n_n ((0, 0) :: Lp) (bumpHead (bumpHead R)), ?_,
          ⟨.BR_n_n, (0, 0) :: Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_BR_n_n]
      rw [encLeft_mod4 0 b Lp, hb2, encLeft_zero_sep2, encLeft_zero_sep0,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 3
    · refine
        ⟨cfg_BR_n_n ((0, 1) :: Lp) (bumpHead (bumpHead R)), ?_,
          ⟨.BR_n_n, (0, 1) :: Lp, bumpHead (bumpHead R), rfl⟩⟩
      dsimp only [cfg_CL_n_n, cfg_BR_n_n]
      rw [encLeft_mod4 0 b Lp, hb3, encLeft_zero_sep3, encLeft_zero_sep1,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 3

private theorem turnaround_CL_nil_L (R : List (ℕ × ℕ)) :
    (cfg_CL_n_n [] R) [target_tm]⊢⁺ cfg_AL_n_n [] (bumpHead R) := by
  dsimp only [cfg_CL_n_n, cfg_AL_n_n]
  rw [encLeft_nil, ← encRight_cons_one R]
  execute 1

private theorem turnaround_BR_nil_R (L : List (ℕ × ℕ)) :
    (cfg_BR_n_n L []) [target_tm]⊢⁺ cfg_CL_n_n L [(0, 0)] := by
  dsimp only [cfg_BR_n_n, cfg_CL_n_n]
  rw [encRight_nil, encRight_zero, encRight_nil]
  execute 1

private theorem turnaround_AL_nil_L (R : List (ℕ × ℕ)) :
    (cfg_AL_n_n [] R) [target_tm]⊢⁺ cfg_BR_n_n [(0, 0)] R := by
  dsimp only [cfg_AL_n_n, cfg_BR_n_n]
  rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil]
  execute 1

private theorem mode_CL_ge1_halt (R : List (ℕ × ℕ)) (a b : ℕ) (Lp : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_n_n ((a + 1, b) :: Lp) R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine
    ⟨⟨some D,
      ⟨1, ((encLeft Lp <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ a)),
        (1 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩
  dsimp only [cfg_CL_n_n]
  rw [encLeft_succ a b Lp, encLeft_cons_simp a b Lp]
  execute 1

private theorem mode_AL_ge2_cons_halt (a b d c : ℕ) (Lp R3 : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL_n_n ((a + 2, b) :: Lp) ((d, c) :: R3)) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine
    ⟨⟨some D,
      ⟨1, ((encLeft Lp <+ (([0] : List (Fin 2)) ^ (1 + b % 4))) <+ (([1] : List (Fin 2)) ^ a)),
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((([0] : List (Fin 2)) ^ 1) +> encRight R3))⟩⟩, ?_, rfl⟩
  dsimp only [cfg_AL_n_n]
  rw [encLeft_succ (a + 1) b Lp, encLeft_succ a b Lp, encLeft_cons_simp a b Lp,
      encRight_mod1 d c R3, encRight_cons_simp d 0 R3]
  execute 4

private theorem preimage_BR_nil_ge1_halt (a b : ℕ) (Lp : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_n_n ((a + 1, b) :: Lp) []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 := turnaround_BR_nil_R ((a + 1, b) :: Lp)
  obtain ⟨cfg', h2, hhalt⟩ := mode_CL_ge1_halt [(0, 0)] a b Lp
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

private def normStackL4 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: xs => (a, b % 4) :: normStackL4 xs

private def normStackR1 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (d, _) :: xs => (d, 0) :: normStackR1 xs

private theorem encLeft_normStackL4 (L : List (ℕ × ℕ)) :
    encLeft (normStackL4 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    simp only [normStackL4, encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normStackR1 (R : List (ℕ × ℕ)) :
    encRight (normStackR1 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    simp only [normStackR1, encRight_cons, Nat.mod_one, ih]

private theorem normStackL4_valid (L : List (ℕ × ℕ)) :
    ∀ p ∈ normStackL4 L, p.2 < 4 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro p hp
    simp only [normStackL4, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact Nat.mod_lt b (by decide)
    · exact ih p hp'

private theorem normStackR1_valid (R : List (ℕ × ℕ)) :
    ∀ p ∈ normStackR1 R, p.2 = 0 := by
  induction R with
  | nil => intro p hp; cases hp
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    intro p hp
    simp only [normStackR1, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rfl
    · exact ih p hp'

private def ValidStack588 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ (m : StackMode) (L R : List (ℕ × ℕ)),
    cfg = evalStackCfg m L R ∧
    (∀ p ∈ L, p.2 < 4) ∧ (∀ p ∈ R, p.2 = 0)

private theorem validStack588_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack588 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack588 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack588 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStackL4 L, normStackR1 R, ?_, normStackL4_valid L, normStackR1_valid R⟩
    cases m <;> dsimp only [evalStackCfg, cfg_CL_n_n, cfg_ER_00_0, cfg_BR_n_n, cfg_ER_n_0,
      cfg_AL_n_n] <;>
      rw [encLeft_normStackL4, encRight_normStackR1]
  · exact validStack588_subset cfg

private theorem init_reaches_validStack588 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack588 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hreach, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hreach,
    (isInStackSystem_iff_validStack588 (evalStackCfg m_g L_g R_g)).mp ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack588_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack588 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack588 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hplus, hsys | hhalt⟩ := stack_system_closed cfg (validStack588_subset cfg h)
  · exact ⟨cfg', hplus, Or.inl ((isInStackSystem_iff_validStack588 cfg').mp hsys)⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩

private theorem counterexample_validStack588_CL_halts :
    ValidStack588 (cfg_CL_n_n [(1, 0)] []) ∧
    ∃ cfg', ((cfg_CL_n_n [(1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.CL_n_n, [(1, 0)], [], rfl, by decide, by decide⟩, ?_⟩
  exact mode_CL_ge1_halt [] 0 0 []

private theorem counterexample_validStack588_AL_halts :
    ValidStack588 (cfg_AL_n_n [(2, 0)] [(0, 0)]) ∧
    ∃ cfg', ((cfg_AL_n_n [(2, 0)] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.AL_n_n, [(2, 0)], [(0, 0)], rfl, by decide, by decide⟩, ?_⟩
  exact mode_AL_ge2_cons_halt 0 0 0 0 [] []

private theorem counterexample_validStack588_BR_nil_halts :
    ValidStack588 (cfg_BR_n_n [(1, 0)] []) ∧
    ∃ cfg', ((cfg_BR_n_n [(1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.BR_n_n, [(1, 0)], [], rfl, by decide, by decide⟩, ?_⟩
  exact preimage_BR_nil_ge1_halt 0 0 []
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE
