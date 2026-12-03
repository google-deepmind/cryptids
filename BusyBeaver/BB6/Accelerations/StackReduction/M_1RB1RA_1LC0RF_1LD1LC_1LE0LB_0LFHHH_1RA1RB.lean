/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Machine `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`
(https://wiki.bbchallenge.org/wiki/1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB).

From `init []`, the machine enters a 4-mode (`BR`, `FL`, `AL`, `CR`) single-zero-separated
digit-stack system (`AllZeroSep`) closed under left/right sweep contractions and weight-bounded
turnarounds.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

private def A : Fin 6 := 1
private def B : Fin 6 := 2
private def C : Fin 6 := 3
private def D : Fin 6 := 4
private def E : Fin 6 := 5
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

private theorem stepPlus_trans' {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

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
  ⟨some F, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    b) :: L =>
      (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

private def enc1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> enc1 L)

@[simp] private theorem enc1_nil : enc1 [] = default := rfl

private theorem enc1_cons (a : ℕ) (L : List ℕ) :
    enc1 (a :: L) = (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> enc1 L) := rfl

@[simp] private theorem enc1_cons_head (a : ℕ) (L : List ℕ) :
    (enc1 (a :: L)).head = (1 : Fin 2) := by
  simp [enc1_cons, list_pow_succ]

@[simp] private theorem cons_one_enc1_tail (a : ℕ) (L : List ℕ) :
    (1 : Fin 2) >> (enc1 (a :: L)).tail = enc1 (a :: L) := by
  simp [enc1_cons, list_pow_succ]

private theorem encLeft_eq_enc1 (L : List (ℕ × ℕ)) : encLeft L = enc1 (L.map Prod.fst) := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    simp only [encLeft, List.map_cons, enc1_cons, Nat.mod_one, Nat.add_zero, Nat.one_mul, ih]
    rfl

private theorem encRight_eq_enc1 (R : List (ℕ × ℕ)) : encRight R = enc1 (R.map Prod.fst) := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    simp only [encRight, List.map_cons, enc1_cons, Nat.mod_one, Nat.add_zero, Nat.one_mul, ih]
    rfl

private def toPairs (L : List ℕ) : List (ℕ × ℕ) := L.map (fun a => (a, 0))

private theorem map_fst_toPairs (L : List ℕ) : (toPairs L).map Prod.fst = L := by
  induction L with
  | nil => rfl
  | cons a L' ih =>
    simp only [toPairs, List.map_cons]
    exact congrArg (a :: ·) ih

@[simp] private theorem encLeft_toPairs (L : List ℕ) : encLeft (toPairs L) = enc1 L := by
  rw [encLeft_eq_enc1, map_fst_toPairs]

@[simp] private theorem encRight_toPairs (R : List ℕ) : encRight (toPairs R) = enc1 R := by
  rw [encRight_eq_enc1, map_fst_toPairs]

private def inc1 : List ℕ → List ℕ
  | [] => [0]
  | a :: L => (a + 1) :: L

private theorem inc1_cons (a : ℕ) (L : List ℕ) : inc1 (a :: L) = (a + 1) :: L := rfl

@[simp] private theorem enc1_zero (L : List ℕ) : enc1 (0 :: L) = (1 : Fin 2) >> (0 : Fin 2) >> enc1
  L := rfl

private theorem enc1_zero_nil : enc1 [0] = (1 : Fin 2) >> default := by
  rw [enc1_zero, enc1_nil, zero_cons_default]

@[simp] private theorem enc1_succ (a : ℕ) (L : List ℕ) : enc1 ((a + 1) :: L) = (1 : Fin 2) >> enc1
  (a :: L) := by
  simp only [enc1_cons]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

@[simp] private theorem enc1_inc1 (L : List ℕ) : enc1 (inc1 L) = (1 : Fin 2) >> enc1 L := by
  rcases L with _ | ⟨a, L'⟩
  · exact enc1_zero_nil
  · exact enc1_succ a L'

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail,
    enc1_nil, enc1_zero, enc1_succ, enc1_inc1, enc1_cons_head, cons_one_enc1_tail, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail,
    enc1_nil, enc1_zero, enc1_succ, enc1_inc1, enc1_cons_head, cons_one_enc1_tail]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail,
    enc1_nil, enc1_zero, enc1_succ, enc1_inc1, enc1_cons_head, cons_one_enc1_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private inductive StackMode
  | BR
  | FL
  | AL
  | CR
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => (encLeft L) <{{B}} (encRight R)
  | .FL, L, R => (encLeft L) {{F}}> (encRight R)
  | .AL, L, R => (encLeft L) {{A}}> (encRight R)
  | .CR, L, R => (encLeft L) <{{C}} (encRight R)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def cfg_BR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 R) <{{B}} (enc1 L)
private def cfg_FL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 R) {{F}}> (enc1 L)
private def cfg_AL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 R) {{A}}> (enc1 L)
private def cfg_CR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 R) <{{C}} (enc1 L)

private theorem in_BR1 (L R : List ℕ) : IsInStackSystem (cfg_BR1 L R) := by
  refine ⟨.BR, toPairs R, toPairs L, ?_⟩
  simp [evalStackCfg, cfg_BR1]

private theorem in_FL1 (L R : List ℕ) : IsInStackSystem (cfg_FL1 L R) := by
  refine ⟨.FL, toPairs R, toPairs L, ?_⟩
  simp [evalStackCfg, cfg_FL1]

private theorem in_AL1 (L R : List ℕ) : IsInStackSystem (cfg_AL1 L R) := by
  refine ⟨.AL, toPairs R, toPairs L, ?_⟩
  simp [evalStackCfg, cfg_AL1]

private theorem in_CR1 (L R : List ℕ) : IsInStackSystem (cfg_CR1 L R) := by
  refine ⟨.CR, toPairs R, toPairs L, ?_⟩
  simp [evalStackCfg, cfg_CR1]

@[reducible] private def inc1_2 (L : List ℕ) : List ℕ := inc1 (inc1 L)
@[reducible] private def inc1_3 (L : List ℕ) : List ℕ := inc1 (inc1_2 L)
@[reducible] private def inc1_4 (L : List ℕ) : List ℕ := inc1 (inc1_3 L)

/-- Inner transducer configurations and token constructors for this machine. -/
private def tok10 (W : ListBlank (Fin 2)) : ListBlank (Fin 2) := (1 : Fin 2) >> (0 : Fin 2) >> W
private def tok1 (W : ListBlank (Fin 2)) : ListBlank (Fin 2) := (1 : Fin 2) >> W
private def tok0 (W : ListBlank (Fin 2)) : ListBlank (Fin 2) := (0 : Fin 2) >> W

private def FwdA (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := W {{A}}> (enc1 L)
private def FwdF (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := W {{F}}> (enc1 L)
private def RetB (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := W <{{B}} (enc1 L)
private def RetC (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := W <{{C}} (enc1 L)
private def RetD (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := W <{{D}} (enc1 L)
private def RetE (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  W <{{E}} ((0 : Fin 2) >> enc1 L)
private def RetA (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  W <{{A}} ((0 : Fin 2) >> enc1 L)

-- Forward A micro-lemmas
private theorem step_FwdA_nil (W : ListBlank (Fin 2)) :
    (FwdA [] W) [target_tm]⊢⁺ RetB [0] W := by
  unfold FwdA RetB; execute 1

private theorem step_FwdA_0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA (0 :: L) W) [target_tm]⊢⁺ FwdF L (tok10 W) := by
  unfold FwdA FwdF tok10; execute 2

private theorem step_FwdA_1 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA (1 :: L) W) [target_tm]⊢⁺ RetB (inc1 L) (tok10 W) := by
  unfold FwdA RetB tok10; execute 3

private theorem step_FwdA_ge2 (a : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA ((a + 2) :: L) W) [target_tm]⊢⁺ FwdA (a :: L) (tok10 W) := by
  unfold FwdA tok10; execute 2

-- Forward F micro-lemmas
private theorem step_FwdF_nil (W : ListBlank (Fin 2)) :
    (FwdF [] W) [target_tm]⊢⁺ RetB [0] (tok1 W) := by
  unfold FwdF RetB tok1; execute 2

private theorem step_FwdF_0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdF (0 :: L) W) [target_tm]⊢⁺ FwdA L (tok1 (tok1 W)) := by
  unfold FwdF FwdA tok1; execute 2

private theorem step_FwdF_succ (a : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdF ((a + 1) :: L) W) [target_tm]⊢⁺ FwdF (a :: L) (tok1 W) := by
  unfold FwdF tok1; execute 1

-- Return micro-lemmas on tok10
private theorem step_RetB_tok10 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB L (tok10 W)) [target_tm]⊢⁺ RetC (inc1_2 L) W := by
  unfold RetB RetC tok10; execute 2

private theorem step_RetC_tok10 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetC L (tok10 W)) [target_tm]⊢⁺ RetB (0 :: L) W := by
  unfold RetC RetB tok10; execute 2

private theorem step_RetD_tok10_halt (L : List ℕ) (W : ListBlank (Fin 2)) :
    (step target_tm (RetD L (tok10 W))).isNone = true := by
  unfold RetD tok10
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem step_RetE_tok10 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetE L (tok10 W)) [target_tm]⊢⁺ RetC (inc1_3 L) W := by
  unfold RetE RetC tok10; execute 4

-- Return micro-lemmas on tok1
private theorem step_RetB_tok1 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB L (tok1 W)) [target_tm]⊢⁺ RetB (inc1 L) W := by
  unfold RetB tok1; execute 1

private theorem step_RetC_tok1 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetC L (tok1 W)) [target_tm]⊢⁺ RetA L W := by
  unfold RetC RetA tok1; execute 1

private theorem step_RetD_tok1_halt (L : List ℕ) (W : ListBlank (Fin 2)) :
    (step target_tm (RetD L (tok1 W))).isNone = true := by
  unfold RetD tok1
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  rfl

private theorem step_RetE_tok1 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetE L (tok1 W)) [target_tm]⊢⁺ RetB (inc1_2 L) W := by
  unfold RetE RetB tok1; execute 3

private theorem step_RetA_tok1 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetA L (tok1 W)) [target_tm]⊢⁺ FwdF L (tok10 W) := by
  unfold RetA FwdF tok1 tok10; execute 2

-- Return micro-lemmas on tok0
private theorem step_RetB_tok0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB L (tok0 W)) [target_tm]⊢⁺ RetC (inc1 L) W := by
  unfold RetB RetC tok0; execute 1

private theorem step_RetC_tok0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetC L (tok0 W)) [target_tm]⊢⁺ RetD (inc1 L) W := by
  unfold RetC RetD tok0; execute 1

private theorem step_RetD_tok0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetD L (tok0 W)) [target_tm]⊢⁺ RetE L W := by
  unfold RetD RetE tok0; execute 1

private theorem step_RetE_tok0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetE L (tok0 W)) [target_tm]⊢⁺ FwdA L (tok1 (tok1 W)) := by
  unfold RetE FwdA tok0 tok1; execute 2

private theorem step_RetA_tok0 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetA L (tok0 W)) [target_tm]⊢⁺ RetB (0 :: L) W := by
  unfold RetA RetB tok0; execute 1

-- Outer mode closure for BR, FL, AL, CR
private theorem step_BR1_nil (L : List ℕ) :
    (cfg_BR1 L []) [target_tm]⊢⁺ cfg_CR1 (inc1 L) [] := by
  unfold cfg_BR1 cfg_CR1; execute 1

private theorem step_BR1_0 (L R' : List ℕ) :
    (cfg_BR1 L (0 :: R')) [target_tm]⊢⁺ cfg_CR1 (inc1_2 L) R' := by
  unfold cfg_BR1 cfg_CR1; execute 2

private theorem step_BR1_succ (L : List ℕ) (b : ℕ) (R' : List ℕ) :
    (cfg_BR1 L ((b + 1) :: R')) [target_tm]⊢⁺ cfg_BR1 (inc1 L) (b :: R') := by
  unfold cfg_BR1; execute 1

private theorem close_BR1 (L R : List ℕ) :
    ∃ cfg, ((cfg_BR1 L R) [target_tm]⊢⁺ cfg) ∧
      (IsInStackSystem cfg ∨ (step target_tm cfg).isNone) := by
  rcases R with _ | ⟨d, R'⟩
  · exact ⟨cfg_CR1 (inc1 L) [], step_BR1_nil L, Or.inl (in_CR1 _ _)⟩
  · rcases d with _ | b
    · exact ⟨cfg_CR1 (inc1_2 L) R', step_BR1_0 L R', Or.inl (in_CR1 _ _)⟩
    · exact ⟨cfg_BR1 (inc1 L) (b :: R'), step_BR1_succ L b R', Or.inl (in_BR1 _ _)⟩

private theorem step_FL1_nil (R : List ℕ) :
    (cfg_FL1 [] R) [target_tm]⊢⁺ cfg_BR1 [0] (inc1 R) := by
  unfold cfg_FL1 cfg_BR1; execute 2

private theorem step_FL1_0 (L' R : List ℕ) :
    (cfg_FL1 (0 :: L') R) [target_tm]⊢⁺ cfg_AL1 L' (inc1_2 R) := by
  unfold cfg_FL1 cfg_AL1; execute 2

private theorem step_FL1_succ (a : ℕ) (L' R : List ℕ) :
    (cfg_FL1 ((a + 1) :: L') R) [target_tm]⊢⁺ cfg_FL1 (a :: L') (inc1 R) := by
  unfold cfg_FL1; execute 1

private theorem close_FL1 (L R : List ℕ) :
    ∃ cfg, ((cfg_FL1 L R) [target_tm]⊢⁺ cfg) ∧
      (IsInStackSystem cfg ∨ (step target_tm cfg).isNone) := by
  rcases L with _ | ⟨a, L'⟩
  · exact ⟨cfg_BR1 [0] (inc1 R), step_FL1_nil R, Or.inl (in_BR1 _ _)⟩
  · rcases a with _ | a'
    · exact ⟨cfg_AL1 L' (inc1_2 R), step_FL1_0 L' R, Or.inl (in_AL1 _ _)⟩
    · exact ⟨cfg_FL1 (a' :: L') (inc1 R), step_FL1_succ a' L' R, Or.inl (in_FL1 _ _)⟩

private theorem step_AL1_nil (R : List ℕ) :
    (cfg_AL1 [] R) [target_tm]⊢⁺ cfg_BR1 [0] R := by
  unfold cfg_AL1 cfg_BR1; execute 1

private theorem step_AL1_0 (L' R : List ℕ) :
    (cfg_AL1 (0 :: L') R) [target_tm]⊢⁺ cfg_FL1 L' (0 :: R) := by
  unfold cfg_AL1 cfg_FL1; execute 2

private theorem step_AL1_1 (L' R : List ℕ) :
    (cfg_AL1 (1 :: L') R) [target_tm]⊢⁺ cfg_BR1 (inc1 L') (0 :: R) := by
  unfold cfg_AL1 cfg_BR1; execute 3

private theorem step_AL1_ge2 (a : ℕ) (L' R : List ℕ) :
    (cfg_AL1 ((a + 2) :: L') R) [target_tm]⊢⁺ cfg_AL1 (a :: L') (0 :: R) := by
  unfold cfg_AL1; execute 2

private theorem close_AL1 (L R : List ℕ) :
    ∃ cfg, ((cfg_AL1 L R) [target_tm]⊢⁺ cfg) ∧
      (IsInStackSystem cfg ∨ (step target_tm cfg).isNone) := by
  rcases L with _ | ⟨a, L'⟩
  · exact ⟨cfg_BR1 [0] R, step_AL1_nil R, Or.inl (in_BR1 _ _)⟩
  · rcases a with _ | a1
    · exact ⟨cfg_FL1 L' (0 :: R), step_AL1_0 L' R, Or.inl (in_FL1 _ _)⟩
    · rcases a1 with _ | a2
      · exact ⟨cfg_BR1 (inc1 L') (0 :: R), step_AL1_1 L' R, Or.inl (in_BR1 _ _)⟩
      · exact ⟨cfg_AL1 (a2 :: L') (0 :: R), step_AL1_ge2 a2 L' R, Or.inl (in_AL1 _ _)⟩

private theorem step_CR1_nil (L : List ℕ) :
    (cfg_CR1 L []) [target_tm]⊢⁺ cfg_AL1 (inc1 L) [1] := by
  unfold cfg_CR1 cfg_AL1; execute 4

private theorem step_CR1_0 (L R' : List ℕ) :
    (cfg_CR1 L (0 :: R')) [target_tm]⊢⁺ cfg_BR1 (0 :: L) R' := by
  unfold cfg_CR1 cfg_BR1; execute 2

private theorem step_CR1_ge2 (L : List ℕ) (b : ℕ) (R' : List ℕ) :
    (cfg_CR1 L ((b + 2) :: R')) [target_tm]⊢⁺ cfg_FL1 L (0 :: b :: R') := by
  unfold cfg_CR1 cfg_FL1; execute 3

private theorem step_CR1_1_entry (L R' : List ℕ) :
    (cfg_CR1 L (1 :: R')) [target_tm]⊢⁺ FwdF L (tok1 (tok0 (tok0 (enc1 R')))) := by
  unfold cfg_CR1 FwdF tok1 tok0; execute 3

private theorem step_RetE_enc1_nil (L : List ℕ) :
    (RetE L (enc1 [])) [target_tm]⊢⁺ cfg_AL1 L [1] := by
  unfold RetE cfg_AL1; execute 2

private theorem step_RetE_enc1_cons (L : List ℕ) (c : ℕ) (R'' : List ℕ) :
    (RetE L (enc1 (c :: R''))) [target_tm]⊢⁺ cfg_BR1 (inc1 L) (c :: R'') := by
  unfold RetE cfg_BR1; execute 2

/-- Termination weights `wtA`, `wtF_in`, `wtC`, and `slen` for the inner transducer of this
    machine. -/
private def wtA : List ℕ → ℕ
  | [] => 0
  | [a] => if a % 4 = 2 ∨ a % 4 = 3 then 0 else 3
  | a :: b :: L =>
    (if a % 4 = 2 then 0 else if a % 4 = 0 then 3 else if a % 4 = 1 then 7 else 8) + wtA (b :: L)

private def wtC : List ℕ → ℕ
  | [] => 0
  | [a] => if a % 4 = 2 ∨ a % 4 = 3 then 0 else 1
  | a :: b :: L =>
    if a % 4 = 2 then wtC (b :: L) else (if a % 4 = 0 then 1 else if a % 4 = 1 then 6 else 7) + wtA
      (b :: L)

private def elen : List ℕ → ℕ
  | [] => 0
  | a :: L => (a / 4 + 1) + elen L

private def slen : List ℕ → ℕ
  | [] => 0
  | a :: L => if a % 4 = 2 then slen L else elen L + 1

private theorem wtC_two_cons (L : List ℕ) : wtC (2 :: L) = wtC L := by
  rcases L with _ | ⟨b, L'⟩
  · rfl
  · simp [wtC]

private theorem elen_two_cons (L : List ℕ) : elen (2 :: L) = 1 + elen L := rfl

private theorem elen_add4_cons (a : ℕ) (L : List ℕ) : elen ((a + 4) :: L) = 1 + elen (a :: L) := by
  simp only [elen]; omega

private theorem stepStar_refl (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c := ⟨0, rfl⟩

private theorem step_FwdA_1_retC (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA (1 :: L) W) [target_tm]⊢⁺ RetC (inc1_3 L) W :=
  stepPlus_trans' (step_FwdA_1 L W) (step_RetB_tok10 (inc1 L) W)

private theorem step_FwdA_2 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA (2 :: L) W) [target_tm]⊢⁺ FwdF L (tok10 (tok10 W)) :=
  stepPlus_trans' (step_FwdA_ge2 0 L W) (step_FwdA_0 L (tok10 W))

private theorem step_FwdA_3_retB (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA (3 :: L) W) [target_tm]⊢⁺ RetB (0 :: inc1_3 L) W :=
  stepPlus_trans' (step_FwdA_ge2 1 L W)
    (stepPlus_trans' (step_FwdA_1_retC L (tok10 W)) (step_RetC_tok10 (inc1_3 L) W))

private theorem step_FwdA_add4 (a : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdA ((a + 4) :: L) W) [target_tm]⊢⁺ FwdA (a :: L) (tok10 (tok10 W)) :=
  stepPlus_trans' (step_FwdA_ge2 (a + 2) L W) (step_FwdA_ge2 a L (tok10 W))

private theorem step_RetB_tok10_2 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB (0 :: L) (tok10 (tok10 W))) [target_tm]⊢⁺ RetB (0 :: 2 :: L) W :=
  stepPlus_trans' (step_RetB_tok10 (0 :: L) (tok10 W)) (step_RetC_tok10 (2 :: L) W)

private theorem step_RetC_tok10_2 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetC L (tok10 (tok10 W))) [target_tm]⊢⁺ RetC (2 :: L) W :=
  stepPlus_trans' (step_RetC_tok10 L (tok10 W)) (step_RetB_tok10 (0 :: L) W)

private theorem step_RetE_tok10_2 (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetE L (tok10 (tok10 W))) [target_tm]⊢⁺ RetB (0 :: inc1_3 L) W :=
  stepPlus_trans' (step_RetE_tok10 L (tok10 W)) (step_RetC_tok10 (inc1_3 L) W)

private theorem stepStar_FwdF_drain (a : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdF (a :: L) W) [target_tm]⊢* FwdF (0 :: L) ((tok1^[a]) W) := by
  induction a generalizing W with
  | zero => exact stepStar_refl _
  | succ a' ih =>
    rw [Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (step_FwdF_succ a' L W)) (ih (tok1 W))

private theorem stepPlus_FwdF_cons (a : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (FwdF (a :: L) W) [target_tm]⊢⁺ FwdA L ((tok1^[a + 2]) W) := by
  have h1 := stepStar_FwdF_drain a L W
  have h2 := step_FwdF_0 L ((tok1^[a]) W)
  have h3 : tok1 (tok1 ((tok1^[a]) W)) = (tok1^[a + 2]) W := by
    rw [Nat.add_comm a 2, Function.iterate_add_apply, Function.iterate_succ_apply',
      Function.iterate_one]
  rw [h3] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

private theorem stepStar_RetB_tok1 (n : ℕ) (b : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB (b :: L) ((tok1^[n]) W)) [target_tm]⊢* RetB ((b + n) :: L) W := by
  induction n generalizing b W with
  | zero => simp
  | succ n' ih =>
    rw [Function.iterate_succ_apply']
    have s1 := stepPlus_stepStar (step_RetB_tok1 (b :: L) ((tok1^[n']) W))
    have s2 := ih (b + 1) W
    have hadd : b + 1 + n' = b + (n' + 1) := by omega
    rw [inc1_cons] at s1
    rw [hadd] at s2
    exact stepStar_trans s1 s2

private theorem stepStar_RetB_zero_tok1 (n : ℕ) (L : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB (0 :: L) ((tok1^[n]) W)) [target_tm]⊢* RetB (n :: L) W := by
  have h := stepStar_RetB_tok1 n 0 L W
  rwa [Nat.zero_add] at h

private theorem step_RetB_d_tok10_2 (d : ℕ) (M : List ℕ) (W : ListBlank (Fin 2)) :
    (RetB (d :: M) (tok10 (tok10 W))) [target_tm]⊢⁺ RetB (0 :: (d + 2) :: M) W :=
  stepPlus_trans' (step_RetB_tok10 (d :: M) (tok10 W)) (step_RetC_tok10 ((d + 2) :: M) W)

private theorem step_FwdF_nil_retB (W : ListBlank (Fin 2)) :
    (FwdF [] W) [target_tm]⊢⁺ RetB [1] W :=
  stepPlus_trans' (step_FwdF_nil W) (step_RetB_tok1 [0] W)

private theorem wtC_add4_cons (a : ℕ) (L : List ℕ) : wtC ((a + 4) :: L) = wtC (a :: L) := by
  rcases L with _ | ⟨b, L'⟩ <;> simp only [wtC] <;> split_ifs <;> omega

private theorem wtC_zero_cons_ne0 (L : List ℕ) : wtC (0 :: L) ≠ 0 := by
  rcases L with _ | ⟨b, L'⟩ <;> simp [wtC]

private theorem wtC_one_cons_ne0 (L : List ℕ) : wtC (1 :: L) ≠ 0 := by
  rcases L with _ | ⟨b, L'⟩ <;> simp [wtC]

private theorem wtC_three_cons_cons_ne0 (b : ℕ) (L' : List ℕ) : wtC (3 :: b :: L') ≠ 0 := by
  simp [wtC]

private theorem eval_zero (L : List ℕ) (h0 : wtC L = 0) :
    (∀ W, ∃ M, ((FwdA L W) [target_tm]⊢⁺ RetB (0 :: M) W) ∧ wtC M = 0 ∧ elen M = elen L) ∧
    (∀ W, ∃ b M, ((FwdF L W) [target_tm]⊢⁺ RetB (b :: M) W) ∧
      wtC ((b + 2) :: M) = 0 ∧ elen ((b + 2) :: M) = elen L + 1) := by
  induction L with
  | nil =>
    refine ⟨fun W => ⟨[], step_FwdA_nil W, rfl, rfl⟩,
      fun W => ⟨1, [], step_FwdF_nil_retB W, rfl, rfl⟩⟩
  | cons a L' ih =>
    have hF : ∀ W, ∃ b M, ((FwdF (a :: L') W) [target_tm]⊢⁺ RetB (b :: M) W) ∧
        wtC ((b + 2) :: M) = 0 ∧ elen ((b + 2) :: M) = elen (a :: L') + 1 := by
      intro W
      rcases L' with _ | ⟨c, L''⟩
      · have s1 := stepPlus_FwdF_cons a [] W
        have s2 := step_FwdA_nil ((tok1^[a + 2]) W)
        have s3 := stepStar_RetB_zero_tok1 (a + 2) [] W
        refine ⟨a + 2, [], stepPlus_stepStar_stepPlus (stepPlus_trans' s1 s2) s3, ?_, ?_⟩
        · simp only [wtC] at h0 ⊢
          split_ifs at h0 ⊢ <;> omega
        · simp only [elen]; omega
      · have ha2 : a % 4 = 2 := by
          simp only [wtC] at h0; split_ifs at h0 with h <;> omega
        have hL'0 : wtC (c :: L'') = 0 := by
          simp only [wtC, ite_eq_left ha2] at h0; exact h0
        obtain ⟨M, hstepA, hM0, hE⟩ := (ih hL'0).1 ((tok1^[a + 2]) W)
        have s1 := stepPlus_FwdF_cons a (c :: L'') W
        have s3 := stepStar_RetB_zero_tok1 (a + 2) M W
        refine ⟨a + 2, M, stepPlus_stepStar_stepPlus (stepPlus_trans' s1 hstepA) s3, ?_, ?_⟩
        · rcases M with _ | ⟨m, M'⟩
          · simp only [wtC]; split_ifs <;> omega
          · simp only [wtC]; rw [ite_eq_left (by omega)]; exact hM0
        · simp only [elen] at hE ⊢; omega
    have hA : ∀ a : ℕ, wtC (a :: L') = 0 → ∀ W,
        ∃ M, ((FwdA (a :: L') W) [target_tm]⊢⁺ RetB (0 :: M) W) ∧
          wtC M = 0 ∧ elen M = elen (a :: L') := by
      clear hF h0 a
      intro a
      induction a using Nat.strongRecOn with
      | ind a iha =>
        intro h0a W
        rcases a with _ | _ | _ | _ | a'
        · exact absurd h0a (wtC_zero_cons_ne0 L')
        · exact absurd h0a (wtC_one_cons_ne0 L')
        · rcases L' with _ | ⟨c, L''⟩
          · refine ⟨[3], stepPlus_trans' (step_FwdA_2 [] W)
              (stepPlus_trans' (step_FwdF_nil_retB (tok10 (tok10 W)))
                (step_RetB_d_tok10_2 1 [] W)), rfl, rfl⟩
          · have hL'0 : wtC (c :: L'') = 0 := by
              rw [wtC_two_cons] at h0a; exact h0a
            obtain ⟨d, M, hstepF, hdM0, hE⟩ := (ih hL'0).2 (tok10 (tok10 W))
            refine ⟨(d + 2) :: M, stepPlus_trans' (step_FwdA_2 (c :: L'') W)
              (stepPlus_trans' hstepF (step_RetB_d_tok10_2 d M W)), hdM0, ?_⟩
            rw [elen_two_cons]; omega
        · rcases L' with _ | ⟨c, L''⟩
          · exact ⟨[2], step_FwdA_3_retB [] W, rfl, rfl⟩
          · exact absurd h0a (wtC_three_cons_cons_ne0 c L'')
        · have h0a' : wtC (a' :: L') = 0 := by rw [← wtC_add4_cons]; exact h0a
          obtain ⟨M, hstep, hM0, hE⟩ := iha a' (by omega) h0a' (tok10 (tok10 W))
          refine ⟨2 :: M, stepPlus_trans' (step_FwdA_add4 a' L' W)
            (stepPlus_trans' hstep (step_RetB_tok10_2 M W)), ?_, ?_⟩
          · rw [wtC_two_cons]; exact hM0
          · rw [elen_two_cons, elen_add4_cons, hE]
    exact ⟨hA a h0, hF⟩

private theorem step_RetD_enc1_nil (L : List ℕ) :
    (RetD L (enc1 [])) [target_tm]⊢⁺ cfg_AL1 L [1] := by
  unfold RetD cfg_AL1; execute 3

private theorem step_RetD_enc1_cons_halt (L : List ℕ) (c : ℕ) (R'' : List ℕ) :
    (step target_tm (RetD L (enc1 (c :: R'')))).isNone = true := by
  rcases c with _ | c' <;>
  · unfold RetD
    simp only [enc1_zero, enc1_succ, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rfl

private def HaltsFrom (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg, (c [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone

private theorem HaltsFrom.stepPlus {c1 c2 : Cfg (Fin 2) (Fin 6)} (h12 : c1 [target_tm]⊢⁺ c2)
    (h2 : HaltsFrom c2) : HaltsFrom c1 := by
  rcases h2 with ⟨cfg, hstep, hnone⟩
  exact ⟨cfg, stepPlus_trans' h12 hstep, hnone⟩

private theorem HaltsFrom_RetD_tok1 {c : Cfg (Fin 2) (Fin 6)} {L : List ℕ} {W : ListBlank (Fin 2)}
    (h : c [target_tm]⊢⁺ RetD L (tok1 W)) : HaltsFrom c :=
  ⟨RetD L (tok1 W), h, step_RetD_tok1_halt L W⟩

private theorem HaltsFrom_RetD_tok10 {c : Cfg (Fin 2) (Fin 6)} {L : List ℕ} {W : ListBlank (Fin 2)}
    (h : c [target_tm]⊢⁺ RetD L (tok10 W)) : HaltsFrom c :=
  ⟨RetD L (tok10 W), h, step_RetD_tok10_halt L W⟩

private theorem HaltsFrom_RetD_tok1_iter_tok10 {c : Cfg (Fin 2) (Fin 6)} (n : ℕ) {L : List ℕ}
    {W : ListBlank (Fin 2)} (h : c [target_tm]⊢⁺ RetD L ((tok1^[n]) (tok10 W))) :
    HaltsFrom c := by
  rcases n with _ | n'
  · exact HaltsFrom_RetD_tok10 h
  · rw [Function.iterate_succ_apply'] at h
    exact HaltsFrom_RetD_tok1 h

private theorem HaltsFrom_RetD_tok1_succ {c : Cfg (Fin 2) (Fin 6)} (n : ℕ) {L : List ℕ}
    {W : ListBlank (Fin 2)} (h : c [target_tm]⊢⁺ RetD L ((tok1^[n + 1]) W)) :
    HaltsFrom c := by
  rw [Function.iterate_succ_apply'] at h
  exact HaltsFrom_RetD_tok1 h

private theorem step_RetE_tok1_succ {c : Cfg (Fin 2) (Fin 6)} (n : ℕ) (L : List ℕ)
    (W : ListBlank (Fin 2)) (h : c [target_tm]⊢⁺ RetE L ((tok1^[n + 1]) W)) :
    c [target_tm]⊢⁺ RetB (inc1_2 L) ((tok1^[n]) W) := by
  rw [Function.iterate_succ_apply'] at h
  exact stepPlus_trans' h (step_RetE_tok1 L ((tok1^[n]) W))

/-- Intrinsic colexicographic rank vector `rvec` and order `ColexLt` for this machine. -/
private def rvec : List ℕ → List ℕ
  | [] => [0, 0]
  | [a] => if a % 4 = 1 then [0, 1] else if a % 4 = 0 then [1, 0] else [0, 0]
  | a :: b :: L =>
    if a % 4 = 2 then rvec (b :: L)
    else if a % 4 = 0 then inc1 (rvec (b :: L))
    else 0 :: elen (b :: L) :: rvec (b :: L)

private def ColexLt : List ℕ → List ℕ → Prop
  | [], _ :: _ => True
  | a :: xs, b :: ys => ColexLt xs ys ∨ (xs = ys ∧ a < b)
  | _, _ => False

private def ColexLe (xs ys : List ℕ) : Prop :=
  ColexLt xs ys ∨ xs = ys

private def GoodB (M L : List ℕ) : Prop :=
  ColexLe (rvec M) (rvec L)

private def GoodC (M L : List ℕ) : Prop :=
  ColexLt (rvec M) (rvec L)

private def StrongLt (M L : List ℕ) : Prop :=
  ∀ d, GoodC (d :: M) L

private theorem acc_colex_cons {ys : List ℕ} (hys : Acc ColexLt ys) : ∀ b,
  Acc ColexLt (b :: ys) := by
  induction hys with
  | intro ys _ ih_ys =>
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih_b =>
      refine Acc.intro (b :: ys) (fun z h => ?_)
      rcases z with _ | ⟨a, xs⟩
      · exact Acc.intro [] (fun w hw => by cases w <;> cases hw)
      · rcases h with hlt | ⟨rfl, hab⟩
        · exact ih_ys xs hlt a
        · exact ih_b a hab

private theorem acc_ColexLt (ys : List ℕ) : Acc ColexLt ys := by
  induction ys with
  | nil => exact Acc.intro [] (fun z h => by cases z <;> cases h)
  | cons b ys ih => exact acc_colex_cons ih b

private theorem colexLt_trans {xs ys zs : List ℕ} (h1 : ColexLt xs ys) (h2 : ColexLt ys zs) :
    ColexLt xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    rcases ys with _ | ⟨b, ys⟩; · cases h1
    rcases zs with _ | ⟨c, zs⟩; · cases h2
    trivial
  | cons a xs ih =>
    rcases ys with _ | ⟨b, ys⟩; · cases h1
    rcases zs with _ | ⟨c, zs⟩; · cases h2
    rcases h1 with h1 | ⟨rfl, hab⟩ <;> rcases h2 with h2 | ⟨rfl, hbc⟩
    · exact Or.inl (ih h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, by omega⟩

private theorem colexLt_of_lt_of_le {xs ys zs : List ℕ} (h1 : ColexLt xs ys) (h2 : ColexLe ys zs) :
    ColexLt xs zs := by
  rcases h2 with h2 | rfl
  · exact colexLt_trans h1 h2
  · exact h1

private theorem colexLt_of_le_of_lt {xs ys zs : List ℕ} (h1 : ColexLe xs ys) (h2 : ColexLt ys zs) :
    ColexLt xs zs := by
  rcases h1 with h1 | rfl
  · exact colexLt_trans h1 h2
  · exact h2

private theorem colexLe_trans {xs ys zs : List ℕ} (h1 : ColexLe xs ys) (h2 : ColexLe ys zs) :
    ColexLe xs zs := by
  rcases h1 with h1 | rfl
  · exact Or.inl (colexLt_of_lt_of_le h1 h2)
  · exact h2

private theorem colexLt_of_length_lt {xs ys : List ℕ} (h : xs.length < ys.length) : ColexLt xs ys :=
  by
  induction xs generalizing ys with
  | nil =>
    rcases ys with _ | ⟨b, ys⟩
    · simp at h
    · trivial
  | cons a xs ih =>
    rcases ys with _ | ⟨b, ys⟩
    · simp at h
    · simp only [List.length_cons] at h
      exact Or.inl (ih (by omega))

private theorem length_le_of_colexLt {xs ys : List ℕ} (h : ColexLt xs ys) : xs.length ≤ ys.length :=
  by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rcases ys with _ | ⟨b, ys⟩
    · cases h
    · simp only [List.length_cons]
      rcases h with h | ⟨rfl, _⟩
      · exact Nat.succ_le_succ (ih h)
      · exact Nat.le_refl _

private theorem rvec_exists_cons (L : List ℕ) : ∃ x y xs, rvec L = x :: y :: xs := by
  induction L with
  | nil => exact ⟨0, 0, [], rfl⟩
  | cons a L' ih =>
    rcases L' with _ | ⟨b, L''⟩
    · simp only [rvec]
      split_ifs
      · exact ⟨0, 1, [], rfl⟩
      · exact ⟨1, 0, [], rfl⟩
      · exact ⟨0, 0, [], rfl⟩
    · obtain ⟨x, y, xs, h⟩ := ih
      simp only [rvec]
      split_ifs
      · exact ⟨x, y, xs, h⟩
      · rw [h]; exact ⟨x + 1, y, xs, rfl⟩
      · exact ⟨0, elen (b :: L''), rvec (b :: L''), rfl⟩

private theorem length_inc1_rvec (L : List ℕ) : (inc1 (rvec L)).length = (rvec L).length := by
  obtain ⟨x, y, xs, h⟩ := rvec_exists_cons L
  rw [h]
  rfl

private theorem length_rvec_ge_two (L : List ℕ) : 2 ≤ (rvec L).length := by
  obtain ⟨x, y, xs, h⟩ := rvec_exists_cons L
  rw [h]
  simp

private theorem length_rvec_singleton (a : ℕ) : (rvec [a]).length = 2 := by
  simp only [rvec]
  split_ifs <;> rfl

private theorem rvec_eq_zero_of_wtC_zero {L : List ℕ} (h0 : wtC L = 0) : rvec L = [0, 0] := by
  induction L with
  | nil => rfl
  | cons a L' ih =>
    rcases L' with _ | ⟨b, L''⟩
    · simp only [wtC] at h0
      have ha : a % 4 = 2 ∨ a % 4 = 3 := by
        split_ifs at h0 with h
        exact h
      have h1 : ¬(a % 4 = 1) := by omega
      have h0' : ¬(a % 4 = 0) := by omega
      simp only [rvec, ite_eq_right h1, ite_eq_right h0']
    · have ha2 : a % 4 = 2 := by
        simp only [wtC] at h0
        split_ifs at h0 <;> omega
      have hb0 : wtC (b :: L'') = 0 := by
        simp only [wtC, ite_eq_left ha2] at h0
        exact h0
      simp only [rvec, ite_eq_left ha2]
      exact ih hb0

private theorem colexLe_zero_two (L : List ℕ) : ColexLe [0, 0] (rvec L) := by
  obtain ⟨x, y, xs, h⟩ := rvec_exists_cons L
  rw [h]
  rcases xs with _ | ⟨z, zs⟩
  · by_cases hy : y = 0
    · subst hy
      by_cases hx : x = 0
      · subst hx; exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨rfl, by omega⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨rfl, by omega⟩))
  · exact Or.inl (Or.inl (Or.inl trivial))

private theorem goodB_of_wtC_zero {M : List ℕ} (h0 : wtC M = 0) (L : List ℕ) : GoodB M L := by
  unfold GoodB
  rw [rvec_eq_zero_of_wtC_zero h0]
  exact colexLe_zero_two L

private theorem add4_mod4 (a : ℕ) : (a + 4) % 4 = a % 4 := by omega

private theorem rvec_mod4_eq_2 {a : ℕ} (L : List ℕ) (ha : a % 4 = 2) : rvec (a :: L) = rvec L := by
  rcases L with _ | ⟨b, L'⟩
  · simp only [rvec, ha]; decide
  · simp only [rvec, ite_eq_left ha]

private theorem rvec_mod4_eq_0 {a : ℕ} (L : List ℕ) (ha : a % 4 = 0) : rvec (a :: L) = inc1 (rvec
  L) := by
  rcases L with _ | ⟨b, L'⟩
  · simp only [rvec, ha]; decide
  · have ha2 : a % 4 ≠ 2 := by omega
    simp only [rvec, ite_eq_right ha2, ite_eq_left ha]

private theorem rvec_add4_cons (a : ℕ) (L : List ℕ) : rvec ((a + 4) :: L) = rvec (a :: L) := by
  rcases L with _ | ⟨b, L'⟩ <;> simp only [rvec, add4_mod4]

private theorem colexLt_inc1_iff (a b : ℕ) (xs ys : List ℕ) :
    ColexLt (a :: xs) (inc1 (b :: ys)) ↔ ColexLe (a :: xs) (b :: ys) := by
  simp only [inc1, ColexLt, ColexLe, List.cons.injEq]
  constructor
  · rintro (h | ⟨rfl, hab⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
      · exact Or.inr ⟨rfl, rfl⟩
  · rintro ((h | ⟨rfl, hab⟩) | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩

private theorem colexLe_inc1_iff (a b : ℕ) (xs ys : List ℕ) :
    ColexLe (inc1 (a :: xs)) (b :: ys) ↔ ColexLt (a :: xs) (b :: ys) := by
  simp only [inc1, ColexLt, ColexLe, List.cons.injEq]
  constructor
  · rintro ((h | ⟨rfl, hab⟩) | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  · rintro (h | ⟨rfl, hab⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_eq_of_le hab with hlt | heq
      · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
      · exact Or.inr ⟨heq, rfl⟩

private theorem colexLt_inc1_inc1_iff (a b : ℕ) (xs ys : List ℕ) :
    ColexLt (inc1 (a :: xs)) (inc1 (b :: ys)) ↔ ColexLt (a :: xs) (b :: ys) := by
  simp only [inc1, ColexLt]
  constructor <;>
  · rintro (h | ⟨rfl, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩

private theorem colexLt_self_inc1 (a : ℕ) (xs : List ℕ) : ColexLt (a :: xs) (inc1 (a :: xs)) :=
  Or.inr ⟨rfl, by omega⟩

private theorem goodC_iff_goodB_of_mod4_eq_0 {a : ℕ} (M L : List ℕ) (ha : a % 4 = 0) :
    GoodC M (a :: L) ↔ GoodB M L := by
  unfold GoodC GoodB
  rw [rvec_mod4_eq_0 L ha]
  obtain ⟨x, y, xs, hM⟩ := rvec_exists_cons M
  obtain ⟨u, v, ys, hL⟩ := rvec_exists_cons L
  rw [hM, hL]
  exact colexLt_inc1_iff x u (y :: xs) (v :: ys)

private theorem goodB_cons_of_goodC_of_mod4_eq_0 {a : ℕ} {M L : List ℕ} (ha : a % 4 = 0)
    (h : GoodC M L) : GoodB (a :: M) L := by
  unfold GoodB GoodC at *
  rw [rvec_mod4_eq_0 M ha]
  obtain ⟨x, y, xs, hM⟩ := rvec_exists_cons M
  obtain ⟨u, v, ys, hL⟩ := rvec_exists_cons L
  rw [hM, hL] at h ⊢
  exact (colexLe_inc1_iff x u (y :: xs) (v :: ys)).mpr h

private theorem goodB_cons_of_goodC_even {d : ℕ} {M L : List ℕ} (heven : d % 2 = 0)
    (h : GoodC M L) : GoodB (d :: M) L := by
  have h4 : d % 4 = 2 ∨ d % 4 = 0 := by omega
  rcases h4 with h2 | h0
  · unfold GoodB; rw [rvec_mod4_eq_2 M h2]; exact Or.inl h
  · exact goodB_cons_of_goodC_of_mod4_eq_0 h0 h

private theorem goodC_imp_goodB {M L : List ℕ} (h : GoodC M L) : GoodB M L := Or.inl h

private theorem goodB_trans {M1 M2 M3 : List ℕ} (h12 : GoodB M1 M2) (h23 : GoodB M2 M3) :
    GoodB M1 M3 := colexLe_trans h12 h23

private theorem goodC_of_goodC_of_goodB {M1 M2 M3 : List ℕ} (h12 : GoodC M1 M2) (h23 : GoodB M2 M3)
  :
    GoodC M1 M3 := colexLt_of_lt_of_le h12 h23

private theorem goodC_of_goodB_of_goodC {M1 M2 M3 : List ℕ} (h12 : GoodB M1 M2) (h23 : GoodC M2 M3)
  :
    GoodC M1 M3 := colexLt_of_le_of_lt h12 h23

private theorem strongLt_of_strongLt_of_goodB {M L1 L2 : List ℕ} (h1 : StrongLt M L1) (h2 : GoodB
  L1 L2) :
    StrongLt M L2 :=
  fun d => goodC_of_goodC_of_goodB (h1 d) h2

private theorem goodB_tail_cons (a : ℕ) (L : List ℕ) : GoodB L (a :: L) := by
  rcases L with _ | ⟨b, L'⟩
  · exact goodB_of_wtC_zero rfl [a]
  · unfold GoodB
    simp only [rvec]
    split_ifs with h2 h0
    · exact Or.inr rfl
    · obtain ⟨x, y, xs, h⟩ := rvec_exists_cons (b :: L')
      rw [h]
      exact Or.inl (colexLt_self_inc1 x (y :: xs))
    · refine Or.inl (colexLt_of_length_lt ?_)
      simp

private theorem goodB_of_strongLt {M L : List ℕ} (h : StrongLt M L) : GoodB M L :=
  goodB_trans (goodB_tail_cons 2 M) (goodC_imp_goodB (h 2))

private theorem strongLt_of_goodC_odd {a : ℕ} {M Lp : List ℕ} (hodd : a % 2 = 1) (hpos : wtC Lp > 0)
    (h : GoodC M Lp) : StrongLt M (a :: Lp) := by
  intro d
  rcases Lp with _ | ⟨c, L''⟩
  · simp [wtC] at hpos
  · have ha2 : a % 4 ≠ 2 := by omega
    have ha0 : a % 4 ≠ 0 := by omega
    unfold GoodC at h ⊢
    simp only [rvec, ite_eq_right ha2, ite_eq_right ha0]
    have hlenM : (rvec M).length ≤ (rvec (c :: L'')).length := length_le_of_colexLt h
    rcases M with _ | ⟨m, M'⟩
    · refine colexLt_of_length_lt ?_
      have hge := length_rvec_ge_two (c :: L'')
      rw [length_rvec_singleton]
      simp only [List.length_cons]
      omega
    · simp only [rvec]
      split_ifs with hd2 hd0
      · refine colexLt_of_length_lt ?_
        simp only [List.length_cons]
        omega
      · refine colexLt_of_length_lt ?_
        rw [length_inc1_rvec]
        simp only [List.length_cons]
        omega
      · exact Or.inl (Or.inl h)

private theorem goodC_add4_cons_of_goodC {a : ℕ} {M Lp : List ℕ} (hpos : wtC Lp > 0)
    (h : GoodC M Lp) : GoodC ((a + 4) :: M) (a :: Lp) := by
  by_cases hodd : a % 2 = 1
  · exact strongLt_of_goodC_odd hodd hpos h (a + 4)
  · have h4 : a % 4 = 2 ∨ a % 4 = 0 := by omega
    rcases h4 with h2 | h0
    · unfold GoodC at h ⊢
      rw [rvec_add4_cons, rvec_mod4_eq_2 M h2, rvec_mod4_eq_2 Lp h2]
      exact h
    · unfold GoodC at h ⊢
      rw [rvec_add4_cons, rvec_mod4_eq_0 M h0, rvec_mod4_eq_0 Lp h0]
      obtain ⟨x, y, xs, hM⟩ := rvec_exists_cons M
      obtain ⟨u, v, ys, hL⟩ := rvec_exists_cons Lp
      rw [hM, hL] at h ⊢
      exact (colexLt_inc1_inc1_iff x u (y :: xs) (v :: ys)).mpr h

private theorem rvec_eq_of_wtC_zero_elen_eq (a : ℕ) {M Lp : List ℕ} (hM0 : wtC M = 0) (hL0 : wtC Lp
  = 0)
    (hE : elen M = elen Lp) : rvec ((a + 4) :: M) = rvec (a :: Lp) := by
  rw [rvec_add4_cons]
  rcases M with _ | ⟨m, M'⟩ <;> rcases Lp with _ | ⟨c, L''⟩
  · rfl
  · simp only [elen] at hE; omega
  · simp only [elen] at hE; omega
  · have hm : rvec (m :: M') = [0, 0] := rvec_eq_zero_of_wtC_zero hM0
    have hc : rvec (c :: L'') = [0, 0] := rvec_eq_zero_of_wtC_zero hL0
    simp only [rvec, hm, hc, hE]

private theorem goodC_inc1_3_one (L' : List ℕ) : GoodC (inc1_3 L') (1 :: L') := by
  unfold GoodC
  rcases L' with _ | ⟨b, _ | ⟨c, L3⟩⟩
  · exact Or.inl (Or.inr ⟨rfl, by decide⟩)
  · refine colexLt_of_length_lt ?_
    simp only [inc1_3, inc1_2, inc1]
    rw [length_rvec_singleton]
    have hge := length_rvec_ge_two [b]
    rw [rvec]
    simp only [show ¬(1 % 4 = 2) by decide, show ¬(1 % 4 = 0) by decide, ite_false,
      List.length_cons]
    omega
  · change ColexLt (rvec ((b + 1 + 1 + 1) :: c :: L3)) (rvec (1 :: b :: c :: L3))
    simp only [rvec, show ¬(1 % 4 = 2) by decide,
      show ¬(1 % 4 = 0) by decide, ite_false]
    have h4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases h4 with hb0 | hb1 | hb2 | hb3
    · have hb32 : ¬((b + 1 + 1 + 1) % 4 = 2) := by omega
      have hb30 : ¬((b + 1 + 1 + 1) % 4 = 0) := by omega
      have hb2 : ¬(b % 4 = 2) := by omega
      simp only [ite_eq_right hb32, ite_eq_right hb30, ite_eq_right hb2, ite_eq_left hb0]
      obtain ⟨x, y, xs, h⟩ := rvec_exists_cons (c :: L3)
      rw [h]
      exact Or.inl (Or.inl (colexLt_self_inc1 x (y :: xs)))
    · have hb32 : ¬((b + 1 + 1 + 1) % 4 = 2) := by omega
      have hb30 : (b + 1 + 1 + 1) % 4 = 0 := by omega
      have hb2 : ¬(b % 4 = 2) := by omega
      have hb0 : ¬(b % 4 = 0) := by omega
      simp only [ite_eq_right hb32, ite_eq_left hb30, ite_eq_right hb2, ite_eq_right hb0]
      refine colexLt_of_length_lt ?_
      rw [length_inc1_rvec]
      simp only [List.length_cons]
      omega
    · have hb32 : ¬((b + 1 + 1 + 1) % 4 = 2) := by omega
      have hb30 : ¬((b + 1 + 1 + 1) % 4 = 0) := by omega
      simp only [ite_eq_right hb32, ite_eq_right hb30, ite_eq_left hb2]
      exact Or.inl (Or.inr ⟨rfl, by simp only [elen]; omega⟩)
    · have hb32 : (b + 1 + 1 + 1) % 4 = 2 := by omega
      have hb2 : ¬(b % 4 = 2) := by omega
      have hb0 : ¬(b % 4 = 0) := by omega
      simp only [ite_eq_left hb32, ite_eq_right hb2, ite_eq_right hb0]
      refine colexLt_of_length_lt ?_
      simp only [List.length_cons]
      omega

private theorem goodC_inc1_3_three (b : ℕ) (L'' : List ℕ) : GoodC (inc1_3 (b :: L'')) (3 :: b ::
  L'') := by
  have h1 := goodC_inc1_3_one (b :: L'')
  unfold GoodC at h1 ⊢
  have hr : rvec (3 :: b :: L'') = rvec (1 :: b :: L'') := rfl
  rw [hr]
  exact h1

private def GoodBA (M L : List ℕ) : Prop :=
  GoodC M L ∨ (rvec M = rvec L ∧ elen M ≤ elen L)

private def GoodBF (M L : List ℕ) : Prop :=
  GoodC M L ∨ (rvec M = rvec L ∧ elen M ≤ elen L + 1)

private theorem goodC_imp_goodBA {M L : List ℕ} (h : GoodC M L) : GoodBA M L := Or.inl h

private theorem goodC_imp_goodBF {M L : List ℕ} (h : GoodC M L) : GoodBF M L := Or.inl h

private theorem goodBA_imp_goodB {M L : List ℕ} (h : GoodBA M L) : GoodB M L := by
  rcases h with hC | ⟨hrv, _⟩
  · exact Or.inl hC
  · exact Or.inr hrv

private theorem goodBF_imp_goodB {M L : List ℕ} (h : GoodBF M L) : GoodB M L := by
  rcases h with hC | ⟨hrv, _⟩
  · exact Or.inl hC
  · exact Or.inr hrv

private theorem goodBA_two_of_goodBF {M Lp : List ℕ} (h : GoodBF M Lp) : GoodBA M (2 :: Lp) := by
  rcases h with hC | ⟨hrv, hE⟩
  · left
    unfold GoodC at hC ⊢
    rw [rvec_mod4_eq_2 Lp rfl]
    exact hC
  · right
    rw [rvec_mod4_eq_2 Lp rfl, elen_two_cons]
    exact ⟨hrv, by omega⟩

private theorem goodBA_two_add4 {a : ℕ} {M Lp : List ℕ} (h : GoodBA M (a :: Lp)) :
    GoodBA (2 :: M) ((a + 4) :: Lp) := by
  rcases h with hC | ⟨hrv, hE⟩
  · left
    unfold GoodC at hC ⊢
    rw [rvec_mod4_eq_2 M rfl, rvec_add4_cons]
    exact hC
  · right
    rw [rvec_mod4_eq_2 M rfl, rvec_add4_cons, elen_two_cons, elen_add4_cons]
    exact ⟨hrv, by omega⟩

private theorem goodBF_add4_cons_of_goodBA {a : ℕ} {M Lp : List ℕ} (hpos : wtC Lp > 0)
    (h : GoodBA M Lp) : GoodBF ((a + 4) :: M) (a :: Lp) := by
  rcases h with hC | ⟨hrv, hE⟩
  · exact Or.inl (goodC_add4_cons_of_goodC hpos hC)
  · have hE4 : elen ((a + 4) :: M) ≤ elen (a :: Lp) + 1 := by
      simp only [elen]
      omega
    by_cases hodd : a % 2 = 1
    · rcases Lp with _ | ⟨c, L''⟩
      · simp [wtC] at hpos
      · rcases M with _ | ⟨m, M'⟩
        · left
          unfold GoodC
          have ha2 : a % 4 ≠ 2 := by omega
          have ha0 : a % 4 ≠ 0 := by omega
          have hge := length_rvec_ge_two (c :: L'')
          refine colexLt_of_length_lt ?_
          simp only [rvec, ite_eq_right ha2, ite_eq_right ha0]
          split_ifs <;> simp <;> omega
        · rcases Nat.lt_or_eq_of_le hE with hlt | heq
          · left
            unfold GoodC
            rw [rvec_add4_cons]
            have ha2 : a % 4 ≠ 2 := by omega
            have ha0 : a % 4 ≠ 0 := by omega
            simp only [rvec, ite_eq_right ha2, ite_eq_right ha0]
            exact Or.inl (Or.inr ⟨hrv, hlt⟩)
          · right
            refine ⟨?_, hE4⟩
            rw [rvec_add4_cons]
            have ha2 : a % 4 ≠ 2 := by omega
            have ha0 : a % 4 ≠ 0 := by omega
            simp only [rvec, ite_eq_right ha2, ite_eq_right ha0, hrv, heq]
    · have h4 : a % 4 = 2 ∨ a % 4 = 0 := by omega
      right
      refine ⟨?_, hE4⟩
      rcases h4 with h2 | h0
      · rw [rvec_add4_cons, rvec_mod4_eq_2 M h2, rvec_mod4_eq_2 Lp h2, hrv]
      · rw [rvec_add4_cons, rvec_mod4_eq_0 M h0, rvec_mod4_eq_0 Lp h0, hrv]

private def OutA (L : List ℕ) (W : ListBlank (Fin 2)) : Prop :=
  HaltsFrom (FwdA L W) ∨
  (∃ b M, ((FwdA L W) [target_tm]⊢⁺ RetB (b :: M) W) ∧ ((b = 0 ∧ GoodBA M L) ∨ StrongLt M L)) ∨
  (∃ M, ((FwdA L W) [target_tm]⊢⁺ RetC M W) ∧ GoodC M L) ∨
  (∃ d M, ((FwdA L W) [target_tm]⊢⁺ RetD (d :: M) W) ∧ StrongLt M L) ∨
  (∃ d M, ((FwdA L W) [target_tm]⊢⁺ RetE (d :: M) W) ∧ StrongLt M L)

private def OutTok10 (L : List ℕ) (W : ListBlank (Fin 2)) : Prop :=
  HaltsFrom (FwdF L (tok10 W)) ∨
  (∃ b M, ((FwdF L (tok10 W)) [target_tm]⊢⁺ RetB (b :: M) W) ∧
    ((b = 0 ∧ GoodC M L) ∨ StrongLt M L)) ∨
  (∃ M, ((FwdF L (tok10 W)) [target_tm]⊢⁺ RetC M W) ∧ GoodBF M L) ∨
  (∃ d M, ((FwdF L (tok10 W)) [target_tm]⊢⁺ RetD (d :: M) W) ∧ StrongLt M L) ∨
  (∃ d M, ((FwdF L (tok10 W)) [target_tm]⊢⁺ RetE (d :: M) W) ∧ StrongLt M L)

private theorem outTok10_stepPlus_mono_goodC {X L : List ℕ} {W : ListBlank (Fin 2)}
    (hstep : (FwdF L (tok10 W)) [target_tm]⊢⁺ FwdF X (tok10 W))
    (hG : GoodC X L) (hOut : OutTok10 X W) : OutTok10 L W := by
  have hGB : GoodB X L := goodC_imp_goodB hG
  rcases hOut with hH | ⟨b, M, hs, hB⟩ | ⟨M, hs, hC⟩ | ⟨d, M, hs, hD⟩ | ⟨d, M, hs, hE⟩
  · exact Or.inl (HaltsFrom.stepPlus hstep hH)
  · refine Or.inr (Or.inl ⟨b, M, stepPlus_trans' hstep hs, ?_⟩)
    rcases hB with ⟨rfl, hGM⟩ | hSL
    · exact Or.inl ⟨rfl, goodC_of_goodC_of_goodB hGM hGB⟩
    · exact Or.inr (strongLt_of_strongLt_of_goodB hSL hGB)
  · exact Or.inr (Or.inr (Or.inl ⟨M, stepPlus_trans' hstep hs,
      goodC_imp_goodBF (goodC_of_goodB_of_goodC (goodBF_imp_goodB hC) hG)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, M, stepPlus_trans' hstep hs,
      strongLt_of_strongLt_of_goodB hD hGB⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, M, stepPlus_trans' hstep hs,
      strongLt_of_strongLt_of_goodB hE hGB⟩)))

private theorem eval_AF (L : List ℕ) (hpos : wtC L > 0) :
    (∀ W, OutA L W) ∧ (∀ W, OutTok10 L W) := by
  have hmain : ∀ v, Acc ColexLt v → ∀ L : List ℕ, rvec L = v → wtC L > 0 →
      (∀ W, OutA L W) ∧ (∀ W, OutTok10 L W) := by
    intro v hv
    induction hv with
    | intro v _ ih_acc =>
      intro L hrv hpos
      induction L with
      | nil => simp [wtC] at hpos
      | cons a Lp ih_L =>
        have ih_sub : ∀ M : List ℕ, GoodC M (a :: Lp) → wtC M > 0 →
            (∀ W, OutA M W) ∧ (∀ W, OutTok10 M W) := by
          intro M hGM hMpos
          exact ih_acc (rvec M) ( hrv ▸ hGM ) M rfl hMpos
        have ih_Lp : wtC Lp > 0 → (∀ W, OutA Lp W) ∧ (∀ W, OutTok10 Lp W) := by
          intro hLp_pos
          rcases goodB_tail_cons a Lp with hlt | heq
          · exact ih_sub Lp hlt hLp_pos
          · exact ih_L (hrv ▸ heq) hLp_pos
        have hF : ∀ W, OutTok10 (a :: Lp) W := by
          intro W
          have s_in := stepPlus_FwdF_cons a Lp (tok10 W)
          by_cases hLp0 : wtC Lp = 0
          · obtain ⟨M, sA, hM0, hE⟩ := (eval_zero Lp hLp0).1 ((tok1^[a + 2]) (tok10 W))
            have sB := stepStar_RetB_zero_tok1 (a + 2) M (tok10 W)
            have sC := step_RetB_tok10 ((a + 2) :: M) W
            have s_all : (FwdF (a :: Lp) (tok10 W)) [target_tm]⊢⁺ RetC ((a + 4) :: M) W :=
              stepPlus_trans' (stepPlus_stepStar_stepPlus (stepPlus_trans' s_in sA) sB) sC
            refine Or.inr (Or.inr (Or.inl ⟨(a + 4) :: M, s_all, ?_⟩))
            right
            refine ⟨rvec_eq_of_wtC_zero_elen_eq a hM0 hLp0 hE, ?_⟩
            simp only [elen, hE]
            omega
          · have hLp_pos : wtC Lp > 0 := Nat.pos_of_ne_zero hLp0
            have hGLp : GoodB Lp (a :: Lp) := goodB_tail_cons a Lp
            rcases (ih_Lp hLp_pos).1 ((tok1^[a + 2]) (tok10 W)) with
              hH | ⟨b, M, sA, hB⟩ | ⟨M, sA, hGM⟩ | ⟨d, M, sA, _⟩ | ⟨d, M, sA, hSL⟩
            · exact Or.inl (HaltsFrom.stepPlus s_in hH)
            · have sB := stepStar_RetB_tok1 (a + 2) b M (tok10 W)
              have sC := step_RetB_tok10 ((b + (a + 2)) :: M) W
              have s_all :=
                stepPlus_trans' (stepPlus_stepStar_stepPlus (stepPlus_trans' s_in sA) sB) sC
              refine Or.inr (Or.inr (Or.inl ⟨(b + (a + 2) + 2) :: M, s_all, ?_⟩))
              rcases hB with ⟨rfl, hGM⟩ | hSL
              · have heq : 0 + (a + 2) + 2 = a + 4 := by omega
                rw [heq]
                exact goodBF_add4_cons_of_goodBA hLp_pos hGM
              · exact goodC_imp_goodBF (goodC_of_goodC_of_goodB (hSL (b + (a + 2) + 2)) hGLp)
            · have hdrain : ∀ n : ℕ, ∀ M : List ℕ, n % 2 = (a + 2) % 2 → GoodC M Lp →
                  ((FwdF (a :: Lp) (tok10 W)) [target_tm]⊢⁺ RetC M ((tok1^[n]) (tok10 W))) →
                  OutTok10 (a :: Lp) W := by
                intro n
                induction n using Nat.strongRecOn with
                | ind n ihn =>
                  intro M hpar hGM hstepC
                  rcases n with _ | _ | n'
                  · refine Or.inr (Or.inl ⟨0, M, stepPlus_trans' hstepC (step_RetC_tok10 M W),
                      Or.inl ⟨rfl, goodC_of_goodC_of_goodB hGM hGLp⟩⟩)
                  · have hodd : a % 2 = 1 := by omega
                    have s1 : (RetC M (tok1 (tok10 W))) [target_tm]⊢⁺ FwdF M (tok10 (tok0 W)) :=
                      stepPlus_trans' (step_RetC_tok1 M (tok10 W)) (step_RetA_tok1 M (tok0 W))
                    have s_to_F := stepPlus_trans' hstepC s1
                    by_cases hM0 : wtC M = 0
                    · obtain ⟨b, M1, sF, hM1_0, _⟩ := (eval_zero M hM0).2 (tok10 (tok0 W))
                      have sC0 := step_RetB_tok10 (b :: M1) (tok0 W)
                      have sD0 := step_RetC_tok0 ((b + 2) :: M1) W
                      have s_all :=
                        stepPlus_trans' s_to_F (stepPlus_trans' sF (stepPlus_trans' sC0 sD0))
                      have hM1_wt0 : wtC M1 = 0 := by
                        rcases M1 with _ | ⟨m1, M1'⟩
                        · rfl
                        · simp only [wtC] at hM1_0
                          split_ifs at hM1_0 with h2
                          · exact hM1_0
                          · omega
                          · omega
                          · omega
                      have hGM1 : GoodC M1 Lp :=
                        goodC_of_goodB_of_goodC (goodB_of_wtC_zero hM1_wt0 M) hGM
                      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b + 3, M1, s_all,
                        strongLt_of_goodC_odd hodd hLp_pos hGM1⟩)))
                    · have hMpos : wtC M > 0 := Nat.pos_of_ne_zero hM0
                      have hGMa : GoodC M (a :: Lp) := goodC_of_goodC_of_goodB hGM hGLp
                      rcases (ih_sub M hGMa hMpos).2 (tok0 W) with
                        hH | ⟨b, M1, sF, hB1⟩ | ⟨M1, sF, hC1⟩ | ⟨d, M1, sF, hD1⟩ | ⟨d, M1, sF, hE1⟩
                      · exact Or.inl (HaltsFrom.stepPlus s_to_F hH)
                      · have s_all :=
                          stepPlus_trans' s_to_F (stepPlus_trans' sF (step_RetB_tok0 (b :: M1) W))
                        have hBM1 : GoodB M1 M := by
                          rcases hB1 with ⟨_, hC⟩ | hS
                          · exact goodC_imp_goodB hC
                          · exact goodB_of_strongLt hS
                        have hSL1 :=
                          strongLt_of_goodC_odd hodd hLp_pos (goodC_of_goodB_of_goodC hBM1 hGM)
                        exact Or.inr (Or.inr (Or.inl
                          ⟨(b + 1) :: M1, s_all, goodC_imp_goodBF (hSL1 (b + 1))⟩))
                      · have s_all :=
                          stepPlus_trans' s_to_F (stepPlus_trans' sF (step_RetC_tok0 M1 W))
                        have hBM1 : GoodB M1 M := goodBF_imp_goodB hC1
                        rcases M1 with _ | ⟨d, M2⟩
                        · have hSL2 :=
                            strongLt_of_goodC_odd hodd hLp_pos (goodC_of_goodB_of_goodC hBM1 hGM)
                          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, [], s_all, hSL2⟩)))
                        · have hBM2 : GoodB M2 M := goodB_trans (goodB_tail_cons d M2) hBM1
                          have hSL2 :=
                            strongLt_of_goodC_odd hodd hLp_pos (goodC_of_goodB_of_goodC hBM2 hGM)
                          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d + 1, M2, s_all, hSL2⟩)))
                      · have s_all :=
                          stepPlus_trans' s_to_F (stepPlus_trans' sF (step_RetD_tok0 (d :: M1) W))
                        have hSL1 := strongLt_of_goodC_odd hodd hLp_pos
                          (goodC_of_goodB_of_goodC (goodB_of_strongLt hD1) hGM)
                        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, M1, s_all, hSL1⟩)))
                      · have s_to_A :=
                          stepPlus_trans' s_to_F (stepPlus_trans' sF (step_RetE_tok0 (d :: M1) W))
                        have hGN : GoodC (d :: M1) Lp := colexLt_trans (hE1 d) hGM
                        by_cases hN0 : wtC (d :: M1) = 0
                        · obtain ⟨N1, sA2, hN1_0, _⟩ := (eval_zero (d :: M1) hN0).1 (tok1 (tok1 W))
                          have sB2 := stepStar_RetB_zero_tok1 2 N1 W
                          have s_all := stepPlus_stepStar_stepPlus (stepPlus_trans' s_to_A sA2) sB2
                          have hGN1 : GoodC N1 Lp :=
                            goodC_of_goodB_of_goodC (goodB_of_wtC_zero hN1_0 (d :: M1)) hGN
                          exact Or.inr (Or.inl ⟨2, N1, s_all,
                            Or.inr (strongLt_of_goodC_odd hodd hLp_pos hGN1)⟩)
                        · have hNpos : wtC (d :: M1) > 0 := Nat.pos_of_ne_zero hN0
                          have hGNa : GoodC (d :: M1) (a :: Lp) := goodC_of_goodC_of_goodB hGN hGLp
                          rcases (ih_sub (d :: M1) hGNa hNpos).1 (tok1 (tok1 W)) with
                            hH2 | ⟨b2, N1, sA2, hB2⟩ | ⟨N1, sA2, hC2⟩ | ⟨e, N1, sA2, _⟩ |
                              ⟨e, N1, sA2, hE2⟩
                          · exact Or.inl (HaltsFrom.stepPlus s_to_A hH2)
                          · have sB2 := stepStar_RetB_tok1 2 b2 N1 W
                            have s_all :=
                              stepPlus_stepStar_stepPlus (stepPlus_trans' s_to_A sA2) sB2
                            have hBN1 : GoodB N1 (d :: M1) := by
                              rcases hB2 with ⟨_, hBA⟩ | hS
                              · exact goodBA_imp_goodB hBA
                              · exact goodB_of_strongLt hS
                            have hGN1 : GoodC N1 Lp := goodC_of_goodB_of_goodC hBN1 hGN
                            exact Or.inr (Or.inl ⟨b2 + 2, N1, s_all,
                              Or.inr (strongLt_of_goodC_odd hodd hLp_pos hGN1)⟩)
                          · have sF2 : (RetC N1 (tok1 (tok1 W))) [target_tm]⊢⁺ FwdF N1 (tok10 W) :=
                              stepPlus_trans' (step_RetC_tok1 N1 (tok1 W)) (step_RetA_tok1 N1 W)
                            have s_to_F2 := stepPlus_trans' s_to_A (stepPlus_trans' sA2 sF2)
                            have hGN1 : GoodC N1 Lp := colexLt_trans hC2 hGN
                            have hGN1a : GoodC N1 (a :: Lp) := goodC_of_goodC_of_goodB hGN1 hGLp
                            by_cases hN1_0 : wtC N1 = 0
                            · obtain ⟨b3, N2, sF3, hN2_0, _⟩ := (eval_zero N1 hN1_0).2 (tok10 W)
                              have sC3 := step_RetB_tok10 (b3 :: N2) W
                              have s_all := stepPlus_trans' s_to_F2 (stepPlus_trans' sF3 sC3)
                              have hCN2 : GoodC ((b3 + 2) :: N2) (a :: Lp) :=
                                goodC_of_goodB_of_goodC (goodB_of_wtC_zero hN2_0 N1) hGN1a
                              exact Or.inr (Or.inr (Or.inl ⟨(b3 + 2) :: N2, s_all,
                                goodC_imp_goodBF hCN2⟩))
                            · have hN1_pos : wtC N1 > 0 := Nat.pos_of_ne_zero hN1_0
                              exact outTok10_stepPlus_mono_goodC s_to_F2 hGN1a
                                ((ih_sub N1 hGN1a hN1_pos).2 W)
                          · exact Or.inl (HaltsFrom_RetD_tok1 (stepPlus_trans' s_to_A sA2))
                          · have sE2 := step_RetE_tok1 (e :: N1) (tok1 W)
                            have sB2 := step_RetB_tok1 ((e + 2) :: N1) W
                            have s_all :=
                              stepPlus_trans' s_to_A (stepPlus_trans' sA2 (stepPlus_trans' sE2 sB2))
                            have hGN1 : GoodC N1 Lp :=
                              goodC_of_goodB_of_goodC (goodB_of_strongLt hE2) hGN
                            exact Or.inr (Or.inl ⟨e + 3, N1, s_all,
                              Or.inr (strongLt_of_goodC_odd hodd hLp_pos hGN1)⟩)
                  · have htok : (tok1^[n' + 2]) (tok10 W) = tok1 (tok1 ((tok1^[n']) (tok10 W))) :=
                      by
                      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                    rw [htok] at hstepC
                    have s1 : (RetC M (tok1 (tok1 ((tok1^[n']) (tok10 W))))) [target_tm]⊢⁺
                        FwdF M (tok10 ((tok1^[n']) (tok10 W))) :=
                      stepPlus_trans' (step_RetC_tok1 M (tok1 ((tok1^[n']) (tok10 W))))
                        (step_RetA_tok1 M ((tok1^[n']) (tok10 W)))
                    have s_to_F := stepPlus_trans' hstepC s1
                    by_cases hM0 : wtC M = 0
                    · obtain
                        ⟨b, M1, sF, hM1_0, _⟩ := (eval_zero M hM0).2 (tok10 ((tok1^[n']) (tok10 W)))
                      have sC := step_RetB_tok10 (b :: M1) ((tok1^[n']) (tok10 W))
                      have s_next := stepPlus_trans' s_to_F (stepPlus_trans' sF sC)
                      have hGM1 : GoodC ((b + 2) :: M1) Lp :=
                        goodC_of_goodB_of_goodC (goodB_of_wtC_zero hM1_0 M) hGM
                      exact ihn n' (by omega) ((b + 2) :: M1) (by omega) hGM1 s_next
                    · have hMpos : wtC M > 0 := Nat.pos_of_ne_zero hM0
                      have hGMa : GoodC M (a :: Lp) := goodC_of_goodC_of_goodB hGM hGLp
                      rcases (ih_sub M hGMa hMpos).2 ((tok1^[n']) (tok10 W)) with
                        hH | ⟨b, M1, sF, hB1⟩ | ⟨M1, sF, hC1⟩ | ⟨d, M1, sF, _⟩ | ⟨d, M1, sF, hE1⟩
                      · exact Or.inl (HaltsFrom.stepPlus s_to_F hH)
                      · have sB := stepStar_RetB_tok1 n' b M1 (tok10 W)
                        have sC := step_RetB_tok10 ((b + n') :: M1) W
                        have s_all :=
                          stepPlus_trans' (stepPlus_stepStar_stepPlus (stepPlus_trans' s_to_F sF)
                            sB) sC
                        refine Or.inr (Or.inr (Or.inl ⟨(b + n' + 2) :: M1, s_all, ?_⟩))
                        rcases hB1 with ⟨rfl, hCM1⟩ | hSL1
                        · by_cases hodd : a % 2 = 1
                          · have hSL := strongLt_of_goodC_odd hodd hLp_pos (colexLt_trans hCM1 hGM)
                            exact goodC_imp_goodBF (hSL (0 + n' + 2))
                          · have heven : (0 + n' + 2) % 2 = 0 := by omega
                            have hBM1 : GoodB ((0 + n' + 2) :: M1) M :=
                              goodB_cons_of_goodC_even heven hCM1
                            exact goodC_imp_goodBF (goodC_of_goodB_of_goodC hBM1 hGMa)
                        · exact goodC_imp_goodBF (colexLt_trans (hSL1 (b + n' + 2)) hGMa)
                      · exact ihn n' (by omega) M1 (by omega)
                          (goodC_of_goodB_of_goodC (goodBF_imp_goodB hC1) hGM)
                          (stepPlus_trans' s_to_F sF)
                      · exact Or.inl (HaltsFrom_RetD_tok1_iter_tok10 n' (stepPlus_trans' s_to_F sF))
                      · rcases n' with _ | n''
                        · have sE := step_RetE_tok10 (d :: M1) W
                          have s_all := stepPlus_trans' s_to_F (stepPlus_trans' sF sE)
                          exact Or.inr (Or.inr (Or.inl ⟨(d + 3) :: M1, s_all,
                            goodC_imp_goodBF (colexLt_trans (hE1 (d + 3)) hGMa)⟩))
                        · have sE :=
                            step_RetE_tok1_succ n'' (d :: M1) (tok10 W) (stepPlus_trans' s_to_F sF)
                          have sB := stepStar_RetB_tok1 n'' (d + 2) M1 (tok10 W)
                          have sC := step_RetB_tok10 ((d + 2 + n'') :: M1) W
                          have s_all := stepPlus_trans' (stepPlus_stepStar_stepPlus sE sB) sC
                          exact Or.inr (Or.inr (Or.inl ⟨(d + 2 + n'' + 2) :: M1, s_all,
                            goodC_imp_goodBF (colexLt_trans (hE1 (d + 2 + n'' + 2)) hGMa)⟩))
              exact hdrain (a + 2) M rfl hGM (stepPlus_trans' s_in sA)
            · exact Or.inl (HaltsFrom_RetD_tok1_iter_tok10 (a + 2) (stepPlus_trans' s_in sA))
            · have sE := step_RetE_tok1_succ (a + 1) (d :: M) (tok10 W) (stepPlus_trans' s_in sA)
              have sB := stepStar_RetB_tok1 (a + 1) (d + 2) M (tok10 W)
              have sC := step_RetB_tok10 ((d + 2 + (a + 1)) :: M) W
              have s_all := stepPlus_trans' (stepPlus_stepStar_stepPlus sE sB) sC
              exact Or.inr (Or.inr (Or.inl ⟨(d + 2 + (a + 1) + 2) :: M, s_all,
                goodC_imp_goodBF (goodC_of_goodC_of_goodB (hSL (d + 2 + (a + 1) + 2)) hGLp)⟩))
        have hA : ∀ a' : ℕ, rvec (a' :: Lp) = rvec (a :: Lp) → wtC (a' :: Lp) > 0 →
            ∀ W, OutA (a' :: Lp) W := by
          intro a'
          induction a' using Nat.strongRecOn with
          | ind a' iha =>
            intro hrva' hpos' W
            rcases a' with _ | _ | _ | _ | a''
            · have s0 := step_FwdA_0 Lp W
              have hB0 : GoodB Lp (0 :: Lp) := goodB_tail_cons 0 Lp
              by_cases hLp0 : wtC Lp = 0
              · obtain ⟨b, M, sF, hM0, _⟩ := (eval_zero Lp hLp0).2 (tok10 W)
                have sC := step_RetB_tok10 (b :: M) W
                have hC0 : GoodC ((b + 2) :: M) (0 :: Lp) :=
                  (goodC_iff_goodB_of_mod4_eq_0 ((b + 2) :: M) Lp rfl).mpr (goodB_of_wtC_zero hM0
                    Lp)
                exact Or.inr (Or.inr (Or.inl
                  ⟨(b + 2) :: M, stepPlus_trans' s0 (stepPlus_trans' sF sC), hC0⟩))
              · rcases (ih_Lp (Nat.pos_of_ne_zero hLp0)).2 W with
                  hH | ⟨b, M, sF, hB⟩ | ⟨M, sF, hC⟩ | ⟨d, M, sF, hD⟩ | ⟨d, M, sF, hE⟩
                · exact Or.inl (HaltsFrom.stepPlus s0 hH)
                · refine Or.inr (Or.inl ⟨b, M, stepPlus_trans' s0 sF, ?_⟩)
                  rcases hB with ⟨rfl, hGM⟩ | hSL
                  · exact Or.inl ⟨rfl, goodC_imp_goodBA (goodC_of_goodC_of_goodB hGM hB0)⟩
                  · exact Or.inr (strongLt_of_strongLt_of_goodB hSL hB0)
                · exact Or.inr (Or.inr (Or.inl ⟨M, stepPlus_trans' s0 sF,
                    (goodC_iff_goodB_of_mod4_eq_0 M Lp rfl).mpr (goodBF_imp_goodB hC)⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, M, stepPlus_trans' s0 sF,
                    strongLt_of_strongLt_of_goodB hD hB0⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, M, stepPlus_trans' s0 sF,
                    strongLt_of_strongLt_of_goodB hE hB0⟩)))
            · exact Or.inr (Or.inr (Or.inl ⟨inc1_3 Lp, step_FwdA_1_retC Lp W, goodC_inc1_3_one Lp⟩))
            · have s2 := step_FwdA_2 Lp W
              have hB2 : GoodB Lp (2 :: Lp) := goodB_tail_cons 2 Lp
              by_cases hLp0 : wtC Lp = 0
              · exact absurd hLp0 (by
                  rw [wtC_two_cons] at hpos'
                  exact Nat.ne_of_gt hpos')
              · rcases (ih_Lp (Nat.pos_of_ne_zero hLp0)).2 (tok10 W) with
                  hH | ⟨b, M, sF, hB⟩ | ⟨M, sF, hC⟩ | ⟨d, M, sF, _⟩ | ⟨d, M, sF, hE⟩
                · exact Or.inl (HaltsFrom.stepPlus s2 hH)
                · refine Or.inr (Or.inr (Or.inl ⟨(b + 2) :: M,
                    stepPlus_trans' s2 (stepPlus_trans' sF (step_RetB_tok10 (b :: M) W)), ?_⟩))
                  rcases hB with ⟨rfl, hGM⟩ | hSL
                  · unfold GoodC at hGM ⊢
                    rw [rvec_mod4_eq_2 M rfl, rvec_mod4_eq_2 Lp rfl]
                    exact hGM
                  · exact goodC_of_goodC_of_goodB (hSL (b + 2)) hB2
                · exact Or.inr (Or.inl ⟨0, M,
                    stepPlus_trans' s2 (stepPlus_trans' sF (step_RetC_tok10 M W)),
                    Or.inl ⟨rfl, goodBA_two_of_goodBF hC⟩⟩)
                · exact Or.inl (HaltsFrom_RetD_tok10 (stepPlus_trans' s2 sF))
                · refine Or.inr (Or.inr (Or.inl ⟨(d + 3) :: M,
                    stepPlus_trans' s2 (stepPlus_trans' sF (step_RetE_tok10 (d :: M) W)), ?_⟩))
                  exact goodC_of_goodC_of_goodB (hE (d + 3)) hB2
            · rcases Lp with _ | ⟨c, L''⟩
              · simp [wtC] at hpos'
              · exact Or.inr (Or.inl ⟨0, inc1_3 (c :: L''), step_FwdA_3_retB (c :: L'') W,
                  Or.inl ⟨rfl, goodC_imp_goodBA (goodC_inc1_3_three c L'')⟩⟩)
            · have hrva'' : rvec (a'' :: Lp) = rvec (a :: Lp) := by
                rw [← rvec_add4_cons a'' Lp, hrva']
              have hpos'' : wtC (a'' :: Lp) > 0 := by
                rw [← wtC_add4_cons a'' Lp]; exact hpos'
              have s4 := step_FwdA_add4 a'' Lp W
              have hBa'' : GoodB (a'' :: Lp) ((a'' + 4) :: Lp) := by
                unfold GoodB; rw [rvec_add4_cons]; exact Or.inr rfl
              rcases iha a'' (by omega) hrva'' hpos'' (tok10 (tok10 W)) with
                hH | ⟨b, M, sA, hB⟩ | ⟨M, sA, hC⟩ | ⟨d, M, sA, _⟩ | ⟨d, M, sA, hE⟩
              · exact Or.inl (HaltsFrom.stepPlus s4 hH)
              · refine Or.inr (Or.inl ⟨0, (b + 2) :: M,
                  stepPlus_trans' s4 (stepPlus_trans' sA (step_RetB_d_tok10_2 b M W)), Or.inl
                    ⟨rfl, ?_⟩⟩)
                rcases hB with ⟨rfl, hGM⟩ | hSL
                · exact goodBA_two_add4 hGM
                · exact goodC_imp_goodBA (goodC_of_goodC_of_goodB (hSL (b + 2)) hBa'')
              · refine Or.inr (Or.inr (Or.inl ⟨2 :: M,
                  stepPlus_trans' s4 (stepPlus_trans' sA (step_RetC_tok10_2 M W)), ?_⟩))
                unfold GoodC at hC ⊢
                rw [rvec_mod4_eq_2 M rfl, rvec_add4_cons]
                exact hC
              · exact Or.inl (HaltsFrom_RetD_tok10 (stepPlus_trans' s4 sA))
              · refine Or.inr (Or.inl ⟨0, (d + 3) :: M,
                  stepPlus_trans' s4 (stepPlus_trans' sA (step_RetE_tok10_2 (d :: M) W)), Or.inl
                    ⟨rfl, ?_⟩⟩)
                exact goodC_imp_goodBA (goodC_of_goodC_of_goodB (hE (d + 3)) hBa'')
        exact ⟨hA a rfl hpos, hF⟩
  exact hmain (rvec L) (acc_ColexLt (rvec L)) L rfl hpos

/-- Outer `CR` mode closure via `ReachesRet`, `ReachesRetA`, and `peel_tok0`. -/
private def ReachesRet (c0 : Cfg (Fin 2) (Fin 6)) (W : ListBlank (Fin 2)) : Prop :=
  HaltsFrom c0 ∨
  (∃ b M, c0 [target_tm]⊢⁺ RetB (b :: M) W) ∨
  (∃ M, c0 [target_tm]⊢⁺ RetC M W) ∨
  (∃ d M, c0 [target_tm]⊢⁺ RetD (d :: M) W) ∨
  (∃ d M, c0 [target_tm]⊢⁺ RetE (d :: M) W)

private def ReachesRetA (c0 : Cfg (Fin 2) (Fin 6)) (W : ListBlank (Fin 2)) : Prop :=
  ReachesRet c0 W ∨ (∃ M, c0 [target_tm]⊢⁺ RetA M W)

private theorem reachesRet_stepPlus {c0 c1 : Cfg (Fin 2) (Fin 6)} {W : ListBlank (Fin 2)}
    (h01 : c0 [target_tm]⊢⁺ c1) (h1 : ReachesRet c1 W) : ReachesRet c0 W := by
  rcases h1 with hH | ⟨b, M, hs⟩ | ⟨M, hs⟩ | ⟨d, M, hs⟩ | ⟨d, M, hs⟩
  · exact Or.inl (HaltsFrom.stepPlus h01 hH)
  · exact Or.inr (Or.inl ⟨b, M, stepPlus_trans' h01 hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨M, stepPlus_trans' h01 hs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, M, stepPlus_trans' h01 hs⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, M, stepPlus_trans' h01 hs⟩)))

private theorem reachesRetA_stepPlus {c0 c1 : Cfg (Fin 2) (Fin 6)} {W : ListBlank (Fin 2)}
    (h01 : c0 [target_tm]⊢⁺ c1) (h1 : ReachesRetA c1 W) : ReachesRetA c0 W := by
  rcases h1 with hR | ⟨M, hs⟩
  · exact Or.inl (reachesRet_stepPlus h01 hR)
  · exact Or.inr ⟨M, stepPlus_trans' h01 hs⟩

private theorem eval_RetC_tok1_reaches (n : ℕ) :
    ∀ {c0 : Cfg (Fin 2) (Fin 6)} (M : List ℕ) (W : ListBlank (Fin 2)),
      (c0 [target_tm]⊢⁺ RetC M ((tok1^[n]) W)) →
      ReachesRetA c0 W ∧ (n % 2 = 0 → ReachesRet c0 W) := by
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro c0 M W hstep
    rcases n with _ | _ | n'
    · refine ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨M, hstep⟩))),
        fun _ => Or.inr (Or.inr (Or.inl ⟨M, hstep⟩))⟩
    · refine ⟨Or.inr ⟨M, stepPlus_trans' hstep (step_RetC_tok1 M W)⟩,
        fun h => by omega⟩
    · have htok : (tok1^[n' + 2]) W = tok1 (tok1 ((tok1^[n']) W)) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [htok] at hstep
      have s1 : (RetC M (tok1 (tok1 ((tok1^[n']) W)))) [target_tm]⊢⁺
          FwdF M (tok10 ((tok1^[n']) W)) :=
        stepPlus_trans' (step_RetC_tok1 M (tok1 ((tok1^[n']) W)))
          (step_RetA_tok1 M ((tok1^[n']) W))
      have s_to_F := stepPlus_trans' hstep s1
      by_cases hM0 : wtC M = 0
      · obtain ⟨b, M1, sF, _⟩ := (eval_zero M hM0).2 (tok10 ((tok1^[n']) W))
        have sC := step_RetB_tok10 (b :: M1) ((tok1^[n']) W)
        have hrec := ihn n' (by
          omega) ((b + 2) :: M1) W (stepPlus_trans' s_to_F (stepPlus_trans' sF sC))
        exact ⟨hrec.1, fun he => hrec.2 (by omega)⟩
      · rcases (eval_AF M (Nat.pos_of_ne_zero hM0)).2 ((tok1^[n']) W) with
          hH | ⟨b, M1, sF, _⟩ | ⟨M1, sF, _⟩ | ⟨d, M1, sF, _⟩ | ⟨d, M1, sF, _⟩
        · have hR : ReachesRet c0 W := Or.inl (HaltsFrom.stepPlus s_to_F hH)
          exact ⟨Or.inl hR, fun _ => hR⟩
        · have sB := stepStar_RetB_tok1 n' b M1 W
          have hR : ReachesRet c0 W :=
            Or.inr (Or.inl ⟨b + n', M1, stepPlus_stepStar_stepPlus (stepPlus_trans' s_to_F sF) sB⟩)
          exact ⟨Or.inl hR, fun _ => hR⟩
        · have hrec := ihn n' (by omega) M1 W (stepPlus_trans' s_to_F sF)
          exact ⟨hrec.1, fun he => hrec.2 (by omega)⟩
        · rcases n' with _ | n''
          · have hR : ReachesRet c0 W := Or.inr (Or.inr (Or.inr (Or.inl
              ⟨d, M1, stepPlus_trans' s_to_F sF⟩)))
            exact ⟨Or.inl hR, fun _ => hR⟩
          · have hR : ReachesRet c0 W :=
              Or.inl (HaltsFrom_RetD_tok1_succ n'' (stepPlus_trans' s_to_F sF))
            exact ⟨Or.inl hR, fun _ => hR⟩
        · rcases n' with _ | n''
          · have hR : ReachesRet c0 W := Or.inr (Or.inr (Or.inr (Or.inr
              ⟨d, M1, stepPlus_trans' s_to_F sF⟩)))
            exact ⟨Or.inl hR, fun _ => hR⟩
          · have sE := step_RetE_tok1_succ n'' (d :: M1) W (stepPlus_trans' s_to_F sF)
            have sB := stepStar_RetB_tok1 n'' (d + 2) M1 W
            have hR : ReachesRet c0 W :=
              Or.inr (Or.inl ⟨d + 2 + n'', M1, stepPlus_stepStar_stepPlus sE sB⟩)
            exact ⟨Or.inl hR, fun _ => hR⟩

private theorem eval_FwdA_tok1_reaches (n : ℕ) (M : List ℕ) (W : ListBlank (Fin 2)) :
    ReachesRetA (FwdA M ((tok1^[n]) W)) W ∧
    (n % 2 = 0 → ReachesRet (FwdA M ((tok1^[n]) W)) W) := by
  by_cases hM0 : wtC M = 0
  · obtain ⟨M1, sA, _⟩ := (eval_zero M hM0).1 ((tok1^[n]) W)
    have sB := stepStar_RetB_zero_tok1 n M1 W
    have hR : ReachesRet (FwdA M ((tok1^[n]) W)) W :=
      Or.inr (Or.inl ⟨n, M1, stepPlus_stepStar_stepPlus sA sB⟩)
    exact ⟨Or.inl hR, fun _ => hR⟩
  · rcases (eval_AF M (Nat.pos_of_ne_zero hM0)).1 ((tok1^[n]) W) with
      hH | ⟨b, M1, sA, _⟩ | ⟨M1, sA, _⟩ | ⟨d, M1, sA, _⟩ | ⟨d, M1, sA, _⟩
    · have hR : ReachesRet (FwdA M ((tok1^[n]) W)) W := Or.inl hH
      exact ⟨Or.inl hR, fun _ => hR⟩
    · have sB := stepStar_RetB_tok1 n b M1 W
      have hR : ReachesRet (FwdA M ((tok1^[n]) W)) W :=
        Or.inr (Or.inl ⟨b + n, M1, stepPlus_stepStar_stepPlus sA sB⟩)
      exact ⟨Or.inl hR, fun _ => hR⟩
    · exact eval_RetC_tok1_reaches n M1 W sA
    · rcases n with _ | n'
      · have hR : ReachesRet (FwdA M ((tok1^[0]) W)) W := Or.inr (Or.inr (Or.inr (Or.inl
          ⟨d, M1, sA⟩)))
        exact ⟨Or.inl hR, fun _ => hR⟩
      · have hR : ReachesRet (FwdA M ((tok1^[n' + 1]) W)) W :=
          Or.inl (HaltsFrom_RetD_tok1_succ n' sA)
        exact ⟨Or.inl hR, fun _ => hR⟩
    · rcases n with _ | n'
      · have hR : ReachesRet (FwdA M ((tok1^[0]) W)) W := Or.inr (Or.inr (Or.inr (Or.inr
          ⟨d, M1, sA⟩)))
        exact ⟨Or.inl hR, fun _ => hR⟩
      · have sE := step_RetE_tok1_succ n' (d :: M1) W sA
        have sB := stepStar_RetB_tok1 n' (d + 2) M1 W
        have hR : ReachesRet (FwdA M ((tok1^[n' + 1]) W)) W :=
          Or.inr (Or.inl ⟨d + 2 + n', M1, stepPlus_stepStar_stepPlus sE sB⟩)
        exact ⟨Or.inl hR, fun _ => hR⟩

private theorem eval_FwdF_tok1_reachesA (L : List ℕ) (W : ListBlank (Fin 2)) :
    ReachesRetA (FwdF L (tok1 W)) W := by
  rcases L with _ | ⟨a, Lp⟩
  · exact Or.inl (Or.inr (Or.inl
      ⟨2, [], stepPlus_trans' (step_FwdF_nil_retB (tok1 W)) (step_RetB_tok1 [1] W)⟩))
  · have s1 := stepPlus_FwdF_cons a Lp (tok1 W)
    have htok : (tok1^[a + 2]) (tok1 W) = (tok1^[a + 3]) W := by
      rw [← Function.iterate_succ_apply]
    rw [htok] at s1
    exact reachesRetA_stepPlus s1 (eval_FwdA_tok1_reaches (a + 3) Lp W).1

private theorem peel_tok0 {c0 : Cfg (Fin 2) (Fin 6)} {W : ListBlank (Fin 2)}
    (h : ReachesRetA c0 (tok0 W)) : ReachesRet c0 W := by
  rcases h with (hH | ⟨b, M, hs⟩ | ⟨M, hs⟩ | ⟨d, M, hs⟩ | ⟨d, M, hs⟩) | ⟨M, hs⟩
  · exact Or.inl hH
  · exact Or.inr (Or.inr (Or.inl ⟨(b + 1) :: M, stepPlus_trans' hs (step_RetB_tok0 (b :: M) W)⟩))
  · rcases M with _ | ⟨d, M'⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, [], stepPlus_trans' hs (step_RetC_tok0 [] W)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨d + 1, M', stepPlus_trans' hs (step_RetC_tok0 (d :: M') W)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, M, stepPlus_trans' hs (step_RetD_tok0 (d :: M) W)⟩)))
  · have sE := stepPlus_trans' hs (step_RetE_tok0 (d :: M) W)
    exact reachesRet_stepPlus sE ((eval_FwdA_tok1_reaches 2 (d :: M) W).2 rfl)
  · exact Or.inr (Or.inl ⟨0, M, stepPlus_trans' hs (step_RetA_tok0 M W)⟩)

private theorem close_CR1 (L R : List ℕ) :
    ∃ cfg, ((cfg_CR1 L R) [target_tm]⊢⁺ cfg) ∧
      (IsInStackSystem cfg ∨ (step target_tm cfg).isNone) := by
  rcases R with _ | ⟨b, R'⟩
  · exact ⟨cfg_AL1 (inc1 L) [1], step_CR1_nil L, Or.inl (in_AL1 _ _)⟩
  · rcases b with _ | _ | b'
    · exact ⟨cfg_BR1 (0 :: L) R', step_CR1_0 L R', Or.inl (in_BR1 _ _)⟩
    · have s_in := step_CR1_1_entry L R'
      have h0 := reachesRetA_stepPlus s_in (eval_FwdF_tok1_reachesA L (tok0 (tok0 (enc1 R'))))
      have h1 := peel_tok0 (Or.inl (peel_tok0 h0))
      rcases h1 with ⟨cfg, hs, hnone⟩ | ⟨b, M, hs⟩ | ⟨M, hs⟩ | ⟨d, M, hs⟩ | ⟨d, M, hs⟩
      · exact ⟨cfg, hs, Or.inr hnone⟩
      · exact ⟨cfg_BR1 (b :: M) R', hs, Or.inl (in_BR1 _ _)⟩
      · exact ⟨cfg_CR1 M R', hs, Or.inl (in_CR1 _ _)⟩
      · rcases R' with _ | ⟨c, R''⟩
        · exact
            ⟨cfg_AL1 (d :: M) [1], stepPlus_trans' hs (step_RetD_enc1_nil (d :: M)),
              Or.inl (in_AL1 _ _)⟩
        · exact
            ⟨RetD (d :: M) (enc1 (c :: R'')), hs, Or.inr (step_RetD_enc1_cons_halt (d :: M) c R'')⟩
      · rcases R' with _ | ⟨c, R''⟩
        · exact
            ⟨cfg_AL1 (d :: M) [1], stepPlus_trans' hs (step_RetE_enc1_nil (d :: M)),
              Or.inl (in_AL1 _ _)⟩
        · exact
            ⟨cfg_BR1 ((d + 1) :: M) (c :: R''),
              stepPlus_trans' hs (step_RetE_enc1_cons (d :: M) c R''), Or.inl (in_BR1 _ _)⟩
    · exact ⟨cfg_FL1 L (0 :: b' :: R'), step_CR1_ge2 L b' R', Or.inl (in_FL1 _ _)⟩

private theorem init_to_AL1 :
    (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_AL1 [] [0] := by
  rw [init_nil]
  unfold cfg_AL1
  execute 1

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp [encLeft_eq_enc1]

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  simp [encRight_eq_enc1]

private theorem audit_enc1_not_surjective (M : List ℕ) :
    enc1 M ≠ (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default := by
  intro h
  rcases M with _ | ⟨a, M'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rcases a with _ | a'
    · rcases M' with _ | ⟨a2, M''⟩
      · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h1
      · have h1 := congrArg (fun s => s.tail.tail.head) h
        simp at h1
    · have h1 := congrArg (fun s => s.tail.head) h
      simp at h1

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L
  rw [encLeft_eq_enc1]
  exact audit_enc1_not_surjective (L.map Prod.fst)

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R
  rw [encRight_eq_enc1]
  exact audit_enc1_not_surjective (R.map Prod.fst)

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | FL => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AL => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CR => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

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
  ⟨[.BR, .FL, .AL, .CR], by decide, fun m => by cases m <;> decide⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AL, [(0, 0), (1, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg]
  rw [encLeft_eq_enc1, encRight_eq_enc1]
  simp only [List.map_cons, List.map_nil, enc1_zero, enc1_succ]
  execute 10

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  have hL : encLeft L = enc1 (L.map Prod.fst) := encLeft_eq_enc1 L
  have hR : encRight R = enc1 (R.map Prod.fst) := encRight_eq_enc1 R
  cases m with
  | BR =>
    change ∃ cfg', (((encLeft L) <{{B}} (encRight R)) [target_tm]⊢⁺ cfg') ∧ _
    rw [hL, hR]
    exact close_BR1 (R.map Prod.fst) (L.map Prod.fst)
  | FL =>
    change ∃ cfg', (((encLeft L) {{F}}> (encRight R)) [target_tm]⊢⁺ cfg') ∧ _
    rw [hL, hR]
    exact close_FL1 (R.map Prod.fst) (L.map Prod.fst)
  | AL =>
    change ∃ cfg', (((encLeft L) {{A}}> (encRight R)) [target_tm]⊢⁺ cfg') ∧ _
    rw [hL, hR]
    exact close_AL1 (R.map Prod.fst) (L.map Prod.fst)
  | CR =>
    change ∃ cfg', (((encLeft L) <{{C}} (encRight R)) [target_tm]⊢⁺ cfg') ∧ _
    rw [hL, hR]
    exact close_CR1 (R.map Prod.fst) (L.map Prod.fst)

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.AL, .FL, (0, 0), id, (fun L => (0, 0) :: L), by intro s; simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, id_eq]
  rw [encLeft_eq_enc1, encRight_eq_enc1, encLeft_eq_enc1, encRight_eq_enc1]
  simp only [List.map_cons]
  exact step_AL1_0 (z.1 :: R.map Prod.fst) (L.map Prod.fst)

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB
