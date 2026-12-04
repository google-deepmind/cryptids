/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`.

Four-mode bounded-digit (`d <= 6`) stack counter closed under `sweep_AR1_cons`,
`peel_EL1_even`, and `drain_FL1_ones` contractions.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 1 Dir.left)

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
@[simp] private theorem enc1_cons (a : ℕ) (L : List ℕ) :
    enc1 (a :: L) = (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> enc1 L) := rfl

@[simp] private theorem enc1_cons_head (a : ℕ) (L : List ℕ) :
    (enc1 (a :: L)).head = (1 : Fin 2) := by
  simp [enc1_cons, list_pow_succ]

@[simp] private theorem cons_one_enc1_tail (a : ℕ) (L : List ℕ) :
    (1 : Fin 2) >> (enc1 (a :: L)).tail = enc1 (a :: L) := by
  simp [enc1_cons, list_pow_succ]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail,
    enc1_nil, enc1_cons_head, cons_one_enc1_tail, multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail,
    enc1_cons_head, cons_one_enc1_tail]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail,
    enc1_cons_head, cons_one_enc1_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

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

private inductive StackMode where
  | AR_n_n
  | EL_n_n
  | FL_n_n
  | BR_n_n
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR_n_n, L, R => (encLeft L) {{A}}> (encRight R)
  | .EL_n_n, L, R => (encLeft L) <{{E}} (encRight R)
  | .FL_n_n, L, R => (encLeft L) <{{F}} (encRight R)
  | .BR_n_n, L, R => (encLeft L) {{B}}> (encRight R)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def cfg_AR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) {{A}}> (enc1 R)

private def cfg_EL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) <{{E}} (enc1 R)

private def cfg_FL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) <{{F}} (enc1 R)

private def cfg_BR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) {{B}}> (enc1 R)

private theorem in_AR1 (L R : List ℕ) : IsInStackSystem (cfg_AR1 L R) := by
  refine ⟨.AR_n_n, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_AR1]

private theorem in_EL1 (L R : List ℕ) : IsInStackSystem (cfg_EL1 L R) := by
  refine ⟨.EL_n_n, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_EL1]

private theorem in_FL1 (L R : List ℕ) : IsInStackSystem (cfg_FL1 L R) := by
  refine ⟨.FL_n_n, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_FL1]

private theorem in_BR1 (L R : List ℕ) : IsInStackSystem (cfg_BR1 L R) := by
  refine ⟨.BR_n_n, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_BR1]

private def inc1 : List ℕ → List ℕ
  | [] => [0]
  | a :: L => (a + 1) :: L

@[simp] private theorem inc1_nil : inc1 [] = [0] := rfl
@[simp] private theorem inc1_cons (a : ℕ) (L : List ℕ) : inc1 (a :: L) = (a + 1) :: L := rfl

private theorem enc1_zero (L : List ℕ) : enc1 (0 :: L) = (1 : Fin 2) >> (0 : Fin 2) >> enc1 L := rfl

private theorem enc1_zero_nil : enc1 [0] = (1 : Fin 2) >> default := by
  rw [enc1_zero, enc1_nil, zero_cons_default]

private theorem enc1_succ (a : ℕ) (L : List ℕ) : enc1 ((a + 1) :: L) = (1 : Fin 2) >> enc1 (a :: L)
  := by
  simp only [enc1_cons]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem one_cons_enc1 (L : List ℕ) : (1 : Fin 2) >> enc1 L = enc1 (inc1 L) := by
  rcases L with _ | ⟨a, L'⟩
  · exact enc1_zero_nil.symm
  · exact (enc1_succ a L').symm

private def encM : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], Z => Z
  | u :: M, Z => (([1] : List (Fin 2)) ^ u) +> ((0 : Fin 2) >> encM M Z)

@[simp] private theorem encM_nil (Z : ListBlank (Fin 2)) : encM [] Z = Z := rfl
@[simp] private theorem encM_cons (u : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM (u :: M) Z = (([1] : List (Fin 2)) ^ u) +> ((0 : Fin 2) >> encM M Z) := rfl

private theorem encM_zero (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM (0 :: M) Z = (0 : Fin 2) >> encM M Z := rfl

private theorem encM_one (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM (1 :: M) Z = (1 : Fin 2) >> (0 : Fin 2) >> encM M Z := rfl

private theorem encM_succ (u : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM ((u + 1) :: M) Z = (1 : Fin 2) >> encM (u :: M) Z := by
  simp only [encM_cons]
  rw [Nat.add_comm u 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encM_append (M1 M2 : List ℕ) (Z : ListBlank (Fin 2)) :
    encM (M1 ++ M2) Z = encM M1 (encM M2 Z) := by
  induction M1 with
  | nil => rfl
  | cons u M1' ih =>
    simp only [List.cons_append, encM_cons, ih]

private def ModeAR (L M : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) {{A}}> (encM M Z)

private def ModeBR (L M : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) {{B}}> (encM M Z)

private def ModeEL (L M : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) <{{E}} (encM M Z)

private def ModeFL (L M : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (enc1 L) <{{F}} (encM M Z)

private theorem shift_AR (u : ℕ) : ∀ (k : ℕ) (L M : List ℕ) (Z : ListBlank (Fin 2)),
    ((((([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> enc1 L)) {{A}}> (encM (u :: M) Z))
      [target_tm]⊢⁺ ModeBR ((k + u) :: L) M Z) := by
  induction u with
  | zero =>
    intro k L M Z
    rw [Nat.add_zero]
    unfold ModeBR
    rw [encM_zero, enc1_cons, Nat.add_comm k 1, list_pow_add, listblank_append_right_assoc]
    execute 1
  | succ u' ih =>
    intro k L M Z
    have hstep : (((([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> enc1 L)) {{A}}>
        (encM ((u' + 1) :: M) Z)) [target_tm]⊢⁺
        ((((([1] : List (Fin 2)) ^ (k + 1)) +> ((0 : Fin 2) >> enc1 L)) {{A}}>
          (encM (u' :: M) Z))) := by
      rw [encM_succ, Nat.add_comm k 1, list_pow_add, listblank_append_right_assoc]
      execute 1
    have hrest := ih (k + 1) L M Z
    rw [Nat.add_right_comm k 1 u'] at hrest
    exact stepPlus_trans hstep hrest

private theorem step_FL_nil (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL [] ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeBR [c + 1] M Z := by
  have h1 : (ModeFL [] ((c + 1) :: M) Z) [target_tm]⊢⁺
      ((((([1] : List (Fin 2)) ^ 0) +> ((0 : Fin 2) >> enc1 [])) {{A}}>
        (encM ((c + 1) :: M) Z))) := by
    unfold ModeFL
    rw [enc1_nil]
    execute 1
  have h2 := shift_AR (c + 1) 0 [] M Z
  rw [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

private theorem step_FL_zero (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    ∃ cfg', ((ModeFL (0 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨some D, ⟨1, (0 : Fin 2) >> enc1 L', (1 : Fin 2) >> encM (c :: M) Z⟩⟩, ?_, rfl⟩
  unfold ModeFL
  rw [enc1_zero, encM_succ]
  execute 2

private theorem step_FL_one (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (1 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L' ((c + 4) :: M) Z := by
  unfold ModeFL
  rw [enc1_succ 0 L', enc1_zero L', encM_succ (c + 3) M Z, encM_succ (c + 2) M Z,
    encM_succ (c + 1) M Z]
  execute 3

private theorem step_FL_add_two (a : ℕ) (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL ((a + 2) :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeEL (a :: L') ((c + 3) :: M) Z := by
  unfold ModeFL ModeEL
  rw [enc1_succ (a + 1) L', enc1_succ a L', encM_succ (c + 2) M Z, encM_succ (c + 1) M Z]
  execute 2

private theorem step_EL_nil (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeEL [] ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeBR [c + 2] M Z := by
  have h1 : (ModeEL [] ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL [] ((c + 2) :: M) Z := by
    unfold ModeEL ModeFL
    rw [enc1_nil, encM_succ (c + 1) M Z]
    execute 1
  exact stepPlus_trans h1 (step_FL_nil (c + 1) M Z)

private theorem step_EL_zero (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeEL (0 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L' (1 :: (c + 1) :: M) Z := by
  unfold ModeEL ModeFL
  rw [enc1_zero L', encM_one ((c + 1) :: M) Z, encM_succ c M Z]
  execute 4

private theorem step_EL_one (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeEL (1 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L' (2 :: (c + 1) :: M) Z := by
  unfold ModeEL ModeFL
  rw [enc1_succ 0 L', enc1_zero L', encM_succ 1 ((c + 1) :: M) Z, encM_one ((c + 1) :: M) Z]
  execute 3

private theorem step_EL_add_two (a : ℕ) (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeEL ((a + 2) :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeEL (a :: L') (1 :: (c + 1) :: M) Z
      := by
  unfold ModeEL
  rw [enc1_succ (a + 1) L', enc1_succ a L', encM_one ((c + 1) :: M) Z]
  execute 2

private theorem step_BR_add_two (L : List ℕ) (u : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeBR L ((u + 2) :: M) Z) [target_tm]⊢⁺ ModeFL L (1 :: u :: M) Z := by
  unfold ModeBR ModeFL
  rw [encM_succ (u + 1) M Z, encM_succ u M Z, encM_one (u :: M) Z]
  execute 5

private theorem step_BR_one_cons (L : List ℕ) (u : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeBR L (1 :: u :: M) Z) [target_tm]⊢⁺ ModeBR ((u + 1) :: L) M Z := by
  have h1 : (ModeBR L (1 :: u :: M) Z) [target_tm]⊢⁺
      ((((([1] : List (Fin 2)) ^ 0) +> ((0 : Fin 2) >> enc1 L)) {{A}}>
        (encM ((u + 1) :: M) Z))) := by
    unfold ModeBR
    rw [encM_one (u :: M) Z, encM_succ u M Z]
    execute 3
  have h2 := shift_AR (u + 1) 0 L M Z
  rw [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

private theorem step_BR_zero_succ (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeBR L (0 :: (c + 1) :: M) Z) [target_tm]⊢⁺ ModeEL (inc1 L) ((c + 1) :: M) Z := by
  unfold ModeBR ModeEL
  rw [encM_zero ((c + 1) :: M) Z, encM_succ c M Z, ← one_cons_enc1 L]
  execute 2

private theorem step_BR_zero_zero_zero (L : List ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeBR L (0 :: 0 :: 0 :: M) Z) [target_tm]⊢⁺ ModeFL (inc1 L) (1 :: M) Z := by
  unfold ModeBR ModeFL
  rw [encM_zero (0 :: 0 :: M) Z, encM_zero (0 :: M) Z, encM_zero M Z, encM_one M Z,
    ← one_cons_enc1 L]
  execute 4

private theorem step_BR_zero_zero_succ_halt (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin
  2)) :
    ∃ cfg', ((ModeBR L (0 :: 0 :: (c + 1) :: M) Z) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨some D, ⟨1, (0 : Fin 2) >> enc1 (inc1 L), encM (c :: M) Z⟩⟩, ?_, rfl⟩
  unfold ModeBR
  rw [encM_zero (0 :: (c + 1) :: M) Z, encM_zero ((c + 1) :: M) Z, encM_succ c M Z,
    ← one_cons_enc1 L]
  execute 2

private theorem exit_BR_nil (L R' : List ℕ) :
    ∃ cfg', ((ModeBR L [] ((0 : Fin 2) >> enc1 R')) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R' with _ | ⟨d, R''⟩
  · refine ⟨cfg_FL1 (inc1 L) [0], ?_, Or.inl (in_FL1 (inc1 L) [0])⟩
    unfold ModeBR cfg_FL1
    rw [encM_nil, enc1_zero_nil, enc1_nil, ← one_cons_enc1 L]
    execute 4
  · refine ⟨cfg_EL1 (inc1 L) (d :: R''), ?_, Or.inl (in_EL1 (inc1 L) (d :: R''))⟩
    unfold ModeBR cfg_EL1
    rw [encM_nil, ← one_cons_enc1 L]
    execute 2

private theorem exit_BR_one_nil (L R' : List ℕ) :
    ∃ cfg', ((ModeBR L [1] ((0 : Fin 2) >> enc1 R')) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_BR1 (1 :: L) R', ?_, Or.inl (in_BR1 (1 :: L) R')⟩
  unfold ModeBR cfg_BR1
  rw [encM_one [] ((0 : Fin 2) >> enc1 R'), encM_nil, enc1_succ 0 L, enc1_zero L]
  execute 5

private theorem exit_BR_zero_nil (L R' : List ℕ) :
    ∃ cfg', ((ModeBR L [0] ((0 : Fin 2) >> enc1 R')) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R' with _ | ⟨d, R''⟩
  · refine ⟨cfg_FL1 (inc1 L) [0], ?_, Or.inl (in_FL1 (inc1 L) [0])⟩
    unfold ModeBR cfg_FL1
    rw [encM_zero [] ((0 : Fin 2) >> enc1 []), encM_nil, enc1_zero_nil, enc1_nil,
      ← one_cons_enc1 L]
    execute 4
  · refine ⟨⟨some D, ⟨1, (0 : Fin 2) >> enc1 (inc1 L),
        (([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> enc1 R'')⟩⟩, ?_, Or.inr rfl⟩
    unfold ModeBR
    rw [encM_zero [] ((0 : Fin 2) >> enc1 (d :: R'')), encM_nil, ← one_cons_enc1 L,
      enc1_cons d R'', Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
    execute 2

private theorem exit_BR_zero_zero_nil (L R' : List ℕ) :
    ∃ cfg', ((ModeBR L [0, 0] ((0 : Fin 2) >> enc1 R')) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_FL1 (inc1 L) (0 :: R'), ?_, Or.inl (in_FL1 (inc1 L) (0 :: R'))⟩
  unfold ModeBR cfg_FL1
  rw [encM_zero [0] ((0 : Fin 2) >> enc1 R'), encM_zero [] ((0 : Fin 2) >> enc1 R'),
    encM_nil, enc1_zero R', ← one_cons_enc1 L]
  execute 4

private def Closes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private def ClosesStar (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢* cfg') ∧
    (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem closes_of_stepPlus_closesStar {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ClosesStar c₂) : Closes c₁ := by
  obtain ⟨cfg', h₂', hsys⟩ := h₂
  exact ⟨cfg', stepPlus_stepStar_stepPlus h₁ h₂', hsys⟩

private theorem closesStar_of_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ClosesStar c₂) : ClosesStar c₁ := by
  obtain ⟨cfg', h₂', hsys⟩ := h₂
  exact ⟨cfg', stepStar_trans (stepPlus_stepStar h₁) h₂', hsys⟩

private theorem closesStar_of_closes {c : Cfg (Fin 2) (Fin 6)} (h : Closes c) : ClosesStar c := by
  obtain ⟨cfg', h', hsys⟩ := h
  exact ⟨cfg', stepPlus_stepStar h', hsys⟩

private def el_pop : ℕ → List ℕ → ℕ × List ℕ
  | 0, R => (0, R)
  | 1, R => (1, R)
  | a + 2, R => el_pop a (1 :: R)

private def fl_pop : ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, c, R => (c + 3, R)
  | a + 1, c, R => el_pop a ((c + 3) :: R)

private def step_BR_v : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | _, [0] => none
  | _, [1] => none
  | _, [0, 0] => none
  | v, 0 :: 0 :: 0 :: M => some (el_pop v (3 :: M))
  | _, 0 :: 0 :: (_ + 1) :: _ => none
  | v, 0 :: (c + 1) :: M => some (el_pop v (1 :: (c + 1) :: M))
  | v, 1 :: u :: M =>
    match step_BR_v u M with
    | none => none
    | some (c, R) => some (fl_pop v c R)
  | v, (w + 2) :: M => some (fl_pop v 0 (w :: M))

private theorem sim_el_pop : ∀ (a : ℕ) (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)),
    (ModeEL (a :: L) ((c + 1) :: M) Z) [target_tm]⊢⁺
      ModeFL L (((el_pop a ((c + 1) :: M)).1 + 1) :: (el_pop a ((c + 1) :: M)).2) Z
  | 0, L, c, M, Z => step_EL_zero L c M Z
  | 1, L, c, M, Z => step_EL_one L c M Z
  | a' + 2, L, c, M, Z =>
    stepPlus_trans (step_EL_add_two a' L c M Z) (sim_el_pop a' L 0 ((c + 1) :: M) Z)

private theorem sim_fl_pop (a : ℕ) (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL ((a + 1) :: L) ((c + 1) :: M) Z) [target_tm]⊢⁺
      ModeFL L (((fl_pop a c M).1 + 1) :: (fl_pop a c M).2) Z := by
  rcases a with _ | b
  · exact step_FL_one L c M Z
  · exact stepPlus_trans (step_FL_add_two b L c M Z) (sim_el_pop b L (c + 2) M Z)

private theorem sim_step_BR_v_aux : ∀ (n : ℕ) (M : List ℕ) (v : ℕ) (L : List ℕ) (R' : List ℕ),
    M.length ≤ n →
    match step_BR_v v M with
    | none => Closes (ModeBR ((v + 1) :: L) M ((0 : Fin 2) >> enc1 R'))
    | some (c, R) =>
      (ModeBR ((v + 1) :: L) M ((0 : Fin 2) >> enc1 R')) [target_tm]⊢⁺
        ModeFL L ((c + 1) :: R) ((0 : Fin 2) >> enc1 R')
  | 0, M, v, L, R', hn => by
    rcases M with _ | ⟨d, M'⟩
    · exact exit_BR_nil ((v + 1) :: L) R'
    · simp at hn
  | n + 1, M, v, L, R', hn => by
    rcases M with _ | ⟨_ | _ | w, M'⟩
    · exact exit_BR_nil ((v + 1) :: L) R'
    · rcases M' with _ | ⟨d2, M''⟩
      · exact exit_BR_zero_nil ((v + 1) :: L) R'
      · rcases d2 with _ | c
        · rcases M'' with _ | ⟨d3, M'''⟩
          · exact exit_BR_zero_zero_nil ((v + 1) :: L) R'
          · rcases d3 with _ | c3
            · dsimp only [step_BR_v]
              have h1 := step_BR_zero_zero_zero ((v + 1) :: L) M''' ((0 : Fin 2) >> enc1 R')
              simp only [inc1_cons] at h1
              exact stepPlus_trans h1 (sim_fl_pop (v + 1) L 0 M''' ((0 : Fin 2) >> enc1 R'))
            · dsimp only [step_BR_v]
              obtain ⟨cfg', hstep, hhalt⟩ :=
                step_BR_zero_zero_succ_halt ((v + 1) :: L) c3 M''' ((0 : Fin 2) >> enc1 R')
              exact ⟨cfg', hstep, Or.inr hhalt⟩
        · dsimp only [step_BR_v]
          have h1 := step_BR_zero_succ ((v + 1) :: L) c M'' ((0 : Fin 2) >> enc1 R')
          simp only [inc1_cons] at h1
          have h2 := sim_el_pop (v + 2) L c M'' ((0 : Fin 2) >> enc1 R')
          dsimp only [el_pop] at h2
          exact stepPlus_trans h1 h2
    · rcases M' with _ | ⟨u, M''⟩
      · exact exit_BR_one_nil ((v + 1) :: L) R'
      · dsimp only [step_BR_v]
        have h1 := step_BR_one_cons ((v + 1) :: L) u M'' ((0 : Fin 2) >> enc1 R')
        have hn'' : M''.length ≤ n := by simp at hn; omega
        have h2 := sim_step_BR_v_aux n M'' u ((v + 1) :: L) R' hn''
        cases hres : step_BR_v u M'' with
        | none =>
          rw [hres] at h2
          exact closes_of_stepPlus_closesStar h1 (closesStar_of_closes h2)
        | some p =>
          rcases p with ⟨c, R⟩
          rw [hres] at h2
          dsimp only at h2 ⊢
          exact stepPlus_trans (stepPlus_trans h1 h2)
            (sim_fl_pop v L c R ((0 : Fin 2) >> enc1 R'))
    · dsimp only [step_BR_v]
      exact stepPlus_trans (step_BR_add_two ((v + 1) :: L) w M' ((0 : Fin 2) >> enc1 R'))
        (sim_fl_pop v L 0 (w :: M') ((0 : Fin 2) >> enc1 R'))

private theorem sim_step_BR_v (M : List ℕ) (v : ℕ) (L : List ℕ) (R' : List ℕ) :
    match step_BR_v v M with
    | none => Closes (ModeBR ((v + 1) :: L) M ((0 : Fin 2) >> enc1 R'))
    | some (c, R) =>
      (ModeBR ((v + 1) :: L) M ((0 : Fin 2) >> enc1 R')) [target_tm]⊢⁺
        ModeFL L ((c + 1) :: R) ((0 : Fin 2) >> enc1 R') :=
  sim_step_BR_v_aux M.length M v L R' (Nat.le_refl _)

private def ev_nat (x : ℕ) : ℕ := 1 - x % 2

private def ev_list : List ℕ → ℕ
  | [] => 0
  | x :: xs => ev_list xs + ev_nat x

@[simp] private theorem ev_list_nil : ev_list [] = 0 := rfl
@[simp] private theorem ev_list_cons (x : ℕ) (xs : List ℕ) : ev_list (x :: xs) = ev_list xs +
  ev_nat x := rfl

private def phaseU : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | _ + 4 => 2

private def measE (u : ℕ) (M : List ℕ) : ℕ := 3 * ev_list M + phaseU u

private def rem34 : List ℕ → List ℕ
  | 1 :: 3 :: rest => rem34 rest
  | 1 :: 4 :: rest => rem34 rest
  | r => r

private def ind2 : List ℕ → ℕ
  | 1 :: (k + 2) :: _ => 1 - k % 2
  | _ => 0

private def measE2 (r : List ℕ) : ℕ := 2 * ev_list r - ind2 r

private def even_part : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | a + 2 => even_part a + 2

private def wt2 : ℕ → ℕ
  | 0 => 11
  | 1 => 2
  | 2 => 13
  | 3 => 3
  | n + 4 => 17 + 2 * n

private def wt_ev : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 3
  | n + 4 => wt_ev (n + 2) + 2

private def w_list : List ℕ → ℕ
  | [] => 0
  | x :: xs => wt2 x + wt_ev x * ev_list xs + w_list xs

@[simp] private theorem w_list_nil : w_list [] = 0 := rfl
@[simp] private theorem w_list_cons (x : ℕ) (xs : List ℕ) :
    w_list (x :: xs) = wt2 x + wt_ev x * ev_list xs + w_list xs := rfl

@[simp] private theorem wt2_0 : wt2 0 = 11 := rfl
@[simp] private theorem wt2_1 : wt2 1 = 2 := rfl
@[simp] private theorem wt2_2 : wt2 2 = 13 := rfl
@[simp] private theorem wt2_3 : wt2 3 = 3 := rfl
@[simp] private theorem wt2_4 : wt2 4 = 17 := rfl
@[simp] private theorem wt2_6 : wt2 6 = 21 := rfl

@[simp] private theorem wt_ev_0 : wt_ev 0 = 0 := rfl
@[simp] private theorem wt_ev_1 : wt_ev 1 = 2 := rfl
@[simp] private theorem wt_ev_2 : wt_ev 2 = 0 := rfl
@[simp] private theorem wt_ev_3 : wt_ev 3 = 3 := rfl
@[simp] private theorem wt_ev_4 : wt_ev 4 = 2 := rfl
@[simp] private theorem wt_ev_6 : wt_ev 6 = 4 := rfl

@[simp] private theorem ev_nat_0 : ev_nat 0 = 1 := rfl
@[simp] private theorem ev_nat_1 : ev_nat 1 = 0 := rfl
private theorem ev_nat_succ (a : ℕ) : ev_nat (a + 1) = a % 2 := by
  unfold ev_nat; omega

private theorem el_pop_fst : ∀ (a : ℕ) (R : List ℕ), (el_pop a R).1 = a % 2
  | 0, _ => rfl
  | 1, _ => rfl
  | a' + 2, R => by
    rw [el_pop, el_pop_fst a' (1 :: R)]
    omega

private theorem ev_list_el_pop : ∀ (a : ℕ) (R : List ℕ), ev_list (el_pop a R).2 = ev_list R
  | 0, _ => rfl
  | 1, _ => rfl
  | a' + 2, R => by
    rw [el_pop, ev_list_el_pop a' (1 :: R)]
    rfl

private theorem w_list_el_pop : ∀ (a : ℕ) (R : List ℕ),
    w_list (el_pop a R).2 = even_part a * (1 + ev_list R) + w_list R
  | 0, R => by simp [el_pop, even_part]
  | 1, R => by simp [el_pop, even_part]
  | a' + 2, R => by
    rw [el_pop, w_list_el_pop a' (1 :: R), even_part]
    have hev : ev_list (1 :: R) = ev_list R := rfl
    have hw : w_list (1 :: R) = 2 + 2 * ev_list R + w_list R := rfl
    rw [hev, hw, Nat.right_distrib]
    omega

private theorem even_part_spec : ∀ (a : ℕ), even_part a + a % 2 = a
  | 0 => rfl
  | 1 => rfl
  | a' + 2 => by
    have h := even_part_spec a'
    rw [even_part]
    omega

private theorem step_BR_v_of_ne_zero (M : List ℕ) (h_nz : ∀ t, M ≠ 0 :: t) :
    match step_BR_v 0 M with
    | none => ∀ v, step_BR_v v M = none
    | some (c, R0) =>
      ∃ c0, c = c0 + 3 ∧ ∀ v, step_BR_v v M = some (fl_pop v c0 R0) := by
  rcases M with _ | ⟨_ | _ | w, M'⟩
  · intro v; rfl
  · exact False.elim (h_nz M' rfl)
  · rcases M' with _ | ⟨u, M''⟩
    · intro v; rfl
    · dsimp only [step_BR_v]
      cases hres : step_BR_v u M'' with
      | none => intro v; dsimp only
      | some p =>
        rcases p with ⟨c0, R0⟩
        refine ⟨c0, rfl, fun v => rfl⟩
  · dsimp only [step_BR_v]
    refine ⟨0, rfl, fun v => rfl⟩

private theorem step_BR_succ_fst_le_one (a : ℕ) (M' : List ℕ) (c0 : ℕ) (R0 : List ℕ)
    (h : step_BR_v (a + 1) M' = some (c0, R0)) : c0 ≤ 1 := by
  rcases M' with _ | ⟨_ | _ | w, M''⟩
  · cases h
  · rcases M'' with _ | ⟨_ | c1, M'''⟩
    · cases h
    · rcases M''' with _ | ⟨_ | c2, M''''⟩
      · cases h
      · dsimp only [step_BR_v] at h
        injection h with hEq
        have hfst := congrArg Prod.fst hEq
        rw [el_pop_fst] at hfst
        omega
      · cases h
    · dsimp only [step_BR_v] at h
      injection h with hEq
      have hfst := congrArg Prod.fst hEq
      rw [el_pop_fst] at hfst
      omega
  · rcases M'' with _ | ⟨u, M'''⟩
    · cases h
    · dsimp only [step_BR_v] at h
      cases hres : step_BR_v u M''' with
      | none => rw [hres] at h; cases h
      | some p =>
        rcases p with ⟨c1, R1⟩
        rw [hres] at h
        dsimp only [fl_pop] at h
        injection h with hEq
        have hfst := congrArg Prod.fst hEq
        rw [el_pop_fst] at hfst
        omega
  · dsimp only [step_BR_v, fl_pop] at h
    injection h with hEq
    have hfst := congrArg Prod.fst hEq
    rw [el_pop_fst] at hfst
    omega

private theorem step_BR_v_ev : ∀ (n : ℕ) (M : List ℕ) (v c : ℕ) (R : List ℕ),
    M.length ≤ n →
    step_BR_v v M = some (c, R) →
    ev_list R ≤ ev_list M ∧ c % 2 + ev_list R ≤ ev_nat v + ev_list M ∧
    ((∃ t, M = 0 :: t) → ev_list R < ev_list M)
  | 0, M, v, c, R, hn, h => by
    rcases M with _ | ⟨d, M'⟩
    · cases h
    · simp at hn
  | n + 1, M, v, c, R, hn, h => by
    rcases M with _ | ⟨_ | _ | w, M'⟩
    · cases h
    · rcases M' with _ | ⟨_ | c1, M''⟩
      · cases h
      · rcases M'' with _ | ⟨_ | c2, M'''⟩
        · cases h
        · dsimp only [step_BR_v] at h
          injection h with hEq
          have hfst := congrArg Prod.fst hEq
          have hsnd := congrArg Prod.snd hEq
          rw [el_pop_fst] at hfst
          have hev := ev_list_el_pop v (3 :: M''')
          rw [hsnd] at hev
          simp only [ev_list_cons, ev_nat] at hev ⊢
          omega
        · cases h
      · dsimp only [step_BR_v] at h
        injection h with hEq
        have hfst := congrArg Prod.fst hEq
        have hsnd := congrArg Prod.snd hEq
        rw [el_pop_fst] at hfst
        have hev := ev_list_el_pop v (1 :: (c1 + 1) :: M'')
        rw [hsnd] at hev
        simp only [ev_list_cons, ev_nat] at hev ⊢
        omega
    · rcases M' with _ | ⟨u, M''⟩
      · cases h
      · dsimp only [step_BR_v] at h
        cases hres : step_BR_v u M'' with
        | none => rw [hres] at h; cases h
        | some p =>
          rcases p with ⟨c1, R1⟩
          rw [hres] at h
          dsimp only at h
          have hn' : M''.length ≤ n := by simp at hn; omega
          have ⟨ih1, ih2, _⟩ := step_BR_v_ev n M'' u c1 R1 hn' hres
          rcases v with _ | a
          · dsimp only [fl_pop] at h
            injection h with hEq
            have hfst : c1 + 3 = c := congrArg Prod.fst hEq
            have hsnd : R1 = R := congrArg Prod.snd hEq
            rw [← hfst, ← hsnd]
            refine ⟨?_, ?_, fun ⟨t, ht⟩ => by injection ht with hd; omega⟩
            · simp only [ev_list_cons, ev_nat] at ih2 ⊢; omega
            · simp only [ev_list_cons, ev_nat] at ih2 ⊢; omega
          · dsimp only [fl_pop] at h
            injection h with hEq
            have hfst := congrArg Prod.fst hEq
            have hsnd := congrArg Prod.snd hEq
            rw [el_pop_fst] at hfst
            have hev := ev_list_el_pop a ((c1 + 3) :: R1)
            rw [hsnd] at hev
            refine ⟨?_, ?_, fun ⟨t, ht⟩ => by injection ht with hd; omega⟩
            · simp only [ev_list_cons, ev_nat] at hev ih2 ⊢; omega
            · simp only [ev_list_cons, ev_nat] at hev ih2 ⊢; omega
    · dsimp only [step_BR_v] at h
      rcases v with _ | a
      · dsimp only [fl_pop] at h
        injection h with hEq
        have hfst : 3 = c := congrArg Prod.fst hEq
        have hsnd : w :: M' = R := congrArg Prod.snd hEq
        rw [← hfst, ← hsnd]
        refine ⟨?_, ?_, fun ⟨t, ht⟩ => by injection ht with hd; omega⟩
        · simp only [ev_list_cons, ev_nat]; omega
        · simp only [ev_list_cons, ev_nat]; omega
      · dsimp only [fl_pop] at h
        injection h with hEq
        have hfst := congrArg Prod.fst hEq
        have hsnd := congrArg Prod.snd hEq
        rw [el_pop_fst] at hfst
        have hev := ev_list_el_pop a (3 :: w :: M')
        rw [hsnd] at hev
        refine ⟨?_, ?_, fun ⟨t, ht⟩ => by injection ht with hd; omega⟩
        · simp only [ev_list_cons, ev_nat] at hev ⊢; omega
        · simp only [ev_list_cons, ev_nat] at hev ⊢; omega

private theorem step_BR_0_c0_le_one_or_lt (M : List ℕ) (c0 : ℕ) (R0 : List ℕ)
    (h_nz : ∀ t, M ≠ 0 :: t)
    (h : step_BR_v 0 M = some (c0 + 3, R0)) :
    c0 % 2 + ev_list R0 ≤ ev_list M ∧ (c0 ≤ 1 ∨ ev_list R0 < ev_list M) := by
  have h1 := step_BR_v_of_ne_zero M h_nz
  rw [h] at h1
  dsimp only at h1
  obtain ⟨c0', hc0', hv⟩ := h1
  have hc0eq : c0' = c0 := by omega
  rw [hc0eq] at hv
  have hv1 := hv 1
  dsimp only [fl_pop, el_pop] at hv1
  have ⟨hev1, _, _⟩ := step_BR_v_ev M.length M 1 0 ((c0 + 3) :: R0) (Nat.le_refl _) hv1
  simp only [ev_list_cons, ev_nat] at hev1
  refine ⟨by omega, ?_⟩
  rcases M with _ | ⟨_ | _ | w, M'⟩
  · cases h
  · exact False.elim (h_nz M' rfl)
  · rcases M' with _ | ⟨_ | a, M''⟩
    · cases h
    · dsimp only [step_BR_v] at h
      cases hres : step_BR_v 0 M'' with
      | none => rw [hres] at h; cases h
      | some p =>
        rcases p with ⟨c1, R1⟩
        rw [hres] at h
        dsimp only [fl_pop] at h
        injection h with hEq
        have hsnd : R1 = R0 := congrArg Prod.snd hEq
        rw [← hsnd]
        have ⟨hevM'', _, _⟩ := step_BR_v_ev M''.length M'' 0 c1 R1 (Nat.le_refl _) hres
        right
        simp only [ev_list_cons, ev_nat]
        omega
    · dsimp only [step_BR_v] at h
      cases hres : step_BR_v (a + 1) M'' with
      | none => rw [hres] at h; cases h
      | some p =>
        rcases p with ⟨c1, R1⟩
        rw [hres] at h
        dsimp only [fl_pop] at h
        injection h with hEq
        have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
        have hc1 : c0 = c1 := by omega
        rw [hc1]
        left
        exact step_BR_succ_fst_le_one a M'' c1 R1 hres
  · dsimp only [step_BR_v, fl_pop] at h
    injection h with hEq
    have hfst : 3 = c0 + 3 := congrArg Prod.fst hEq
    left; omega

private theorem wt2_lt_add_two : ∀ w : ℕ, wt2 w < wt2 (w + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | _ + 4 => by dsimp only [wt2]; omega

private theorem wt_ev_le_add_two : ∀ w : ℕ, wt_ev w ≤ wt_ev (w + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | _ + 4 => by dsimp only [wt_ev]; omega

private theorem ev_nat_le_add_two : ∀ w : ℕ, ev_nat w ≤ ev_nat (w + 2)
  | 0 => by decide
  | 1 => by decide
  | _ + 2 => by dsimp only [ev_nat]; omega

private theorem even_part_le_wt_ev : ∀ a : ℕ, even_part a ≤ wt_ev (a + 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | a + 3 => by
    have ih : even_part (a + 1) ≤ wt_ev (a + 2) := even_part_le_wt_ev (a + 1)
    change even_part (a + 1) + 2 ≤ wt_ev (a + 2) + 2
    omega

private theorem even_part_even_wt_ev : ∀ a : ℕ, a % 2 = 0 →
    even_part a + 1 ≤ wt_ev (a + 1)
  | 0, _ => by decide
  | 1, h => by omega
  | 2, _ => by decide
  | a + 3, h => by
    have ih : even_part (a + 1) + 1 ≤ wt_ev (a + 2) := even_part_even_wt_ev (a + 1) (by omega)
    change even_part (a + 1) + 2 + 1 ≤ wt_ev (a + 2) + 2
    omega

private theorem even_part_even_wt2 : ∀ a : ℕ, a % 2 = 0 →
    even_part a + 1 ≤ wt2 (a + 1)
  | 0, _ => by decide
  | 1, h => by omega
  | 2, _ => by decide
  | a + 3, _ => by
    have hep := even_part_spec (a + 3)
    dsimp only [wt2]
    omega

private theorem even_part_odd_bound : ∀ a : ℕ, a % 2 = 1 →
    even_part a + 10 ≤ wt2 (a + 1)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, h => by omega
  | a + 3, _ => by
    have hep := even_part_spec (a + 3)
    dsimp only [wt2]
    omega

private theorem w_list_step_case1 (a : ℕ) (R1 R_tail : List ℕ)
    (hevR1 : ev_list R1 = ev_list R_tail)
    (hwR1 : w_list R1 = even_part (a + 1) * (1 + ev_list R_tail) +
      (2 + 2 * ev_list R_tail + w_list R_tail))
    (ha : (a + 1) % 2 = 1) :
    w_list (4 :: R1) <
      w_list (1 :: (a + 1) :: 0 :: R_tail) + 3 * (1 + ev_list (1 :: (a + 1) :: 0 :: R_tail)) := by
  have hep0 := even_part_spec a
  have hep1 := even_part_spec (a + 1)
  have heq_ep : even_part (a + 1) = even_part a := by omega
  rw [heq_ep, Nat.add_comm 1 (ev_list R_tail)] at hwR1
  have hle_mul := Nat.mul_le_mul_right (ev_list R_tail + 1) (even_part_le_wt_ev a)
  simp only [w_list_cons, wt2_0, wt2_1, wt2_4, wt_ev_0, wt_ev_1, wt_ev_4,
    ev_list_cons, ev_nat_0, ev_nat_succ]
  rw [hevR1]
  omega

private theorem w_list_step_case2 (a c1 : ℕ) (R1 R_sub M'' : List ℕ)
    (hc1 : c1 = a % 2)
    (hevR1 : ev_list R1 = ev_list M'')
    (hwR1 : w_list R1 = even_part a * (1 + ev_list M'') + w_list R_sub)
    (ih : w_list R_sub < w_list M'' + 3 * (1 + ev_list M'')) :
    w_list ((c1 + 3) :: R1) <
      w_list (1 :: (a + 1) :: M'') + 3 * (1 + ev_list (1 :: (a + 1) :: M'')) := by
  have hdistr := Nat.mul_add (even_part a) 1 (ev_list M'')
  by_cases ha : a % 2 = 0
  · have hc1_0 : c1 = 0 := by omega
    rw [hc1_0]
    change w_list (3 :: R1) <
      w_list (1 :: (a + 1) :: M'') + 3 * (1 + ev_list (1 :: (a + 1) :: M''))
    have hb1 := even_part_even_wt2 a ha
    have hb2 := Nat.mul_le_mul_right (ev_list M'') (even_part_even_wt_ev a ha)
    have hdistr2 := Nat.add_mul (even_part a) 1 (ev_list M'')
    simp only [w_list_cons, wt2_1, wt2_3, wt_ev_1, wt_ev_3, ev_list_cons, ev_nat_succ]
    rw [hevR1]
    omega
  · have ha1 : a % 2 = 1 := by omega
    have hc1_1 : c1 = 1 := by omega
    rw [hc1_1]
    change w_list (4 :: R1) <
      w_list (1 :: (a + 1) :: M'') + 3 * (1 + ev_list (1 :: (a + 1) :: M''))
    have hb1 := even_part_odd_bound a ha1
    have hb2 := Nat.mul_le_mul_right (ev_list M'') (even_part_le_wt_ev a)
    simp only [w_list_cons, wt2_1, wt2_4, wt_ev_1, wt_ev_4, ev_list_cons, ev_nat_succ]
    rw [hevR1]
    omega

private theorem w_list_step_case3 (w : ℕ) (M' : List ℕ) :
    w_list (3 :: w :: M') < w_list ((w + 2) :: M') + 3 * (1 + ev_list ((w + 2) :: M')) := by
  have h1 := wt2_lt_add_two w
  have h2 := Nat.mul_le_mul_right (ev_list M') (wt_ev_le_add_two w)
  have h3 := ev_nat_le_add_two w
  simp only [w_list_cons, wt2_3, wt_ev_3, ev_list_cons]
  omega

private theorem w_list_step_BR_0 : ∀ (n : ℕ) (M : List ℕ) (c0 : ℕ) (R0 : List ℕ),
    M.length ≤ n →
    (∀ t, M ≠ 0 :: t) →
    step_BR_v 0 M = some (c0 + 3, R0) →
    c0 % 2 + ev_list R0 = ev_list M →
    w_list ((c0 + 3) :: R0) < w_list M + 3 * (1 + ev_list M)
  | 0, M, c0, R0, hn, _, h, _ => by
    rcases M with _ | ⟨d, M'⟩
    · cases h
    · simp at hn
  | n + 1, M, c0, R0, hn, h_nz, h, h_ev => by
    rcases M with _ | ⟨_ | _ | w, M'⟩
    · cases h
    · exact False.elim (h_nz M' rfl)
    · rcases M' with _ | ⟨_ | a, M''⟩
      · cases h
      · dsimp only [step_BR_v] at h
        cases hres : step_BR_v 0 M'' with
        | none => rw [hres] at h; cases h
        | some p =>
          rcases p with ⟨c1, R1⟩
          rw [hres] at h
          dsimp only [fl_pop] at h
          injection h with hEq
          have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
          have hsnd : R1 = R0 := congrArg Prod.snd hEq
          have hc1 : c0 = c1 := by omega
          rw [hc1, ← hsnd] at h_ev ⊢
          have ⟨hev1, _, hlt0⟩ := step_BR_v_ev M''.length M'' 0 c1 R1 (Nat.le_refl _) hres
          have h_nz'' : ∀ t, M'' ≠ 0 :: t := by
            intro t ht
            have hlt := hlt0 ⟨t, ht⟩
            simp only [ev_list_cons, ev_nat] at h_ev
            omega
          have h_ne0 := step_BR_v_of_ne_zero M'' h_nz''
          rw [hres] at h_ne0
          dsimp only at h_ne0
          obtain ⟨c2, hc2, _⟩ := h_ne0
          rw [hc2] at hres h_ev ⊢
          have ⟨hb1, hb2⟩ := step_BR_0_c0_le_one_or_lt M'' c2 R1 h_nz'' hres
          simp only [ev_list_cons, ev_nat] at h_ev
          have hc2_zero : c2 = 0 := by omega
          rw [hc2_zero] at hres h_ev ⊢
          have hev_eq : 0 % 2 + ev_list R1 = ev_list M'' := by omega
          have hn'' : M''.length ≤ n := by simp at hn; omega
          have ih := w_list_step_BR_0 n M'' 0 R1 hn'' h_nz'' hres hev_eq
          change w_list (3 :: R1) < w_list M'' + 3 * (1 + ev_list M'') at ih
          change w_list (6 :: R1) <
            w_list (1 :: 0 :: M'') + 3 * (1 + ev_list (1 :: 0 :: M''))
          simp only [w_list_cons, wt2_0, wt2_1, wt2_3, wt2_6, wt_ev_0, wt_ev_1, wt_ev_3, wt_ev_6,
            ev_list_cons, ev_nat_0, ev_nat_1] at ih ⊢
          omega
      · dsimp only [step_BR_v] at h
        cases hres : step_BR_v (a + 1) M'' with
        | none => rw [hres] at h; cases h
        | some p =>
          rcases p with ⟨c1, R1⟩
          rw [hres] at h
          dsimp only [fl_pop] at h
          injection h with hEq
          have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
          have hsnd : R1 = R0 := congrArg Prod.snd hEq
          have hc1 : c0 = c1 := by omega
          rw [hc1, ← hsnd] at h_ev ⊢
          rcases M'' with _ | ⟨_ | d2, M'''⟩
          · cases hres
          · rcases M''' with _ | ⟨_ | c2, M''''⟩
            · cases hres
            · rcases M'''' with _ | ⟨_ | c3, M5⟩
              · cases hres
              · dsimp only [step_BR_v] at hres
                injection hres with hEq2
                have hfst2 := congrArg Prod.fst hEq2
                have hsnd2 := congrArg Prod.snd hEq2
                rw [el_pop_fst] at hfst2
                have hev2 := ev_list_el_pop (a + 1) (3 :: M5)
                rw [hsnd2] at hev2
                simp only [ev_list_cons, ev_nat] at hev2 h_ev
                omega
              · cases hres
            · dsimp only [step_BR_v] at hres
              injection hres with hEq2
              have hfst2 := congrArg Prod.fst hEq2
              have hsnd2 := congrArg Prod.snd hEq2
              rw [el_pop_fst] at hfst2
              have hev2 := ev_list_el_pop (a + 1) (1 :: (c2 + 1) :: M'''')
              have hw2 := w_list_el_pop (a + 1) (1 :: (c2 + 1) :: M'''')
              rw [hsnd2] at hev2 hw2
              have hev1 : ev_list (1 :: (c2 + 1) :: M'''') = ev_list ((c2 + 1) :: M'''') := rfl
              have hw1 : w_list (1 :: (c2 + 1) :: M'''') =
                  2 + 2 * ev_list ((c2 + 1) :: M'''') + w_list ((c2 + 1) :: M'''') := rfl
              rw [hev1] at hev2 hw2
              rw [hw1] at hw2
              have hc1_eq : c1 = 1 := by
                simp only [ev_list_cons, ev_nat] at hev2 h_ev
                omega
              rw [hc1_eq] at hfst2 ⊢
              exact w_list_step_case1 a R1 ((c2 + 1) :: M'''') hev2 hw2 hfst2
          · have h_nz'' : ∀ t, (d2 + 1) :: M''' ≠ 0 :: t := fun t ht => by
              injection ht with hd; omega
            have h_ne0 := step_BR_v_of_ne_zero ((d2 + 1) :: M''') h_nz''
            cases hres0 : step_BR_v 0 ((d2 + 1) :: M''') with
            | none =>
              rw [hres0] at h_ne0
              have hnone := h_ne0 (a + 1)
              rw [hres] at hnone; cases hnone
            | some p0 =>
              rcases p0 with ⟨c2_3, R2⟩
              rw [hres0] at h_ne0
              dsimp only at h_ne0
              obtain ⟨c2, hc2, hv⟩ := h_ne0
              rw [hc2] at hres0
              have hva := hv (a + 1)
              rw [hres] at hva
              dsimp only [fl_pop] at hva
              injection hva with hEq2
              have hfst2 : (el_pop a ((c2 + 3) :: R2)).1 = c1 := congrArg Prod.fst hEq2.symm
              have hsnd2 : (el_pop a ((c2 + 3) :: R2)).2 = R1 := congrArg Prod.snd hEq2.symm
              rw [el_pop_fst] at hfst2
              have hev2 := ev_list_el_pop a ((c2 + 3) :: R2)
              have hw2 := w_list_el_pop a ((c2 + 3) :: R2)
              rw [hsnd2] at hev2 hw2
              have hev_M'' : c2 % 2 + ev_list R2 = ev_list ((d2 + 1) :: M''') := by
                simp only [ev_list_cons, ev_nat] at hev2 h_ev ⊢; omega
              have hn'' : ((d2 + 1) :: M''').length ≤ n := by simp at hn ⊢; omega
              have ih := w_list_step_BR_0 n ((d2 + 1) :: M''') c2 R2 hn'' h_nz'' hres0 hev_M''
              have hev_c2 : ev_list ((c2 + 3) :: R2) = ev_list ((d2 + 1) :: M''') := by
                simp only [ev_list_cons, ev_nat] at hev_M'' ⊢; omega
              rw [hev_c2] at hev2 hw2
              exact w_list_step_case2 a c1 R1 ((c2 + 3) :: R2) ((d2 + 1) :: M''')
                hfst2.symm hev2 hw2 ih
    · dsimp only [step_BR_v, fl_pop] at h
      injection h with hEq
      have hfst : 3 = c0 + 3 := congrArg Prod.fst hEq
      have hsnd : w :: M' = R0 := congrArg Prod.snd hEq
      have hc0_0 : c0 = 0 := by omega
      rw [hc0_0, ← hsnd]
      exact w_list_step_case3 w M'

private theorem ev_list_rem34_le : ∀ (L : List ℕ), ev_list (rem34 L) ≤ ev_list L
  | 1 :: 3 :: rest => by
    have ih := ev_list_rem34_le rest
    rw [rem34]
    simp only [ev_list_cons, ev_nat]
    omega
  | 1 :: 4 :: rest => by
    have ih := ev_list_rem34_le rest
    rw [rem34]
    simp only [ev_list_cons, ev_nat]
    omega
  | [] => Nat.le_refl _
  | 0 :: _ => Nat.le_refl _
  | (_ + 2) :: _ => Nat.le_refl _
  | [1] => Nat.le_refl _
  | 1 :: 0 :: _ => Nat.le_refl _
  | 1 :: 1 :: _ => Nat.le_refl _
  | 1 :: 2 :: _ => Nat.le_refl _
  | 1 :: (_ + 5) :: _ => Nat.le_refl _

private theorem w_list_rem34_le : ∀ (L : List ℕ), w_list (rem34 L) ≤ w_list L
  | 1 :: 3 :: rest => by
    have ih := w_list_rem34_le rest
    rw [rem34]
    have hw : w_list (1 :: 3 :: rest) =
        2 + 2 * (ev_list rest + 0) + (3 + 3 * ev_list rest + w_list rest) := rfl
    rw [hw]
    omega
  | 1 :: 4 :: rest => by
    have ih := w_list_rem34_le rest
    rw [rem34]
    have hw : w_list (1 :: 4 :: rest) =
        2 + 2 * (ev_list rest + 1) + (17 + 2 * ev_list rest + w_list rest) := rfl
    rw [hw]
    omega
  | [] => Nat.le_refl _
  | 0 :: _ => Nat.le_refl _
  | (_ + 2) :: _ => Nat.le_refl _
  | [1] => Nat.le_refl _
  | 1 :: 0 :: _ => Nat.le_refl _
  | 1 :: 1 :: _ => Nat.le_refl _
  | 1 :: 2 :: _ => Nat.le_refl _
  | 1 :: (_ + 5) :: _ => Nat.le_refl _

private theorem ind2_le_one : ∀ (L : List ℕ), ind2 L ≤ 1
  | 1 :: (k + 2) :: _ => by rw [ind2]; omega
  | [] => Nat.zero_le 1
  | 0 :: _ => Nat.zero_le 1
  | (_ + 2) :: _ => Nat.zero_le 1
  | [1] => Nat.zero_le 1
  | 1 :: 0 :: _ => Nat.zero_le 1
  | 1 :: 1 :: _ => Nat.zero_le 1

private theorem rem34_eq_self : ∀ (M : List ℕ),
    (∀ rest, M ≠ 1 :: 3 :: rest) → (∀ rest, M ≠ 1 :: 4 :: rest) → rem34 M = M
  | 1 :: 3 :: rest, h13, _ => False.elim (h13 rest rfl)
  | 1 :: 4 :: rest, _, h14 => False.elim (h14 rest rfl)
  | [], _, _ => rfl
  | 0 :: _, _, _ => rfl
  | (_ + 2) :: _, _, _ => rfl
  | [1], _, _ => rfl
  | 1 :: 0 :: _, _, _ => rfl
  | 1 :: 1 :: _, _, _ => rfl
  | 1 :: 2 :: _, _, _ => rfl
  | 1 :: (_ + 5) :: _, _, _ => rfl

private theorem ind2_eq_zero_of_not_even : ∀ (M : List ℕ),
    (∀ k rest, M = 1 :: (k + 2) :: rest → k % 2 ≠ 0) → ind2 M = 0
  | 1 :: (k + 2) :: rest, h => by
    have hk := h k rest rfl
    rw [ind2]
    omega
  | [], _ => rfl
  | 0 :: _, _ => rfl
  | (_ + 2) :: _, _ => rfl
  | [1], _ => rfl
  | 1 :: 0 :: _, _ => rfl
  | 1 :: 1 :: _, _ => rfl

private theorem measE2_lt_of_ev_list_lt {L1 L2 : List ℕ} (h : ev_list L1 < ev_list L2) :
    measE2 L1 < measE2 L2 := by
  have h1 := ind2_le_one L1
  have h2 := ind2_le_one L2
  unfold measE2
  omega

private theorem step_BR_0_decreases : ∀ (n : ℕ) (M : List ℕ) (c0 : ℕ) (R0 : List ℕ),
    M.length ≤ n →
    (∀ t, M ≠ 0 :: t) →
    step_BR_v 0 M = some (c0 + 3, R0) →
    c0 % 2 + ev_list R0 = ev_list M →
    measE2 (rem34 (1 :: (c0 + 3) :: R0)) < measE2 (rem34 M) ∨
      (measE2 (rem34 (1 :: (c0 + 3) :: R0)) = measE2 (rem34 M) ∧
        w_list (rem34 (1 :: (c0 + 3) :: R0)) < w_list (rem34 M))
  | 0, M, c0, R0, hn, _, h, _ => by
    rcases M with _ | ⟨_, _⟩
    · cases h
    · simp at hn
  | n + 1, M, c0, R0, hn, h_nz, h, h_ev => by
    by_cases h13 : ∃ rest, M = 1 :: 3 :: rest
    · obtain ⟨rest, rfl⟩ := h13
      rw [show rem34 (1 :: 3 :: rest) = rem34 rest from rfl]
      dsimp only [step_BR_v] at h
      cases hres : step_BR_v 3 rest with
      | none => rw [hres] at h; cases h
      | some p =>
        rcases p with ⟨c1, R1⟩
        rw [hres] at h
        dsimp only [fl_pop] at h
        injection h with hEq
        have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
        have hsnd : R1 = R0 := congrArg Prod.snd hEq
        have hc1 : c0 = c1 := by omega
        rw [hc1, ← hsnd] at h_ev ⊢
        by_cases h_nz_r : ∃ t, rest = 0 :: t
        · have ⟨_, _, hlt0⟩ := step_BR_v_ev rest.length rest 3 c1 R1 (Nat.le_refl _) hres
          have hlt := hlt0 h_nz_r
          have hc1_le := step_BR_succ_fst_le_one 2 rest c1 R1 hres
          simp only [ev_list_cons, ev_nat] at h_ev
          have hc1_1 : c1 = 1 := by omega
          rw [hc1_1]
          rw [show rem34 (1 :: (1 + 3) :: R1) = rem34 R1 from rfl]
          left
          apply measE2_lt_of_ev_list_lt
          have hrem := ev_list_rem34_le R1
          have hrem_r : rem34 rest = rest := by
            obtain ⟨t, rfl⟩ := h_nz_r; rfl
          rw [hrem_r]
          omega
        · have h_nz' : ∀ t, rest ≠ 0 :: t := fun t ht => h_nz_r ⟨t, ht⟩
          have h_ne0 := step_BR_v_of_ne_zero rest h_nz'
          cases hres0 : step_BR_v 0 rest with
          | none =>
            rw [hres0] at h_ne0
            have hnone := h_ne0 3
            rw [hres] at hnone; cases hnone
          | some p0 =>
            rcases p0 with ⟨c2_3, R2⟩
            rw [hres0] at h_ne0
            dsimp only at h_ne0
            obtain ⟨c2, hc2, hv⟩ := h_ne0
            rw [hc2] at hres0
            have hv3 := hv 3
            rw [hres] at hv3
            dsimp only [fl_pop, el_pop] at hv3
            injection hv3 with hEq2
            have hfst2 : c1 = 0 := congrArg Prod.fst hEq2
            have hsnd2 : R1 = 1 :: (c2 + 3) :: R2 := congrArg Prod.snd hEq2
            rw [hfst2, hsnd2] at h_ev ⊢
            rw [show rem34 (1 :: (0 + 3) :: 1 :: (c2 + 3) :: R2) =
              rem34 (1 :: (c2 + 3) :: R2) from rfl]
            have hev_r : c2 % 2 + ev_list R2 = ev_list rest := by
              simp only [ev_list_cons, ev_nat] at h_ev; omega
            have hn' : rest.length ≤ n := by simp at hn; omega
            exact step_BR_0_decreases n rest c2 R2 hn' h_nz' hres0 hev_r
    · by_cases h14 : ∃ rest, M = 1 :: 4 :: rest
      · obtain ⟨rest, rfl⟩ := h14
        rw [show rem34 (1 :: 4 :: rest) = rem34 rest from rfl]
        dsimp only [step_BR_v] at h
        cases hres : step_BR_v 4 rest with
        | none => rw [hres] at h; cases h
        | some p =>
          rcases p with ⟨c1, R1⟩
          rw [hres] at h
          dsimp only [fl_pop] at h
          injection h with hEq
          have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
          have hsnd : R1 = R0 := congrArg Prod.snd hEq
          have hc1 : c0 = c1 := by omega
          rw [hc1, ← hsnd] at h_ev ⊢
          by_cases h_nz_r : ∃ t, rest = 0 :: t
          · have ⟨_, _, hlt0⟩ := step_BR_v_ev rest.length rest 4 c1 R1 (Nat.le_refl _) hres
            have hlt := hlt0 h_nz_r
            have hc1_le := step_BR_succ_fst_le_one 3 rest c1 R1 hres
            simp only [ev_list_cons, ev_nat] at h_ev
            have hc1_1 : c1 = 1 := by omega
            rw [hc1_1]
            rw [show rem34 (1 :: (1 + 3) :: R1) = rem34 R1 from rfl]
            left
            apply measE2_lt_of_ev_list_lt
            have hrem := ev_list_rem34_le R1
            have hrem_r : rem34 rest = rest := by
              obtain ⟨t, rfl⟩ := h_nz_r; rfl
            rw [hrem_r]
            omega
          · have h_nz' : ∀ t, rest ≠ 0 :: t := fun t ht => h_nz_r ⟨t, ht⟩
            have h_ne0 := step_BR_v_of_ne_zero rest h_nz'
            cases hres0 : step_BR_v 0 rest with
            | none =>
              rw [hres0] at h_ne0
              have hnone := h_ne0 4
              rw [hres] at hnone; cases hnone
            | some p0 =>
              rcases p0 with ⟨c2_3, R2⟩
              rw [hres0] at h_ne0
              dsimp only at h_ne0
              obtain ⟨c2, hc2, hv⟩ := h_ne0
              rw [hc2] at hres0
              have hv4 := hv 4
              rw [hres] at hv4
              dsimp only [fl_pop, el_pop] at hv4
              injection hv4 with hEq2
              have hfst2 : c1 = 1 := congrArg Prod.fst hEq2
              have hsnd2 : R1 = 1 :: (c2 + 3) :: R2 := congrArg Prod.snd hEq2
              rw [hfst2, hsnd2] at h_ev ⊢
              rw [show rem34 (1 :: (1 + 3) :: 1 :: (c2 + 3) :: R2) =
                rem34 (1 :: (c2 + 3) :: R2) from rfl]
              have hev_r : c2 % 2 + ev_list R2 = ev_list rest := by
                simp only [ev_list_cons, ev_nat] at h_ev; omega
              have hn' : rest.length ≤ n := by simp at hn; omega
              exact step_BR_0_decreases n rest c2 R2 hn' h_nz' hres0 hev_r
      · have hremM : rem34 M = M :=
          rem34_eq_self M (fun r hr => h13 ⟨r, hr⟩) (fun r hr => h14 ⟨r, hr⟩)
        rw [hremM]
        by_cases h10 : ∃ rest, M = 1 :: 0 :: rest
        · obtain ⟨rest, rfl⟩ := h10
          dsimp only [step_BR_v] at h
          cases hres : step_BR_v 0 rest with
          | none => rw [hres] at h; cases h
          | some p =>
            rcases p with ⟨c1, R1⟩
            rw [hres] at h
            dsimp only [fl_pop] at h
            injection h with hEq
            have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
            have hsnd : R1 = R0 := congrArg Prod.snd hEq
            have hc1 : c0 = c1 := by omega
            rw [hc1, ← hsnd] at h_ev ⊢
            have ⟨_, _, hlt0⟩ := step_BR_v_ev rest.length rest 0 c1 R1 (Nat.le_refl _) hres
            have h_nz_r : ∀ t, rest ≠ 0 :: t := by
              intro t ht
              have hlt := hlt0 ⟨t, ht⟩
              simp only [ev_list_cons, ev_nat] at h_ev; omega
            have h_ne0 := step_BR_v_of_ne_zero rest h_nz_r
            rw [hres] at h_ne0
            dsimp only at h_ne0
            obtain ⟨c2, hc2, _⟩ := h_ne0
            rw [hc2] at hres h_ev ⊢
            have ⟨hb1, hb2⟩ := step_BR_0_c0_le_one_or_lt rest c2 R1 h_nz_r hres
            simp only [ev_list_cons, ev_nat] at h_ev
            have hc2_0 : c2 = 0 := by omega
            rw [hc2_0] at h_ev ⊢
            rw [show rem34 (1 :: (0 + 3 + 3) :: R1) = 1 :: 6 :: R1 from rfl]
            left
            unfold measE2
            dsimp only [ind2]
            simp only [ev_list_cons, ev_nat] at h_ev ⊢
            omega
        · have ⟨_, hb2⟩ := step_BR_0_c0_le_one_or_lt M c0 R0 h_nz h
          have hc0_le : c0 ≤ 1 := by
            rcases hb2 with hle | hlt
            · exact hle
            · rcases M with _ | ⟨_ | _ | w, M'⟩
              · cases h
              · exact False.elim (h_nz _ rfl)
              · rcases M' with _ | ⟨_ | a, M''⟩
                · cases h
                · exact False.elim (h10 ⟨M'', rfl⟩)
                · dsimp only [step_BR_v] at h
                  cases hres : step_BR_v (a + 1) M'' with
                  | none => rw [hres] at h; cases h
                  | some p =>
                    rcases p with ⟨c1, R1⟩
                    rw [hres] at h
                    dsimp only [fl_pop] at h
                    injection h with hEq
                    have hfst : c1 + 3 = c0 + 3 := congrArg Prod.fst hEq
                    have hc1 : c0 = c1 := by omega
                    rw [hc1]
                    exact step_BR_succ_fst_le_one a M'' c1 R1 hres
              · dsimp only [step_BR_v, fl_pop] at h
                injection h with hEq
                have hfst : 3 = c0 + 3 := congrArg Prod.fst hEq
                omega
          rcases c0 with _ | _ | c0'
          · -- c0 = 0
            rw [show rem34 (1 :: (0 + 3) :: R0) = rem34 R0 from rfl]
            have hw0 := w_list_step_BR_0 (n + 1) M 0 R0 hn h_nz h h_ev
            change w_list (3 :: R0) < w_list M + 3 * (1 + ev_list M) at hw0
            simp only [w_list_cons, wt2_3, wt_ev_3] at hw0
            have hw_rem := w_list_rem34_le R0
            have hev_rem := ev_list_rem34_le R0
            have hind_M : ind2 M = 0 := by
              apply ind2_eq_zero_of_not_even M
              intro k M'' hM hk
              rw [hM] at h h_ev
              dsimp only [step_BR_v] at h
              cases hres : step_BR_v (k + 2) M'' with
              | none => rw [hres] at h; cases h
              | some p =>
                rcases p with ⟨c1, R1⟩
                rw [hres] at h
                dsimp only [fl_pop] at h
                injection h with hEq
                have hfst : c1 + 3 = 3 := congrArg Prod.fst hEq
                have hsnd : R1 = R0 := congrArg Prod.snd hEq
                have hc1_0 : c1 = 0 := by omega
                rw [hc1_0] at hres
                rw [← hsnd] at h_ev
                by_cases h_nz'' : ∃ t, M'' = 0 :: t
                · have ⟨_, _, hlt0⟩ := step_BR_v_ev M''.length M'' (k + 2) 0 R1 (Nat.le_refl _) hres
                  have hlt := hlt0 h_nz''
                  simp only [ev_list_cons, ev_nat] at h_ev
                  omega
                · have h_nz''' : ∀ t, M'' ≠ 0 :: t := fun t ht => h_nz'' ⟨t, ht⟩
                  have h_ne0 := step_BR_v_of_ne_zero M'' h_nz'''
                  cases hres0 : step_BR_v 0 M'' with
                  | none =>
                    rw [hres0] at h_ne0
                    have hnone := h_ne0 (k + 2)
                    rw [hres] at hnone; cases hnone
                  | some p0 =>
                    rcases p0 with ⟨c2_3, R2⟩
                    rw [hres0] at h_ne0
                    dsimp only at h_ne0
                    obtain ⟨c2, _, hv⟩ := h_ne0
                    have hvk := hv (k + 2)
                    rw [hres] at hvk
                    dsimp only [fl_pop] at hvk
                    injection hvk with hEq2
                    have hfst2 := congrArg Prod.fst hEq2
                    rw [el_pop_fst] at hfst2
                    omega
            have hind_R0 := ind2_le_one (rem34 R0)
            by_cases hE2 : measE2 (rem34 R0) < measE2 M
            · exact Or.inl hE2
            · right
              unfold measE2 at hE2 ⊢
              rw [hind_M] at hE2 ⊢
              omega
          · -- c0 = 1
            rw [show rem34 (1 :: (1 + 3) :: R0) = rem34 R0 from rfl]
            left
            apply measE2_lt_of_ev_list_lt
            have hev_rem := ev_list_rem34_le R0
            omega
          · omega

private theorem phaseU_le_two (u : ℕ) : phaseU u ≤ 2 := by
  rcases u with _ | _ | _ | _ | u' <;> dsimp only [phaseU] <;> omega

private theorem step_BR_v_decreases (u : ℕ) (M : List ℕ) (u2 : ℕ) (M2 : List ℕ)
    (h : step_BR_v u M = some (u2, M2)) :
    measE u2 M2 < measE u M ∨
      (measE u2 M2 = measE u M ∧ measE2 (rem34 M2) < measE2 (rem34 M)) ∨
      (measE u2 M2 = measE u M ∧ measE2 (rem34 M2) = measE2 (rem34 M) ∧
        w_list (rem34 M2) < w_list (rem34 M)) := by
  by_cases h_nz_ex : ∃ t, M = 0 :: t
  · have ⟨_, _, hlt0⟩ := step_BR_v_ev M.length M u u2 M2 (Nat.le_refl _) h
    have hlt := hlt0 h_nz_ex
    have hp := phaseU_le_two u2
    left; unfold measE; omega
  · have h_nz : ∀ t, M ≠ 0 :: t := fun t ht => h_nz_ex ⟨t, ht⟩
    have h_ne0 := step_BR_v_of_ne_zero M h_nz
    cases hres0 : step_BR_v 0 M with
    | none =>
      rw [hres0] at h_ne0
      have hnone := h_ne0 u
      rw [h] at hnone; cases hnone
    | some p0 =>
      rcases p0 with ⟨c0_3, R0⟩
      rw [hres0] at h_ne0
      dsimp only at h_ne0
      obtain ⟨c0, hc0, hv⟩ := h_ne0
      rw [hc0] at hres0
      have ⟨hb1, hb2⟩ := step_BR_0_c0_le_one_or_lt M c0 R0 h_nz hres0
      have hvu := hv u
      rw [h] at hvu
      rcases u with _ | a
      · dsimp only [fl_pop] at hvu
        injection hvu with hEq
        have hfst : u2 = c0 + 3 := congrArg Prod.fst hEq
        have hsnd : M2 = R0 := congrArg Prod.snd hEq
        rw [hfst, hsnd]
        by_cases hlt : ev_list R0 < ev_list M
        · have hp := phaseU_le_two (c0 + 3)
          left; unfold measE; omega
        · have hev_eq : c0 % 2 + ev_list R0 = ev_list M := by omega
          have hdec := step_BR_0_decreases M.length M c0 R0 (Nat.le_refl _) h_nz hres0 hev_eq
          have hc0_0 : c0 = 0 := by omega
          rw [hc0_0] at hdec ⊢
          rw [show rem34 (1 :: (0 + 3) :: R0) = rem34 R0 from rfl] at hdec
          have hE_eq : measE 3 R0 = measE 0 M := by
            unfold measE; dsimp only [phaseU]; omega
          rcases hdec with hlt2 | ⟨heq2, hltw⟩
          · exact Or.inr (Or.inl ⟨hE_eq, hlt2⟩)
          · exact Or.inr (Or.inr ⟨hE_eq, heq2, hltw⟩)
      · dsimp only [fl_pop] at hvu
        injection hvu with hEq
        have hfst : (el_pop a ((c0 + 3) :: R0)).1 = u2 := congrArg Prod.fst hEq.symm
        have hsnd : (el_pop a ((c0 + 3) :: R0)).2 = M2 := congrArg Prod.snd hEq.symm
        rw [el_pop_fst] at hfst
        have hev := ev_list_el_pop a ((c0 + 3) :: R0)
        rw [hsnd] at hev
        simp only [ev_list_cons, ev_nat] at hev
        have hu2_p : phaseU u2 = a % 2 := by
          rw [← hfst]
          by_cases ha : a % 2 = 0
          · rw [ha]; rfl
          · have ha1 : a % 2 = 1 := by omega
            rw [ha1]; rfl
        by_cases hlt : ev_list M2 < ev_list M
        · left; unfold measE; omega
        · have hev_eq : c0 % 2 + ev_list R0 = ev_list M := by omega
          rcases a with _ | _ | _ | a'
          · left; unfold measE; dsimp only [phaseU] at hu2_p ⊢; omega
          · left; unfold measE; dsimp only [phaseU] at hu2_p ⊢; omega
          · have hM2 : M2 = 1 :: (c0 + 3) :: R0 := hsnd.symm
            have hu2_0 : u2 = 0 := hfst.symm
            rw [hu2_0, hM2]
            have hE_eq : measE 0 (1 :: (c0 + 3) :: R0) = measE 3 M := by
              unfold measE; dsimp only [phaseU]
              simp only [ev_list_cons, ev_nat]
              omega
            have hdec := step_BR_0_decreases M.length M c0 R0 (Nat.le_refl _) h_nz hres0 hev_eq
            rcases hdec with hlt2 | ⟨heq2, hltw⟩
            · exact Or.inr (Or.inl ⟨hE_eq, hlt2⟩)
            · exact Or.inr (Or.inr ⟨hE_eq, heq2, hltw⟩)
          · left; unfold measE; dsimp only [phaseU] at hu2_p ⊢; omega

private theorem close_FL_w (e e2 : ℕ)
    (he : ∀ u' M' R', measE u' M' < e →
      Closes (ModeFL [] ((u' + 1) :: M') ((0 : Fin 2) >> enc1 R')))
    (he2 : ∀ u' M' R', measE u' M' ≤ e → measE2 (rem34 M') < e2 →
      Closes (ModeFL [] ((u' + 1) :: M') ((0 : Fin 2) >> enc1 R'))) :
    ∀ (w : ℕ) (u : ℕ) (M : List ℕ) (R' : List ℕ),
      measE u M ≤ e → measE2 (rem34 M) ≤ e2 → w_list (rem34 M) ≤ w →
      Closes (ModeFL [] ((u + 1) :: M) ((0 : Fin 2) >> enc1 R'))
  | 0, u, M, R', hle_e, hle_e2, hle_w => by
    have h1 := step_FL_nil u M ((0 : Fin 2) >> enc1 R')
    have h2 := sim_step_BR_v M u [] R'
    cases hres : step_BR_v u M with
    | none =>
      rw [hres] at h2
      exact closes_of_stepPlus_closesStar h1 (closesStar_of_closes h2)
    | some p =>
      rcases p with ⟨u2, M2⟩
      rw [hres] at h2
      dsimp only at h2
      have hstep := stepPlus_trans h1 h2
      have hdec := step_BR_v_decreases u M u2 M2 hres
      rcases hdec with hlt_e | ⟨heq_e, hlt_e2⟩ | ⟨heq_e, heq_e2, hlt_w⟩
      · exact closes_of_stepPlus_closesStar hstep
          (closesStar_of_closes (he u2 M2 R' (by omega)))
      · exact closes_of_stepPlus_closesStar hstep
          (closesStar_of_closes (he2 u2 M2 R' (by omega) (by omega)))
      · omega
  | w + 1, u, M, R', hle_e, hle_e2, hle_w => by
    have h1 := step_FL_nil u M ((0 : Fin 2) >> enc1 R')
    have h2 := sim_step_BR_v M u [] R'
    cases hres : step_BR_v u M with
    | none =>
      rw [hres] at h2
      exact closes_of_stepPlus_closesStar h1 (closesStar_of_closes h2)
    | some p =>
      rcases p with ⟨u2, M2⟩
      rw [hres] at h2
      dsimp only at h2
      have hstep := stepPlus_trans h1 h2
      have hdec := step_BR_v_decreases u M u2 M2 hres
      rcases hdec with hlt_e | ⟨heq_e, hlt_e2⟩ | ⟨heq_e, heq_e2, hlt_w⟩
      · exact closes_of_stepPlus_closesStar hstep
          (closesStar_of_closes (he u2 M2 R' (by omega)))
      · exact closes_of_stepPlus_closesStar hstep
          (closesStar_of_closes (he2 u2 M2 R' (by omega) (by omega)))
      · exact closes_of_stepPlus_closesStar hstep
          (closesStar_of_closes (close_FL_w e e2 he he2 w u2 M2 R' (by omega) (by omega) (by
            omega)))

private theorem close_FL_e2 (e : ℕ)
    (he : ∀ u' M' R', measE u' M' < e →
      Closes (ModeFL [] ((u' + 1) :: M') ((0 : Fin 2) >> enc1 R'))) :
    ∀ (e2 : ℕ) (u : ℕ) (M : List ℕ) (R' : List ℕ),
      measE u M ≤ e → measE2 (rem34 M) ≤ e2 →
      Closes (ModeFL [] ((u + 1) :: M) ((0 : Fin 2) >> enc1 R'))
  | 0, u, M, R', hle_e, hle_e2 =>
    close_FL_w e 0 he (fun _ _ _ _ h => by
      omega) (w_list (rem34 M)) u M R' hle_e hle_e2 (Nat.le_refl _)
  | e2 + 1, u, M, R', hle_e, hle_e2 =>
    close_FL_w e (e2 + 1) he
      (fun u' M' R' he' he2' => close_FL_e2 e he e2 u' M' R' he' (by omega))
      (w_list (rem34 M)) u M R' hle_e hle_e2 (Nat.le_refl _)

private theorem close_FL_e :
    ∀ (e : ℕ) (u : ℕ) (M : List ℕ) (R' : List ℕ),
      measE u M ≤ e →
      Closes (ModeFL [] ((u + 1) :: M) ((0 : Fin 2) >> enc1 R'))
  | 0, u, M, R', hle_e =>
    close_FL_e2 0 (fun _ _ _ h => by omega) (measE2 (rem34 M)) u M R' hle_e (Nat.le_refl _)
  | e + 1, u, M, R', hle_e =>
    close_FL_e2 (e + 1)
      (fun u' M' R' he' => close_FL_e e u' M' R' (by omega))
      (measE2 (rem34 M)) u M R' hle_e (Nat.le_refl _)

private theorem drain_FL : ∀ (L : List ℕ) (u : ℕ) (M : List ℕ) (R' : List ℕ),
    Closes (ModeFL L ((u + 1) :: M) ((0 : Fin 2) >> enc1 R'))
  | [], u, M, R' => close_FL_e (measE u M) u M R' (Nat.le_refl _)
  | 0 :: L', u, M, R' => by
    obtain ⟨cfg', hstep, hhalt⟩ := step_FL_zero L' u M ((0 : Fin 2) >> enc1 R')
    exact ⟨cfg', hstep, Or.inr hhalt⟩
  | (a + 1) :: L', u, M, R' => by
    have h1 := sim_fl_pop a L' u M ((0 : Fin 2) >> enc1 R')
    have h2 := drain_FL L' (fl_pop a u M).1 (fl_pop a u M).2 R'
    exact closes_of_stepPlus_closesStar h1 (closesStar_of_closes h2)

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = (1 : Fin 2) := by
  rw [encLeft_eq_enc1]
  simp only [List.map_cons, enc1_cons_head]

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = (1 : Fin 2) := by
  rw [encRight_eq_enc1]
  simp only [List.map_cons, enc1_cons_head]

private def nonEncTape : ListBlank (Fin 2) :=
  (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default

private theorem nonEncTape_ne_enc1 (L : List ℕ) : enc1 L ≠ nonEncTape := by
  intro h
  rcases L with _ | ⟨_ | a, _ | ⟨b, L'⟩⟩
  · have h0 : (enc1 []).head = nonEncTape.head := congrArg ListBlank.head h
    revert h0; decide
  · have h2 : (enc1 [0]).tail.tail.tail.head = nonEncTape.tail.tail.tail.head :=
      congrArg (fun t => t.tail.tail.tail.head) h
    revert h2; decide
  · have h2 : (enc1 (0 :: b :: L')).tail.tail.head = nonEncTape.tail.tail.head :=
      congrArg (fun t => t.tail.tail.head) h
    simp only [enc1_zero, nonEncTape, Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons,
      enc1_cons_head] at h2
    revert h2; decide
  · have h1 : (enc1 [a + 1]).tail.head = nonEncTape.tail.head :=
      congrArg (fun t => t.tail.head) h
    rw [enc1_succ] at h1
    simp only [nonEncTape, Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons,
      enc1_cons_head] at h1
    revert h1; decide
  · have h1 : (enc1 ((a + 1) :: b :: L')).tail.head = nonEncTape.tail.head :=
      congrArg (fun t => t.tail.head) h
    rw [enc1_succ] at h1
    simp only [nonEncTape, Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons,
      enc1_cons_head] at h1
    revert h1; decide

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = (1 : Fin 2) ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨nonEncTape, rfl, fun L => ?_⟩
  rw [encLeft_eq_enc1]
  exact nonEncTape_ne_enc1 _

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = (1 : Fin 2) ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨nonEncTape, rfl, fun R => ?_⟩
  rw [encRight_eq_enc1]
  exact nonEncTape_ne_enc1 _

private theorem close_AR1 (L R : List ℕ) :
    ∃ cfg', ((cfg_AR1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨_ | d, R'⟩
  · refine ⟨cfg_BR1 (inc1 L) [], ?_, Or.inl (in_BR1 (inc1 L) [])⟩
    unfold cfg_AR1 cfg_BR1
    rw [enc1_nil, ← one_cons_enc1 L]
    execute 1
  · refine ⟨cfg_BR1 (inc1 (inc1 L)) R', ?_, Or.inl (in_BR1 (inc1 (inc1 L)) R')⟩
    unfold cfg_AR1 cfg_BR1
    rw [enc1_zero R', ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
    execute 2
  · refine ⟨cfg_AR1 (inc1 L) (d :: R'), ?_, Or.inl (in_AR1 (inc1 L) (d :: R'))⟩
    unfold cfg_AR1
    rw [enc1_succ d R', ← one_cons_enc1 L]
    execute 1

private theorem close_EL1 (L R : List ℕ) :
    ∃ cfg', ((cfg_EL1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · refine ⟨cfg_FL1 [] (inc1 R), ?_, Or.inl (in_FL1 [] (inc1 R))⟩
    unfold cfg_EL1 cfg_FL1
    rw [enc1_nil, ← one_cons_enc1 R]
    execute 1
  · refine ⟨cfg_FL1 L' (0 :: R), ?_, Or.inl (in_FL1 L' (0 :: R))⟩
    unfold cfg_EL1 cfg_FL1
    rw [enc1_zero L', enc1_zero R]
    execute 4
  · refine ⟨cfg_FL1 L' (1 :: R), ?_, Or.inl (in_FL1 L' (1 :: R))⟩
    unfold cfg_EL1 cfg_FL1
    rw [enc1_succ 0 L', enc1_zero L', enc1_succ 0 R, enc1_zero R]
    execute 3
  · refine ⟨cfg_EL1 (a :: L') (0 :: R), ?_, Or.inl (in_EL1 (a :: L') (0 :: R))⟩
    unfold cfg_EL1
    rw [enc1_succ (a + 1) L', enc1_succ a L', enc1_zero R]
    execute 2

private theorem close_FL1 (L R : List ℕ) :
    ∃ cfg', ((cfg_FL1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · refine ⟨cfg_AR1 [] R, ?_, Or.inl (in_AR1 [] R)⟩
    unfold cfg_FL1 cfg_AR1
    rw [enc1_nil]
    execute 1
  · refine ⟨⟨some D, ⟨1, (0 : Fin 2) >> enc1 L', enc1 R⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_FL1
    rw [enc1_zero L']
    execute 2
  · refine ⟨cfg_FL1 L' (inc1 (inc1 (inc1 R))), ?_, Or.inl (in_FL1 L' (inc1 (inc1 (inc1 R))))⟩
    unfold cfg_FL1
    rw [enc1_succ 0 L', enc1_zero L', ← one_cons_enc1 (inc1 (inc1 R)),
      ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 3
  · refine ⟨cfg_EL1 (a :: L') (inc1 (inc1 R)), ?_, Or.inl (in_EL1 (a :: L') (inc1 (inc1 R)))⟩
    unfold cfg_FL1 cfg_EL1
    rw [enc1_succ (a + 1) L', enc1_succ a L', ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 2

private theorem close_BR1 (L R : List ℕ) :
    ∃ cfg', ((cfg_BR1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨_ | c, R'⟩
  · refine ⟨cfg_FL1 (inc1 L) [0], ?_, Or.inl (in_FL1 (inc1 L) [0])⟩
    unfold cfg_BR1 cfg_FL1
    rw [enc1_nil, enc1_zero_nil, ← one_cons_enc1 L]
    execute 4
  · refine ⟨cfg_AR1 (0 :: L) R', ?_, Or.inl (in_AR1 (0 :: L) R')⟩
    unfold cfg_BR1 cfg_AR1
    rw [enc1_zero R', enc1_zero L]
    execute 4
  · rcases c with _ | c'
    · rcases R' with _ | ⟨d, R''⟩
      · refine ⟨cfg_EL1 (0 :: L) [], ?_, Or.inl (in_EL1 (0 :: L) [])⟩
        unfold cfg_BR1 cfg_EL1
        rw [enc1_succ 0 [], enc1_zero_nil, enc1_nil, enc1_zero L]
        execute 1
      · have hcfg : cfg_BR1 L (1 :: d :: R'') =
            ModeBR L [2] (enc1 (d :: R'')) := by
          unfold cfg_BR1 ModeBR
          rw [enc1_cons 1 (d :: R''), encM_cons 2 [], encM_nil]
        rw [hcfg]
        have h1 := step_BR_add_two L 0 [] (enc1 (d :: R''))
        have h2 : ModeFL L [1, 0] (enc1 (d :: R'')) =
            ModeFL L [1] ((0 : Fin 2) >> enc1 (d :: R'')) := rfl
        rw [h2] at h1
        have h3 := drain_FL L 0 [] (d :: R'')
        exact closes_of_stepPlus_closesStar h1 (closesStar_of_closes h3)
    · refine ⟨cfg_EL1 (0 :: L) (c' :: R'), ?_, Or.inl (in_EL1 (0 :: L) (c' :: R'))⟩
      unfold cfg_BR1 cfg_EL1
      rw [enc1_succ (c' + 1) R', enc1_succ c' R', enc1_zero L]
      execute 1

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AR_n_n =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_AR1 (L.map Prod.fst) (R.map Prod.fst)
  | EL_n_n =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_EL1 (L.map Prod.fst) (R.map Prod.fst)
  | FL_n_n =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_FL1 (L.map Prod.fst) (R.map Prod.fst)
  | BR_n_n =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_BR1 (L.map Prod.fst) (R.map Prod.fst)

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.EL_n_n, [(1, 0)], [(0, 0), (2, 0)], ?_, by decide, ⟨(1, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg]
  rw [encLeft_eq_enc1, encRight_eq_enc1]
  simp only [List.map_cons, List.map_nil, enc1_succ, enc1_zero]
  execute 22

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) := by
  refine ⟨1, 1, 1, 1, 1, 1, 1, 1,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b L; rfl
  · intro d b R; rfl

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.AR_n_n, .EL_n_n, .FL_n_n, .BR_n_n], by decide, ?_⟩
  intro m; cases m with
  | AR_n_n => exact List.Mem.head _
  | EL_n_n => exact List.Mem.tail _ (List.Mem.head _)
  | FL_n_n => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | BR_n_n => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | EL_n_n => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | FL_n_n => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr ⟨.BR_n_n, .AR_n_n, (0, 0), id, (fun L => (0, 0) :: L), by intro s; simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, id_eq]
  rw [encLeft_eq_enc1, encRight_eq_enc1, encLeft_eq_enc1, encRight_eq_enc1]
  simp only [List.map_cons]
  rw [enc1_zero (z.1 :: R.map Prod.fst), enc1_zero (L.map Prod.fst)]
  execute 4

-- END EXPLORATORY DEFINITIONS AND LEMMAS

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
    ⟨StackMode, (1 : Fin 2), (0 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC
