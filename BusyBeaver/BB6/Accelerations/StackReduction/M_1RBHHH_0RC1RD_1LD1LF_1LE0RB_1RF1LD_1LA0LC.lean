/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`.

In the **Halving Tower (2-Adic Stack)** family, the machine reduces to a 3-mode (`DR`, `FL`, `DB`)
single-zero-separated digit-stack system governed by parity-peeling drain transitions
(`dr1_drain_plus2_steps`, `fl1_drain_plus2_steps`) and a closed `ValidStack18` invariant.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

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

/-- Stack encoding above an arbitrary base tape `Z`. -/
private def encM : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], Z => Z
  | a :: M, Z => (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> encM M Z)

@[simp] private theorem encM_nil (Z : ListBlank (Fin 2)) : encM [] Z = Z := rfl
@[simp] private theorem encM_cons (a : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM (a :: M) Z = (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> encM M Z) := rfl

@[simp] private theorem encM_zero (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM (0 :: M) Z = (1 : Fin 2) >> (0 : Fin 2) >> encM M Z := rfl

@[simp] private theorem encM_cons_head (a : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (encM (a :: M) Z).head = (1 : Fin 2) := by
  simp [encM_cons, list_pow_succ]

@[simp] private theorem cons_one_encM_tail (a : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (1 : Fin 2) >> (encM (a :: M) Z).tail = encM (a :: M) Z := by
  simp [encM_cons, list_pow_succ]

private theorem encM_succ (a : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    encM ((a + 1) :: M) Z = (1 : Fin 2) >> encM (a :: M) Z := by
  simp only [encM_cons]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail,
    enc1_nil, enc1_cons_head, cons_one_enc1_tail, encM_cons_head, cons_one_encM_tail,
    multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail,
    enc1_cons_head, cons_one_enc1_tail, encM_cons_head, cons_one_encM_tail]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail,
    enc1_cons_head, cons_one_enc1_tail, encM_cons_head, cons_one_encM_tail]))

local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private inductive StackMode
  | DR
  | FL
  | DB

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .DR, L, R => (encLeft L) {{D}}> (encRight R)
  | .FL, L, R => (encLeft L) <{{F}} (encRight R)
  | .DB, L, R => ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def cfg_DR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 L) {{D}}> (enc1 R)
private def cfg_FL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 L) <{{F}} (enc1 R)
private def cfg_DB1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := ⟨some D, ⟨0, enc1 L, enc1 R⟩⟩

private theorem in_DR1 (L R : List ℕ) : IsInStackSystem (cfg_DR1 L R) := by
  refine ⟨.DR, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_DR1]

private theorem in_FL1 (L R : List ℕ) : IsInStackSystem (cfg_FL1 L R) := by
  refine ⟨.FL, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_FL1]

private theorem in_DB1 (L R : List ℕ) : IsInStackSystem (cfg_DB1 L R) := by
  refine ⟨.DB, toPairs L, toPairs R, ?_⟩
  simp [evalStackCfg, cfg_DB1]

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

private theorem close_DR1 (L R : List ℕ) :
    ∃ cfg', ((cfg_DR1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · -- R = []
    rcases L with _ | ⟨_ | _ | a, L'⟩
    · refine ⟨cfg_FL1 [1] [], ?_, Or.inl (in_FL1 [1] [])⟩
      unfold cfg_DR1 cfg_FL1
      rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
      execute 2
    · refine ⟨cfg_DB1 L' [1], ?_, Or.inl (in_DB1 L' [1])⟩
      unfold cfg_DR1 cfg_DB1
      rw [enc1_nil, enc1_zero L', enc1_succ 0 [], enc1_zero_nil]
      execute 2
    · refine ⟨cfg_DB1 L' [0, 0, 0], ?_, Or.inl (in_DB1 L' [0, 0, 0])⟩
      unfold cfg_DR1 cfg_DB1
      rw [enc1_nil, enc1_succ 0 L', enc1_zero L',
        enc1_zero [0, 0], enc1_zero [0], enc1_zero_nil]
      execute 13
    · refine ⟨cfg_DR1 (a :: L') [2], ?_, Or.inl (in_DR1 (a :: L') [2])⟩
      unfold cfg_DR1
      rw [enc1_nil, enc1_succ (a + 1) L', enc1_succ a L',
        enc1_succ 1 [], enc1_succ 0 [], enc1_zero_nil]
      execute 2
  · -- R = 0 :: R'
    rcases R' with _ | ⟨d', R''⟩
    · refine ⟨cfg_FL1 (inc1 (inc1 L)) [0], ?_, Or.inl (in_FL1 (inc1 (inc1 L)) [0])⟩
      unfold cfg_DR1 cfg_FL1
      rw [enc1_zero_nil, ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
      execute 5
    · refine ⟨cfg_DR1 (inc1 (inc1 L)) (d' :: R''), ?_, Or.inl (in_DR1 (inc1 (inc1 L)) (d' :: R''))⟩
      unfold cfg_DR1
      rw [enc1_zero (d' :: R''), ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
      execute 6
  · -- R = 1 :: R'
    refine ⟨cfg_DB1 (0 :: L) R', ?_, Or.inl (in_DB1 (0 :: L) R')⟩
    unfold cfg_DR1 cfg_DB1
    rw [enc1_succ 0 R', enc1_zero R', enc1_zero L]
    execute 2
  · -- R = (d + 2) :: R'
    refine ⟨cfg_DR1 (0 :: L) (d :: R'), ?_, Or.inl (in_DR1 (0 :: L) (d :: R'))⟩
    unfold cfg_DR1
    rw [enc1_succ (d + 1) R', enc1_succ d R', enc1_zero L]
    execute 2

private theorem close_FL1 (L R : List ℕ) :
    ∃ cfg', ((cfg_FL1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · -- L = []
    refine ⟨cfg_DR1 [1] R, ?_, Or.inl (in_DR1 [1] R)⟩
    unfold cfg_FL1 cfg_DR1
    rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
    execute 3
  · -- L = 0 :: L'
    rcases L' with _ | ⟨_ | a2, L''⟩
    · refine ⟨cfg_DB1 [] (0 :: R), ?_, Or.inl (in_DB1 [] (0 :: R))⟩
      unfold cfg_FL1 cfg_DB1
      rw [enc1_zero_nil, enc1_nil, enc1_zero R]
      execute 2
    · refine ⟨cfg_FL1 (inc1 (inc1 L'')) (inc1 (inc1 R)), ?_,
        Or.inl (in_FL1 (inc1 (inc1 L'')) (inc1 (inc1 R)))⟩
      unfold cfg_FL1
      rw [enc1_zero (0 :: L''), enc1_zero L'',
        ← one_cons_enc1 (inc1 L''), ← one_cons_enc1 L'',
        ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
      execute 8
    · refine ⟨cfg_DR1 (a2 :: L'') (1 :: R), ?_, Or.inl (in_DR1 (a2 :: L'') (1 :: R))⟩
      unfold cfg_FL1 cfg_DR1
      rw [enc1_zero ((a2 + 1) :: L''), enc1_succ a2 L'', enc1_succ 0 R, enc1_zero R]
      execute 2
  · -- L = 1 :: L'
    rcases L' with _ | ⟨a2, L''⟩
    · refine ⟨cfg_DR1 [1] (0 :: R), ?_, Or.inl (in_DR1 [1] (0 :: R))⟩
      unfold cfg_FL1 cfg_DR1
      rw [enc1_succ 0 [], enc1_zero_nil, enc1_zero R]
      execute 5
    · refine ⟨⟨some A, ⟨1, (enc1 (a2 :: L'')).tail,
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> enc1 R⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_FL1
      rw [enc1_succ 0 (a2 :: L''), enc1_zero (a2 :: L'')]
      execute 3
  · -- L = (a + 2) :: L'
    refine ⟨cfg_FL1 (a :: L') (0 :: R), ?_, Or.inl (in_FL1 (a :: L') (0 :: R))⟩
    unfold cfg_FL1
    rw [enc1_succ (a + 1) L', enc1_succ a L', enc1_zero R]
    execute 2

/-- Inner 3-mode system above `Z = (0 : Fin 2) >> enc1 L3`. -/
private def ModeDR (M R : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (encM M Z) {{D}}> (enc1 R)

private def ModeFL (M R : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (encM M Z) <{{F}} (enc1 R)

private def ModeDB (M R : List ℕ) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encM M Z, enc1 R⟩⟩

private theorem step_entry_DB1_one (L3 : List ℕ) (d : ℕ) (R' : List ℕ) :
    (cfg_DB1 (1 :: L3) (d :: R')) [target_tm]⊢⁺
    ModeDR [0] ((d + 1) :: R') ((0 : Fin 2) >> enc1 L3) := by
  unfold cfg_DB1 ModeDR
  rw [enc1_succ 0 L3, enc1_zero L3, encM_zero, encM_nil, enc1_succ d R']
  execute 4

private theorem exit_DB_nil (L3 R : List ℕ) :
    (ModeDB [] R ((0 : Fin 2) >> enc1 L3)) [target_tm]⊢⁺
    cfg_FL1 (inc1 (inc1 L3)) R := by
  unfold ModeDB cfg_FL1
  rw [encM_nil, ← one_cons_enc1 (inc1 L3), ← one_cons_enc1 L3]
  execute 2

private theorem exit_FL_zero (L3 R : List ℕ) :
    (ModeFL [0] R ((0 : Fin 2) >> enc1 L3)) [target_tm]⊢⁺
    cfg_DB1 L3 (0 :: R) := by
  unfold ModeFL cfg_DB1
  rw [encM_zero, encM_nil, enc1_zero R]
  execute 2

private theorem exit_FL_zero_zero (L3 R : List ℕ) :
    (ModeFL [0, 0] R ((0 : Fin 2) >> enc1 L3)) [target_tm]⊢⁺
    cfg_FL1 (1 :: L3) (inc1 (inc1 R)) := by
  unfold ModeFL cfg_FL1
  rw [encM_zero [0], encM_zero [], encM_nil, enc1_succ 0 L3, enc1_zero L3,
    ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 8

private theorem exit_FL_one (L3 R : List ℕ) :
    (ModeFL [1] R ((0 : Fin 2) >> enc1 L3)) [target_tm]⊢⁺
    cfg_DR1 (inc1 (inc1 L3)) (0 :: R) := by
  unfold ModeFL cfg_DR1
  rw [encM_succ 0 [], encM_zero [], encM_nil,
    ← one_cons_enc1 (inc1 L3), ← one_cons_enc1 L3, enc1_zero R]
  execute 5

private theorem exit_FL_one_cons_halt (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    ∃ cfg', ((ModeFL (1 :: a :: M) R Z) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨⟨some A, ⟨1, (encM (a :: M) Z).tail,
    (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> enc1 R⟩⟩, ?_, Or.inr rfl⟩
  unfold ModeFL
  rw [encM_succ 0 (a :: M) Z, encM_zero (a :: M) Z]
  execute 3

/-- Core loop lemmas for `ModeDR`, `ModeDB`, `ModeFL`. -/
private theorem step_DR_plus2 (M : List ℕ) (d : ℕ) (R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDR M ((d + 2) :: R) Z) [target_tm]⊢⁺ ModeDR (0 :: M) (d :: R) Z := by
  unfold ModeDR
  rw [enc1_succ (d + 1) R, enc1_succ d R, encM_zero M Z]
  execute 2

private theorem dr_drain_steps (k d : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDR M ((2 * k + d) :: R) Z) [target_tm]⊢*
    ModeDR (List.replicate k 0 ++ M) (d :: R) Z := by
  induction k generalizing M with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + d = (2 * k + d) + 2 := by omega
    rw [h1]
    have s1 := stepPlus_stepStar (step_DR_plus2 M (2 * k + d) R Z)
    have s2 := ih (0 :: M)
    have hrep : List.replicate (k + 1) 0 ++ M = List.replicate k 0 ++ (0 :: M) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    exact stepStar_trans s1 s2

private def inc2 (R : List ℕ) : List ℕ := inc1 (inc1 R)

private theorem step_DB_zero (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB (0 :: M) R Z) [target_tm]⊢⁺ ModeDB M (inc2 R) Z := by
  unfold ModeDB inc2
  rw [encM_zero M Z, ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 2

private theorem db_pop_zeros (k : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB (List.replicate k 0 ++ M) R Z) [target_tm]⊢*
    ModeDB M (inc2^[k] R) Z := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    have s1 := stepPlus_stepStar (step_DB_zero (List.replicate k 0 ++ M) R Z)
    have s2 := ih (inc2 R)
    exact stepStar_trans s1 s2

private theorem step_FL_two_zero_zero (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (2 :: 0 :: 0 :: M) R Z) [target_tm]⊢⁺ ModeFL (2 :: M) (2 :: R) Z := by
  unfold ModeFL
  rw [encM_succ 1 (0 :: 0 :: M) Z, encM_succ 0 (0 :: 0 :: M) Z,
    encM_zero (0 :: 0 :: M) Z, encM_zero (0 :: M) Z, encM_zero M Z,
    encM_succ 1 M Z, encM_succ 0 M Z, encM_zero M Z,
    enc1_succ 1 R, enc1_succ 0 R, enc1_zero R]
  execute 10

private theorem fl_drain_zeros_pair (k : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (2 :: (List.replicate (2 * k) 0 ++ M)) R Z) [target_tm]⊢*
    ModeFL (2 :: M) (List.replicate k 2 ++ R) Z := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have hrep1 : List.replicate (2 * (k + 1)) 0 ++ M =
        0 :: 0 :: (List.replicate (2 * k) 0 ++ M) := by
      have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [hrep1]
    have s1 := stepPlus_stepStar (step_FL_two_zero_zero (List.replicate (2 * k) 0 ++ M) R Z)
    have s2 := ih (2 :: R)
    have hrep2 : List.replicate (k + 1) 2 ++ R = List.replicate k 2 ++ (2 :: R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep2]
    exact stepStar_trans s1 s2

private theorem step_FL_plus2 (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL ((a + 2) :: M) R Z) [target_tm]⊢⁺ ModeFL (a :: M) (0 :: R) Z := by
  unfold ModeFL
  rw [encM_succ (a + 1) M Z, encM_succ a M Z, enc1_zero R]
  execute 2

private theorem fl_drain_odd_to_one (e : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL ((2 * e + 1) :: M) R Z) [target_tm]⊢*
    ModeFL (1 :: M) (List.replicate e 0 ++ R) Z := by
  induction e generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ e ih =>
    have h1 : 2 * (e + 1) + 1 = (2 * e + 1) + 2 := by omega
    rw [h1]
    have s1 := stepPlus_stepStar (step_FL_plus2 (2 * e + 1) M R Z)
    have s2 := ih (0 :: R)
    have hrep : List.replicate (e + 1) 0 ++ R = List.replicate e 0 ++ (0 :: R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]
    exact stepStar_trans s1 s2

private theorem step_DR_one (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDR M (1 :: R) Z) [target_tm]⊢⁺ ModeDB (0 :: M) R Z := by
  unfold ModeDR ModeDB
  rw [enc1_succ 0 R, enc1_zero R, encM_zero M Z]
  execute 2

private theorem bounce_DR_odd (m : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDR M ((2 * m + 1) :: R) Z) [target_tm]⊢⁺ ModeDB M (inc2^[m + 1] R) Z := by
  have s1 := dr_drain_steps m 1 M R Z
  have s2 := step_DR_one (List.replicate m 0 ++ M) R Z
  have hrep : 0 :: (List.replicate m 0 ++ M) = List.replicate (m + 1) 0 ++ M := by
    simp only [List.replicate_succ, List.cons_append]
  rw [hrep] at s2
  have s3 := db_pop_zeros (m + 1) M R Z
  exact stepStar_stepPlus_stepPlus s1 (stepPlus_stepStar_stepPlus s2 s3)

private theorem step_DR_zero_nil (a : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDR (a :: M) [0] Z) [target_tm]⊢⁺ ModeFL ((a + 2) :: M) [0] Z := by
  unfold ModeDR ModeFL
  rw [enc1_zero_nil, encM_succ (a + 1) M Z, encM_succ a M Z]
  execute 5

private theorem step_DR_zero_cons (a : ℕ) (M : List ℕ) (d' : ℕ) (R'' : List ℕ) (Z : ListBlank (Fin
  2)) :
    (ModeDR (a :: M) (0 :: d' :: R'') Z) [target_tm]⊢⁺ ModeDR ((a + 2) :: M) (d' :: R'') Z := by
  unfold ModeDR
  rw [enc1_zero (d' :: R''), encM_succ (a + 1) M Z, encM_succ a M Z]
  execute 6

private def inc3 (R : List ℕ) : List ℕ := inc1 (inc2 R)

private theorem step_DB_plus2 (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB ((a + 2) :: M) R Z) [target_tm]⊢⁺ ModeDR (a :: M) (inc3 R) Z := by
  unfold ModeDB ModeDR inc3 inc2
  rw [encM_succ (a + 1) M Z, encM_succ a M Z,
    ← one_cons_enc1 (inc1 (inc1 R)), ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 2

private theorem bounce_DB_plus2_even (a r : ℕ) (M R' : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB ((a + 2) :: M) ((2 * r) :: R') Z) [target_tm]⊢⁺
    ModeDB (a :: M) (inc2^[r + 2] R') Z := by
  have s1 := step_DB_plus2 a M ((2 * r) :: R') Z
  have hinc : inc3 ((2 * r) :: R') = (2 * (r + 1) + 1) :: R' := by
    unfold inc3 inc2
    simp only [inc1_cons, List.cons.injEq, and_true]
    omega
  rw [hinc] at s1
  exact stepPlus_trans s1 (bounce_DR_odd (r + 1) (a :: M) R' Z)

private theorem step_entry_ModeDB_one (M : List ℕ) (d : ℕ) (R' : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB (1 :: M) (d :: R') Z) [target_tm]⊢⁺
    ModeDR [0] ((d + 1) :: R') ((0 : Fin 2) >> encM M Z) := by
  unfold ModeDB ModeDR
  rw [encM_succ 0 M Z, encM_zero M Z, encM_zero [] ((0 : Fin 2) >> encM M Z),
    encM_nil, enc1_succ d R']
  execute 4

private theorem exit_DB_nil_Z (L3 R : List ℕ) :
    (ModeDB [] R ((0 : Fin 2) >> ((0 : Fin 2) >> enc1 L3))) [target_tm]⊢⁺
    cfg_FL1 (1 :: L3) R := by
  unfold ModeDB cfg_FL1
  rw [encM_nil, enc1_succ 0 L3, enc1_zero L3]
  execute 2

private theorem step_DB_nil_cons (a : ℕ) (M' R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB [] R ((0 : Fin 2) >> encM (a :: M') Z)) [target_tm]⊢⁺
    ModeFL ((a + 2) :: M') R Z := by
  unfold ModeDB ModeFL
  rw [encM_nil, encM_succ (a + 1) M' Z, encM_succ a M' Z]
  execute 2

private theorem step_FL_two_zero_Z' (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL [2, 0] R ((0 : Fin 2) >> encM M Z)) [target_tm]⊢⁺
    ModeFL (1 :: M) (2 :: R) Z := by
  unfold ModeFL
  rw [encM_succ 1 [0] ((0 : Fin 2) >> encM M Z), encM_succ 0 [0] ((0 : Fin 2) >> encM M Z),
    encM_zero [0] ((0 : Fin 2) >> encM M Z), encM_zero [] ((0 : Fin 2) >> encM M Z), encM_nil,
    encM_succ 0 M Z, encM_zero M Z,
    enc1_succ 1 R, enc1_succ 0 R, enc1_zero R]
  execute 10

private theorem step_FL_two_Z' (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL [2] R ((0 : Fin 2) >> encM M Z)) [target_tm]⊢⁺
    ModeDB M (0 :: 0 :: R) Z := by
  unfold ModeFL ModeDB
  rw [encM_succ 1 [] ((0 : Fin 2) >> encM M Z), encM_succ 0 [] ((0 : Fin 2) >> encM M Z),
    encM_zero [] ((0 : Fin 2) >> encM M Z), encM_nil,
    enc1_zero (0 :: R), enc1_zero R]
  execute 4

private theorem step_FL_zero_zero_cons (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (0 :: 0 :: a :: M) R Z) [target_tm]⊢⁺ ModeFL ((a + 2) :: M) (inc2 R) Z := by
  unfold ModeFL inc2
  rw [encM_zero (0 :: a :: M) Z, encM_zero (a :: M) Z,
    encM_succ (a + 1) M Z, encM_succ a M Z,
    ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 8

private theorem step_FL_zero_succ (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (0 :: (a + 1) :: M) R Z) [target_tm]⊢⁺ ModeDB (a :: M) (inc2 R) Z := by
  unfold ModeFL ModeDB inc2
  rw [encM_zero ((a + 1) :: M) Z, encM_succ a M Z,
    ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 6

private theorem step_FL_two_zero_cons (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (2 :: 0 :: a :: M) R Z) [target_tm]⊢⁺ ModeFL (a :: M) (0 :: 2 :: R) Z := by
  have s1 := step_FL_plus2 0 (0 :: a :: M) R Z
  have s2 := step_FL_zero_zero_cons a M (0 :: R) Z
  have hinc : inc2 (0 :: R) = 2 :: R := rfl
  rw [hinc] at s2
  have s3 := step_FL_plus2 a M (2 :: R) Z
  exact stepPlus_trans s1 (stepPlus_trans s2 s3)

private theorem step_FL_two_succ (a : ℕ) (M R : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeFL (2 :: (a + 1) :: M) R Z) [target_tm]⊢⁺ ModeDB (a :: M) (2 :: R) Z := by
  have s1 := step_FL_plus2 0 ((a + 1) :: M) R Z
  have s2 := step_FL_zero_succ a M (0 :: R) Z
  exact stepPlus_trans s1 s2

private theorem replicate_add_two (n : ℕ) (M : List ℕ) :
    List.replicate (n + 2) 0 ++ M = 0 :: (List.replicate n 0 ++ (0 :: M)) := by
  rw [List.replicate_succ, List.cons_append]
  congr 1
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem bounce_DB_plus2_odd_even (a k : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB ((a + 2) :: M) [2 * (2 * k) + 1] Z) [target_tm]⊢⁺
    ModeFL (a :: M) (0 :: 2 :: List.replicate k 2 ++ [0]) Z := by
  have s1 := step_DB_plus2 a M [2 * (2 * k) + 1] Z
  have hinc : inc3 [2 * (2 * k) + 1] = [2 * (2 * k + 2) + 0] := by
    unfold inc3 inc2
    simp only [inc1_cons, List.cons.injEq, and_true]
    omega
  rw [hinc] at s1
  have s2 := dr_drain_steps (2 * k + 2) 0 (a :: M) [] Z
  rw [replicate_add_two (2 * k) (a :: M)] at s2
  have s3 := step_DR_zero_nil 0 (List.replicate (2 * k) 0 ++ (0 :: a :: M)) Z
  have s4 := fl_drain_zeros_pair k (0 :: a :: M) [0] Z
  have s5 := step_FL_two_zero_cons a M (List.replicate k 2 ++ [0]) Z
  exact stepPlus_trans (stepPlus_stepStar_stepPlus s1 s2)
    (stepPlus_trans (stepPlus_stepStar_stepPlus s3 s4) s5)

private theorem bounce_DB_plus2_odd_odd (a k : ℕ) (M : List ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB ((a + 2) :: M) [2 * (2 * k + 1) + 1] Z) [target_tm]⊢⁺
    ModeFL (0 :: a :: M) (0 :: List.replicate (k + 1) 2 ++ [0]) Z := by
  have s1 := step_DB_plus2 a M [2 * (2 * k + 1) + 1] Z
  have hinc : inc3 [2 * (2 * k + 1) + 1] = [2 * (2 * (k + 1) + 1) + 0] := by
    unfold inc3 inc2
    simp only [inc1_cons, List.cons.injEq, and_true]
    omega
  rw [hinc] at s1
  have s2 := dr_drain_steps (2 * (k + 1) + 1) 0 (a :: M) [] Z
  rw [List.replicate_succ, List.cons_append] at s2
  have s3 := step_DR_zero_nil 0 (List.replicate (2 * (k + 1)) 0 ++ (a :: M)) Z
  have s4 := fl_drain_zeros_pair (k + 1) (a :: M) [0] Z
  have s5 := step_FL_plus2 0 (a :: M) (List.replicate (k + 1) 2 ++ [0]) Z
  exact stepPlus_trans (stepPlus_stepStar_stepPlus s1 s2)
    (stepPlus_trans (stepPlus_stepStar_stepPlus s3 s4) s5)

private theorem bounce_DB_one_even_nil (L3 : List ℕ) (r : ℕ) (R' : List ℕ) :
    (ModeDB [1] ((2 * r) :: R') ((0 : Fin 2) >> enc1 L3)) [target_tm]⊢⁺
    cfg_FL1 (1 :: L3) (inc2^[r + 2] R') := by
  have s1 := step_entry_ModeDB_one [] (2 * r) R' ((0 : Fin 2) >> enc1 L3)
  have s2 := bounce_DR_odd r [0] R' ((0 : Fin 2) >> encM [] ((0 : Fin 2) >> enc1 L3))
  have s3 := step_DB_zero [] (inc2^[r + 1] R') ((0 : Fin 2) >> encM [] ((0 : Fin 2) >> enc1 L3))
  have hiter : inc2 (inc2^[r + 1] R') = inc2^[r + 2] R' := by
    exact (Function.iterate_succ_apply' inc2 (r + 1) R').symm
  rw [hiter, encM_nil] at s3
  have s4 := exit_DB_nil_Z L3 (inc2^[r + 2] R')
  exact stepPlus_trans s1 (stepPlus_trans s2 (stepPlus_trans s3 s4))

private theorem bounce_DB_one_even_cons (a : ℕ) (M' : List ℕ) (r : ℕ) (R' : List ℕ) (Z : ListBlank
  (Fin 2)) :
    (ModeDB (1 :: a :: M') ((2 * r) :: R') Z) [target_tm]⊢⁺
    ModeFL ((a + 2) :: M') (inc2^[r + 2] R') Z := by
  have s1 := step_entry_ModeDB_one (a :: M') (2 * r) R' Z
  have s2 := bounce_DR_odd r [0] R' ((0 : Fin 2) >> encM (a :: M') Z)
  have s3 := step_DB_zero [] (inc2^[r + 1] R') ((0 : Fin 2) >> encM (a :: M') Z)
  have hiter : inc2 (inc2^[r + 1] R') = inc2^[r + 2] R' := by
    exact (Function.iterate_succ_apply' inc2 (r + 1) R').symm
  rw [hiter] at s3
  have s4 := step_DB_nil_cons a M' (inc2^[r + 2] R') Z
  exact stepPlus_trans s1 (stepPlus_trans s2 (stepPlus_trans s3 s4))

private theorem bounce_DB_one_odd_even (M : List ℕ) (k : ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB (1 :: M) [2 * (2 * k) + 1] Z) [target_tm]⊢⁺
    ModeFL (1 :: M) (2 :: List.replicate k 2 ++ [0]) Z := by
  have s1 := step_entry_ModeDB_one M (2 * (2 * k) + 1) [] Z
  have h1 : 2 * (2 * k) + 1 + 1 = 2 * (2 * k + 1) + 0 := by omega
  rw [h1] at s1
  have s2 := dr_drain_steps (2 * k + 1) 0 [0] [] ((0 : Fin 2) >> encM M Z)
  rw [List.replicate_succ, List.cons_append] at s2
  have s3 := step_DR_zero_nil 0 (List.replicate (2 * k) 0 ++ [0]) ((0 : Fin 2) >> encM M Z)
  have s4 := fl_drain_zeros_pair k [0] [0] ((0 : Fin 2) >> encM M Z)
  have s5 := step_FL_two_zero_Z' M (List.replicate k 2 ++ [0]) Z
  exact stepPlus_trans (stepPlus_stepStar_stepPlus s1 s2)
    (stepPlus_trans (stepPlus_stepStar_stepPlus s3 s4) s5)

private theorem bounce_DB_one_odd_odd (M : List ℕ) (k : ℕ) (Z : ListBlank (Fin 2)) :
    (ModeDB (1 :: M) [2 * (2 * k + 1) + 1] Z) [target_tm]⊢⁺
    ModeDB M (0 :: 0 :: List.replicate (k + 1) 2 ++ [0]) Z := by
  have s1 := step_entry_ModeDB_one M (2 * (2 * k + 1) + 1) [] Z
  have h1 : 2 * (2 * k + 1) + 1 + 1 = 2 * (2 * (k + 1)) + 0 := by omega
  rw [h1] at s1
  have s2 := dr_drain_steps (2 * (k + 1)) 0 [0] [] ((0 : Fin 2) >> encM M Z)
  have hrep : List.replicate (2 * (k + 1)) 0 ++ [0] =
      0 :: (List.replicate (2 * (k + 1)) 0 ++ []) := by
    rw [List.append_nil, ← List.replicate_succ', List.replicate_succ]
  rw [hrep] at s2
  have s3 := step_DR_zero_nil 0 (List.replicate (2 * (k + 1)) 0 ++ []) ((0 : Fin 2) >> encM M Z)
  have s4 := fl_drain_zeros_pair (k + 1) [] [0] ((0 : Fin 2) >> encM M Z)
  have s5 := step_FL_two_Z' M (List.replicate (k + 1) 2 ++ [0]) Z
  exact stepPlus_trans (stepPlus_stepStar_stepPlus s1 s2)
    (stepPlus_trans (stepPlus_stepStar_stepPlus s3 s4) s5)

/-- Termination and closure of Phase 2 and Phase 1. -/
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

private theorem closesStar_of_stepStar_closes {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : Closes c₂) : ClosesStar c₁ := by
  obtain ⟨cfg', h₂', hsys⟩ := h₂
  exact ⟨cfg', stepStar_trans h₁ (stepPlus_stepStar h₂'), hsys⟩

private def toEven : List ℕ → List ℕ
  | [] => []
  | e :: E => (2 * e) :: toEven E

@[simp] private theorem toEven_nil : toEven [] = [] := rfl
@[simp] private theorem toEven_cons (e : ℕ) (E : List ℕ) : toEven (e :: E) = (2 * e) :: toEven E :=
  rfl
@[simp] private theorem toEven_zero (E : List ℕ) : toEven (0 :: E) = 0 :: toEven E := rfl

private theorem toEven_replicate_zero (k : ℕ) (E : List ℕ) :
    List.replicate k 0 ++ toEven E = toEven (List.replicate k 0 ++ E) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, toEven_zero, ih]

private def weightE : List ℕ → ℕ
  | [] => 0
  | e :: E => e + 2 + weightE E

@[simp] private theorem weightE_nil : weightE [] = 0 := rfl
@[simp] private theorem weightE_cons (e : ℕ) (E : List ℕ) : weightE (e :: E) = e + 2 + weightE E :=
  rfl

private inductive ValidR : List ℕ → Prop
  | nil : ValidR []
  | singleton_odd (m : ℕ) : ValidR [2 * m + 1]
  | cons_even (r : ℕ) {R' : List ℕ} : ValidR R' → ValidR ((2 * r) :: R')

private theorem validR_zero : ValidR [0] := ValidR.cons_even 0 ValidR.nil

private theorem validR_cons_zero {R : List ℕ} (hR : ValidR R) : ValidR (0 :: R) :=
  ValidR.cons_even 0 hR

private theorem validR_cons_two {R : List ℕ} (hR : ValidR R) : ValidR (2 :: R) :=
  ValidR.cons_even 1 hR

private theorem validR_rep_two_zero (k : ℕ) : ValidR (List.replicate k 2 ++ [0]) := by
  induction k with
  | zero => exact validR_zero
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact validR_cons_two ih

private theorem inc2_ne_nil (R : List ℕ) : inc2 R ≠ [] := by
  rcases R with _ | ⟨d, R'⟩ <;> simp [inc2]

private theorem inc2_iter_succ_ne_nil (k : ℕ) (R : List ℕ) : inc2^[k + 1] R ≠ [] := by
  rw [Function.iterate_succ_apply']
  exact inc2_ne_nil _

private theorem validR_inc2 {R : List ℕ} (hR : ValidR R) : ValidR (inc2 R) := by
  rcases hR with _ | ⟨m⟩ | @⟨r, R', hR'⟩
  · exact ValidR.singleton_odd 0
  · have h1 : inc2 [2 * m + 1] = [2 * (m + 1) + 1] := by
      simp only [inc2, inc1_cons, List.cons.injEq, and_true]; omega
    rw [h1]
    exact ValidR.singleton_odd (m + 1)
  · have h2 : inc2 ((2 * r) :: R') = (2 * (r + 1)) :: R' := by
      simp only [inc2, inc1_cons, List.cons.injEq, and_true]; omega
    rw [h2]
    exact ValidR.cons_even (r + 1) hR'

private theorem validR_inc2_iter (k : ℕ) {R : List ℕ} (hR : ValidR R) : ValidR (inc2^[k] R) := by
  induction k generalizing R with
  | zero => exact hR
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (validR_inc2 hR)

private theorem even_or_odd_nat (n : ℕ) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl ⟨k + 1, by omega⟩

private theorem close_FL_one_any (L3 E R : List ℕ) :
    Closes (ModeFL (1 :: toEven E) R ((0 : Fin 2) >> enc1 L3)) := by
  rcases E with _ | ⟨e3, E3⟩
  · exact ⟨_, exit_FL_one L3 R, Or.inl (in_DR1 _ _)⟩
  · exact exit_FL_one_cons_halt (2 * e3) (toEven E3) R ((0 : Fin 2) >> enc1 L3)

private def P2_at (L3 : List ℕ) (w : ℕ) : Prop :=
  (∀ (E : List ℕ), E ≠ [] → weightE E ≤ w → ∀ (R : List ℕ), ValidR R → R ≠ [] →
    ClosesStar (ModeFL (toEven E) R ((0 : Fin 2) >> enc1 L3))) ∧
  (∀ (E : List ℕ), weightE E ≤ w → ∀ (R : List ℕ), ValidR R → R ≠ [] →
    ClosesStar (ModeDB (toEven E) R ((0 : Fin 2) >> enc1 L3))) ∧
  (∀ (e2 : ℕ) (E : List ℕ), e2 + 3 + weightE E ≤ w → ∀ (R : List ℕ), ValidR R → R ≠ [] →
    ClosesStar (ModeDB ((2 * e2 + 1) :: toEven E) R ((0 : Fin 2) >> enc1 L3)))

private theorem close_P2_aux (L3 : List ℕ) : ∀ (w : ℕ), P2_at L3 w
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro E hE hw _ _ _
      rcases E with _ | ⟨e, E'⟩
      · contradiction
      · simp only [weightE_cons] at hw; omega
    · intro E hw R _ _
      rcases E with _ | ⟨e, E'⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 R), Or.inl (in_FL1 _ _)⟩
      · simp only [weightE_cons] at hw; omega
    · intro e2 E hw _ _ _
      omega
  | w' + 1 => by
    have ih := close_P2_aux L3 w'
    refine ⟨?_, ?_, ?_⟩
    · -- ModeFL (toEven E) R Z
      intro E hE hw R hR _
      rcases E with _ | ⟨_ | e1, E1⟩
      · contradiction
      · -- E = 0 :: E1
        rcases E1 with _ | ⟨_ | e2, E2⟩
        · exact ⟨_, stepPlus_stepStar (exit_FL_zero L3 R), Or.inl (in_DB1 _ _)⟩
        · -- E = 0 :: 0 :: E2
          rcases E2 with _ | ⟨e3, E3⟩
          · exact ⟨_, stepPlus_stepStar (exit_FL_zero_zero L3 R), Or.inl (in_FL1 _ _)⟩
          · have s1 := step_FL_zero_zero_cons (2 * e3) (toEven E3) R ((0 : Fin 2) >> enc1 L3)
            have hev : (2 * e3 + 2) :: toEven E3 = toEven ((e3 + 1) :: E3) := by
              simp only [toEven_cons, List.cons.injEq, and_true]; omega
            rw [hev] at s1
            have hw' : weightE ((e3 + 1) :: E3) ≤ w' := by
              simp only [weightE_cons] at hw ⊢; omega
            exact closesStar_of_stepPlus s1
              (ih.1 ((e3 + 1) :: E3) (List.cons_ne_nil _ _) hw' (inc2 R) (validR_inc2 hR)
                (inc2_ne_nil R))
        · -- E = 0 :: (e2 + 1) :: E2
          have s1 := step_FL_zero_succ (2 * e2 + 1) (toEven E2) R ((0 : Fin 2) >> enc1 L3)
          have hev : 2 * (e2 + 1) = 2 * e2 + 1 + 1 := by omega
          simp only [toEven_cons, hev]
          have hw' : e2 + 3 + weightE E2 ≤ w' := by
            simp only [weightE_cons] at hw; omega
          exact closesStar_of_stepPlus s1
            (ih.2.2 e2 E2 hw' (inc2 R) (validR_inc2 hR) (inc2_ne_nil R))
      · -- E = (e1 + 1) :: E1
        have s1 := step_FL_plus2 (2 * e1) (toEven E1) R ((0 : Fin 2) >> enc1 L3)
        have hev : 2 * (e1 + 1) = 2 * e1 + 2 := by omega
        simp only [toEven_cons, hev]
        have hw' : weightE (e1 :: E1) ≤ w' := by
          simp only [weightE_cons] at hw ⊢; omega
        exact closesStar_of_stepPlus s1
          (ih.1 (e1 :: E1) (List.cons_ne_nil _ _) hw' (0 :: R) (validR_cons_zero hR)
            (List.cons_ne_nil _ _))
    · -- ModeDB (toEven E) R Z
      intro E hw R hR hne
      rcases E with _ | ⟨_ | e1, E1⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 R), Or.inl (in_FL1 _ _)⟩
      · -- E = 0 :: E1
        have s1 := step_DB_zero (toEven E1) R ((0 : Fin 2) >> enc1 L3)
        have hw' : weightE E1 ≤ w' := by
          simp only [weightE_cons] at hw; omega
        exact closesStar_of_stepPlus s1
          (ih.2.1 E1 hw' (inc2 R) (validR_inc2 hR) (inc2_ne_nil R))
      · -- E = (e1 + 1) :: E1
        have hev : 2 * (e1 + 1) = 2 * e1 + 2 := by omega
        have hw' : weightE (e1 :: E1) ≤ w' := by
          simp only [weightE_cons] at hw ⊢; omega
        rcases hR with _ | ⟨m⟩ | @⟨r, R', hR'⟩
        · contradiction
        · -- R = [2 * m + 1]
          rcases even_or_odd_nat m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have s1 := bounce_DB_plus2_odd_even (2 * e1) k (toEven E1) ((0 : Fin 2) >> enc1 L3)
            simp only [toEven_cons, hev]
            have hR_out : ValidR (0 :: 2 :: List.replicate k 2 ++ [0]) :=
              validR_cons_zero (validR_cons_two (validR_rep_two_zero k))
            exact closesStar_of_stepPlus s1
              (ih.1 (e1 :: E1) (List.cons_ne_nil _ _) hw' _ hR_out (List.cons_ne_nil _ _))
          · have s1 := bounce_DB_plus2_odd_odd (2 * e1) k (toEven E1) ((0 : Fin 2) >> enc1 L3)
            simp only [toEven_cons, hev]
            have hR_out : ValidR (0 :: List.replicate (k + 1) 2 ++ [0]) :=
              validR_cons_zero (validR_rep_two_zero (k + 1))
            rcases e1 with _ | e1'
            · rcases E1 with _ | ⟨e2, E2⟩
              · have s2 := exit_FL_zero_zero L3 (0 :: List.replicate (k + 1) 2 ++ [0])
                exact ⟨_, stepPlus_stepStar (stepPlus_trans s1 s2), Or.inl (in_FL1 _ _)⟩
              · have s2 := step_FL_zero_zero_cons (2 * e2) (toEven E2)
                  (0 :: List.replicate (k + 1) 2 ++ [0]) ((0 : Fin 2) >> enc1 L3)
                have hev2 : (2 * e2 + 2) :: toEven E2 = toEven ((e2 + 1) :: E2) := by
                  simp only [toEven_cons, List.cons.injEq, and_true]; omega
                rw [hev2] at s2
                have hw2 : weightE ((e2 + 1) :: E2) ≤ w' := by
                  simp only [weightE_cons] at hw ⊢; omega
                exact closesStar_of_stepPlus (stepPlus_trans s1 s2)
                  (ih.1 ((e2 + 1) :: E2) (List.cons_ne_nil _ _) hw2 _ (validR_inc2 hR_out)
                    (inc2_ne_nil _))
            · have hev2 : 2 * (e1' + 1) = (2 * e1' + 1) + 1 := by omega
              rw [hev2] at s1
              have s2 := step_FL_zero_succ (2 * e1' + 1) (toEven E1)
                (0 :: List.replicate (k + 1) 2 ++ [0]) ((0 : Fin 2) >> enc1 L3)
              have hw2 : e1' + 3 + weightE E1 ≤ w' := by
                simp only [weightE_cons] at hw; omega
              exact closesStar_of_stepPlus (stepPlus_trans s1 s2)
                (ih.2.2 e1' E1 hw2 _ (validR_inc2 hR_out) (inc2_ne_nil _))
        · -- R = (2 * r) :: R'
          have s1 := bounce_DB_plus2_even (2 * e1) r (toEven E1) R' ((0 : Fin 2) >> enc1 L3)
          simp only [toEven_cons, hev]
          exact closesStar_of_stepPlus s1
            (ih.2.1 (e1 :: E1) hw' (inc2^[r + 2] R') (validR_inc2_iter (r + 2) hR')
              (inc2_iter_succ_ne_nil (r + 1) R'))
    · -- ModeDB ((2 * e2 + 1) :: toEven E) R Z
      intro e2 E hw R hR hne
      rcases hR with _ | ⟨m⟩ | @⟨r, R', hR'⟩
      · contradiction
      · -- R = [2 * m + 1]
        rcases even_or_odd_nat m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rcases e2 with _ | e2'
          · have s1 := bounce_DB_one_odd_even (toEven E) k ((0 : Fin 2) >> enc1 L3)
            have hcl := close_FL_one_any L3 E (2 :: List.replicate k 2 ++ [0])
            exact closesStar_of_stepPlus s1 (closesStar_of_stepStar_closes ⟨0, rfl⟩ hcl)
          · have hev : 2 * (e2' + 1) + 1 = (2 * e2' + 1) + 2 := by omega
            rw [hev]
            have s1 := bounce_DB_plus2_odd_even (2 * e2' + 1) k (toEven E) ((0 : Fin 2) >> enc1 L3)
            have s2 := fl_drain_odd_to_one e2' (toEven E) (0 :: 2 :: List.replicate k 2 ++ [0])
              ((0 : Fin 2) >> enc1 L3)
            have hcl := close_FL_one_any L3 E
              (List.replicate e2' 0 ++ (0 :: 2 :: List.replicate k 2 ++ [0]))
            exact closesStar_of_stepPlus s1 (closesStar_of_stepStar_closes s2 hcl)
        · rcases e2 with _ | e2'
          · have s1 := bounce_DB_one_odd_odd (toEven E) k ((0 : Fin 2) >> enc1 L3)
            have hw' : weightE E ≤ w' := by omega
            have hR_out : ValidR (0 :: 0 :: List.replicate (k + 1) 2 ++ [0]) :=
              validR_cons_zero (validR_cons_zero (validR_rep_two_zero (k + 1)))
            exact closesStar_of_stepPlus s1
              (ih.2.1 E hw' _ hR_out (List.cons_ne_nil _ _))
          · have hev : 2 * (e2' + 1) + 1 = (2 * e2' + 1) + 2 := by omega
            rw [hev]
            have s1 := bounce_DB_plus2_odd_odd (2 * e2' + 1) k (toEven E) ((0 : Fin 2) >> enc1 L3)
            have hev2 : 2 * e2' + 1 = (2 * e2') + 1 := rfl
            rw [hev2] at s1
            have s2 := step_FL_zero_succ (2 * e2') (toEven E)
              (0 :: List.replicate (k + 1) 2 ++ [0]) ((0 : Fin 2) >> enc1 L3)
            have hw' : weightE (e2' :: E) ≤ w' := by
              simp only [weightE_cons]; omega
            have hR_out : ValidR (inc2 (0 :: List.replicate (k + 1) 2 ++ [0])) :=
              validR_inc2 (validR_cons_zero (validR_rep_two_zero (k + 1)))
            exact closesStar_of_stepPlus (stepPlus_trans s1 s2)
              (ih.2.1 (e2' :: E) hw' _ hR_out (inc2_ne_nil _))
      · -- R = (2 * r) :: R'
        rcases e2 with _ | e2'
        · rcases E with _ | ⟨e3, E3⟩
          · exact ⟨_, stepPlus_stepStar (bounce_DB_one_even_nil L3 r R'), Or.inl (in_FL1 _ _)⟩
          · have s1 := bounce_DB_one_even_cons (2 * e3) (toEven E3) r R' ((0 : Fin 2) >> enc1 L3)
            have hev : (2 * e3 + 2) :: toEven E3 = toEven ((e3 + 1) :: E3) := by
              simp only [toEven_cons, List.cons.injEq, and_true]; omega
            rw [hev] at s1
            have hw' : weightE ((e3 + 1) :: E3) ≤ w' := by
              simp only [weightE_cons] at hw ⊢; omega
            exact closesStar_of_stepPlus s1
              (ih.1 ((e3 + 1) :: E3) (List.cons_ne_nil _ _) hw' (inc2^[r + 2] R')
                (validR_inc2_iter (r + 2) hR') (inc2_iter_succ_ne_nil (r + 1) R'))
        · have hev : 2 * (e2' + 1) + 1 = (2 * e2' + 1) + 2 := by omega
          rw [hev]
          have s1 := bounce_DB_plus2_even (2 * e2' + 1) r (toEven E) R' ((0 : Fin 2) >> enc1 L3)
          have hw' : e2' + 3 + weightE E ≤ w' := by omega
          exact closesStar_of_stepPlus s1
            (ih.2.2 e2' E hw' (inc2^[r + 2] R') (validR_inc2_iter (r + 2) hR')
              (inc2_iter_succ_ne_nil (r + 1) R'))

private theorem close_P2_FL (L3 E : List ℕ) (hE : E ≠ []) :
    ClosesStar (ModeFL (toEven E) [0] ((0 : Fin 2) >> enc1 L3)) :=
  (close_P2_aux L3 (weightE E)).1 E hE (Nat.le_refl _) [0] validR_zero (List.cons_ne_nil _ _)

/-- Phase 1: right sweep on arbitrary `r :: R'` with all-even `toEven E`. -/
private theorem inc2_iter_cons (k d : ℕ) (R : List ℕ) :
    inc2^[k] (d :: R) = (d + 2 * k) :: R := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply, inc2, inc1_cons, ih]
    congr 1; omega

private theorem inc2_iter_nil_succ (m : ℕ) :
    inc2^[m + 1] [] = [2 * m + 1] := by
  rw [Function.iterate_succ_apply, inc2, inc1_nil, inc1_cons, inc2_iter_cons]
  congr 1; omega

private def P1_at (L3 : List ℕ) (n w : ℕ) : Prop :=
  (∀ (E : List ℕ), weightE E ≤ w → ∀ (r : ℕ) (R' : List ℕ), R'.length ≤ n →
    ClosesStar (ModeDB (toEven E) (r :: R') ((0 : Fin 2) >> enc1 L3))) ∧
  (∀ (E : List ℕ), E ≠ [] → weightE E ≤ w → ∀ (r : ℕ) (R' : List ℕ), R'.length ≤ n →
    ClosesStar (ModeDR (toEven E) (r :: R') ((0 : Fin 2) >> enc1 L3)))

private theorem close_P1_inner (L3 : List ℕ) (n : ℕ)
    (hDR_even : ∀ (E : List ℕ), E ≠ [] → ∀ (m : ℕ) (R' : List ℕ), R'.length ≤ n →
      ClosesStar (ModeDR (toEven E) ((2 * m) :: R') ((0 : Fin 2) >> enc1 L3))) :
    ∀ (w : ℕ), P1_at L3 n w
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro E hw r R' _
      rcases E with _ | ⟨e, E'⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 (r :: R')), Or.inl (in_FL1 _ _)⟩
      · simp only [weightE_cons] at hw; omega
    · intro E hE hw _ _ _
      rcases E with _ | ⟨e, E'⟩
      · contradiction
      · simp only [weightE_cons] at hw; omega
  | w' + 1 => by
    have ih := close_P1_inner L3 n hDR_even w'
    have hDB : ∀ (E : List ℕ), weightE E ≤ w' + 1 → ∀ (r : ℕ) (R' : List ℕ), R'.length ≤ n →
        ClosesStar (ModeDB (toEven E) (r :: R') ((0 : Fin 2) >> enc1 L3)) := by
      intro E hw r R' hlen
      rcases E with _ | ⟨_ | e1, E1⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 (r :: R')), Or.inl (in_FL1 _ _)⟩
      · have s1 := step_DB_zero (toEven E1) (r :: R') ((0 : Fin 2) >> enc1 L3)
        have hw' : weightE E1 ≤ w' := by simp only [weightE_cons] at hw; omega
        exact closesStar_of_stepPlus s1 (ih.1 E1 hw' (r + 2) R' hlen)
      · have hev : 2 * (e1 + 1) = 2 * e1 + 2 := by omega
        simp only [toEven_cons, hev]
        have s1 := step_DB_plus2 (2 * e1) (toEven E1) (r :: R') ((0 : Fin 2) >> enc1 L3)
        have hw' : weightE (e1 :: E1) ≤ w' := by simp only [weightE_cons] at hw ⊢; omega
        exact closesStar_of_stepPlus s1
          (ih.2 (e1 :: E1) (List.cons_ne_nil _ _) hw' (r + 3) R' hlen)
    refine ⟨hDB, ?_⟩
    intro E hE hw r R' hlen
    rcases even_or_odd_nat r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hDR_even E hE m R' hlen
    · have s1 := bounce_DR_odd m (toEven E) R' ((0 : Fin 2) >> enc1 L3)
      rcases R' with _ | ⟨r1, R''⟩
      · rw [inc2_iter_nil_succ m] at s1
        exact closesStar_of_stepPlus s1 (hDB E hw (2 * m + 1) [] hlen)
      · rw [inc2_iter_cons (m + 1) r1 R''] at s1
        have hlen' : R''.length ≤ n := by simp only [List.length_cons] at hlen; omega
        exact closesStar_of_stepPlus s1 (hDB E hw (r1 + 2 * (m + 1)) R'' hlen')

private theorem close_P1_aux (L3 : List ℕ) : ∀ (n w : ℕ), P1_at L3 n w
  | 0, w => by
    refine close_P1_inner L3 0 ?_ w
    intro E hE m R' hlen
    rcases R' with _ | ⟨r1, R''⟩
    · have s1 := dr_drain_steps m 0 (toEven E) [] ((0 : Fin 2) >> enc1 L3)
      rw [toEven_replicate_zero m E] at s1
      have hne : List.replicate m 0 ++ E ≠ [] := by
        intro h; exact hE (List.append_eq_nil_iff.mp h).2
      rcases hrep : List.replicate m 0 ++ E with _ | ⟨e0, E_rest⟩
      · exact absurd hrep hne
      · rw [hrep, toEven_cons] at s1
        have s2 := step_DR_zero_nil (2 * e0) (toEven E_rest) ((0 : Fin 2) >> enc1 L3)
        have hev : (2 * e0 + 2) :: toEven E_rest = toEven ((e0 + 1) :: E_rest) := by
          simp only [toEven_cons, List.cons.injEq, and_true]; omega
        rw [hev] at s2
        have s12 := stepStar_stepPlus_stepPlus s1 s2
        exact closesStar_of_stepPlus s12 (close_P2_FL L3 ((e0 + 1) :: E_rest) (List.cons_ne_nil _
          _))
    · simp only [List.length_cons] at hlen; omega
  | n' + 1, w => by
    have ih_n := close_P1_aux L3 n'
    refine close_P1_inner L3 (n' + 1) ?_ w
    intro E hE m R' hlen
    have s1 := dr_drain_steps m 0 (toEven E) R' ((0 : Fin 2) >> enc1 L3)
    rw [toEven_replicate_zero m E] at s1
    have hne : List.replicate m 0 ++ E ≠ [] := by
      intro h; exact hE (List.append_eq_nil_iff.mp h).2
    rcases hrep : List.replicate m 0 ++ E with _ | ⟨e0, E_rest⟩
    · exact absurd hrep hne
    · rw [hrep, toEven_cons] at s1
      rcases R' with _ | ⟨r1, R''⟩
      · have s2 := step_DR_zero_nil (2 * e0) (toEven E_rest) ((0 : Fin 2) >> enc1 L3)
        have hev : (2 * e0 + 2) :: toEven E_rest = toEven ((e0 + 1) :: E_rest) := by
          simp only [toEven_cons, List.cons.injEq, and_true]; omega
        rw [hev] at s2
        have s12 := stepStar_stepPlus_stepPlus s1 s2
        exact closesStar_of_stepPlus s12 (close_P2_FL L3 ((e0 + 1) :: E_rest) (List.cons_ne_nil _
          _))
      · have s2 := step_DR_zero_cons (2 * e0) (toEven E_rest) r1 R'' ((0 : Fin 2) >> enc1 L3)
        have hev : (2 * e0 + 2) :: toEven E_rest = toEven ((e0 + 1) :: E_rest) := by
          simp only [toEven_cons, List.cons.injEq, and_true]; omega
        rw [hev] at s2
        have s12 := stepStar_stepPlus_stepPlus s1 s2
        have hlen' : R''.length ≤ n' := by simp only [List.length_cons] at hlen; omega
        exact closesStar_of_stepPlus s12
          ((ih_n (weightE ((e0 + 1) :: E_rest))).2 ((e0 + 1) :: E_rest)
            (List.cons_ne_nil _ _) (Nat.le_refl _) r1 R'' hlen')

private theorem close_DB1_one (L3 : List ℕ) (d : ℕ) (R' : List ℕ) :
    ∃ cfg', ((cfg_DB1 (1 :: L3) (d :: R')) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have s1 := step_entry_DB1_one L3 d R'
  have hP1 := (close_P1_aux L3 R'.length (weightE [0])).2 [0]
    (List.cons_ne_nil _ _) (Nat.le_refl _) (d + 1) R' (Nat.le_refl _)
  exact closes_of_stepPlus_closesStar s1 hP1

private theorem close_DB1 (L R : List ℕ) :
    ∃ cfg', ((cfg_DB1 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · -- L = []
    refine ⟨cfg_FL1 [1] R, ?_, Or.inl (in_FL1 [1] R)⟩
    unfold cfg_DB1 cfg_FL1
    rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
    execute 2
  · -- L = 0 :: L'
    refine ⟨cfg_DB1 L' (inc1 (inc1 R)), ?_, Or.inl (in_DB1 L' (inc1 (inc1 R)))⟩
    unfold cfg_DB1
    rw [enc1_zero L', ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 2
  · -- L = 1 :: L'
    rcases R with _ | ⟨d, R'⟩
    · refine ⟨cfg_DB1 L' [0, 0, 0], ?_, Or.inl (in_DB1 L' [0, 0, 0])⟩
      unfold cfg_DB1
      rw [enc1_nil, enc1_succ 0 L', enc1_zero L',
        enc1_zero [0, 0], enc1_zero [0], enc1_zero_nil]
      execute 13
    · exact close_DB1_one L' d R'
  · -- L = (a + 2) :: L'
    refine ⟨cfg_DR1 (a :: L') (inc1 (inc1 (inc1 R))), ?_,
      Or.inl (in_DR1 (a :: L') (inc1 (inc1 (inc1 R))))⟩
    unfold cfg_DB1 cfg_DR1
    rw [enc1_succ (a + 1) L', enc1_succ a L',
      ← one_cons_enc1 (inc1 (inc1 R)), ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 2

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | DR =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_DR1 (L.map Prod.fst) (R.map Prod.fst)
  | FL =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_FL1 (L.map Prod.fst) (R.map Prod.fst)
  | DB =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_DB1 (L.map Prod.fst) (R.map Prod.fst)

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.DR, [(1, 0)], [(0, 0), (2, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [encLeft_eq_enc1, encRight_eq_enc1]
  simp only [List.map_cons, List.map_nil, enc1_succ, enc1_zero, enc1_nil]
  execute 12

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
  refine ⟨[.DR, .FL, .DB], by decide, ?_⟩
  intro m; cases m with
  | DR => exact List.Mem.head _
  | FL => exact List.Mem.tail _ (List.Mem.head _)
  | DB => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | DR => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | FL => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DB => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Wave 15: Multi-Step Contractions, Non-Halting Mode Closures, and ValidStack18 Shield
-- ============================================================================

private theorem step_DR1_plus2 (L : List ℕ) (d : ℕ) (R : List ℕ) :
    (cfg_DR1 L ((d + 2) :: R)) [target_tm]⊢⁺ cfg_DR1 (0 :: L) (d :: R) := by
  unfold cfg_DR1
  rw [enc1_succ (d + 1) R, enc1_succ d R, enc1_zero L]
  execute 2

private theorem dr1_drain_plus2_steps (k d : ℕ) (L R : List ℕ) :
    (cfg_DR1 L ((2 * k + d) :: R)) [target_tm]⊢*
      cfg_DR1 (List.replicate k 0 ++ L) (d :: R) := by
  induction k generalizing L with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + d = (2 * k + d) + 2 := by omega
    have hrep : List.replicate (k + 1) 0 ++ L = List.replicate k 0 ++ (0 :: L) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h1, hrep]
    exact stepStar_trans (stepPlus_stepStar (step_DR1_plus2 L (2 * k + d) R)) (ih (0 :: L))

private theorem step_FL1_plus2 (a : ℕ) (L R : List ℕ) :
    (cfg_FL1 ((a + 2) :: L) R) [target_tm]⊢⁺ cfg_FL1 (a :: L) (0 :: R) := by
  unfold cfg_FL1
  rw [enc1_succ (a + 1) L, enc1_succ a L, enc1_zero R]
  execute 2

private theorem fl1_drain_plus2_steps (k a : ℕ) (L R : List ℕ) :
    (cfg_FL1 ((2 * k + a) :: L) R) [target_tm]⊢*
      cfg_FL1 (a :: L) (List.replicate k 0 ++ R) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + a = (2 * k + a) + 2 := by omega
    have hrep : List.replicate (k + 1) 0 ++ R = List.replicate k 0 ++ (0 :: R) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h1, hrep]
    exact stepStar_trans (stepPlus_stepStar (step_FL1_plus2 (2 * k + a) L R)) (ih (0 :: R))

private theorem step_DB1_zero (L R : List ℕ) :
    (cfg_DB1 (0 :: L) R) [target_tm]⊢⁺ cfg_DB1 L (inc2 R) := by
  unfold cfg_DB1 inc2
  rw [enc1_zero L, ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 2

private theorem db1_pop_zeros_steps (k : ℕ) (L R : List ℕ) :
    (cfg_DB1 (List.replicate k 0 ++ L) R) [target_tm]⊢*
      cfg_DB1 L (inc2^[k] R) := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Function.iterate_zero, id_eq]
    exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact stepStar_trans (stepPlus_stepStar (step_DB1_zero (List.replicate k 0 ++ L) R))
      (ih (inc2 R))

private theorem close_DR1_nonhalting (L R : List ℕ) :
    ∃ cfg', ((cfg_DR1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · rcases L with _ | ⟨_ | _ | a, L'⟩
    · refine ⟨cfg_FL1 [1] [], ?_, in_FL1 [1] []⟩
      unfold cfg_DR1 cfg_FL1
      rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
      execute 2
    · refine ⟨cfg_DB1 L' [1], ?_, in_DB1 L' [1]⟩
      unfold cfg_DR1 cfg_DB1
      rw [enc1_nil, enc1_zero L', enc1_succ 0 [], enc1_zero_nil]
      execute 2
    · refine ⟨cfg_DB1 L' [0, 0, 0], ?_, in_DB1 L' [0, 0, 0]⟩
      unfold cfg_DR1 cfg_DB1
      rw [enc1_nil, enc1_succ 0 L', enc1_zero L',
        enc1_zero [0, 0], enc1_zero [0], enc1_zero_nil]
      execute 13
    · refine ⟨cfg_DR1 (a :: L') [2], ?_, in_DR1 (a :: L') [2]⟩
      unfold cfg_DR1
      rw [enc1_nil, enc1_succ (a + 1) L', enc1_succ a L',
        enc1_succ 1 [], enc1_succ 0 [], enc1_zero_nil]
      execute 2
  · rcases R' with _ | ⟨d', R''⟩
    · refine ⟨cfg_FL1 (inc1 (inc1 L)) [0], ?_, in_FL1 (inc1 (inc1 L)) [0]⟩
      unfold cfg_DR1 cfg_FL1
      rw [enc1_zero_nil, ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
      execute 5
    · refine ⟨cfg_DR1 (inc1 (inc1 L)) (d' :: R''), ?_, in_DR1 (inc1 (inc1 L)) (d' :: R'')⟩
      unfold cfg_DR1
      rw [enc1_zero (d' :: R''), ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
      execute 6
  · refine ⟨cfg_DB1 (0 :: L) R', ?_, in_DB1 (0 :: L) R'⟩
    unfold cfg_DR1 cfg_DB1
    rw [enc1_succ 0 R', enc1_zero R', enc1_zero L]
    execute 2
  · refine ⟨cfg_DR1 (0 :: L) (d :: R'), ?_, in_DR1 (0 :: L) (d :: R')⟩
    unfold cfg_DR1
    rw [enc1_succ (d + 1) R', enc1_succ d R', enc1_zero L]
    execute 2

private theorem mode_DR_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((evalStackCfg .DR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
  exact close_DR1_nonhalting (L.map Prod.fst) (R.map Prod.fst)

private theorem close_FL1_nil_nonhalting (R : List ℕ) :
    ∃ cfg', ((cfg_FL1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_DR1 [1] R, ?_, in_DR1 [1] R⟩
  unfold cfg_FL1 cfg_DR1
  rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
  execute 3

private theorem close_FL1_head_zero_nonhalting (L' R : List ℕ) :
    ∃ cfg', ((cfg_FL1 (0 :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L' with _ | ⟨_ | a2, L''⟩
  · refine ⟨cfg_DB1 [] (0 :: R), ?_, in_DB1 [] (0 :: R)⟩
    unfold cfg_FL1 cfg_DB1
    rw [enc1_zero_nil, enc1_nil, enc1_zero R]
    execute 2
  · refine ⟨cfg_FL1 (inc1 (inc1 L'')) (inc1 (inc1 R)), ?_,
      in_FL1 (inc1 (inc1 L'')) (inc1 (inc1 R))⟩
    unfold cfg_FL1
    rw [enc1_zero (0 :: L''), enc1_zero L'',
      ← one_cons_enc1 (inc1 L''), ← one_cons_enc1 L'',
      ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 8
  · refine ⟨cfg_DR1 (a2 :: L'') (1 :: R), ?_, in_DR1 (a2 :: L'') (1 :: R)⟩
    unfold cfg_FL1 cfg_DR1
    rw [enc1_zero ((a2 + 1) :: L''), enc1_succ a2 L'', enc1_succ 0 R, enc1_zero R]
    execute 2

private theorem close_FL1_head_add2_nonhalting (a : ℕ) (L' R : List ℕ) :
    ∃ cfg', ((cfg_FL1 ((a + 2) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_FL1 (a :: L') (0 :: R), ⟨?_, in_FL1 (a :: L') (0 :: R)⟩⟩
  exact step_FL1_plus2 a L' R

private theorem close_DB1_nil_nonhalting (R : List ℕ) :
    ∃ cfg', ((cfg_DB1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_FL1 [1] R, ?_, in_FL1 [1] R⟩
  unfold cfg_DB1 cfg_FL1
  rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
  execute 2

private theorem close_DB1_head_zero_nonhalting (L' R : List ℕ) :
    ∃ cfg', ((cfg_DB1 (0 :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_DB1 L' (inc1 (inc1 R)), ?_, in_DB1 L' (inc1 (inc1 R))⟩
  exact step_DB1_zero L' R

private theorem close_DB1_head_add2_nonhalting (a : ℕ) (L' R : List ℕ) :
    ∃ cfg', ((cfg_DB1 ((a + 2) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_DR1 (a :: L') (inc1 (inc1 (inc1 R))), ?_,
    in_DR1 (a :: L') (inc1 (inc1 (inc1 R)))⟩
  unfold cfg_DB1 cfg_DR1
  rw [enc1_succ (a + 1) L', enc1_succ a L',
    ← one_cons_enc1 (inc1 (inc1 R)), ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
  execute 2

private def ValidStack18 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ (L ≠ [] ∨ R ≠ [])

private theorem validStack18_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack18 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem toPairs_ne_nil {L : List ℕ} (h : L ≠ []) : toPairs L ≠ [] := by
  rcases L with _ | ⟨a, L'⟩
  · contradiction
  · exact List.cons_ne_nil _ _

private theorem inc1_ne_nil (L : List ℕ) : inc1 L ≠ [] := by
  rcases L with _ | ⟨a, L'⟩ <;> simp [inc1]

private theorem in_DR1_valid_left {L : List ℕ} (R : List ℕ) (hL : L ≠ []) :
    ValidStack18 (cfg_DR1 L R) :=
  ⟨.DR, toPairs L, toPairs R, by simp [evalStackCfg, cfg_DR1], Or.inl (toPairs_ne_nil hL)⟩

private theorem in_DR1_valid_right (L : List ℕ) {R : List ℕ} (hR : R ≠ []) :
    ValidStack18 (cfg_DR1 L R) :=
  ⟨.DR, toPairs L, toPairs R, by simp [evalStackCfg, cfg_DR1], Or.inr (toPairs_ne_nil hR)⟩

private theorem in_FL1_valid_left {L : List ℕ} (R : List ℕ) (hL : L ≠ []) :
    ValidStack18 (cfg_FL1 L R) :=
  ⟨.FL, toPairs L, toPairs R, by simp [evalStackCfg, cfg_FL1], Or.inl (toPairs_ne_nil hL)⟩

private theorem in_DB1_valid_right (L : List ℕ) {R : List ℕ} (hR : R ≠ []) :
    ValidStack18 (cfg_DB1 L R) :=
  ⟨.DB, toPairs L, toPairs R, by simp [evalStackCfg, cfg_DB1], Or.inr (toPairs_ne_nil hR)⟩

private theorem init_reaches_validStack18 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack18 cfg₀ := by
  refine ⟨cfg_DB1 [0] [0], ?_, in_DB1_valid_right [0] (List.cons_ne_nil _ _)⟩
  unfold cfg_DB1
  rw [enc1_zero_nil]
  execute 3

private def ClosesValid (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
    (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)

private def ClosesStarValid (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢* cfg') ∧
    (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)

private theorem closesValid_of_stepPlus_closesStarValid {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ClosesStarValid c₂) : ClosesValid c₁ := by
  obtain ⟨cfg', h₂', hsys⟩ := h₂
  exact ⟨cfg', stepPlus_stepStar_stepPlus h₁ h₂', hsys⟩

private theorem closesStarValid_of_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ClosesStarValid c₂) : ClosesStarValid c₁ := by
  obtain ⟨cfg', h₂', hsys⟩ := h₂
  exact ⟨cfg', stepStar_trans (stepPlus_stepStar h₁) h₂', hsys⟩

private theorem closesStarValid_of_stepStar_closesValid {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : ClosesValid c₂) : ClosesStarValid c₁ := by
  obtain ⟨cfg', h₂', hsys⟩ := h₂
  exact ⟨cfg', stepStar_trans h₁ (stepPlus_stepStar h₂'), hsys⟩

private theorem close_FL_one_any_valid (L3 E R : List ℕ) :
    ClosesValid (ModeFL (1 :: toEven E) R ((0 : Fin 2) >> enc1 L3)) := by
  rcases E with _ | ⟨e3, E3⟩
  · exact ⟨_, exit_FL_one L3 R, Or.inl (in_DR1_valid_left _ (inc1_ne_nil _))⟩
  · refine ⟨⟨some A, ⟨1, (encM ((2 * e3) :: toEven E3) ((0 : Fin 2) >> enc1 L3)).tail,
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> enc1 R⟩⟩, ?_, Or.inr rfl⟩
    unfold ModeFL
    simp only [toEven_cons]
    rw [encM_succ 0 ((2 * e3) :: toEven E3) ((0 : Fin 2) >> enc1 L3),
      encM_zero ((2 * e3) :: toEven E3) ((0 : Fin 2) >> enc1 L3)]
    execute 3

private def P2Valid_at (L3 : List ℕ) (w : ℕ) : Prop :=
  (∀ (E : List ℕ), E ≠ [] → weightE E ≤ w → ∀ (R : List ℕ), ValidR R → R ≠ [] →
    ClosesStarValid (ModeFL (toEven E) R ((0 : Fin 2) >> enc1 L3))) ∧
  (∀ (E : List ℕ), weightE E ≤ w → ∀ (R : List ℕ), ValidR R → R ≠ [] →
    ClosesStarValid (ModeDB (toEven E) R ((0 : Fin 2) >> enc1 L3))) ∧
  (∀ (e2 : ℕ) (E : List ℕ), e2 + 3 + weightE E ≤ w → ∀ (R : List ℕ), ValidR R → R ≠ [] →
    ClosesStarValid (ModeDB ((2 * e2 + 1) :: toEven E) R ((0 : Fin 2) >> enc1 L3)))

private theorem close_P2_valid_aux (L3 : List ℕ) : ∀ (w : ℕ), P2Valid_at L3 w
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro E hE hw _ _ _
      rcases E with _ | ⟨e, E'⟩
      · contradiction
      · simp only [weightE_cons] at hw; omega
    · intro E hw R _ _
      rcases E with _ | ⟨e, E'⟩
      · exact
          ⟨_, stepPlus_stepStar (exit_DB_nil L3 R), Or.inl (in_FL1_valid_left _ (inc1_ne_nil _))⟩
      · simp only [weightE_cons] at hw; omega
    · intro e2 E hw _ _ _
      omega
  | w' + 1 => by
    have ih := close_P2_valid_aux L3 w'
    refine ⟨?_, ?_, ?_⟩
    · intro E hE hw R hR _
      rcases E with _ | ⟨_ | e1, E1⟩
      · contradiction
      · rcases E1 with _ | ⟨_ | e2, E2⟩
        · exact ⟨_, stepPlus_stepStar (exit_FL_zero L3 R),
            Or.inl (in_DB1_valid_right _ (List.cons_ne_nil _ _))⟩
        · rcases E2 with _ | ⟨e3, E3⟩
          · exact ⟨_, stepPlus_stepStar (exit_FL_zero_zero L3 R),
              Or.inl (in_FL1_valid_left _ (List.cons_ne_nil _ _))⟩
          · have s1 := step_FL_zero_zero_cons (2 * e3) (toEven E3) R ((0 : Fin 2) >> enc1 L3)
            have hev : (2 * e3 + 2) :: toEven E3 = toEven ((e3 + 1) :: E3) := by
              simp only [toEven_cons, List.cons.injEq, and_true]; omega
            rw [hev] at s1
            have hw' : weightE ((e3 + 1) :: E3) ≤ w' := by
              simp only [weightE_cons] at hw ⊢; omega
            exact closesStarValid_of_stepPlus s1
              (ih.1 ((e3 + 1) :: E3) (List.cons_ne_nil _ _) hw' (inc2 R) (validR_inc2 hR)
                (inc2_ne_nil R))
        · have s1 := step_FL_zero_succ (2 * e2 + 1) (toEven E2) R ((0 : Fin 2) >> enc1 L3)
          have hev : 2 * (e2 + 1) = 2 * e2 + 1 + 1 := by omega
          simp only [toEven_cons, hev]
          have hw' : e2 + 3 + weightE E2 ≤ w' := by
            simp only [weightE_cons] at hw; omega
          exact closesStarValid_of_stepPlus s1
            (ih.2.2 e2 E2 hw' (inc2 R) (validR_inc2 hR) (inc2_ne_nil R))
      · have s1 := step_FL_plus2 (2 * e1) (toEven E1) R ((0 : Fin 2) >> enc1 L3)
        have hev : 2 * (e1 + 1) = 2 * e1 + 2 := by omega
        simp only [toEven_cons, hev]
        have hw' : weightE (e1 :: E1) ≤ w' := by
          simp only [weightE_cons] at hw ⊢; omega
        exact closesStarValid_of_stepPlus s1
          (ih.1 (e1 :: E1) (List.cons_ne_nil _ _) hw' (0 :: R) (validR_cons_zero hR)
            (List.cons_ne_nil _ _))
    · intro E hw R hR hne
      rcases E with _ | ⟨_ | e1, E1⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 R),
          Or.inl (in_FL1_valid_left _ (inc1_ne_nil _))⟩
      · have s1 := step_DB_zero (toEven E1) R ((0 : Fin 2) >> enc1 L3)
        have hw' : weightE E1 ≤ w' := by
          simp only [weightE_cons] at hw; omega
        exact closesStarValid_of_stepPlus s1
          (ih.2.1 E1 hw' (inc2 R) (validR_inc2 hR) (inc2_ne_nil R))
      · have hev : 2 * (e1 + 1) = 2 * e1 + 2 := by omega
        have hw' : weightE (e1 :: E1) ≤ w' := by
          simp only [weightE_cons] at hw ⊢; omega
        rcases hR with _ | ⟨m⟩ | @⟨r, R', hR'⟩
        · contradiction
        · rcases even_or_odd_nat m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have s1 := bounce_DB_plus2_odd_even (2 * e1) k (toEven E1) ((0 : Fin 2) >> enc1 L3)
            simp only [toEven_cons, hev]
            have hR_out : ValidR (0 :: 2 :: List.replicate k 2 ++ [0]) :=
              validR_cons_zero (validR_cons_two (validR_rep_two_zero k))
            exact closesStarValid_of_stepPlus s1
              (ih.1 (e1 :: E1) (List.cons_ne_nil _ _) hw' _ hR_out (List.cons_ne_nil _ _))
          · have s1 := bounce_DB_plus2_odd_odd (2 * e1) k (toEven E1) ((0 : Fin 2) >> enc1 L3)
            simp only [toEven_cons, hev]
            have hR_out : ValidR (0 :: List.replicate (k + 1) 2 ++ [0]) :=
              validR_cons_zero (validR_rep_two_zero (k + 1))
            rcases e1 with _ | e1'
            · rcases E1 with _ | ⟨e2, E2⟩
              · have s2 := exit_FL_zero_zero L3 (0 :: List.replicate (k + 1) 2 ++ [0])
                exact ⟨_, stepPlus_stepStar (stepPlus_trans s1 s2),
                  Or.inl (in_FL1_valid_left _ (List.cons_ne_nil _ _))⟩
              · have s2 := step_FL_zero_zero_cons (2 * e2) (toEven E2)
                  (0 :: List.replicate (k + 1) 2 ++ [0]) ((0 : Fin 2) >> enc1 L3)
                have hev2 : (2 * e2 + 2) :: toEven E2 = toEven ((e2 + 1) :: E2) := by
                  simp only [toEven_cons, List.cons.injEq, and_true]; omega
                rw [hev2] at s2
                have hw2 : weightE ((e2 + 1) :: E2) ≤ w' := by
                  simp only [weightE_cons] at hw ⊢; omega
                exact closesStarValid_of_stepPlus (stepPlus_trans s1 s2)
                  (ih.1 ((e2 + 1) :: E2) (List.cons_ne_nil _ _) hw2 _ (validR_inc2 hR_out)
                    (inc2_ne_nil _))
            · have hev2 : 2 * (e1' + 1) = (2 * e1' + 1) + 1 := by omega
              rw [hev2] at s1
              have s2 := step_FL_zero_succ (2 * e1' + 1) (toEven E1)
                (0 :: List.replicate (k + 1) 2 ++ [0]) ((0 : Fin 2) >> enc1 L3)
              have hw2 : e1' + 3 + weightE E1 ≤ w' := by
                simp only [weightE_cons] at hw; omega
              exact closesStarValid_of_stepPlus (stepPlus_trans s1 s2)
                (ih.2.2 e1' E1 hw2 _ (validR_inc2 hR_out) (inc2_ne_nil _))
        · have s1 := bounce_DB_plus2_even (2 * e1) r (toEven E1) R' ((0 : Fin 2) >> enc1 L3)
          simp only [toEven_cons, hev]
          exact closesStarValid_of_stepPlus s1
            (ih.2.1 (e1 :: E1) hw' (inc2^[r + 2] R') (validR_inc2_iter (r + 2) hR')
              (inc2_iter_succ_ne_nil (r + 1) R'))
    · intro e2 E hw R hR hne
      rcases hR with _ | ⟨m⟩ | @⟨r, R', hR'⟩
      · contradiction
      · rcases even_or_odd_nat m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rcases e2 with _ | e2'
          · have s1 := bounce_DB_one_odd_even (toEven E) k ((0 : Fin 2) >> enc1 L3)
            have hcl := close_FL_one_any_valid L3 E (2 :: List.replicate k 2 ++ [0])
            exact closesStarValid_of_stepPlus s1 (closesStarValid_of_stepStar_closesValid
              ⟨0, rfl⟩ hcl)
          · have hev : 2 * (e2' + 1) + 1 = (2 * e2' + 1) + 2 := by omega
            rw [hev]
            have s1 := bounce_DB_plus2_odd_even (2 * e2' + 1) k (toEven E) ((0 : Fin 2) >> enc1 L3)
            have s2 := fl_drain_odd_to_one e2' (toEven E) (0 :: 2 :: List.replicate k 2 ++ [0])
              ((0 : Fin 2) >> enc1 L3)
            have hcl := close_FL_one_any_valid L3 E
              (List.replicate e2' 0 ++ (0 :: 2 :: List.replicate k 2 ++ [0]))
            exact closesStarValid_of_stepPlus s1 (closesStarValid_of_stepStar_closesValid s2 hcl)
        · rcases e2 with _ | e2'
          · have s1 := bounce_DB_one_odd_odd (toEven E) k ((0 : Fin 2) >> enc1 L3)
            have hw' : weightE E ≤ w' := by omega
            have hR_out : ValidR (0 :: 0 :: List.replicate (k + 1) 2 ++ [0]) :=
              validR_cons_zero (validR_cons_zero (validR_rep_two_zero (k + 1)))
            exact closesStarValid_of_stepPlus s1
              (ih.2.1 E hw' _ hR_out (List.cons_ne_nil _ _))
          · have hev : 2 * (e2' + 1) + 1 = (2 * e2' + 1) + 2 := by omega
            rw [hev]
            have s1 := bounce_DB_plus2_odd_odd (2 * e2' + 1) k (toEven E) ((0 : Fin 2) >> enc1 L3)
            have hev2 : 2 * e2' + 1 = (2 * e2') + 1 := rfl
            rw [hev2] at s1
            have s2 := step_FL_zero_succ (2 * e2') (toEven E)
              (0 :: List.replicate (k + 1) 2 ++ [0]) ((0 : Fin 2) >> enc1 L3)
            have hw' : weightE (e2' :: E) ≤ w' := by
              simp only [weightE_cons]; omega
            have hR_out : ValidR (inc2 (0 :: List.replicate (k + 1) 2 ++ [0])) :=
              validR_inc2 (validR_cons_zero (validR_rep_two_zero (k + 1)))
            exact closesStarValid_of_stepPlus (stepPlus_trans s1 s2)
              (ih.2.1 (e2' :: E) hw' _ hR_out (inc2_ne_nil _))
      · rcases e2 with _ | e2'
        · rcases E with _ | ⟨e3, E3⟩
          · exact ⟨_, stepPlus_stepStar (bounce_DB_one_even_nil L3 r R'),
              Or.inl (in_FL1_valid_left _ (List.cons_ne_nil _ _))⟩
          · have s1 := bounce_DB_one_even_cons (2 * e3) (toEven E3) r R' ((0 : Fin 2) >> enc1 L3)
            have hev : (2 * e3 + 2) :: toEven E3 = toEven ((e3 + 1) :: E3) := by
              simp only [toEven_cons, List.cons.injEq, and_true]; omega
            rw [hev] at s1
            have hw' : weightE ((e3 + 1) :: E3) ≤ w' := by
              simp only [weightE_cons] at hw ⊢; omega
            exact closesStarValid_of_stepPlus s1
              (ih.1 ((e3 + 1) :: E3) (List.cons_ne_nil _ _) hw' (inc2^[r + 2] R')
                (validR_inc2_iter (r + 2) hR') (inc2_iter_succ_ne_nil (r + 1) R'))
        · have hev : 2 * (e2' + 1) + 1 = (2 * e2' + 1) + 2 := by omega
          rw [hev]
          have s1 := bounce_DB_plus2_even (2 * e2' + 1) r (toEven E) R' ((0 : Fin 2) >> enc1 L3)
          have hw' : e2' + 3 + weightE E ≤ w' := by omega
          exact closesStarValid_of_stepPlus s1
            (ih.2.2 e2' E hw' (inc2^[r + 2] R') (validR_inc2_iter (r + 2) hR')
              (inc2_iter_succ_ne_nil (r + 1) R'))

private theorem close_P2_FL_valid (L3 E : List ℕ) (hE : E ≠ []) :
    ClosesStarValid (ModeFL (toEven E) [0] ((0 : Fin 2) >> enc1 L3)) :=
  (close_P2_valid_aux L3 (weightE E)).1 E hE (Nat.le_refl _) [0] validR_zero (List.cons_ne_nil _ _)

private def P1Valid_at (L3 : List ℕ) (n w : ℕ) : Prop :=
  (∀ (E : List ℕ), weightE E ≤ w → ∀ (r : ℕ) (R' : List ℕ), R'.length ≤ n →
    ClosesStarValid (ModeDB (toEven E) (r :: R') ((0 : Fin 2) >> enc1 L3))) ∧
  (∀ (E : List ℕ), E ≠ [] → weightE E ≤ w → ∀ (r : ℕ) (R' : List ℕ), R'.length ≤ n →
    ClosesStarValid (ModeDR (toEven E) (r :: R') ((0 : Fin 2) >> enc1 L3)))

private theorem close_P1_valid_inner (L3 : List ℕ) (n : ℕ)
    (hDR_even : ∀ (E : List ℕ), E ≠ [] → ∀ (m : ℕ) (R' : List ℕ), R'.length ≤ n →
      ClosesStarValid (ModeDR (toEven E) ((2 * m) :: R') ((0 : Fin 2) >> enc1 L3))) :
    ∀ (w : ℕ), P1Valid_at L3 n w
  | 0 => by
    refine ⟨?_, ?_⟩
    · intro E hw r R' _
      rcases E with _ | ⟨e, E'⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 (r :: R')),
          Or.inl (in_FL1_valid_left _ (inc1_ne_nil _))⟩
      · simp only [weightE_cons] at hw; omega
    · intro E hE hw _ _ _
      rcases E with _ | ⟨e, E'⟩
      · contradiction
      · simp only [weightE_cons] at hw; omega
  | w' + 1 => by
    have ih := close_P1_valid_inner L3 n hDR_even w'
    have hDB : ∀ (E : List ℕ), weightE E ≤ w' + 1 → ∀ (r : ℕ) (R' : List ℕ), R'.length ≤ n →
        ClosesStarValid (ModeDB (toEven E) (r :: R') ((0 : Fin 2) >> enc1 L3)) := by
      intro E hw r R' hlen
      rcases E with _ | ⟨_ | e1, E1⟩
      · exact ⟨_, stepPlus_stepStar (exit_DB_nil L3 (r :: R')),
          Or.inl (in_FL1_valid_left _ (inc1_ne_nil _))⟩
      · have s1 := step_DB_zero (toEven E1) (r :: R') ((0 : Fin 2) >> enc1 L3)
        have hw' : weightE E1 ≤ w' := by simp only [weightE_cons] at hw; omega
        exact closesStarValid_of_stepPlus s1 (ih.1 E1 hw' (r + 2) R' hlen)
      · have hev : 2 * (e1 + 1) = 2 * e1 + 2 := by omega
        simp only [toEven_cons, hev]
        have s1 := step_DB_plus2 (2 * e1) (toEven E1) (r :: R') ((0 : Fin 2) >> enc1 L3)
        have hw' : weightE (e1 :: E1) ≤ w' := by simp only [weightE_cons] at hw ⊢; omega
        exact closesStarValid_of_stepPlus s1
          (ih.2 (e1 :: E1) (List.cons_ne_nil _ _) hw' (r + 3) R' hlen)
    refine ⟨hDB, ?_⟩
    intro E hE hw r R' hlen
    rcases even_or_odd_nat r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hDR_even E hE m R' hlen
    · have s1 := bounce_DR_odd m (toEven E) R' ((0 : Fin 2) >> enc1 L3)
      rcases R' with _ | ⟨r1, R''⟩
      · rw [inc2_iter_nil_succ m] at s1
        exact closesStarValid_of_stepPlus s1 (hDB E hw (2 * m + 1) [] hlen)
      · rw [inc2_iter_cons (m + 1) r1 R''] at s1
        have hlen' : R''.length ≤ n := by simp only [List.length_cons] at hlen; omega
        exact closesStarValid_of_stepPlus s1 (hDB E hw (r1 + 2 * (m + 1)) R'' hlen')

private theorem close_P1_valid_aux (L3 : List ℕ) : ∀ (n w : ℕ), P1Valid_at L3 n w
  | 0, w => by
    refine close_P1_valid_inner L3 0 ?_ w
    intro E hE m R' hlen
    rcases R' with _ | ⟨r1, R''⟩
    · have s1 := dr_drain_steps m 0 (toEven E) [] ((0 : Fin 2) >> enc1 L3)
      rw [toEven_replicate_zero m E] at s1
      have hne : List.replicate m 0 ++ E ≠ [] := by
        intro h; exact hE (List.append_eq_nil_iff.mp h).2
      rcases hrep : List.replicate m 0 ++ E with _ | ⟨e0, E_rest⟩
      · exact absurd hrep hne
      · rw [hrep, toEven_cons] at s1
        have s2 := step_DR_zero_nil (2 * e0) (toEven E_rest) ((0 : Fin 2) >> enc1 L3)
        have hev : (2 * e0 + 2) :: toEven E_rest = toEven ((e0 + 1) :: E_rest) := by
          simp only [toEven_cons, List.cons.injEq, and_true]; omega
        rw [hev] at s2
        have s12 := stepStar_stepPlus_stepPlus s1 s2
        exact closesStarValid_of_stepPlus s12
          (close_P2_FL_valid L3 ((e0 + 1) :: E_rest) (List.cons_ne_nil _ _))
    · simp only [List.length_cons] at hlen; omega
  | n' + 1, w => by
    have ih_n := close_P1_valid_aux L3 n'
    refine close_P1_valid_inner L3 (n' + 1) ?_ w
    intro E hE m R' hlen
    have s1 := dr_drain_steps m 0 (toEven E) R' ((0 : Fin 2) >> enc1 L3)
    rw [toEven_replicate_zero m E] at s1
    have hne : List.replicate m 0 ++ E ≠ [] := by
      intro h; exact hE (List.append_eq_nil_iff.mp h).2
    rcases hrep : List.replicate m 0 ++ E with _ | ⟨e0, E_rest⟩
    · exact absurd hrep hne
    · rw [hrep, toEven_cons] at s1
      rcases R' with _ | ⟨r1, R''⟩
      · have s2 := step_DR_zero_nil (2 * e0) (toEven E_rest) ((0 : Fin 2) >> enc1 L3)
        have hev : (2 * e0 + 2) :: toEven E_rest = toEven ((e0 + 1) :: E_rest) := by
          simp only [toEven_cons, List.cons.injEq, and_true]; omega
        rw [hev] at s2
        have s12 := stepStar_stepPlus_stepPlus s1 s2
        exact closesStarValid_of_stepPlus s12
          (close_P2_FL_valid L3 ((e0 + 1) :: E_rest) (List.cons_ne_nil _ _))
      · have s2 := step_DR_zero_cons (2 * e0) (toEven E_rest) r1 R'' ((0 : Fin 2) >> enc1 L3)
        have hev : (2 * e0 + 2) :: toEven E_rest = toEven ((e0 + 1) :: E_rest) := by
          simp only [toEven_cons, List.cons.injEq, and_true]; omega
        rw [hev] at s2
        have s12 := stepStar_stepPlus_stepPlus s1 s2
        have hlen' : R''.length ≤ n' := by simp only [List.length_cons] at hlen; omega
        exact closesStarValid_of_stepPlus s12
          ((ih_n (weightE ((e0 + 1) :: E_rest))).2 ((e0 + 1) :: E_rest)
            (List.cons_ne_nil _ _) (Nat.le_refl _) r1 R'' hlen')

private theorem close_DB1_one_valid (L3 : List ℕ) (d : ℕ) (R' : List ℕ) :
    ∃ cfg', ((cfg_DB1 (1 :: L3) (d :: R')) [target_tm]⊢⁺ cfg') ∧
      (ValidStack18 cfg' ∨ (step target_tm cfg').isNone) := by
  have s1 := step_entry_DB1_one L3 d R'
  have hP1 := (close_P1_valid_aux L3 R'.length (weightE [0])).2 [0]
    (List.cons_ne_nil _ _) (Nat.le_refl _) (d + 1) R' (Nat.le_refl _)
  exact closesValid_of_stepPlus_closesStarValid s1 hP1

private theorem close_DR1_valid (L R : List ℕ) :
    ∃ cfg', ((cfg_DR1 L R) [target_tm]⊢⁺ cfg') ∧
      (ValidStack18 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨_ | _ | d, R'⟩
  · rcases L with _ | ⟨_ | _ | a, L'⟩
    · refine ⟨cfg_FL1 [1] [], ?_, Or.inl (in_FL1_valid_left [] (List.cons_ne_nil _ _))⟩
      unfold cfg_DR1 cfg_FL1
      rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
      execute 2
    · refine ⟨cfg_DB1 L' [1], ?_, Or.inl (in_DB1_valid_right L' (List.cons_ne_nil _ _))⟩
      unfold cfg_DR1 cfg_DB1
      rw [enc1_nil, enc1_zero L', enc1_succ 0 [], enc1_zero_nil]
      execute 2
    · refine ⟨cfg_DB1 L' [0, 0, 0], ?_, Or.inl (in_DB1_valid_right L' (List.cons_ne_nil _ _))⟩
      unfold cfg_DR1 cfg_DB1
      rw [enc1_nil, enc1_succ 0 L', enc1_zero L',
        enc1_zero [0, 0], enc1_zero [0], enc1_zero_nil]
      execute 13
    · refine ⟨cfg_DR1 (a :: L') [2], ?_, Or.inl (in_DR1_valid_left [2] (List.cons_ne_nil _ _))⟩
      unfold cfg_DR1
      rw [enc1_nil, enc1_succ (a + 1) L', enc1_succ a L',
        enc1_succ 1 [], enc1_succ 0 [], enc1_zero_nil]
      execute 2
  · rcases R' with _ | ⟨d', R''⟩
    · refine ⟨cfg_FL1 (inc1 (inc1 L)) [0], ?_, Or.inl (in_FL1_valid_left [0] (inc1_ne_nil _))⟩
      unfold cfg_DR1 cfg_FL1
      rw [enc1_zero_nil, ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
      execute 5
    · refine ⟨cfg_DR1 (inc1 (inc1 L)) (d' :: R''), ?_,
        Or.inl (in_DR1_valid_left (d' :: R'') (inc1_ne_nil _))⟩
      unfold cfg_DR1
      rw [enc1_zero (d' :: R''), ← one_cons_enc1 (inc1 L), ← one_cons_enc1 L]
      execute 6
  · refine ⟨cfg_DB1 (0 :: L) R', ?_,
      Or.inl ⟨.DB, toPairs (0 :: L), toPairs R', by simp [evalStackCfg, cfg_DB1],
        Or.inl (toPairs_ne_nil (List.cons_ne_nil _ _))⟩⟩
    unfold cfg_DR1 cfg_DB1
    rw [enc1_succ 0 R', enc1_zero R', enc1_zero L]
    execute 2
  · refine
      ⟨cfg_DR1 (0 :: L) (d :: R'), ?_, Or.inl (in_DR1_valid_left (d :: R') (List.cons_ne_nil _ _))⟩
    unfold cfg_DR1
    rw [enc1_succ (d + 1) R', enc1_succ d R', enc1_zero L]
    execute 2

private theorem close_FL1_valid (L R : List ℕ) :
    ∃ cfg', ((cfg_FL1 L R) [target_tm]⊢⁺ cfg') ∧
      (ValidStack18 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · refine ⟨cfg_DR1 [1] R, ?_, Or.inl (in_DR1_valid_left R (List.cons_ne_nil _ _))⟩
    unfold cfg_FL1 cfg_DR1
    rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
    execute 3
  · rcases L' with _ | ⟨_ | a2, L''⟩
    · refine ⟨cfg_DB1 [] (0 :: R), ?_, Or.inl (in_DB1_valid_right [] (List.cons_ne_nil _ _))⟩
      unfold cfg_FL1 cfg_DB1
      rw [enc1_zero_nil, enc1_nil, enc1_zero R]
      execute 2
    · refine ⟨cfg_FL1 (inc1 (inc1 L'')) (inc1 (inc1 R)), ?_,
        Or.inl (in_FL1_valid_left (inc1 (inc1 R)) (inc1_ne_nil _))⟩
      unfold cfg_FL1
      rw [enc1_zero (0 :: L''), enc1_zero L'',
        ← one_cons_enc1 (inc1 L''), ← one_cons_enc1 L'',
        ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
      execute 8
    · refine
        ⟨cfg_DR1 (a2 :: L'') (1 :: R), ?_,
          Or.inl (in_DR1_valid_left (1 :: R) (List.cons_ne_nil _ _))⟩
      unfold cfg_FL1 cfg_DR1
      rw [enc1_zero ((a2 + 1) :: L''), enc1_succ a2 L'', enc1_succ 0 R, enc1_zero R]
      execute 2
  · rcases L' with _ | ⟨a2, L''⟩
    · refine ⟨cfg_DR1 [1] (0 :: R), ?_, Or.inl (in_DR1_valid_left (0 :: R) (List.cons_ne_nil _ _))⟩
      unfold cfg_FL1 cfg_DR1
      rw [enc1_succ 0 [], enc1_zero_nil, enc1_zero R]
      execute 5
    · refine ⟨⟨some A, ⟨1, (enc1 (a2 :: L'')).tail,
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> enc1 R⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_FL1
      rw [enc1_succ 0 (a2 :: L''), enc1_zero (a2 :: L'')]
      execute 3
  · refine
      ⟨cfg_FL1 (a :: L') (0 :: R), ?_, Or.inl (in_FL1_valid_left (0 :: R) (List.cons_ne_nil _ _))⟩
    unfold cfg_FL1
    rw [enc1_succ (a + 1) L', enc1_succ a L', enc1_zero R]
    execute 2

private theorem close_DB1_valid (L R : List ℕ) :
    ∃ cfg', ((cfg_DB1 L R) [target_tm]⊢⁺ cfg') ∧
      (ValidStack18 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨_ | _ | a, L'⟩
  · refine ⟨cfg_FL1 [1] R, ?_, Or.inl (in_FL1_valid_left R (List.cons_ne_nil _ _))⟩
    unfold cfg_DB1 cfg_FL1
    rw [enc1_nil, enc1_succ 0 [], enc1_zero_nil]
    execute 2
  · refine ⟨cfg_DB1 L' (inc1 (inc1 R)), ?_, Or.inl (in_DB1_valid_right L' (inc1_ne_nil _))⟩
    unfold cfg_DB1
    rw [enc1_zero L', ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 2
  · rcases R with _ | ⟨d, R'⟩
    · refine ⟨cfg_DB1 L' [0, 0, 0], ?_, Or.inl (in_DB1_valid_right L' (List.cons_ne_nil _ _))⟩
      unfold cfg_DB1
      rw [enc1_nil, enc1_succ 0 L', enc1_zero L',
        enc1_zero [0, 0], enc1_zero [0], enc1_zero_nil]
      execute 13
    · exact close_DB1_one_valid L' d R'
  · refine ⟨cfg_DR1 (a :: L') (inc1 (inc1 (inc1 R))), ?_,
      Or.inl (in_DR1_valid_right (a :: L') (inc1_ne_nil _))⟩
    unfold cfg_DB1 cfg_DR1
    rw [enc1_succ (a + 1) L', enc1_succ a L',
      ← one_cons_enc1 (inc1 (inc1 R)), ← one_cons_enc1 (inc1 R), ← one_cons_enc1 R]
    execute 2

private theorem stack_system_steps_to_validStack18 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (ValidStack18 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | DR =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_DR1_valid (L.map Prod.fst) (R.map Prod.fst)
  | FL =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_FL1_valid (L.map Prod.fst) (R.map Prod.fst)
  | DB =>
    simp only [evalStackCfg, encLeft_eq_enc1, encRight_eq_enc1]
    exact close_DB1_valid (L.map Prod.fst) (R.map Prod.fst)

private theorem validStack18_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack18 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (ValidStack18 cfg' ∨ (step target_tm cfg').isNone) :=
  stack_system_steps_to_validStack18 cfg (validStack18_subset cfg h)

-- ============================================================================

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
  refine Or.inr ⟨.DR, .DB, (1, 0), id, fun L => (0, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  rw [encLeft_eq_enc1, encRight_eq_enc1, encLeft_eq_enc1, encRight_eq_enc1]
  simp only [List.map_cons, enc1_succ 0, enc1_zero]
  execute 2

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

end BusyBeaver.M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC
