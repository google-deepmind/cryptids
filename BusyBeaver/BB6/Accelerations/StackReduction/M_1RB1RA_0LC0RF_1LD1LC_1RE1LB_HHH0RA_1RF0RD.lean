/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.RunWin
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`

Formal `HasStackReduction` proof for `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`,
a 6-mode asymmetric `(2, 1)`-separator pair-stack (`dSym = 1, sSym = 0`) using the shared
bounded run-window evaluator in `BusyBeaver.RunWin`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

open BusyBeaver.RunWin

-- Transported from the E1 sibling `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` :
-- state map sibling→anchor {'A': 'D', 'B': 'E', 'C': 'A', 'D': 'B', 'E': 'C', 'F': 'F'}, mirror =
-- true.
-- Same closed pair-stack family; only the blank-tape entry step is new (1 steps).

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

@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private theorem listblank_append_left_assoc (l₁ l₂ : List Γ) (s : ListBlank Γ) :
    (l₁ ++ l₂) +> s = l₁ +> (l₂ +> s) := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, ListBlank.append, ih]

-- ============================================================================

-- ============================================================================

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encLeft R)

@[simp] private theorem encRight_nil : encRight [] = default := rfl

@[simp] private theorem encRight_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a,
      b) :: L) = (encRight L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl

@[simp] private theorem encLeft_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encLeft R) := rfl

private theorem encRight_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := by
  simp [encRight_cons, Nat.mod_one]

private theorem encRight_d0_s0 (L : List (ℕ × ℕ)) :
    encRight ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_d1_s0 (L : List (ℕ × ℕ)) :
    encRight ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_d2_s0 (L : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight L := rfl

private theorem encRight_d3_s0 (L : List (ℕ × ℕ)) :
    encRight ((3,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encRight L := rfl

private theorem encRight_d4_s0 (L : List (ℕ × ℕ)) :
    encRight ((4,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 :
        Fin 2) >> encRight L := rfl

private theorem encRight_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: L) = (1 : Fin 2) >> encRight ((a, b) :: L) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_left_assoc]
  rfl

private theorem encLeft_mod2 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a, b) :: R) = encLeft ((a, b % 2) :: R) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_d0_s0 (R : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_d0_s1 (R : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_d1_s0 (R : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft R := rfl

private theorem encLeft_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: R) = (1 : Fin 2) >> encLeft ((a, b) :: R) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_left_assoc]
  rfl


@[simp] private theorem encRight_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight L = encRight (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b L').symm

@[simp] private theorem encLeft_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft R = encLeft (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ d b R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encRight_nil, encLeft_nil, encRight_cons_one, encLeft_cons_one,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      multiStep_zero]
  try rfl))

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))


private def cfg_CR0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{C}}> (encRight L)

private def cfg_AR0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{A}}> (encRight L)

private def cfg_BR0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{B}}> (encRight L)

private def cfg_B00 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft R, encRight L⟩⟩

private def cfg_FR0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft R) {{F}}> (encRight L)

private def cfg_C10 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft R, [0] +> encRight L⟩⟩

private inductive StackMode
  | CR0
  | AR0
  | BR0
  | B00
  | FR0
  | C10
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CR0, L, R => cfg_CR0 R L
  | .AR0, L, R => cfg_AR0 R L
  | .BR0, L, R => cfg_BR0 R L
  | .B00, L, R => cfg_B00 R L
  | .FR0, L, R => cfg_FR0 R L
  | .C10, L, R => cfg_C10 R L

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================

-- Mode Closure Lemmas

-- ============================================================================

private theorem mode_CR0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CR0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_B00 [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.B00, [(0, 0), (0, 0)], [], rfl⟩⟩
      unfold cfg_CR0 cfg_B00
      rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
      exact symRun_blank_plus_of_eq target_tm ⟨some C, .mid [] 0 []⟩
        ⟨some B, .mid [1, 0, 1] 0 []⟩ 3 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
            ListBlank.tail_default, encLeft_nil, encRight_nil]; rfl) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) rfl
    · rcases a5 with _ | a8
      · rcases mod2_cases b6 with hb9_0 | hb9_1
        · refine ⟨cfg_B00 [(1, 0)] R7, ?_, Or.inl ⟨.B00, R7, [(1, 0)], rfl⟩⟩
          unfold cfg_CR0 cfg_B00
          rw [encLeft_mod2 0 b6 R7, hb9_0, encLeft_d0_s0 R7, encRight_d1_s0 []]
          exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 0] 0 []⟩
            ⟨some B, .mid [] 0 [1, 1]⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encRight_nil]) rfl
        · refine ⟨cfg_C10 [(1, 0)] R7, ?_, Or.inl ⟨.C10, R7, [(1, 0)], rfl⟩⟩
          unfold cfg_CR0 cfg_C10
          rw [encLeft_mod2 0 b6 R7, hb9_1, encLeft_d0_s1 R7, encRight_d1_s0 []]
          exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 0, 0] 0 []⟩
            ⟨some C, .mid [] 0 [0, 1, 1]⟩ 2 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encRight_nil]) rfl
      · rcases a8 with _ | a10
        · rcases mod2_cases b6 with hb11_0 | hb11_1
          · refine ⟨cfg_BR0 [(0, 0)] ((0, 0) :: (bumpHead R7)), ?_, Or.inl
              ⟨.BR0, (0, 0) :: (bumpHead R7), [(0, 0)], rfl⟩⟩
            unfold cfg_CR0 cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod2 0 b6 R7, hb11_0, encLeft_d0_s0 R7,
              encRight_d0_s0 [], encLeft_d0_s0 (bumpHead R7), ← encLeft_cons_one R7]
            exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 1, 0] 0 []⟩
              ⟨some B, .mid [1, 0, 1] 1 []⟩ 9 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encRight_nil]) rfl
          · refine ⟨cfg_BR0 [(0, 0)] ((0, 0) :: (0, 0) :: R7), ?_, Or.inl
              ⟨.BR0, (0, 0) :: (0, 0) :: R7, [(0, 0)], rfl⟩⟩
            unfold cfg_CR0 cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod2 0 b6 R7, hb11_1, encLeft_d0_s1 R7,
              encRight_d0_s0 [], encLeft_d0_s0 ((0, 0) :: R7), encLeft_d0_s0 R7]
            exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 1, 0, 0] 0 []⟩
              ⟨some B, .mid [1, 0, 1, 0] 1 []⟩ 9 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encRight_nil]) rfl
        · refine ⟨cfg_BR0 [(2, 0)] ((a10, b6) :: R7), ?_, Or.inl
            ⟨.BR0, (a10, b6) :: R7, [(2, 0)], rfl⟩⟩
          unfold cfg_CR0 cfg_BR0
          rw [encLeft_succ (a10 + 1) b6 R7, encLeft_succ a10 b6 R7, encRight_d2_s0 []]
          exact symRun_blankR_plus_of_eq (encLeft ((a10, b6) :: R7)) target_tm
            ⟨some C, .mid [1, 1] 0 []⟩ ⟨some B, .mid [] 1 [1, 1]⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encRight_nil]) rfl
  · rcases a1 with _ | a4
    · rcases R with _ | ⟨⟨a12, b13⟩, R14⟩
      · rcases L3 with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine ⟨cfg_B00 [] [(1, 0), (0, 0)], ?_, Or.inl ⟨.B00, [(1, 0), (0, 0)], [], rfl⟩⟩
          unfold cfg_CR0 cfg_B00
          rw [encRight_zero b2 [], encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
          exact symRun_blank_plus_of_eq target_tm ⟨some C, .mid [] 1 []⟩
            ⟨some B, .mid [1, 1, 0, 1] 0 []⟩ 5 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
                ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil,
                      encRight_nil]) rfl
        · rcases a17 with _ | a20
          · refine ⟨cfg_BR0 ((0, 0) :: L19) [(1, 0), (0, 0)], ?_, Or.inl
              ⟨.BR0, [(1, 0), (0, 0)], (0, 0) :: L19, rfl⟩⟩
            unfold cfg_CR0 cfg_BR0
            rw [encRight_zero b2 (((0), b18) :: L19), encRight_zero b18 L19, encRight_d0_s0 L19,
              encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
            exact symRun_blankL_plus_of_eq (encRight L19) target_tm ⟨some C, .mid [] 1 [0, 1, 0]⟩
              ⟨some B, .mid [1, 1, 0, 1] 1 [0]⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, encLeft_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encLeft_nil]) rfl
          · refine ⟨cfg_BR0 ((a20 + 1, b18) :: L19) [(1, 0), (0, 0)], ?_, Or.inl
              ⟨.BR0, [(1, 0), (0, 0)], (a20 + 1, b18) :: L19, rfl⟩⟩
            unfold cfg_CR0 cfg_BR0
            rw [encRight_zero b2 (((a20 + 1), b18) :: L19), encRight_succ a20 b18 L19,
              encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
            exact symRun_blankL_plus_of_eq (encRight ((a20, b18) :: L19)) target_tm
              ⟨some C, .mid [] 1 [0, 1]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 []⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, encLeft_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encLeft_nil]) rfl
      · rcases a12 with _ | a15
        · rcases mod2_cases b13 with hb16_0 | hb16_1
          · rcases R14 with _ | ⟨⟨a21, b22⟩, R23⟩
            · refine ⟨cfg_AR0 ((0, 0) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
                ⟨.AR0, [(0, 0), (0, 0)], (0, 0) :: L3, rfl⟩⟩
              unfold cfg_CR0 cfg_AR0
              rw [encRight_zero b2 L3, encLeft_mod2 0 b13 [], hb16_0, encLeft_d0_s0 [],
                encRight_d0_s0 L3, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight L3) target_tm ⟨some C, .mid [1] 1 [0]⟩
                ⟨some A, .mid [1, 0, 1] 1 [0]⟩ 5 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                            encLeft_nil]) rfl
            · rcases a21 with _ | a24
              · rcases mod2_cases b22 with hb25_0 | hb25_1
                · refine ⟨cfg_B00 ((3, 0) :: L3) R23, ?_, Or.inl ⟨.B00, R23, (3, 0) :: L3, rfl⟩⟩
                  unfold cfg_CR0 cfg_B00
                  rw [encRight_zero b2 L3, encLeft_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encLeft_d0_s0 (((0), b22) :: R23), encLeft_mod2 0 b22 R23, hb25_0,
                      encLeft_d0_s0 R23, encRight_d3_s0 L3]
                  exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                    ⟨some C, .mid [1, 0, 1, 0] 1 [0]⟩ ⟨some B, .mid [] 0 [1, 1, 1, 1, 0]⟩ 3 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
                · refine ⟨cfg_C10 ((3, 0) :: L3) R23, ?_, Or.inl ⟨.C10, R23, (3, 0) :: L3, rfl⟩⟩
                  unfold cfg_CR0 cfg_C10
                  rw [encRight_zero b2 L3, encLeft_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encLeft_d0_s0 (((0), b22) :: R23), encLeft_mod2 0 b22 R23, hb25_1,
                      encLeft_d0_s1 R23, encRight_d3_s0 L3]
                  exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                    ⟨some C, .mid [1, 0, 1, 0, 0] 1 [0]⟩
                      ⟨some C, .mid [] 0 [0, 1, 1, 1, 1, 0]⟩ 4 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil]) rfl
              · rcases a24 with _ | a26
                · rcases mod2_cases b22 with hb27_0 | hb27_1
                  · refine ⟨cfg_BR0 ((2, 0) :: L3) ((0, 0) :: (bumpHead R23)), ?_, Or.inl
                      ⟨.BR0, (0, 0) :: (bumpHead R23), (2, 0) :: L3, rfl⟩⟩
                    unfold cfg_CR0 cfg_BR0
                    rw [encRight_zero b2 L3, encLeft_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encLeft_d0_s0 ((((0) + 1), b22) :: R23), encLeft_succ 0 b22 R23,
                        encLeft_mod2 0 b22 R23, hb27_0, encLeft_d0_s0 R23, encRight_d2_s0 L3,
                          encLeft_d0_s0 (bumpHead R23), ← encLeft_cons_one R23]
                    exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0] 1 [0]⟩
                        ⟨some B, .mid [1, 0, 1] 1 [1, 1, 0]⟩ 11 (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) (by
                              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                                ListBlank.append_nil, eval_headRight_cons]) rfl
                  · refine ⟨cfg_BR0 ((2, 0) :: L3) ((0, 0) :: (0, 0) :: R23), ?_, Or.inl
                      ⟨.BR0, (0, 0) :: (0, 0) :: R23, (2, 0) :: L3, rfl⟩⟩
                    unfold cfg_CR0 cfg_BR0
                    rw [encRight_zero b2 L3, encLeft_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encLeft_d0_s0 ((((0) + 1), b22) :: R23), encLeft_succ 0 b22 R23,
                        encLeft_mod2 0 b22 R23, hb27_1, encLeft_d0_s1 R23, encRight_d2_s0 L3,
                          encLeft_d0_s0 ((0, 0) :: R23), encLeft_d0_s0 R23]
                    exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0, 0] 1 [0]⟩
                        ⟨some B, .mid [1, 0, 1, 0] 1 [1, 1, 0]⟩ 11 (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) (by
                              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                                ListBlank.append_nil, eval_headRight_cons]) rfl
                · refine ⟨cfg_BR0 ((4, 0) :: L3) ((a26, b22) :: R23), ?_, Or.inl
                    ⟨.BR0, (a26, b22) :: R23, (4, 0) :: L3, rfl⟩⟩
                  unfold cfg_CR0 cfg_BR0
                  rw [encRight_zero b2 L3, encLeft_mod2 0 b13 ((((a26 + 1) + 1), b22) :: R23),
                    hb16_0, encLeft_d0_s0 ((((a26 + 1) + 1), b22) :: R23),
                      encLeft_succ (a26 + 1) b22 R23, encLeft_succ a26 b22 R23, encRight_d4_s0 L3]
                  exact symRun_open_plus_of_eq (encLeft ((a26, b22) :: R23)) (encRight L3) target_tm
                    ⟨some C, .mid [1, 0, 1, 1] 1 [0]⟩ ⟨some B, .mid [] 1 [1, 1, 1, 1, 0]⟩ 3 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) rfl
          · refine ⟨cfg_AR0 ((0, 0) :: L3) ((0, 0) :: (bumpHead R14)), ?_, Or.inl
              ⟨.AR0, (0, 0) :: (bumpHead R14), (0, 0) :: L3, rfl⟩⟩
            unfold cfg_CR0 cfg_AR0
            rw [encRight_zero b2 L3, encLeft_mod2 0 b13 R14, hb16_1, encLeft_d0_s1 R14,
              encRight_d0_s0 L3, encLeft_d0_s0 (bumpHead R14), ← encLeft_cons_one R14]
            exact symRun_open_plus_of_eq (encLeft R14) (encRight L3) target_tm
              ⟨some C, .mid [1, 0, 0] 1 [0]⟩ ⟨some A, .mid [1, 0, 1] 1 [0]⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨cfg_CR0 ((1, 0) :: L3) ((a15, b13) :: R14), ?_, Or.inl
            ⟨.CR0, (a15, b13) :: R14, (1, 0) :: L3, rfl⟩⟩
          unfold cfg_CR0
          rw [encRight_zero b2 L3, encLeft_succ a15 b13 R14, encRight_d1_s0 L3]
          exact symRun_open_plus_of_eq (encLeft ((a15, b13) :: R14)) (encRight L3) target_tm
            ⟨some C, .mid [1] 1 [0]⟩ ⟨some C, .mid [] 1 [1, 0]⟩ 0 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · rcases R with _ | ⟨⟨a28, b29⟩, R30⟩
      · rcases a4 with _ | a33
        · refine ⟨cfg_AR0 ((0, 0) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
            ⟨.AR0, [(0, 0), (0, 0)], (0, 0) :: L3, rfl⟩⟩
          unfold cfg_CR0 cfg_AR0
          rw [encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 L3, encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          exact symRun_blankL_plus_of_eq (encRight L3) target_tm ⟨some C, .mid [] 1 [1, 0]⟩
            ⟨some A, .mid [1, 0, 1] 1 [0]⟩ 4 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons, encLeft_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) rfl
        · refine ⟨cfg_AR0 ((a33 + 1, b2) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
            ⟨.AR0, [(0, 0), (0, 0)], (a33 + 1, b2) :: L3, rfl⟩⟩
          unfold cfg_CR0 cfg_AR0
          rw [encRight_succ (a33 + 1) b2 L3, encRight_succ a33 b2 L3, encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          exact symRun_blankL_plus_of_eq (encRight ((a33, b2) :: L3)) target_tm
            ⟨some C, .mid [] 1 [1]⟩ ⟨some A, .mid [1, 0, 1] 1 []⟩ 4 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons, encLeft_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) rfl
      · rcases a28 with _ | a31
        · rcases mod2_cases b29 with hb32_0 | hb32_1
          · rcases R30 with _ | ⟨⟨a34, b35⟩, R36⟩
            · refine ⟨cfg_AR0 ((a4 + 1, b2) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
                ⟨.AR0, [(0, 0), (0, 0)], (a4 + 1, b2) :: L3, rfl⟩⟩
              unfold cfg_CR0 cfg_AR0
              rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 [], hb32_0, encLeft_d0_s0 [],
                encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight ((a4, b2) :: L3)) target_tm
                ⟨some C, .mid [1] 1 []⟩ ⟨some A, .mid [1, 0, 1] 1 []⟩ 5 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                            encLeft_nil]) rfl
            · rcases a34 with _ | a37
              · rcases mod2_cases b35 with hb38_0 | hb38_1
                · refine ⟨cfg_B00 ((a4 + 1 + 1 + 1 + 1, b2) :: L3) R36, ?_, Or.inl
                    ⟨.B00, R36, (a4 + 1 + 1 + 1 + 1, b2) :: L3, rfl⟩⟩
                  unfold cfg_CR0 cfg_B00
                  rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encLeft_d0_s0 (((0), b35) :: R36), encLeft_mod2 0 b35 R36, hb38_0,
                      encLeft_d0_s0 R36, encRight_succ (a4 + 1 + 1 + 1) b2 L3,
                        encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3]
                  exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                    ⟨some C, .mid [1, 0, 1, 0] 1 []⟩ ⟨some B, .mid [] 0 [1, 1, 1, 1]⟩ 3 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, encRight_succ]) rfl
                · refine ⟨cfg_C10 ((a4 + 1 + 1 + 1 + 1, b2) :: L3) R36, ?_, Or.inl
                    ⟨.C10, R36, (a4 + 1 + 1 + 1 + 1, b2) :: L3, rfl⟩⟩
                  unfold cfg_CR0 cfg_C10
                  rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encLeft_d0_s0 (((0), b35) :: R36), encLeft_mod2 0 b35 R36, hb38_1,
                      encLeft_d0_s1 R36, encRight_succ (a4 + 1 + 1 + 1) b2 L3,
                        encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3]
                  exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                    ⟨some C, .mid [1, 0, 1, 0, 0] 1 []⟩ ⟨some C, .mid [] 0 [0, 1, 1, 1, 1]⟩ 4 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, encRight_succ]) rfl
              · rcases a37 with _ | a39
                · rcases mod2_cases b35 with hb40_0 | hb40_1
                  · refine ⟨cfg_BR0 ((a4 + 1 + 1 + 1, b2) :: L3) ((0, 0) :: (bumpHead R36)),
                      ?_, Or.inl ⟨.BR0, (0, 0) :: (bumpHead R36), (a4 + 1 + 1 + 1, b2) :: L3, rfl⟩⟩
                    unfold cfg_CR0 cfg_BR0
                    rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encLeft_d0_s0 ((((0) + 1), b35) :: R36), encLeft_succ 0 b35 R36,
                        encLeft_mod2 0 b35 R36, hb40_0, encLeft_d0_s0 R36,
                          encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3,
                            encLeft_d0_s0 (bumpHead R36), ← encLeft_cons_one R36]
                    exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0] 1 []⟩ ⟨some B, .mid [1, 0, 1] 1 [1, 1]⟩ 11 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl
                  · refine ⟨cfg_BR0 ((a4 + 1 + 1 + 1, b2) :: L3) ((0, 0) :: (0, 0) :: R36),
                      ?_, Or.inl ⟨.BR0, (0, 0) :: (0, 0) :: R36, (a4 + 1 + 1 + 1, b2) :: L3, rfl⟩⟩
                    unfold cfg_CR0 cfg_BR0
                    rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encLeft_d0_s0 ((((0) + 1), b35) :: R36), encLeft_succ 0 b35 R36,
                        encLeft_mod2 0 b35 R36, hb40_1, encLeft_d0_s1 R36,
                          encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3,
                            encLeft_d0_s0 ((0, 0) :: R36), encLeft_d0_s0 R36]
                    exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0, 0] 1 []⟩
                        ⟨some B, .mid [1, 0, 1, 0] 1 [1, 1]⟩ 11 (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) (by
                              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                                ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl
                · refine ⟨cfg_BR0 ((a4 + 1 + 1 + 1 + 1 + 1, b2) :: L3) ((a39, b35) :: R36),
                    ?_, Or.inl ⟨.BR0, (a39, b35) :: R36, (a4 + 1 + 1 + 1 + 1 + 1, b2) :: L3, rfl⟩⟩
                  unfold cfg_CR0 cfg_BR0
                  rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 ((((a39 + 1) + 1), b35) :: R36),
                    hb32_0, encLeft_d0_s0 ((((a39 + 1) + 1), b35) :: R36),
                      encLeft_succ (a39 + 1) b35 R36, encLeft_succ a39 b35 R36,
                        encRight_succ (a4 + 1 + 1 + 1 + 1) b2 L3,
                          encRight_succ (a4 + 1 + 1 + 1) b2 L3, encRight_succ (a4 + 1 + 1) b2 L3,
                            encRight_succ (a4 + 1) b2 L3]
                  exact symRun_open_plus_of_eq (encLeft ((a39, b35) :: R36)) (encRight ((a4,
                    b2) :: L3)) target_tm ⟨some C, .mid [1, 0, 1, 1] 1 []⟩
                      ⟨some B, .mid [] 1 [1, 1, 1, 1]⟩ 3 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl
          · refine ⟨cfg_AR0 ((a4 + 1, b2) :: L3) ((0, 0) :: (bumpHead R30)), ?_, Or.inl
              ⟨.AR0, (0, 0) :: (bumpHead R30), (a4 + 1, b2) :: L3, rfl⟩⟩
            unfold cfg_CR0 cfg_AR0
            rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 R30, hb32_1, encLeft_d0_s1 R30,
              encLeft_d0_s0 (bumpHead R30), ← encLeft_cons_one R30]
            exact symRun_open_plus_of_eq (encLeft R30) (encRight ((a4, b2) :: L3)) target_tm
              ⟨some C, .mid [1, 0, 0] 1 []⟩ ⟨some A, .mid [1, 0, 1] 1 []⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨cfg_CR0 ((a4 + 1 + 1, b2) :: L3) ((a31, b29) :: R30), ?_, Or.inl
            ⟨.CR0, (a31, b29) :: R30, (a4 + 1 + 1, b2) :: L3, rfl⟩⟩
          unfold cfg_CR0
          rw [encRight_succ a4 b2 L3, encLeft_succ a31 b29 R30, encRight_succ (a4 + 1) b2 L3]
          exact symRun_open_plus_of_eq (encLeft ((a31, b29) :: R30)) (encRight ((a4,
            b2) :: L3)) target_tm ⟨some C, .mid [1] 1 []⟩ ⟨some C, .mid [] 1 [1]⟩ 0 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl

private theorem ar0_peel_step (L3 R : List (ℕ × ℕ)) (a9 b2 : ℕ) :
    ((cfg_AR0 ((a9 + 1 + 1, b2) :: L3) R) [target_tm]⊢⁺
     cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead R)) := by
  unfold cfg_AR0
  rw [encRight_succ (a9 + 1) b2 L3, encRight_succ a9 b2 L3, ← encLeft_cons_one R]
  exact symRun_open_plus_of_eq (encLeft R) (encRight ((a9, b2) :: L3)) target_tm
    ⟨some A, .mid [] 1 [1]⟩ ⟨some A, .mid [1] 1 []⟩ 0 (by
      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons]) (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headRight_cons]) rfl

private theorem ar0_peel_all (L3 R : List (ℕ × ℕ)) (a9 b2 k : ℕ) :
    ((cfg_AR0 ((a9 + 1 + k, b2) :: L3) R) [target_tm]⊢*
     cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_AR0 ((a9 + 1 + (k + 1), b2) :: L3) R) [target_tm]⊢⁺
                  cfg_AR0 ((a9 + 1 + k, b2) :: L3) (bumpHead R)) := by
      have h1 : a9 + 1 + (k + 1) = (a9 + k) + 1 + 1 := by omega
      have h2 : a9 + 1 + k = (a9 + k) + 1 := by omega
      rw [h1, h2]
      exact ar0_peel_step L3 R (a9 + k) b2
    have hrest := ih (bumpHead R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem ar0_peel_all_step (L3 R : List (ℕ × ℕ)) (a9 b2 k : ℕ) :
    ((cfg_AR0 ((a9 + 1 + (k + 1), b2) :: L3) R) [target_tm]⊢⁺
     cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead^[k] (bumpHead R))) := by
  have hstep : ((cfg_AR0 ((a9 + 1 + (k + 1), b2) :: L3) R) [target_tm]⊢⁺
                cfg_AR0 ((a9 + 1 + k, b2) :: L3) (bumpHead R)) := by
    have h1 : a9 + 1 + (k + 1) = (a9 + k) + 1 + 1 := by omega
    have h2 : a9 + 1 + k = (a9 + k) + 1 := by omega
    rw [h1, h2]
    exact ar0_peel_step L3 R (a9 + k) b2
  have hrest := ar0_peel_all L3 (bumpHead R) a9 b2 k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_AR0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_B00 [] (bumpHead R), ?_, Or.inl ⟨.B00, bumpHead R, [], rfl⟩⟩
    unfold cfg_AR0 cfg_B00
    rw [← encLeft_cons_one R]
    exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some A, .mid [] 0 []⟩
      ⟨some B, .mid [1] 0 []⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
          ListBlank.tail_default, encRight_nil]; rfl) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              encRight_nil]) rfl
  · rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a5, b6⟩, L7⟩
      · refine ⟨cfg_B00 [] (bumpHead (bumpHead R)), ?_, Or.inl
          ⟨.B00, bumpHead (bumpHead R), [], rfl⟩⟩
        unfold cfg_AR0 cfg_B00
        rw [encRight_zero b2 [], ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
        exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some A, .mid [] 1 []⟩
          ⟨some B, .mid [1, 1] 0 []⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
              ListBlank.cons_zero_default, encRight_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  encRight_nil]) rfl
      · rcases a5 with _ | a8
        · refine ⟨cfg_BR0 ((0, 0) :: L7) (bumpHead (bumpHead R)), ?_, Or.inl
            ⟨.BR0, bumpHead (bumpHead R), (0, 0) :: L7, rfl⟩⟩
          unfold cfg_AR0 cfg_BR0
          rw [encRight_zero b2 (((0), b6) :: L7), encRight_zero b6 L7, encRight_d0_s0 L7,
            ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
          exact symRun_open_plus_of_eq (encLeft R) (encRight L7) target_tm
            ⟨some A, .mid [] 1 [0, 1, 0]⟩ ⟨some B, .mid [1, 1] 1 [0]⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨cfg_BR0 ((a8 + 1, b6) :: L7) (bumpHead (bumpHead R)), ?_, Or.inl
            ⟨.BR0, bumpHead (bumpHead R), (a8 + 1, b6) :: L7, rfl⟩⟩
          unfold cfg_AR0 cfg_BR0
          rw [encRight_zero b2 (((a8 + 1), b6) :: L7), encRight_succ a8 b6 L7,
            ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
          exact symRun_open_plus_of_eq (encLeft R) (encRight ((a8, b6) :: L7)) target_tm
            ⟨some A, .mid [] 1 [0, 1]⟩ ⟨some B, .mid [1, 1] 1 []⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · rcases a4 with _ | a9
      · refine ⟨cfg_AR0 ((0, 0) :: L3) (bumpHead R), ?_, Or.inl
          ⟨.AR0, bumpHead R, (0, 0) :: L3, rfl⟩⟩
        unfold cfg_AR0
        rw [encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 L3, ← encLeft_cons_one R]
        exact symRun_open_plus_of_eq (encLeft R) (encRight L3) target_tm ⟨some A, .mid [] 1 [1, 0]⟩
          ⟨some A, .mid [1] 1 [0]⟩ 0 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) rfl
      · refine ⟨cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead R), ar0_peel_all_step L3 R a9 b2 0, Or.inl
          ⟨.AR0, bumpHead R, (a9 + 1, b2) :: L3, rfl⟩⟩

private theorem mode_BR0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_C10 [] [], ?_, Or.inl ⟨.C10, [], [], rfl⟩⟩
      unfold cfg_BR0 cfg_C10
      exact symRun_blank_plus_of_eq target_tm ⟨some B, .mid [] 0 []⟩ ⟨some C, .mid [] 0 []⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
          ListBlank.tail_default, encLeft_nil, encRight_nil]; rfl) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) rfl
    · rcases a5 with _ | a8
      · rcases mod2_cases b6 with hb9_0 | hb9_1
        · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
          · refine ⟨cfg_AR0 [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.AR0, [(0, 0), (0, 0)], [], rfl⟩⟩
            unfold cfg_BR0 cfg_AR0
            rw [encLeft_mod2 0 b6 [], hb9_0, encLeft_d0_s0 [], encLeft_d0_s0 [(0, 0)],
              encLeft_d0_s0 []]
            exact symRun_blank_plus_of_eq target_tm ⟨some B, .mid [1] 0 []⟩
              ⟨some A, .mid [1, 0, 1] 0 []⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, ListBlank.cons_zero_default,
                    encLeft_nil, encRight_nil]; rfl) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                          ListBlank.cons_zero_default, encLeft_nil, encRight_nil]; rfl) rfl
          · rcases a10 with _ | a13
            · rcases mod2_cases b11 with hb14_0 | hb14_1
              · refine ⟨cfg_B00 [(2, 0)] R12, ?_, Or.inl ⟨.B00, R12, [(2, 0)], rfl⟩⟩
                unfold cfg_BR0 cfg_B00
                rw [encLeft_mod2 0 b6 (((0), b11) :: R12), hb9_0, encLeft_d0_s0 (((0), b11) :: R12),
                  encLeft_mod2 0 b11 R12, hb14_0, encLeft_d0_s0 R12, encRight_d2_s0 []]
                exact symRun_blankR_plus_of_eq (encLeft R12) target_tm
                  ⟨some B, .mid [1, 0, 1, 0] 0 []⟩ ⟨some B, .mid [] 0 [1, 1, 1]⟩ 3 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                        encRight_nil]; rfl) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, ListBlank.cons_zero_default, encRight_nil]) rfl
              · refine ⟨cfg_C10 [(2, 0)] R12, ?_, Or.inl ⟨.C10, R12, [(2, 0)], rfl⟩⟩
                unfold cfg_BR0 cfg_C10
                rw [encLeft_mod2 0 b6 (((0), b11) :: R12), hb9_0, encLeft_d0_s0 (((0), b11) :: R12),
                  encLeft_mod2 0 b11 R12, hb14_1, encLeft_d0_s1 R12, encRight_d2_s0 []]
                exact symRun_blankR_plus_of_eq (encLeft R12) target_tm
                  ⟨some B, .mid [1, 0, 1, 0, 0] 0 []⟩ ⟨some C, .mid [] 0 [0, 1, 1, 1]⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                        encRight_nil]; rfl) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, ListBlank.cons_zero_default, encRight_nil]) rfl
            · rcases a13 with _ | a15
              · rcases mod2_cases b11 with hb16_0 | hb16_1
                · refine ⟨cfg_BR0 [(1, 0)] ((0, 0) :: (bumpHead R12)), ?_, Or.inl
                    ⟨.BR0, (0, 0) :: (bumpHead R12), [(1, 0)], rfl⟩⟩
                  unfold cfg_BR0
                  rw [encLeft_mod2 0 b6 ((((0) + 1), b11) :: R12), hb9_0,
                    encLeft_d0_s0 ((((0) + 1), b11) :: R12), encLeft_succ 0 b11 R12,
                      encLeft_mod2 0 b11 R12, hb16_0, encLeft_d0_s0 R12, encRight_d1_s0 [],
                        encLeft_d0_s0 (bumpHead R12), ← encLeft_cons_one R12]
                  exact symRun_blankR_plus_of_eq (encLeft R12) target_tm
                    ⟨some B, .mid [1, 0, 1, 1, 0] 0 []⟩ ⟨some B, .mid [1, 0, 1] 1 [1]⟩ 11 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                          encRight_nil]; rfl) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons,
                                ListBlank.cons_zero_default, encRight_nil]) rfl
                · refine ⟨cfg_BR0 [(1, 0)] ((0, 0) :: (0, 0) :: R12), ?_, Or.inl
                    ⟨.BR0, (0, 0) :: (0, 0) :: R12, [(1, 0)], rfl⟩⟩
                  unfold cfg_BR0
                  rw [encLeft_mod2 0 b6 ((((0) + 1), b11) :: R12), hb9_0,
                    encLeft_d0_s0 ((((0) + 1), b11) :: R12), encLeft_succ 0 b11 R12,
                      encLeft_mod2 0 b11 R12, hb16_1, encLeft_d0_s1 R12, encRight_d1_s0 [],
                        encLeft_d0_s0 ((0, 0) :: R12), encLeft_d0_s0 R12]
                  exact symRun_blankR_plus_of_eq (encLeft R12) target_tm
                    ⟨some B, .mid [1, 0, 1, 1, 0, 0] 0 []⟩ ⟨some B, .mid [1, 0, 1, 0] 1 [1]⟩ 11 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                          encRight_nil]; rfl) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons,
                                ListBlank.cons_zero_default, encRight_nil]) rfl
              · refine ⟨cfg_BR0 [(3, 0)] ((a15, b11) :: R12), ?_, Or.inl
                  ⟨.BR0, (a15, b11) :: R12, [(3, 0)], rfl⟩⟩
                unfold cfg_BR0
                rw [encLeft_mod2 0 b6 ((((a15 + 1) + 1), b11) :: R12), hb9_0,
                  encLeft_d0_s0 ((((a15 + 1) + 1), b11) :: R12), encLeft_succ (a15 + 1) b11 R12,
                    encLeft_succ a15 b11 R12, encRight_d3_s0 []]
                exact symRun_blankR_plus_of_eq (encLeft ((a15, b11) :: R12)) target_tm
                  ⟨some B, .mid [1, 0, 1, 1] 0 []⟩ ⟨some B, .mid [] 1 [1, 1, 1]⟩ 3 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                        encRight_nil]; rfl) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                              encRight_nil]) rfl
        · refine ⟨cfg_AR0 [] ((0, 0) :: (bumpHead R7)), ?_, Or.inl
            ⟨.AR0, (0, 0) :: (bumpHead R7), [], rfl⟩⟩
          unfold cfg_BR0 cfg_AR0
          rw [encLeft_mod2 0 b6 R7, hb9_1, encLeft_d0_s1 R7, encLeft_d0_s0 (bumpHead R7),
            ← encLeft_cons_one R7]
          exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some B, .mid [1, 0, 0] 0 []⟩
            ⟨some A, .mid [1, 0, 1] 0 []⟩ 5 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                      encRight_nil]; rfl) rfl
      · refine ⟨cfg_CR0 [(0, 0)] ((a8, b6) :: R7), ?_, Or.inl ⟨.CR0, (a8, b6) :: R7, [(0, 0)], rfl⟩⟩
        unfold cfg_BR0 cfg_CR0
        rw [encLeft_succ a8 b6 R7, encRight_d0_s0 []]
        exact symRun_blankR_plus_of_eq (encLeft ((a8, b6) :: R7)) target_tm ⟨some B, .mid [1] 0 []⟩
          ⟨some C, .mid [] 1 []⟩ 0 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
                  ListBlank.cons_zero_default, encRight_nil]) rfl
  · rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a17, b18⟩, L19⟩
      · refine ⟨cfg_FR0 [] ((0, 0) :: R), ?_, Or.inl ⟨.FR0, (0, 0) :: R, [], rfl⟩⟩
        unfold cfg_BR0 cfg_FR0
        rw [encRight_zero b2 [], encLeft_d0_s0 R]
        exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some B, .mid [] 1 []⟩
          ⟨some F, .mid [1, 0] 0 []⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
              ListBlank.cons_zero_default, encRight_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) rfl
      · rcases a17 with _ | a20
        · refine ⟨cfg_FR0 ((0, 0) :: L19) ((0, 0) :: R), ?_, Or.inl
            ⟨.FR0, (0, 0) :: R, (0, 0) :: L19, rfl⟩⟩
          unfold cfg_BR0 cfg_FR0
          rw [encRight_zero b2 (((0), b18) :: L19), encRight_zero b18 L19, encRight_d0_s0 L19,
            encLeft_d0_s0 R]
          exact symRun_open_plus_of_eq (encLeft R) (encRight L19) target_tm
            ⟨some B, .mid [] 1 [0, 1, 0]⟩ ⟨some F, .mid [1, 0] 1 [0]⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨cfg_FR0 ((a20 + 1, b18) :: L19) ((0, 0) :: R), ?_, Or.inl
            ⟨.FR0, (0, 0) :: R, (a20 + 1, b18) :: L19, rfl⟩⟩
          unfold cfg_BR0 cfg_FR0
          rw [encRight_zero b2 (((a20 + 1), b18) :: L19), encRight_succ a20 b18 L19,
            encLeft_d0_s0 R]
          exact symRun_open_plus_of_eq (encLeft R) (encRight ((a20, b18) :: L19)) target_tm
            ⟨some B, .mid [] 1 [0, 1]⟩ ⟨some F, .mid [1, 0] 1 []⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · rcases a4 with _ | a21
      · rcases L3 with _ | ⟨⟨a22, b23⟩, L24⟩
        · refine ⟨⟨some E,
            ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R, default⟩⟩, ?_, Or.inr rfl⟩
          unfold cfg_BR0
          rw [encRight_succ 0 b2 [], encRight_zero b2 []]
          exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some B, .mid [] 1 [1]⟩
            ⟨some E, .mid [1, 0, 0] 0 []⟩ 2 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons, ListBlank.cons_zero_default, encRight_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
        · rcases a22 with _ | a25
          · rcases L24 with _ | ⟨⟨a26, b27⟩, L28⟩
            · refine ⟨cfg_B00 [] ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                ⟨.B00, (0, 0) :: (0, 1) :: R, [], rfl⟩⟩
              unfold cfg_BR0 cfg_B00
              rw [encRight_succ 0 b2 (((0), b23) :: []), encRight_zero b2 (((0), b23) :: []),
                encRight_zero b23 [], encLeft_d0_s0 ((0, 1) :: R), encLeft_d0_s1 R]
              exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some B, .mid [] 1 [1, 0, 1]⟩
                ⟨some B, .mid [1, 0, 1, 0, 0] 0 []⟩ 4 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encRight_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, encRight_nil]) rfl
            · rcases a26 with _ | a29
              · refine ⟨cfg_BR0 ((0, 0) :: L28) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.BR0, (0, 0) :: (0, 1) :: R, (0, 0) :: L28, rfl⟩⟩
                unfold cfg_BR0
                rw [encRight_succ 0 b2 (((0), b23) :: (((0), b27) :: L28)),
                  encRight_zero b2 (((0), b23) :: (((0), b27) :: L28)),
                    encRight_zero b23 (((0), b27) :: L28), encRight_zero b27 L28,
                      encRight_d0_s0 L28, encLeft_d0_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                exact symRun_open_plus_of_eq (encLeft R) (encRight L28) target_tm
                  ⟨some B, .mid [] 1 [1, 0, 1, 0, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 0] 1 [0]⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
              · refine ⟨cfg_BR0 ((a29 + 1, b27) :: L28) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.BR0, (0, 0) :: (0, 1) :: R, (a29 + 1, b27) :: L28, rfl⟩⟩
                unfold cfg_BR0
                rw [encRight_succ 0 b2 (((0), b23) :: (((a29 + 1), b27) :: L28)),
                  encRight_zero b2 (((0), b23) :: (((a29 + 1), b27) :: L28)),
                    encRight_zero b23 (((a29 + 1), b27) :: L28), encRight_succ a29 b27 L28,
                      encLeft_d0_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                exact symRun_open_plus_of_eq (encLeft R) (encRight ((a29, b27) :: L28)) target_tm
                  ⟨some B, .mid [] 1 [1, 0, 1, 0, 1]⟩ ⟨some B, .mid [1, 0, 1, 0, 0] 1 []⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
          · rcases a25 with _ | a30
            · rcases L24 with _ | ⟨⟨a31, b32⟩, L33⟩
              · refine ⟨cfg_B00 [] ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.B00, (1, 0) :: (0, 1) :: R, [], rfl⟩⟩
                unfold cfg_BR0 cfg_B00
                rw [encRight_succ 0 b2 ((((0) + 1), b23) :: []),
                  encRight_zero b2 ((((0) + 1), b23) :: []), encRight_succ 0 b23 [],
                    encRight_zero b23 [], encLeft_d1_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                exact symRun_blankR_plus_of_eq (encLeft R) target_tm
                  ⟨some B, .mid [] 1 [1, 0, 1, 1]⟩ ⟨some B, .mid [1, 1, 0, 1, 0, 0] 0 []⟩ 5 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encRight_nil]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, encRight_nil]) rfl
              · rcases a31 with _ | a34
                · refine ⟨cfg_BR0 ((0, 0) :: L33) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.BR0, (1, 0) :: (0, 1) :: R, (0, 0) :: L33, rfl⟩⟩
                  unfold cfg_BR0
                  rw [encRight_succ 0 b2 ((((0) + 1), b23) :: (((0), b32) :: L33)),
                    encRight_zero b2 ((((0) + 1), b23) :: (((0), b32) :: L33)),
                      encRight_succ 0 b23 (((0), b32) :: L33),
                        encRight_zero b23 (((0), b32) :: L33), encRight_zero b32 L33,
                          encRight_d0_s0 L33, encLeft_d1_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                  exact symRun_open_plus_of_eq (encLeft R) (encRight L33) target_tm
                    ⟨some B, .mid [] 1 [1, 0, 1, 1, 0, 1, 0]⟩
                      ⟨some B, .mid [1, 1, 0, 1, 0, 0] 1 [0]⟩ 5 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons]) rfl
                · refine ⟨cfg_BR0 ((a34 + 1, b32) :: L33) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.BR0, (1, 0) :: (0, 1) :: R, (a34 + 1, b32) :: L33, rfl⟩⟩
                  unfold cfg_BR0
                  rw [encRight_succ 0 b2 ((((0) + 1), b23) :: (((a34 + 1), b32) :: L33)),
                    encRight_zero b2 ((((0) + 1), b23) :: (((a34 + 1), b32) :: L33)),
                      encRight_succ 0 b23 (((a34 + 1), b32) :: L33),
                        encRight_zero b23 (((a34 + 1), b32) :: L33), encRight_succ a34 b32 L33,
                          encLeft_d1_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                  exact symRun_open_plus_of_eq (encLeft R) (encRight ((a34, b32) :: L33)) target_tm
                    ⟨some B, .mid [] 1 [1, 0, 1, 1, 0, 1]⟩
                      ⟨some B, .mid [1, 1, 0, 1, 0, 0] 1 []⟩ 5 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons]) rfl
            · rcases a30 with _ | a35
              · refine ⟨cfg_AR0 ((0, 0) :: L24) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.AR0, (0, 0) :: (0, 1) :: R, (0, 0) :: L24, rfl⟩⟩
                unfold cfg_BR0 cfg_AR0
                rw [encRight_succ 0 b2 (((((0) + 1) + 1), b23) :: L24),
                  encRight_zero b2 (((((0) + 1) + 1), b23) :: L24), encRight_succ ((0) + 1) b23 L24,
                    encRight_succ 0 b23 L24, encRight_zero b23 L24, encRight_d0_s0 L24,
                      encLeft_d0_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                exact symRun_open_plus_of_eq (encLeft R) (encRight L24) target_tm
                  ⟨some B, .mid [] 1 [1, 0, 1, 1, 1, 0]⟩ ⟨some A, .mid [1, 0, 1, 0, 0] 1 [0]⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
              · refine ⟨cfg_AR0 ((a35 + 1, b23) :: L24) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.AR0, (0, 0) :: (0, 1) :: R, (a35 + 1, b23) :: L24, rfl⟩⟩
                unfold cfg_BR0 cfg_AR0
                rw [encRight_succ 0 b2 (((((a35 + 1) + 1) + 1), b23) :: L24),
                  encRight_zero b2 (((((a35 + 1) + 1) + 1), b23) :: L24),
                    encRight_succ ((a35 + 1) + 1) b23 L24, encRight_succ (a35 + 1) b23 L24,
                      encRight_succ a35 b23 L24, encLeft_d0_s0 ((0, 1) :: R), encLeft_d0_s1 R]
                exact symRun_open_plus_of_eq (encLeft R) (encRight ((a35, b23) :: L24)) target_tm
                  ⟨some B, .mid [] 1 [1, 0, 1, 1, 1]⟩ ⟨some A, .mid [1, 0, 1, 0, 0] 1 []⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
      · rcases a21 with _ | a36
        · refine ⟨cfg_C10 ((0, 0) :: L3) R, ?_, Or.inl ⟨.C10, R, (0, 0) :: L3, rfl⟩⟩
          unfold cfg_BR0 cfg_C10
          rw [encRight_succ ((0) + 1) b2 L3, encRight_succ 0 b2 L3, encRight_zero b2 L3,
            encRight_d0_s0 L3]
          exact symRun_open_plus_of_eq (encLeft R) (encRight L3) target_tm
            ⟨some B, .mid [] 1 [1, 1, 0]⟩ ⟨some C, .mid [] 0 [0, 1, 0]⟩ 3 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
        · refine ⟨cfg_C10 ((a36 + 1, b2) :: L3) R, ?_, Or.inl ⟨.C10, R, (a36 + 1, b2) :: L3, rfl⟩⟩
          unfold cfg_BR0 cfg_C10
          rw [encRight_succ ((a36 + 1) + 1) b2 L3, encRight_succ (a36 + 1) b2 L3,
            encRight_succ a36 b2 L3]
          exact symRun_open_plus_of_eq (encLeft R) (encRight ((a36, b2) :: L3)) target_tm
            ⟨some B, .mid [] 1 [1, 1]⟩ ⟨some C, .mid [] 0 [0, 1]⟩ 3 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl

private theorem mode_B00_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_B00 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_C10 L [], ?_, Or.inl ⟨.C10, [], L, rfl⟩⟩
    unfold cfg_B00 cfg_C10
    exact symRun_blankL_plus_of_eq (encRight L) target_tm ⟨some B, .mid [] 0 []⟩
      ⟨some C, .mid [] 0 [0]⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, encLeft_nil]) (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            encLeft_nil]) rfl
  · rcases a1 with _ | a4
    · rcases mod2_cases b2 with hb5_0 | hb5_1
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · rcases L with _ | ⟨⟨a11, b12⟩, L13⟩
          · refine ⟨cfg_B00 [] [(1, 0), (0, 0)], ?_, Or.inl ⟨.B00, [(1, 0), (0, 0)], [], rfl⟩⟩
            unfold cfg_B00
            rw [encLeft_mod2 0 b2 [], hb5_0, encLeft_d0_s0 [], encLeft_d1_s0 [(0, 0)],
              encLeft_d0_s0 []]
            exact symRun_blank_plus_of_eq target_tm ⟨some B, .mid [1] 0 []⟩
              ⟨some B, .mid [1, 1, 0, 1] 0 []⟩ 6 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil,
                        encRight_nil]) rfl
          · rcases a11 with _ | a14
            · refine ⟨cfg_BR0 ((0, 0) :: L13) [(1, 0), (0, 0)], ?_, Or.inl
                ⟨.BR0, [(1, 0), (0, 0)], (0, 0) :: L13, rfl⟩⟩
              unfold cfg_B00 cfg_BR0
              rw [encLeft_mod2 0 b2 [], hb5_0, encLeft_d0_s0 [], encRight_zero b12 L13,
                encRight_d0_s0 L13, encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight L13) target_tm ⟨some B, .mid [1] 0 [1, 0]⟩
                ⟨some B, .mid [1, 1, 0, 1] 1 [0]⟩ 6 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                          encLeft_nil]) rfl
            · refine ⟨cfg_BR0 ((a14 + 1, b12) :: L13) [(1, 0), (0, 0)], ?_, Or.inl
                ⟨.BR0, [(1, 0), (0, 0)], (a14 + 1, b12) :: L13, rfl⟩⟩
              unfold cfg_B00 cfg_BR0
              rw [encLeft_mod2 0 b2 [], hb5_0, encLeft_d0_s0 [], encRight_succ a14 b12 L13,
                encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight ((a14, b12) :: L13)) target_tm
                ⟨some B, .mid [1] 0 [1]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 []⟩ 6 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                          encLeft_nil]) rfl
        · rcases a6 with _ | a9
          · rcases mod2_cases b7 with hb10_0 | hb10_1
            · refine ⟨cfg_B00 ((2, 0) :: L) R8, ?_, Or.inl ⟨.B00, R8, (2, 0) :: L, rfl⟩⟩
              unfold cfg_B00
              rw [encLeft_mod2 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod2 0 b7 R8, hb10_0, encLeft_d0_s0 R8, encRight_d2_s0 L]
              exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                ⟨some B, .mid [1, 0, 1, 0] 0 []⟩ ⟨some B, .mid [] 0 [1, 1, 1, 0]⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil]) rfl
            · refine ⟨cfg_C10 ((2, 0) :: L) R8, ?_, Or.inl ⟨.C10, R8, (2, 0) :: L, rfl⟩⟩
              unfold cfg_B00 cfg_C10
              rw [encLeft_mod2 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod2 0 b7 R8, hb10_1, encLeft_d0_s1 R8, encRight_d2_s0 L]
              exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                ⟨some B, .mid [1, 0, 1, 0, 0] 0 []⟩ ⟨some C, .mid [] 0 [0, 1, 1, 1, 0]⟩ 4 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil]) rfl
          · rcases a9 with _ | a15
            · rcases mod2_cases b7 with hb16_0 | hb16_1
              · refine ⟨cfg_BR0 ((1, 0) :: L) ((0, 0) :: (bumpHead R8)), ?_, Or.inl
                  ⟨.BR0, (0, 0) :: (bumpHead R8), (1, 0) :: L, rfl⟩⟩
                unfold cfg_B00 cfg_BR0
                rw [encLeft_mod2 0 b2 ((((0) + 1), b7) :: R8),
                  hb5_0, encLeft_d0_s0 ((((0) + 1), b7) :: R8), encLeft_succ 0 b7 R8,
                    encLeft_mod2 0 b7 R8, hb16_0, encLeft_d0_s0 R8, encRight_d1_s0 L,
                      encLeft_d0_s0 (bumpHead R8), ← encLeft_cons_one R8]
                exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                  ⟨some B, .mid [1, 0, 1, 1, 0] 0 []⟩ ⟨some B, .mid [1, 0, 1] 1 [1, 0]⟩ 11 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
              · refine ⟨cfg_BR0 ((1, 0) :: L) ((0, 0) :: (0, 0) :: R8), ?_, Or.inl
                  ⟨.BR0, (0, 0) :: (0, 0) :: R8, (1, 0) :: L, rfl⟩⟩
                unfold cfg_B00 cfg_BR0
                rw [encLeft_mod2 0 b2 ((((0) + 1), b7) :: R8),
                  hb5_0, encLeft_d0_s0 ((((0) + 1), b7) :: R8), encLeft_succ 0 b7 R8,
                    encLeft_mod2 0 b7 R8, hb16_1, encLeft_d0_s1 R8, encRight_d1_s0 L,
                      encLeft_d0_s0 ((0, 0) :: R8), encLeft_d0_s0 R8]
                exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                  ⟨some B, .mid [1, 0, 1, 1, 0, 0] 0 []⟩ ⟨some B, .mid [1, 0, 1, 0] 1 [1, 0]⟩ 11 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
            · refine ⟨cfg_BR0 ((3, 0) :: L) ((a15, b7) :: R8), ?_, Or.inl
                ⟨.BR0, (a15, b7) :: R8, (3, 0) :: L, rfl⟩⟩
              unfold cfg_B00 cfg_BR0
              rw [encLeft_mod2 0 b2 ((((a15 + 1) + 1), b7) :: R8), hb5_0,
                encLeft_d0_s0 ((((a15 + 1) + 1), b7) :: R8), encLeft_succ (a15 + 1) b7 R8,
                  encLeft_succ a15 b7 R8, encRight_d3_s0 L]
              exact symRun_open_plus_of_eq (encLeft ((a15, b7) :: R8)) (encRight L) target_tm
                ⟨some B, .mid [1, 0, 1, 1] 0 []⟩ ⟨some B, .mid [] 1 [1, 1, 1, 0]⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) rfl
      · rcases L with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine ⟨cfg_B00 [] ((1, 0) :: (bumpHead R3)), ?_, Or.inl
            ⟨.B00, (1, 0) :: (bumpHead R3), [], rfl⟩⟩
          unfold cfg_B00
          rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encLeft_d1_s0 (bumpHead R3),
            ← encLeft_cons_one R3]
          exact symRun_blankR_plus_of_eq (encLeft R3) target_tm ⟨some B, .mid [1, 0, 0] 0 []⟩
            ⟨some B, .mid [1, 1, 0, 1] 0 []⟩ 6 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                encRight_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, encRight_nil]) rfl
        · rcases a17 with _ | a20
          · refine ⟨cfg_BR0 ((0, 0) :: L19) ((1, 0) :: (bumpHead R3)), ?_, Or.inl
              ⟨.BR0, (1, 0) :: (bumpHead R3), (0, 0) :: L19, rfl⟩⟩
            unfold cfg_B00 cfg_BR0
            rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_zero b18 L19,
              encRight_d0_s0 L19, encLeft_d1_s0 (bumpHead R3), ← encLeft_cons_one R3]
            exact symRun_open_plus_of_eq (encLeft R3) (encRight L19) target_tm
              ⟨some B, .mid [1, 0, 0] 0 [1, 0]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 [0]⟩ 6 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
          · refine ⟨cfg_BR0 ((a20 + 1, b18) :: L19) ((1, 0) :: (bumpHead R3)), ?_, Or.inl
              ⟨.BR0, (1, 0) :: (bumpHead R3), (a20 + 1, b18) :: L19, rfl⟩⟩
            unfold cfg_B00 cfg_BR0
            rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_succ a20 b18 L19,
              encLeft_d1_s0 (bumpHead R3), ← encLeft_cons_one R3]
            exact symRun_open_plus_of_eq (encLeft R3) (encRight ((a20, b18) :: L19)) target_tm
              ⟨some B, .mid [1, 0, 0] 0 [1]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 []⟩ 6 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
    · refine ⟨cfg_CR0 ((0, 0) :: L) ((a4, b2) :: R3), ?_, Or.inl
        ⟨.CR0, (a4, b2) :: R3, (0, 0) :: L, rfl⟩⟩
      unfold cfg_B00 cfg_CR0
      rw [encLeft_succ a4 b2 R3, encRight_d0_s0 L]
      exact symRun_open_plus_of_eq (encLeft ((a4, b2) :: R3)) (encRight L) target_tm
        ⟨some B, .mid [1] 0 []⟩ ⟨some C, .mid [] 1 [0]⟩ 0 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) rfl

private theorem mode_FR0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FR0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_FR0 [] (bumpHead R), ?_, Or.inl ⟨.FR0, bumpHead R, [], rfl⟩⟩
    unfold cfg_FR0
    rw [← encLeft_cons_one R]
    exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some F, .mid [] 0 []⟩
      ⟨some F, .mid [1] 0 []⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
          ListBlank.tail_default, encRight_nil]; rfl) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) rfl
  · rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a5, b6⟩, L7⟩
      · refine ⟨⟨some E, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> encLeft R, default⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_FR0
        rw [encRight_zero b2 []]
        exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some F, .mid [] 1 []⟩
          ⟨some E, .mid [1, 0] 0 []⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
              ListBlank.cons_zero_default, encRight_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
      · rcases a5 with _ | a8
        · rcases L7 with _ | ⟨⟨a9, b10⟩, L11⟩
          · refine ⟨cfg_B00 [] ((0, 0) :: (0, 0) :: R), ?_, Or.inl
              ⟨.B00, (0, 0) :: (0, 0) :: R, [], rfl⟩⟩
            unfold cfg_FR0 cfg_B00
            rw [encRight_zero b2 (((0), b6) :: []), encRight_zero b6 [],
              encLeft_d0_s0 ((0, 0) :: R), encLeft_d0_s0 R]
            exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some F, .mid [] 1 [0, 1]⟩
              ⟨some B, .mid [1, 0, 1, 0] 0 []⟩ 3 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, ListBlank.cons_zero_default, encRight_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, encRight_nil]) rfl
          · rcases a9 with _ | a12
            · refine ⟨cfg_BR0 ((0, 0) :: L11) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.BR0, (0, 0) :: (0, 0) :: R, (0, 0) :: L11, rfl⟩⟩
              unfold cfg_FR0 cfg_BR0
              rw [encRight_zero b2 (((0), b6) :: (((0), b10) :: L11)),
                encRight_zero b6 (((0), b10) :: L11), encRight_zero b10 L11, encRight_d0_s0 L11,
                  encLeft_d0_s0 ((0, 0) :: R), encLeft_d0_s0 R]
              exact symRun_open_plus_of_eq (encLeft R) (encRight L11) target_tm
                ⟨some F, .mid [] 1 [0, 1, 0, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0] 1 [0]⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) rfl
            · refine ⟨cfg_BR0 ((a12 + 1, b10) :: L11) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.BR0, (0, 0) :: (0, 0) :: R, (a12 + 1, b10) :: L11, rfl⟩⟩
              unfold cfg_FR0 cfg_BR0
              rw [encRight_zero b2 (((0), b6) :: (((a12 + 1), b10) :: L11)),
                encRight_zero b6 (((a12 + 1), b10) :: L11), encRight_succ a12 b10 L11,
                  encLeft_d0_s0 ((0, 0) :: R), encLeft_d0_s0 R]
              exact symRun_open_plus_of_eq (encLeft R) (encRight ((a12, b10) :: L11)) target_tm
                ⟨some F, .mid [] 1 [0, 1, 0, 1]⟩ ⟨some B, .mid [1, 0, 1, 0] 1 []⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) rfl
        · rcases a8 with _ | a13
          · rcases L7 with _ | ⟨⟨a14, b15⟩, L16⟩
            · refine ⟨cfg_B00 [] ((1, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.B00, (1, 0) :: (0, 0) :: R, [], rfl⟩⟩
              unfold cfg_FR0 cfg_B00
              rw [encRight_zero b2 ((((0) + 1), b6) :: []), encRight_succ 0 b6 [],
                encRight_zero b6 [], encLeft_d1_s0 ((0, 0) :: R), encLeft_d0_s0 R]
              exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some F, .mid [] 1 [0, 1, 1]⟩
                ⟨some B, .mid [1, 1, 0, 1, 0] 0 []⟩ 4 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encRight_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, encRight_nil]) rfl
            · rcases a14 with _ | a17
              · refine ⟨cfg_BR0 ((0, 0) :: L16) ((1, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.BR0, (1, 0) :: (0, 0) :: R, (0, 0) :: L16, rfl⟩⟩
                unfold cfg_FR0 cfg_BR0
                rw [encRight_zero b2 ((((0) + 1), b6) :: (((0), b15) :: L16)),
                  encRight_succ 0 b6 (((0), b15) :: L16), encRight_zero b6 (((0), b15) :: L16),
                    encRight_zero b15 L16, encRight_d0_s0 L16, encLeft_d1_s0 ((0, 0) :: R),
                      encLeft_d0_s0 R]
                exact symRun_open_plus_of_eq (encLeft R) (encRight L16) target_tm
                  ⟨some F, .mid [] 1 [0, 1, 1, 0, 1, 0]⟩ ⟨some B, .mid [1, 1, 0, 1, 0] 1 [0]⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
              · refine ⟨cfg_BR0 ((a17 + 1, b15) :: L16) ((1, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.BR0, (1, 0) :: (0, 0) :: R, (a17 + 1, b15) :: L16, rfl⟩⟩
                unfold cfg_FR0 cfg_BR0
                rw [encRight_zero b2 ((((0) + 1), b6) :: (((a17 + 1), b15) :: L16)),
                  encRight_succ 0 b6 (((a17 + 1), b15) :: L16),
                    encRight_zero b6 (((a17 + 1), b15) :: L16), encRight_succ a17 b15 L16,
                      encLeft_d1_s0 ((0, 0) :: R), encLeft_d0_s0 R]
                exact symRun_open_plus_of_eq (encLeft R) (encRight ((a17, b15) :: L16)) target_tm
                  ⟨some F, .mid [] 1 [0, 1, 1, 0, 1]⟩ ⟨some B, .mid [1, 1, 0, 1, 0] 1 []⟩ 4 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
          · rcases a13 with _ | a18
            · refine ⟨cfg_AR0 ((0, 0) :: L7) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.AR0, (0, 0) :: (0, 0) :: R, (0, 0) :: L7, rfl⟩⟩
              unfold cfg_FR0 cfg_AR0
              rw [encRight_zero b2 (((((0) + 1) + 1), b6) :: L7), encRight_succ ((0) + 1) b6 L7,
                encRight_succ 0 b6 L7, encRight_zero b6 L7, encRight_d0_s0 L7,
                  encLeft_d0_s0 ((0, 0) :: R), encLeft_d0_s0 R]
              exact symRun_open_plus_of_eq (encLeft R) (encRight L7) target_tm
                ⟨some F, .mid [] 1 [0, 1, 1, 1, 0]⟩ ⟨some A, .mid [1, 0, 1, 0] 1 [0]⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) rfl
            · refine ⟨cfg_AR0 ((a18 + 1, b6) :: L7) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.AR0, (0, 0) :: (0, 0) :: R, (a18 + 1, b6) :: L7, rfl⟩⟩
              unfold cfg_FR0 cfg_AR0
              rw [encRight_zero b2 (((((a18 + 1) + 1) + 1), b6) :: L7),
                encRight_succ ((a18 + 1) + 1) b6 L7, encRight_succ (a18 + 1) b6 L7,
                  encRight_succ a18 b6 L7, encLeft_d0_s0 ((0, 0) :: R), encLeft_d0_s0 R]
              exact symRun_open_plus_of_eq (encLeft R) (encRight ((a18, b6) :: L7)) target_tm
                ⟨some F, .mid [] 1 [0, 1, 1, 1]⟩ ⟨some A, .mid [1, 0, 1, 0] 1 []⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) rfl
    · rcases a4 with _ | a19
      · refine ⟨cfg_B00 ((0, 0) :: L3) R, ?_, Or.inl ⟨.B00, R, (0, 0) :: L3, rfl⟩⟩
        unfold cfg_FR0 cfg_B00
        rw [encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 L3]
        exact symRun_open_plus_of_eq (encLeft R) (encRight L3) target_tm ⟨some F, .mid [] 1 [1, 0]⟩
          ⟨some B, .mid [] 0 [1, 0]⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
      · refine ⟨cfg_B00 ((a19 + 1, b2) :: L3) R, ?_, Or.inl ⟨.B00, R, (a19 + 1, b2) :: L3, rfl⟩⟩
        unfold cfg_FR0 cfg_B00
        rw [encRight_succ (a19 + 1) b2 L3, encRight_succ a19 b2 L3]
        exact symRun_open_plus_of_eq (encLeft R) (encRight ((a19, b2) :: L3)) target_tm
          ⟨some F, .mid [] 1 [1]⟩ ⟨some B, .mid [] 0 [1]⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl

private theorem mode_C10_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C10 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a6, b7⟩, L8⟩
    · refine ⟨cfg_B00 [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.B00, [(0, 0), (0, 0)], [], rfl⟩⟩
      unfold cfg_C10 cfg_B00
      rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
      exact symRun_blank_plus_of_eq target_tm ⟨some C, .mid [] 0 []⟩
        ⟨some B, .mid [1, 0, 1] 0 []⟩ 3 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) rfl
    · rcases a6 with _ | a9
      · refine ⟨cfg_BR0 ((0, 0) :: L8) [(0, 0), (0, 0)], ?_, Or.inl
          ⟨.BR0, [(0, 0), (0, 0)], (0, 0) :: L8, rfl⟩⟩
        unfold cfg_C10 cfg_BR0
        rw [encRight_zero b7 L8, encRight_d0_s0 L8, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
        exact symRun_blankL_plus_of_eq (encRight L8) target_tm ⟨some C, .mid [] 0 [0, 1, 0]⟩
          ⟨some B, .mid [1, 0, 1] 1 [0]⟩ 3 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              encLeft_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, ListBlank.cons_zero_default, encLeft_nil]) rfl
      · refine ⟨cfg_BR0 ((a9 + 1, b7) :: L8) [(0, 0), (0, 0)], ?_, Or.inl
          ⟨.BR0, [(0, 0), (0, 0)], (a9 + 1, b7) :: L8, rfl⟩⟩
        unfold cfg_C10 cfg_BR0
        rw [encRight_succ a9 b7 L8, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
        exact symRun_blankL_plus_of_eq (encRight ((a9, b7) :: L8)) target_tm
          ⟨some C, .mid [] 0 [0, 1]⟩ ⟨some B, .mid [1, 0, 1] 1 []⟩ 3 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              encLeft_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, ListBlank.cons_zero_default, encLeft_nil]) rfl
  · rcases a1 with _ | a4
    · rcases mod2_cases b2 with hb5_0 | hb5_1
      · refine ⟨cfg_B00 ((1, 0) :: L) R3, ?_, Or.inl ⟨.B00, R3, (1, 0) :: L, rfl⟩⟩
        unfold cfg_C10 cfg_B00
        rw [encLeft_mod2 0 b2 R3, hb5_0, encLeft_d0_s0 R3, encRight_d1_s0 L]
        exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm ⟨some C, .mid [1, 0] 0 [0]⟩
          ⟨some B, .mid [] 0 [1, 1, 0]⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
              ListBlank.append_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
      · refine ⟨cfg_C10 ((1, 0) :: L) R3, ?_, Or.inl ⟨.C10, R3, (1, 0) :: L, rfl⟩⟩
        unfold cfg_C10
        rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_d1_s0 L]
        exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm
          ⟨some C, .mid [1, 0, 0] 0 [0]⟩ ⟨some C, .mid [] 0 [0, 1, 1, 0]⟩ 2 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
              ListBlank.append_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
    · rcases a4 with _ | a10
      · rcases mod2_cases b2 with hb11_0 | hb11_1
        · refine ⟨cfg_BR0 ((0, 0) :: L) ((0, 0) :: (bumpHead R3)), ?_, Or.inl
            ⟨.BR0, (0, 0) :: (bumpHead R3), (0, 0) :: L, rfl⟩⟩
          unfold cfg_C10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod2 0 b2 R3, hb11_0, encLeft_d0_s0 R3,
            encRight_d0_s0 L, encLeft_d0_s0 (bumpHead R3), ← encLeft_cons_one R3]
          exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm
            ⟨some C, .mid [1, 1, 0] 0 [0]⟩ ⟨some B, .mid [1, 0, 1] 1 [0]⟩ 9 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨cfg_BR0 ((0, 0) :: L) ((0, 0) :: (0, 0) :: R3), ?_, Or.inl
            ⟨.BR0, (0, 0) :: (0, 0) :: R3, (0, 0) :: L, rfl⟩⟩
          unfold cfg_C10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod2 0 b2 R3, hb11_1, encLeft_d0_s1 R3,
            encRight_d0_s0 L, encLeft_d0_s0 ((0, 0) :: R3), encLeft_d0_s0 R3]
          exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm
            ⟨some C, .mid [1, 1, 0, 0] 0 [0]⟩ ⟨some B, .mid [1, 0, 1, 0] 1 [0]⟩ 9 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
      · refine ⟨cfg_BR0 ((2, 0) :: L) ((a10, b2) :: R3), ?_, Or.inl
          ⟨.BR0, (a10, b2) :: R3, (2, 0) :: L, rfl⟩⟩
        unfold cfg_C10 cfg_BR0
        rw [encLeft_succ (a10 + 1) b2 R3, encLeft_succ a10 b2 R3, encRight_d2_s0 L]
        exact symRun_open_plus_of_eq (encLeft ((a10, b2) :: R3)) (encRight L) target_tm
          ⟨some C, .mid [1, 1] 0 [0]⟩ ⟨some B, .mid [] 1 [1, 1, 0]⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
              ListBlank.append_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) rfl

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, R, L, rfl⟩
  cases m with
  | CR0 => exact mode_CR0_closed L R
  | AR0 => exact mode_AR0_closed L R
  | BR0 => exact mode_BR0_closed L R
  | B00 => exact mode_B00_closed L R
  | FR0 => exact mode_FR0_closed L R
  | C10 => exact mode_C10_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR0, [(0, 0), (0, 0)], [(3, 0)], ?_, by decide, ⟨(3, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR0
  rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 [], encRight_d3_s0 []]
  exact symRun_blank_plus_of_eq target_tm ⟨some A, .mid [] 0 []⟩
    ⟨some B, .mid [1, 0, 1] 1 [1, 1, 1]⟩ 17 (by
      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil]) (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headRight_cons, ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) rfl

private theorem audit_encRight_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encRight ((a, b) :: L)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encRight L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encRight_head a' b' L''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem audit_encLeft_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: R)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encLeft R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default,
    rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_d0_s0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' R''] at h1; contradiction
    · rw [hb1, encLeft_d0_s1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' R''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | CR0 => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AR0 => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BR0 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | B00 => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | FR0 => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | C10 => exact ⟨C, .id [], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 7B: Step-Closed Right-Separator Invariant, 4/6 Halt-Free Modes & Contractions
-- ============================================================================

private theorem stepPlus_trans' {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

/-- Every block on `encRight` in this reduction has canonical separator `b = 0` (`maxSepR = 1`). -/
private def AllRightSepZero : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, b) :: L => b = 0 ∧ AllRightSepZero L

/-- Step-closed invariant for this reduction (in `evalStackCfg m R L = cfg_m L R`, `L` is the
`encRight`
  stack). -/
private def Inv397 (_m : StackMode) (_R L : List (ℕ × ℕ)) : Prop :=
  AllRightSepZero L

private theorem init_reaches_inv397 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR0 [(0, 0)] []) ∧ Inv397 .BR0 [(0, 0)] [] := by
  refine ⟨?_, trivial⟩
  have hL : encLeft [(0, 0)] = (1 : Fin 2) >> (0 : Fin 2) >> default := rfl
  have hR : encRight [] = default := rfl
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_BR0
  rw [hL, hR]
  exact symRun_blank_plus_of_eq target_tm ⟨some A, .mid [] 0 []⟩ ⟨some B, .mid [1] 0 []⟩ 0 (by
    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil]) (by
      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        ListBlank.head_default, ListBlank.tail_default, ListBlank.cons_zero_default]; rfl) rfl

/-- Mode `AR0` is 100% halt-free and preserves `Inv397`. -/
private theorem mode_AR0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv397 .AR0 R L) :
    ∃ m' R' L', ((cfg_AR0 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨.B00, bumpHead R, [], ?_, trivial⟩
    dsimp only [evalStackCfg]
    unfold cfg_AR0 cfg_B00
    rw [← encLeft_cons_one R]
    exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some A, .mid [] 0 []⟩
      ⟨some B, .mid [1] 0 []⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
          ListBlank.tail_default, encRight_nil]; rfl) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              encRight_nil]) rfl
  · obtain ⟨hb2, hL3⟩ := hInv
    rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a5, b6⟩, L7⟩
      · refine ⟨.B00, bumpHead (bumpHead R), [], ?_, trivial⟩
        dsimp only [evalStackCfg]
        unfold cfg_AR0 cfg_B00
        rw [encRight_zero b2 [], ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
        exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some A, .mid [] 1 []⟩
          ⟨some B, .mid [1, 1] 0 []⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
              ListBlank.cons_zero_default, encRight_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  encRight_nil]) rfl
      · obtain ⟨hb6, hL7⟩ := hL3
        rcases a5 with _ | a8
        · refine ⟨.BR0, bumpHead (bumpHead R), (0, 0) :: L7, ?_, ⟨rfl, hL7⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_AR0 cfg_BR0
          rw [encRight_zero b2 (((0), b6) :: L7), encRight_zero b6 L7, encRight_d0_s0 L7,
            ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
          exact symRun_open_plus_of_eq (encLeft R) (encRight L7) target_tm
            ⟨some A, .mid [] 1 [0, 1, 0]⟩ ⟨some B, .mid [1, 1] 1 [0]⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨.BR0, bumpHead (bumpHead R), (a8 + 1, b6) :: L7, ?_, ⟨hb6, hL7⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_AR0 cfg_BR0
          rw [encRight_zero b2 (((a8 + 1), b6) :: L7), encRight_succ a8 b6 L7,
            ← encLeft_cons_one (bumpHead R), ← encLeft_cons_one R]
          exact symRun_open_plus_of_eq (encLeft R) (encRight ((a8, b6) :: L7)) target_tm
            ⟨some A, .mid [] 1 [0, 1]⟩ ⟨some B, .mid [1, 1] 1 []⟩ 1 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · rcases a4 with _ | a9
      · refine ⟨.AR0, bumpHead R, (0, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_AR0
        rw [encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 L3, ← encLeft_cons_one R]
        exact symRun_open_plus_of_eq (encLeft R) (encRight L3) target_tm ⟨some A, .mid [] 1 [1, 0]⟩
          ⟨some A, .mid [1] 1 [0]⟩ 0 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) rfl
      · refine ⟨.AR0, bumpHead R, (a9 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_AR0
        rw [encRight_succ (a9 + 1) b2 L3, encRight_succ a9 b2 L3, ← encLeft_cons_one R]
        exact symRun_open_plus_of_eq (encLeft R) (encRight ((a9, b2) :: L3)) target_tm
          ⟨some A, .mid [] 1 [1]⟩ ⟨some A, .mid [1] 1 []⟩ 0 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) rfl

/-- Mode `C10` is 100% halt-free and preserves `Inv397`. -/
private theorem mode_C10_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv397 .C10 R L) :
    ∃ m' R' L', ((cfg_C10 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a6, b7⟩, L8⟩
    · refine ⟨.B00, [(0, 0), (0, 0)], [], ?_, trivial⟩
      dsimp only [evalStackCfg]
      unfold cfg_C10 cfg_B00
      rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
      exact symRun_blank_plus_of_eq target_tm ⟨some C, .mid [] 0 []⟩
        ⟨some B, .mid [1, 0, 1] 0 []⟩ 3 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) rfl
    · obtain ⟨hb7, hL8⟩ := hInv
      rcases a6 with _ | a9
      · refine ⟨.BR0, [(0, 0), (0, 0)], (0, 0) :: L8, ?_, ⟨rfl, hL8⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C10 cfg_BR0
        rw [encRight_zero b7 L8, encRight_d0_s0 L8, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
        exact symRun_blankL_plus_of_eq (encRight L8) target_tm ⟨some C, .mid [] 0 [0, 1, 0]⟩
          ⟨some B, .mid [1, 0, 1] 1 [0]⟩ 3 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              encLeft_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, ListBlank.cons_zero_default, encLeft_nil]) rfl
      · refine ⟨.BR0, [(0, 0), (0, 0)], (a9 + 1, b7) :: L8, ?_, ⟨hb7, hL8⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C10 cfg_BR0
        rw [encRight_succ a9 b7 L8, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
        exact symRun_blankL_plus_of_eq (encRight ((a9, b7) :: L8)) target_tm
          ⟨some C, .mid [] 0 [0, 1]⟩ ⟨some B, .mid [1, 0, 1] 1 []⟩ 3 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              encLeft_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, ListBlank.cons_zero_default, encLeft_nil]) rfl
  · rcases a1 with _ | a4
    · rcases mod2_cases b2 with hb5_0 | hb5_1
      · refine ⟨.B00, R3, (1, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C10 cfg_B00
        rw [encLeft_mod2 0 b2 R3, hb5_0, encLeft_d0_s0 R3, encRight_d1_s0 L]
        exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm ⟨some C, .mid [1, 0] 0 [0]⟩
          ⟨some B, .mid [] 0 [1, 1, 0]⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
              ListBlank.append_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
      · refine ⟨.C10, R3, (1, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C10
        rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_d1_s0 L]
        exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm
          ⟨some C, .mid [1, 0, 0] 0 [0]⟩ ⟨some C, .mid [] 0 [0, 1, 1, 0]⟩ 2 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
              ListBlank.append_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
    · rcases a4 with _ | a10
      · rcases mod2_cases b2 with hb11_0 | hb11_1
        · refine ⟨.BR0, (0, 0) :: (bumpHead R3), (0, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_C10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod2 0 b2 R3, hb11_0, encLeft_d0_s0 R3,
            encRight_d0_s0 L, encLeft_d0_s0 (bumpHead R3), ← encLeft_cons_one R3]
          exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm
            ⟨some C, .mid [1, 1, 0] 0 [0]⟩ ⟨some B, .mid [1, 0, 1] 1 [0]⟩ 9 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨.BR0, (0, 0) :: (0, 0) :: R3, (0, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_C10 cfg_BR0
          rw [encLeft_succ 0 b2 R3, encLeft_mod2 0 b2 R3, hb11_1, encLeft_d0_s1 R3,
            encRight_d0_s0 L, encLeft_d0_s0 ((0, 0) :: R3), encLeft_d0_s0 R3]
          exact symRun_open_plus_of_eq (encLeft R3) (encRight L) target_tm
            ⟨some C, .mid [1, 1, 0, 0] 0 [0]⟩ ⟨some B, .mid [1, 0, 1, 0] 1 [0]⟩ 9 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
      · refine ⟨.BR0, (a10, b2) :: R3, (2, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_C10 cfg_BR0
        rw [encLeft_succ (a10 + 1) b2 R3, encLeft_succ a10 b2 R3, encRight_d2_s0 L]
        exact symRun_open_plus_of_eq (encLeft ((a10, b2) :: R3)) (encRight L) target_tm
          ⟨some C, .mid [1, 1] 0 [0]⟩ ⟨some B, .mid [] 1 [1, 1, 0]⟩ 1 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
              ListBlank.append_nil]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) rfl

/-- Mode `B00` is 100% halt-free and preserves `Inv397`. -/
private theorem mode_B00_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv397 .B00 R L) :
    ∃ m' R' L', ((cfg_B00 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨.C10, [], L, ?_, hInv⟩
    dsimp only [evalStackCfg]
    unfold cfg_B00 cfg_C10
    exact symRun_blankL_plus_of_eq (encRight L) target_tm ⟨some B, .mid [] 0 []⟩
      ⟨some C, .mid [] 0 [0]⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, encLeft_nil]) (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            encLeft_nil]) rfl
  · rcases a1 with _ | a4
    · rcases mod2_cases b2 with hb5_0 | hb5_1
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · rcases L with _ | ⟨⟨a11, b12⟩, L13⟩
          · refine ⟨.B00, [(1, 0), (0, 0)], [], ?_, trivial⟩
            dsimp only [evalStackCfg]
            unfold cfg_B00
            rw [encLeft_mod2 0 b2 [], hb5_0, encLeft_d0_s0 [], encLeft_d1_s0 [(0, 0)],
              encLeft_d0_s0 []]
            exact symRun_blank_plus_of_eq target_tm ⟨some B, .mid [1] 0 []⟩
              ⟨some B, .mid [1, 1, 0, 1] 0 []⟩ 6 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil,
                        encRight_nil]) rfl
          · obtain ⟨hb12, hL13⟩ := hInv
            rcases a11 with _ | a14
            · refine ⟨.BR0, [(1, 0), (0, 0)], (0, 0) :: L13, ?_, ⟨rfl, hL13⟩⟩
              dsimp only [evalStackCfg]
              unfold cfg_B00 cfg_BR0
              rw [encLeft_mod2 0 b2 [], hb5_0, encLeft_d0_s0 [], encRight_zero b12 L13,
                encRight_d0_s0 L13, encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight L13) target_tm ⟨some B, .mid [1] 0 [1, 0]⟩
                ⟨some B, .mid [1, 1, 0, 1] 1 [0]⟩ 6 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                          encLeft_nil]) rfl
            · refine ⟨.BR0, [(1, 0), (0, 0)], (a14 + 1, b12) :: L13, ?_, ⟨hb12, hL13⟩⟩
              dsimp only [evalStackCfg]
              unfold cfg_B00 cfg_BR0
              rw [encLeft_mod2 0 b2 [], hb5_0, encLeft_d0_s0 [], encRight_succ a14 b12 L13,
                encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight ((a14, b12) :: L13)) target_tm
                ⟨some B, .mid [1] 0 [1]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 []⟩ 6 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                          encLeft_nil]) rfl
        · rcases a6 with _ | a9
          · rcases mod2_cases b7 with hb10_0 | hb10_1
            · refine ⟨.B00, R8, (2, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
              dsimp only [evalStackCfg]
              unfold cfg_B00
              rw [encLeft_mod2 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod2 0 b7 R8, hb10_0, encLeft_d0_s0 R8, encRight_d2_s0 L]
              exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                ⟨some B, .mid [1, 0, 1, 0] 0 []⟩ ⟨some B, .mid [] 0 [1, 1, 1, 0]⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil]) rfl
            · refine ⟨.C10, R8, (2, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
              dsimp only [evalStackCfg]
              unfold cfg_B00 cfg_C10
              rw [encLeft_mod2 0 b2 (((0), b7) :: R8), hb5_0, encLeft_d0_s0 (((0), b7) :: R8),
                encLeft_mod2 0 b7 R8, hb10_1, encLeft_d0_s1 R8, encRight_d2_s0 L]
              exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                ⟨some B, .mid [1, 0, 1, 0, 0] 0 []⟩ ⟨some C, .mid [] 0 [0, 1, 1, 1, 0]⟩ 4 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil]) rfl
          · rcases a9 with _ | a15
            · rcases mod2_cases b7 with hb16_0 | hb16_1
              · refine ⟨.BR0, (0, 0) :: (bumpHead R8), (1, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
                dsimp only [evalStackCfg]
                unfold cfg_B00 cfg_BR0
                rw [encLeft_mod2 0 b2 ((((0) + 1), b7) :: R8),
                  hb5_0, encLeft_d0_s0 ((((0) + 1), b7) :: R8), encLeft_succ 0 b7 R8,
                    encLeft_mod2 0 b7 R8, hb16_0, encLeft_d0_s0 R8, encRight_d1_s0 L,
                      encLeft_d0_s0 (bumpHead R8), ← encLeft_cons_one R8]
                exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                  ⟨some B, .mid [1, 0, 1, 1, 0] 0 []⟩ ⟨some B, .mid [1, 0, 1] 1 [1, 0]⟩ 11 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
              · refine ⟨.BR0, (0, 0) :: (0, 0) :: R8, (1, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
                dsimp only [evalStackCfg]
                unfold cfg_B00 cfg_BR0
                rw [encLeft_mod2 0 b2 ((((0) + 1), b7) :: R8),
                  hb5_0, encLeft_d0_s0 ((((0) + 1), b7) :: R8), encLeft_succ 0 b7 R8,
                    encLeft_mod2 0 b7 R8, hb16_1, encLeft_d0_s1 R8, encRight_d1_s0 L,
                      encLeft_d0_s0 ((0, 0) :: R8), encLeft_d0_s0 R8]
                exact symRun_open_plus_of_eq (encLeft R8) (encRight L) target_tm
                  ⟨some B, .mid [1, 0, 1, 1, 0, 0] 0 []⟩ ⟨some B, .mid [1, 0, 1, 0] 1 [1, 0]⟩ 11 (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) rfl
            · refine ⟨.BR0, (a15, b7) :: R8, (3, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
              dsimp only [evalStackCfg]
              unfold cfg_B00 cfg_BR0
              rw [encLeft_mod2 0 b2 ((((a15 + 1) + 1), b7) :: R8), hb5_0,
                encLeft_d0_s0 ((((a15 + 1) + 1), b7) :: R8), encLeft_succ (a15 + 1) b7 R8,
                  encLeft_succ a15 b7 R8, encRight_d3_s0 L]
              exact symRun_open_plus_of_eq (encLeft ((a15, b7) :: R8)) (encRight L) target_tm
                ⟨some B, .mid [1, 0, 1, 1] 0 []⟩ ⟨some B, .mid [] 1 [1, 1, 1, 0]⟩ 3 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) rfl
      · rcases L with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine ⟨.B00, (1, 0) :: (bumpHead R3), [], ?_, trivial⟩
          dsimp only [evalStackCfg]
          unfold cfg_B00
          rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encLeft_d1_s0 (bumpHead R3),
            ← encLeft_cons_one R3]
          exact symRun_blankR_plus_of_eq (encLeft R3) target_tm ⟨some B, .mid [1, 0, 0] 0 []⟩
            ⟨some B, .mid [1, 1, 0, 1] 0 []⟩ 6 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                encRight_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, encRight_nil]) rfl
        · obtain ⟨hb18, hL19⟩ := hInv
          rcases a17 with _ | a20
          · refine ⟨.BR0, (1, 0) :: (bumpHead R3), (0, 0) :: L19, ?_, ⟨rfl, hL19⟩⟩
            dsimp only [evalStackCfg]
            unfold cfg_B00 cfg_BR0
            rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_zero b18 L19,
              encRight_d0_s0 L19, encLeft_d1_s0 (bumpHead R3), ← encLeft_cons_one R3]
            exact symRun_open_plus_of_eq (encLeft R3) (encRight L19) target_tm
              ⟨some B, .mid [1, 0, 0] 0 [1, 0]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 [0]⟩ 6 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
          · refine ⟨.BR0, (1, 0) :: (bumpHead R3), (a20 + 1, b18) :: L19, ?_, ⟨hb18, hL19⟩⟩
            dsimp only [evalStackCfg]
            unfold cfg_B00 cfg_BR0
            rw [encLeft_mod2 0 b2 R3, hb5_1, encLeft_d0_s1 R3, encRight_succ a20 b18 L19,
              encLeft_d1_s0 (bumpHead R3), ← encLeft_cons_one R3]
            exact symRun_open_plus_of_eq (encLeft R3) (encRight ((a20, b18) :: L19)) target_tm
              ⟨some B, .mid [1, 0, 0] 0 [1]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 []⟩ 6 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
    · refine ⟨.CR0, (a4, b2) :: R3, (0, 0) :: L, ?_, ⟨rfl, hInv⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_B00 cfg_CR0
      rw [encLeft_succ a4 b2 R3, encRight_d0_s0 L]
      exact symRun_open_plus_of_eq (encLeft ((a4, b2) :: R3)) (encRight L) target_tm
        ⟨some B, .mid [1] 0 []⟩ ⟨some C, .mid [] 1 [0]⟩ 0 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) rfl

/-- Single-step contraction in `AR0` for `a + 1 ≥ 1` (`b = 0`). -/
private theorem ar0_ge1_step (a : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AR0 ((a + 1, 0) :: L) R) [target_tm]⊢⁺ cfg_AR0 ((a, 0) :: L) (bumpHead R)) := by
  rcases a with _ | a'
  · unfold cfg_AR0
    rw [encRight_succ 0 0 L, encRight_zero 0 L, ← encLeft_cons_one R]
    exact symRun_open_plus_of_eq (encLeft R) (encRight L) target_tm ⟨some A, .mid [] 1 [1, 0]⟩
      ⟨some A, .mid [1] 1 [0]⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headRight_cons]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) rfl
  · unfold cfg_AR0
    rw [encRight_succ (a' + 1) 0 L, encRight_succ a' 0 L, ← encLeft_cons_one R]
    exact symRun_open_plus_of_eq (encLeft R) (encRight ((a', 0) :: L)) target_tm
      ⟨some A, .mid [] 1 [1]⟩ ⟨some A, .mid [1] 1 []⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headRight_cons]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) rfl

/-- 2-step contraction in `AR0` for `a + 2 ≥ 2` (`b = 0`). -/
private theorem ar0_two_steps (a : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AR0 ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AR0 ((a, 0) :: L) (bumpHead (bumpHead R))) :=
  stepPlus_trans' (ar0_ge1_step (a + 1) L R) (ar0_ge1_step a L (bumpHead R))

/-- 2-step contraction in `FR0` on empty `L = []`. -/
private theorem fr0_nil_two_steps (R : List (ℕ × ℕ)) :
    ((cfg_FR0 [] R) [target_tm]⊢⁺ cfg_FR0 [] (bumpHead (bumpHead R))) := by
  have h1 : ((cfg_FR0 [] R) [target_tm]⊢⁺ cfg_FR0 [] (bumpHead R)) := by
    unfold cfg_FR0; rw [← encLeft_cons_one R]; exact symRun_blankR_plus_of_eq (encLeft R) target_tm
      ⟨some F, .mid [] 0 []⟩ ⟨some F, .mid [1] 0 []⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
          ListBlank.tail_default, encRight_nil]; rfl) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) rfl
  have h2 : ((cfg_FR0 [] (bumpHead R)) [target_tm]⊢⁺ cfg_FR0 [] (bumpHead (bumpHead R))) := by
    unfold cfg_FR0; rw [← encLeft_cons_one (bumpHead R)];
      exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some F, .mid [1] 0 []⟩
        ⟨some F, .mid [1, 1] 0 []⟩ 0 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            ListBlank.head_default, ListBlank.tail_default, encRight_nil, ← encLeft_cons_one];
              rfl) (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                       ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default,
                         encRight_nil, ← encLeft_cons_one]; rfl) rfl
  exact stepPlus_trans' h1 h2

/-- 2-step contraction in `CR0` when both `L` and `R` have positive head digits. -/
private theorem cr0_succ_two_steps (a b d bR : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_CR0 ((a + 1, b) :: L) ((d + 2, bR) :: R)) [target_tm]⊢⁺ cfg_CR0 ((a + 1 + 1 + 1,
      b) :: L) ((d, bR) :: R)) := by
  have h1 : ((cfg_CR0 ((a + 1, b) :: L) ((d + 2, bR) :: R)) [target_tm]⊢⁺ cfg_CR0 ((a + 1 + 1,
    b) :: L) ((d + 1, bR) :: R)) := by
    unfold cfg_CR0
    rw [encRight_succ a b L, encLeft_succ (d + 1) bR R, encRight_succ (a + 1) b L]
    exact symRun_open_plus_of_eq (encLeft ((d + 1, bR) :: R)) (encRight ((a, b) :: L)) target_tm
      ⟨some C, .mid [1] 1 []⟩ ⟨some C, .mid [] 1 [1]⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headRight_cons]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons, encRight_succ]) rfl
  have h2 : ((cfg_CR0 ((a + 1 + 1, b) :: L) ((d + 1,
    bR) :: R)) [target_tm]⊢⁺ cfg_CR0 ((a + 1 + 1 + 1, b) :: L) ((d, bR) :: R)) := by
    unfold cfg_CR0
    rw [encRight_succ (a + 1) b L, encLeft_succ d bR R, encRight_succ (a + 1 + 1) b L]
    exact symRun_open_plus_of_eq (encLeft ((d, bR) :: R)) (encRight ((a + 1, b) :: L)) target_tm
      ⟨some C, .mid [1] 1 []⟩ ⟨some C, .mid [] 1 [1]⟩ 0 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headRight_cons]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons, encRight_succ]) rfl
  exact stepPlus_trans' h1 h2

/-- Mode `CR0` is 100% halt-free and preserves `Inv397`. -/
private theorem mode_CR0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv397 .CR0 R L) :
    ∃ m' R' L', ((cfg_CR0 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨.B00, [(0, 0), (0, 0)], [], ?_, trivial⟩
      dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_B00
      rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]; exact symRun_blank_plus_of_eq target_tm
        ⟨some C, .mid [] 0 []⟩ ⟨some B, .mid [1, 0, 1] 0 []⟩ 3 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
            ListBlank.tail_default, encLeft_nil, encRight_nil]; rfl) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) rfl
    · rcases a5 with _ | a8
      · rcases mod2_cases b6 with hb9_0 | hb9_1
        · refine ⟨.B00, R7, [(1, 0)], ?_, ⟨rfl, trivial⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_B00
          rw [encLeft_mod2 0 b6 R7, hb9_0, encLeft_d0_s0 R7, encRight_d1_s0 []];
            exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 0] 0 []⟩
              ⟨some B, .mid [] 0 [1, 1]⟩ 1 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.cons_zero_default, encRight_nil]) rfl
        · refine ⟨.C10, R7, [(1, 0)], ?_, ⟨rfl, trivial⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_C10
          rw [encLeft_mod2 0 b6 R7, hb9_1, encLeft_d0_s1 R7, encRight_d1_s0 []];
            exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 0, 0] 0 []⟩
              ⟨some C, .mid [] 0 [0, 1, 1]⟩ 2 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.cons_zero_default, encRight_nil]) rfl
      · rcases a8 with _ | a10
        · rcases mod2_cases b6 with hb11_0 | hb11_1
          · refine ⟨.BR0, (0, 0) :: (bumpHead R7), [(0, 0)], ?_, ⟨rfl, trivial⟩⟩
            dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod2 0 b6 R7, hb11_0, encLeft_d0_s0 R7,
              encRight_d0_s0 [], encLeft_d0_s0 (bumpHead R7), ← encLeft_cons_one R7]
            exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 1, 0] 0 []⟩
              ⟨some B, .mid [1, 0, 1] 1 []⟩ 9 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encRight_nil]) rfl
          · refine ⟨.BR0, (0, 0) :: (0, 0) :: R7, [(0, 0)], ?_, ⟨rfl, trivial⟩⟩
            dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
            rw [encLeft_succ 0 b6 R7, encLeft_mod2 0 b6 R7, hb11_1, encLeft_d0_s1 R7,
              encRight_d0_s0 [], encLeft_d0_s0 ((0, 0) :: R7), encLeft_d0_s0 R7]
            exact symRun_blankR_plus_of_eq (encLeft R7) target_tm ⟨some C, .mid [1, 1, 0, 0] 0 []⟩
              ⟨some B, .mid [1, 0, 1, 0] 1 []⟩ 9 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encRight_nil]) rfl
        · refine ⟨.BR0, (a10, b6) :: R7, [(2, 0)], ?_, ⟨rfl, trivial⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
          rw [encLeft_succ (a10 + 1) b6 R7, encLeft_succ a10 b6 R7, encRight_d2_s0 []];
            exact symRun_blankR_plus_of_eq (encLeft ((a10, b6) :: R7)) target_tm
              ⟨some C, .mid [1, 1] 0 []⟩ ⟨some B, .mid [] 1 [1, 1]⟩ 1 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encRight_nil]) rfl
  · obtain ⟨hb2, hL3⟩ := hInv
    rcases a1 with _ | a4
    · rcases R with _ | ⟨⟨a12, b13⟩, R14⟩
      · rcases L3 with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine ⟨.B00, [(1, 0), (0, 0)], [], ?_, trivial⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_B00
          rw [encRight_zero b2 [], encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []];
            exact symRun_blank_plus_of_eq target_tm ⟨some C, .mid [] 1 []⟩
              ⟨some B, .mid [1, 1, 0, 1] 0 []⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
                  ListBlank.cons_zero_default, encLeft_nil, encRight_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, ListBlank.cons_zero_default, encLeft_nil,
                        encRight_nil]) rfl
        · obtain ⟨hb18, hL19⟩ := hL3
          rcases a17 with _ | a20
          · refine ⟨.BR0, [(1, 0), (0, 0)], (0, 0) :: L19, ?_, ⟨rfl, hL19⟩⟩
            dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
            rw [encRight_zero b2 (((0), b18) :: L19), encRight_zero b18 L19, encRight_d0_s0 L19,
              encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
            exact symRun_blankL_plus_of_eq (encRight L19) target_tm ⟨some C, .mid [] 1 [0, 1, 0]⟩
              ⟨some B, .mid [1, 1, 0, 1] 1 [0]⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, encLeft_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encLeft_nil]) rfl
          · refine ⟨.BR0, [(1, 0), (0, 0)], (a20 + 1, b18) :: L19, ?_, ⟨hb18, hL19⟩⟩
            dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
            rw [encRight_zero b2 (((a20 + 1), b18) :: L19), encRight_succ a20 b18 L19,
              encLeft_d1_s0 [(0, 0)], encLeft_d0_s0 []]
            exact symRun_blankL_plus_of_eq (encRight ((a20, b18) :: L19)) target_tm
              ⟨some C, .mid [] 1 [0, 1]⟩ ⟨some B, .mid [1, 1, 0, 1] 1 []⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons, encLeft_nil]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                        encLeft_nil]) rfl
      · rcases a12 with _ | a15
        · rcases mod2_cases b13 with hb16_0 | hb16_1
          · rcases R14 with _ | ⟨⟨a21, b22⟩, R23⟩
            · refine ⟨.AR0, [(0, 0), (0, 0)], (0, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
              dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_AR0
              rw [encRight_zero b2 L3, encLeft_mod2 0 b13 [], hb16_0, encLeft_d0_s0 [],
                encRight_d0_s0 L3, encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight L3) target_tm ⟨some C, .mid [1] 1 [0]⟩
                ⟨some A, .mid [1, 0, 1] 1 [0]⟩ 5 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                            encLeft_nil]) rfl
            · rcases a21 with _ | a24
              · rcases mod2_cases b22 with hb25_0 | hb25_1
                · refine ⟨.B00, R23, (3, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
                  dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_B00
                  rw [encRight_zero b2 L3, encLeft_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encLeft_d0_s0 (((0), b22) :: R23), encLeft_mod2 0 b22 R23, hb25_0,
                      encLeft_d0_s0 R23, encRight_d3_s0 L3]
                  exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                    ⟨some C, .mid [1, 0, 1, 0] 1 [0]⟩ ⟨some B, .mid [] 0 [1, 1, 1, 1, 0]⟩ 3 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
                · refine ⟨.C10, R23, (3, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
                  dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_C10
                  rw [encRight_zero b2 L3, encLeft_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encLeft_d0_s0 (((0), b22) :: R23), encLeft_mod2 0 b22 R23, hb25_1,
                      encLeft_d0_s1 R23, encRight_d3_s0 L3]
                  exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                    ⟨some C, .mid [1, 0, 1, 0, 0] 1 [0]⟩
                      ⟨some C, .mid [] 0 [0, 1, 1, 1, 1, 0]⟩ 4 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil]) rfl
              · rcases a24 with _ | a26
                · rcases mod2_cases b22 with hb27_0 | hb27_1
                  · refine ⟨.BR0, (0, 0) :: (bumpHead R23), (2, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
                    dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
                    rw [encRight_zero b2 L3, encLeft_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encLeft_d0_s0 ((((0) + 1), b22) :: R23), encLeft_succ 0 b22 R23,
                        encLeft_mod2 0 b22 R23, hb27_0, encLeft_d0_s0 R23, encRight_d2_s0 L3,
                          encLeft_d0_s0 (bumpHead R23), ← encLeft_cons_one R23]
                    exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0] 1 [0]⟩
                        ⟨some B, .mid [1, 0, 1] 1 [1, 1, 0]⟩ 11 (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) (by
                              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                                ListBlank.append_nil, eval_headRight_cons]) rfl
                  · refine ⟨.BR0, (0, 0) :: (0, 0) :: R23, (2, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
                    dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
                    rw [encRight_zero b2 L3, encLeft_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encLeft_d0_s0 ((((0) + 1), b22) :: R23), encLeft_succ 0 b22 R23,
                        encLeft_mod2 0 b22 R23, hb27_1, encLeft_d0_s1 R23, encRight_d2_s0 L3,
                          encLeft_d0_s0 ((0, 0) :: R23), encLeft_d0_s0 R23]
                    exact symRun_open_plus_of_eq (encLeft R23) (encRight L3) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0, 0] 1 [0]⟩
                        ⟨some B, .mid [1, 0, 1, 0] 1 [1, 1, 0]⟩ 11 (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) (by
                              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                                ListBlank.append_nil, eval_headRight_cons]) rfl
                · refine ⟨.BR0, (a26, b22) :: R23, (4, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
                  dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
                  rw [encRight_zero b2 L3, encLeft_mod2 0 b13 ((((a26 + 1) + 1), b22) :: R23),
                    hb16_0, encLeft_d0_s0 ((((a26 + 1) + 1), b22) :: R23),
                      encLeft_succ (a26 + 1) b22 R23, encLeft_succ a26 b22 R23, encRight_d4_s0 L3]
                  exact symRun_open_plus_of_eq (encLeft ((a26, b22) :: R23)) (encRight L3) target_tm
                    ⟨some C, .mid [1, 0, 1, 1] 1 [0]⟩ ⟨some B, .mid [] 1 [1, 1, 1, 1, 0]⟩ 3 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) rfl
          · refine ⟨.AR0, (0, 0) :: (bumpHead R14), (0, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
            dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_AR0
            rw [encRight_zero b2 L3, encLeft_mod2 0 b13 R14, hb16_1, encLeft_d0_s1 R14,
              encRight_d0_s0 L3, encLeft_d0_s0 (bumpHead R14), ← encLeft_cons_one R14]
            exact symRun_open_plus_of_eq (encLeft R14) (encRight L3) target_tm
              ⟨some C, .mid [1, 0, 0] 1 [0]⟩ ⟨some A, .mid [1, 0, 1] 1 [0]⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨.CR0, (a15, b13) :: R14, (1, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0
          rw [encRight_zero b2 L3, encLeft_succ a15 b13 R14, encRight_d1_s0 L3];
            exact symRun_open_plus_of_eq (encLeft ((a15, b13) :: R14)) (encRight L3) target_tm
              ⟨some C, .mid [1] 1 [0]⟩ ⟨some C, .mid [] 1 [1, 0]⟩ 0 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
    · rcases R with _ | ⟨⟨a28, b29⟩, R30⟩
      · rcases a4 with _ | a33
        · refine ⟨.AR0, [(0, 0), (0, 0)], (0, 0) :: L3, ?_, ⟨rfl, hL3⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_AR0
          rw [encRight_succ 0 b2 L3, encRight_zero b2 L3, encRight_d0_s0 L3, encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          exact symRun_blankL_plus_of_eq (encRight L3) target_tm ⟨some C, .mid [] 1 [1, 0]⟩
            ⟨some A, .mid [1, 0, 1] 1 [0]⟩ 4 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons, encLeft_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) rfl
        · refine ⟨.AR0, [(0, 0), (0, 0)], (a33 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_AR0
          rw [encRight_succ (a33 + 1) b2 L3, encRight_succ a33 b2 L3, encLeft_d0_s0 [(0, 0)],
            encLeft_d0_s0 []]
          exact symRun_blankL_plus_of_eq (encRight ((a33, b2) :: L3)) target_tm
            ⟨some C, .mid [] 1 [1]⟩ ⟨some A, .mid [1, 0, 1] 1 []⟩ 4 (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons, encLeft_nil]) (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) rfl
      · rcases a28 with _ | a31
        · rcases mod2_cases b29 with hb32_0 | hb32_1
          · rcases R30 with _ | ⟨⟨a34, b35⟩, R36⟩
            · refine ⟨.AR0, [(0, 0), (0, 0)], (a4 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
              dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_AR0
              rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 [], hb32_0, encLeft_d0_s0 [],
                encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 []]
              exact symRun_blankL_plus_of_eq (encRight ((a4, b2) :: L3)) target_tm
                ⟨some C, .mid [1] 1 []⟩ ⟨some A, .mid [1, 0, 1] 1 []⟩ 5 (by
                  simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                      encLeft_nil]) (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons, ListBlank.cons_zero_default,
                            encLeft_nil]) rfl
            · rcases a34 with _ | a37
              · rcases mod2_cases b35 with hb38_0 | hb38_1
                · refine ⟨.B00, R36, (a4 + 1 + 1 + 1 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
                  dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_B00
                  rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encLeft_d0_s0 (((0), b35) :: R36), encLeft_mod2 0 b35 R36, hb38_0,
                      encLeft_d0_s0 R36, encRight_succ (a4 + 1 + 1 + 1) b2 L3,
                        encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3]
                  exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                    ⟨some C, .mid [1, 0, 1, 0] 1 []⟩ ⟨some B, .mid [] 0 [1, 1, 1, 1]⟩ 3 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, encRight_succ]) rfl
                · refine ⟨.C10, R36, (a4 + 1 + 1 + 1 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
                  dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_C10
                  rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encLeft_d0_s0 (((0), b35) :: R36), encLeft_mod2 0 b35 R36, hb38_1,
                      encLeft_d0_s1 R36, encRight_succ (a4 + 1 + 1 + 1) b2 L3,
                        encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3]
                  exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                    ⟨some C, .mid [1, 0, 1, 0, 0] 1 []⟩ ⟨some C, .mid [] 0 [0, 1, 1, 1, 1]⟩ 4 (by
                      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headRight_cons]) (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, encRight_succ]) rfl
              · rcases a37 with _ | a39
                · rcases mod2_cases b35 with hb40_0 | hb40_1
                  · refine ⟨.BR0, (0, 0) :: (bumpHead R36), (a4 + 1 + 1 + 1, b2) :: L3, ?_,
                      ⟨hb2, hL3⟩⟩
                    dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
                    rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encLeft_d0_s0 ((((0) + 1), b35) :: R36), encLeft_succ 0 b35 R36,
                        encLeft_mod2 0 b35 R36, hb40_0, encLeft_d0_s0 R36,
                          encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3,
                            encLeft_d0_s0 (bumpHead R36), ← encLeft_cons_one R36]
                    exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0] 1 []⟩ ⟨some B, .mid [1, 0, 1] 1 [1, 1]⟩ 11 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl
                  · refine ⟨.BR0, (0, 0) :: (0, 0) :: R36, (a4 + 1 + 1 + 1, b2) :: L3, ?_,
                      ⟨hb2, hL3⟩⟩
                    dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
                    rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encLeft_d0_s0 ((((0) + 1), b35) :: R36), encLeft_succ 0 b35 R36,
                        encLeft_mod2 0 b35 R36, hb40_1, encLeft_d0_s1 R36,
                          encRight_succ (a4 + 1 + 1) b2 L3, encRight_succ (a4 + 1) b2 L3,
                            encLeft_d0_s0 ((0, 0) :: R36), encLeft_d0_s0 R36]
                    exact symRun_open_plus_of_eq (encLeft R36) (encRight ((a4, b2) :: L3)) target_tm
                      ⟨some C, .mid [1, 0, 1, 1, 0, 0] 1 []⟩
                        ⟨some B, .mid [1, 0, 1, 0] 1 [1, 1]⟩ 11 (by
                          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil, eval_headRight_cons]) (by
                              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                                ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl
                · refine ⟨.BR0, (a39, b35) :: R36, (a4 + 1 + 1 + 1 + 1 + 1, b2) :: L3, ?_,
                    ⟨hb2, hL3⟩⟩
                  dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_BR0
                  rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 ((((a39 + 1) + 1), b35) :: R36),
                    hb32_0, encLeft_d0_s0 ((((a39 + 1) + 1), b35) :: R36),
                      encLeft_succ (a39 + 1) b35 R36, encLeft_succ a39 b35 R36,
                        encRight_succ (a4 + 1 + 1 + 1 + 1) b2 L3,
                          encRight_succ (a4 + 1 + 1 + 1) b2 L3, encRight_succ (a4 + 1 + 1) b2 L3,
                            encRight_succ (a4 + 1) b2 L3]
                  exact symRun_open_plus_of_eq (encLeft ((a39, b35) :: R36)) (encRight ((a4,
                    b2) :: L3)) target_tm ⟨some C, .mid [1, 0, 1, 1] 1 []⟩
                      ⟨some B, .mid [] 1 [1, 1, 1, 1]⟩ 3 (by
                        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headRight_cons]) (by
                            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                              ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl
          · refine ⟨.AR0, (0, 0) :: (bumpHead R30), (a4 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
            dsimp only [evalStackCfg]; unfold cfg_CR0 cfg_AR0
            rw [encRight_succ a4 b2 L3, encLeft_mod2 0 b29 R30, hb32_1, encLeft_d0_s1 R30,
              encLeft_d0_s0 (bumpHead R30), ← encLeft_cons_one R30]
            exact symRun_open_plus_of_eq (encLeft R30) (encRight ((a4, b2) :: L3)) target_tm
              ⟨some C, .mid [1, 0, 0] 1 []⟩ ⟨some A, .mid [1, 0, 1] 1 []⟩ 5 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
        · refine ⟨.CR0, (a31, b29) :: R30, (a4 + 1 + 1, b2) :: L3, ?_, ⟨hb2, hL3⟩⟩
          dsimp only [evalStackCfg]; unfold cfg_CR0
          rw [encRight_succ a4 b2 L3, encLeft_succ a31 b29 R30, encRight_succ (a4 + 1) b2 L3];
            exact symRun_open_plus_of_eq (encLeft ((a31, b29) :: R30)) (encRight ((a4,
              b2) :: L3)) target_tm ⟨some C, .mid [1] 1 []⟩ ⟨some C, .mid [] 1 [1]⟩ 0 (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                  eval_headRight_cons]) (by
                    simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons, encRight_succ]) rfl

/-- In Mode `FR0`, `L = (a + 1, b) :: L'` is non-halting,
transitioning to `B00 ((a, b') :: L') R`. -/
private theorem mode_FR0_nonhalting_of_succ (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ L', (cfg_FR0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_B00 L' R := by
  rcases a with _ | a19
  · refine ⟨(0, 0) :: L, ?_⟩
    unfold cfg_FR0 cfg_B00; rw [encRight_succ 0 b L, encRight_zero b L, encRight_d0_s0 L];
      exact symRun_open_plus_of_eq (encLeft R) (encRight L) target_tm ⟨some F, .mid [] 1 [1, 0]⟩
        ⟨some B, .mid [] 0 [1, 0]⟩ 1 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headRight_cons]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) rfl
  · refine ⟨(a19 + 1, b) :: L, ?_⟩
    unfold cfg_FR0 cfg_B00; rw [encRight_succ (a19 + 1) b L, encRight_succ a19 b L];
      exact symRun_open_plus_of_eq (encLeft R) (encRight ((a19, b) :: L)) target_tm
        ⟨some F, .mid [] 1 [1]⟩ ⟨some B, .mid [] 0 [1]⟩ 1 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headRight_cons]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) rfl

/-- In Mode `BR0`, `L = (0, b) :: L'` is non-halting, transitioning to `FR0`. -/
private theorem mode_BR0_nonhalting_of_zero (b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ L', (cfg_BR0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_FR0 L' ((0, 0) :: R) := by
  rcases L with _ | ⟨⟨_ | a20, b18⟩, L19⟩
  · refine ⟨[], ?_⟩
    unfold cfg_BR0 cfg_FR0; rw [encRight_zero b [], encLeft_d0_s0 R];
      exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some B, .mid [] 1 []⟩
        ⟨some F, .mid [1, 0] 0 []⟩ 1 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
            ListBlank.cons_zero_default, encRight_nil]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                ListBlank.head_default, ListBlank.tail_default, encRight_nil]; rfl) rfl
  · refine ⟨(0, 0) :: L19, ?_⟩
    unfold cfg_BR0 cfg_FR0
    rw [encRight_zero b (((0), b18) :: L19), encRight_zero b18 L19, encRight_d0_s0 L19,
      encLeft_d0_s0 R]; exact symRun_open_plus_of_eq (encLeft R) (encRight L19) target_tm
        ⟨some B, .mid [] 1 [0, 1, 0]⟩ ⟨some F, .mid [1, 0] 1 [0]⟩ 1 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headRight_cons]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) rfl
  · refine ⟨(a20 + 1, b18) :: L19, ?_⟩
    unfold cfg_BR0 cfg_FR0
    rw [encRight_zero b (((a20 + 1), b18) :: L19), encRight_succ a20 b18 L19, encLeft_d0_s0 R];
      exact symRun_open_plus_of_eq (encLeft R) (encRight ((a20, b18) :: L19)) target_tm
        ⟨some B, .mid [] 1 [0, 1]⟩ ⟨some F, .mid [1, 0] 1 []⟩ 1 (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headRight_cons]) (by
              simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons]) rfl

/-- In Mode `BR0`, `L = (a + 2, b) :: L'` is non-halting, transitioning to `C10`. -/
private theorem mode_BR0_nonhalting_of_add_two (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ L', (cfg_BR0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_C10 L' R := by
  rcases a with _ | a36
  · refine ⟨(0, 0) :: L, ?_⟩
    unfold cfg_BR0 cfg_C10;
      rw [encRight_succ ((0) + 1) b L, encRight_succ 0 b L, encRight_zero b L, encRight_d0_s0 L];
        exact symRun_open_plus_of_eq (encLeft R) (encRight L) target_tm
          ⟨some B, .mid [] 1 [1, 1, 0]⟩ ⟨some C, .mid [] 0 [0, 1, 0]⟩ 3 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl
  · refine ⟨(a36 + 1, b) :: L, ?_⟩
    unfold cfg_BR0 cfg_C10;
      rw [encRight_succ ((a36 + 1) + 1) b L, encRight_succ (a36 + 1) b L, encRight_succ a36 b L];
        exact symRun_open_plus_of_eq (encLeft R) (encRight ((a36, b) :: L)) target_tm
          ⟨some B, .mid [] 1 [1, 1]⟩ ⟨some C, .mid [] 0 [0, 1]⟩ 3 (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons]) (by
                simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl

/-- Explicit 2-step halting from `cfg_FR0 [(0, b2)] R`: halts on state `E`, symbol `0`. -/
private theorem mode_FR0_singleton_zero_halt (b2 : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FR0 [(0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some E, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> encLeft R, default⟩⟩, ?_, rfl⟩
  unfold cfg_FR0
  rw [encRight_zero b2 []]
  exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some F, .mid [] 1 []⟩
    ⟨some E, .mid [1, 0] 0 []⟩ 1 (by
      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, eval_headRight_cons,
        ListBlank.cons_zero_default, encRight_nil]) (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl

/-- Explicit 3-step halting from `cfg_BR0 [(1, b2)] R`: halts on state `E`, symbol `0`. -/
private theorem mode_BR0_singleton_one_halt (b2 : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR0 [(1, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some E, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft R, default⟩⟩, ?_, rfl⟩
  unfold cfg_BR0
  rw [encRight_succ 0 b2 [], encRight_zero b2 []]
  exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some B, .mid [] 1 [1]⟩
    ⟨some E, .mid [1, 0, 0] 0 []⟩ 2 (by
      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
        eval_headRight_cons, ListBlank.cons_zero_default, encRight_nil]) (by
          simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl

/-- Explicit 4-step preimage halting from `cfg_BR0 [(0, b1), (0, b2)] R`:
    steps in 2 steps to `cfg_FR0 [(0, 0)] ((0, 0) :: R)` and then halts in 2 more steps. -/
private theorem preimage_BR0_two_zeros_halt (b1 b2 : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR0 [(0, b1), (0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_BR0 [(0, b1), (0, b2)] R) [target_tm]⊢⁺ cfg_FR0 [(0, 0)] ((0, 0) :: R) := by
    unfold cfg_BR0 cfg_FR0
    rw [encRight_zero b1 [(0, b2)], encRight_zero b2 [], encRight_d0_s0 [], encLeft_d0_s0 R]
    exact symRun_blankR_plus_of_eq (encLeft R) target_tm ⟨some B, .mid [] 1 [0, 1]⟩
      ⟨some F, .mid [1, 0] 1 []⟩ 1 (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headRight_cons, ListBlank.cons_zero_default, encRight_nil]) (by
            simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons, ListBlank.cons_zero_default, encRight_nil]) rfl
  obtain ⟨cfg', h2, hhalt⟩ := mode_FR0_singleton_zero_halt 0 ((0, 0) :: R)
  exact ⟨cfg', stepPlus_trans' h1 h2, hhalt⟩

/-- Constructive counterexample showing that `Inv397` alone does not prevent halting in `FR0`:
    `evalStackCfg .FR0 [] [(0, 0)]` satisfies `Inv397 .FR0 [] [(0, 0)]` and halts in 2 steps. -/
private theorem counterexample_inv397_FR0_singleton_zero_halts :
    Inv397 .FR0 [] [(0, 0)] ∧
    ∃ cfg', ((evalStackCfg .FR0 [] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone :=
  ⟨⟨rfl, trivial⟩, mode_FR0_singleton_zero_halt 0 []⟩

/-- Constructive counterexample showing that `Inv397` alone does not prevent halting in `BR0`:
    `evalStackCfg .BR0 [] [(1, 0)]` satisfies `Inv397 .BR0 [] [(1, 0)]` and halts in 3 steps. -/
private theorem counterexample_inv397_BR0_singleton_one_halts :
    Inv397 .BR0 [] [(1, 0)] ∧
    ∃ cfg', ((evalStackCfg .BR0 [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone :=
  ⟨⟨rfl, trivial⟩, mode_BR0_singleton_one_halt 0 []⟩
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
  refine Or.inl ⟨.C10, .B00, (0, 0), id, fun R => (1, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, id]
  show (cfg_C10 R ((0, 0) :: z :: L)) [target_tm]⊢⁺ cfg_B00 ((1, 0) :: R) (z :: L)
  unfold cfg_C10 cfg_B00
  rw [encLeft_mod2 0 0 (z :: L), show (0 : ℕ) % 2 = 0 from rfl, encLeft_d0_s0 (z :: L),
    encRight_d1_s0 R]
  exact symRun_open_plus_of_eq (encLeft (z :: L)) (encRight R) target_tm ⟨some C, .mid [1, 0] 0 [0]⟩
    ⟨some B, .mid [] 0 [1, 1, 0]⟩ 1 (by
      simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) (by
        simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil]) rfl

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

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
    ⟨1, 1, 1, 2, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.CR0, .AR0, .BR0, .B00, .FR0, .C10], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD
