/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`

Formal `HasStackReduction` proof for `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`,
a 6-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) admitting
constant-step closure on every mode.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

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
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  simp [encLeft_cons, Nat.mod_one]

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d2_s0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d3_s0 (L : List (ℕ × ℕ)) :
    encLeft ((3,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_d4_s0 (L : List (ℕ × ℕ)) :
    encLeft ((4,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 :
        Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl


@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ d b R').symm

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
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
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

private def cfg_AL0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_DL0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private def cfg_EL0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{E}} (encRight R)

private def cfg_E00 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_FL0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{F}} (encRight R)

private def cfg_A10 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, [0] +> encLeft L, encRight R⟩⟩

private inductive StackMode
  | AL0
  | DL0
  | EL0
  | E00
  | FL0
  | A10
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AL0, L, R => cfg_AL0 L R
  | .DL0, L, R => cfg_DL0 L R
  | .EL0, L, R => cfg_EL0 L R
  | .E00, L, R => cfg_E00 L R
  | .FL0, L, R => cfg_FL0 L R
  | .A10, L, R => cfg_A10 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_AL0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_E00 [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.E00, [], [(0, 0), (0, 0)], rfl⟩⟩
      unfold cfg_AL0 cfg_E00
      rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
      execute 4
    · rcases a5 with _ | a8
      · rcases mod2_cases b6 with hb9_0 | hb9_1
        · refine ⟨cfg_E00 [(1, 0)] R7, ?_, Or.inl ⟨.E00, [(1, 0)], R7, rfl⟩⟩
          unfold cfg_AL0 cfg_E00
          rw [encRight_mod2 0 b6 R7, hb9_0, encRight_d0_s0 R7, encLeft_d1_s0 []]
          execute 2
        · refine ⟨cfg_A10 [(1, 0)] R7, ?_, Or.inl ⟨.A10, [(1, 0)], R7, rfl⟩⟩
          unfold cfg_AL0 cfg_A10
          rw [encRight_mod2 0 b6 R7, hb9_1, encRight_d0_s1 R7, encLeft_d1_s0 []]
          execute 3
      · rcases a8 with _ | a10
        · rcases mod2_cases b6 with hb11_0 | hb11_1
          · refine
              ⟨cfg_EL0 [(0, 0)] ((0, 0) :: (bumpHead R7)), ?_, Or.inl
                ⟨.EL0, [(0, 0)], (0, 0) :: (bumpHead R7), rfl⟩⟩
            unfold cfg_AL0 cfg_EL0
            rw [encRight_succ 0 b6 R7, encRight_mod2 0 b6 R7, hb11_0, encRight_d0_s0 R7,
              encLeft_d0_s0 [], encRight_d0_s0 (bumpHead R7), ← encRight_cons_one R7]
            execute 10
          · refine
              ⟨cfg_EL0 [(0, 0)] ((0, 0) :: (0, 0) :: R7), ?_, Or.inl
                ⟨.EL0, [(0, 0)], (0, 0) :: (0, 0) :: R7, rfl⟩⟩
            unfold cfg_AL0 cfg_EL0
            rw [encRight_succ 0 b6 R7, encRight_mod2 0 b6 R7, hb11_1, encRight_d0_s1 R7,
              encLeft_d0_s0 [], encRight_d0_s0 ((0, 0) :: R7), encRight_d0_s0 R7]
            execute 10
        · refine
            ⟨cfg_EL0 [(2, 0)] ((a10, b6) :: R7), ?_, Or.inl ⟨.EL0, [(2, 0)], (a10, b6) :: R7, rfl⟩⟩
          unfold cfg_AL0 cfg_EL0
          rw [encRight_succ (a10 + 1) b6 R7, encRight_succ a10 b6 R7, encLeft_d2_s0 []]
          execute 2
  · rcases a1 with _ | a4
    · rcases R with _ | ⟨⟨a12, b13⟩, R14⟩
      · rcases L3 with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine ⟨cfg_E00 [] [(1, 0), (0, 0)], ?_, Or.inl ⟨.E00, [], [(1, 0), (0, 0)], rfl⟩⟩
          unfold cfg_AL0 cfg_E00
          rw [encLeft_zero b2 [], encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
          execute 6
        · rcases a17 with _ | a20
          · refine
              ⟨cfg_EL0 ((0, 0) :: L19) [(1, 0), (0, 0)], ?_, Or.inl
                ⟨.EL0, (0, 0) :: L19, [(1, 0), (0, 0)], rfl⟩⟩
            unfold cfg_AL0 cfg_EL0
            rw [encLeft_zero b2 (((0), b18) :: L19), encLeft_zero b18 L19, encLeft_d0_s0 L19,
              encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
            execute 6
          · refine
              ⟨cfg_EL0 ((a20 + 1, b18) :: L19) [(1, 0), (0, 0)], ?_, Or.inl
                ⟨.EL0, (a20 + 1, b18) :: L19, [(1, 0), (0, 0)], rfl⟩⟩
            unfold cfg_AL0 cfg_EL0
            rw [encLeft_zero b2 (((a20 + 1), b18) :: L19), encLeft_succ a20 b18 L19,
              encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
            execute 6
      · rcases a12 with _ | a15
        · rcases mod2_cases b13 with hb16_0 | hb16_1
          · rcases R14 with _ | ⟨⟨a21, b22⟩, R23⟩
            · refine
                ⟨cfg_DL0 ((0, 0) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
                  ⟨.DL0, (0, 0) :: L3, [(0, 0), (0, 0)], rfl⟩⟩
              unfold cfg_AL0 cfg_DL0
              rw [encLeft_zero b2 L3, encRight_mod2 0 b13 [], hb16_0, encRight_d0_s0 [],
                encLeft_d0_s0 L3, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
              execute 6
            · rcases a21 with _ | a24
              · rcases mod2_cases b22 with hb25_0 | hb25_1
                · refine ⟨cfg_E00 ((3, 0) :: L3) R23, ?_, Or.inl ⟨.E00, (3, 0) :: L3, R23, rfl⟩⟩
                  unfold cfg_AL0 cfg_E00
                  rw [encLeft_zero b2 L3, encRight_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encRight_d0_s0 (((0), b22) :: R23), encRight_mod2 0 b22 R23, hb25_0,
                      encRight_d0_s0 R23, encLeft_d3_s0 L3]
                  execute 4
                · refine ⟨cfg_A10 ((3, 0) :: L3) R23, ?_, Or.inl ⟨.A10, (3, 0) :: L3, R23, rfl⟩⟩
                  unfold cfg_AL0 cfg_A10
                  rw [encLeft_zero b2 L3, encRight_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encRight_d0_s0 (((0), b22) :: R23), encRight_mod2 0 b22 R23, hb25_1,
                      encRight_d0_s1 R23, encLeft_d3_s0 L3]
                  execute 5
              · rcases a24 with _ | a26
                · rcases mod2_cases b22 with hb27_0 | hb27_1
                  · refine
                      ⟨cfg_EL0 ((2, 0) :: L3) ((0, 0) :: (bumpHead R23)), ?_, Or.inl
                        ⟨.EL0, (2, 0) :: L3, (0, 0) :: (bumpHead R23), rfl⟩⟩
                    unfold cfg_AL0 cfg_EL0
                    rw [encLeft_zero b2 L3, encRight_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encRight_d0_s0 ((((0) + 1), b22) :: R23), encRight_succ 0 b22 R23,
                        encRight_mod2 0 b22 R23, hb27_0, encRight_d0_s0 R23, encLeft_d2_s0 L3,
                          encRight_d0_s0 (bumpHead R23), ← encRight_cons_one R23]
                    execute 12
                  · refine
                      ⟨cfg_EL0 ((2, 0) :: L3) ((0, 0) :: (0, 0) :: R23), ?_, Or.inl
                        ⟨.EL0, (2, 0) :: L3, (0, 0) :: (0, 0) :: R23, rfl⟩⟩
                    unfold cfg_AL0 cfg_EL0
                    rw [encLeft_zero b2 L3, encRight_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encRight_d0_s0 ((((0) + 1), b22) :: R23), encRight_succ 0 b22 R23,
                        encRight_mod2 0 b22 R23, hb27_1, encRight_d0_s1 R23, encLeft_d2_s0 L3,
                          encRight_d0_s0 ((0, 0) :: R23), encRight_d0_s0 R23]
                    execute 12
                · refine
                    ⟨cfg_EL0 ((4, 0) :: L3) ((a26, b22) :: R23), ?_, Or.inl
                      ⟨.EL0, (4, 0) :: L3, (a26, b22) :: R23, rfl⟩⟩
                  unfold cfg_AL0 cfg_EL0
                  rw [encLeft_zero b2 L3, encRight_mod2 0 b13 ((((a26 + 1) + 1), b22) :: R23),
                    hb16_0, encRight_d0_s0 ((((a26 + 1) + 1), b22) :: R23),
                      encRight_succ (a26 + 1) b22 R23, encRight_succ a26 b22 R23, encLeft_d4_s0 L3]
                  execute 4
          · refine
              ⟨cfg_DL0 ((0, 0) :: L3) ((0, 0) :: (bumpHead R14)), ?_, Or.inl
                ⟨.DL0, (0, 0) :: L3, (0, 0) :: (bumpHead R14), rfl⟩⟩
            unfold cfg_AL0 cfg_DL0
            rw [encLeft_zero b2 L3, encRight_mod2 0 b13 R14, hb16_1, encRight_d0_s1 R14,
              encLeft_d0_s0 L3, encRight_d0_s0 (bumpHead R14), ← encRight_cons_one R14]
            execute 6
        · refine
            ⟨cfg_AL0 ((1, 0) :: L3) ((a15, b13) :: R14), ?_, Or.inl
              ⟨.AL0, (1, 0) :: L3, (a15, b13) :: R14, rfl⟩⟩
          unfold cfg_AL0
          rw [encLeft_zero b2 L3, encRight_succ a15 b13 R14, encLeft_d1_s0 L3]
          execute 1
    · rcases R with _ | ⟨⟨a28, b29⟩, R30⟩
      · rcases a4 with _ | a33
        · refine
            ⟨cfg_DL0 ((0, 0) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
              ⟨.DL0, (0, 0) :: L3, [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_AL0 cfg_DL0
          rw [encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 L3, encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 5
        · refine
            ⟨cfg_DL0 ((a33 + 1, b2) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
              ⟨.DL0, (a33 + 1, b2) :: L3, [(0, 0), (0, 0)], rfl⟩⟩
          unfold cfg_AL0 cfg_DL0
          rw [encLeft_succ (a33 + 1) b2 L3, encLeft_succ a33 b2 L3, encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 5
      · rcases a28 with _ | a31
        · rcases mod2_cases b29 with hb32_0 | hb32_1
          · rcases R30 with _ | ⟨⟨a34, b35⟩, R36⟩
            · refine
                ⟨cfg_DL0 ((a4 + 1, b2) :: L3) [(0, 0), (0, 0)], ?_, Or.inl
                  ⟨.DL0, (a4 + 1, b2) :: L3, [(0, 0), (0, 0)], rfl⟩⟩
              unfold cfg_AL0 cfg_DL0
              rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 [], hb32_0, encRight_d0_s0 [],
                encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
              execute 6
            · rcases a34 with _ | a37
              · rcases mod2_cases b35 with hb38_0 | hb38_1
                · refine
                    ⟨cfg_E00 ((a4 + 1 + 1 + 1 + 1, b2) :: L3) R36, ?_, Or.inl
                      ⟨.E00, (a4 + 1 + 1 + 1 + 1, b2) :: L3, R36, rfl⟩⟩
                  unfold cfg_AL0 cfg_E00
                  rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encRight_d0_s0 (((0), b35) :: R36), encRight_mod2 0 b35 R36, hb38_0,
                      encRight_d0_s0 R36, encLeft_succ (a4 + 1 + 1 + 1) b2 L3,
                        encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3]
                  execute 4
                · refine
                    ⟨cfg_A10 ((a4 + 1 + 1 + 1 + 1, b2) :: L3) R36, ?_, Or.inl
                      ⟨.A10, (a4 + 1 + 1 + 1 + 1, b2) :: L3, R36, rfl⟩⟩
                  unfold cfg_AL0 cfg_A10
                  rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encRight_d0_s0 (((0), b35) :: R36), encRight_mod2 0 b35 R36, hb38_1,
                      encRight_d0_s1 R36, encLeft_succ (a4 + 1 + 1 + 1) b2 L3,
                        encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3]
                  execute 5
              · rcases a37 with _ | a39
                · rcases mod2_cases b35 with hb40_0 | hb40_1
                  · refine
                      ⟨cfg_EL0 ((a4 + 1 + 1 + 1, b2) :: L3) ((0, 0) :: (bumpHead R36)), ?_, Or.inl
                        ⟨.EL0, (a4 + 1 + 1 + 1, b2) :: L3, (0, 0) :: (bumpHead R36), rfl⟩⟩
                    unfold cfg_AL0 cfg_EL0
                    rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encRight_d0_s0 ((((0) + 1), b35) :: R36), encRight_succ 0 b35 R36,
                        encRight_mod2 0 b35 R36, hb40_0, encRight_d0_s0 R36,
                          encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3,
                            encRight_d0_s0 (bumpHead R36), ← encRight_cons_one R36]
                    execute 12
                  · refine
                      ⟨cfg_EL0 ((a4 + 1 + 1 + 1, b2) :: L3) ((0, 0) :: (0, 0) :: R36), ?_, Or.inl
                        ⟨.EL0, (a4 + 1 + 1 + 1, b2) :: L3, (0, 0) :: (0, 0) :: R36, rfl⟩⟩
                    unfold cfg_AL0 cfg_EL0
                    rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encRight_d0_s0 ((((0) + 1), b35) :: R36), encRight_succ 0 b35 R36,
                        encRight_mod2 0 b35 R36, hb40_1, encRight_d0_s1 R36,
                          encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3,
                            encRight_d0_s0 ((0, 0) :: R36), encRight_d0_s0 R36]
                    execute 12
                · refine
                    ⟨cfg_EL0 ((a4 + 1 + 1 + 1 + 1 + 1, b2) :: L3) ((a39, b35) :: R36), ?_, Or.inl
                      ⟨.EL0, (a4 + 1 + 1 + 1 + 1 + 1, b2) :: L3, (a39, b35) :: R36, rfl⟩⟩
                  unfold cfg_AL0 cfg_EL0
                  rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 ((((a39 + 1) + 1), b35) :: R36),
                    hb32_0, encRight_d0_s0 ((((a39 + 1) + 1), b35) :: R36),
                      encRight_succ (a39 + 1) b35 R36, encRight_succ a39 b35 R36,
                        encLeft_succ (a4 + 1 + 1 + 1 + 1) b2 L3,
                          encLeft_succ (a4 + 1 + 1 + 1) b2 L3, encLeft_succ (a4 + 1 + 1) b2 L3,
                            encLeft_succ (a4 + 1) b2 L3]
                  execute 4
          · refine
              ⟨cfg_DL0 ((a4 + 1, b2) :: L3) ((0, 0) :: (bumpHead R30)), ?_, Or.inl
                ⟨.DL0, (a4 + 1, b2) :: L3, (0, 0) :: (bumpHead R30), rfl⟩⟩
            unfold cfg_AL0 cfg_DL0
            rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 R30, hb32_1, encRight_d0_s1 R30,
              encRight_d0_s0 (bumpHead R30), ← encRight_cons_one R30]
            execute 6
        · refine
            ⟨cfg_AL0 ((a4 + 1 + 1, b2) :: L3) ((a31, b29) :: R30), ?_, Or.inl
              ⟨.AL0, (a4 + 1 + 1, b2) :: L3, (a31, b29) :: R30, rfl⟩⟩
          unfold cfg_AL0
          rw [encLeft_succ a4 b2 L3, encRight_succ a31 b29 R30, encLeft_succ (a4 + 1) b2 L3]
          execute 1

private theorem mode_DL0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_E00 [] (bumpHead R), ?_, Or.inl ⟨.E00, [], bumpHead R, rfl⟩⟩
    unfold cfg_DL0 cfg_E00
    rw [← encRight_cons_one R]
    execute 1
  · rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a5, b6⟩, L7⟩
      · refine
          ⟨cfg_E00 [] (bumpHead (bumpHead R)), ?_, Or.inl ⟨.E00, [], bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_DL0 cfg_E00
        rw [encLeft_zero b2 [], ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
        execute 2
      · rcases a5 with _ | a8
        · refine
            ⟨cfg_EL0 ((0, 0) :: L7) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.EL0, (0, 0) :: L7, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_DL0 cfg_EL0
          rw [encLeft_zero b2 (((0), b6) :: L7), encLeft_zero b6 L7, encLeft_d0_s0 L7,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
          execute 2
        · refine
            ⟨cfg_EL0 ((a8 + 1, b6) :: L7) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.EL0, (a8 + 1, b6) :: L7, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_DL0 cfg_EL0
          rw [encLeft_zero b2 (((a8 + 1), b6) :: L7), encLeft_succ a8 b6 L7,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
          execute 2
    · rcases a4 with _ | a9
      · refine
          ⟨cfg_DL0 ((0, 0) :: L3) (bumpHead R), ?_, Or.inl ⟨.DL0, (0, 0) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_DL0
        rw [encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 L3, ← encRight_cons_one R]
        execute 1
      · refine
          ⟨cfg_DL0 ((a9 + 1, b2) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.DL0, (a9 + 1, b2) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_DL0
        rw [encLeft_succ (a9 + 1) b2 L3, encLeft_succ a9 b2 L3, ← encRight_cons_one R]
        execute 1

private theorem mode_EL0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨cfg_A10 [] [], ?_, Or.inl ⟨.A10, [], [], rfl⟩⟩
      unfold cfg_EL0 cfg_A10
      execute 1
    · rcases a5 with _ | a8
      · rcases mod2_cases b6 with hb9_0 | hb9_1
        · rcases R7 with _ | ⟨⟨a10, b11⟩, R12⟩
          · refine ⟨cfg_DL0 [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.DL0, [], [(0, 0), (0, 0)], rfl⟩⟩
            unfold cfg_EL0 cfg_DL0
            rw [encRight_mod2 0 b6 [], hb9_0, encRight_d0_s0 [], encRight_d0_s0 [(0, 0)],
              encRight_d0_s0 []]
            execute 6
          · rcases a10 with _ | a13
            · rcases mod2_cases b11 with hb14_0 | hb14_1
              · refine ⟨cfg_E00 [(2, 0)] R12, ?_, Or.inl ⟨.E00, [(2, 0)], R12, rfl⟩⟩
                unfold cfg_EL0 cfg_E00
                rw [encRight_mod2 0 b6 (((0), b11) :: R12), hb9_0,
                  encRight_d0_s0 (((0), b11) :: R12), encRight_mod2 0 b11 R12, hb14_0,
                    encRight_d0_s0 R12, encLeft_d2_s0 []]
                execute 4
              · refine ⟨cfg_A10 [(2, 0)] R12, ?_, Or.inl ⟨.A10, [(2, 0)], R12, rfl⟩⟩
                unfold cfg_EL0 cfg_A10
                rw [encRight_mod2 0 b6 (((0), b11) :: R12), hb9_0,
                  encRight_d0_s0 (((0), b11) :: R12), encRight_mod2 0 b11 R12, hb14_1,
                    encRight_d0_s1 R12, encLeft_d2_s0 []]
                execute 5
            · rcases a13 with _ | a15
              · rcases mod2_cases b11 with hb16_0 | hb16_1
                · refine
                    ⟨cfg_EL0 [(1, 0)] ((0, 0) :: (bumpHead R12)), ?_, Or.inl
                      ⟨.EL0, [(1, 0)], (0, 0) :: (bumpHead R12), rfl⟩⟩
                  unfold cfg_EL0
                  rw [encRight_mod2 0 b6 ((((0) + 1), b11) :: R12), hb9_0,
                    encRight_d0_s0 ((((0) + 1), b11) :: R12), encRight_succ 0 b11 R12,
                      encRight_mod2 0 b11 R12, hb16_0, encRight_d0_s0 R12, encLeft_d1_s0 [],
                        encRight_d0_s0 (bumpHead R12), ← encRight_cons_one R12]
                  execute 12
                · refine
                    ⟨cfg_EL0 [(1, 0)] ((0, 0) :: (0, 0) :: R12), ?_, Or.inl
                      ⟨.EL0, [(1, 0)], (0, 0) :: (0, 0) :: R12, rfl⟩⟩
                  unfold cfg_EL0
                  rw [encRight_mod2 0 b6 ((((0) + 1), b11) :: R12), hb9_0,
                    encRight_d0_s0 ((((0) + 1), b11) :: R12), encRight_succ 0 b11 R12,
                      encRight_mod2 0 b11 R12, hb16_1, encRight_d0_s1 R12, encLeft_d1_s0 [],
                        encRight_d0_s0 ((0, 0) :: R12), encRight_d0_s0 R12]
                  execute 12
              · refine
                  ⟨cfg_EL0 [(3, 0)] ((a15, b11) :: R12), ?_, Or.inl
                    ⟨.EL0, [(3, 0)], (a15, b11) :: R12, rfl⟩⟩
                unfold cfg_EL0
                rw [encRight_mod2 0 b6 ((((a15 + 1) + 1), b11) :: R12),
                  hb9_0, encRight_d0_s0 ((((a15 + 1) + 1), b11) :: R12),
                    encRight_succ (a15 + 1) b11 R12, encRight_succ a15 b11 R12, encLeft_d3_s0 []]
                execute 4
        · refine
            ⟨cfg_DL0 [] ((0, 0) :: (bumpHead R7)), ?_, Or.inl
              ⟨.DL0, [], (0, 0) :: (bumpHead R7), rfl⟩⟩
          unfold cfg_EL0 cfg_DL0
          rw [encRight_mod2 0 b6 R7, hb9_1, encRight_d0_s1 R7, encRight_d0_s0 (bumpHead R7),
            ← encRight_cons_one R7]
          execute 6
      · refine ⟨cfg_AL0 [(0, 0)] ((a8, b6) :: R7), ?_, Or.inl ⟨.AL0, [(0, 0)], (a8, b6) :: R7, rfl⟩⟩
        unfold cfg_EL0 cfg_AL0
        rw [encRight_succ a8 b6 R7, encLeft_d0_s0 []]
        execute 1
  · rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a17, b18⟩, L19⟩
      · refine ⟨cfg_FL0 [] ((0, 0) :: R), ?_, Or.inl ⟨.FL0, [], (0, 0) :: R, rfl⟩⟩
        unfold cfg_EL0 cfg_FL0
        rw [encLeft_zero b2 [], encRight_d0_s0 R]
        execute 2
      · rcases a17 with _ | a20
        · refine
            ⟨cfg_FL0 ((0, 0) :: L19) ((0, 0) :: R), ?_, Or.inl
              ⟨.FL0, (0, 0) :: L19, (0, 0) :: R, rfl⟩⟩
          unfold cfg_EL0 cfg_FL0
          rw [encLeft_zero b2 (((0), b18) :: L19), encLeft_zero b18 L19, encLeft_d0_s0 L19,
            encRight_d0_s0 R]
          execute 2
        · refine
            ⟨cfg_FL0 ((a20 + 1, b18) :: L19) ((0, 0) :: R), ?_, Or.inl
              ⟨.FL0, (a20 + 1, b18) :: L19, (0, 0) :: R, rfl⟩⟩
          unfold cfg_EL0 cfg_FL0
          rw [encLeft_zero b2 (((a20 + 1), b18) :: L19), encLeft_succ a20 b18 L19, encRight_d0_s0 R]
          execute 2
    · rcases a4 with _ | a21
      · rcases L3 with _ | ⟨⟨a22, b23⟩, L24⟩
        · refine
            ⟨⟨some C,
              ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩,
                ?_, Or.inr rfl⟩
          unfold cfg_EL0
          rw [encLeft_succ 0 b2 [], encLeft_zero b2 []]
          execute 3
        · rcases a22 with _ | a25
          · rcases L24 with _ | ⟨⟨a26, b27⟩, L28⟩
            · refine
                ⟨cfg_E00 [] ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.E00, [], (0, 0) :: (0, 1) :: R, rfl⟩⟩
              unfold cfg_EL0 cfg_E00
              rw [encLeft_succ 0 b2 (((0), b23) :: []), encLeft_zero b2 (((0), b23) :: []),
                encLeft_zero b23 [], encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
              execute 5
            · rcases a26 with _ | a29
              · refine
                  ⟨cfg_EL0 ((0, 0) :: L28) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.EL0, (0, 0) :: L28, (0, 0) :: (0, 1) :: R, rfl⟩⟩
                unfold cfg_EL0
                rw [encLeft_succ 0 b2 (((0), b23) :: (((0), b27) :: L28)),
                  encLeft_zero b2 (((0), b23) :: (((0), b27) :: L28)),
                    encLeft_zero b23 (((0), b27) :: L28), encLeft_zero b27 L28, encLeft_d0_s0 L28,
                      encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
                execute 5
              · refine
                  ⟨cfg_EL0 ((a29 + 1, b27) :: L28) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.EL0, (a29 + 1, b27) :: L28, (0, 0) :: (0, 1) :: R, rfl⟩⟩
                unfold cfg_EL0
                rw [encLeft_succ 0 b2 (((0), b23) :: (((a29 + 1), b27) :: L28)),
                  encLeft_zero b2 (((0), b23) :: (((a29 + 1), b27) :: L28)),
                    encLeft_zero b23 (((a29 + 1), b27) :: L28), encLeft_succ a29 b27 L28,
                      encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
                execute 5
          · rcases a25 with _ | a30
            · rcases L24 with _ | ⟨⟨a31, b32⟩, L33⟩
              · refine
                  ⟨cfg_E00 [] ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.E00, [], (1, 0) :: (0, 1) :: R, rfl⟩⟩
                unfold cfg_EL0 cfg_E00
                rw [encLeft_succ 0 b2 ((((0) + 1), b23) :: []),
                  encLeft_zero b2 ((((0) + 1), b23) :: []), encLeft_succ 0 b23 [],
                    encLeft_zero b23 [], encRight_d1_s0 ((0, 1) :: R), encRight_d0_s1 R]
                execute 6
              · rcases a31 with _ | a34
                · refine
                    ⟨cfg_EL0 ((0, 0) :: L33) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                      ⟨.EL0, (0, 0) :: L33, (1, 0) :: (0, 1) :: R, rfl⟩⟩
                  unfold cfg_EL0
                  rw [encLeft_succ 0 b2 ((((0) + 1), b23) :: (((0), b32) :: L33)),
                    encLeft_zero b2 ((((0) + 1), b23) :: (((0), b32) :: L33)),
                      encLeft_succ 0 b23 (((0), b32) :: L33), encLeft_zero b23 (((0), b32) :: L33),
                        encLeft_zero b32 L33, encLeft_d0_s0 L33, encRight_d1_s0 ((0, 1) :: R),
                          encRight_d0_s1 R]
                  execute 6
                · refine
                    ⟨cfg_EL0 ((a34 + 1, b32) :: L33) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                      ⟨.EL0, (a34 + 1, b32) :: L33, (1, 0) :: (0, 1) :: R, rfl⟩⟩
                  unfold cfg_EL0
                  rw [encLeft_succ 0 b2 ((((0) + 1), b23) :: (((a34 + 1), b32) :: L33)),
                    encLeft_zero b2 ((((0) + 1), b23) :: (((a34 + 1), b32) :: L33)),
                      encLeft_succ 0 b23 (((a34 + 1), b32) :: L33),
                        encLeft_zero b23 (((a34 + 1), b32) :: L33), encLeft_succ a34 b32 L33,
                          encRight_d1_s0 ((0, 1) :: R), encRight_d0_s1 R]
                  execute 6
            · rcases a30 with _ | a35
              · refine
                  ⟨cfg_DL0 ((0, 0) :: L24) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.DL0, (0, 0) :: L24, (0, 0) :: (0, 1) :: R, rfl⟩⟩
                unfold cfg_EL0 cfg_DL0
                rw [encLeft_succ 0 b2 (((((0) + 1) + 1), b23) :: L24),
                  encLeft_zero b2 (((((0) + 1) + 1), b23) :: L24), encLeft_succ ((0) + 1) b23 L24,
                    encLeft_succ 0 b23 L24, encLeft_zero b23 L24, encLeft_d0_s0 L24,
                      encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
                execute 5
              · refine
                  ⟨cfg_DL0 ((a35 + 1, b23) :: L24) ((0, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.DL0, (a35 + 1, b23) :: L24, (0, 0) :: (0, 1) :: R, rfl⟩⟩
                unfold cfg_EL0 cfg_DL0
                rw [encLeft_succ 0 b2 (((((a35 + 1) + 1) + 1), b23) :: L24),
                  encLeft_zero b2 (((((a35 + 1) + 1) + 1), b23) :: L24),
                    encLeft_succ ((a35 + 1) + 1) b23 L24, encLeft_succ (a35 + 1) b23 L24,
                      encLeft_succ a35 b23 L24, encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
                execute 5
      · rcases a21 with _ | a36
        · refine ⟨cfg_A10 ((0, 0) :: L3) R, ?_, Or.inl ⟨.A10, (0, 0) :: L3, R, rfl⟩⟩
          unfold cfg_EL0 cfg_A10
          rw [encLeft_succ ((0) + 1) b2 L3, encLeft_succ 0 b2 L3, encLeft_zero b2 L3,
            encLeft_d0_s0 L3]
          execute 4
        · refine ⟨cfg_A10 ((a36 + 1, b2) :: L3) R, ?_, Or.inl ⟨.A10, (a36 + 1, b2) :: L3, R, rfl⟩⟩
          unfold cfg_EL0 cfg_A10
          rw [encLeft_succ ((a36 + 1) + 1) b2 L3, encLeft_succ (a36 + 1) b2 L3,
            encLeft_succ a36 b2 L3]
          execute 4

private theorem mode_E00_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E00 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_A10 L [], ?_, Or.inl ⟨.A10, L, [], rfl⟩⟩
    unfold cfg_E00 cfg_A10
    execute 1
  · rcases a1 with _ | a4
    · rcases mod2_cases b2 with hb5_0 | hb5_1
      · rcases R3 with _ | ⟨⟨a6, b7⟩, R8⟩
        · rcases L with _ | ⟨⟨a11, b12⟩, L13⟩
          · refine ⟨cfg_E00 [] [(1, 0), (0, 0)], ?_, Or.inl ⟨.E00, [], [(1, 0), (0, 0)], rfl⟩⟩
            unfold cfg_E00
            rw [encRight_mod2 0 b2 [], hb5_0, encRight_d0_s0 [], encRight_d1_s0 [(0, 0)],
              encRight_d0_s0 []]
            execute 7
          · rcases a11 with _ | a14
            · refine
                ⟨cfg_EL0 ((0, 0) :: L13) [(1, 0), (0, 0)], ?_, Or.inl
                  ⟨.EL0, (0, 0) :: L13, [(1, 0), (0, 0)], rfl⟩⟩
              unfold cfg_E00 cfg_EL0
              rw [encRight_mod2 0 b2 [], hb5_0, encRight_d0_s0 [], encLeft_zero b12 L13,
                encLeft_d0_s0 L13, encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
              execute 7
            · refine
                ⟨cfg_EL0 ((a14 + 1, b12) :: L13) [(1, 0), (0, 0)], ?_, Or.inl
                  ⟨.EL0, (a14 + 1, b12) :: L13, [(1, 0), (0, 0)], rfl⟩⟩
              unfold cfg_E00 cfg_EL0
              rw [encRight_mod2 0 b2 [], hb5_0, encRight_d0_s0 [], encLeft_succ a14 b12 L13,
                encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
              execute 7
        · rcases a6 with _ | a9
          · rcases mod2_cases b7 with hb10_0 | hb10_1
            · refine ⟨cfg_E00 ((2, 0) :: L) R8, ?_, Or.inl ⟨.E00, (2, 0) :: L, R8, rfl⟩⟩
              unfold cfg_E00
              rw [encRight_mod2 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
                encRight_mod2 0 b7 R8, hb10_0, encRight_d0_s0 R8, encLeft_d2_s0 L]
              execute 4
            · refine ⟨cfg_A10 ((2, 0) :: L) R8, ?_, Or.inl ⟨.A10, (2, 0) :: L, R8, rfl⟩⟩
              unfold cfg_E00 cfg_A10
              rw [encRight_mod2 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
                encRight_mod2 0 b7 R8, hb10_1, encRight_d0_s1 R8, encLeft_d2_s0 L]
              execute 5
          · rcases a9 with _ | a15
            · rcases mod2_cases b7 with hb16_0 | hb16_1
              · refine
                  ⟨cfg_EL0 ((1, 0) :: L) ((0, 0) :: (bumpHead R8)), ?_, Or.inl
                    ⟨.EL0, (1, 0) :: L, (0, 0) :: (bumpHead R8), rfl⟩⟩
                unfold cfg_E00 cfg_EL0
                rw [encRight_mod2 0 b2 ((((0) + 1), b7) :: R8),
                  hb5_0, encRight_d0_s0 ((((0) + 1), b7) :: R8), encRight_succ 0 b7 R8,
                    encRight_mod2 0 b7 R8, hb16_0, encRight_d0_s0 R8, encLeft_d1_s0 L,
                      encRight_d0_s0 (bumpHead R8), ← encRight_cons_one R8]
                execute 12
              · refine
                  ⟨cfg_EL0 ((1, 0) :: L) ((0, 0) :: (0, 0) :: R8), ?_, Or.inl
                    ⟨.EL0, (1, 0) :: L, (0, 0) :: (0, 0) :: R8, rfl⟩⟩
                unfold cfg_E00 cfg_EL0
                rw [encRight_mod2 0 b2 ((((0) + 1), b7) :: R8),
                  hb5_0, encRight_d0_s0 ((((0) + 1), b7) :: R8), encRight_succ 0 b7 R8,
                    encRight_mod2 0 b7 R8, hb16_1, encRight_d0_s1 R8, encLeft_d1_s0 L,
                      encRight_d0_s0 ((0, 0) :: R8), encRight_d0_s0 R8]
                execute 12
            · refine
                ⟨cfg_EL0 ((3, 0) :: L) ((a15, b7) :: R8), ?_, Or.inl
                  ⟨.EL0, (3, 0) :: L, (a15, b7) :: R8, rfl⟩⟩
              unfold cfg_E00 cfg_EL0
              rw [encRight_mod2 0 b2 ((((a15 + 1) + 1), b7) :: R8), hb5_0,
                encRight_d0_s0 ((((a15 + 1) + 1), b7) :: R8), encRight_succ (a15 + 1) b7 R8,
                  encRight_succ a15 b7 R8, encLeft_d3_s0 L]
              execute 4
      · rcases L with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine
            ⟨cfg_E00 [] ((1, 0) :: (bumpHead R3)), ?_, Or.inl
              ⟨.E00, [], (1, 0) :: (bumpHead R3), rfl⟩⟩
          unfold cfg_E00
          rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encRight_d1_s0 (bumpHead R3),
            ← encRight_cons_one R3]
          execute 7
        · rcases a17 with _ | a20
          · refine
              ⟨cfg_EL0 ((0, 0) :: L19) ((1, 0) :: (bumpHead R3)), ?_, Or.inl
                ⟨.EL0, (0, 0) :: L19, (1, 0) :: (bumpHead R3), rfl⟩⟩
            unfold cfg_E00 cfg_EL0
            rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_zero b18 L19,
              encLeft_d0_s0 L19, encRight_d1_s0 (bumpHead R3), ← encRight_cons_one R3]
            execute 7
          · refine
              ⟨cfg_EL0 ((a20 + 1, b18) :: L19) ((1, 0) :: (bumpHead R3)), ?_, Or.inl
                ⟨.EL0, (a20 + 1, b18) :: L19, (1, 0) :: (bumpHead R3), rfl⟩⟩
            unfold cfg_E00 cfg_EL0
            rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_succ a20 b18 L19,
              encRight_d1_s0 (bumpHead R3), ← encRight_cons_one R3]
            execute 7
    · refine
        ⟨cfg_AL0 ((0, 0) :: L) ((a4, b2) :: R3), ?_, Or.inl
          ⟨.AL0, (0, 0) :: L, (a4, b2) :: R3, rfl⟩⟩
      unfold cfg_E00 cfg_AL0
      rw [encRight_succ a4 b2 R3, encLeft_d0_s0 L]
      execute 1

private theorem fl0_peel_step (R : List (ℕ × ℕ)) :
    ((cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead R)) := by
  unfold cfg_FL0
  rw [← encRight_cons_one R]
  execute 1

private theorem fl0_peel_all (R : List (ℕ × ℕ)) (k : ℕ) :
    ((cfg_FL0 [] R) [target_tm]⊢* cfg_FL0 [] (bumpHead^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead R)) := by
      exact fl0_peel_step R
    have hrest := ih (bumpHead R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem fl0_peel_all_step (R : List (ℕ × ℕ)) (k : ℕ) :
    ((cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead^[k] (bumpHead R))) := by
  have hstep : ((cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead R)) := by
    exact fl0_peel_step R
  have hrest := fl0_peel_all (bumpHead R) k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_FL0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FL0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_FL0 [] (bumpHead R), fl0_peel_all_step R 0, Or.inl ⟨.FL0, [], bumpHead R, rfl⟩⟩
  · rcases a1 with _ | a4
    · rcases L3 with _ | ⟨⟨a5, b6⟩, L7⟩
      · refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_FL0
        rw [encLeft_zero b2 []]
        execute 2
      · rcases a5 with _ | a8
        · rcases L7 with _ | ⟨⟨a9, b10⟩, L11⟩
          · refine
              ⟨cfg_E00 [] ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                ⟨.E00, [], (0, 0) :: (0, 0) :: R, rfl⟩⟩
            unfold cfg_FL0 cfg_E00
            rw [encLeft_zero b2 (((0), b6) :: []), encLeft_zero b6 [], encRight_d0_s0 ((0, 0) :: R),
              encRight_d0_s0 R]
            execute 4
          · rcases a9 with _ | a12
            · refine
                ⟨cfg_EL0 ((0, 0) :: L11) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.EL0, (0, 0) :: L11, (0, 0) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_FL0 cfg_EL0
              rw [encLeft_zero b2 (((0), b6) :: (((0), b10) :: L11)),
                encLeft_zero b6 (((0), b10) :: L11), encLeft_zero b10 L11, encLeft_d0_s0 L11,
                  encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
              execute 4
            · refine
                ⟨cfg_EL0 ((a12 + 1, b10) :: L11) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.EL0, (a12 + 1, b10) :: L11, (0, 0) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_FL0 cfg_EL0
              rw [encLeft_zero b2 (((0), b6) :: (((a12 + 1), b10) :: L11)),
                encLeft_zero b6 (((a12 + 1), b10) :: L11), encLeft_succ a12 b10 L11,
                  encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
              execute 4
        · rcases a8 with _ | a13
          · rcases L7 with _ | ⟨⟨a14, b15⟩, L16⟩
            · refine
                ⟨cfg_E00 [] ((1, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.E00, [], (1, 0) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_FL0 cfg_E00
              rw [encLeft_zero b2 ((((0) + 1), b6) :: []), encLeft_succ 0 b6 [], encLeft_zero b6 [],
                encRight_d1_s0 ((0, 0) :: R), encRight_d0_s0 R]
              execute 5
            · rcases a14 with _ | a17
              · refine
                  ⟨cfg_EL0 ((0, 0) :: L16) ((1, 0) :: (0, 0) :: R), ?_, Or.inl
                    ⟨.EL0, (0, 0) :: L16, (1, 0) :: (0, 0) :: R, rfl⟩⟩
                unfold cfg_FL0 cfg_EL0
                rw [encLeft_zero b2 ((((0) + 1), b6) :: (((0), b15) :: L16)),
                  encLeft_succ 0 b6 (((0), b15) :: L16), encLeft_zero b6 (((0), b15) :: L16),
                    encLeft_zero b15 L16, encLeft_d0_s0 L16, encRight_d1_s0 ((0, 0) :: R),
                      encRight_d0_s0 R]
                execute 5
              · refine
                  ⟨cfg_EL0 ((a17 + 1, b15) :: L16) ((1, 0) :: (0, 0) :: R), ?_, Or.inl
                    ⟨.EL0, (a17 + 1, b15) :: L16, (1, 0) :: (0, 0) :: R, rfl⟩⟩
                unfold cfg_FL0 cfg_EL0
                rw [encLeft_zero b2 ((((0) + 1), b6) :: (((a17 + 1), b15) :: L16)),
                  encLeft_succ 0 b6 (((a17 + 1), b15) :: L16),
                    encLeft_zero b6 (((a17 + 1), b15) :: L16), encLeft_succ a17 b15 L16,
                      encRight_d1_s0 ((0, 0) :: R), encRight_d0_s0 R]
                execute 5
          · rcases a13 with _ | a18
            · refine
                ⟨cfg_DL0 ((0, 0) :: L7) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.DL0, (0, 0) :: L7, (0, 0) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_FL0 cfg_DL0
              rw [encLeft_zero b2 (((((0) + 1) + 1), b6) :: L7), encLeft_succ ((0) + 1) b6 L7,
                encLeft_succ 0 b6 L7, encLeft_zero b6 L7, encLeft_d0_s0 L7,
                  encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
              execute 4
            · refine
                ⟨cfg_DL0 ((a18 + 1, b6) :: L7) ((0, 0) :: (0, 0) :: R), ?_, Or.inl
                  ⟨.DL0, (a18 + 1, b6) :: L7, (0, 0) :: (0, 0) :: R, rfl⟩⟩
              unfold cfg_FL0 cfg_DL0
              rw [encLeft_zero b2 (((((a18 + 1) + 1) + 1), b6) :: L7),
                encLeft_succ ((a18 + 1) + 1) b6 L7, encLeft_succ (a18 + 1) b6 L7,
                  encLeft_succ a18 b6 L7, encRight_d0_s0 ((0, 0) :: R), encRight_d0_s0 R]
              execute 4
    · rcases a4 with _ | a19
      · refine ⟨cfg_E00 ((0, 0) :: L3) R, ?_, Or.inl ⟨.E00, (0, 0) :: L3, R, rfl⟩⟩
        unfold cfg_FL0 cfg_E00
        rw [encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 L3]
        execute 2
      · refine ⟨cfg_E00 ((a19 + 1, b2) :: L3) R, ?_, Or.inl ⟨.E00, (a19 + 1, b2) :: L3, R, rfl⟩⟩
        unfold cfg_FL0 cfg_E00
        rw [encLeft_succ (a19 + 1) b2 L3, encLeft_succ a19 b2 L3]
        execute 2

private theorem mode_A10_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A10 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a6, b7⟩, L8⟩
    · refine ⟨cfg_E00 [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.E00, [], [(0, 0), (0, 0)], rfl⟩⟩
      unfold cfg_A10 cfg_E00
      rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
      execute 4
    · rcases a6 with _ | a9
      · refine
          ⟨cfg_EL0 ((0, 0) :: L8) [(0, 0), (0, 0)], ?_, Or.inl
            ⟨.EL0, (0, 0) :: L8, [(0, 0), (0, 0)], rfl⟩⟩
        unfold cfg_A10 cfg_EL0
        rw [encLeft_zero b7 L8, encLeft_d0_s0 L8, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
        execute 4
      · refine
          ⟨cfg_EL0 ((a9 + 1, b7) :: L8) [(0, 0), (0, 0)], ?_, Or.inl
            ⟨.EL0, (a9 + 1, b7) :: L8, [(0, 0), (0, 0)], rfl⟩⟩
        unfold cfg_A10 cfg_EL0
        rw [encLeft_succ a9 b7 L8, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
        execute 4
  · rcases a1 with _ | a4
    · rcases mod2_cases b2 with hb5_0 | hb5_1
      · refine ⟨cfg_E00 ((1, 0) :: L) R3, ?_, Or.inl ⟨.E00, (1, 0) :: L, R3, rfl⟩⟩
        unfold cfg_A10 cfg_E00
        rw [encRight_mod2 0 b2 R3, hb5_0, encRight_d0_s0 R3, encLeft_d1_s0 L]
        execute 2
      · refine ⟨cfg_A10 ((1, 0) :: L) R3, ?_, Or.inl ⟨.A10, (1, 0) :: L, R3, rfl⟩⟩
        unfold cfg_A10
        rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_d1_s0 L]
        execute 3
    · rcases a4 with _ | a10
      · rcases mod2_cases b2 with hb11_0 | hb11_1
        · refine
            ⟨cfg_EL0 ((0, 0) :: L) ((0, 0) :: (bumpHead R3)), ?_, Or.inl
              ⟨.EL0, (0, 0) :: L, (0, 0) :: (bumpHead R3), rfl⟩⟩
          unfold cfg_A10 cfg_EL0
          rw [encRight_succ 0 b2 R3, encRight_mod2 0 b2 R3, hb11_0, encRight_d0_s0 R3,
            encLeft_d0_s0 L, encRight_d0_s0 (bumpHead R3), ← encRight_cons_one R3]
          execute 10
        · refine
            ⟨cfg_EL0 ((0, 0) :: L) ((0, 0) :: (0, 0) :: R3), ?_, Or.inl
              ⟨.EL0, (0, 0) :: L, (0, 0) :: (0, 0) :: R3, rfl⟩⟩
          unfold cfg_A10 cfg_EL0
          rw [encRight_succ 0 b2 R3, encRight_mod2 0 b2 R3, hb11_1, encRight_d0_s1 R3,
            encLeft_d0_s0 L, encRight_d0_s0 ((0, 0) :: R3), encRight_d0_s0 R3]
          execute 10
      · refine
          ⟨cfg_EL0 ((2, 0) :: L) ((a10, b2) :: R3), ?_, Or.inl
            ⟨.EL0, (2, 0) :: L, (a10, b2) :: R3, rfl⟩⟩
        unfold cfg_A10 cfg_EL0
        rw [encRight_succ (a10 + 1) b2 R3, encRight_succ a10 b2 R3, encLeft_d2_s0 L]
        execute 2

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AL0 => exact mode_AL0_closed L R
  | DL0 => exact mode_DL0_closed L R
  | EL0 => exact mode_EL0_closed L R
  | E00 => exact mode_E00_closed L R
  | FL0 => exact mode_FL0_closed L R
  | A10 => exact mode_A10_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.EL0, [(2, 0)], [(0, 0), (0, 0)], ?_, by decide, ⟨(2, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_EL0
  rw [encLeft_d2_s0 [], encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
  execute 13


private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  simp [list_pow_succ]
private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_d0_s0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
    · rw [hb1, encRight_d0_s1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head a' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AL0 => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DL0 => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | EL0 => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | E00 => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | FL0 => exact ⟨F, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | A10 => exact ⟨A, .id [0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Non-Halting Mode Theorems, Dead/Halting-Branch Isolation, & Contractions
-- ============================================================================

private theorem mode_AL0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', (cfg_AL0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a5, b6⟩, R7⟩
    · refine ⟨.E00, [], [(0, 0), (0, 0)], ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_E00
      rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]; execute 4
    · rcases a5 with _ | a8
      · rcases mod2_cases b6 with hb9_0 | hb9_1
        · refine ⟨.E00, [(1, 0)], R7, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_E00
          rw [encRight_mod2 0 b6 R7, hb9_0, encRight_d0_s0 R7, encLeft_d1_s0 []]; execute 2
        · refine ⟨.A10, [(1, 0)], R7, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_A10
          rw [encRight_mod2 0 b6 R7, hb9_1, encRight_d0_s1 R7, encLeft_d1_s0 []]; execute 3
      · rcases a8 with _ | a10
        · rcases mod2_cases b6 with hb11_0 | hb11_1
          · refine ⟨.EL0, [(0, 0)], (0, 0) :: (bumpHead R7), ?_⟩
            dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
            rw [encRight_succ 0 b6 R7, encRight_mod2 0 b6 R7, hb11_0, encRight_d0_s0 R7,
              encLeft_d0_s0 [], encRight_d0_s0 (bumpHead R7), ← encRight_cons_one R7]
            execute 10
          · refine ⟨.EL0, [(0, 0)], (0, 0) :: (0, 0) :: R7, ?_⟩
            dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
            rw [encRight_succ 0 b6 R7, encRight_mod2 0 b6 R7, hb11_1, encRight_d0_s1 R7,
              encLeft_d0_s0 [], encRight_d0_s0 ((0, 0) :: R7), encRight_d0_s0 R7]
            execute 10
        · refine ⟨.EL0, [(2, 0)], (a10, b6) :: R7, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
          rw [encRight_succ (a10 + 1) b6 R7, encRight_succ a10 b6 R7, encLeft_d2_s0 []]; execute 2
  · rcases a1 with _ | a4
    · rcases R with _ | ⟨⟨a12, b13⟩, R14⟩
      · rcases L3 with _ | ⟨⟨a17, b18⟩, L19⟩
        · refine ⟨.E00, [], [(1, 0), (0, 0)], ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_E00
          rw [encLeft_zero b2 [], encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]; execute 6
        · rcases a17 with _ | a20
          · refine ⟨.EL0, (0, 0) :: L19, [(1, 0), (0, 0)], ?_⟩
            dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
            rw [encLeft_zero b2 (((0), b18) :: L19), encLeft_zero b18 L19, encLeft_d0_s0 L19,
              encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
            execute 6
          · refine ⟨.EL0, (a20 + 1, b18) :: L19, [(1, 0), (0, 0)], ?_⟩
            dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
            rw [encLeft_zero b2 (((a20 + 1), b18) :: L19), encLeft_succ a20 b18 L19,
              encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
            execute 6
      · rcases a12 with _ | a15
        · rcases mod2_cases b13 with hb16_0 | hb16_1
          · rcases R14 with _ | ⟨⟨a21, b22⟩, R23⟩
            · refine ⟨.DL0, (0, 0) :: L3, [(0, 0), (0, 0)], ?_⟩
              dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_DL0
              rw [encLeft_zero b2 L3, encRight_mod2 0 b13 [], hb16_0, encRight_d0_s0 [],
                encLeft_d0_s0 L3, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
              execute 6
            · rcases a21 with _ | a24
              · rcases mod2_cases b22 with hb25_0 | hb25_1
                · refine ⟨.E00, (3, 0) :: L3, R23, ?_⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_E00
                  rw [encLeft_zero b2 L3, encRight_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encRight_d0_s0 (((0), b22) :: R23), encRight_mod2 0 b22 R23, hb25_0,
                      encRight_d0_s0 R23, encLeft_d3_s0 L3]
                  execute 4
                · refine ⟨.A10, (3, 0) :: L3, R23, ?_⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_A10
                  rw [encLeft_zero b2 L3, encRight_mod2 0 b13 (((0), b22) :: R23),
                    hb16_0, encRight_d0_s0 (((0), b22) :: R23), encRight_mod2 0 b22 R23, hb25_1,
                      encRight_d0_s1 R23, encLeft_d3_s0 L3]
                  execute 5
              · rcases a24 with _ | a26
                · rcases mod2_cases b22 with hb27_0 | hb27_1
                  · refine ⟨.EL0, (2, 0) :: L3, (0, 0) :: (bumpHead R23), ?_⟩
                    dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
                    rw [encLeft_zero b2 L3, encRight_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encRight_d0_s0 ((((0) + 1), b22) :: R23), encRight_succ 0 b22 R23,
                        encRight_mod2 0 b22 R23, hb27_0, encRight_d0_s0 R23, encLeft_d2_s0 L3,
                          encRight_d0_s0 (bumpHead R23), ← encRight_cons_one R23]
                    execute 12
                  · refine ⟨.EL0, (2, 0) :: L3, (0, 0) :: (0, 0) :: R23, ?_⟩
                    dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
                    rw [encLeft_zero b2 L3, encRight_mod2 0 b13 ((((0) + 1), b22) :: R23), hb16_0,
                      encRight_d0_s0 ((((0) + 1), b22) :: R23), encRight_succ 0 b22 R23,
                        encRight_mod2 0 b22 R23, hb27_1, encRight_d0_s1 R23, encLeft_d2_s0 L3,
                          encRight_d0_s0 ((0, 0) :: R23), encRight_d0_s0 R23]
                    execute 12
                · refine ⟨.EL0, (4, 0) :: L3, (a26, b22) :: R23, ?_⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
                  rw [encLeft_zero b2 L3, encRight_mod2 0 b13 ((((a26 + 1) + 1), b22) :: R23),
                    hb16_0, encRight_d0_s0 ((((a26 + 1) + 1), b22) :: R23),
                      encRight_succ (a26 + 1) b22 R23, encRight_succ a26 b22 R23, encLeft_d4_s0 L3]
                  execute 4
          · refine ⟨.DL0, (0, 0) :: L3, (0, 0) :: (bumpHead R14), ?_⟩
            dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_DL0
            rw [encLeft_zero b2 L3, encRight_mod2 0 b13 R14, hb16_1, encRight_d0_s1 R14,
              encLeft_d0_s0 L3, encRight_d0_s0 (bumpHead R14), ← encRight_cons_one R14]
            execute 6
        · refine ⟨.AL0, (1, 0) :: L3, (a15, b13) :: R14, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0
          rw [encLeft_zero b2 L3, encRight_succ a15 b13 R14, encLeft_d1_s0 L3]; execute 1
    · rcases R with _ | ⟨⟨a28, b29⟩, R30⟩
      · rcases a4 with _ | a33
        · refine ⟨.DL0, (0, 0) :: L3, [(0, 0), (0, 0)], ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_DL0
          rw [encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 L3, encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 5
        · refine ⟨.DL0, (a33 + 1, b2) :: L3, [(0, 0), (0, 0)], ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_DL0
          rw [encLeft_succ (a33 + 1) b2 L3, encLeft_succ a33 b2 L3, encRight_d0_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 5
      · rcases a28 with _ | a31
        · rcases mod2_cases b29 with hb32_0 | hb32_1
          · rcases R30 with _ | ⟨⟨a34, b35⟩, R36⟩
            · refine ⟨.DL0, (a4 + 1, b2) :: L3, [(0, 0), (0, 0)], ?_⟩
              dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_DL0
              rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 [], hb32_0, encRight_d0_s0 [],
                encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
              execute 6
            · rcases a34 with _ | a37
              · rcases mod2_cases b35 with hb38_0 | hb38_1
                · refine ⟨.E00, (a4 + 1 + 1 + 1 + 1, b2) :: L3, R36, ?_⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_E00
                  rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encRight_d0_s0 (((0), b35) :: R36), encRight_mod2 0 b35 R36, hb38_0,
                      encRight_d0_s0 R36, encLeft_succ (a4 + 1 + 1 + 1) b2 L3,
                        encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3]
                  execute 4
                · refine ⟨.A10, (a4 + 1 + 1 + 1 + 1, b2) :: L3, R36, ?_⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_A10
                  rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 (((0), b35) :: R36), hb32_0,
                    encRight_d0_s0 (((0), b35) :: R36), encRight_mod2 0 b35 R36, hb38_1,
                      encRight_d0_s1 R36, encLeft_succ (a4 + 1 + 1 + 1) b2 L3,
                        encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3]
                  execute 5
              · rcases a37 with _ | a39
                · rcases mod2_cases b35 with hb40_0 | hb40_1
                  · refine ⟨.EL0, (a4 + 1 + 1 + 1, b2) :: L3, (0, 0) :: (bumpHead R36), ?_⟩
                    dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
                    rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encRight_d0_s0 ((((0) + 1), b35) :: R36), encRight_succ 0 b35 R36,
                        encRight_mod2 0 b35 R36, hb40_0, encRight_d0_s0 R36,
                          encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3,
                            encRight_d0_s0 (bumpHead R36), ← encRight_cons_one R36]
                    execute 12
                  · refine ⟨.EL0, (a4 + 1 + 1 + 1, b2) :: L3, (0, 0) :: (0, 0) :: R36, ?_⟩
                    dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
                    rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 ((((0) + 1), b35) :: R36),
                      hb32_0, encRight_d0_s0 ((((0) + 1), b35) :: R36), encRight_succ 0 b35 R36,
                        encRight_mod2 0 b35 R36, hb40_1, encRight_d0_s1 R36,
                          encLeft_succ (a4 + 1 + 1) b2 L3, encLeft_succ (a4 + 1) b2 L3,
                            encRight_d0_s0 ((0, 0) :: R36), encRight_d0_s0 R36]
                    execute 12
                · refine ⟨.EL0, (a4 + 1 + 1 + 1 + 1 + 1, b2) :: L3, (a39, b35) :: R36, ?_⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_EL0
                  rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 ((((a39 + 1) + 1), b35) :: R36),
                    hb32_0, encRight_d0_s0 ((((a39 + 1) + 1), b35) :: R36),
                      encRight_succ (a39 + 1) b35 R36, encRight_succ a39 b35 R36,
                        encLeft_succ (a4 + 1 + 1 + 1 + 1) b2 L3,
                          encLeft_succ (a4 + 1 + 1 + 1) b2 L3, encLeft_succ (a4 + 1 + 1) b2 L3,
                            encLeft_succ (a4 + 1) b2 L3]
                  execute 4
          · refine ⟨.DL0, (a4 + 1, b2) :: L3, (0, 0) :: (bumpHead R30), ?_⟩
            dsimp only [evalStackCfg]; unfold cfg_AL0 cfg_DL0
            rw [encLeft_succ a4 b2 L3, encRight_mod2 0 b29 R30, hb32_1, encRight_d0_s1 R30,
              encRight_d0_s0 (bumpHead R30), ← encRight_cons_one R30]
            execute 6
        · refine ⟨.AL0, (a4 + 1 + 1, b2) :: L3, (a31, b29) :: R30, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_AL0
          rw [encLeft_succ a4 b2 L3, encRight_succ a31 b29 R30, encLeft_succ (a4 + 1) b2 L3];
            execute 1

/-- Mode `DL0` is 100% halt-free for all stack configurations `(L, R)`. -/
private theorem mode_DL0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', (cfg_DL0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  rcases L with _ | ⟨⟨_ | _ | a9, b2⟩, L3⟩
  · refine ⟨.E00, [], bumpHead R, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_DL0 cfg_E00; rw [← encRight_cons_one R]; execute 1
  · rcases L3 with _ | ⟨⟨_ | a8, b6⟩, L7⟩
    · refine ⟨.E00, [], bumpHead (bumpHead R), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_DL0 cfg_E00
      rw [encLeft_zero b2 [], ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]; execute 2
    · refine ⟨.EL0, (0, 0) :: L7, bumpHead (bumpHead R), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_DL0 cfg_EL0
      rw [encLeft_zero b2 (((0), b6) :: L7), encLeft_zero b6 L7, encLeft_d0_s0 L7,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 2
    · refine ⟨.EL0, (a8 + 1, b6) :: L7, bumpHead (bumpHead R), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_DL0 cfg_EL0
      rw [encLeft_zero b2 (((a8 + 1), b6) :: L7), encLeft_succ a8 b6 L7,
        ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
      execute 2
  · refine ⟨.DL0, (0, 0) :: L3, bumpHead R, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_DL0
    rw [encLeft_succ 0 b2 L3, encLeft_zero b2 L3, encLeft_d0_s0 L3, ← encRight_cons_one R];
      execute 1
  · refine ⟨.DL0, (a9 + 1, b2) :: L3, bumpHead R, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_DL0
    rw [encLeft_succ (a9 + 1) b2 L3, encLeft_succ a9 b2 L3, ← encRight_cons_one R]; execute 1

/-- Mode `E00` is 100% halt-free for all stack configurations `(L, R)`. -/
private theorem mode_E00_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', (cfg_E00 L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  rcases R with _ | ⟨⟨_ | a4, b2⟩, R3⟩
  · refine ⟨.A10, L, [], ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_E00 cfg_A10; execute 1
  · rcases mod2_cases b2 with hb5_0 | hb5_1
    · rcases R3 with _ | ⟨⟨_ | _ | a15, b7⟩, R8⟩
      · rcases L with _ | ⟨⟨_ | a14, b12⟩, L13⟩
        · refine ⟨.E00, [], [(1, 0), (0, 0)], ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00
          rw [encRight_mod2 0 b2 [], hb5_0, encRight_d0_s0 [], encRight_d1_s0 [(0, 0)],
            encRight_d0_s0 []]
          execute 7
        · refine ⟨.EL0, (0, 0) :: L13, [(1, 0), (0, 0)], ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
          rw [encRight_mod2 0 b2 [], hb5_0, encRight_d0_s0 [], encLeft_zero b12 L13,
            encLeft_d0_s0 L13, encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
          execute 7
        · refine ⟨.EL0, (a14 + 1, b12) :: L13, [(1, 0), (0, 0)], ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
          rw [encRight_mod2 0 b2 [], hb5_0, encRight_d0_s0 [], encLeft_succ a14 b12 L13,
            encRight_d1_s0 [(0, 0)], encRight_d0_s0 []]
          execute 7
      · rcases mod2_cases b7 with hb10_0 | hb10_1
        · refine ⟨.E00, (2, 0) :: L, R8, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00
          rw [encRight_mod2 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
            encRight_mod2 0 b7 R8, hb10_0, encRight_d0_s0 R8, encLeft_d2_s0 L]
          execute 4
        · refine ⟨.A10, (2, 0) :: L, R8, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00 cfg_A10
          rw [encRight_mod2 0 b2 (((0), b7) :: R8), hb5_0, encRight_d0_s0 (((0), b7) :: R8),
            encRight_mod2 0 b7 R8, hb10_1, encRight_d0_s1 R8, encLeft_d2_s0 L]
          execute 5
      · rcases mod2_cases b7 with hb16_0 | hb16_1
        · refine ⟨.EL0, (1, 0) :: L, (0, 0) :: (bumpHead R8), ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
          rw [encRight_mod2 0 b2 ((((0) + 1), b7) :: R8), hb5_0,
            encRight_d0_s0 ((((0) + 1), b7) :: R8), encRight_succ 0 b7 R8, encRight_mod2 0 b7 R8,
              hb16_0, encRight_d0_s0 R8, encLeft_d1_s0 L, encRight_d0_s0 (bumpHead R8),
                ← encRight_cons_one R8]
          execute 12
        · refine ⟨.EL0, (1, 0) :: L, (0, 0) :: (0, 0) :: R8, ?_⟩
          dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
          rw [encRight_mod2 0 b2 ((((0) + 1), b7) :: R8), hb5_0,
            encRight_d0_s0 ((((0) + 1), b7) :: R8), encRight_succ 0 b7 R8, encRight_mod2 0 b7 R8,
              hb16_1, encRight_d0_s1 R8, encLeft_d1_s0 L, encRight_d0_s0 ((0, 0) :: R8),
                encRight_d0_s0 R8]
          execute 12
      · refine ⟨.EL0, (3, 0) :: L, (a15, b7) :: R8, ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
        rw [encRight_mod2 0 b2 ((((a15 + 1) + 1), b7) :: R8),
          hb5_0, encRight_d0_s0 ((((a15 + 1) + 1), b7) :: R8), encRight_succ (a15 + 1) b7 R8,
            encRight_succ a15 b7 R8, encLeft_d3_s0 L]
        execute 4
    · rcases L with _ | ⟨⟨_ | a20, b18⟩, L19⟩
      · refine ⟨.E00, [], (1, 0) :: (bumpHead R3), ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_E00
        rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encRight_d1_s0 (bumpHead R3),
          ← encRight_cons_one R3]
        execute 7
      · refine ⟨.EL0, (0, 0) :: L19, (1, 0) :: (bumpHead R3), ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
        rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_zero b18 L19,
          encLeft_d0_s0 L19, encRight_d1_s0 (bumpHead R3), ← encRight_cons_one R3]
        execute 7
      · refine ⟨.EL0, (a20 + 1, b18) :: L19, (1, 0) :: (bumpHead R3), ?_⟩
        dsimp only [evalStackCfg]; unfold cfg_E00 cfg_EL0
        rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_succ a20 b18 L19,
          encRight_d1_s0 (bumpHead R3), ← encRight_cons_one R3]
        execute 7
  · refine ⟨.AL0, (0, 0) :: L, (a4, b2) :: R3, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_E00 cfg_AL0
    rw [encRight_succ a4 b2 R3, encLeft_d0_s0 L]; execute 1

/-- Mode `A10` is 100% halt-free for all stack configurations `(L, R)`. -/
private theorem mode_A10_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', (cfg_A10 L R) [target_tm]⊢⁺ evalStackCfg m' L' R' := by
  rcases R with _ | ⟨⟨_ | _ | a10, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨_ | a9, b7⟩, L8⟩
    · refine ⟨.E00, [], [(0, 0), (0, 0)], ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10 cfg_E00
      rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]; execute 4
    · refine ⟨.EL0, (0, 0) :: L8, [(0, 0), (0, 0)], ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10 cfg_EL0
      rw [encLeft_zero b7 L8, encLeft_d0_s0 L8, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []];
        execute 4
    · refine ⟨.EL0, (a9 + 1, b7) :: L8, [(0, 0), (0, 0)], ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10 cfg_EL0
      rw [encLeft_succ a9 b7 L8, encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]; execute 4
  · rcases mod2_cases b2 with hb5_0 | hb5_1
    · refine ⟨.E00, (1, 0) :: L, R3, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10 cfg_E00
      rw [encRight_mod2 0 b2 R3, hb5_0, encRight_d0_s0 R3, encLeft_d1_s0 L]
      execute 2
    · refine ⟨.A10, (1, 0) :: L, R3, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10
      rw [encRight_mod2 0 b2 R3, hb5_1, encRight_d0_s1 R3, encLeft_d1_s0 L]
      execute 3
  · rcases mod2_cases b2 with hb11_0 | hb11_1
    · refine ⟨.EL0, (0, 0) :: L, (0, 0) :: (bumpHead R3), ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10 cfg_EL0
      rw [encRight_succ 0 b2 R3, encRight_mod2 0 b2 R3, hb11_0, encRight_d0_s0 R3, encLeft_d0_s0 L,
        encRight_d0_s0 (bumpHead R3), ← encRight_cons_one R3]
      execute 10
    · refine ⟨.EL0, (0, 0) :: L, (0, 0) :: (0, 0) :: R3, ?_⟩
      dsimp only [evalStackCfg]; unfold cfg_A10 cfg_EL0
      rw [encRight_succ 0 b2 R3, encRight_mod2 0 b2 R3, hb11_1, encRight_d0_s1 R3, encLeft_d0_s0 L,
        encRight_d0_s0 ((0, 0) :: R3), encRight_d0_s0 R3]
      execute 10
  · refine ⟨.EL0, (2, 0) :: L, (a10, b2) :: R3, ?_⟩
    dsimp only [evalStackCfg]; unfold cfg_A10 cfg_EL0
    rw [encRight_succ (a10 + 1) b2 R3, encRight_succ a10 b2 R3, encLeft_d2_s0 L]; execute 2

/-- In Mode `FL0`, `L = (a + 1, b) :: L'` is non-halting, transitioning to `E00 ((a, b') :: L')
  R`. -/
private theorem mode_FL0_nonhalting_of_succ (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ L', (cfg_FL0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_E00 L' R := by
  rcases a with _ | a19
  · refine ⟨(0, 0) :: L, ?_⟩
    unfold cfg_FL0 cfg_E00; rw [encLeft_succ 0 b L, encLeft_zero b L, encLeft_d0_s0 L]; execute 2
  · refine ⟨(a19 + 1, b) :: L, ?_⟩
    unfold cfg_FL0 cfg_E00; rw [encLeft_succ (a19 + 1) b L, encLeft_succ a19 b L]; execute 2

/-- In Mode `EL0`, `L = (0, b) :: L'` is non-halting, transitioning to `FL0`. -/
private theorem mode_EL0_nonhalting_of_zero (b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ L', (cfg_EL0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_FL0 L' ((0, 0) :: R) := by
  rcases L with _ | ⟨⟨_ | a20, b18⟩, L19⟩
  · refine ⟨[], ?_⟩
    unfold cfg_EL0 cfg_FL0; rw [encLeft_zero b [], encRight_d0_s0 R]; execute 2
  · refine ⟨(0, 0) :: L19, ?_⟩
    unfold cfg_EL0 cfg_FL0
    rw [encLeft_zero b (((0), b18) :: L19), encLeft_zero b18 L19, encLeft_d0_s0 L19,
      encRight_d0_s0 R]; execute 2
  · refine ⟨(a20 + 1, b18) :: L19, ?_⟩
    unfold cfg_EL0 cfg_FL0
    rw [encLeft_zero b (((a20 + 1), b18) :: L19), encLeft_succ a20 b18 L19, encRight_d0_s0 R];
      execute 2

/-- In Mode `EL0`, `L = (a + 2, b) :: L'` is non-halting, transitioning to `A10`. -/
private theorem mode_EL0_nonhalting_of_add_two (a b : ℕ) (L R : List (ℕ × ℕ)) :
    ∃ L', (cfg_EL0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_A10 L' R := by
  rcases a with _ | a36
  · refine ⟨(0, 0) :: L, ?_⟩
    unfold cfg_EL0 cfg_A10;
      rw [encLeft_succ ((0) + 1) b L, encLeft_succ 0 b L, encLeft_zero b L, encLeft_d0_s0 L];
        execute 4
  · refine ⟨(a36 + 1, b) :: L, ?_⟩
    unfold cfg_EL0 cfg_A10;
      rw [encLeft_succ ((a36 + 1) + 1) b L, encLeft_succ (a36 + 1) b L, encLeft_succ a36 b L];
        execute 4

/-- 1-step `AL0` transfer: `AL0 ((a + 1, b) :: L) ((d + 1, c) :: R) ⊢⁺ AL0 ((a + 2, b) :: L) ((d, c)
  :: R)`. -/
private theorem al0_step (a b d c : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL0 ((a + 1, b) :: L) ((d + 1, c) :: R)) [target_tm]⊢⁺
    cfg_AL0 ((a + 2, b) :: L) ((d, c) :: R) := by
  unfold cfg_AL0
  rw [encLeft_succ a b L, encRight_succ d c R, encLeft_succ (a + 1) b L]
  execute 1

/-- 2-step `AL0` contraction: `AL0 ((a + 1, b) :: L) ((d + 2, c) :: R) ⊢⁺ AL0 ((a + 3, b) :: L) ((d,
  c) :: R)`. -/
private theorem al0_two_steps (a b d c : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL0 ((a + 1, b) :: L) ((d + 2, c) :: R)) [target_tm]⊢⁺
    cfg_AL0 ((a + 3, b) :: L) ((d, c) :: R) :=
  stepPlus_trans (al0_step a b (d + 1) c L R) (al0_step (a + 1) b d c L R)

/-- 1-step `DL0` decrement: `DL0 ((a + 1, b) :: L) R ⊢⁺ DL0 ((a, b) :: L) (bumpHead R)`. -/
private theorem dl0_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_DL0 ((a, b) :: L) (bumpHead R) := by
  rcases a with _ | a9
  · unfold cfg_DL0
    rw [encLeft_succ 0 b L, encLeft_zero b L, ← encRight_cons_one R]; execute 1
  · unfold cfg_DL0
    rw [encLeft_succ (a9 + 1) b L, encLeft_succ a9 b L, ← encRight_cons_one R]
    execute 1

/-- 2-step `DL0` contraction: `DL0 ((a + 2, b) :: L) R ⊢⁺ DL0 ((a, b) :: L) (bumpHead (bumpHead
  R))`. -/
private theorem dl0_two_steps (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_DL0 ((a, b) :: L) (bumpHead (bumpHead R)) :=
  stepPlus_trans (dl0_step (a + 1) b L R) (dl0_step a b L (bumpHead R))

/-- 1-step `FL0 []` bouncer: `FL0 [] R ⊢⁺ FL0 [] (bumpHead R)`. -/
private theorem fl0_nil_step (R : List (ℕ × ℕ)) :
    (cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead R) := by
  unfold cfg_FL0; rw [← encRight_cons_one R]; execute 1

/-- 2-step `FL0 []` bouncer contraction: `FL0 [] R ⊢⁺ FL0 [] (bumpHead (bumpHead R))`. -/
private theorem fl0_nil_two_steps (R : List (ℕ × ℕ)) :
    (cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead (bumpHead R)) :=
  stepPlus_trans (fl0_nil_step R) (fl0_nil_step (bumpHead R))

/-- Every block on `encLeft` in `` has canonical separator `b = 0` (`maxSepL = 1`). -/
private def AllLeftSepZero : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, b) :: L => b = 0 ∧ AllLeftSepZero L

/-- Step-closed invariant for ``. -/
private def Inv437 (_m : StackMode) (L _R : List (ℕ × ℕ)) : Prop :=
  AllLeftSepZero L

private theorem init_reaches_inv437 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .EL0 [] [(0, 0), (0, 0)]) ∧
      Inv437 .EL0 [] [(0, 0), (0, 0)] := by
  refine ⟨?_, trivial⟩
  have hL : encLeft [] = default := rfl
  have hR : encRight [(0, 0),
    (0, 0)] = (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default := rfl
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_EL0
  rw [hL, hR]
  execute 4

/-- Explicit 2-step halting from `cfg_FL0 [(0, b2)] R`: halts on state `C`, symbol `0`. -/
private theorem mode_FL0_singleton_zero_halt (b2 : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FL0 [(0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_FL0
  rw [encLeft_zero b2 []]
  execute 2

/-- Explicit 3-step halting from `cfg_EL0 [(1, b2)] R`: halts on state `C`, symbol `0`. -/
private theorem mode_EL0_singleton_one_halt (b2 : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL0 [(1, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_EL0
  rw [encLeft_succ 0 b2 [], encLeft_zero b2 []]
  execute 3

/-- Explicit 4-step preimage halting from `cfg_EL0 [(0, b1), (0, b2)] R`:
 steps in 2 steps to `cfg_FL0 [(0, 0)] ((0, 0) :: R)` and then halts in 2 more steps. -/
private theorem preimage_EL0_two_zeros_halt (b1 b2 : ℕ) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL0 [(0, b1), (0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_EL0 [(0, b1), (0, b2)] R) [target_tm]⊢⁺ cfg_FL0 [(0, 0)] ((0, 0) :: R) := by
    unfold cfg_EL0 cfg_FL0
    rw [encLeft_zero b1 [(0, b2)], encLeft_zero b2 [], encLeft_d0_s0 [], encRight_d0_s0 R]
    execute 2
  obtain ⟨cfg', h2, hhalt⟩ := mode_FL0_singleton_zero_halt 0 ((0, 0) :: R)
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

/-- Constructive counterexample showing that `Inv437` alone does not prevent halting in `FL0`:
 `evalStackCfg .FL0 [(0, 0)] []` satisfies `Inv437 .FL0 [(0, 0)] []` and halts in 2 steps. -/
private theorem counterexample_inv437_FL0_singleton_zero_halts :
    Inv437 .FL0 [(0, 0)] [] ∧
    ∃ cfg', ((evalStackCfg .FL0 [(0, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone :=
  ⟨⟨rfl, trivial⟩, mode_FL0_singleton_zero_halt 0 []⟩

/-- Constructive counterexample showing that `Inv437` alone does not prevent halting in `EL0`:
 `evalStackCfg .EL0 [(1, 0)] []` satisfies `Inv437 .EL0 [(1, 0)] []` and halts in 3 steps. -/
private theorem counterexample_inv437_EL0_singleton_one_halts :
    Inv437 .EL0 [(1, 0)] [] ∧
    ∃ cfg', ((evalStackCfg .EL0 [(1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone :=
  ⟨⟨rfl, trivial⟩, mode_EL0_singleton_one_halt 0 []⟩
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
  refine Or.inr ⟨.A10, .E00, (0, 0), id, fun L => (1, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, id]
  show (cfg_A10 L ((0, 0) :: z :: R)) [target_tm]⊢⁺ cfg_E00 ((1, 0) :: L) (z :: R)
  unfold cfg_A10 cfg_E00
  rw [encRight_mod2 0 0 (z :: R), show (0 : ℕ) % 2 = 0 from rfl, encRight_d0_s0 (z :: R),
    encLeft_d1_s0 L]
  execute 2

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.AL0, .DL0, .EL0, .E00, .FL0, .A10], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB
