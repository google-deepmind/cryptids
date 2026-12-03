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
# Busy Beaver Holdout `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`.

Symmetric `(2, 2)` bounded-digit (`d <= 7`) pair-stack counter closed under 2-step sweep
contractions (`al_n_n_ge1_s0_step`, `al_n_n_ge2_s0_two_steps`, `cb_n_n_al_ge2_s0_two_steps`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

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
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 2;
-- right: stride 1, offset 1, maxSep 2)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d0_s1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d2_s0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d2_s1 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_s1 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      1) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_cons (n a b : ℕ) (L : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encLeft ((a, b) :: L) = encLeft ((a + n, b) :: L) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih];
      rw [← Nat.add_assoc, encLeft_succ]

private theorem encRight_mod2 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (1 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +> ((0 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_s1 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      1) :: R) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_cons (n a b : ℕ) (R : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encRight ((a, b) :: R) = encRight ((a + n, b) :: R) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih];
      rw [← Nat.add_assoc, encRight_succ]

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

private theorem encLeft_bumpN (n : ℕ) (L : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encLeft L = encLeft (bumpN n L) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih,
      bumpN, encLeft_cons_one]

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b R').symm

private theorem encRight_bumpN (n : ℕ) (R : List (ℕ × ℕ)) :
    (([1] : List (Fin 2)) ^ n) +> encRight R = encRight (bumpN n R) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons, ih,
      bumpN, encRight_cons_one]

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

private def cfg_CL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_DR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> (encRight R)

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_AL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_CB_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private inductive StackMode
  | CL_n_n
  | DR_n_n
  | BR_n_n
  | AL_n_n
  | CB_n_n
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .CL_n_n, L, R => cfg_CL_n_n L R
  | .DR_n_n, L, R => cfg_DR_n_n L R
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .AL_n_n, L, R => cfg_AL_n_n L R
  | .CB_n_n, L, R => cfg_CB_n_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_CL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a7, b8⟩, R9⟩
    · refine ⟨cfg_CB_n_n [(1, 0)] [], ?_, Or.inl ⟨.CB_n_n, [(1, 0)], [], rfl⟩⟩
      unfold cfg_CL_n_n cfg_CB_n_n
      rw [encLeft_d1_s0 []]
      iterate 3 step
      finish
    · rcases mod2_cases b8 with hb10_0 | hb10_1
      · rcases a7 with _ | a13
        · refine
            ⟨cfg_DR_n_n [(0, 0)] ((0, 1) :: R9), ?_, Or.inl ⟨.DR_n_n, [(0, 0)], (0, 1) :: R9, rfl⟩⟩
          unfold cfg_CL_n_n cfg_DR_n_n
          rw [encRight_mod2 0 b8 R9, hb10_0, encRight_d0_s0 R9, encLeft_d0_s0 [], encRight_d0_s1 R9]
          iterate 4 step
          finish
        · refine
            ⟨cfg_CL_n_n [(2, 0)] ((a13, 0) :: R9), ?_, Or.inl
              ⟨.CL_n_n, [(2, 0)], (a13, 0) :: R9, rfl⟩⟩
          unfold cfg_CL_n_n
          rw [encRight_mod2 (a13 + 1) b8 R9, hb10_0, encRight_succ a13 0 R9, encRight_run_s0 a13 R9,
            encLeft_d2_s0 []]
          iterate 3 step
          finish
      · rcases a7 with _ | a14
        · refine ⟨cfg_CB_n_n [(1, 1), (0, 0)] R9, ?_, Or.inl ⟨.CB_n_n, [(1, 1), (0, 0)], R9, rfl⟩⟩
          unfold cfg_CL_n_n cfg_CB_n_n
          rw [encRight_mod2 0 b8 R9, hb10_1, encRight_d0_s1 R9, encLeft_d1_s1 [(0, 0)],
            encLeft_d0_s0 []]
          iterate 11 step
          finish
        · refine
            ⟨cfg_CL_n_n [(2, 0)] ((a14, 1) :: R9), ?_, Or.inl
              ⟨.CL_n_n, [(2, 0)], (a14, 1) :: R9, rfl⟩⟩
          unfold cfg_CL_n_n
          rw [encRight_mod2 (a14 + 1) b8 R9, hb10_1, encRight_succ a14 1 R9, encRight_run_s1 a14 R9,
            encLeft_d2_s0 []]
          iterate 3 step
          finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a15
      · rcases R with _ | ⟨⟨a16, b17⟩, R18⟩
        · refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> encLeft L3, default⟩⟩, ?_, Or.inr rfl⟩
          unfold cfg_CL_n_n
          rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3]
          iterate 3 step
          finish
        · rcases mod2_cases b17 with hb19_0 | hb19_1
          · rcases a16 with _ | a22
            · rcases R18 with _ | ⟨⟨a23, b24⟩, R25⟩
              · refine
                  ⟨cfg_BR_n_n ((0, 1) :: bumpHead L3) [], ?_, Or.inl
                    ⟨.BR_n_n, (0, 1) :: bumpHead L3, [], rfl⟩⟩
                unfold cfg_CL_n_n cfg_BR_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, encRight_mod2 0 b17 [], hb19_0,
                  encRight_d0_s0 [], encLeft_d0_s1 (bumpHead L3), ← encLeft_cons_one L3]
                iterate 5 step
                finish
              · rcases mod2_cases b24 with hb26_0 | hb26_1
                · refine
                    ⟨cfg_BR_n_n ((0, 1) :: bumpHead L3) ((a23, 0) :: R25), ?_, Or.inl
                      ⟨.BR_n_n, (0, 1) :: bumpHead L3, (a23, 0) :: R25, rfl⟩⟩
                  unfold cfg_CL_n_n cfg_BR_n_n
                  rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                    encRight_mod2 0 b17 ((a23, b24) :: R25), hb19_0,
                      encRight_d0_s0 ((a23, b24) :: R25), encRight_mod2 a23 b24 R25, hb26_0,
                        encRight_run_s0 a23 R25, encLeft_d0_s1 (bumpHead L3), ← encLeft_cons_one L3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_BR_n_n ((0, 1) :: bumpHead L3) ((a23, 1) :: R25), ?_, Or.inl
                      ⟨.BR_n_n, (0, 1) :: bumpHead L3, (a23, 1) :: R25, rfl⟩⟩
                  unfold cfg_CL_n_n cfg_BR_n_n
                  rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                    encRight_mod2 0 b17 ((a23, b24) :: R25), hb19_0,
                      encRight_d0_s0 ((a23, b24) :: R25), encRight_mod2 a23 b24 R25, hb26_1,
                        encRight_run_s1 a23 R25, encLeft_d0_s1 (bumpHead L3), ← encLeft_cons_one L3]
                  iterate 5 step
                  finish
            · rcases a22 with _ | a29
              · refine
                  ⟨cfg_BR_n_n ((0, 0) :: bumpHead L3) ((0, 0) :: R18), ?_, Or.inl
                    ⟨.BR_n_n, (0, 0) :: bumpHead L3, (0, 0) :: R18, rfl⟩⟩
                unfold cfg_CL_n_n cfg_BR_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, encRight_mod2 ((0) + 1) b17 R18,
                  hb19_0, encRight_d1_s0 R18, encLeft_d0_s0 (bumpHead L3), ← encLeft_cons_one L3,
                    encRight_d0_s0 R18]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_n ((0, 1) :: bumpHead L3) ((a29, 0) :: R18), ?_, Or.inl
                    ⟨.AL_n_n, (0, 1) :: bumpHead L3, (a29, 0) :: R18, rfl⟩⟩
                unfold cfg_CL_n_n cfg_AL_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                  encRight_mod2 ((a29 + 1) + 1) b17 R18, hb19_0, encRight_succ (a29 + 1) 0 R18,
                    encRight_succ a29 0 R18, encRight_run_s0 a29 R18, encLeft_d0_s1 (bumpHead L3),
                      ← encLeft_cons_one L3]
                iterate 4 step
                finish
          · rcases a16 with _ | a30
            · rcases R18 with _ | ⟨⟨a31, b32⟩, R33⟩
              · refine
                  ⟨cfg_CB_n_n ((1, 1) :: bumpHead L3) [], ?_, Or.inl
                    ⟨.CB_n_n, (1, 1) :: bumpHead L3, [], rfl⟩⟩
                unfold cfg_CL_n_n cfg_CB_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, encRight_mod2 0 b17 [], hb19_1,
                  encRight_d0_s1 [], encLeft_d1_s1 (bumpHead L3), ← encLeft_cons_one L3]
                iterate 6 step
                finish
              · rcases mod2_cases b32 with hb34_0 | hb34_1
                · rcases a31 with _ | a37
                  · refine
                      ⟨cfg_DR_n_n ((0, 1) :: bumpHead L3) ((0, 1) :: R33), ?_, Or.inl
                        ⟨.DR_n_n, (0, 1) :: bumpHead L3, (0, 1) :: R33, rfl⟩⟩
                    unfold cfg_CL_n_n cfg_DR_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                      encRight_mod2 0 b17 (((0), b32) :: R33),
                        hb19_1, encRight_d0_s1 (((0), b32) :: R33), encRight_mod2 0 b32 R33,
                          hb34_0, encRight_d0_s0 R33, encLeft_d0_s1 (bumpHead L3),
                            ← encLeft_cons_one L3, encRight_d0_s1 R33]
                    iterate 7 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 1) :: bumpHead L3) ((a37, 0) :: R33), ?_, Or.inl
                        ⟨.CL_n_n, (2, 1) :: bumpHead L3, (a37, 0) :: R33, rfl⟩⟩
                    unfold cfg_CL_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                      encRight_mod2 0 b17 (((a37 + 1), b32) :: R33), hb19_1,
                        encRight_d0_s1 (((a37 + 1), b32) :: R33), encRight_mod2 (a37 + 1) b32 R33,
                          hb34_0, encRight_succ a37 0 R33, encRight_run_s0 a37 R33,
                            encLeft_d2_s1 (bumpHead L3), ← encLeft_cons_one L3]
                    iterate 6 step
                    finish
                · rcases a31 with _ | a38
                  · refine
                      ⟨cfg_CB_n_n ((1, 1) :: (0, 0) :: bumpHead L3) R33, ?_, Or.inl
                        ⟨.CB_n_n, (1, 1) :: (0, 0) :: bumpHead L3, R33, rfl⟩⟩
                    unfold cfg_CL_n_n cfg_CB_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                      encRight_mod2 0 b17 (((0), b32) :: R33),
                        hb19_1, encRight_d0_s1 (((0), b32) :: R33), encRight_mod2 0 b32 R33,
                          hb34_1, encRight_d0_s1 R33, encLeft_d1_s1 ((0, 0) :: bumpHead L3),
                            encLeft_d0_s0 (bumpHead L3), ← encLeft_cons_one L3]
                    iterate 14 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 1) :: bumpHead L3) ((a38, 1) :: R33), ?_, Or.inl
                        ⟨.CL_n_n, (2, 1) :: bumpHead L3, (a38, 1) :: R33, rfl⟩⟩
                    unfold cfg_CL_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                      encRight_mod2 0 b17 (((a38 + 1), b32) :: R33), hb19_1,
                        encRight_d0_s1 (((a38 + 1), b32) :: R33), encRight_mod2 (a38 + 1) b32 R33,
                          hb34_1, encRight_succ a38 1 R33, encRight_run_s1 a38 R33,
                            encLeft_d2_s1 (bumpHead L3), ← encLeft_cons_one L3]
                    iterate 6 step
                    finish
            · rcases a30 with _ | a39
              · refine
                  ⟨cfg_BR_n_n ((0, 0) :: bumpHead L3) ((0, 1) :: R18), ?_, Or.inl
                    ⟨.BR_n_n, (0, 0) :: bumpHead L3, (0, 1) :: R18, rfl⟩⟩
                unfold cfg_CL_n_n cfg_BR_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, encRight_mod2 ((0) + 1) b17 R18,
                  hb19_1, encRight_d1_s1 R18, encLeft_d0_s0 (bumpHead L3), ← encLeft_cons_one L3,
                    encRight_d0_s1 R18]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_n ((0, 1) :: bumpHead L3) ((a39, 1) :: R18), ?_, Or.inl
                    ⟨.AL_n_n, (0, 1) :: bumpHead L3, (a39, 1) :: R18, rfl⟩⟩
                unfold cfg_CL_n_n cfg_AL_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3,
                  encRight_mod2 ((a39 + 1) + 1) b17 R18, hb19_1, encRight_succ (a39 + 1) 1 R18,
                    encRight_succ a39 1 R18, encRight_run_s1 a39 R18, encLeft_d0_s1 (bumpHead L3),
                      ← encLeft_cons_one L3]
                iterate 4 step
                finish
      · rcases a15 with _ | a40
        · refine ⟨cfg_CB_n_n L3 ((0, 0) :: R), ?_, Or.inl ⟨.CB_n_n, L3, (0, 0) :: R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_CB_n_n
          rw [encLeft_mod2 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, encRight_d0_s0 R]
          iterate 2 step
          finish
        · refine
            ⟨cfg_DR_n_n ((a40, 0) :: L3) ((0, 0) :: R), ?_, Or.inl
              ⟨.DR_n_n, (a40, 0) :: L3, (0, 0) :: R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_DR_n_n
          rw [encLeft_mod2 ((a40 + 1) + 1) b2 L3, hb4_0, encLeft_succ (a40 + 1) 0 L3,
            encLeft_succ a40 0 L3, encLeft_run_s0 a40 L3, encRight_d0_s0 R]
          iterate 1 step
          finish
    · rcases a1 with _ | a41
      · rcases R with _ | ⟨⟨a42, b43⟩, R44⟩
        · refine
            ⟨⟨some F,
              ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L3, default⟩⟩,
                ?_, Or.inr rfl⟩
          unfold cfg_CL_n_n
          rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3]
          iterate 3 step
          finish
        · rcases mod2_cases b43 with hb45_0 | hb45_1
          · rcases a42 with _ | a48
            · rcases R44 with _ | ⟨⟨a49, b50⟩, R51⟩
              · refine
                  ⟨cfg_BR_n_n ((0, 1) :: (0, 0) :: L3) [], ?_, Or.inl
                    ⟨.BR_n_n, (0, 1) :: (0, 0) :: L3, [], rfl⟩⟩
                unfold cfg_CL_n_n cfg_BR_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 0 b43 [], hb45_0,
                  encRight_d0_s0 [], encLeft_d0_s1 ((0, 0) :: L3), encLeft_d0_s0 L3]
                iterate 5 step
                finish
              · rcases mod2_cases b50 with hb52_0 | hb52_1
                · refine
                    ⟨cfg_BR_n_n ((0, 1) :: (0, 0) :: L3) ((a49, 0) :: R51), ?_, Or.inl
                      ⟨.BR_n_n, (0, 1) :: (0, 0) :: L3, (a49, 0) :: R51, rfl⟩⟩
                  unfold cfg_CL_n_n cfg_BR_n_n
                  rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                    encRight_mod2 0 b43 ((a49, b50) :: R51), hb45_0,
                      encRight_d0_s0 ((a49, b50) :: R51), encRight_mod2 a49 b50 R51, hb52_0,
                        encRight_run_s0 a49 R51, encLeft_d0_s1 ((0, 0) :: L3), encLeft_d0_s0 L3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_BR_n_n ((0, 1) :: (0, 0) :: L3) ((a49, 1) :: R51), ?_, Or.inl
                      ⟨.BR_n_n, (0, 1) :: (0, 0) :: L3, (a49, 1) :: R51, rfl⟩⟩
                  unfold cfg_CL_n_n cfg_BR_n_n
                  rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                    encRight_mod2 0 b43 ((a49, b50) :: R51), hb45_0,
                      encRight_d0_s0 ((a49, b50) :: R51), encRight_mod2 a49 b50 R51, hb52_1,
                        encRight_run_s1 a49 R51, encLeft_d0_s1 ((0, 0) :: L3), encLeft_d0_s0 L3]
                  iterate 5 step
                  finish
            · rcases a48 with _ | a55
              · refine
                  ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: L3) ((0, 0) :: R44), ?_, Or.inl
                    ⟨.BR_n_n, (0, 0) :: (0, 0) :: L3, (0, 0) :: R44, rfl⟩⟩
                unfold cfg_CL_n_n cfg_BR_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 ((0) + 1) b43 R44,
                  hb45_0, encRight_d1_s0 R44, encLeft_d0_s0 ((0, 0) :: L3), encLeft_d0_s0 L3,
                    encRight_d0_s0 R44]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_n ((0, 1) :: (0, 0) :: L3) ((a55, 0) :: R44), ?_, Or.inl
                    ⟨.AL_n_n, (0, 1) :: (0, 0) :: L3, (a55, 0) :: R44, rfl⟩⟩
                unfold cfg_CL_n_n cfg_AL_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                  encRight_mod2 ((a55 + 1) + 1) b43 R44, hb45_0, encRight_succ (a55 + 1) 0 R44,
                    encRight_succ a55 0 R44, encRight_run_s0 a55 R44, encLeft_d0_s1 ((0, 0) :: L3),
                      encLeft_d0_s0 L3]
                iterate 4 step
                finish
          · rcases a42 with _ | a56
            · rcases R44 with _ | ⟨⟨a57, b58⟩, R59⟩
              · refine
                  ⟨cfg_CB_n_n ((1, 1) :: (0, 0) :: L3) [], ?_, Or.inl
                    ⟨.CB_n_n, (1, 1) :: (0, 0) :: L3, [], rfl⟩⟩
                unfold cfg_CL_n_n cfg_CB_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 0 b43 [], hb45_1,
                  encRight_d0_s1 [], encLeft_d1_s1 ((0, 0) :: L3), encLeft_d0_s0 L3]
                iterate 6 step
                finish
              · rcases mod2_cases b58 with hb60_0 | hb60_1
                · rcases a57 with _ | a63
                  · refine
                      ⟨cfg_DR_n_n ((0, 1) :: (0, 0) :: L3) ((0, 1) :: R59), ?_, Or.inl
                        ⟨.DR_n_n, (0, 1) :: (0, 0) :: L3, (0, 1) :: R59, rfl⟩⟩
                    unfold cfg_CL_n_n cfg_DR_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                      encRight_mod2 0 b43 (((0), b58) :: R59),
                        hb45_1, encRight_d0_s1 (((0), b58) :: R59), encRight_mod2 0 b58 R59,
                          hb60_0, encRight_d0_s0 R59, encLeft_d0_s1 ((0, 0) :: L3),
                            encLeft_d0_s0 L3, encRight_d0_s1 R59]
                    iterate 7 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 1) :: (0, 0) :: L3) ((a63, 0) :: R59), ?_, Or.inl
                        ⟨.CL_n_n, (2, 1) :: (0, 0) :: L3, (a63, 0) :: R59, rfl⟩⟩
                    unfold cfg_CL_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                      encRight_mod2 0 b43 (((a63 + 1), b58) :: R59), hb45_1,
                        encRight_d0_s1 (((a63 + 1), b58) :: R59), encRight_mod2 (a63 + 1) b58 R59,
                          hb60_0, encRight_succ a63 0 R59, encRight_run_s0 a63 R59,
                            encLeft_d2_s1 ((0, 0) :: L3), encLeft_d0_s0 L3]
                    iterate 6 step
                    finish
                · rcases a57 with _ | a64
                  · refine
                      ⟨cfg_CB_n_n ((1, 1) :: (0, 0) :: (0, 0) :: L3) R59, ?_, Or.inl
                        ⟨.CB_n_n, (1, 1) :: (0, 0) :: (0, 0) :: L3, R59, rfl⟩⟩
                    unfold cfg_CL_n_n cfg_CB_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                      encRight_mod2 0 b43 (((0), b58) :: R59),
                        hb45_1, encRight_d0_s1 (((0), b58) :: R59), encRight_mod2 0 b58 R59,
                          hb60_1, encRight_d0_s1 R59, encLeft_d1_s1 ((0, 0) :: (0, 0) :: L3),
                            encLeft_d0_s0 ((0, 0) :: L3), encLeft_d0_s0 L3]
                    iterate 14 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 1) :: (0, 0) :: L3) ((a64, 1) :: R59), ?_, Or.inl
                        ⟨.CL_n_n, (2, 1) :: (0, 0) :: L3, (a64, 1) :: R59, rfl⟩⟩
                    unfold cfg_CL_n_n
                    rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                      encRight_mod2 0 b43 (((a64 + 1), b58) :: R59), hb45_1,
                        encRight_d0_s1 (((a64 + 1), b58) :: R59), encRight_mod2 (a64 + 1) b58 R59,
                          hb60_1, encRight_succ a64 1 R59, encRight_run_s1 a64 R59,
                            encLeft_d2_s1 ((0, 0) :: L3), encLeft_d0_s0 L3]
                    iterate 6 step
                    finish
            · rcases a56 with _ | a65
              · refine
                  ⟨cfg_BR_n_n ((0, 0) :: (0, 0) :: L3) ((0, 1) :: R44), ?_, Or.inl
                    ⟨.BR_n_n, (0, 0) :: (0, 0) :: L3, (0, 1) :: R44, rfl⟩⟩
                unfold cfg_CL_n_n cfg_BR_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 ((0) + 1) b43 R44,
                  hb45_1, encRight_d1_s1 R44, encLeft_d0_s0 ((0, 0) :: L3), encLeft_d0_s0 L3,
                    encRight_d0_s1 R44]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_n ((0, 1) :: (0, 0) :: L3) ((a65, 1) :: R44), ?_, Or.inl
                    ⟨.AL_n_n, (0, 1) :: (0, 0) :: L3, (a65, 1) :: R44, rfl⟩⟩
                unfold cfg_CL_n_n cfg_AL_n_n
                rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
                  encRight_mod2 ((a65 + 1) + 1) b43 R44, hb45_1, encRight_succ (a65 + 1) 1 R44,
                    encRight_succ a65 1 R44, encRight_run_s1 a65 R44, encLeft_d0_s1 ((0, 0) :: L3),
                      encLeft_d0_s0 L3]
                iterate 4 step
                finish
      · rcases a41 with _ | a66
        · refine
            ⟨cfg_DR_n_n (bumpHead L3) ((0, 1) :: R), ?_, Or.inl
              ⟨.DR_n_n, bumpHead L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_DR_n_n
          rw [encLeft_mod2 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3, ← encLeft_cons_one L3,
            encRight_d0_s1 R]
          iterate 6 step
          finish
        · refine
            ⟨cfg_DR_n_n ((a66, 1) :: L3) ((0, 0) :: R), ?_, Or.inl
              ⟨.DR_n_n, (a66, 1) :: L3, (0, 0) :: R, rfl⟩⟩
          unfold cfg_CL_n_n cfg_DR_n_n
          rw [encLeft_mod2 ((a66 + 1) + 1) b2 L3, hb4_1, encLeft_succ (a66 + 1) 1 L3,
            encLeft_succ a66 1 L3, encLeft_run_s1 a66 L3, encRight_d0_s0 R]
          iterate 1 step
          finish

private theorem mode_DR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> encLeft L, default⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_DR_n_n
    iterate 2 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases L with _ | ⟨⟨a7, b8⟩, L9⟩
      · refine ⟨cfg_CL_n_n [] ((a1, 0) :: R3), ?_, Or.inl ⟨.CL_n_n, [], (a1, 0) :: R3, rfl⟩⟩
        unfold cfg_DR_n_n cfg_CL_n_n
        rw [encRight_mod2 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3]
        iterate 1 step
        finish
      · rcases mod2_cases b8 with hb10_0 | hb10_1
        · refine
            ⟨cfg_CL_n_n ((a7, 0) :: L9) ((a1, 0) :: R3), ?_, Or.inl
              ⟨.CL_n_n, (a7, 0) :: L9, (a1, 0) :: R3, rfl⟩⟩
          unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_mod2 a7 b8 L9, hb10_0,
            encLeft_run_s0 a7 L9]
          iterate 1 step
          finish
        · refine
            ⟨cfg_CL_n_n ((a7, 1) :: L9) ((a1, 0) :: R3), ?_, Or.inl
              ⟨.CL_n_n, (a7, 1) :: L9, (a1, 0) :: R3, rfl⟩⟩
          unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_mod2 a7 b8 L9, hb10_1,
            encLeft_run_s1 a7 L9]
          iterate 1 step
          finish
    · rcases L with _ | ⟨⟨a13, b14⟩, L15⟩
      · refine ⟨cfg_CL_n_n [] ((a1, 1) :: R3), ?_, Or.inl ⟨.CL_n_n, [], (a1, 1) :: R3, rfl⟩⟩
        unfold cfg_DR_n_n cfg_CL_n_n
        rw [encRight_mod2 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3]
        iterate 1 step
        finish
      · rcases mod2_cases b14 with hb16_0 | hb16_1
        · refine
            ⟨cfg_CL_n_n ((a13, 0) :: L15) ((a1, 1) :: R3), ?_, Or.inl
              ⟨.CL_n_n, (a13, 0) :: L15, (a1, 1) :: R3, rfl⟩⟩
          unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_mod2 a13 b14 L15,
            hb16_0, encLeft_run_s0 a13 L15]
          iterate 1 step
          finish
        · refine
            ⟨cfg_CL_n_n ((a13, 1) :: L15) ((a1, 1) :: R3), ?_, Or.inl
              ⟨.CL_n_n, (a13, 1) :: L15, (a1, 1) :: R3, rfl⟩⟩
          unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_mod2 a13 b14 L15,
            hb16_1, encLeft_run_s1 a13 L15]
          iterate 1 step
          finish

private theorem mode_BR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CB_n_n (bumpHead L) [], ?_, Or.inl ⟨.CB_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_BR_n_n cfg_CB_n_n
    rw [← encLeft_cons_one L]
    iterate 1 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · rcases R3 with _ | ⟨⟨a8, b9⟩, R10⟩
        · refine
            ⟨⟨some F,
              ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L, default⟩⟩, ?_, Or.inr rfl⟩
          unfold cfg_BR_n_n
          rw [encRight_mod2 0 b2 [], hb4_0, encRight_d0_s0 []]
          iterate 3 step
          finish
        · rcases mod2_cases b9 with hb11_0 | hb11_1
          · rcases a8 with _ | a14
            · rcases R10 with _ | ⟨⟨a15, b16⟩, R17⟩
              · refine
                  ⟨cfg_CB_n_n ((1, 0) :: bumpHead L) [], ?_, Or.inl
                    ⟨.CB_n_n, (1, 0) :: bumpHead L, [], rfl⟩⟩
                unfold cfg_BR_n_n cfg_CB_n_n
                rw [encRight_mod2 0 b2 (((0), b9) :: []), hb4_0, encRight_d0_s0 (((0), b9) :: []),
                  encRight_mod2 0 b9 [], hb11_0, encRight_d0_s0 [], encLeft_d1_s0 (bumpHead L),
                    ← encLeft_cons_one L]
                iterate 6 step
                finish
              · rcases mod2_cases b16 with hb18_0 | hb18_1
                · rcases a15 with _ | a21
                  · refine
                      ⟨cfg_DR_n_n ((0, 0) :: bumpHead L) ((0, 1) :: R17), ?_, Or.inl
                        ⟨.DR_n_n, (0, 0) :: bumpHead L, (0, 1) :: R17, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_DR_n_n
                    rw [encRight_mod2 0 b2 (((0), b9) :: (((0), b16) :: R17)), hb4_0,
                      encRight_d0_s0 (((0), b9) :: (((0), b16) :: R17)),
                        encRight_mod2 0 b9 (((0), b16) :: R17), hb11_0,
                          encRight_d0_s0 (((0), b16) :: R17), encRight_mod2 0 b16 R17, hb18_0,
                            encRight_d0_s0 R17, encLeft_d0_s0 (bumpHead L), ← encLeft_cons_one L,
                              encRight_d0_s1 R17]
                    iterate 7 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 0) :: bumpHead L) ((a21, 0) :: R17), ?_, Or.inl
                        ⟨.CL_n_n, (2, 0) :: bumpHead L, (a21, 0) :: R17, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_CL_n_n
                    rw [encRight_mod2 0 b2 (((0), b9) :: (((a21 + 1), b16) :: R17)), hb4_0,
                      encRight_d0_s0 (((0), b9) :: (((a21 + 1), b16) :: R17)),
                        encRight_mod2 0 b9 (((a21 + 1), b16) :: R17), hb11_0,
                          encRight_d0_s0 (((a21 + 1), b16) :: R17), encRight_mod2 (a21 + 1) b16 R17,
                            hb18_0, encRight_succ a21 0 R17, encRight_run_s0 a21 R17,
                              encLeft_d2_s0 (bumpHead L), ← encLeft_cons_one L]
                    iterate 6 step
                    finish
                · rcases a15 with _ | a22
                  · refine
                      ⟨cfg_CB_n_n ((1, 1) :: bumpHead (bumpHead L)) R17, ?_, Or.inl
                        ⟨.CB_n_n, (1, 1) :: bumpHead (bumpHead L), R17, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_CB_n_n
                    rw [encRight_mod2 0 b2 (((0), b9) :: (((0), b16) :: R17)), hb4_0,
                      encRight_d0_s0 (((0), b9) :: (((0), b16) :: R17)),
                        encRight_mod2 0 b9 (((0), b16) :: R17), hb11_0,
                          encRight_d0_s0 (((0), b16) :: R17), encRight_mod2 0 b16 R17, hb18_1,
                            encRight_d0_s1 R17, encLeft_d1_s1 (bumpHead (bumpHead L)),
                              ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
                    iterate 14 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 0) :: bumpHead L) ((a22, 1) :: R17), ?_, Or.inl
                        ⟨.CL_n_n, (2, 0) :: bumpHead L, (a22, 1) :: R17, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_CL_n_n
                    rw [encRight_mod2 0 b2 (((0), b9) :: (((a22 + 1), b16) :: R17)), hb4_0,
                      encRight_d0_s0 (((0), b9) :: (((a22 + 1), b16) :: R17)),
                        encRight_mod2 0 b9 (((a22 + 1), b16) :: R17), hb11_0,
                          encRight_d0_s0 (((a22 + 1), b16) :: R17), encRight_mod2 (a22 + 1) b16 R17,
                            hb18_1, encRight_succ a22 1 R17, encRight_run_s1 a22 R17,
                              encLeft_d2_s0 (bumpHead L), ← encLeft_cons_one L]
                    iterate 6 step
                    finish
            · refine
                ⟨cfg_BR_n_n ((0, 0) :: bumpHead L) ((a14, 0) :: R10), ?_, Or.inl
                  ⟨.BR_n_n, (0, 0) :: bumpHead L, (a14, 0) :: R10, rfl⟩⟩
              unfold cfg_BR_n_n
              rw [encRight_mod2 0 b2 (((a14 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a14 + 1), b9) :: R10), encRight_mod2 (a14 + 1) b9 R10,
                  hb11_0, encRight_succ a14 0 R10, encRight_run_s0 a14 R10,
                    encLeft_d0_s0 (bumpHead L), ← encLeft_cons_one L]
              iterate 5 step
              finish
          · rcases a8 with _ | a23
            · refine
                ⟨cfg_CB_n_n ((1, 0) :: bumpHead L) R10, ?_, Or.inl
                  ⟨.CB_n_n, (1, 0) :: bumpHead L, R10, rfl⟩⟩
              unfold cfg_BR_n_n cfg_CB_n_n
              rw [encRight_mod2 0 b2 (((0), b9) :: R10), hb4_0, encRight_d0_s0 (((0), b9) :: R10),
                encRight_mod2 0 b9 R10, hb11_1, encRight_d0_s1 R10, encLeft_d1_s0 (bumpHead L),
                  ← encLeft_cons_one L]
              iterate 6 step
              finish
            · refine
                ⟨cfg_BR_n_n ((0, 0) :: bumpHead L) ((a23, 1) :: R10), ?_, Or.inl
                  ⟨.BR_n_n, (0, 0) :: bumpHead L, (a23, 1) :: R10, rfl⟩⟩
              unfold cfg_BR_n_n
              rw [encRight_mod2 0 b2 (((a23 + 1), b9) :: R10),
                hb4_0, encRight_d0_s0 (((a23 + 1), b9) :: R10), encRight_mod2 (a23 + 1) b9 R10,
                  hb11_1, encRight_succ a23 1 R10, encRight_run_s1 a23 R10,
                    encLeft_d0_s0 (bumpHead L), ← encLeft_cons_one L]
              iterate 5 step
              finish
      · refine
          ⟨cfg_DR_n_n (bumpHead L) ((a7, 0) :: R3), ?_, Or.inl
            ⟨.DR_n_n, bumpHead L, (a7, 0) :: R3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_DR_n_n
        rw [encRight_mod2 (a7 + 1) b2 R3, hb4_0, encRight_succ a7 0 R3, encRight_run_s0 a7 R3,
          ← encLeft_cons_one L]
        iterate 1 step
        finish
    · rcases a1 with _ | a24
      · rcases R3 with _ | ⟨⟨a25, b26⟩, R27⟩
        · refine
            ⟨⟨some F,
              ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L, default⟩⟩, ?_, Or.inr rfl⟩
          unfold cfg_BR_n_n
          rw [encRight_mod2 0 b2 [], hb4_1, encRight_d0_s1 []]
          iterate 3 step
          finish
        · rcases mod2_cases b26 with hb28_0 | hb28_1
          · rcases a25 with _ | a31
            · rcases R27 with _ | ⟨⟨a32, b33⟩, R34⟩
              · refine
                  ⟨cfg_BR_n_n ((0, 1) :: bumpHead (bumpHead L)) [], ?_, Or.inl
                    ⟨.BR_n_n, (0, 1) :: bumpHead (bumpHead L), [], rfl⟩⟩
                unfold cfg_BR_n_n
                rw [encRight_mod2 0 b2 (((0), b26) :: []), hb4_1, encRight_d0_s1 (((0), b26) :: []),
                  encRight_mod2 0 b26 [], hb28_0, encRight_d0_s0 [],
                    encLeft_d0_s1 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
                      ← encLeft_cons_one L]
                iterate 5 step
                finish
              · rcases mod2_cases b33 with hb35_0 | hb35_1
                · refine
                    ⟨cfg_BR_n_n ((0, 1) :: bumpHead (bumpHead L)) ((a32, 0) :: R34), ?_, Or.inl
                      ⟨.BR_n_n, (0, 1) :: bumpHead (bumpHead L), (a32, 0) :: R34, rfl⟩⟩
                  unfold cfg_BR_n_n
                  rw [encRight_mod2 0 b2 (((0), b26) :: ((a32, b33) :: R34)), hb4_1,
                    encRight_d0_s1 (((0), b26) :: ((a32, b33) :: R34)),
                      encRight_mod2 0 b26 ((a32, b33) :: R34),
                        hb28_0, encRight_d0_s0 ((a32, b33) :: R34), encRight_mod2 a32 b33 R34,
                          hb35_0, encRight_run_s0 a32 R34, encLeft_d0_s1 (bumpHead (bumpHead L)),
                            ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_BR_n_n ((0, 1) :: bumpHead (bumpHead L)) ((a32, 1) :: R34), ?_, Or.inl
                      ⟨.BR_n_n, (0, 1) :: bumpHead (bumpHead L), (a32, 1) :: R34, rfl⟩⟩
                  unfold cfg_BR_n_n
                  rw [encRight_mod2 0 b2 (((0), b26) :: ((a32, b33) :: R34)), hb4_1,
                    encRight_d0_s1 (((0), b26) :: ((a32, b33) :: R34)),
                      encRight_mod2 0 b26 ((a32, b33) :: R34),
                        hb28_0, encRight_d0_s0 ((a32, b33) :: R34), encRight_mod2 a32 b33 R34,
                          hb35_1, encRight_run_s1 a32 R34, encLeft_d0_s1 (bumpHead (bumpHead L)),
                            ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
                  iterate 5 step
                  finish
            · rcases a31 with _ | a38
              · refine
                  ⟨cfg_BR_n_n ((0, 0) :: bumpHead (bumpHead L)) ((0, 0) :: R27), ?_, Or.inl
                    ⟨.BR_n_n, (0, 0) :: bumpHead (bumpHead L), (0, 0) :: R27, rfl⟩⟩
                unfold cfg_BR_n_n
                rw [encRight_mod2 0 b2 ((((0) + 1), b26) :: R27), hb4_1,
                  encRight_d0_s1 ((((0) + 1), b26) :: R27), encRight_mod2 ((0) + 1) b26 R27,
                    hb28_0, encRight_d1_s0 R27, encLeft_d0_s0 (bumpHead (bumpHead L)),
                      ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L, encRight_d0_s0 R27]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_n ((0, 1) :: bumpHead (bumpHead L)) ((a38, 0) :: R27), ?_, Or.inl
                    ⟨.AL_n_n, (0, 1) :: bumpHead (bumpHead L), (a38, 0) :: R27, rfl⟩⟩
                unfold cfg_BR_n_n cfg_AL_n_n
                rw [encRight_mod2 0 b2 ((((a38 + 1) + 1), b26) :: R27),
                  hb4_1, encRight_d0_s1 ((((a38 + 1) + 1), b26) :: R27),
                    encRight_mod2 ((a38 + 1) + 1) b26 R27, hb28_0, encRight_succ (a38 + 1) 0 R27,
                      encRight_succ a38 0 R27, encRight_run_s0 a38 R27,
                        encLeft_d0_s1 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
                          ← encLeft_cons_one L]
                iterate 4 step
                finish
          · rcases a25 with _ | a39
            · rcases R27 with _ | ⟨⟨a40, b41⟩, R42⟩
              · refine
                  ⟨cfg_CB_n_n ((1, 1) :: bumpHead (bumpHead L)) [], ?_, Or.inl
                    ⟨.CB_n_n, (1, 1) :: bumpHead (bumpHead L), [], rfl⟩⟩
                unfold cfg_BR_n_n cfg_CB_n_n
                rw [encRight_mod2 0 b2 (((0), b26) :: []), hb4_1, encRight_d0_s1 (((0), b26) :: []),
                  encRight_mod2 0 b26 [], hb28_1, encRight_d0_s1 [],
                    encLeft_d1_s1 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
                      ← encLeft_cons_one L]
                iterate 6 step
                finish
              · rcases mod2_cases b41 with hb43_0 | hb43_1
                · rcases a40 with _ | a46
                  · refine
                      ⟨cfg_DR_n_n ((0, 1) :: bumpHead (bumpHead L)) ((0, 1) :: R42), ?_, Or.inl
                        ⟨.DR_n_n, (0, 1) :: bumpHead (bumpHead L), (0, 1) :: R42, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_DR_n_n
                    rw [encRight_mod2 0 b2 (((0), b26) :: (((0), b41) :: R42)), hb4_1,
                      encRight_d0_s1 (((0), b26) :: (((0), b41) :: R42)),
                        encRight_mod2 0 b26 (((0), b41) :: R42), hb28_1,
                          encRight_d0_s1 (((0), b41) :: R42), encRight_mod2 0 b41 R42, hb43_0,
                            encRight_d0_s0 R42, encLeft_d0_s1 (bumpHead (bumpHead L)),
                              ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L,
                                encRight_d0_s1 R42]
                    iterate 7 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 1) :: bumpHead (bumpHead L)) ((a46, 0) :: R42), ?_, Or.inl
                        ⟨.CL_n_n, (2, 1) :: bumpHead (bumpHead L), (a46, 0) :: R42, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_CL_n_n
                    rw [encRight_mod2 0 b2 (((0), b26) :: (((a46 + 1), b41) :: R42)), hb4_1,
                      encRight_d0_s1 (((0), b26) :: (((a46 + 1), b41) :: R42)),
                        encRight_mod2 0 b26 (((a46 + 1), b41) :: R42), hb28_1,
                          encRight_d0_s1 (((a46 + 1), b41) :: R42), encRight_mod2 (a46 + 1) b41 R42,
                            hb43_0, encRight_succ a46 0 R42, encRight_run_s0 a46 R42,
                              encLeft_d2_s1 (bumpHead (bumpHead L)),
                                ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
                    iterate 6 step
                    finish
                · rcases a40 with _ | a47
                  · refine
                      ⟨cfg_CB_n_n ((1, 1) :: (0, 0) :: bumpHead (bumpHead L)) R42, ?_, Or.inl
                        ⟨.CB_n_n, (1, 1) :: (0, 0) :: bumpHead (bumpHead L), R42, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_CB_n_n
                    rw [encRight_mod2 0 b2 (((0), b26) :: (((0), b41) :: R42)), hb4_1,
                      encRight_d0_s1 (((0), b26) :: (((0), b41) :: R42)),
                        encRight_mod2 0 b26 (((0), b41) :: R42), hb28_1,
                          encRight_d0_s1 (((0), b41) :: R42), encRight_mod2 0 b41 R42, hb43_1,
                            encRight_d0_s1 R42, encLeft_d1_s1 ((0, 0) :: bumpHead (bumpHead L)),
                              encLeft_d0_s0 (bumpHead (bumpHead L)),
                                ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
                    iterate 14 step
                    finish
                  · refine
                      ⟨cfg_CL_n_n ((2, 1) :: bumpHead (bumpHead L)) ((a47, 1) :: R42), ?_, Or.inl
                        ⟨.CL_n_n, (2, 1) :: bumpHead (bumpHead L), (a47, 1) :: R42, rfl⟩⟩
                    unfold cfg_BR_n_n cfg_CL_n_n
                    rw [encRight_mod2 0 b2 (((0), b26) :: (((a47 + 1), b41) :: R42)), hb4_1,
                      encRight_d0_s1 (((0), b26) :: (((a47 + 1), b41) :: R42)),
                        encRight_mod2 0 b26 (((a47 + 1), b41) :: R42), hb28_1,
                          encRight_d0_s1 (((a47 + 1), b41) :: R42), encRight_mod2 (a47 + 1) b41 R42,
                            hb43_1, encRight_succ a47 1 R42, encRight_run_s1 a47 R42,
                              encLeft_d2_s1 (bumpHead (bumpHead L)),
                                ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L]
                    iterate 6 step
                    finish
            · rcases a39 with _ | a48
              · refine
                  ⟨cfg_BR_n_n ((0, 0) :: bumpHead (bumpHead L)) ((0, 1) :: R27), ?_, Or.inl
                    ⟨.BR_n_n, (0, 0) :: bumpHead (bumpHead L), (0, 1) :: R27, rfl⟩⟩
                unfold cfg_BR_n_n
                rw [encRight_mod2 0 b2 ((((0) + 1), b26) :: R27), hb4_1,
                  encRight_d0_s1 ((((0) + 1), b26) :: R27), encRight_mod2 ((0) + 1) b26 R27,
                    hb28_1, encRight_d1_s1 R27, encLeft_d0_s0 (bumpHead (bumpHead L)),
                      ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L, encRight_d0_s1 R27]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_n ((0, 1) :: bumpHead (bumpHead L)) ((a48, 1) :: R27), ?_, Or.inl
                    ⟨.AL_n_n, (0, 1) :: bumpHead (bumpHead L), (a48, 1) :: R27, rfl⟩⟩
                unfold cfg_BR_n_n cfg_AL_n_n
                rw [encRight_mod2 0 b2 ((((a48 + 1) + 1), b26) :: R27),
                  hb4_1, encRight_d0_s1 ((((a48 + 1) + 1), b26) :: R27),
                    encRight_mod2 ((a48 + 1) + 1) b26 R27, hb28_1, encRight_succ (a48 + 1) 1 R27,
                      encRight_succ a48 1 R27, encRight_run_s1 a48 R27,
                        encLeft_d0_s1 (bumpHead (bumpHead L)), ← encLeft_cons_one (bumpHead L),
                          ← encLeft_cons_one L]
                iterate 4 step
                finish
      · refine
          ⟨cfg_DR_n_n (bumpHead L) ((a24, 1) :: R3), ?_, Or.inl
            ⟨.DR_n_n, bumpHead L, (a24, 1) :: R3, rfl⟩⟩
        unfold cfg_BR_n_n cfg_DR_n_n
        rw [encRight_mod2 (a24 + 1) b2 R3, hb4_1, encRight_succ a24 1 R3, encRight_run_s1 a24 R3,
          ← encLeft_cons_one L]
        iterate 1 step
        finish

private theorem al_n_n_peel_step (L3 : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a : ℕ) :
    (cfg_AL_n_n ((a + 1, 0) :: L3) R) [target_tm]⊢⁺ (cfg_AL_n_n ((a, 0) :: L3) (bumpHead R)) := by
  unfold cfg_AL_n_n
  rw [encLeft_succ a 0 L3, encLeft_run_s0 a L3, ← encRight_cons_one R]
  iterate 1 step
  finish

private theorem al_n_n_peel_all (L3 : List (ℕ × ℕ)) (a : ℕ) (k : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_AL_n_n ((a + k, 0) :: L3) R) [target_tm]⊢* (cfg_AL_n_n ((a, 0) :: L3) (bumpN k R)) := by
  induction k generalizing a R with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [show a + (k + 1) = (a + 1) + k by omega]
    exact stepStar_trans (ih (a + 1) R) (stepPlus_stepStar (al_n_n_peel_step L3 (bumpN k R) a))

private theorem al_n_n_peel_all_step (L3 : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a : ℕ) (k : ℕ) :
    (cfg_AL_n_n ((a + k + 1, 0) :: L3) R) [target_tm]⊢⁺ (cfg_AL_n_n ((a,
      0) :: L3) (bumpN (k + 1) R)) := by
  rw [show a + k + 1 = (a + 1) + k by omega]
  exact stepStar_stepPlus_stepPlus (al_n_n_peel_all L3 (a + 1) k R) (al_n_n_peel_step L3 (bumpN k
    R) a)

private theorem mode_AL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a7, b8⟩, R9⟩
    · refine ⟨cfg_BR_n_n [(0, 0)] [], ?_, Or.inl ⟨.BR_n_n, [(0, 0)], [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]
      iterate 1 step
      finish
    · rcases mod2_cases b8 with hb10_0 | hb10_1
      · refine
          ⟨cfg_BR_n_n [(0, 0)] ((a7, 0) :: R9), ?_, Or.inl ⟨.BR_n_n, [(0, 0)], (a7, 0) :: R9, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a7 b8 R9, hb10_0, encRight_run_s0 a7 R9, encLeft_d0_s0 []]
        iterate 1 step
        finish
      · refine
          ⟨cfg_BR_n_n [(0, 0)] ((a7, 1) :: R9), ?_, Or.inl ⟨.BR_n_n, [(0, 0)], (a7, 1) :: R9, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a7 b8 R9, hb10_1, encRight_run_s1 a7 R9, encLeft_d0_s0 []]
        iterate 1 step
        finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a13
      · refine
          ⟨cfg_BR_n_n (bumpHead L3) (bumpHead R), ?_, Or.inl
            ⟨.BR_n_n, bumpHead L3, bumpHead R, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, ← encLeft_cons_one L3,
          ← encRight_cons_one R]
        iterate 2 step
        finish
      · refine
          ⟨cfg_AL_n_n ((a13, 0) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.AL_n_n, (a13, 0) :: L3, bumpHead R, rfl⟩⟩
        have h_mod : cfg_AL_n_n ((a13 + 1, b2) :: L3) R = cfg_AL_n_n ((a13 + 1, 0) :: L3) R := by
          unfold cfg_AL_n_n; rw [encLeft_mod2 (a13 + 1) b2 L3, hb4_0]
        rw [h_mod]
        exact al_n_n_peel_all_step L3 R a13 0
    · rcases a1 with _ | a14
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encLeft_d0_s0 L3, ← encRight_cons_one R]
        iterate 2 step
        finish
      · refine
          ⟨cfg_AL_n_n ((a14, 1) :: L3) (bumpHead R), ?_, Or.inl
            ⟨.AL_n_n, (a14, 1) :: L3, bumpHead R, rfl⟩⟩
        unfold cfg_AL_n_n
        rw [encLeft_mod2 (a14 + 1) b2 L3, hb4_1, encLeft_succ a14 1 L3, encLeft_run_s1 a14 L3,
          ← encRight_cons_one R]
        iterate 1 step
        finish

private theorem mode_CB_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CB_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a7, b8⟩, R9⟩
    · refine ⟨cfg_CB_n_n [(1, 0)] [], ?_, Or.inl ⟨.CB_n_n, [(1, 0)], [], rfl⟩⟩
      unfold cfg_CB_n_n
      rw [encLeft_d1_s0 []]
      iterate 3 step
      finish
    · rcases mod2_cases b8 with hb10_0 | hb10_1
      · rcases a7 with _ | a13
        · refine
            ⟨cfg_DR_n_n [(0, 0)] ((0, 1) :: R9), ?_, Or.inl ⟨.DR_n_n, [(0, 0)], (0, 1) :: R9, rfl⟩⟩
          unfold cfg_CB_n_n cfg_DR_n_n
          rw [encRight_mod2 0 b8 R9, hb10_0, encRight_d0_s0 R9, encLeft_d0_s0 [], encRight_d0_s1 R9]
          iterate 4 step
          finish
        · refine
            ⟨cfg_CL_n_n [(2, 0)] ((a13, 0) :: R9), ?_, Or.inl
              ⟨.CL_n_n, [(2, 0)], (a13, 0) :: R9, rfl⟩⟩
          unfold cfg_CB_n_n cfg_CL_n_n
          rw [encRight_mod2 (a13 + 1) b8 R9, hb10_0, encRight_succ a13 0 R9, encRight_run_s0 a13 R9,
            encLeft_d2_s0 []]
          iterate 3 step
          finish
      · rcases a7 with _ | a14
        · refine ⟨cfg_CB_n_n [(1, 1), (0, 0)] R9, ?_, Or.inl ⟨.CB_n_n, [(1, 1), (0, 0)], R9, rfl⟩⟩
          unfold cfg_CB_n_n
          rw [encRight_mod2 0 b8 R9, hb10_1, encRight_d0_s1 R9, encLeft_d1_s1 [(0, 0)],
            encLeft_d0_s0 []]
          iterate 11 step
          finish
        · refine
            ⟨cfg_CL_n_n [(2, 0)] ((a14, 1) :: R9), ?_, Or.inl
              ⟨.CL_n_n, [(2, 0)], (a14, 1) :: R9, rfl⟩⟩
          unfold cfg_CB_n_n cfg_CL_n_n
          rw [encRight_mod2 (a14 + 1) b8 R9, hb10_1, encRight_succ a14 1 R9, encRight_run_s1 a14 R9,
            encLeft_d2_s0 []]
          iterate 3 step
          finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a15
      · refine
          ⟨cfg_BR_n_n (bumpHead L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.BR_n_n, bumpHead L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_CB_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, ← encLeft_cons_one L3, encRight_d0_s0 R]
        iterate 3 step
        finish
      · refine
          ⟨cfg_AL_n_n ((a15, 0) :: L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.AL_n_n, (a15, 0) :: L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_CB_n_n cfg_AL_n_n
        rw [encLeft_mod2 (a15 + 1) b2 L3, hb4_0, encLeft_succ a15 0 L3, encLeft_run_s0 a15 L3,
          encRight_d0_s0 R]
        iterate 2 step
        finish
    · rcases a1 with _ | a16
      · refine
          ⟨cfg_BR_n_n ((0, 0) :: L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.BR_n_n, (0, 0) :: L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_CB_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encLeft_d0_s0 L3, encRight_d0_s0 R]
        iterate 3 step
        finish
      · refine
          ⟨cfg_AL_n_n ((a16, 1) :: L3) ((0, 0) :: R), ?_, Or.inl
            ⟨.AL_n_n, (a16, 1) :: L3, (0, 0) :: R, rfl⟩⟩
        unfold cfg_CB_n_n cfg_AL_n_n
        rw [encLeft_mod2 (a16 + 1) b2 L3, hb4_1, encLeft_succ a16 1 L3, encLeft_run_s1 a16 L3,
          encRight_d0_s0 R]
        iterate 2 step
        finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | CL_n_n => exact mode_CL_n_n_closed L R
  | DR_n_n => exact mode_DR_n_n_closed L R
  | BR_n_n => exact mode_BR_n_n_closed L R
  | AL_n_n => exact mode_AL_n_n_closed L R
  | CB_n_n => exact mode_CB_n_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR_n_n, [(0, 0), (0, 0), (0, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR_n_n
  rw [encLeft_d0_s0 [(0, 0), (0, 0)], encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 [],
      encLeft_nil, encRight_d1_s0 [], encRight_nil]
  execute 33


private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_run_s0] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb1, encLeft_run_s1] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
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
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_run_s0] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb1, encRight_run_s1] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | CL_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | DR_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AL_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | CB_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Section 7B: Halt-Free Mode Theorems, Non-Empty `DR_n_n` Invariant & Contractions
-- ============================================================================

/-- Every transition into `DR_n_n` across all 5 modes pushes a pair onto `R`,
 so `R ≠ []` is an invariant whenever the machine is in mode `DR_n_n`. -/
private def Inv477 (m : StackMode) (_L R : List (ℕ × ℕ)) : Prop :=
  m = .DR_n_n → R ≠ []

private theorem init_reaches_inv477 :
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv477 m L R := by
  refine ⟨.BR_n_n, [(0, 0)], [], ?_, by intro h; cases h⟩
  have hL : encLeft [(0, 0)] = (1 : Fin 2) >> (0 : Fin 2) >> default := rfl
  have hR : encRight [] = default := rfl
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_BR_n_n
  rw [hL, hR]
  execute 1

/-- Mode `AL_n_n` is 100% halt-free and preserves `Inv477` for all `L, R`. -/
private theorem mode_AL_n_n_nonhalting_of_inv (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_AL_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv477 m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a7, b8⟩, R9⟩
    · refine ⟨.BR_n_n, [(0, 0)], [], ?_, by intro h; cases h⟩
      dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]; execute 1
    · rcases mod2_cases b8 with hb10_0 | hb10_1
      · refine ⟨.BR_n_n, [(0, 0)], (a7, 0) :: R9, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a7 b8 R9, hb10_0, encRight_run_s0 a7 R9, encLeft_d0_s0 []]
        execute 1
      · refine ⟨.BR_n_n, [(0, 0)], (a7, 1) :: R9, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a7 b8 R9, hb10_1, encRight_run_s1 a7 R9, encLeft_d0_s0 []]
        execute 1
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a13
      · refine ⟨.BR_n_n, bumpHead L3, bumpHead R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, ← encLeft_cons_one L3,
          ← encRight_cons_one R]
        execute 2
      · refine ⟨.AL_n_n, (a13, 0) :: L3, bumpHead R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n
        rw [encLeft_mod2 (a13 + 1) b2 L3, hb4_0, encLeft_succ a13 0 L3, encLeft_run_s0 a13 L3,
          ← encRight_cons_one R]
        execute 1
    · rcases a1 with _ | a14
      · refine ⟨.BR_n_n, (0, 0) :: L3, bumpHead R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encLeft_d0_s0 L3, ← encRight_cons_one R]
        execute 2
      · refine ⟨.AL_n_n, (a14, 1) :: L3, bumpHead R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n
        rw [encLeft_mod2 (a14 + 1) b2 L3, hb4_1, encLeft_succ a14 1 L3, encLeft_run_s1 a14 L3,
          ← encRight_cons_one R]
        execute 1

/-- Mode `CB_n_n` is 100% halt-free and preserves `Inv477` for all `L, R`. -/
private theorem mode_CB_n_n_nonhalting_of_inv (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_CB_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv477 m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a7, b8⟩, R9⟩
    · refine ⟨.CB_n_n, [(1, 0)], [], ?_, by intro h; cases h⟩
      dsimp only [evalStackCfg]; unfold cfg_CB_n_n
      rw [encLeft_d1_s0 []]; execute 3
    · rcases mod2_cases b8 with hb10_0 | hb10_1
      · rcases a7 with _ | a13
        · refine ⟨.DR_n_n, [(0, 0)], (0, 1) :: R9, ?_, fun _ => List.cons_ne_nil _ _⟩
          dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_DR_n_n
          rw [encRight_mod2 0 b8 R9, hb10_0, encRight_d0_s0 R9, encLeft_d0_s0 [], encRight_d0_s1 R9]
          execute 4
        · refine ⟨.CL_n_n, [(2, 0)], (a13, 0) :: R9, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_CL_n_n
          rw [encRight_mod2 (a13 + 1) b8 R9, hb10_0, encRight_succ a13 0 R9, encRight_run_s0 a13 R9,
            encLeft_d2_s0 []]
          execute 3
      · rcases a7 with _ | a14
        · refine ⟨.CB_n_n, [(1, 1), (0, 0)], R9, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_CB_n_n
          rw [encRight_mod2 0 b8 R9, hb10_1, encRight_d0_s1 R9, encLeft_d1_s1 [(0, 0)],
            encLeft_d0_s0 []]
          execute 11
        · refine ⟨.CL_n_n, [(2, 0)], (a14, 1) :: R9, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_CL_n_n
          rw [encRight_mod2 (a14 + 1) b8 R9, hb10_1, encRight_succ a14 1 R9, encRight_run_s1 a14 R9,
            encLeft_d2_s0 []]
          execute 3
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a15
      · refine ⟨.BR_n_n, bumpHead L3, (0, 0) :: R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3, ← encLeft_cons_one L3, encRight_d0_s0 R]
        execute 3
      · refine ⟨.AL_n_n, (a15, 0) :: L3, (0, 0) :: R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_AL_n_n
        rw [encLeft_mod2 (a15 + 1) b2 L3, hb4_0, encLeft_succ a15 0 L3, encLeft_run_s0 a15 L3,
          encRight_d0_s0 R]
        execute 2
    · rcases a1 with _ | a16
      · refine ⟨.BR_n_n, (0, 0) :: L3, (0, 0) :: R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_BR_n_n
        rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encLeft_d0_s0 L3, encRight_d0_s0 R]
        execute 3
      · refine ⟨.AL_n_n, (a16, 1) :: L3, (0, 0) :: R, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_CB_n_n cfg_AL_n_n
        rw [encLeft_mod2 (a16 + 1) b2 L3, hb4_1, encLeft_succ a16 1 L3, encLeft_run_s1 a16 L3,
          encRight_d0_s0 R]
        execute 2

/-- Under `Inv477 .DR_n_n L R` (`R ≠ []`), Mode `DR_n_n` is 100% halt-free and preserves
  `Inv477`! -/
private theorem mode_DR_n_n_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv477 .DR_n_n L R) :
    ∃ m' L' R', ((cfg_DR_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv477 m' L' R' := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · exact False.elim (hInv rfl rfl)
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases L with _ | ⟨⟨a7, b8⟩, L9⟩
      · refine ⟨.CL_n_n, [], (a1, 0) :: R3, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_DR_n_n cfg_CL_n_n
        rw [encRight_mod2 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3]; execute 1
      · rcases mod2_cases b8 with hb10_0 | hb10_1
        · refine ⟨.CL_n_n, (a7, 0) :: L9, (a1, 0) :: R3, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_mod2 a7 b8 L9, hb10_0,
            encLeft_run_s0 a7 L9]
          execute 1
        · refine ⟨.CL_n_n, (a7, 1) :: L9, (a1, 0) :: R3, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_mod2 a7 b8 L9, hb10_1,
            encLeft_run_s1 a7 L9]
          execute 1
    · rcases L with _ | ⟨⟨a13, b14⟩, L15⟩
      · refine ⟨.CL_n_n, [], (a1, 1) :: R3, ?_, by intro h; cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_DR_n_n cfg_CL_n_n
        rw [encRight_mod2 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3]; execute 1
      · rcases mod2_cases b14 with hb16_0 | hb16_1
        · refine ⟨.CL_n_n, (a13, 0) :: L15, (a1, 1) :: R3, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_mod2 a13 b14 L15,
            hb16_0, encLeft_run_s0 a13 L15]
          execute 1
        · refine ⟨.CL_n_n, (a13, 1) :: L15, (a1, 1) :: R3, ?_, by intro h; cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_DR_n_n cfg_CL_n_n
          rw [encRight_mod2 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_mod2 a13 b14 L15,
            hb16_1, encLeft_run_s1 a13 L15]
          execute 1

/-- 1-step `AL_n_n` contraction for `b = 0`. -/
private theorem al_n_n_ge1_s0_step (a : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL_n_n ((a + 1, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) (bumpHead R) := by
  unfold cfg_AL_n_n
  rw [encLeft_succ a 0 L, encLeft_run_s0 a L, ← encRight_cons_one R]
  execute 1

/-- 2-step `AL_n_n` contraction for `b = 0`. -/
private theorem al_n_n_ge2_s0_two_steps (a : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a,
      0) :: L) (bumpHead (bumpHead R)) :=
  stepPlus_stepStar_stepPlus (al_n_n_ge1_s0_step (a + 1) L R) (stepPlus_stepStar
    (al_n_n_ge1_s0_step a L (bumpHead R)))

/-- 2-step `CB_n_n -> AL_n_n` contraction when `a ≥ 2, b = 0`. -/
private theorem cb_n_n_al_ge2_s0_two_steps (a : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CB_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) ((1, 0) :: R) := by
  have h1 : (cfg_CB_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a + 1, 0) :: L) ((0,
    0) :: R) := by
    unfold cfg_CB_n_n cfg_AL_n_n
    rw [encLeft_succ (a + 1) 0 L, encLeft_run_s0 (a + 1) L, encRight_d0_s0 R]
    execute 2
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar (al_n_n_ge1_s0_step a L ((0, 0) :: R)))

-- ============================================================================
-- Section 7C: `ValidStack477` Subsystem, Safe Shields & Halting Preimages
-- ============================================================================

/-- Configuration-level validity predicate `ValidStack477`: the configuration belongs to
`IsInStackSystem` and satisfies `Inv477` (`m = .DR_n_n → R ≠ []`, eliminating the
unreachable `DR_n_n L []` halting branch). -/
private def ValidStack477 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ Inv477 m L R

private theorem validStack477_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack477 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem init_reaches_validStack477 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack477 cfg₀ := by
  obtain ⟨m, L, R, hstep, hinv⟩ := init_reaches_inv477
  exact ⟨evalStackCfg m L R, hstep, m, L, R, rfl, hinv⟩

/-- Boundary non-halting shield for Mode `BR_n_n`: `R = []` or the top right block has
digit `a + 1 ≥ 1` (avoiding the `R = [(0, b)]` halting boundary). -/
private def SafeBR477 (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ ∃ a b R', R = (a + 1, b) :: R'

/-- Under `SafeBR477 R`, Mode `BR_n_n` is 100% halt-free and steps to a `ValidStack477`
configuration. -/
private theorem mode_BR_n_n_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeBR477 R) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack477 cfg' := by
  rcases hsafe with rfl | ⟨a, b, R', rfl⟩
  · refine ⟨cfg_CB_n_n (bumpHead L) [], ?_, .CB_n_n, bumpHead L, [], rfl, by intro h; cases h⟩
    unfold cfg_BR_n_n cfg_CB_n_n
    rw [← encLeft_cons_one L]
    execute 1
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_DR_n_n (bumpHead L) ((a, 0) :: R'), ?_,
        .DR_n_n, bumpHead L, (a, 0) :: R', rfl, fun _ => List.cons_ne_nil _ _⟩
      unfold cfg_BR_n_n cfg_DR_n_n
      rw [encRight_mod2 (a + 1) b R', hb0, encRight_succ a 0 R', encRight_run_s0 a R',
        ← encLeft_cons_one L]
      execute 1
    · refine ⟨cfg_DR_n_n (bumpHead L) ((a, 1) :: R'), ?_,
        .DR_n_n, bumpHead L, (a, 1) :: R', rfl, fun _ => List.cons_ne_nil _ _⟩
      unfold cfg_BR_n_n cfg_DR_n_n
      rw [encRight_mod2 (a + 1) b R', hb1, encRight_succ a 1 R', encRight_run_s1 a R',
        ← encLeft_cons_one L]
      execute 1

/-- Boundary non-halting shield for Mode `CL_n_n`: `L = []` or the top left block has
digit `a + 1 ≥ 1` (avoiding the `L = (0, b) :: L3, R = []` halting boundary). -/
private def SafeCL477 (L : List (ℕ × ℕ)) : Prop :=
  L = [] ∨ ∃ a b L', L = (a + 1, b) :: L'

/-- Under `SafeCL477 L`, Mode `CL_n_n` is 100% halt-free and steps to a `ValidStack477`
configuration. -/
private theorem mode_CL_n_n_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeCL477 L) :
    ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack477 cfg' := by
  rcases hsafe with rfl | ⟨a, b, L3, rfl⟩
  · rcases R with _ | ⟨⟨a7, b8⟩, R9⟩
    · refine ⟨cfg_CB_n_n [(1, 0)] [], ?_, .CB_n_n, [(1, 0)], [], rfl, by intro h; cases h⟩
      unfold cfg_CL_n_n cfg_CB_n_n
      rw [encLeft_d1_s0 []]; execute 3
    · rcases mod2_cases b8 with hb10_0 | hb10_1
      · rcases a7 with _ | a13
        · refine ⟨cfg_DR_n_n [(0, 0)] ((0, 1) :: R9), ?_,
            .DR_n_n, [(0, 0)], (0, 1) :: R9, rfl, fun _ => List.cons_ne_nil _ _⟩
          unfold cfg_CL_n_n cfg_DR_n_n
          rw [encRight_mod2 0 b8 R9, hb10_0, encRight_d0_s0 R9, encLeft_d0_s0 [], encRight_d0_s1 R9]
          execute 4
        · refine ⟨cfg_CL_n_n [(2, 0)] ((a13, 0) :: R9), ?_,
            .CL_n_n, [(2, 0)], (a13, 0) :: R9, rfl, by intro h; cases h⟩
          unfold cfg_CL_n_n
          rw [encRight_mod2 (a13 + 1) b8 R9, hb10_0, encRight_succ a13 0 R9, encRight_run_s0 a13 R9,
            encLeft_d2_s0 []]
          execute 3
      · rcases a7 with _ | a14
        · refine ⟨cfg_CB_n_n [(1, 1), (0, 0)] R9, ?_,
            .CB_n_n, [(1, 1), (0, 0)], R9, rfl, by intro h; cases h⟩
          unfold cfg_CL_n_n cfg_CB_n_n
          rw [encRight_mod2 0 b8 R9, hb10_1, encRight_d0_s1 R9, encLeft_d1_s1 [(0, 0)],
            encLeft_d0_s0 []]
          execute 11
        · refine ⟨cfg_CL_n_n [(2, 0)] ((a14, 1) :: R9), ?_,
            .CL_n_n, [(2, 0)], (a14, 1) :: R9, rfl, by intro h; cases h⟩
          unfold cfg_CL_n_n
          rw [encRight_mod2 (a14 + 1) b8 R9, hb10_1, encRight_succ a14 1 R9, encRight_run_s1 a14 R9,
            encLeft_d2_s0 []]
          execute 3
  · rcases mod2_cases b with hb4_0 | hb4_1
    · rcases a with _ | a40
      · refine ⟨cfg_CB_n_n L3 ((0, 0) :: R), ?_,
          .CB_n_n, L3, (0, 0) :: R, rfl, by intro h; cases h⟩
        unfold cfg_CL_n_n cfg_CB_n_n
        rw [encLeft_mod2 1 b L3, hb4_0, encLeft_d1_s0 L3, encRight_d0_s0 R]
        execute 2
      · refine ⟨cfg_DR_n_n ((a40, 0) :: L3) ((0, 0) :: R), ?_,
          .DR_n_n, (a40, 0) :: L3, (0, 0) :: R, rfl, fun _ => List.cons_ne_nil _ _⟩
        unfold cfg_CL_n_n cfg_DR_n_n
        rw [encLeft_mod2 (a40 + 2) b L3, hb4_0, encLeft_succ (a40 + 1) 0 L3, encLeft_succ a40 0 L3,
          encLeft_run_s0 a40 L3, encRight_d0_s0 R]
        execute 1
    · rcases a with _ | a66
      · refine ⟨cfg_DR_n_n (bumpHead L3) ((0, 1) :: R), ?_,
          .DR_n_n, bumpHead L3, (0, 1) :: R, rfl, fun _ => List.cons_ne_nil _ _⟩
        unfold cfg_CL_n_n cfg_DR_n_n
        rw [encLeft_mod2 1 b L3, hb4_1, encLeft_d1_s1 L3, ← encLeft_cons_one L3, encRight_d0_s1 R]
        execute 6
      · refine ⟨cfg_DR_n_n ((a66, 1) :: L3) ((0, 0) :: R), ?_,
          .DR_n_n, (a66, 1) :: L3, (0, 0) :: R, rfl, fun _ => List.cons_ne_nil _ _⟩
        unfold cfg_CL_n_n cfg_DR_n_n
        rw [encLeft_mod2 (a66 + 2) b L3, hb4_1, encLeft_succ (a66 + 1) 1 L3, encLeft_succ a66 1 L3,
          encLeft_run_s1 a66 L3, encRight_d0_s0 R]
        execute 1

/-- Constructive halting counterexample 1 for `ValidStack477`:
`cfg_BR_n_n L [(0, 0)]` satisfies `ValidStack477`, yet halts in 3 TM steps. -/
private theorem validStack477_halt_BR_zero_singleton_s0 (L : List (ℕ × ℕ)) :
    ValidStack477 (cfg_BR_n_n L [(0, 0)]) ∧
    ∃ cfg', ((cfg_BR_n_n L [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.BR_n_n, L, [(0, 0)], rfl, by intro h; cases h⟩,
    ⟨some F, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L, default⟩⟩, ?_, rfl⟩
  unfold cfg_BR_n_n
  rw [encRight_d0_s0 []]
  execute 3

/-- Constructive halting counterexample 2 for `ValidStack477`:
`cfg_BR_n_n L [(0, 1)]` satisfies `ValidStack477`, yet halts in 3 TM steps. -/
private theorem validStack477_halt_BR_zero_singleton_s1 (L : List (ℕ × ℕ)) :
    ValidStack477 (cfg_BR_n_n L [(0, 1)]) ∧
    ∃ cfg', ((cfg_BR_n_n L [(0, 1)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.BR_n_n, L, [(0, 1)], rfl, by intro h; cases h⟩,
    ⟨some F, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L, default⟩⟩, ?_, rfl⟩
  unfold cfg_BR_n_n
  rw [encRight_d0_s1 []]
  execute 3

/-- Constructive halting counterexample 3 for `ValidStack477`:
`cfg_CL_n_n ((0, 0) :: L3) []` satisfies `ValidStack477`, yet halts in 3 TM steps. -/
private theorem validStack477_halt_CL_zero_s0_nil (L3 : List (ℕ × ℕ)) :
    ValidStack477 (cfg_CL_n_n ((0, 0) :: L3) []) ∧
    ∃ cfg', ((cfg_CL_n_n ((0, 0) :: L3) []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨.CL_n_n, (0, 0) :: L3, [], rfl, by intro h; cases h⟩,
    ⟨some F, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> encLeft L3, default⟩⟩, ?_, rfl⟩
  unfold cfg_CL_n_n
  rw [encLeft_d0_s0 L3]
  execute 3

/-- Constructive halting preimage 4 for `ValidStack477`:
`cfg_CL_n_n ((0, 0) :: L3) [(0, 0), (0, 0)]` satisfies `ValidStack477`, steps in 5 TM steps
to `cfg_BR_n_n ((0, 1) :: bumpHead L3) [(0, 0)]`, and halts in 8 TM steps total. -/
private theorem validStack477_halt_CL_to_BR_zero_singleton (L3 : List (ℕ × ℕ)) :
    ValidStack477 (cfg_CL_n_n ((0, 0) :: L3) [(0, 0), (0, 0)]) ∧
    ∃ cfg', ((cfg_CL_n_n ((0, 0) :: L3) [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 : (cfg_CL_n_n ((0, 0) :: L3) [(0, 0), (0, 0)]) [target_tm]⊢⁺
            cfg_BR_n_n ((0, 1) :: bumpHead L3) [(0, 0)] := by
    unfold cfg_CL_n_n cfg_BR_n_n
    rw [encLeft_d0_s0 L3, encRight_d0_s0 [(0, 0)], encRight_run_s0 0 [],
        encLeft_d0_s1 (bumpHead L3), ← encLeft_cons_one L3]
    execute 5
  obtain ⟨_, cfg', h2, hhalt⟩ := validStack477_halt_BR_zero_singleton_s0 ((0, 1) :: bumpHead L3)
  exact ⟨⟨.CL_n_n, (0, 0) :: L3, [(0, 0), (0, 0)], rfl, by intro h; cases h⟩,
    cfg', stepPlus_trans h1 h2, hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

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
  refine Or.inl ⟨.CL_n_n, .CB_n_n, (1, 0), id, fun R => (0, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_CL_n_n cfg_CB_n_n
  rw [encLeft_d1_s0 (z :: L), encRight_d0_s0 R]
  execute 2

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.CL_n_n, .DR_n_n, .BR_n_n, .AL_n_n, .CB_n_n], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA
