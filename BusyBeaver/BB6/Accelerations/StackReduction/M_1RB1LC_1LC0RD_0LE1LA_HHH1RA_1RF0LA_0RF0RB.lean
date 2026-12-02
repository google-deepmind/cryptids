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
# Busy Beaver Holdout `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB`

Formal `HasStackReduction` proof for `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB`,
a 4-mode asymmetric `(3, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-3
separator sweeps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => none
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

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
-- 2nd-Order Digit-Stack Encodings (left: stride 1, offset 1, maxSep 3;
-- right: stride 1, offset 1, maxSep 2)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R) := rfl

private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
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

private theorem encLeft_d0_s2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s2 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      2) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_d2_s0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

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

private theorem encLeft_run_s2 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      2) :: L) = (1 : Fin 2) >> (([1] : List (Fin 2)) ^ a) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) := by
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

private theorem encRight_d2_s0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_d2_s1 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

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

private def cfg_AL_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_BR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_AL_n_00 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} ([0, 0] +> encRight R)

private def cfg_BR_00_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([0, 0] +> encLeft L) {{B}}> (encRight R)

private inductive StackMode
  | AL_n_n
  | BR_n_n
  | AL_n_00
  | BR_00_n
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AL_n_n, L, R => cfg_AL_n_n L R
  | .BR_n_n, L, R => cfg_BR_n_n L R
  | .AL_n_00, L, R => cfg_AL_n_00 L R
  | .BR_00_n, L, R => cfg_BR_00_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Mode Closure Lemmas
-- ============================================================================

private theorem mode_AL_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a8, b9⟩, R10⟩
    · refine ⟨cfg_BR_n_n [(0, 0)] [], ?_, Or.inl ⟨.BR_n_n, [(0, 0)], [], rfl⟩⟩
      unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]
      iterate 1 step
      finish
    · rcases mod2_cases b9 with hb11_0 | hb11_1
      · refine
          ⟨cfg_BR_n_n [(0, 0)] ((a8, 0) :: R10), ?_, Or.inl
            ⟨.BR_n_n, [(0, 0)], (a8, 0) :: R10, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a8 b9 R10, hb11_0, encRight_run_s0 a8 R10, encLeft_d0_s0 []]
        iterate 1 step
        finish
      · refine
          ⟨cfg_BR_n_n [(0, 0)] ((a8, 1) :: R10), ?_, Or.inl
            ⟨.BR_n_n, [(0, 0)], (a8, 1) :: R10, rfl⟩⟩
        unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a8 b9 R10, hb11_1, encRight_run_s1 a8 R10, encLeft_d0_s0 []]
        iterate 1 step
        finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a14
      · rcases L3 with _ | ⟨⟨a15, b16⟩, L17⟩
        · rcases R with _ | ⟨⟨a22, b23⟩, R24⟩
          · refine ⟨cfg_BR_00_n [(0, 0)] [], ?_, Or.inl ⟨.BR_00_n, [(0, 0)], [], rfl⟩⟩
            unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 []]
            iterate 5 step
            finish
          · rcases mod2_cases b23 with hb25_0 | hb25_1
            · refine
                ⟨cfg_BR_00_n [(0, 0)] ((a22, 0) :: R24), ?_, Or.inl
                  ⟨.BR_00_n, [(0, 0)], (a22, 0) :: R24, rfl⟩⟩
              unfold cfg_AL_n_n cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a22 b23 R24,
                hb25_0, encRight_run_s0 a22 R24]
              iterate 5 step
              finish
            · refine
                ⟨cfg_BR_00_n [(0, 0)] ((a22, 1) :: R24), ?_, Or.inl
                  ⟨.BR_00_n, [(0, 0)], (a22, 1) :: R24, rfl⟩⟩
              unfold cfg_AL_n_n cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a22 b23 R24,
                hb25_1, encRight_run_s1 a22 R24]
              iterate 5 step
              finish
        · rcases mod3_cases b16 with hb18_0 | hb18_1 | hb18_2
          · rcases a15 with _ | a28
            · rcases L17 with _ | ⟨⟨a29, b30⟩, L31⟩
              · refine
                  ⟨cfg_AL_n_n [] ((1, 0) :: bumpHead R), ?_, Or.inl
                    ⟨.AL_n_n, [], (1, 0) :: bumpHead R, rfl⟩⟩
                unfold cfg_AL_n_n
                rw [encLeft_mod3 0 b2 (((0), b16) :: []), hb4_0, encLeft_d0_s0 (((0), b16) :: []),
                  encLeft_mod3 0 b16 [], hb18_0, encLeft_d0_s0 [], encRight_d1_s0 (bumpHead R),
                    ← encRight_cons_one R]
                iterate 6 step
                finish
              · rcases mod3_cases b30 with hb32_0 | hb32_1 | hb32_2
                · refine
                    ⟨cfg_AL_n_n ((a29, 0) :: L31) ((1, 0) :: bumpHead R), ?_, Or.inl
                      ⟨.AL_n_n, (a29, 0) :: L31, (1, 0) :: bumpHead R, rfl⟩⟩
                  unfold cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b16) :: ((a29, b30) :: L31)), hb4_0,
                    encLeft_d0_s0 (((0), b16) :: ((a29, b30) :: L31)),
                      encLeft_mod3 0 b16 ((a29, b30) :: L31),
                        hb18_0, encLeft_d0_s0 ((a29, b30) :: L31), encLeft_mod3 a29 b30 L31,
                          hb32_0, encLeft_run_s0 a29 L31, encRight_d1_s0 (bumpHead R),
                            ← encRight_cons_one R]
                  iterate 6 step
                  finish
                · refine
                    ⟨cfg_AL_n_n ((a29, 1) :: L31) ((1, 0) :: bumpHead R), ?_, Or.inl
                      ⟨.AL_n_n, (a29, 1) :: L31, (1, 0) :: bumpHead R, rfl⟩⟩
                  unfold cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b16) :: ((a29, b30) :: L31)), hb4_0,
                    encLeft_d0_s0 (((0), b16) :: ((a29, b30) :: L31)),
                      encLeft_mod3 0 b16 ((a29, b30) :: L31),
                        hb18_0, encLeft_d0_s0 ((a29, b30) :: L31), encLeft_mod3 a29 b30 L31,
                          hb32_1, encLeft_run_s1 a29 L31, encRight_d1_s0 (bumpHead R),
                            ← encRight_cons_one R]
                  iterate 6 step
                  finish
                · refine
                    ⟨cfg_AL_n_n ((a29, 2) :: L31) ((1, 0) :: bumpHead R), ?_, Or.inl
                      ⟨.AL_n_n, (a29, 2) :: L31, (1, 0) :: bumpHead R, rfl⟩⟩
                  unfold cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b16) :: ((a29, b30) :: L31)), hb4_0,
                    encLeft_d0_s0 (((0), b16) :: ((a29, b30) :: L31)),
                      encLeft_mod3 0 b16 ((a29, b30) :: L31),
                        hb18_0, encLeft_d0_s0 ((a29, b30) :: L31), encLeft_mod3 a29 b30 L31,
                          hb32_2, encLeft_run_s2 a29 L31, encRight_d1_s0 (bumpHead R),
                            ← encRight_cons_one R]
                  iterate 6 step
                  finish
            · refine
                ⟨cfg_AL_n_00 ((a28, 0) :: L17) (bumpHead R), ?_, Or.inl
                  ⟨.AL_n_00, (a28, 0) :: L17, bumpHead R, rfl⟩⟩
              unfold cfg_AL_n_n cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a28 + 1), b16) :: L17),
                hb4_0, encLeft_d0_s0 (((a28 + 1), b16) :: L17), encLeft_mod3 (a28 + 1) b16 L17,
                  hb18_0, encLeft_succ a28 0 L17, encLeft_run_s0 a28 L17, ← encRight_cons_one R]
              iterate 3 step
              finish
          · rcases a15 with _ | a36
            · refine
                ⟨cfg_BR_n_n (bumpHead L17) ((1, 0) :: bumpHead R), ?_, Or.inl
                  ⟨.BR_n_n, bumpHead L17, (1, 0) :: bumpHead R, rfl⟩⟩
              unfold cfg_AL_n_n cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b16) :: L17), hb4_0, encLeft_d0_s0 (((0), b16) :: L17),
                encLeft_mod3 0 b16 L17, hb18_1, encLeft_d0_s1 L17, ← encLeft_cons_one L17,
                  encRight_d1_s0 (bumpHead R), ← encRight_cons_one R]
              iterate 7 step
              finish
            · refine
                ⟨cfg_AL_n_00 ((a36, 1) :: L17) (bumpHead R), ?_, Or.inl
                  ⟨.AL_n_00, (a36, 1) :: L17, bumpHead R, rfl⟩⟩
              unfold cfg_AL_n_n cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a36 + 1), b16) :: L17),
                hb4_0, encLeft_d0_s0 (((a36 + 1), b16) :: L17), encLeft_mod3 (a36 + 1) b16 L17,
                  hb18_1, encLeft_succ a36 1 L17, encLeft_run_s1 a36 L17, ← encRight_cons_one R]
              iterate 3 step
              finish
          · rcases a15 with _ | a37
            · refine
                ⟨cfg_BR_n_n ((0, 0) :: L17) ((1, 0) :: bumpHead R), ?_, Or.inl
                  ⟨.BR_n_n, (0, 0) :: L17, (1, 0) :: bumpHead R, rfl⟩⟩
              unfold cfg_AL_n_n cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b16) :: L17), hb4_0, encLeft_d0_s0 (((0), b16) :: L17),
                encLeft_mod3 0 b16 L17, hb18_2, encLeft_d0_s2 L17, encLeft_d0_s0 L17,
                  encRight_d1_s0 (bumpHead R), ← encRight_cons_one R]
              iterate 7 step
              finish
            · refine
                ⟨cfg_AL_n_00 ((a37, 2) :: L17) (bumpHead R), ?_, Or.inl
                  ⟨.AL_n_00, (a37, 2) :: L17, bumpHead R, rfl⟩⟩
              unfold cfg_AL_n_n cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a37 + 1), b16) :: L17),
                hb4_0, encLeft_d0_s0 (((a37 + 1), b16) :: L17), encLeft_mod3 (a37 + 1) b16 L17,
                  hb18_2, encLeft_succ a37 2 L17, encLeft_run_s2 a37 L17, ← encRight_cons_one R]
              iterate 3 step
              finish
      · rcases a14 with _ | a38
        · refine
            ⟨cfg_BR_n_n (bumpHead L3) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.BR_n_n, bumpHead L3, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_AL_n_n cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a38, 0) :: L3) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.AL_n_n, (a38, 0) :: L3, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_AL_n_n
          rw [encLeft_mod3 ((a38 + 1) + 1) b2 L3, hb4_0, encLeft_succ (a38 + 1) 0 L3,
            encLeft_succ a38 0 L3, encLeft_run_s0 a38 L3, ← encRight_cons_one (bumpHead R),
              ← encRight_cons_one R]
          iterate 2 step
          finish
    · rcases a1 with _ | a39
      · rcases R with _ | ⟨⟨a40, b41⟩, R42⟩
        · refine ⟨cfg_BR_00_n (bumpHead L3) [], ?_, Or.inl ⟨.BR_00_n, bumpHead L3, [], rfl⟩⟩
          unfold cfg_AL_n_n cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, ← encLeft_cons_one L3]
          iterate 5 step
          finish
        · rcases mod2_cases b41 with hb43_0 | hb43_1
          · refine
              ⟨cfg_BR_00_n (bumpHead L3) ((a40, 0) :: R42), ?_, Or.inl
                ⟨.BR_00_n, bumpHead L3, (a40, 0) :: R42, rfl⟩⟩
            unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a40 b41 R42, hb43_0,
              encRight_run_s0 a40 R42, ← encLeft_cons_one L3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_BR_00_n (bumpHead L3) ((a40, 1) :: R42), ?_, Or.inl
                ⟨.BR_00_n, bumpHead L3, (a40, 1) :: R42, rfl⟩⟩
            unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a40 b41 R42, hb43_1,
              encRight_run_s1 a40 R42, ← encLeft_cons_one L3]
            iterate 5 step
            finish
      · rcases a39 with _ | a46
        · refine
            ⟨cfg_BR_n_n ((0, 0) :: L3) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.BR_n_n, (0, 0) :: L3, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_AL_n_n cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3, encLeft_d0_s0 L3,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a46, 1) :: L3) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.AL_n_n, (a46, 1) :: L3, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_AL_n_n
          rw [encLeft_mod3 ((a46 + 1) + 1) b2 L3, hb4_1, encLeft_succ (a46 + 1) 1 L3,
            encLeft_succ a46 1 L3, encLeft_run_s1 a46 L3, ← encRight_cons_one (bumpHead R),
              ← encRight_cons_one R]
          iterate 2 step
          finish
    · rcases a1 with _ | a47
      · rcases R with _ | ⟨⟨a48, b49⟩, R50⟩
        · refine ⟨cfg_BR_00_n ((0, 0) :: L3) [], ?_, Or.inl ⟨.BR_00_n, (0, 0) :: L3, [], rfl⟩⟩
          unfold cfg_AL_n_n cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encLeft_d0_s0 L3]
          iterate 5 step
          finish
        · rcases mod2_cases b49 with hb51_0 | hb51_1
          · refine
              ⟨cfg_BR_00_n ((0, 0) :: L3) ((a48, 0) :: R50), ?_, Or.inl
                ⟨.BR_00_n, (0, 0) :: L3, (a48, 0) :: R50, rfl⟩⟩
            unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a48 b49 R50, hb51_0,
              encRight_run_s0 a48 R50, encLeft_d0_s0 L3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_BR_00_n ((0, 0) :: L3) ((a48, 1) :: R50), ?_, Or.inl
                ⟨.BR_00_n, (0, 0) :: L3, (a48, 1) :: R50, rfl⟩⟩
            unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a48 b49 R50, hb51_1,
              encRight_run_s1 a48 R50, encLeft_d0_s0 L3]
            iterate 5 step
            finish
      · rcases a47 with _ | a54
        · refine
            ⟨cfg_BR_n_n ((0, 1) :: L3) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.BR_n_n, (0, 1) :: L3, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_AL_n_n cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_2, encLeft_d1_s2 L3, encLeft_d0_s1 L3,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a54, 2) :: L3) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.AL_n_n, (a54, 2) :: L3, bumpHead (bumpHead R), rfl⟩⟩
          unfold cfg_AL_n_n
          rw [encLeft_mod3 ((a54 + 1) + 1) b2 L3, hb4_2, encLeft_succ (a54 + 1) 2 L3,
            encLeft_succ a54 2 L3, encLeft_run_s2 a54 L3, ← encRight_cons_one (bumpHead R),
              ← encRight_cons_one R]
          iterate 2 step
          finish

private theorem mode_BR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a7, b8⟩, L9⟩
    · refine ⟨cfg_BR_00_n [(0, 0)] [], ?_, Or.inl ⟨.BR_00_n, [(0, 0)], [], rfl⟩⟩
      unfold cfg_BR_n_n cfg_BR_00_n
      rw [encLeft_d0_s0 []]
      iterate 5 step
      finish
    · rcases mod3_cases b8 with hb10_0 | hb10_1 | hb10_2
      · rcases a7 with _ | a14
        · refine
            ⟨cfg_BR_n_n (bumpHead L9) [(1, 0)], ?_, Or.inl ⟨.BR_n_n, bumpHead L9, [(1, 0)], rfl⟩⟩
          unfold cfg_BR_n_n
          rw [encLeft_mod3 0 b8 L9, hb10_0, encLeft_d0_s0 L9, ← encLeft_cons_one L9,
            encRight_d1_s0 []]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a14, 0) :: L9) [(1, 0)], ?_, Or.inl
              ⟨.AL_n_n, (a14, 0) :: L9, [(1, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod3 (a14 + 1) b8 L9, hb10_0, encLeft_succ a14 0 L9, encLeft_run_s0 a14 L9,
            encRight_d1_s0 []]
          iterate 2 step
          finish
      · rcases a7 with _ | a15
        · refine
            ⟨cfg_BR_n_n ((0, 0) :: L9) [(1, 0)], ?_, Or.inl ⟨.BR_n_n, (0, 0) :: L9, [(1, 0)], rfl⟩⟩
          unfold cfg_BR_n_n
          rw [encLeft_mod3 0 b8 L9, hb10_1, encLeft_d0_s1 L9, encLeft_d0_s0 L9, encRight_d1_s0 []]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a15, 1) :: L9) [(1, 0)], ?_, Or.inl
              ⟨.AL_n_n, (a15, 1) :: L9, [(1, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod3 (a15 + 1) b8 L9, hb10_1, encLeft_succ a15 1 L9, encLeft_run_s1 a15 L9,
            encRight_d1_s0 []]
          iterate 2 step
          finish
      · rcases a7 with _ | a16
        · refine
            ⟨cfg_BR_n_n ((0, 1) :: L9) [(1, 0)], ?_, Or.inl ⟨.BR_n_n, (0, 1) :: L9, [(1, 0)], rfl⟩⟩
          unfold cfg_BR_n_n
          rw [encLeft_mod3 0 b8 L9, hb10_2, encLeft_d0_s2 L9, encLeft_d0_s1 L9, encRight_d1_s0 []]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a16, 2) :: L9) [(1, 0)], ?_, Or.inl
              ⟨.AL_n_n, (a16, 2) :: L9, [(1, 0)], rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encLeft_mod3 (a16 + 1) b8 L9, hb10_2, encLeft_succ a16 2 L9, encLeft_run_s2 a16 L9,
            encRight_d1_s0 []]
          iterate 2 step
          finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a17
      · refine ⟨⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, encRight R3⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_BR_n_n
        rw [encRight_mod2 0 b2 R3, hb4_0, encRight_d0_s0 R3]
        iterate 1 step
        finish
      · rcases a17 with _ | a18
        · rcases R3 with _ | ⟨⟨a19, b20⟩, R21⟩
          · refine ⟨cfg_BR_n_n ((1, 0) :: L) [], ?_, Or.inl ⟨.BR_n_n, (1, 0) :: L, [], rfl⟩⟩
            unfold cfg_BR_n_n
            rw [encRight_mod2 ((0) + 1) b2 [], hb4_0, encRight_d1_s0 [], encLeft_d1_s0 L]
            iterate 3 step
            finish
          · rcases mod2_cases b20 with hb22_0 | hb22_1
            · refine
                ⟨cfg_BR_n_n ((1, 0) :: L) ((a19, 0) :: R21), ?_, Or.inl
                  ⟨.BR_n_n, (1, 0) :: L, (a19, 0) :: R21, rfl⟩⟩
              unfold cfg_BR_n_n
              rw [encRight_mod2 ((0) + 1) b2 ((a19, b20) :: R21), hb4_0,
                encRight_d1_s0 ((a19, b20) :: R21), encRight_mod2 a19 b20 R21, hb22_0,
                  encRight_run_s0 a19 R21, encLeft_d1_s0 L]
              iterate 3 step
              finish
            · refine
                ⟨cfg_BR_n_n ((1, 0) :: L) ((a19, 1) :: R21), ?_, Or.inl
                  ⟨.BR_n_n, (1, 0) :: L, (a19, 1) :: R21, rfl⟩⟩
              unfold cfg_BR_n_n
              rw [encRight_mod2 ((0) + 1) b2 ((a19, b20) :: R21), hb4_0,
                encRight_d1_s0 ((a19, b20) :: R21), encRight_mod2 a19 b20 R21, hb22_1,
                  encRight_run_s1 a19 R21, encLeft_d1_s0 L]
              iterate 3 step
              finish
        · rcases a18 with _ | a25
          · refine
              ⟨cfg_BR_n_n (bumpHead L) ((1, 0) :: R3), ?_, Or.inl
                ⟨.BR_n_n, bumpHead L, (1, 0) :: R3, rfl⟩⟩
            unfold cfg_BR_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_0, encRight_d2_s0 R3, ← encLeft_cons_one L,
              encRight_d1_s0 R3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_AL_n_n ((1, 0) :: L) ((a25, 0) :: R3), ?_, Or.inl
                ⟨.AL_n_n, (1, 0) :: L, (a25, 0) :: R3, rfl⟩⟩
            unfold cfg_BR_n_n cfg_AL_n_n
            rw [encRight_mod2 (((a25 + 1) + 1) + 1) b2 R3, hb4_0, encRight_succ (a25 + 1 + 1) 0 R3,
              encRight_succ (a25 + 1) 0 R3, encRight_succ a25 0 R3, encRight_run_s0 a25 R3,
                encLeft_d1_s0 L]
            iterate 2 step
            finish
    · rcases a1 with _ | a26
      · refine ⟨⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, (0 : Fin 2) >> encRight R3⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_BR_n_n
        rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3]
        iterate 1 step
        finish
      · rcases a26 with _ | a27
        · refine
            ⟨cfg_AL_n_n ((0, 0) :: L) (bumpHead (bumpHead R3)), ?_, Or.inl
              ⟨.AL_n_n, (0, 0) :: L, bumpHead (bumpHead R3), rfl⟩⟩
          unfold cfg_BR_n_n cfg_AL_n_n
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_1, encRight_d1_s1 R3, encLeft_d0_s0 L,
            ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
          iterate 5 step
          finish
        · rcases a27 with _ | a28
          · refine ⟨cfg_AL_n_00 ((1, 0) :: L) R3, ?_, Or.inl ⟨.AL_n_00, (1, 0) :: L, R3, rfl⟩⟩
            unfold cfg_BR_n_n cfg_AL_n_00
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_1, encRight_d2_s1 R3, encLeft_d1_s0 L]
            iterate 2 step
            finish
          · refine
              ⟨cfg_AL_n_n ((1, 0) :: L) ((a28, 1) :: R3), ?_, Or.inl
                ⟨.AL_n_n, (1, 0) :: L, (a28, 1) :: R3, rfl⟩⟩
            unfold cfg_BR_n_n cfg_AL_n_n
            rw [encRight_mod2 (((a28 + 1) + 1) + 1) b2 R3, hb4_1, encRight_succ (a28 + 1 + 1) 1 R3,
              encRight_succ (a28 + 1) 1 R3, encRight_succ a28 1 R3, encRight_run_s1 a28 R3,
                encLeft_d1_s0 L]
            iterate 2 step
            finish

private theorem mode_AL_n_00_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL_n_00 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_AL_n_n [] ((1, 0) :: R), ?_, Or.inl ⟨.AL_n_n, [], (1, 0) :: R, rfl⟩⟩
    unfold cfg_AL_n_00 cfg_AL_n_n
    rw [encRight_d1_s0 R]
    iterate 3 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a8
      · rcases L3 with _ | ⟨⟨a9, b10⟩, L11⟩
        · rcases R with _ | ⟨⟨a16, b17⟩, R18⟩
          · refine ⟨cfg_BR_00_n [(2, 0)] [], ?_, Or.inl ⟨.BR_00_n, [(2, 0)], [], rfl⟩⟩
            unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encLeft_d2_s0 []]
            iterate 15 step
            finish
          · rcases mod2_cases b17 with hb19_0 | hb19_1
            · refine
                ⟨cfg_BR_00_n [(2, 0)] ((a16, 0) :: R18), ?_, Or.inl
                  ⟨.BR_00_n, [(2, 0)], (a16, 0) :: R18, rfl⟩⟩
              unfold cfg_AL_n_00 cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a16 b17 R18,
                hb19_0, encRight_run_s0 a16 R18, encLeft_d2_s0 []]
              iterate 15 step
              finish
            · refine
                ⟨cfg_BR_00_n [(2, 0)] ((a16, 1) :: R18), ?_, Or.inl
                  ⟨.BR_00_n, [(2, 0)], (a16, 1) :: R18, rfl⟩⟩
              unfold cfg_AL_n_00 cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a16 b17 R18,
                hb19_1, encRight_run_s1 a16 R18, encLeft_d2_s0 []]
              iterate 15 step
              finish
        · rcases mod3_cases b10 with hb12_0 | hb12_1 | hb12_2
          · rcases a9 with _ | a22
            · rcases L11 with _ | ⟨⟨a23, b24⟩, L25⟩
              · refine
                  ⟨cfg_AL_n_n [] ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                    ⟨.AL_n_n, [], (1, 0) :: (0, 1) :: R, rfl⟩⟩
                unfold cfg_AL_n_00 cfg_AL_n_n
                rw [encLeft_mod3 0 b2 (((0), b10) :: []), hb4_0, encLeft_d0_s0 (((0), b10) :: []),
                  encLeft_mod3 0 b10 [], hb12_0, encLeft_d0_s0 [], encRight_d1_s0 ((0, 1) :: R),
                    encRight_d0_s1 R]
                iterate 6 step
                finish
              · rcases mod3_cases b24 with hb26_0 | hb26_1 | hb26_2
                · refine
                    ⟨cfg_AL_n_n ((a23, 0) :: L25) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                      ⟨.AL_n_n, (a23, 0) :: L25, (1, 0) :: (0, 1) :: R, rfl⟩⟩
                  unfold cfg_AL_n_00 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a23, b24) :: L25)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a23, b24) :: L25)),
                      encLeft_mod3 0 b10 ((a23, b24) :: L25),
                        hb12_0, encLeft_d0_s0 ((a23, b24) :: L25), encLeft_mod3 a23 b24 L25,
                          hb26_0, encLeft_run_s0 a23 L25, encRight_d1_s0 ((0, 1) :: R),
                            encRight_d0_s1 R]
                  iterate 6 step
                  finish
                · refine
                    ⟨cfg_AL_n_n ((a23, 1) :: L25) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                      ⟨.AL_n_n, (a23, 1) :: L25, (1, 0) :: (0, 1) :: R, rfl⟩⟩
                  unfold cfg_AL_n_00 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a23, b24) :: L25)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a23, b24) :: L25)),
                      encLeft_mod3 0 b10 ((a23, b24) :: L25),
                        hb12_0, encLeft_d0_s0 ((a23, b24) :: L25), encLeft_mod3 a23 b24 L25,
                          hb26_1, encLeft_run_s1 a23 L25, encRight_d1_s0 ((0, 1) :: R),
                            encRight_d0_s1 R]
                  iterate 6 step
                  finish
                · refine
                    ⟨cfg_AL_n_n ((a23, 2) :: L25) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                      ⟨.AL_n_n, (a23, 2) :: L25, (1, 0) :: (0, 1) :: R, rfl⟩⟩
                  unfold cfg_AL_n_00 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a23, b24) :: L25)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a23, b24) :: L25)),
                      encLeft_mod3 0 b10 ((a23, b24) :: L25),
                        hb12_0, encLeft_d0_s0 ((a23, b24) :: L25), encLeft_mod3 a23 b24 L25,
                          hb26_2, encLeft_run_s2 a23 L25, encRight_d1_s0 ((0, 1) :: R),
                            encRight_d0_s1 R]
                  iterate 6 step
                  finish
            · refine
                ⟨cfg_AL_n_00 ((a22, 0) :: L11) ((0, 1) :: R), ?_, Or.inl
                  ⟨.AL_n_00, (a22, 0) :: L11, (0, 1) :: R, rfl⟩⟩
              unfold cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a22 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a22 + 1), b10) :: L11), encLeft_mod3 (a22 + 1) b10 L11,
                  hb12_0, encLeft_succ a22 0 L11, encLeft_run_s0 a22 L11, encRight_d0_s1 R]
              iterate 3 step
              finish
          · rcases a9 with _ | a30
            · refine
                ⟨cfg_BR_n_n (bumpHead L11) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.BR_n_n, bumpHead L11, (1, 0) :: (0, 1) :: R, rfl⟩⟩
              unfold cfg_AL_n_00 cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b10) :: L11), hb4_0, encLeft_d0_s0 (((0), b10) :: L11),
                encLeft_mod3 0 b10 L11, hb12_1, encLeft_d0_s1 L11, ← encLeft_cons_one L11,
                  encRight_d1_s0 ((0, 1) :: R), encRight_d0_s1 R]
              iterate 7 step
              finish
            · refine
                ⟨cfg_AL_n_00 ((a30, 1) :: L11) ((0, 1) :: R), ?_, Or.inl
                  ⟨.AL_n_00, (a30, 1) :: L11, (0, 1) :: R, rfl⟩⟩
              unfold cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a30 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a30 + 1), b10) :: L11), encLeft_mod3 (a30 + 1) b10 L11,
                  hb12_1, encLeft_succ a30 1 L11, encLeft_run_s1 a30 L11, encRight_d0_s1 R]
              iterate 3 step
              finish
          · rcases a9 with _ | a31
            · refine
                ⟨cfg_BR_n_n ((0, 0) :: L11) ((1, 0) :: (0, 1) :: R), ?_, Or.inl
                  ⟨.BR_n_n, (0, 0) :: L11, (1, 0) :: (0, 1) :: R, rfl⟩⟩
              unfold cfg_AL_n_00 cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b10) :: L11), hb4_0, encLeft_d0_s0 (((0), b10) :: L11),
                encLeft_mod3 0 b10 L11, hb12_2, encLeft_d0_s2 L11, encLeft_d0_s0 L11,
                  encRight_d1_s0 ((0, 1) :: R), encRight_d0_s1 R]
              iterate 7 step
              finish
            · refine
                ⟨cfg_AL_n_00 ((a31, 2) :: L11) ((0, 1) :: R), ?_, Or.inl
                  ⟨.AL_n_00, (a31, 2) :: L11, (0, 1) :: R, rfl⟩⟩
              unfold cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a31 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a31 + 1), b10) :: L11), encLeft_mod3 (a31 + 1) b10 L11,
                  hb12_2, encLeft_succ a31 2 L11, encLeft_run_s2 a31 L11, encRight_d0_s1 R]
              iterate 3 step
              finish
      · rcases a8 with _ | a32
        · refine
            ⟨cfg_BR_n_n (bumpHead L3) ((1, 1) :: R), ?_, Or.inl
              ⟨.BR_n_n, bumpHead L3, (1, 1) :: R, rfl⟩⟩
          unfold cfg_AL_n_00 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
            encRight_d1_s1 R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a32, 0) :: L3) ((1, 1) :: R), ?_, Or.inl
              ⟨.AL_n_n, (a32, 0) :: L3, (1, 1) :: R, rfl⟩⟩
          unfold cfg_AL_n_00 cfg_AL_n_n
          rw [encLeft_mod3 ((a32 + 1) + 1) b2 L3, hb4_0, encLeft_succ (a32 + 1) 0 L3,
            encLeft_succ a32 0 L3, encLeft_run_s0 a32 L3, encRight_d1_s1 R]
          iterate 2 step
          finish
    · rcases a1 with _ | a33
      · rcases R with _ | ⟨⟨a34, b35⟩, R36⟩
        · refine
            ⟨cfg_BR_00_n (bumpHead (bumpHead (bumpHead L3))) [], ?_, Or.inl
              ⟨.BR_00_n, bumpHead (bumpHead (bumpHead L3)), [], rfl⟩⟩
          unfold cfg_AL_n_00 cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
            ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
              ← encLeft_cons_one L3]
          iterate 15 step
          finish
        · rcases mod2_cases b35 with hb37_0 | hb37_1
          · refine
              ⟨cfg_BR_00_n (bumpHead (bumpHead (bumpHead L3))) ((a34, 0) :: R36), ?_, Or.inl
                ⟨.BR_00_n, bumpHead (bumpHead (bumpHead L3)), (a34, 0) :: R36, rfl⟩⟩
            unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a34 b35 R36, hb37_0,
              encRight_run_s0 a34 R36, ← encLeft_cons_one (bumpHead (bumpHead L3)),
                ← encLeft_cons_one (bumpHead L3), ← encLeft_cons_one L3]
            iterate 15 step
            finish
          · refine
              ⟨cfg_BR_00_n (bumpHead (bumpHead (bumpHead L3))) ((a34, 1) :: R36), ?_, Or.inl
                ⟨.BR_00_n, bumpHead (bumpHead (bumpHead L3)), (a34, 1) :: R36, rfl⟩⟩
            unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a34 b35 R36, hb37_1,
              encRight_run_s1 a34 R36, ← encLeft_cons_one (bumpHead (bumpHead L3)),
                ← encLeft_cons_one (bumpHead L3), ← encLeft_cons_one L3]
            iterate 15 step
            finish
      · rcases a33 with _ | a40
        · refine
            ⟨cfg_BR_n_n ((0, 0) :: L3) ((1, 1) :: R), ?_, Or.inl
              ⟨.BR_n_n, (0, 0) :: L3, (1, 1) :: R, rfl⟩⟩
          unfold cfg_AL_n_00 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3, encLeft_d0_s0 L3,
            encRight_d1_s1 R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a40, 1) :: L3) ((1, 1) :: R), ?_, Or.inl
              ⟨.AL_n_n, (a40, 1) :: L3, (1, 1) :: R, rfl⟩⟩
          unfold cfg_AL_n_00 cfg_AL_n_n
          rw [encLeft_mod3 ((a40 + 1) + 1) b2 L3, hb4_1, encLeft_succ (a40 + 1) 1 L3,
            encLeft_succ a40 1 L3, encLeft_run_s1 a40 L3, encRight_d1_s1 R]
          iterate 2 step
          finish
    · rcases a1 with _ | a41
      · rcases R with _ | ⟨⟨a42, b43⟩, R44⟩
        · refine ⟨cfg_BR_00_n ((2, 0) :: L3) [], ?_, Or.inl ⟨.BR_00_n, (2, 0) :: L3, [], rfl⟩⟩
          unfold cfg_AL_n_00 cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encLeft_d2_s0 L3]
          iterate 15 step
          finish
        · rcases mod2_cases b43 with hb45_0 | hb45_1
          · refine
              ⟨cfg_BR_00_n ((2, 0) :: L3) ((a42, 0) :: R44), ?_, Or.inl
                ⟨.BR_00_n, (2, 0) :: L3, (a42, 0) :: R44, rfl⟩⟩
            unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a42 b43 R44, hb45_0,
              encRight_run_s0 a42 R44, encLeft_d2_s0 L3]
            iterate 15 step
            finish
          · refine
              ⟨cfg_BR_00_n ((2, 0) :: L3) ((a42, 1) :: R44), ?_, Or.inl
                ⟨.BR_00_n, (2, 0) :: L3, (a42, 1) :: R44, rfl⟩⟩
            unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a42 b43 R44, hb45_1,
              encRight_run_s1 a42 R44, encLeft_d2_s0 L3]
            iterate 15 step
            finish
      · rcases a41 with _ | a48
        · refine
            ⟨cfg_BR_n_n ((0, 1) :: L3) ((1, 1) :: R), ?_, Or.inl
              ⟨.BR_n_n, (0, 1) :: L3, (1, 1) :: R, rfl⟩⟩
          unfold cfg_AL_n_00 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_2, encLeft_d1_s2 L3, encLeft_d0_s1 L3,
            encRight_d1_s1 R]
          iterate 3 step
          finish
        · refine
            ⟨cfg_AL_n_n ((a48, 2) :: L3) ((1, 1) :: R), ?_, Or.inl
              ⟨.AL_n_n, (a48, 2) :: L3, (1, 1) :: R, rfl⟩⟩
          unfold cfg_AL_n_00 cfg_AL_n_n
          rw [encLeft_mod3 ((a48 + 1) + 1) b2 L3, hb4_2, encLeft_succ (a48 + 1) 2 L3,
            encLeft_succ a48 2 L3, encLeft_run_s2 a48 L3, encRight_d1_s1 R]
          iterate 2 step
          finish

private theorem br_00_n_peel_step (L : List (ℕ × ℕ)) :
    ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead L) []) := by
  unfold cfg_BR_00_n
  rw [← encLeft_cons_one L]
  iterate 5 step
  finish

private theorem br_00_n_peel_all (L : List (ℕ × ℕ)) (k : ℕ) :
    ((cfg_BR_00_n L []) [target_tm]⊢* cfg_BR_00_n (bumpHead^[k] L) []) := by
  induction k generalizing L with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead L) []) := by
      exact br_00_n_peel_step L
    have hrest := ih (bumpHead L)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem br_00_n_peel_all_step (L : List (ℕ × ℕ)) (k : ℕ) :
    ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead^[k] (bumpHead L)) []) := by
  have hstep : ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead L) []) := by
    exact br_00_n_peel_step L
  have hrest := br_00_n_peel_all (bumpHead L) k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_BR_00_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_00_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine
      ⟨cfg_BR_00_n (bumpHead L) [], br_00_n_peel_all_step L 0, Or.inl
        ⟨.BR_00_n, bumpHead L, [], rfl⟩⟩
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · refine
          ⟨⟨some D,
            ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R3⟩⟩,
              ?_, Or.inr rfl⟩
        unfold cfg_BR_00_n
        rw [encRight_mod2 0 b2 R3, hb4_0, encRight_d0_s0 R3]
        iterate 1 step
        finish
      · rcases a7 with _ | a8
        · rcases R3 with _ | ⟨⟨a9, b10⟩, R11⟩
          · refine ⟨cfg_BR_n_n ((1, 2) :: L) [], ?_, Or.inl ⟨.BR_n_n, (1, 2) :: L, [], rfl⟩⟩
            unfold cfg_BR_00_n cfg_BR_n_n
            rw [encRight_mod2 ((0) + 1) b2 [], hb4_0, encRight_d1_s0 [], encLeft_d1_s2 L]
            iterate 3 step
            finish
          · rcases mod2_cases b10 with hb12_0 | hb12_1
            · refine
                ⟨cfg_BR_n_n ((1, 2) :: L) ((a9, 0) :: R11), ?_, Or.inl
                  ⟨.BR_n_n, (1, 2) :: L, (a9, 0) :: R11, rfl⟩⟩
              unfold cfg_BR_00_n cfg_BR_n_n
              rw [encRight_mod2 ((0) + 1) b2 ((a9, b10) :: R11), hb4_0,
                encRight_d1_s0 ((a9, b10) :: R11), encRight_mod2 a9 b10 R11, hb12_0,
                  encRight_run_s0 a9 R11, encLeft_d1_s2 L]
              iterate 3 step
              finish
            · refine
                ⟨cfg_BR_n_n ((1, 2) :: L) ((a9, 1) :: R11), ?_, Or.inl
                  ⟨.BR_n_n, (1, 2) :: L, (a9, 1) :: R11, rfl⟩⟩
              unfold cfg_BR_00_n cfg_BR_n_n
              rw [encRight_mod2 ((0) + 1) b2 ((a9, b10) :: R11), hb4_0,
                encRight_d1_s0 ((a9, b10) :: R11), encRight_mod2 a9 b10 R11, hb12_1,
                  encRight_run_s1 a9 R11, encLeft_d1_s2 L]
              iterate 3 step
              finish
        · rcases a8 with _ | a15
          · refine
              ⟨cfg_BR_n_n ((0, 1) :: L) ((1, 0) :: R3), ?_, Or.inl
                ⟨.BR_n_n, (0, 1) :: L, (1, 0) :: R3, rfl⟩⟩
            unfold cfg_BR_00_n cfg_BR_n_n
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_0, encRight_d2_s0 R3, encLeft_d0_s1 L,
              encRight_d1_s0 R3]
            iterate 5 step
            finish
          · refine
              ⟨cfg_AL_n_n ((1, 2) :: L) ((a15, 0) :: R3), ?_, Or.inl
                ⟨.AL_n_n, (1, 2) :: L, (a15, 0) :: R3, rfl⟩⟩
            unfold cfg_BR_00_n cfg_AL_n_n
            rw [encRight_mod2 (((a15 + 1) + 1) + 1) b2 R3, hb4_0, encRight_succ (a15 + 1 + 1) 0 R3,
              encRight_succ (a15 + 1) 0 R3, encRight_succ a15 0 R3, encRight_run_s0 a15 R3,
                encLeft_d1_s2 L]
            iterate 2 step
            finish
    · rcases a1 with _ | a16
      · refine
          ⟨⟨some D,
            ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L,
              (0 : Fin 2) >> encRight R3⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_BR_00_n
        rw [encRight_mod2 0 b2 R3, hb4_1, encRight_d0_s1 R3]
        iterate 1 step
        finish
      · rcases a16 with _ | a17
        · refine
            ⟨cfg_AL_n_n ((0, 2) :: L) (bumpHead (bumpHead R3)), ?_, Or.inl
              ⟨.AL_n_n, (0, 2) :: L, bumpHead (bumpHead R3), rfl⟩⟩
          unfold cfg_BR_00_n cfg_AL_n_n
          rw [encRight_mod2 ((0) + 1) b2 R3, hb4_1, encRight_d1_s1 R3, encLeft_d0_s2 L,
            ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
          iterate 5 step
          finish
        · rcases a17 with _ | a18
          · refine ⟨cfg_AL_n_00 ((1, 2) :: L) R3, ?_, Or.inl ⟨.AL_n_00, (1, 2) :: L, R3, rfl⟩⟩
            unfold cfg_BR_00_n cfg_AL_n_00
            rw [encRight_mod2 (((0) + 1) + 1) b2 R3, hb4_1, encRight_d2_s1 R3, encLeft_d1_s2 L]
            iterate 2 step
            finish
          · refine
              ⟨cfg_AL_n_n ((1, 2) :: L) ((a18, 1) :: R3), ?_, Or.inl
                ⟨.AL_n_n, (1, 2) :: L, (a18, 1) :: R3, rfl⟩⟩
            unfold cfg_BR_00_n cfg_AL_n_n
            rw [encRight_mod2 (((a18 + 1) + 1) + 1) b2 R3, hb4_1, encRight_succ (a18 + 1 + 1) 1 R3,
              encRight_succ (a18 + 1) 1 R3, encRight_succ a18 1 R3, encRight_run_s1 a18 R3,
                encLeft_d1_s2 L]
            iterate 2 step
            finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AL_n_n => exact mode_AL_n_n_closed L R
  | BR_n_n => exact mode_BR_n_n_closed L R
  | AL_n_00 => exact mode_AL_n_00_closed L R
  | BR_00_n => exact mode_BR_00_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AL_n_n, [(0, 0), (0, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_AL_n_n
  rw [encLeft_d0_s0 [(0, 0)], encLeft_d0_s0 [], encLeft_nil, encRight_succ 0 0 [],
    encRight_d0_s0 [], encRight_nil]
  execute 9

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
  refine Or.inl
    ⟨.AL_n_n, .BR_n_n, (1, 0), fun p => (p.1 + 1, p.2), fun R => bumpHead (bumpHead R), ?_, ?_⟩
  · intro s
    cases s <;> simp [bumpHead]
  · intro z L R
    rcases z with ⟨a, b⟩
    dsimp only [evalStackCfg]
    unfold cfg_AL_n_n cfg_BR_n_n
    rw [encLeft_d1_s0 ((a, b) :: L), encLeft_succ a b L, ← encRight_cons_one (bumpHead R),
      ← encRight_cons_one R]
    execute 3

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encLeft_run_s0] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb2, encLeft_run_s2] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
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
  | AL_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_n_n => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | AL_n_00 => exact ⟨A, .id [], .id [0, 0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_00_n => exact ⟨B, .id [0, 0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7B: Non-Empty `BR_00_n` Invariant, Halt-Free Modes & Contractions
-- ============================================================================

private theorem stepPlus_trans' {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

private theorem bumpHead_nonempty (L : List (ℕ × ℕ)) : bumpHead L ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [bumpHead]

/-- Step-closed invariant for ``: whenever `BR_00_n` is reached, `L` is non-empty. -/
private def Inv457 (m : StackMode) (L _R : List (ℕ × ℕ)) : Prop :=
  m = .BR_00_n → L ≠ []

private theorem init_reaches_inv457 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR_n_n [(0, 0)] []) ∧ Inv457 .BR_n_n [(0, 0)] [] := by
  refine ⟨?_, fun h => by cases h⟩
  have hL : encLeft [(0, 0)] = (1 : Fin 2) >> (0 : Fin 2) >> default := rfl
  have hR : encRight [] = default := rfl
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_BR_n_n
  rw [hL, hR]
  execute 1

/-- Mode `BR_n_n` is 100% halt-free on empty `R = []` and preserves `Inv457`. -/
private theorem mode_BR_n_n_nil_nonhalting_of_inv (L : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_BR_n_n L []) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R' := by
  rcases L with _ | ⟨⟨a7, b8⟩, L9⟩
  · refine ⟨.BR_00_n, [(0, 0)], [], ?_, fun _ => by simp⟩
    dsimp only [evalStackCfg]
    unfold cfg_BR_n_n cfg_BR_00_n
    rw [encLeft_d0_s0 []]
    iterate 5 step
    finish
  · rcases mod3_cases b8 with hb10_0 | hb10_1 | hb10_2
    · rcases a7 with _ | a14
      · refine ⟨.BR_n_n, bumpHead L9, [(1, 0)], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n
        rw [encLeft_mod3 0 b8 L9, hb10_0, encLeft_d0_s0 L9, ← encLeft_cons_one L9,
          encRight_d1_s0 []]
        iterate 3 step
        finish
      · refine ⟨.AL_n_n, (a14, 0) :: L9, [(1, 0)], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n cfg_AL_n_n
        rw [encLeft_mod3 (a14 + 1) b8 L9, hb10_0, encLeft_succ a14 0 L9, encLeft_run_s0 a14 L9,
          encRight_d1_s0 []]
        iterate 2 step
        finish
    · rcases a7 with _ | a15
      · refine ⟨.BR_n_n, (0, 0) :: L9, [(1, 0)], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n
        rw [encLeft_mod3 0 b8 L9, hb10_1, encLeft_d0_s1 L9, encLeft_d0_s0 L9, encRight_d1_s0 []]
        iterate 3 step
        finish
      · refine ⟨.AL_n_n, (a15, 1) :: L9, [(1, 0)], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n cfg_AL_n_n
        rw [encLeft_mod3 (a15 + 1) b8 L9, hb10_1, encLeft_succ a15 1 L9, encLeft_run_s1 a15 L9,
          encRight_d1_s0 []]
        iterate 2 step
        finish
    · rcases a7 with _ | a16
      · refine ⟨.BR_n_n, (0, 1) :: L9, [(1, 0)], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n
        rw [encLeft_mod3 0 b8 L9, hb10_2, encLeft_d0_s2 L9, encLeft_d0_s1 L9, encRight_d1_s0 []]
        iterate 3 step
        finish
      · refine ⟨.AL_n_n, (a16, 2) :: L9, [(1, 0)], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n cfg_AL_n_n
        rw [encLeft_mod3 (a16 + 1) b8 L9, hb10_2, encLeft_succ a16 2 L9, encLeft_run_s2 a16 L9,
          encRight_d1_s0 []]
        iterate 2 step
        finish

/-- Mode `BR_n_n` is 100% halt-free whenever `R = (a + 1, b) :: R3` (`a + 1 ≥ 1`) and preserves
  `Inv457`. -/
private theorem mode_BR_n_n_succ_nonhalting_of_inv (a b : ℕ) (L R3 : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_BR_n_n L ((a + 1, b) :: R3)) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      Inv457 m' L' R' := by
  rcases mod2_cases b with hb4_0 | hb4_1
  · rcases a with _ | a18
    · rcases R3 with _ | ⟨⟨a19, b20⟩, R21⟩
      · refine ⟨.BR_n_n, (1, 0) :: L, [], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n
        rw [encRight_mod2 ((0) + 1) b [], hb4_0, encRight_d1_s0 [], encLeft_d1_s0 L]
        iterate 3 step
        finish
      · rcases mod2_cases b20 with hb22_0 | hb22_1
        · refine ⟨.BR_n_n, (1, 0) :: L, (a19, 0) :: R21, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR_n_n
          rw [encRight_mod2 ((0) + 1) b ((a19, b20) :: R21), hb4_0,
            encRight_d1_s0 ((a19, b20) :: R21), encRight_mod2 a19 b20 R21, hb22_0,
              encRight_run_s0 a19 R21, encLeft_d1_s0 L]
          iterate 3 step
          finish
        · refine ⟨.BR_n_n, (1, 0) :: L, (a19, 1) :: R21, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR_n_n
          rw [encRight_mod2 ((0) + 1) b ((a19, b20) :: R21), hb4_0,
            encRight_d1_s0 ((a19, b20) :: R21), encRight_mod2 a19 b20 R21, hb22_1,
              encRight_run_s1 a19 R21, encLeft_d1_s0 L]
          iterate 3 step
          finish
    · rcases a18 with _ | a25
      · refine ⟨.BR_n_n, bumpHead L, (1, 0) :: R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n
        rw [encRight_mod2 (((0) + 1) + 1) b R3, hb4_0, encRight_d2_s0 R3, ← encLeft_cons_one L,
          encRight_d1_s0 R3]
        iterate 5 step
        finish
      · refine ⟨.AL_n_n, (1, 0) :: L, (a25, 0) :: R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n cfg_AL_n_n
        rw [encRight_mod2 (((a25 + 1) + 1) + 1) b R3, hb4_0, encRight_succ (a25 + 1 + 1) 0 R3,
          encRight_succ (a25 + 1) 0 R3, encRight_succ a25 0 R3, encRight_run_s0 a25 R3,
            encLeft_d1_s0 L]
        iterate 2 step
        finish
  · rcases a with _ | a27
    · refine ⟨.AL_n_n, (0, 0) :: L, bumpHead (bumpHead R3), ?_, fun h => by cases h⟩
      dsimp only [evalStackCfg]
      unfold cfg_BR_n_n cfg_AL_n_n
      rw [encRight_mod2 ((0) + 1) b R3, hb4_1, encRight_d1_s1 R3, encLeft_d0_s0 L,
        ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
      iterate 5 step
      finish
    · rcases a27 with _ | a28
      · refine ⟨.AL_n_00, (1, 0) :: L, R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n cfg_AL_n_00
        rw [encRight_mod2 (((0) + 1) + 1) b R3, hb4_1, encRight_d2_s1 R3, encLeft_d1_s0 L]
        iterate 2 step
        finish
      · refine ⟨.AL_n_n, (1, 0) :: L, (a28, 1) :: R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_n_n cfg_AL_n_n
        rw [encRight_mod2 (((a28 + 1) + 1) + 1) b R3, hb4_1, encRight_succ (a28 + 1 + 1) 1 R3,
          encRight_succ (a28 + 1) 1 R3, encRight_succ a28 1 R3, encRight_run_s1 a28 R3,
            encLeft_d1_s0 L]
        iterate 2 step
        finish

/-- Mode `BR_00_n` is 100% halt-free on empty `R = []` and preserves `Inv457`. -/
private theorem mode_BR_00_n_nil_nonhalting_of_inv (L : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_BR_00_n L []) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R' := by
  refine ⟨.BR_00_n, bumpHead L, [], ?_, fun _ => bumpHead_nonempty L⟩
  dsimp only [evalStackCfg]
  unfold cfg_BR_00_n
  rw [← encLeft_cons_one L]
  iterate 5 step
  finish

/-- Mode `BR_00_n` is 100% halt-free whenever `R = (a + 1, b) :: R3` (`a + 1 ≥ 1`) and preserves
  `Inv457`. -/
private theorem mode_BR_00_n_succ_nonhalting_of_inv (a b : ℕ) (L R3 : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_BR_00_n L ((a + 1, b) :: R3)) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      Inv457 m' L' R' := by
  rcases mod2_cases b with hb4_0 | hb4_1
  · rcases a with _ | a8
    · rcases R3 with _ | ⟨⟨a9, b10⟩, R11⟩
      · refine ⟨.BR_n_n, (1, 2) :: L, [], ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_00_n cfg_BR_n_n
        rw [encRight_mod2 ((0) + 1) b [], hb4_0, encRight_d1_s0 [], encLeft_d1_s2 L]
        iterate 3 step
        finish
      · rcases mod2_cases b10 with hb12_0 | hb12_1
        · refine ⟨.BR_n_n, (1, 2) :: L, (a9, 0) :: R11, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR_00_n cfg_BR_n_n
          rw [encRight_mod2 ((0) + 1) b ((a9, b10) :: R11), hb4_0,
            encRight_d1_s0 ((a9, b10) :: R11), encRight_mod2 a9 b10 R11,
              hb12_0, encRight_run_s0 a9 R11, encLeft_d1_s2 L]
          iterate 3 step
          finish
        · refine ⟨.BR_n_n, (1, 2) :: L, (a9, 1) :: R11, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR_00_n cfg_BR_n_n
          rw [encRight_mod2 ((0) + 1) b ((a9, b10) :: R11), hb4_0,
            encRight_d1_s0 ((a9, b10) :: R11), encRight_mod2 a9 b10 R11,
              hb12_1, encRight_run_s1 a9 R11, encLeft_d1_s2 L]
          iterate 3 step
          finish
    · rcases a8 with _ | a15
      · refine ⟨.BR_n_n, (0, 1) :: L, (1, 0) :: R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_00_n cfg_BR_n_n
        rw [encRight_mod2 (((0) + 1) + 1) b R3, hb4_0, encRight_d2_s0 R3, encLeft_d0_s1 L,
          encRight_d1_s0 R3]
        iterate 5 step
        finish
      · refine ⟨.AL_n_n, (1, 2) :: L, (a15, 0) :: R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_00_n cfg_AL_n_n
        rw [encRight_mod2 (((a15 + 1) + 1) + 1) b R3, hb4_0, encRight_succ (a15 + 1 + 1) 0 R3,
          encRight_succ (a15 + 1) 0 R3, encRight_succ a15 0 R3, encRight_run_s0 a15 R3,
            encLeft_d1_s2 L]
        iterate 2 step
        finish
  · rcases a with _ | a17
    · refine ⟨.AL_n_n, (0, 2) :: L, bumpHead (bumpHead R3), ?_, fun h => by cases h⟩
      dsimp only [evalStackCfg]
      unfold cfg_BR_00_n cfg_AL_n_n
      rw [encRight_mod2 ((0) + 1) b R3, hb4_1, encRight_d1_s1 R3, encLeft_d0_s2 L,
        ← encRight_cons_one (bumpHead R3), ← encRight_cons_one R3]
      iterate 5 step
      finish
    · rcases a17 with _ | a18
      · refine ⟨.AL_n_00, (1, 2) :: L, R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_00_n cfg_AL_n_00
        rw [encRight_mod2 (((0) + 1) + 1) b R3, hb4_1, encRight_d2_s1 R3, encLeft_d1_s2 L]
        iterate 2 step
        finish
      · refine ⟨.AL_n_n, (1, 2) :: L, (a18, 1) :: R3, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR_00_n cfg_AL_n_n
        rw [encRight_mod2 (((a18 + 1) + 1) + 1) b R3, hb4_1, encRight_succ (a18 + 1 + 1) 1 R3,
          encRight_succ (a18 + 1) 1 R3, encRight_succ a18 1 R3, encRight_run_s1 a18 R3,
            encLeft_d1_s2 L]
        iterate 2 step
        finish

/-- Single-step contraction in `AL_n_n` for `a + 2 ≥ 2` (`b = 0`). -/
private theorem al_n_n_ge2_s0_step (a : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a,
      0) :: L) (bumpHead (bumpHead R))) := by
  unfold cfg_AL_n_n
  rw [encLeft_succ (a + 1) 0 L, encLeft_succ a 0 L, encLeft_run_s0 a L,
    ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]
  iterate 2 step
  finish

/-- 2-step contraction in `AL_n_n` for `a + 4 ≥ 4` (`b = 0`). -/
private theorem al_n_n_ge2_s0_two_steps (a : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AL_n_n ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a,
      0) :: L) (bumpHead (bumpHead (bumpHead (bumpHead R))))) :=
  stepPlus_trans' (al_n_n_ge2_s0_step (a + 2) L R) (al_n_n_ge2_s0_step a L (bumpHead (bumpHead R)))

/-- 2-step `AL_n_00 → AL_n_n → AL_n_n` contraction for `a + 4 ≥ 4` (`b = 0`). -/
private theorem al_n_00_ge2_s0_two_steps (a : ℕ) (L R : List (ℕ × ℕ)) :
    ((cfg_AL_n_00 ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) ((3, 1) :: R)) := by
  have h1 : ((cfg_AL_n_00 ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a + 2, 0) :: L) ((1,
    1) :: R)) := by
    unfold cfg_AL_n_00 cfg_AL_n_n
    rw [encLeft_succ (a + 3) 0 L, encLeft_succ (a + 2) 0 L, encLeft_run_s0 (a + 2) L,
      encRight_d1_s1 R]
    iterate 2 step
    finish
  exact stepPlus_trans' h1 (al_n_n_ge2_s0_step a L ((1, 1) :: R))

/-- 2-step contraction in `BR_00_n` on empty `R = []`. -/
private theorem br_00_n_nil_two_steps (L : List (ℕ × ℕ)) :
    ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead (bumpHead L)) []) := by
  have h1 : ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead L) []) := by
    unfold cfg_BR_00_n; rw [← encLeft_cons_one L]; execute 5
  have h2 : ((cfg_BR_00_n (bumpHead L) []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead (bumpHead L)) []) :=
    by
    unfold cfg_BR_00_n; rw [← encLeft_cons_one (bumpHead L)]; execute 5
  exact stepPlus_trans' h1 h2

/-- Mode `AL_n_n` is 100% halt-free for all `L, R` and preserves `Inv457`. -/
private theorem mode_AL_n_n_nonhalting_of_inv (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_AL_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · rcases R with _ | ⟨⟨a8, b9⟩, R10⟩
    · refine ⟨.BR_n_n, [(0, 0)], [], ?_, fun h => by cases h⟩
      dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
      rw [encLeft_d0_s0 []]; execute 1
    · rcases mod2_cases b9 with hb11_0 | hb11_1
      · refine ⟨.BR_n_n, [(0, 0)], (a8, 0) :: R10, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a8 b9 R10, hb11_0, encRight_run_s0 a8 R10, encLeft_d0_s0 []]; execute 1
      · refine ⟨.BR_n_n, [(0, 0)], (a8, 1) :: R10, ?_, fun h => by cases h⟩
        dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
        rw [encRight_mod2 a8 b9 R10, hb11_1, encRight_run_s1 a8 R10, encLeft_d0_s0 []]; execute 1
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a14
      · rcases L3 with _ | ⟨⟨a15, b16⟩, L17⟩
        · rcases R with _ | ⟨⟨a22, b23⟩, R24⟩
          · refine ⟨.BR_00_n, [(0, 0)], [], ?_, fun _ => by simp⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 []]; execute 5
          · rcases mod2_cases b23 with hb25_0 | hb25_1
            · refine ⟨.BR_00_n, [(0, 0)], (a22, 0) :: R24, ?_, fun _ => by simp⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a22 b23 R24,
                hb25_0, encRight_run_s0 a22 R24]; execute 5
            · refine ⟨.BR_00_n, [(0, 0)], (a22, 1) :: R24, ?_, fun _ => by simp⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a22 b23 R24,
                hb25_1, encRight_run_s1 a22 R24]; execute 5
        · rcases mod3_cases b16 with hb18_0 | hb18_1 | hb18_2
          · rcases a15 with _ | a28
            · rcases L17 with _ | ⟨⟨a29, b30⟩, L31⟩
              · refine ⟨.AL_n_n, [], (1, 0) :: bumpHead R, ?_, fun h => by cases h⟩
                dsimp only [evalStackCfg]; unfold cfg_AL_n_n
                rw [encLeft_mod3 0 b2 (((0), b16) :: []), hb4_0, encLeft_d0_s0 (((0), b16) :: []),
                  encLeft_mod3 0 b16 [], hb18_0, encLeft_d0_s0 [], encRight_d1_s0 (bumpHead R),
                    ← encRight_cons_one R]; execute 6
              · rcases mod3_cases b30 with hb32_0 | hb32_1 | hb32_2
                · refine ⟨.AL_n_n, (a29, 0) :: L31, (1, 0) :: bumpHead R, ?_, fun h => by cases h⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b16) :: ((a29, b30) :: L31)), hb4_0,
                    encLeft_d0_s0 (((0), b16) :: ((a29, b30) :: L31)),
                      encLeft_mod3 0 b16 ((a29, b30) :: L31),
                        hb18_0, encLeft_d0_s0 ((a29, b30) :: L31), encLeft_mod3 a29 b30 L31,
                          hb32_0, encLeft_run_s0 a29 L31, encRight_d1_s0 (bumpHead R),
                            ← encRight_cons_one R]; execute 6
                · refine ⟨.AL_n_n, (a29, 1) :: L31, (1, 0) :: bumpHead R, ?_, fun h => by cases h⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b16) :: ((a29, b30) :: L31)), hb4_0,
                    encLeft_d0_s0 (((0), b16) :: ((a29, b30) :: L31)),
                      encLeft_mod3 0 b16 ((a29, b30) :: L31),
                        hb18_0, encLeft_d0_s0 ((a29, b30) :: L31), encLeft_mod3 a29 b30 L31,
                          hb32_1, encLeft_run_s1 a29 L31, encRight_d1_s0 (bumpHead R),
                            ← encRight_cons_one R]; execute 6
                · refine ⟨.AL_n_n, (a29, 2) :: L31, (1, 0) :: bumpHead R, ?_, fun h => by cases h⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b16) :: ((a29, b30) :: L31)), hb4_0,
                    encLeft_d0_s0 (((0), b16) :: ((a29, b30) :: L31)),
                      encLeft_mod3 0 b16 ((a29, b30) :: L31),
                        hb18_0, encLeft_d0_s0 ((a29, b30) :: L31), encLeft_mod3 a29 b30 L31,
                          hb32_2, encLeft_run_s2 a29 L31, encRight_d1_s0 (bumpHead R),
                            ← encRight_cons_one R]; execute 6
            · refine ⟨.AL_n_00, (a28, 0) :: L17, bumpHead R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a28 + 1), b16) :: L17),
                hb4_0, encLeft_d0_s0 (((a28 + 1), b16) :: L17), encLeft_mod3 (a28 + 1) b16 L17,
                  hb18_0, encLeft_succ a28 0 L17, encLeft_run_s0 a28 L17, ← encRight_cons_one R];
                    execute 3
          · rcases a15 with _ | a36
            · refine ⟨.BR_n_n, bumpHead L17, (1, 0) :: bumpHead R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b16) :: L17), hb4_0, encLeft_d0_s0 (((0), b16) :: L17),
                encLeft_mod3 0 b16 L17, hb18_1, encLeft_d0_s1 L17, ← encLeft_cons_one L17,
                  encRight_d1_s0 (bumpHead R), ← encRight_cons_one R]; execute 7
            · refine ⟨.AL_n_00, (a36, 1) :: L17, bumpHead R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a36 + 1), b16) :: L17),
                hb4_0, encLeft_d0_s0 (((a36 + 1), b16) :: L17), encLeft_mod3 (a36 + 1) b16 L17,
                  hb18_1, encLeft_succ a36 1 L17, encLeft_run_s1 a36 L17, ← encRight_cons_one R];
                    execute 3
          · rcases a15 with _ | a37
            · refine ⟨.BR_n_n, (0, 0) :: L17, (1, 0) :: bumpHead R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b16) :: L17), hb4_0, encLeft_d0_s0 (((0), b16) :: L17),
                encLeft_mod3 0 b16 L17, hb18_2, encLeft_d0_s2 L17, encLeft_d0_s0 L17,
                  encRight_d1_s0 (bumpHead R), ← encRight_cons_one R]; execute 7
            · refine ⟨.AL_n_00, (a37, 2) :: L17, bumpHead R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a37 + 1), b16) :: L17),
                hb4_0, encLeft_d0_s0 (((a37 + 1), b16) :: L17), encLeft_mod3 (a37 + 1) b16 L17,
                  hb18_2, encLeft_succ a37 2 L17, encLeft_run_s2 a37 L17, ← encRight_cons_one R];
                    execute 3
      · rcases a14 with _ | a38
        · refine ⟨.BR_n_n, bumpHead L3, bumpHead (bumpHead R), ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]; execute 3
        · refine ⟨.AL_n_n, (a38, 0) :: L3, bumpHead (bumpHead R), ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n
          rw [encLeft_mod3 ((a38 + 1) + 1) b2 L3, hb4_0, encLeft_succ (a38 + 1) 0 L3,
            encLeft_succ a38 0 L3, encLeft_run_s0 a38 L3, ← encRight_cons_one (bumpHead R),
              ← encRight_cons_one R]; execute 2
    · rcases a1 with _ | a39
      · rcases R with _ | ⟨⟨a40, b41⟩, R42⟩
        · refine ⟨.BR_00_n, bumpHead L3, [], ?_, fun _ => bumpHead_nonempty L3⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, ← encLeft_cons_one L3]; execute 5
        · rcases mod2_cases b41 with hb43_0 | hb43_1
          · refine ⟨.BR_00_n, bumpHead L3, (a40, 0) :: R42, ?_, fun _ => bumpHead_nonempty L3⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a40 b41 R42, hb43_0,
              encRight_run_s0 a40 R42, ← encLeft_cons_one L3]; execute 5
          · refine ⟨.BR_00_n, bumpHead L3, (a40, 1) :: R42, ?_, fun _ => bumpHead_nonempty L3⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a40 b41 R42, hb43_1,
              encRight_run_s1 a40 R42, ← encLeft_cons_one L3]; execute 5
      · rcases a39 with _ | a46
        · refine ⟨.BR_n_n, (0, 0) :: L3, bumpHead (bumpHead R), ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3, encLeft_d0_s0 L3,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]; execute 3
        · refine ⟨.AL_n_n, (a46, 1) :: L3, bumpHead (bumpHead R), ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n
          rw [encLeft_mod3 ((a46 + 1) + 1) b2 L3, hb4_1, encLeft_succ (a46 + 1) 1 L3,
            encLeft_succ a46 1 L3, encLeft_run_s1 a46 L3, ← encRight_cons_one (bumpHead R),
              ← encRight_cons_one R]; execute 2
    · rcases a1 with _ | a47
      · rcases R with _ | ⟨⟨a48, b49⟩, R50⟩
        · refine ⟨.BR_00_n, (0, 0) :: L3, [], ?_, fun _ => by simp⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encLeft_d0_s0 L3]; execute 5
        · rcases mod2_cases b49 with hb51_0 | hb51_1
          · refine ⟨.BR_00_n, (0, 0) :: L3, (a48, 0) :: R50, ?_, fun _ => by simp⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a48 b49 R50, hb51_0,
              encRight_run_s0 a48 R50, encLeft_d0_s0 L3]; execute 5
          · refine ⟨.BR_00_n, (0, 0) :: L3, (a48, 1) :: R50, ?_, fun _ => by simp⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a48 b49 R50, hb51_1,
              encRight_run_s1 a48 R50, encLeft_d0_s0 L3]; execute 5
      · rcases a47 with _ | a54
        · refine ⟨.BR_n_n, (0, 1) :: L3, bumpHead (bumpHead R), ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_2, encLeft_d1_s2 L3, encLeft_d0_s1 L3,
            ← encRight_cons_one (bumpHead R), ← encRight_cons_one R]; execute 3
        · refine ⟨.AL_n_n, (a54, 2) :: L3, bumpHead (bumpHead R), ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_n
          rw [encLeft_mod3 ((a54 + 1) + 1) b2 L3, hb4_2, encLeft_succ (a54 + 1) 2 L3,
            encLeft_succ a54 2 L3, encLeft_run_s2 a54 L3, ← encRight_cons_one (bumpHead R),
              ← encRight_cons_one R]; execute 2

/-- Mode `AL_n_00` is 100% halt-free for all `L, R` and preserves `Inv457`. -/
private theorem mode_AL_n_00_nonhalting_of_inv (L R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_AL_n_00 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨.AL_n_n, [], (1, 0) :: R, ?_, fun h => by cases h⟩
    dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
    rw [encRight_d1_s0 R]; execute 3
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a8
      · rcases L3 with _ | ⟨⟨a9, b10⟩, L11⟩
        · rcases R with _ | ⟨⟨a16, b17⟩, R18⟩
          · refine ⟨.BR_00_n, [(2, 0)], [], ?_, fun _ => by simp⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encLeft_d2_s0 []]; execute 15
          · rcases mod2_cases b17 with hb19_0 | hb19_1
            · refine ⟨.BR_00_n, [(2, 0)], (a16, 0) :: R18, ?_, fun _ => by simp⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a16 b17 R18,
                hb19_0, encRight_run_s0 a16 R18, encLeft_d2_s0 []]; execute 15
            · refine ⟨.BR_00_n, [(2, 0)], (a16, 1) :: R18, ?_, fun _ => by simp⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
              rw [encLeft_mod3 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_mod2 a16 b17 R18,
                hb19_1, encRight_run_s1 a16 R18, encLeft_d2_s0 []]; execute 15
        · rcases mod3_cases b10 with hb12_0 | hb12_1 | hb12_2
          · rcases a9 with _ | a22
            · rcases L11 with _ | ⟨⟨a23, b24⟩, L25⟩
              · refine ⟨.AL_n_n, [], (1, 0) :: (0, 1) :: R, ?_, fun h => by cases h⟩
                dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
                rw [encLeft_mod3 0 b2 (((0), b10) :: []), hb4_0, encLeft_d0_s0 (((0), b10) :: []),
                  encLeft_mod3 0 b10 [], hb12_0, encLeft_d0_s0 [], encRight_d1_s0 ((0, 1) :: R),
                    encRight_d0_s1 R]; execute 6
              · rcases mod3_cases b24 with hb26_0 | hb26_1 | hb26_2
                · refine ⟨.AL_n_n, (a23, 0) :: L25, (1, 0) :: (0, 1) :: R, ?_, fun h => by cases h⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a23, b24) :: L25)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a23, b24) :: L25)),
                      encLeft_mod3 0 b10 ((a23, b24) :: L25),
                        hb12_0, encLeft_d0_s0 ((a23, b24) :: L25), encLeft_mod3 a23 b24 L25,
                          hb26_0, encLeft_run_s0 a23 L25, encRight_d1_s0 ((0, 1) :: R),
                            encRight_d0_s1 R]; execute 6
                · refine ⟨.AL_n_n, (a23, 1) :: L25, (1, 0) :: (0, 1) :: R, ?_, fun h => by cases h⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a23, b24) :: L25)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a23, b24) :: L25)),
                      encLeft_mod3 0 b10 ((a23, b24) :: L25),
                        hb12_0, encLeft_d0_s0 ((a23, b24) :: L25), encLeft_mod3 a23 b24 L25,
                          hb26_1, encLeft_run_s1 a23 L25, encRight_d1_s0 ((0, 1) :: R),
                            encRight_d0_s1 R]; execute 6
                · refine ⟨.AL_n_n, (a23, 2) :: L25, (1, 0) :: (0, 1) :: R, ?_, fun h => by cases h⟩
                  dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
                  rw [encLeft_mod3 0 b2 (((0), b10) :: ((a23, b24) :: L25)), hb4_0,
                    encLeft_d0_s0 (((0), b10) :: ((a23, b24) :: L25)),
                      encLeft_mod3 0 b10 ((a23, b24) :: L25),
                        hb12_0, encLeft_d0_s0 ((a23, b24) :: L25), encLeft_mod3 a23 b24 L25,
                          hb26_2, encLeft_run_s2 a23 L25, encRight_d1_s0 ((0, 1) :: R),
                            encRight_d0_s1 R]; execute 6
            · refine ⟨.AL_n_00, (a22, 0) :: L11, (0, 1) :: R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a22 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a22 + 1), b10) :: L11), encLeft_mod3 (a22 + 1) b10 L11,
                  hb12_0, encLeft_succ a22 0 L11, encLeft_run_s0 a22 L11, encRight_d0_s1 R];
                    execute 3
          · rcases a9 with _ | a30
            · refine ⟨.BR_n_n, bumpHead L11, (1, 0) :: (0, 1) :: R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b10) :: L11), hb4_0, encLeft_d0_s0 (((0), b10) :: L11),
                encLeft_mod3 0 b10 L11, hb12_1, encLeft_d0_s1 L11, ← encLeft_cons_one L11,
                  encRight_d1_s0 ((0, 1) :: R), encRight_d0_s1 R]; execute 7
            · refine ⟨.AL_n_00, (a30, 1) :: L11, (0, 1) :: R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a30 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a30 + 1), b10) :: L11), encLeft_mod3 (a30 + 1) b10 L11,
                  hb12_1, encLeft_succ a30 1 L11, encLeft_run_s1 a30 L11, encRight_d0_s1 R];
                    execute 3
          · rcases a9 with _ | a31
            · refine ⟨.BR_n_n, (0, 0) :: L11, (1, 0) :: (0, 1) :: R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_n_n
              rw [encLeft_mod3 0 b2 (((0), b10) :: L11), hb4_0, encLeft_d0_s0 (((0), b10) :: L11),
                encLeft_mod3 0 b10 L11, hb12_2, encLeft_d0_s2 L11, encLeft_d0_s0 L11,
                  encRight_d1_s0 ((0, 1) :: R), encRight_d0_s1 R]; execute 7
            · refine ⟨.AL_n_00, (a31, 2) :: L11, (0, 1) :: R, ?_, fun h => by cases h⟩
              dsimp only [evalStackCfg]; unfold cfg_AL_n_00
              rw [encLeft_mod3 0 b2 (((a31 + 1), b10) :: L11),
                hb4_0, encLeft_d0_s0 (((a31 + 1), b10) :: L11), encLeft_mod3 (a31 + 1) b10 L11,
                  hb12_2, encLeft_succ a31 2 L11, encLeft_run_s2 a31 L11, encRight_d0_s1 R];
                    execute 3
      · rcases a8 with _ | a32
        · refine ⟨.BR_n_n, bumpHead L3, (1, 1) :: R, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, ← encLeft_cons_one L3,
            encRight_d1_s1 R]; execute 3
        · refine ⟨.AL_n_n, (a32, 0) :: L3, (1, 1) :: R, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
          rw [encLeft_mod3 ((a32 + 1) + 1) b2 L3, hb4_0, encLeft_succ (a32 + 1) 0 L3,
            encLeft_succ a32 0 L3, encLeft_run_s0 a32 L3, encRight_d1_s1 R]; execute 2
    · rcases a1 with _ | a33
      · rcases R with _ | ⟨⟨a34, b35⟩, R36⟩
        · refine ⟨.BR_00_n, bumpHead (bumpHead (bumpHead L3)), [], ?_, fun _ => bumpHead_nonempty _⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
            ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
              ← encLeft_cons_one L3]; execute 15
        · rcases mod2_cases b35 with hb37_0 | hb37_1
          · refine
              ⟨.BR_00_n, bumpHead (bumpHead (bumpHead L3)), (a34, 0) :: R36,
                ?_, fun _ => bumpHead_nonempty _⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a34 b35 R36, hb37_0,
              encRight_run_s0 a34 R36, ← encLeft_cons_one (bumpHead (bumpHead L3)),
                ← encLeft_cons_one (bumpHead L3), ← encLeft_cons_one L3]; execute 15
          · refine
              ⟨.BR_00_n, bumpHead (bumpHead (bumpHead L3)), (a34, 1) :: R36,
                ?_, fun _ => bumpHead_nonempty _⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod2 a34 b35 R36, hb37_1,
              encRight_run_s1 a34 R36, ← encLeft_cons_one (bumpHead (bumpHead L3)),
                ← encLeft_cons_one (bumpHead L3), ← encLeft_cons_one L3]; execute 15
      · rcases a33 with _ | a40
        · refine ⟨.BR_n_n, (0, 0) :: L3, (1, 1) :: R, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3, encLeft_d0_s0 L3,
            encRight_d1_s1 R]; execute 3
        · refine ⟨.AL_n_n, (a40, 1) :: L3, (1, 1) :: R, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
          rw [encLeft_mod3 ((a40 + 1) + 1) b2 L3, hb4_1, encLeft_succ (a40 + 1) 1 L3,
            encLeft_succ a40 1 L3, encLeft_run_s1 a40 L3, encRight_d1_s1 R]; execute 2
    · rcases a1 with _ | a41
      · rcases R with _ | ⟨⟨a42, b43⟩, R44⟩
        · refine ⟨.BR_00_n, (2, 0) :: L3, [], ?_, fun _ => by simp⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
          rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encLeft_d2_s0 L3]; execute 15
        · rcases mod2_cases b43 with hb45_0 | hb45_1
          · refine ⟨.BR_00_n, (2, 0) :: L3, (a42, 0) :: R44, ?_, fun _ => by simp⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a42 b43 R44, hb45_0,
              encRight_run_s0 a42 R44, encLeft_d2_s0 L3]; execute 15
          · refine ⟨.BR_00_n, (2, 0) :: L3, (a42, 1) :: R44, ?_, fun _ => by simp⟩
            dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_00_n
            rw [encLeft_mod3 0 b2 L3, hb4_2, encLeft_d0_s2 L3, encRight_mod2 a42 b43 R44, hb45_1,
              encRight_run_s1 a42 R44, encLeft_d2_s0 L3]; execute 15
      · rcases a41 with _ | a48
        · refine ⟨.BR_n_n, (0, 1) :: L3, (1, 1) :: R, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_BR_n_n
          rw [encLeft_mod3 ((0) + 1) b2 L3, hb4_2, encLeft_d1_s2 L3, encLeft_d0_s1 L3,
            encRight_d1_s1 R]; execute 3
        · refine ⟨.AL_n_n, (a48, 2) :: L3, (1, 1) :: R, ?_, fun h => by cases h⟩
          dsimp only [evalStackCfg]; unfold cfg_AL_n_00 cfg_AL_n_n
          rw [encLeft_mod3 ((a48 + 1) + 1) b2 L3, hb4_2, encLeft_succ (a48 + 1) 2 L3,
            encLeft_succ a48 2 L3, encLeft_run_s2 a48 L3, encRight_d1_s1 R]; execute 2

/-- Configuration predicate lifting `Inv457` to `Cfg (Fin 2) (Fin 6)`. -/
private def ValidStack457 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, Inv457 m L R ∧ cfg = evalStackCfg m L R

private theorem init_reaches_validStack457 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack457 cfg₀ := by
  obtain ⟨hstep, hinv⟩ := init_reaches_inv457
  exact ⟨evalStackCfg .BR_n_n [(0, 0)] [], hstep, .BR_n_n, [(0, 0)], [], hinv, rfl⟩

/-- `ValidStack457` is step-closed up to the `R = (0, b) :: R3` halting branches in `BR_n_n` and
  `BR_00_n`. -/
private theorem validStack457_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack457 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack457 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, hInv, rfl⟩
  cases m with
  | AL_n_n =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_AL_n_n_nonhalting_of_inv L R
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | AL_n_00 =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_AL_n_00_nonhalting_of_inv L R
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | BR_n_n =>
    rcases R with _ | ⟨⟨_ | a, b⟩, R3⟩
    · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_BR_n_n_nil_nonhalting_of_inv L
      exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · refine ⟨⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, encRight R3⟩⟩, ?_, Or.inr rfl⟩
        dsimp only [evalStackCfg]; unfold cfg_BR_n_n
        rw [encRight_mod2 0 b R3, hb0, encRight_d0_s0 R3]; execute 1
      · refine ⟨⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, (0 : Fin 2) >> encRight R3⟩⟩, ?_, Or.inr rfl⟩
        dsimp only [evalStackCfg]; unfold cfg_BR_n_n
        rw [encRight_mod2 0 b R3, hb1, encRight_d0_s1 R3]; execute 1
    · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_BR_n_n_succ_nonhalting_of_inv a b L R3
      exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | BR_00_n =>
    rcases R with _ | ⟨⟨_ | a, b⟩, R3⟩
    · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_BR_00_n_nil_nonhalting_of_inv L
      exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
    · rcases mod2_cases b with hb0 | hb1
      · refine
          ⟨⟨some D,
            ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R3⟩⟩,
              ?_, Or.inr rfl⟩
        dsimp only [evalStackCfg]; unfold cfg_BR_00_n
        rw [encRight_mod2 0 b R3, hb0, encRight_d0_s0 R3]; execute 1
      · refine
          ⟨⟨some D,
            ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L,
              (0 : Fin 2) >> encRight R3⟩⟩, ?_, Or.inr rfl⟩
        dsimp only [evalStackCfg]; unfold cfg_BR_00_n
        rw [encRight_mod2 0 b R3, hb1, encRight_d0_s1 R3]; execute 1
    · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_BR_00_n_succ_nonhalting_of_inv a b L R3
      exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩

-- ============================================================================
-- Section 7C: Explicit `ValidStack457` Halting Counterexamples & Preimages
-- ============================================================================

/-- Halting `ValidStack457` configuration at `cfg_BR_n_n L ((0, 0) :: R3)`. -/
private theorem validStack457_halt_BR_n_n_zero_s0 (L R3 : List (ℕ × ℕ)) :
    ValidStack457 (cfg_BR_n_n L ((0, 0) :: R3)) ∧
    ∃ cfg', ((cfg_BR_n_n L ((0, 0) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have hInv : Inv457 .BR_n_n L ((0, 0) :: R3) := fun h => by cases h
  refine ⟨⟨.BR_n_n, L, (0, 0) :: R3, hInv, rfl⟩,
    ⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, encRight R3⟩⟩, ?_, rfl⟩
  unfold cfg_BR_n_n; rw [encRight_d0_s0 R3]; execute 1

/-- Halting `ValidStack457` configuration at `cfg_BR_n_n L ((0, 1) :: R3)`. -/
private theorem validStack457_halt_BR_n_n_zero_s1 (L R3 : List (ℕ × ℕ)) :
    ValidStack457 (cfg_BR_n_n L ((0, 1) :: R3)) ∧
    ∃ cfg', ((cfg_BR_n_n L ((0, 1) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have hInv : Inv457 .BR_n_n L ((0, 1) :: R3) := fun h => by cases h
  refine ⟨⟨.BR_n_n, L, (0, 1) :: R3, hInv, rfl⟩,
    ⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, (0 : Fin 2) >> encRight R3⟩⟩, ?_, rfl⟩
  unfold cfg_BR_n_n; rw [encRight_d0_s1 R3]; execute 1

/-- Halting `ValidStack457` configuration at `cfg_BR_00_n ((a, b) :: L') ((0, 0) :: R3)`. -/
private theorem validStack457_halt_BR_00_n_zero_s0 (a b : ℕ) (L' R3 : List (ℕ × ℕ)) :
    ValidStack457 (cfg_BR_00_n ((a, b) :: L') ((0, 0) :: R3)) ∧
    ∃ cfg', ((cfg_BR_00_n ((a, b) :: L') ((0, 0) :: R3)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have hInv : Inv457 .BR_00_n ((a, b) :: L') ((0, 0) :: R3) := fun _ => by simp
  refine ⟨⟨.BR_00_n, (a, b) :: L', (0, 0) :: R3, hInv, rfl⟩,
    ⟨some D,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((a, b) :: L'), encRight R3⟩⟩,
        ?_, rfl⟩
  unfold cfg_BR_00_n; rw [encRight_d0_s0 R3]; execute 1

/-- Halting `ValidStack457` configuration at `cfg_BR_00_n ((a, b) :: L') ((0, 1) :: R3)`. -/
private theorem validStack457_halt_BR_00_n_zero_s1 (a b : ℕ) (L' R3 : List (ℕ × ℕ)) :
    ValidStack457 (cfg_BR_00_n ((a, b) :: L') ((0, 1) :: R3)) ∧
    ∃ cfg', ((cfg_BR_00_n ((a, b) :: L') ((0, 1) :: R3)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have hInv : Inv457 .BR_00_n ((a, b) :: L') ((0, 1) :: R3) := fun _ => by simp
  refine ⟨⟨.BR_00_n, (a, b) :: L', (0, 1) :: R3, hInv, rfl⟩,
    ⟨some D,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft ((a, b) :: L'),
        (0 : Fin 2) >> encRight R3⟩⟩, ?_, rfl⟩
  unfold cfg_BR_00_n; rw [encRight_d0_s1 R3]; execute 1

/-- Multi-step halting preimage in `AL_n_n` on empty `L = []` and `R = (0, 0) :: R3`. -/
private theorem validStack457_halt_AL_n_n_nil_zero (R3 : List (ℕ × ℕ)) :
    ValidStack457 (cfg_AL_n_n [] ((0, 0) :: R3)) ∧
    ∃ cfg', ((cfg_AL_n_n [] ((0, 0) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have hInv : Inv457 .AL_n_n [] ((0, 0) :: R3) := fun h => by cases h
  refine ⟨⟨.AL_n_n, [], (0, 0) :: R3, hInv, rfl⟩, ?_⟩
  have h1 : ((cfg_AL_n_n [] ((0, 0) :: R3)) [target_tm]⊢⁺ cfg_BR_n_n [(0, 0)] ((0, 0) :: R3)) := by
    unfold cfg_AL_n_n cfg_BR_n_n
    rw [encRight_d0_s0 R3, encLeft_d0_s0 []]; execute 1
  obtain ⟨_, cfg', h2, hnone⟩ := validStack457_halt_BR_n_n_zero_s0 [(0, 0)] R3
  exact ⟨cfg', stepPlus_trans' h1 h2, hnone⟩

/-- Multi-step halting preimage in `AL_n_00` from `L = [(0, 0), (1, 0)]` and *arbitrary* `R`:
 `AL_n_00 [(0, 0), (1, 0)] R` synthesizes `(0, 1)` on the front of `R`, turns around into
 `BR_00_n [(2, 0)] ((0, 1) :: R)`,
   and halts in 19 steps total (even when `R = []` has no `0`-blocks). -/
private theorem validStack457_halt_AL_n_00_push_zero_s1 (R : List (ℕ × ℕ)) :
    ValidStack457 (cfg_AL_n_00 [(0, 0), (1, 0)] R) ∧
    ∃ cfg', ((cfg_AL_n_00 [(0, 0), (1, 0)] R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have hInv : Inv457 .AL_n_00 [(0, 0), (1, 0)] R := fun h => by cases h
  refine ⟨⟨.AL_n_00, [(0, 0), (1, 0)], R, hInv, rfl⟩, ?_⟩
  have h1 : ((cfg_AL_n_00 [(0, 0), (1, 0)] R) [target_tm]⊢⁺ cfg_AL_n_00 [(0, 0)] ((0,
    1) :: R)) := by
    unfold cfg_AL_n_00
    rw [encLeft_d0_s0 [(1, 0)], encLeft_d1_s0 [], encLeft_d0_s0 [], encRight_d0_s1 R]; execute 3
  have h2 : ((cfg_AL_n_00 [(0, 0)] ((0, 1) :: R)) [target_tm]⊢⁺ cfg_BR_00_n [(2, 0)] ((0,
    1) :: R)) := by
    unfold cfg_AL_n_00 cfg_BR_00_n
    rw [encLeft_d0_s0 [], encRight_d0_s1 R, encLeft_d2_s0 []]; execute 15
  obtain ⟨_, cfg', h3, hnone⟩ := validStack457_halt_BR_00_n_zero_s1 2 0 [] R
  exact ⟨cfg', stepPlus_trans' h1 (stepPlus_trans' h2 h3), hnone⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 3, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.AL_n_n, .BR_n_n, .AL_n_00, .BR_00_n], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB
