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
# Busy Beaver Holdout `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`

Formal `HasStackReduction` proof for `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`,
a 5-mode asymmetric `(3, 1)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-3
left-separator sweeps.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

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
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl

private def encLeftRem : ℕ → ℕ → List (ℕ × ℕ) → ListBlank (Fin 2)
  | 0, b, L => (([0] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft L
  | a + 1, b, L => (1 : Fin 2) >> encLeftRem a b L

private def encRightRem : ℕ → ℕ → List (ℕ × ℕ) → ListBlank (Fin 2)
  | 0, _, R => (0 : Fin 2) >> encRight R
  | d + 1, b, R => (1 : Fin 2) >> encRightRem d b R

@[simp] private theorem encLeftRem_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeftRem 0 b L = (([0] : List (Fin 2)) ^ (1 + b % 3)) +> encLeft L := rfl
@[simp] private theorem encLeftRem_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeftRem (a + 1) b L = (1 : Fin 2) >> encLeftRem a b L := rfl
@[simp] private theorem encLeftRem_one (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeftRem 1 b L = (1 : Fin 2) >> encLeftRem 0 b L := rfl
@[simp] private theorem encLeftRem_two (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeftRem 2 b L = (1 : Fin 2) >> (1 : Fin 2) >> encLeftRem 0 b L := rfl

@[simp] private theorem encRightRem_zero (b : ℕ) (R : List (ℕ × ℕ)) :
    encRightRem 0 b R = (0 : Fin 2) >> encRight R := rfl
@[simp] private theorem encRightRem_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRightRem (d + 1) b R = (1 : Fin 2) >> encRightRem d b R := rfl
@[simp] private theorem encRightRem_one (b : ℕ) (R : List (ℕ × ℕ)) :
    encRightRem 1 b R = (1 : Fin 2) >> encRightRem 0 b R := rfl
@[simp] private theorem encRightRem_two (b : ℕ) (R : List (ℕ × ℕ)) :
    encRightRem 2 b R = (1 : Fin 2) >> (1 : Fin 2) >> encRightRem 0 b R := rfl

private theorem encLeft_cons_rem (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = (1 : Fin 2) >> encLeftRem a b L := by
  simp only [encLeft_cons]
  induction a with
  | zero => rfl
  | succ k ih =>
    rw [show 1 * (k + 1) + 1 = 1 + (1 * k + 1) by omega, list_pow_add, listblank_append_right_assoc]
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil, encLeftRem_succ]
    rw [← ih]
    rfl

private theorem encRight_cons_rem (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = (1 : Fin 2) >> encRightRem d b R := by
  simp only [encRight_cons, Nat.mod_one]
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [show 1 * (k + 1) + 1 = 1 + (1 * k + 1) by omega, list_pow_add, listblank_append_right_assoc]
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil, encRightRem_succ]
    rw [← ih]
    rfl

@[simp] private theorem mod3_0 : 0 % 3 = 0 := rfl
@[simp] private theorem mod3_1 : 1 % 3 = 1 := rfl
@[simp] private theorem mod3_2 : 2 % 3 = 2 := rfl
@[simp] private theorem pow0_1 : ([0] : List (Fin 2)) ^ (1 + 0) = [0] := rfl
@[simp] private theorem pow0_2 : ([0] : List (Fin 2)) ^ (1 + 1) = [0, 0] := rfl
@[simp] private theorem pow0_3 : ([0] : List (Fin 2)) ^ (1 + 2) = [0, 0, 0] := rfl

@[simp] private theorem encLeft_bumpHead (L : List (ℕ × ℕ)) :
    encLeft (bumpHead L) = (1 : Fin 2) >> encLeft L := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp only [bumpHead, encLeft_cons_rem, encLeftRem_zero, mod3_0, pow0_1, listblank_append_cons,
      listblank_append_nil, encLeft_nil, zero_cons_default]
  · simp only [bumpHead, encLeft_cons_rem, encLeftRem_succ]

@[simp] private theorem encRight_bumpHead (R : List (ℕ × ℕ)) :
    encRight (bumpHead R) = (1 : Fin 2) >> encRight R := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp only [bumpHead, encRight_cons_rem, encRightRem_zero, encRight_nil, zero_cons_default]
  · simp only [bumpHead, encRight_cons_rem, encRightRem_succ]


local macro "norm_cfg" : tactic => `(tactic|
  try simp only [encLeft_nil, encRight_nil, encLeft_cons_rem, encRight_cons_rem,
    encLeftRem_zero, encRightRem_zero, encLeftRem_succ, encRightRem_succ,
    encLeftRem_one, encLeftRem_two, encRightRem_one, encRightRem_two,
    encLeft_bumpHead, encRight_bumpHead, mod3_0, mod3_1, mod3_2,
    pow0_1, pow0_2, pow0_3, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail, zero_cons_default])

local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail, zero_cons_default]
  apply step_stepStar_stepPlus (by rfl)
  try simp only [Turing.Tape.move, Tape.write, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      zero_cons_default]))

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  try simp only [multiStep_zero, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail,
      zero_cons_default]
  rfl))

private def cfg_DR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> (encRight R)

private def cfg_DL_n_10 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} ([1, 0] +> encRight R)

private def cfg_C0_0_0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, [0] +> encLeft L, [0] +> encRight R⟩⟩

private def cfg_CR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{C}}> (encRight R)

private def cfg_D0_00_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, [0, 0] +> encLeft L, encRight R⟩⟩

private inductive StackMode
  | DR_n_n
  | DL_n_10
  | C0_0_0
  | CR_n_n
  | D0_00_n
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .DR_n_n, L, R => cfg_DR_n_n L R
  | .DL_n_10, L, R => cfg_DL_n_10 L R
  | .C0_0_0, L, R => cfg_C0_0_0 L R
  | .CR_n_n, L, R => cfg_CR_n_n L R
  | .D0_00_n, L, R => cfg_D0_00_n L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private theorem mode_DR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d1, b1⟩, R1⟩
  · rcases L with _ | ⟨⟨a2, b2⟩, L2⟩
    · refine ⟨⟨some F, ⟨0, ((0 : Fin 2) >> ((1 : Fin 2) >> default)), default⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_DR_n_n
      norm_cfg
      iterate 3 step
      finish
    · rcases a2 with _ | a3
      · rcases mod3_cases b2 with hb3_0 | hb3_1 | hb3_2
        · refine ⟨cfg_DL_n_10 L2 ((0, 0) :: []), ?_, Or.inl ⟨.DL_n_10, L2, ((0, 0) :: []), rfl⟩⟩
          unfold cfg_DR_n_n cfg_DL_n_10
          norm_cfg
          try rw [hb3_0]
          norm_cfg
          iterate 3 step
          finish
        · refine ⟨cfg_C0_0_0 L2 ((0, 0) :: []), ?_, Or.inl ⟨.C0_0_0, L2, ((0, 0) :: []), rfl⟩⟩
          unfold cfg_DR_n_n cfg_C0_0_0
          norm_cfg
          try rw [hb3_1]
          norm_cfg
          iterate 2 step
          finish
        · refine
            ⟨cfg_D0_00_n (bumpHead L2) ((0, 0) :: []), ?_, Or.inl
              ⟨.D0_00_n, (bumpHead L2), ((0, 0) :: []), rfl⟩⟩
          unfold cfg_DR_n_n cfg_D0_00_n
          norm_cfg
          try rw [hb3_2]
          norm_cfg
          iterate 7 step
          finish
      · rcases a3 with _ | a4
        · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
          · refine
              ⟨cfg_DR_n_n ((0, 1) :: L2) ((0, 0) :: []), ?_, Or.inl
                ⟨.DR_n_n, ((0, 1) :: L2), ((0, 0) :: []), rfl⟩⟩
            unfold cfg_DR_n_n
            norm_cfg
            try rw [hb4_0]
            norm_cfg
            iterate 6 step
            finish
          · refine
              ⟨cfg_DR_n_n ((0, 2) :: L2) ((0, 0) :: []), ?_, Or.inl
                ⟨.DR_n_n, ((0, 2) :: L2), ((0, 0) :: []), rfl⟩⟩
            unfold cfg_DR_n_n
            norm_cfg
            try rw [hb4_1]
            norm_cfg
            iterate 6 step
            finish
          · refine
              ⟨cfg_D0_00_n ((0, 1) :: L2) ((2, 0) :: []), ?_, Or.inl
                ⟨.D0_00_n, ((0, 1) :: L2), ((2, 0) :: []), rfl⟩⟩
            unfold cfg_DR_n_n cfg_D0_00_n
            norm_cfg
            try rw [hb4_2]
            norm_cfg
            iterate 32 step
            finish
        · refine
            ⟨cfg_DR_n_n ((0, 0) :: ((a4, b2) :: L2)) ((0, 0) :: []), ?_, Or.inl
              ⟨.DR_n_n, ((0, 0) :: ((a4, b2) :: L2)), ((0, 0) :: []), rfl⟩⟩
          unfold cfg_DR_n_n
          norm_cfg
          iterate 6 step
          finish
  · rcases d1 with _ | d5
    · rcases L with _ | ⟨⟨a6, b6⟩, L6⟩
      · refine
          ⟨cfg_D0_00_n [] (bumpHead (bumpHead (bumpHead R1))), ?_, Or.inl
            ⟨.D0_00_n, [], (bumpHead (bumpHead (bumpHead R1))), rfl⟩⟩
        unfold cfg_DR_n_n cfg_D0_00_n
        norm_cfg
        iterate 4 step
        finish
      · refine
          ⟨cfg_CR_n_n ((a6, b6) :: L6) (bumpHead (bumpHead R1)), ?_, Or.inl
            ⟨.CR_n_n, ((a6, b6) :: L6), (bumpHead (bumpHead R1)), rfl⟩⟩
        unfold cfg_DR_n_n cfg_CR_n_n
        norm_cfg
        iterate 4 step
        finish
    · rcases d5 with _ | d7
      · refine ⟨cfg_DL_n_10 L (bumpHead R1), ?_, Or.inl ⟨.DL_n_10, L, (bumpHead R1), rfl⟩⟩
        unfold cfg_DR_n_n cfg_DL_n_10
        norm_cfg
        iterate 5 step
        finish
      · refine
          ⟨cfg_DR_n_n ((0, 0) :: L) ((d7, b1) :: R1), ?_, Or.inl
            ⟨.DR_n_n, ((0, 0) :: L), ((d7, b1) :: R1), rfl⟩⟩
        unfold cfg_DR_n_n
        norm_cfg
        iterate 2 step
        finish

private theorem dl_peel1_step (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_n_10 ((a + 1, b) :: L) R) [target_tm]⊢⁺
      cfg_DL_n_10 ((a, b) :: L) (bumpHead R) := by
  unfold cfg_DL_n_10
  norm_cfg
  iterate 5 step
  finish

private theorem dl_peel1_loop (k a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DL_n_10 ((a + k, b) :: L) R) [target_tm]⊢*
      cfg_DL_n_10 ((a, b) :: L) (bumpHead^[k] R) := by
  induction k generalizing a R with
  | zero => simp
  | succ k ih =>
    have h_arith : a + (k + 1) = (a + 1) + k := by omega
    rw [h_arith, Function.iterate_succ_apply']
    have h1 := ih (a + 1) R
    have h2 := stepPlus_stepStar (dl_peel1_step a b L (bumpHead^[k] R))
    exact stepStar_trans h1 h2

private theorem dl_peel1_all_step (a b : ℕ) (L R : List (ℕ × ℕ)) (k : ℕ) :
    (cfg_DL_n_10 ((a + k + 1, b) :: L) R) [target_tm]⊢⁺
      cfg_DL_n_10 ((a, b) :: L) (bumpHead^[k + 1] R) := by
  have h_arith : a + k + 1 = (a + 1) + k := by omega
  rw [h_arith, Function.iterate_succ_apply']
  exact stepStar_stepPlus_stepPlus (dl_peel1_loop k (a + 1) b L R) (dl_peel1_step a b L
    (bumpHead^[k] R))

private theorem mode_DL_n_10_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL_n_10 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a8, b8⟩, L8⟩
  · refine ⟨cfg_D0_00_n ((0, 0) :: []) R, ?_, Or.inl ⟨.D0_00_n, ((0, 0) :: []), R, rfl⟩⟩
    unfold cfg_DL_n_10 cfg_D0_00_n
    norm_cfg
    iterate 4 step
    finish
  · rcases a8 with _ | a9
    · rcases mod3_cases b8 with hb9_0 | hb9_1 | hb9_2
      · refine ⟨cfg_C0_0_0 L8 (bumpHead R), ?_, Or.inl ⟨.C0_0_0, L8, (bumpHead R), rfl⟩⟩
        unfold cfg_DL_n_10 cfg_C0_0_0
        norm_cfg
        try rw [hb9_0]
        norm_cfg
        iterate 4 step
        finish
      · refine
          ⟨cfg_D0_00_n (bumpHead L8) (bumpHead R), ?_, Or.inl
            ⟨.D0_00_n, (bumpHead L8), (bumpHead R), rfl⟩⟩
        unfold cfg_DL_n_10 cfg_D0_00_n
        norm_cfg
        try rw [hb9_1]
        norm_cfg
        iterate 9 step
        finish
      · refine
          ⟨cfg_D0_00_n L8 ((0, 0) :: (bumpHead R)), ?_, Or.inl
            ⟨.D0_00_n, L8, ((0, 0) :: (bumpHead R)), rfl⟩⟩
        unfold cfg_DL_n_10 cfg_D0_00_n
        norm_cfg
        try rw [hb9_2]
        norm_cfg
        iterate 5 step
        finish
    · refine
        ⟨cfg_DL_n_10 ((a9, b8) :: L8) (bumpHead R), ?_, Or.inl
          ⟨.DL_n_10, ((a9, b8) :: L8), (bumpHead R), rfl⟩⟩
      exact dl_peel1_all_step a9 b8 L8 R 0

private theorem mode_C0_0_0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0_0_0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a10, b10⟩, L10⟩
  · refine ⟨cfg_D0_00_n ((0, 0) :: []) R, ?_, Or.inl ⟨.D0_00_n, ((0, 0) :: []), R, rfl⟩⟩
    unfold cfg_C0_0_0 cfg_D0_00_n
    norm_cfg
    iterate 5 step
    finish
  · rcases a10 with _ | a11
    · rcases mod3_cases b10 with hb11_0 | hb11_1 | hb11_2
      · refine ⟨cfg_DL_n_10 L10 ((1, 0) :: R), ?_, Or.inl ⟨.DL_n_10, L10, ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0 cfg_DL_n_10
        norm_cfg
        try rw [hb11_0]
        norm_cfg
        iterate 4 step
        finish
      · refine ⟨cfg_C0_0_0 L10 ((1, 0) :: R), ?_, Or.inl ⟨.C0_0_0, L10, ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0
        norm_cfg
        try rw [hb11_1]
        norm_cfg
        iterate 3 step
        finish
      · refine
          ⟨cfg_D0_00_n (bumpHead L10) ((1, 0) :: R), ?_, Or.inl
            ⟨.D0_00_n, (bumpHead L10), ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0 cfg_D0_00_n
        norm_cfg
        try rw [hb11_2]
        norm_cfg
        iterate 8 step
        finish
    · rcases a11 with _ | a12
      · rcases mod3_cases b10 with hb12_0 | hb12_1 | hb12_2
        · refine
            ⟨cfg_DR_n_n ((0, 1) :: L10) ((1, 0) :: R), ?_, Or.inl
              ⟨.DR_n_n, ((0, 1) :: L10), ((1, 0) :: R), rfl⟩⟩
          unfold cfg_C0_0_0 cfg_DR_n_n
          norm_cfg
          try rw [hb12_0]
          norm_cfg
          iterate 7 step
          finish
        · refine
            ⟨cfg_DR_n_n ((0, 2) :: L10) ((1, 0) :: R), ?_, Or.inl
              ⟨.DR_n_n, ((0, 2) :: L10), ((1, 0) :: R), rfl⟩⟩
          unfold cfg_C0_0_0 cfg_DR_n_n
          norm_cfg
          try rw [hb12_1]
          norm_cfg
          iterate 7 step
          finish
        · refine
            ⟨cfg_D0_00_n ((0, 1) :: L10) (bumpHead (bumpHead R)), ?_, Or.inl
              ⟨.D0_00_n, ((0, 1) :: L10), (bumpHead (bumpHead R)), rfl⟩⟩
          unfold cfg_C0_0_0 cfg_D0_00_n
          norm_cfg
          try rw [hb12_2]
          norm_cfg
          iterate 21 step
          finish
      · refine
          ⟨cfg_DR_n_n ((0, 0) :: ((a12, b10) :: L10)) ((1, 0) :: R), ?_, Or.inl
            ⟨.DR_n_n, ((0, 0) :: ((a12, b10) :: L10)), ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0 cfg_DR_n_n
        norm_cfg
        iterate 7 step
        finish

private theorem mode_CR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d13, b13⟩, R13⟩
  · refine ⟨cfg_DL_n_10 L [], ?_, Or.inl ⟨.DL_n_10, L, [], rfl⟩⟩
    unfold cfg_CR_n_n cfg_DL_n_10
    norm_cfg
    iterate 1 step
    finish
  · rcases d13 with _ | d14
    · refine
        ⟨cfg_DR_n_n L (bumpHead (bumpHead R13)), ?_, Or.inl
          ⟨.DR_n_n, L, (bumpHead (bumpHead R13)), rfl⟩⟩
      unfold cfg_CR_n_n cfg_DR_n_n
      norm_cfg
      iterate 2 step
      finish
    · refine
        ⟨cfg_CR_n_n (bumpHead L) ((d14, b13) :: R13), ?_, Or.inl
          ⟨.CR_n_n, (bumpHead L), ((d14, b13) :: R13), rfl⟩⟩
      unfold cfg_CR_n_n
      norm_cfg
      iterate 1 step
      finish

private theorem mode_D0_00_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0_00_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d15, b15⟩, R15⟩
  · refine
      ⟨⟨some F,
        ⟨0, ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encLeft L)))), default⟩⟩,
          ?_, Or.inr rfl⟩
    unfold cfg_D0_00_n
    norm_cfg
    iterate 3 step
    finish
  · rcases d15 with _ | d16
    · refine ⟨cfg_D0_00_n ((0, 0) :: L) R15, ?_, Or.inl ⟨.D0_00_n, ((0, 0) :: L), R15, rfl⟩⟩
      unfold cfg_D0_00_n
      norm_cfg
      iterate 4 step
      finish
    · rcases d16 with _ | d17
      · refine
          ⟨cfg_DL_n_10 L (bumpHead (bumpHead (bumpHead (bumpHead R15)))), ?_, Or.inl
            ⟨.DL_n_10, L, (bumpHead (bumpHead (bumpHead (bumpHead R15)))), rfl⟩⟩
        unfold cfg_D0_00_n cfg_DL_n_10
        norm_cfg
        iterate 11 step
        finish
      · rcases d17 with _ | d18
        · refine
            ⟨cfg_D0_00_n ((1, 0) :: L) (bumpHead R15), ?_, Or.inl
              ⟨.D0_00_n, ((1, 0) :: L), (bumpHead R15), rfl⟩⟩
          unfold cfg_D0_00_n
          norm_cfg
          iterate 13 step
          finish
        · refine
            ⟨cfg_DR_n_n ((0, 2) :: ((0, 0) :: L)) ((d18, b15) :: R15), ?_, Or.inl
              ⟨.DR_n_n, ((0, 2) :: ((0, 0) :: L)), ((d18, b15) :: R15), rfl⟩⟩
          unfold cfg_D0_00_n cfg_DR_n_n
          norm_cfg
          iterate 6 step
          finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | DR_n_n => exact mode_DR_n_n_closed L R
  | DL_n_10 => exact mode_DL_n_10_closed L R
  | C0_0_0 => exact mode_C0_0_0_closed L R
  | CR_n_n => exact mode_CR_n_n_closed L R
  | D0_00_n => exact mode_D0_00_n_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.D0_00_n, [(0, 0), (0, 0)], [(0, 0), (1, 0)], ?_, by decide,
    ⟨(1, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_D0_00_n]
  norm_cfg
  iterate 55 step
  finish

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  rw [encLeft_cons_rem]
  simp only [Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, by simp only [Turing.ListBlank.head_cons], ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_cons_rem] at h
    rcases a with _ | a'
    · rcases mod3_cases b with hb0 | hb1 | hb2
      · rw [encLeftRem_zero, hb0, pow0_1, listblank_append_cons, listblank_append_nil] at h
        rcases L' with _ | ⟨⟨a'', b''⟩, L''⟩
        · rw [encLeft_nil] at h
          have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · rw [encLeft_cons_rem] at h
          have h1 := congrArg (fun s => s.tail.tail.head) h
          simp at h1
      · rw [encLeftRem_zero, hb1, pow0_2, listblank_append_cons, listblank_append_cons,
          listblank_append_nil] at h
        rcases L' with _ | ⟨⟨a'', b''⟩, L''⟩
        · rw [encLeft_nil] at h
          have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · rw [encLeft_cons_rem] at h
          have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          simp at h1
      · rw [encLeftRem_zero, hb2, pow0_3, listblank_append_cons, listblank_append_cons,
          listblank_append_cons, listblank_append_nil] at h
        rcases L' with _ | ⟨⟨a'', b''⟩, L''⟩
        · rw [encLeft_nil] at h
          have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
          simp at h2
        · rw [encLeft_cons_rem] at h
          have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h1
    · rw [encLeftRem_succ] at h
      have h1 := congrArg (fun s => s.tail.head) h
      simp at h1

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  rw [encRight_cons_rem]
  simp only [Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default,
      by simp only [Turing.ListBlank.head_cons], ?_⟩
  intro R h
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_cons_rem] at h
    rcases d with _ | d'
    · rw [encRightRem_zero] at h
      rcases R' with _ | ⟨⟨d'', b''⟩, R''⟩
      · rw [encRight_nil] at h
        have h2 := congrArg (fun s => s.tail.tail.tail.head) h
        simp at h2
      · rw [encRight_cons_rem] at h
        have h1 := congrArg (fun s => s.tail.tail.head) h
        simp at h1
    · rw [encRightRem_succ] at h
      have h1 := congrArg (fun s => s.tail.head) h
      simp at h1

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | DR_n_n => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | DL_n_10 => exact ⟨D, .id [], .id [1, 0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | C0_0_0 => exact ⟨C, .id [0], .id [0], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | CR_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | D0_00_n => exact ⟨D, .id [0, 0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Wave 17: Multi-Block Contractions, Non-Halting Closures, and ValidStack776
-- ============================================================================

private theorem bumpHead_iter : ∀ (k : ℕ) (a b : ℕ) (S : List (ℕ × ℕ)),
    bumpHead^[k] ((a, b) :: S) = (a + k, b) :: S
  | 0, a, b, S => by simp
  | k + 1, a, b, S => by
    rw [Function.iterate_succ_apply]
    dsimp [bumpHead]
    rw [bumpHead_iter k (a + 1) b S]
    ring_nf

private theorem dr_peel2_step (d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DR_n_n L ((d + 2, b) :: R)) [target_tm]⊢⁺
      cfg_DR_n_n ((0, 0) :: L) ((d, b) :: R) := by
  unfold cfg_DR_n_n
  norm_cfg
  iterate 2 step
  finish

private theorem dr_peel2_loop (k d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_DR_n_n L ((d + 2 * k, b) :: R)) [target_tm]⊢*
      cfg_DR_n_n (List.replicate k (0, 0) ++ L) ((d, b) :: R) := by
  induction k generalizing d L with
  | zero => simp
  | succ k ih =>
    have h_arith : d + 2 * (k + 1) = (d + 2) + 2 * k := by omega
    rw [h_arith]
    have h1 := ih (d + 2) L
    have h2 := stepPlus_stepStar (dr_peel2_step d b (List.replicate k (0, 0) ++ L) R)
    simpa [List.replicate_succ, List.cons_append] using stepStar_trans h1 h2

private theorem c0_zero_sep1_step (L R : List (ℕ × ℕ)) :
    (cfg_C0_0_0 ((0, 1) :: L) R) [target_tm]⊢⁺
      cfg_C0_0_0 L ((1, 0) :: R) := by
  unfold cfg_C0_0_0
  norm_cfg
  iterate 3 step
  finish

private theorem c0_zero_sep1_sweep (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_C0_0_0 (List.replicate k (0, 1) ++ L) R) [target_tm]⊢*
      cfg_C0_0_0 L (List.replicate k (1, 0) ++ R) := by
  induction k generalizing L R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have h1 := stepPlus_stepStar (c0_zero_sep1_step (List.replicate k (0, 1) ++ L) R)
    have h2 := ih L ((1, 0) :: R)
    have h3 := stepStar_trans h1 h2
    have h_eq : List.replicate k (1, 0) ++ (1, 0) :: R = (1, 0) :: List.replicate k (1,
      0) ++ R := by
      clear h1 h2 h3 ih
      induction k with
      | zero => rfl
      | succ m ihm => simp only [List.replicate_succ, List.cons_append, ihm]
    rw [h_eq] at h3
    exact h3

private theorem cr_peel1_step (d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CR_n_n L ((d + 1, b) :: R)) [target_tm]⊢⁺
      cfg_CR_n_n (bumpHead L) ((d, b) :: R) := by
  unfold cfg_CR_n_n
  norm_cfg
  iterate 1 step
  finish

private theorem cr_peel1_loop (k d b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_CR_n_n L ((d + k, b) :: R)) [target_tm]⊢*
      cfg_CR_n_n (bumpHead^[k] L) ((d, b) :: R) := by
  induction k generalizing d L with
  | zero => simp
  | succ k ih =>
    have h_arith : d + (k + 1) = (d + 1) + k := by omega
    rw [h_arith, Function.iterate_succ_apply']
    have h1 := ih (d + 1) L
    have h2 := stepPlus_stepStar (cr_peel1_step d b (bumpHead^[k] L) R)
    exact stepStar_trans h1 h2

private theorem d0_zero_sep0_step (L R : List (ℕ × ℕ)) :
    (cfg_D0_00_n L ((0, 0) :: R)) [target_tm]⊢⁺
      cfg_D0_00_n ((0, 0) :: L) R := by
  unfold cfg_D0_00_n
  norm_cfg
  iterate 4 step
  finish

private theorem d0_zero_sep0_sweep (k : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_D0_00_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢*
      cfg_D0_00_n (List.replicate k (0, 0) ++ L) R := by
  induction k generalizing L R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    have h1 := stepPlus_stepStar (d0_zero_sep0_step L (List.replicate k (0, 0) ++ R))
    have h2 := ih ((0, 0) :: L) R
    have h3 := stepStar_trans h1 h2
    have h_eq : List.replicate k (0, 0) ++ (0, 0) :: L = (0, 0) :: List.replicate k (0,
      0) ++ L := by
      clear h1 h2 h3 ih
      induction k with
      | zero => rfl
      | succ m ihm => simp only [List.replicate_succ, List.cons_append, ihm]
    rw [h_eq] at h3
    exact h3

private theorem mode_DL_n_10_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL_n_10 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a8, b8⟩, L8⟩
  · refine ⟨cfg_D0_00_n ((0, 0) :: []) R, ?_, ⟨.D0_00_n, ((0, 0) :: []), R, rfl⟩⟩
    unfold cfg_DL_n_10 cfg_D0_00_n
    norm_cfg
    iterate 4 step
    finish
  · rcases a8 with _ | a9
    · rcases mod3_cases b8 with hb9_0 | hb9_1 | hb9_2
      · refine ⟨cfg_C0_0_0 L8 (bumpHead R), ?_, ⟨.C0_0_0, L8, (bumpHead R), rfl⟩⟩
        unfold cfg_DL_n_10 cfg_C0_0_0
        norm_cfg
        try rw [hb9_0]
        norm_cfg
        iterate 4 step
        finish
      · refine
          ⟨cfg_D0_00_n (bumpHead L8) (bumpHead R), ?_, ⟨.D0_00_n, (bumpHead L8), (bumpHead R), rfl⟩⟩
        unfold cfg_DL_n_10 cfg_D0_00_n
        norm_cfg
        try rw [hb9_1]
        norm_cfg
        iterate 9 step
        finish
      · refine
          ⟨cfg_D0_00_n L8 ((0, 0) :: (bumpHead R)), ?_,
            ⟨.D0_00_n, L8, ((0, 0) :: (bumpHead R)), rfl⟩⟩
        unfold cfg_DL_n_10 cfg_D0_00_n
        norm_cfg
        try rw [hb9_2]
        norm_cfg
        iterate 5 step
        finish
    · exact ⟨cfg_DL_n_10 ((a9, b8) :: L8) (bumpHead R),
        dl_peel1_step a9 b8 L8 R, ⟨.DL_n_10, (a9, b8) :: L8, bumpHead R, rfl⟩⟩

private theorem mode_C0_0_0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0_0_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a10, b10⟩, L10⟩
  · refine ⟨cfg_D0_00_n ((0, 0) :: []) R, ?_, ⟨.D0_00_n, ((0, 0) :: []), R, rfl⟩⟩
    unfold cfg_C0_0_0 cfg_D0_00_n
    norm_cfg
    iterate 5 step
    finish
  · rcases a10 with _ | a11
    · rcases mod3_cases b10 with hb11_0 | hb11_1 | hb11_2
      · refine ⟨cfg_DL_n_10 L10 ((1, 0) :: R), ?_, ⟨.DL_n_10, L10, ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0 cfg_DL_n_10
        norm_cfg
        try rw [hb11_0]
        norm_cfg
        iterate 4 step
        finish
      · refine ⟨cfg_C0_0_0 L10 ((1, 0) :: R), ?_, ⟨.C0_0_0, L10, ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0
        norm_cfg
        try rw [hb11_1]
        norm_cfg
        iterate 3 step
        finish
      · refine
          ⟨cfg_D0_00_n (bumpHead L10) ((1, 0) :: R), ?_,
            ⟨.D0_00_n, (bumpHead L10), ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0 cfg_D0_00_n
        norm_cfg
        try rw [hb11_2]
        norm_cfg
        iterate 8 step
        finish
    · rcases a11 with _ | a12
      · rcases mod3_cases b10 with hb12_0 | hb12_1 | hb12_2
        · refine
            ⟨cfg_DR_n_n ((0, 1) :: L10) ((1, 0) :: R), ?_,
              ⟨.DR_n_n, ((0, 1) :: L10), ((1, 0) :: R), rfl⟩⟩
          unfold cfg_C0_0_0 cfg_DR_n_n
          norm_cfg
          try rw [hb12_0]
          norm_cfg
          iterate 7 step
          finish
        · refine
            ⟨cfg_DR_n_n ((0, 2) :: L10) ((1, 0) :: R), ?_,
              ⟨.DR_n_n, ((0, 2) :: L10), ((1, 0) :: R), rfl⟩⟩
          unfold cfg_C0_0_0 cfg_DR_n_n
          norm_cfg
          try rw [hb12_1]
          norm_cfg
          iterate 7 step
          finish
        · refine
            ⟨cfg_D0_00_n ((0, 1) :: L10) (bumpHead (bumpHead R)), ?_,
              ⟨.D0_00_n, ((0, 1) :: L10), (bumpHead (bumpHead R)), rfl⟩⟩
          unfold cfg_C0_0_0 cfg_D0_00_n
          norm_cfg
          try rw [hb12_2]
          norm_cfg
          iterate 21 step
          finish
      · refine
          ⟨cfg_DR_n_n ((0, 0) :: ((a12, b10) :: L10)) ((1, 0) :: R), ?_,
            ⟨.DR_n_n, ((0, 0) :: ((a12, b10) :: L10)), ((1, 0) :: R), rfl⟩⟩
        unfold cfg_C0_0_0 cfg_DR_n_n
        norm_cfg
        iterate 7 step
        finish

private theorem mode_CR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨d13, b13⟩, R13⟩
  · refine ⟨cfg_DL_n_10 L [], ?_, ⟨.DL_n_10, L, [], rfl⟩⟩
    unfold cfg_CR_n_n cfg_DL_n_10
    norm_cfg
    iterate 1 step
    finish
  · rcases d13 with _ | d14
    · refine
        ⟨cfg_DR_n_n L (bumpHead (bumpHead R13)), ?_, ⟨.DR_n_n, L, (bumpHead (bumpHead R13)), rfl⟩⟩
      unfold cfg_CR_n_n cfg_DR_n_n
      norm_cfg
      iterate 2 step
      finish
    · exact ⟨cfg_CR_n_n (bumpHead L) ((d14, b13) :: R13),
        cr_peel1_step d14 b13 L R13, ⟨.CR_n_n, bumpHead L, (d14, b13) :: R13, rfl⟩⟩

private theorem mode_DR_n_n_nonempty_L_nonhalting (a2 b2 : ℕ) (L2 : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR_n_n ((a2, b2) :: L2) []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases a2 with _ | a3
  · rcases mod3_cases b2 with hb3_0 | hb3_1 | hb3_2
    · refine ⟨cfg_DL_n_10 L2 ((0, 0) :: []), ?_, ⟨.DL_n_10, L2, ((0, 0) :: []), rfl⟩⟩
      unfold cfg_DR_n_n cfg_DL_n_10
      norm_cfg
      try rw [hb3_0]
      norm_cfg
      iterate 3 step
      finish
    · refine ⟨cfg_C0_0_0 L2 ((0, 0) :: []), ?_, ⟨.C0_0_0, L2, ((0, 0) :: []), rfl⟩⟩
      unfold cfg_DR_n_n cfg_C0_0_0
      norm_cfg
      try rw [hb3_1]
      norm_cfg
      iterate 2 step
      finish
    · refine
        ⟨cfg_D0_00_n (bumpHead L2) ((0, 0) :: []), ?_,
          ⟨.D0_00_n, (bumpHead L2), ((0, 0) :: []), rfl⟩⟩
      unfold cfg_DR_n_n cfg_D0_00_n
      norm_cfg
      try rw [hb3_2]
      norm_cfg
      iterate 7 step
      finish
  · rcases a3 with _ | a4
    · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
      · refine
          ⟨cfg_DR_n_n ((0, 1) :: L2) ((0, 0) :: []), ?_,
            ⟨.DR_n_n, ((0, 1) :: L2), ((0, 0) :: []), rfl⟩⟩
        unfold cfg_DR_n_n
        norm_cfg
        try rw [hb4_0]
        norm_cfg
        iterate 6 step
        finish
      · refine
          ⟨cfg_DR_n_n ((0, 2) :: L2) ((0, 0) :: []), ?_,
            ⟨.DR_n_n, ((0, 2) :: L2), ((0, 0) :: []), rfl⟩⟩
        unfold cfg_DR_n_n
        norm_cfg
        try rw [hb4_1]
        norm_cfg
        iterate 6 step
        finish
      · refine
          ⟨cfg_D0_00_n ((0, 1) :: L2) ((2, 0) :: []), ?_,
            ⟨.D0_00_n, ((0, 1) :: L2), ((2, 0) :: []), rfl⟩⟩
        unfold cfg_DR_n_n cfg_D0_00_n
        norm_cfg
        try rw [hb4_2]
        norm_cfg
        iterate 32 step
        finish
    · refine
        ⟨cfg_DR_n_n ((0, 0) :: ((a4, b2) :: L2)) ((0, 0) :: []), ?_,
          ⟨.DR_n_n, ((0, 0) :: ((a4, b2) :: L2)), ((0, 0) :: []), rfl⟩⟩
      unfold cfg_DR_n_n
      norm_cfg
      iterate 6 step
      finish

private theorem mode_DR_n_n_nonempty_R_nonhalting (L : List (ℕ × ℕ)) (d1 b1 : ℕ) (R1 : List (ℕ ×
  ℕ)) :
    ∃ cfg', ((cfg_DR_n_n L ((d1, b1) :: R1)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases d1 with _ | ⟨_ | d7⟩
  · rcases L with _ | ⟨⟨a6, b6⟩, L6⟩
    · refine
        ⟨cfg_D0_00_n [] (bumpHead (bumpHead (bumpHead R1))), ?_,
          ⟨.D0_00_n, [], (bumpHead (bumpHead (bumpHead R1))), rfl⟩⟩
      unfold cfg_DR_n_n cfg_D0_00_n
      norm_cfg
      iterate 4 step
      finish
    · refine
        ⟨cfg_CR_n_n ((a6, b6) :: L6) (bumpHead (bumpHead R1)), ?_,
          ⟨.CR_n_n, ((a6, b6) :: L6), (bumpHead (bumpHead R1)), rfl⟩⟩
      unfold cfg_DR_n_n cfg_CR_n_n
      norm_cfg
      iterate 4 step
      finish
  · refine ⟨cfg_DL_n_10 L (bumpHead R1), ?_, ⟨.DL_n_10, L, (bumpHead R1), rfl⟩⟩
    unfold cfg_DR_n_n cfg_DL_n_10
    norm_cfg
    iterate 5 step
    finish
  · exact ⟨cfg_DR_n_n ((0, 0) :: L) ((d7, b1) :: R1),
      dr_peel2_step d7 b1 L R1, ⟨.DR_n_n, (0, 0) :: L, (d7, b1) :: R1, rfl⟩⟩

private theorem mode_D0_00_n_nonempty_R_nonhalting (L : List (ℕ × ℕ)) (d15 b15 : ℕ) (R15 : List (ℕ
  × ℕ)) :
    ∃ cfg', ((cfg_D0_00_n L ((d15, b15) :: R15)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases d15 with _ | ⟨_ | ⟨_ | d18⟩⟩
  · refine ⟨cfg_D0_00_n ((0, 0) :: L) R15, ?_, ⟨.D0_00_n, ((0, 0) :: L), R15, rfl⟩⟩
    unfold cfg_D0_00_n
    norm_cfg
    iterate 4 step
    finish
  · refine ⟨cfg_DL_n_10 L (bumpHead (bumpHead (bumpHead (bumpHead R15)))), ?_,
      ⟨.DL_n_10, L, (bumpHead (bumpHead (bumpHead (bumpHead R15)))), rfl⟩⟩
    unfold cfg_D0_00_n cfg_DL_n_10
    norm_cfg
    iterate 11 step
    finish
  · refine
      ⟨cfg_D0_00_n ((1, 0) :: L) (bumpHead R15), ?_, ⟨.D0_00_n, ((1, 0) :: L), (bumpHead R15), rfl⟩⟩
    unfold cfg_D0_00_n
    norm_cfg
    iterate 13 step
    finish
  · refine ⟨cfg_DR_n_n ((0, 2) :: ((0, 0) :: L)) ((d18, b15) :: R15), ?_,
      ⟨.DR_n_n, ((0, 2) :: ((0, 0) :: L)), ((d18, b15) :: R15), rfl⟩⟩
    unfold cfg_D0_00_n cfg_DR_n_n
    norm_cfg
    iterate 6 step
    finish

private def normStackL3 (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, p.2 % 3))

private theorem encLeft_normStackL3 (L : List (ℕ × ℕ)) :
    encLeft (normStackL3 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 3) :: normStackL3 L') = encLeft ((a, b) :: L')
    rw [encLeft_cons, encLeft_cons, ih, Nat.mod_mod]

private def normStackR1 (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, p.2 % 1))

private theorem encRight_normStackR1 (R : List (ℕ × ℕ)) :
    encRight (normStackR1 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 1) :: normStackR1 R') = encRight ((d, b) :: R')
    rw [encRight_cons, encRight_cons, ih, Nat.mod_mod]

private def ValidStack776 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R,
    (∀ p ∈ L, p.2 < 3) ∧
    (∀ p ∈ R, p.2 < 1) ∧
    cfg = evalStackCfg m L R

private theorem validStack776_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack776 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack776 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack776 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStackL3 L, normStackR1 R, ?_, ?_, ?_⟩
    · intro p hp
      rw [normStackL3, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      exact Nat.mod_lt q.2 (by decide)
    · intro p hp
      rw [normStackR1, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      exact Nat.mod_lt q.2 (by decide)
    · cases m <;> dsimp [evalStackCfg, cfg_DR_n_n, cfg_DL_n_10, cfg_C0_0_0, cfg_CR_n_n,
        cfg_D0_00_n] <;>
        rw [encLeft_normStackL3, encRight_normStackR1]
  · exact validStack776_subset cfg

private theorem init_reaches_validStack776 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack776 cfg₀ := by
  rcases init_reaches_stack_system with ⟨m₀, L₀, R₀, h_reach, _, _⟩
  exact ⟨evalStackCfg m₀ L₀ R₀, h_reach,
    (isInStackSystem_iff_validStack776 _).mp ⟨m₀, L₀, R₀, rfl⟩⟩

private theorem validStack776_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack776 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack776 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases stack_system_closed cfg (validStack776_subset cfg h) with ⟨cfg', h_step, h_res⟩
  refine ⟨cfg', h_step, ?_⟩
  rcases h_res with h_in | h_halt
  · exact Or.inl ((isInStackSystem_iff_validStack776 cfg').mp h_in)
  · exact Or.inr h_halt

/-- Safe stack predicate for `DR_n_n`: at least one of `L` or `R` is non-empty. -/
private def SafeDR776 (L R : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∨ R ≠ []

/-- Under `SafeDR776 L R`, mode `DR_n_n` is halt-free and steps into `ValidStack776`. -/
private theorem mode_DR_n_n_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeDR776 L R) :
    ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack776 cfg' := by
  rcases R with _ | ⟨⟨d1, b1⟩, R1⟩
  · rcases L with _ | ⟨⟨a2, b2⟩, L2⟩
    · rcases hsafe with hL | hR
      · exact False.elim (hL rfl)
      · exact False.elim (hR rfl)
    · obtain ⟨cfg', hstep, hin⟩ := mode_DR_n_n_nonempty_L_nonhalting a2 b2 L2
      exact ⟨cfg', hstep, (isInStackSystem_iff_validStack776 cfg').mp hin⟩
  · obtain ⟨cfg', hstep, hin⟩ := mode_DR_n_n_nonempty_R_nonhalting L d1 b1 R1
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack776 cfg').mp hin⟩

/-- Safe right-stack predicate for `D0_00_n`: `R ≠ []`. -/
private def SafeD0776 (R : List (ℕ × ℕ)) : Prop :=
  R ≠ []

/-- Under `SafeD0776 R`, mode `D0_00_n` is halt-free and steps into `ValidStack776`. -/
private theorem mode_D0_00_n_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeD0776 R) :
    ∃ cfg', ((cfg_D0_00_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack776 cfg' := by
  rcases R with _ | ⟨⟨d15, b15⟩, R15⟩
  · exact False.elim (hsafe rfl)
  · obtain ⟨cfg', hstep, hin⟩ := mode_D0_00_n_nonempty_R_nonhalting L d15 b15 R15
    exact ⟨cfg', hstep, (isInStackSystem_iff_validStack776 cfg').mp hin⟩

/-- Turnaround from `cfg_CR_n_n [] []` through `DL_n_10 [] []` into `cfg_D0_00_n [(0, 0)] []`. -/
private theorem turnaround_CR_nil_nil :
    (cfg_CR_n_n [] []) [target_tm]⊢⁺ cfg_D0_00_n [(0, 0)] [] := by
  have h1 : (cfg_CR_n_n [] []) [target_tm]⊢⁺ cfg_DL_n_10 [] [] := by
    unfold cfg_CR_n_n cfg_DL_n_10
    norm_cfg
    iterate 1 step
    finish
  have h2 : (cfg_DL_n_10 [] []) [target_tm]⊢⁺ cfg_D0_00_n [(0, 0)] [] := by
    unfold cfg_DL_n_10 cfg_D0_00_n
    norm_cfg
    iterate 4 step
    finish
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

/-- Right-boundary turnaround from `cfg_DR_n_n ((0, 0) :: L) []` into `cfg_DL_n_10 L [(0, 0)]`. -/
private theorem turnaround_DR_zero_sep0_nil (L : List (ℕ × ℕ)) :
    (cfg_DR_n_n ((0, 0) :: L) []) [target_tm]⊢⁺ cfg_DL_n_10 L [(0, 0)] := by
  unfold cfg_DR_n_n cfg_DL_n_10
  norm_cfg
  iterate 3 step
  finish

/-- Constructive halting from `cfg_DR_n_n [] []` in 3 steps. -/
private theorem mode_DR_n_n_nil_nil_halts :
    ∃ cfg', ((cfg_DR_n_n [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some F, ⟨0, ((0 : Fin 2) >> ((1 : Fin 2) >> default)), default⟩⟩, ?_, rfl⟩
  unfold cfg_DR_n_n
  norm_cfg
  iterate 3 step
  finish

/-- Constructive halting from `cfg_D0_00_n L []` in 3 steps. -/
private theorem mode_D0_00_n_nil_R_halts (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0_00_n L []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine
    ⟨⟨some F,
      ⟨0, ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> (encLeft L)))), default⟩⟩, ?_, rfl⟩
  unfold cfg_D0_00_n
  norm_cfg
  iterate 3 step
  finish

/-- Constructive halting from `cfg_D0_00_n L (List.replicate k (0, 0))` by sweeping `(0, 0)^k` and
  halting. -/
private theorem mode_D0_00_n_zero_run_halts (k : ℕ) (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0_00_n L (List.replicate k (0, 0))) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h1 : (cfg_D0_00_n L (List.replicate k (0, 0))) [target_tm]⊢*
      cfg_D0_00_n (List.replicate k (0, 0) ++ L) [] := by
    simpa using d0_zero_sep0_sweep k L []
  obtain ⟨cfg', h2, hhalt⟩ := mode_D0_00_n_nil_R_halts (List.replicate k (0, 0) ++ L)
  exact ⟨cfg', stepStar_stepPlus_stepPlus h1 h2, hhalt⟩

/-- Preimage counterexample: `cfg_CR_n_n [] []` satisfies `ValidStack776`, starts in the 100% 1-step
 halt-free mode `CR_n_n`, turns around to `cfg_D0_00_n [(0, 0)] []`, and halts. -/
private theorem counterexample_validStack_CR_nil_nil_halts :
    ValidStack776 (cfg_CR_n_n [] []) ∧
    ∃ cfg', ((cfg_CR_n_n [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨(isInStackSystem_iff_validStack776 _).mp ⟨.CR_n_n, [], [], rfl⟩, ?_⟩
  obtain ⟨cfg', h2, hhalt⟩ := mode_D0_00_n_nil_R_halts [(0, 0)]
  exact ⟨cfg', stepPlus_stepStar_stepPlus turnaround_CR_nil_nil (stepPlus_stepStar h2), hhalt⟩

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
  refine Or.inr ⟨.CR_n_n, .DR_n_n, (0, 0), (fun p => (p.1 + 2, p.2)), id,
    fun s => le_rfl, ?_⟩
  intro z L R
  rcases z with ⟨dz, bz⟩
  dsimp only [evalStackCfg, cfg_CR_n_n, cfg_DR_n_n]
  norm_cfg
  iterate 2 step
  finish
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 3, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.DR_n_n, .DL_n_10, .C0_0_0, .CR_n_n, .D0_00_n], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD
