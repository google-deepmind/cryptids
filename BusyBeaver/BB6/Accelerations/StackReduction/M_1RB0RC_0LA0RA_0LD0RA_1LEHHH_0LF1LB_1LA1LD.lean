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
# Busy Beaver Holdout `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`

Formal `HasStackReduction` proof for `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`,
a 6-mode (`AR_n_n`, `CR_n_n`, `FL_1_n`, `AL_n_1`, `BR_1_1`, `BR_11_1`) `(2, 3)`-separator
zero-digit pair-stack (`dSym = 0, sSym = 1`) with mod-3 rightward drain sweeps
(`drain_br_B_t1`). Anchors its 2-machine E1 pair with
`1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.left)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

private def A : Fin 6 := 0
private def B : Fin 6 := 1
private def C : Fin 6 := 2
private def D : Fin 6 := 3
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
-- 2nd-Order Zero-Stack Encodings (left: stride 1, offset 1, maxSep 2;
-- right: stride 1, offset 1, maxSep 3)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 2))) <+ (([0] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([0] : List (Fin 2)) ^ (1 * d + 1)) +> ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([1] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([0] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([0] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([1] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R) := rfl

private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (0 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_d0_s0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d0_s1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d1_s1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d2_s0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L := rfl

private theorem encLeft_d2_s1 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      1) :: L) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_run_s0 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      0) :: L) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +> ((1 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encLeft_run_s1 (a : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      1) :: L) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> encLeft L) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encLeft_succ, ih]; normalize

private theorem encRight_mod3 (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a, b) :: R) = encRight ((a, b % 3) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_succ (a b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a + 1, b) :: R) = (0 : Fin 2) >> encRight ((a, b) :: R) := by
  simp only [encRight_cons]
  rw [show 1 * (a + 1) + 1 = 1 + (1 * a + 1) by omega, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_d0_s0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d0_s2 (R : List (ℕ × ℕ)) :
    encRight ((0,
      2) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R := rfl

private theorem encRight_d1_s2 (R : List (ℕ × ℕ)) :
    encRight ((1,
      2) :: R) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encRight R := rfl

private theorem encRight_run_s0 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      0) :: R) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +> ((1 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_s1 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      1) :: R) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private theorem encRight_run_s2 (a : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((a,
      2) :: R) = (0 : Fin 2) >> (([0] : List (Fin 2)) ^ a) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R) := by
  induction a with
  | zero => rfl
  | succ k ih => rw [encRight_succ, ih]; normalize

private def bumpHead : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a + 1, b) :: L

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead, encLeft]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · simp [bumpHead, encRight]
  · exact (encRight_succ a b R').symm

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

private def cfg_AR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{A}}> (encRight R)

private def cfg_CR_n_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{C}}> (encRight R)

private def cfg_FL_1_n (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1] +> encLeft L) <{{F}} (encRight R)

private def cfg_AL_n_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} ([1] +> encRight R)

private def cfg_BR_1_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1] +> encLeft L) {{B}}> ([1] +> encRight R)

private def cfg_BR_11_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1, 1] +> encLeft L) {{B}}> ([1] +> encRight R)

private inductive StackMode
  | AR_n_n
  | CR_n_n
  | FL_1_n
  | AL_n_1
  | BR_1_1
  | BR_11_1
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .AR_n_n, L, R => cfg_AR_n_n L R
  | .CR_n_n, L, R => cfg_CR_n_n L R
  | .FL_1_n, L, R => cfg_FL_1_n L R
  | .AL_n_1, L, R => cfg_AL_n_1 L R
  | .BR_1_1, L, R => cfg_BR_1_1 L R
  | .BR_11_1, L, R => cfg_BR_11_1 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def cfg_BR_111_1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ([1, 1, 1] +> encLeft L) {{B}}> ([1] +> encRight R)

private inductive BRTok
  | t0
  | t1
  | t2
deriving DecidableEq

private def encBRToks : List BRTok → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], s => s
  | .t0 :: ts, s => (0 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s
  | .t1 :: ts, s => (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s
  | .t2 :: ts, s => (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s

@[simp] private theorem encBRToks_nil (s : ListBlank (Fin 2)) : encBRToks [] s = s := rfl
@[simp] private theorem encBRToks_t0 (ts : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks (.t0 :: ts) s = (0 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s := rfl
@[simp] private theorem encBRToks_t1 (ts : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks (.t1 :: ts) s = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encBRToks ts s := rfl
@[simp] private theorem encBRToks_t2 (ts : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks (.t2 :: ts) s = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encBRToks
      ts s := rfl

private theorem encRight_eq_zero_cons_tail (R : List (ℕ × ℕ)) :
    encRight R = (0 : Fin 2) >> (encRight R).tail := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · exact zero_cons_default.symm
  · simp only [encRight_cons]; rw [show 1 * d + 1 = (1 * d) + 1 by rfl, pow_succ_list]; normalize

private theorem encBRToks_eq_zero_cons_tail (T : List BRTok) (s : ListBlank (Fin 2)) :
    encBRToks T ((0 : Fin 2) >> s) = (0 : Fin 2) >> (encBRToks T ((0 : Fin 2) >> s)).tail := by
  cases T with
  | nil => simp only [encBRToks_nil, Turing.ListBlank.tail_cons]
  | cons t ts =>
    cases t <;> simp only [encBRToks_t0, encBRToks_t1, encBRToks_t2, Turing.ListBlank.tail_cons]

private def cfg_br_A (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encBRToks T ([0, 1, 1, 1] +> encLeft L)) {{A}}> (encRight R)

private def cfg_br_D (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encBRToks T ([0, 1, 1, 1] +> encLeft L)) <{{D}} (encRight R)

private def cfg_br_F1 (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> encBRToks T ([0, 1, 1, 1] +> encLeft L)) <{{F}} (encRight R)

private def cfg_br_F (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encBRToks T ([0, 1, 1, 1] +> encLeft L)) <{{F}} (encRight ((0, 1) :: (0, 0) :: R))

private def cfg_br_B (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encBRToks T ([0, 1, 1, 1] +> encLeft L)) <{{B}} ([1, 1] +> encRight R)

private theorem br_F1_nil (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 [] L R) [target_tm]⊢⁺ cfg_BR_11_1 L ((0, 0) :: R) := by
  unfold cfg_br_F1 cfg_BR_11_1
  rw [encBRToks_nil, encRight_d0_s0 R, encRight_eq_zero_cons_tail R]
  iterate 12 step
  rw [← encRight_eq_zero_cons_tail R]
  finish

private theorem br_F1_t1 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 (.t1 :: T') L R) [target_tm]⊢⁺ cfg_br_A (.t0 :: .t0 :: T') L R := by
  unfold cfg_br_F1 cfg_br_A
  rw [encBRToks_t1, encBRToks_t0, encBRToks_t0, encRight_eq_zero_cons_tail R, listblank_append_cons,
    encBRToks_eq_zero_cons_tail T']
  iterate 15 step
  rw [← encBRToks_eq_zero_cons_tail T']
  finish

private theorem br_F1_t2 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 (.t2 :: T') L R) [target_tm]⊢⁺ cfg_br_F T' L R := by
  unfold cfg_br_F1 cfg_br_F
  rw [encBRToks_t2, encRight_d0_s1 ((0, 0) :: R), encRight_d0_s0 R, encRight_eq_zero_cons_tail R]
  iterate 15 step
  rw [← encRight_eq_zero_cons_tail R]
  finish

private theorem br_F1_t0_nil (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 [.t0] L R) [target_tm]⊢⁺ cfg_AR_n_n (bumpHead (bumpHead (bumpHead L))) ((0,
      2) :: R) := by
  unfold cfg_br_F1 cfg_AR_n_n
  rw [encBRToks_t0, encBRToks_nil, ← encLeft_cons_one (bumpHead (bumpHead L)),
    ← encLeft_cons_one (bumpHead L), ← encLeft_cons_one L, encRight_d0_s2 R]
  iterate 11 step
  finish

private theorem br_F1_t0_t0 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 (.t0 :: .t0 :: T') L R) [target_tm]⊢⁺ cfg_br_D T' L ((0, 2) :: R) := by
  unfold cfg_br_F1 cfg_br_D
  rw [encBRToks_t0, encBRToks_t0, encRight_d0_s2 R]
  iterate 6 step
  finish

private theorem br_F1_t0_t1 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 (.t0 :: .t1 :: T') L R) [target_tm]⊢⁺ cfg_br_B T' L ((0, 2) :: R) := by
  unfold cfg_br_F1 cfg_br_B
  rw [encBRToks_t0, encBRToks_t1, encRight_d0_s2 R]
  iterate 8 step
  finish

private theorem br_F1_t0_t2 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_F1 (.t0 :: .t2 :: T') L R) [target_tm]⊢⁺ cfg_br_D (.t0 :: T') L ((0, 2) :: R) := by
  unfold cfg_br_F1 cfg_br_D
  rw [encBRToks_t0, encBRToks_t2, encBRToks_t0, encRight_d0_s2 R]
  iterate 8 step
  finish

private theorem br_D_nil (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_br_D [] L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨⟨some D, ⟨1, (1 : Fin 2) >> encLeft L, [1, 0, 1] +> encRight R⟩⟩, ?_, Or.inr rfl⟩
  unfold cfg_br_D
  rw [encBRToks_nil]
  iterate 3 step
  finish

private theorem br_D_t0 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_D (.t0 :: T') L R) [target_tm]⊢⁺ cfg_br_F1 T' L ((0, 0) :: R) := by
  unfold cfg_br_D cfg_br_F1
  rw [encBRToks_t0, encRight_d0_s0 R]
  iterate 2 step
  finish

private theorem br_D_t1 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_br_D (.t1 :: T') L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine
    ⟨⟨some D,
      ⟨1, encBRToks T' ([0, 1, 1, 1] +> encLeft L), [1, 0, 1] +> encRight R⟩⟩, ?_, Or.inr rfl⟩
  unfold cfg_br_D
  rw [encBRToks_t1]
  iterate 3 step
  finish

private theorem br_D_t2 (T' : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_D (.t2 :: T') L R) [target_tm]⊢⁺ cfg_br_A (.t0 :: .t1 :: T') L R := by
  unfold cfg_br_D cfg_br_A
  rw [encBRToks_t2, encBRToks_t0, encBRToks_t1, listblank_append_cons,
    encBRToks_eq_zero_cons_tail T']
  iterate 7 step
  rw [← encBRToks_eq_zero_cons_tail T']
  finish

-- ============================================================================
-- Mode Closure Lemmas (BR_111_1, AR_n_n, CR_n_n, FL_1_n, AL_n_1, BR_1_1, BR_11_1)
-- ============================================================================

private inductive BRMode
  | A | D | F1 | F | B
  deriving DecidableEq

private def cfg_br (m : BRMode) (T : List BRTok) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  match m with
  | .A  => cfg_br_A T L R
  | .D  => cfg_br_D T L R
  | .F1 => cfg_br_F1 T L R
  | .F  => cfg_br_F T L R
  | .B  => cfg_br_B T L R

private def next_q (t : BRTok) (q : Fin 7) : Fin 7 :=
  match q, t with
  | 0, .t0 => 1 | 0, .t1 => 3 | 0, .t2 => 4
  | 1, .t0 => 3 | 1, .t1 => 3 | 1, .t2 => 4
  | 2, .t0 => 5 | 2, .t1 => 3 | 2, .t2 => 4
  | 3, .t0 => 0 | 3, .t1 => 6 | 3, .t2 => 4
  | 4, .t0 => 2 | 4, .t1 => 6 | 4, .t2 => 4
  | 5, .t0 => 4 | 5, .t1 => 6 | 5, .t2 => 4
  | 6, .t0 => 6 | 6, .t1 => 6 | 6, .t2 => 4

private def dm_q (t : BRTok) (q : Fin 7) : ℕ :=
  match q, t with
  | 0, .t1 => 1 | 1, .t1 => 1 | 2, .t1 => 1
  | 3, .t1 => 2 | 3, .t2 => 1
  | 4, .t1 => 2 | 4, .t2 => 1
  | 5, .t1 => 2 | 5, .t2 => 1
  | 6, .t1 => 1
  | _, _ => 0

@[simp] private def qT : List BRTok → Fin 7
  | [] => 0
  | t :: T => next_q t (qT T)

@[simp] private def wT : List BRTok → ℕ
  | [] => 0
  | t :: T => wT T + dm_q t (qT T)

private def p00 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3

private def c01 : Fin 6 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1

private def c02 : Fin 6 → ℕ
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 1

private def next_z (a : ℕ) (s : Fin 3) (z : Fin 6) : Fin 6 :=
  match a with
  | 0 =>
    match s with
    | 0 => p00 z
    | 1 => 3
    | 2 => 0
  | _ + 1 => 0

private def dm_z (a : ℕ) (s : Fin 3) (z : Fin 6) : ℕ :=
  match a with
  | 0 =>
    match s with
    | 0 => 0
    | 1 => c01 z
    | 2 => c02 z
  | a' + 1 => 3 * (a' + 1)

private def mod3Fin (b : ℕ) : Fin 3 := ⟨b % 3, Nat.mod_lt b (by decide)⟩

@[simp] private theorem mod3Fin_0 : mod3Fin 0 = 0 := rfl
@[simp] private theorem mod3Fin_1 : mod3Fin 1 = 1 := rfl
@[simp] private theorem mod3Fin_2 : mod3Fin 2 = 2 := rfl

private theorem mod3Fin_of_eq0 {b : ℕ} (hb : b % 3 = 0) : mod3Fin b = 0 := Fin.ext hb
private theorem mod3Fin_of_eq1 {b : ℕ} (hb : b % 3 = 1) : mod3Fin b = 1 := Fin.ext hb
private theorem mod3Fin_of_eq2 {b : ℕ} (hb : b % 3 = 2) : mod3Fin b = 2 := Fin.ext hb

@[simp] private def zR : List (ℕ × ℕ) → Fin 6
  | [] => 0
  | (a, b) :: R => next_z a (mod3Fin b) (zR R)

@[simp] private def wR : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: R => wR R + dm_z a (mod3Fin b) (zR R)

private def tabA (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 0, 2 => 1 | 0, 5 => 1
  | 1, 1 => 1 | 1, 4 => 1
  | 2, 1 => 1 | 2, 2 => 1 | 2, 4 => 1
  | 3, 0 => 1 | 3, 3 => 1
  | 4, 0 => 1 | 4, 2 => 1 | 4, 5 => 1
  | 5, 0 => 1 | 5, 1 => 1 | 5, 3 => 1
  | _, _ => 0

private def tabD (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 0, 1 => 1 | 0, 2 => 1 | 0, 4 => 1 | 0, 5 => 1
  | 1, 1 => 1 | 1, 2 => 1 | 1, 4 => 1
  | 2, 1 => 1 | 2, 2 => 1 | 2, 4 => 1
  | 3, 1 => 1 | 3, 2 => 1 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 2 | 4, 5 => 2
  | 5, 1 => 1 | 5, 2 => 1 | 5, 4 => 1
  | 6, 1 => 1 | 6, 2 => 1 | 6, 4 => 1
  | _, _ => 0

private def tabF1 (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 3, 0 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, 5 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 2 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => 2
  | _, 0 => 1 | _, 2 => 1 | _, 5 => 1
  | _, _ => 0

private def tabF (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 2, 0 => 1 | 2, 2 => 1 | 2, 5 => 1
  | 4, 0 => 1 | 4, 1 => 1 | 4, 3 => 1
  | 5, 1 => 1 | 5, 2 => 1 | 5, 4 => 1
  | _, _ => 0

private def tabB (q : Fin 7) (z : Fin 6) : ℕ :=
  match q, z with
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 2
  | _, 1 => 1 | _, 2 => 1 | _, 4 => 1 | _, 5 => 1
  | _, _ => 0

private def tab (m : BRMode) (q : Fin 7) (z : Fin 6) : ℕ :=
  match m with
  | .A => tabA q z
  | .D => tabD q z
  | .F1 => tabF1 q z
  | .F => tabF q z
  | .B => tabB q z

private def M1 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  wT T + wR R + tab m (qT T) (zR R)

@[simp] private def wt_K : BRTok → ℕ
  | .t0 => 2 | .t1 => 1 | .t2 => 4

@[simp] private def wT_K : List BRTok → ℕ
  | [] => 0
  | t :: T => wt_K t + wT_K T

@[simp] private def wr_K (s : Fin 3) : ℕ :=
  match s with
  | 0 => 2 | 1 => 1 | 2 => 4

@[simp] private def wR_K : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: R => wr_K (mod3Fin b) + wR_K R

@[simp] private def wm_K : BRMode → ℕ
  | .A => 2 | .D => 1 | .F1 => 1 | .F => 5 | .B => 0

private def M2 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  wT_K T + wR_K R + wm_K m

private def Mu1 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  5 * M1 m T R + M2 m T R

@[simp] private def eT : List BRTok → ℕ
  | [] => 0
  | .t0 :: T => 1 + eT T
  | .t1 :: T => 1 + eT T
  | .t2 :: T => 2 + eT T

@[simp] private def wT_above : List BRTok → ℕ
  | [] => 0
  | .t0 :: T => wT_above T
  | .t1 :: T => wT_above T + eT T
  | .t2 :: T => wT_above T

@[simp] private def r1 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: R => (if mod3Fin b == 1 then 1 else 0) + r1 R

@[simp] private def wR_below : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: R => (if mod3Fin b == 2 then 2 else 1) * r1 R + wR_below R

@[simp] private def wm_J : BRMode → ℕ
  | .A => 0 | .D => 1 | .F1 => 1 | .F => 1 | .B => 2

private def M3 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  wT_above T + wR_below R + (r1 R + wm_J m) * (eT T + (if m == .F then 2 else 0)) + (if m == .A
    then 1 else 0)

private def Mu2 (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : ℕ :=
  2 * M3 m T R + 2 * R.length + T.length

private def LtBr (m' : BRMode) (T' : List BRTok) (R' : List (ℕ × ℕ))
    (m : BRMode) (T : List BRTok) (R : List (ℕ × ℕ)) : Prop :=
  Mu1 m' T' R' < Mu1 m T R ∨ (Mu1 m' T' R' ≤ Mu1 m T R ∧ Mu2 m' T' R' < Mu2 m T R)

private theorem br_lex2_ind (P : BRMode → List BRTok → List (ℕ × ℕ) → Prop)
    (hstep : ∀ m T R, (∀ m' T' R', LtBr m' T' R' m T R → P m' T' R') → P m T R) :
    ∀ m T R, P m T R := by
  have hmain : ∀ u1 u2 m T R, Mu1 m T R = u1 → Mu2 m T R = u2 → P m T R := by
    intro u1
    refine Nat.strong_induction_on u1 ?_
    intro u1 ih1 u2
    refine Nat.strong_induction_on u2 ?_
    intro u2 ih2 m T R hu1 hu2
    apply hstep m T R
    intro m' T' R' hlt
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact ih1 (Mu1 m' T' R') (hu1 ▸ h1) (Mu2 m' T' R') m' T' R' rfl rfl
    · rcases Nat.lt_or_eq_of_le (hu1 ▸ h1) with h1lt | h1eq
      · exact ih1 (Mu1 m' T' R') h1lt (Mu2 m' T' R') m' T' R' rfl rfl
      · exact ih2 (Mu2 m' T' R') (hu2 ▸ h2) m' T' R' h1eq rfl
  intro m T R
  exact hmain (Mu1 m T R) (Mu2 m T R) m T R rfl rfl

private theorem lt_A_nil (T : List BRTok) : LtBr .D T [] .A T [] := by
  left
  dsimp [Mu1, M1, M2]
  have h : ∀ (q : Fin 7), tab .D q 0 ≤ tab .A q 0 := by decide
  have hq := h (qT T)
  omega

private theorem M1_A_pos_aux (a' : ℕ) (s : Fin 3) (q : Fin 7) (z : Fin 6) :
    dm_z a' s z + tab .D q (next_z a' s z) < 3 * (a' + 1) + tab .A q 0 := by
  rcases a' with _ | a''
  · revert s q z; decide
  · have hq : tab .D q 0 < 3 + tab .A q 0 := by revert q; decide
    dsimp [dm_z, next_z]
    omega

private theorem lt_A_pos_0 (T : List BRTok) (a' b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    LtBr .D T ((a', 0) :: R) .A T ((a' + 1, b) :: R) := by
  left
  dsimp [Mu1, M1, M2]
  rw [mod3Fin_of_eq0 hb]
  have h := M1_A_pos_aux a' 0 (qT T) (zR R)
  dsimp [dm_z, next_z, wr_K] at h ⊢
  omega

private theorem lt_A_pos_1 (T : List BRTok) (a' b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    LtBr .D T ((a', 1) :: R) .A T ((a' + 1, b) :: R) := by
  left
  dsimp [Mu1, M1, M2]
  rw [mod3Fin_of_eq1 hb]
  have h := M1_A_pos_aux a' 1 (qT T) (zR R)
  dsimp [dm_z, next_z, wr_K] at h ⊢
  omega

private theorem lt_A_pos_2 (T : List BRTok) (a' b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    LtBr .D T ((a', 2) :: R) .A T ((a' + 1, b) :: R) := by
  left
  dsimp [Mu1, M1, M2]
  rw [mod3Fin_of_eq2 hb]
  have h := M1_A_pos_aux a' 2 (qT T) (zR R)
  dsimp [dm_z, next_z, wr_K] at h ⊢
  omega

private theorem lt_F1_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .A (.t0 :: .t0 :: T) R .F1 (.t1 :: T) R := by
  left
  dsimp [Mu1, M1, M2]
  have h : ∀ (q : Fin 7) (z : Fin 6),
      dm_q .t0 q + dm_q .t0 (next_q .t0 q) + tab .A (next_q .t0 (next_q .t0 q)) z <
      dm_q .t1 q + tab .F1 (next_q .t1 q) z := by decide
  have hqz := h (qT T) (zR R)
  omega

private theorem lt_A_0_0 (T : List BRTok) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    LtBr .A (.t0 :: T) R .A T ((0, b) :: R) := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    rw [mod3Fin_of_eq0 hb]
    dsimp
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + tab .A (next_q .t0 q) z ≤ dm_z 0 0 z + tab .A q (next_z 0 0 z) := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; rw [mod3Fin_of_eq0 hb]; dsimp; ring_nf; omega

private theorem lt_A_0_1 (T : List BRTok) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    LtBr .D (.t0 :: T) R .A T ((0, b) :: R) := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    rw [mod3Fin_of_eq1 hb]
    dsimp
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + tab .D (next_q .t0 q) z ≤ dm_z 0 1 z + tab .A q (next_z 0 1 z) := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; rw [mod3Fin_of_eq1 hb]; dsimp; ring_nf; omega

private theorem lt_A_0_2 (T : List BRTok) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    LtBr .A (.t2 :: T) R .A T ((0, b) :: R) := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    rw [mod3Fin_of_eq2 hb]
    dsimp
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t2 q + tab .A (next_q .t2 q) z ≤ dm_z 0 2 z + tab .A q (next_z 0 2 z) := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; rw [mod3Fin_of_eq2 hb]; dsimp; ring_nf; omega

private theorem lt_D_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F1 T ((0, 0) :: R) .D (.t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + tab .F1 q (next_z 0 0 z) ≤ dm_q .t0 q + tab .D (next_q .t0 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_D_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .A (.t0 :: .t1 :: T) R .D (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t1 q + dm_q .t0 (next_q .t1 q) + tab .A (next_q .t0 (next_q .t1 q)) z ≤
        dm_q .t2 q + tab .D (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F T R .F1 (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        tab .F q z ≤ dm_q .t2 q + tab .F1 (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t0_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D T ((0, 2) :: R) .F1 (.t0 :: .t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 2 z + tab .D q (next_z 0 2 z) ≤
        dm_q .t0 q + dm_q .t0 (next_q .t0 q) + tab .F1 (next_q .t0 (next_q .t0 q)) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t0_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .B T ((0, 2) :: R) .F1 (.t0 :: .t1 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 2 z + tab .B q (next_z 0 2 z) ≤
        dm_q .t1 q + dm_q .t0 (next_q .t1 q) + tab .F1 (next_q .t0 (next_q .t1 q)) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F1_t0_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D (.t0 :: T) ((0, 2) :: R) .F1 (.t0 :: .t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + dm_z 0 2 z + tab .D (next_q .t0 q) (next_z 0 2 z) ≤
        dm_q .t2 q + dm_q .t0 (next_q .t2 q) + tab .F1 (next_q .t0 (next_q .t2 q)) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F T ((0, 0) :: R) .F (.t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + tab .F q (next_z 0 0 z) ≤ dm_q .t0 q + tab .F (next_q .t0 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .F1 T ((0, 1) :: (0, 0) :: (0, 0) :: R) .F (.t1 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + dm_z 0 0 (next_z 0 0 z) + dm_z 0 1 (next_z 0 0 (next_z 0 0 z)) +
        tab .F1 q (next_z 0 1 (next_z 0 0 (next_z 0 0 z))) ≤
        dm_q .t1 q + tab .F (next_q .t1 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_F_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D T ((0, 2) :: (0, 0) :: (0, 0) :: R) .F (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 0 z + dm_z 0 0 (next_z 0 0 z) + dm_z 0 2 (next_z 0 0 (next_z 0 0 z)) +
        tab .D q (next_z 0 2 (next_z 0 0 (next_z 0 0 z))) ≤
        dm_q .t2 q + tab .F (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_B_t0 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D T ((0, 1) :: R) .B (.t0 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 1 z + tab .D q (next_z 0 1 z) ≤ dm_q .t0 q + tab .B (next_q .t0 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_B_t1 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .B T ((0, 1) :: R) .B (.t1 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_z 0 1 z + tab .B q (next_z 0 1 z) ≤ dm_q .t1 q + tab .B (next_q .t1 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem lt_B_t2 (T : List BRTok) (R : List (ℕ × ℕ)) :
    LtBr .D (.t0 :: T) ((0, 1) :: R) .B (.t2 :: T) R := by
  right; constructor
  · dsimp [Mu1, M1, M2]
    have h : ∀ (q : Fin 7) (z : Fin 6),
        dm_q .t0 q + dm_z 0 1 z + tab .D (next_q .t0 q) (next_z 0 1 z) ≤
        dm_q .t2 q + tab .B (next_q .t2 q) z := by decide
    have hqz := h (qT T) (zR R)
    omega
  · dsimp [Mu2, M3]; ring_nf; omega

private theorem mode_BR_111_1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_111_1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  have hstep : (cfg_BR_111_1 L R) [target_tm]⊢⁺ cfg_br_A [] L R := by
    unfold cfg_BR_111_1 cfg_br_A
    rw [encBRToks_nil]
    iterate 1 step
    finish
  have hbr : ∀ m T R',
      ∃ cfg', ((cfg_br m T L R') [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
    apply br_lex2_ind
    intro m T R' ih
    cases m with
    | A =>
      rcases R' with _ | ⟨⟨a, b⟩, R''⟩
      · obtain ⟨cfg', hsteps, hout⟩ := ih .D T [] (lt_A_nil T)
        refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
        unfold cfg_br cfg_br_A cfg_br_D
        iterate 4 step
        finish
      · rcases mod3_cases b with hb0 | hb1 | hb2
        · rcases a with _ | a'
          · obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t0 :: T) R'' (lt_A_0_0 T b R'' hb0)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_br_A
            rw [encRight_mod3 0 b R'', hb0, encRight_d0_s0 R'', encBRToks_t0]
            iterate 2 step
            finish
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D T ((a', 0) :: R'') (lt_A_pos_0 T a' b R'' hb0)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_br_A cfg_br_D
            rw [encRight_mod3 (a' + 1) b R'', hb0, encRight_succ a' 0 R'', encRight_run_s0 a' R'']
            iterate 4 step
            finish
        · rcases a with _ | a'
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D (.t0 :: T) R'' (lt_A_0_1 T b R'' hb1)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_br_A cfg_br_D
            rw [encRight_mod3 0 b R'', hb1, encRight_d0_s1 R'', encBRToks_t0,
              encRight_eq_zero_cons_tail R'']
            iterate 4 step
            finish
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D T ((a', 1) :: R'') (lt_A_pos_1 T a' b R'' hb1)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_br_A cfg_br_D
            rw [encRight_mod3 (a' + 1) b R'', hb1, encRight_succ a' 1 R'', encRight_run_s1 a' R'']
            iterate 4 step
            finish
        · rcases a with _ | a'
          · obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t2 :: T) R'' (lt_A_0_2 T b R'' hb2)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_br_A
            rw [encRight_mod3 0 b R'', hb2, encRight_d0_s2 R'', encBRToks_t2]
            iterate 4 step
            finish
          · obtain ⟨cfg', hsteps, hout⟩ := ih .D T ((a', 2) :: R'') (lt_A_pos_2 T a' b R'' hb2)
            refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
            unfold cfg_br cfg_br_A cfg_br_D
            rw [encRight_mod3 (a' + 1) b R'', hb2, encRight_succ a' 2 R'', encRight_run_s2 a' R'']
            iterate 4 step
            finish
    | D =>
      rcases T with _ | ⟨t, T'⟩
      · exact br_D_nil L R'
      · cases t with
        | t0 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .F1 T' ((0, 0) :: R') (lt_D_t0 T' R')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (br_D_t0 T' L R') (stepPlus_stepStar hsteps), hout⟩
        | t1 => exact br_D_t1 T' L R'
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t0 :: .t1 :: T') R' (lt_D_t2 T' R')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (br_D_t2 T' L R') (stepPlus_stepStar hsteps), hout⟩
    | F1 =>
      rcases T with _ | ⟨t, T'⟩
      · exact
          ⟨cfg_BR_11_1 L ((0, 0) :: R'), br_F1_nil L R', Or.inl ⟨.BR_11_1, L, (0, 0) :: R', rfl⟩⟩
      · cases t with
        | t1 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .A (.t0 :: .t0 :: T') R' (lt_F1_t1 T' R')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (br_F1_t1 T' L R') (stepPlus_stepStar hsteps), hout⟩
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .F T' R' (lt_F1_t2 T' R')
          exact
            ⟨cfg', stepPlus_stepStar_stepPlus (br_F1_t2 T' L R') (stepPlus_stepStar hsteps), hout⟩
        | t0 =>
          rcases T' with _ | ⟨t', T''⟩
          · exact ⟨cfg_AR_n_n (bumpHead (bumpHead (bumpHead L))) ((0, 2) :: R'), br_F1_t0_nil L R',
              Or.inl ⟨.AR_n_n, bumpHead (bumpHead (bumpHead L)), (0, 2) :: R', rfl⟩⟩
          · cases t' with
            | t0 =>
              obtain ⟨cfg', hsteps, hout⟩ := ih .D T'' ((0, 2) :: R') (lt_F1_t0_t0 T'' R')
              exact
                ⟨cfg', stepPlus_stepStar_stepPlus (br_F1_t0_t0 T'' L R') (stepPlus_stepStar hsteps),
                  hout⟩
            | t1 =>
              obtain ⟨cfg', hsteps, hout⟩ := ih .B T'' ((0, 2) :: R') (lt_F1_t0_t1 T'' R')
              exact
                ⟨cfg', stepPlus_stepStar_stepPlus (br_F1_t0_t1 T'' L R') (stepPlus_stepStar hsteps),
                  hout⟩
            | t2 =>
              obtain ⟨cfg', hsteps, hout⟩ := ih .D (.t0 :: T'') ((0, 2) :: R') (lt_F1_t0_t2 T'' R')
              exact
                ⟨cfg', stepPlus_stepStar_stepPlus (br_F1_t0_t2 T'' L R') (stepPlus_stepStar hsteps),
                  hout⟩
    | F =>
      rcases T with _ | ⟨t, T'⟩
      · refine ⟨⟨some D, ⟨1, encLeft L, [1, 0, 1, 1, 0, 1, 0, 1] +> encRight R'⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_br cfg_br_F
        rw [encBRToks_nil, encRight_d0_s1 ((0, 0) :: R'), encRight_d0_s0 R',
          encRight_eq_zero_cons_tail R']
        iterate 13 step
        rw [← encRight_eq_zero_cons_tail R']
        finish
      · cases t with
        | t0 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .F T' ((0, 0) :: R') (lt_F_t0 T' R')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_br_F
          rw [encBRToks_t0, encRight_d0_s1 ((0, 0) :: R'), encRight_d0_s1 ((0, 0) :: (0, 0) :: R'),
            encRight_d0_s0 ((0, 0) :: R'), encRight_d0_s0 R', encRight_eq_zero_cons_tail R']
          iterate 12 step
          rw [← encRight_eq_zero_cons_tail R']
          finish
        | t1 =>
          obtain
            ⟨cfg', hsteps, hout⟩ := ih .F1 T' ((0, 1) :: (0, 0) :: (0, 0) :: R') (lt_F_t1 T' R')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_br_F cfg_br_F1
          rw [encBRToks_t1, encRight_d0_s1 ((0, 0) :: R'), encRight_d0_s1 ((0, 0) :: (0, 0) :: R'),
            encRight_d0_s0 ((0, 0) :: R'), encRight_d0_s0 R', encRight_eq_zero_cons_tail R']
          iterate 12 step
          rw [← encRight_eq_zero_cons_tail R']
          finish
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .D T' ((0, 2) :: (0, 0) :: (0, 0) :: R') (lt_F_t2 T' R')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_br_F cfg_br_D
          rw [encBRToks_t2, encRight_d0_s1 ((0, 0) :: R'), encRight_d0_s2 ((0, 0) :: (0, 0) :: R'),
            encRight_d0_s0 ((0, 0) :: R'), encRight_d0_s0 R', encRight_eq_zero_cons_tail R',
              listblank_append_cons, encBRToks_eq_zero_cons_tail T']
          iterate 15 step
          rw [← encBRToks_eq_zero_cons_tail T', ← encRight_eq_zero_cons_tail R']
          finish
    | B =>
      rcases T with _ | ⟨t, T'⟩
      · refine
          ⟨cfg_AL_n_1 L ((0, 1) :: (0, 0) :: R'), ?_, Or.inl
            ⟨.AL_n_1, L, (0, 1) :: (0, 0) :: R', rfl⟩⟩
        unfold cfg_br cfg_br_B cfg_AL_n_1
        rw [encBRToks_nil, encRight_d0_s1 ((0, 0) :: R'), encRight_d0_s0 R',
          encRight_eq_zero_cons_tail R']
        iterate 18 step
        rw [← encRight_eq_zero_cons_tail R']
        finish
      · cases t with
        | t0 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .D T' ((0, 1) :: R') (lt_B_t0 T' R')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_br_B cfg_br_D
          rw [encBRToks_t0, encRight_d0_s1 R']
          iterate 3 step
          finish
        | t1 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .B T' ((0, 1) :: R') (lt_B_t1 T' R')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_br_B
          rw [encBRToks_t1, encRight_d0_s1 R']
          iterate 5 step
          finish
        | t2 =>
          obtain ⟨cfg', hsteps, hout⟩ := ih .D (.t0 :: T') ((0, 1) :: R') (lt_B_t2 T' R')
          refine ⟨cfg', stepPlus_stepStar_stepPlus ?_ (stepPlus_stepStar hsteps), hout⟩
          unfold cfg_br cfg_br_B cfg_br_D
          rw [encBRToks_t2, encBRToks_t0, encRight_d0_s1 R']
          iterate 5 step
          finish
  obtain ⟨cfg', hsteps, hout⟩ := hbr .A [] R
  exact ⟨cfg', stepPlus_stepStar_stepPlus hstep (stepPlus_stepStar hsteps), hout⟩

private theorem mode_AR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_CR_n_n (bumpHead L) [], ?_, Or.inl ⟨.CR_n_n, bumpHead L, [], rfl⟩⟩
    unfold cfg_AR_n_n cfg_CR_n_n
    rw [← encLeft_cons_one L]
    iterate 3 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases a1 with _ | a8
      · refine ⟨cfg_BR_1_1 L R3, ?_, Or.inl ⟨.BR_1_1, L, R3, rfl⟩⟩
        unfold cfg_AR_n_n cfg_BR_1_1
        rw [encRight_mod3 0 b2 R3, hb4_0, encRight_d0_s0 R3]
        iterate 1 step
        finish
      · refine
          ⟨cfg_CR_n_n (bumpHead L) ((a8, 0) :: R3), ?_, Or.inl
            ⟨.CR_n_n, bumpHead L, (a8, 0) :: R3, rfl⟩⟩
        unfold cfg_AR_n_n cfg_CR_n_n
        rw [encRight_mod3 (a8 + 1) b2 R3, hb4_0, encRight_succ a8 0 R3, encRight_run_s0 a8 R3,
          ← encLeft_cons_one L]
        iterate 3 step
        finish
    · rcases a1 with _ | a9
      · rcases R3 with _ | ⟨⟨a10, b11⟩, R12⟩
        · refine ⟨cfg_CR_n_n ((1, 0) :: L) [], ?_, Or.inl ⟨.CR_n_n, (1, 0) :: L, [], rfl⟩⟩
          unfold cfg_AR_n_n cfg_CR_n_n
          rw [encRight_mod3 0 b2 [], hb4_1, encRight_d0_s1 [], encLeft_d1_s0 L]
          iterate 3 step
          finish
        · rcases mod3_cases b11 with hb13_0 | hb13_1 | hb13_2
          · refine
              ⟨cfg_CR_n_n ((1, 0) :: L) ((a10, 0) :: R12), ?_, Or.inl
                ⟨.CR_n_n, (1, 0) :: L, (a10, 0) :: R12, rfl⟩⟩
            unfold cfg_AR_n_n cfg_CR_n_n
            rw [encRight_mod3 0 b2 ((a10, b11) :: R12), hb4_1, encRight_d0_s1 ((a10, b11) :: R12),
              encRight_mod3 a10 b11 R12, hb13_0, encRight_run_s0 a10 R12, encLeft_d1_s0 L]
            iterate 3 step
            finish
          · refine
              ⟨cfg_CR_n_n ((1, 0) :: L) ((a10, 1) :: R12), ?_, Or.inl
                ⟨.CR_n_n, (1, 0) :: L, (a10, 1) :: R12, rfl⟩⟩
            unfold cfg_AR_n_n cfg_CR_n_n
            rw [encRight_mod3 0 b2 ((a10, b11) :: R12), hb4_1, encRight_d0_s1 ((a10, b11) :: R12),
              encRight_mod3 a10 b11 R12, hb13_1, encRight_run_s1 a10 R12, encLeft_d1_s0 L]
            iterate 3 step
            finish
          · refine
              ⟨cfg_CR_n_n ((1, 0) :: L) ((a10, 2) :: R12), ?_, Or.inl
                ⟨.CR_n_n, (1, 0) :: L, (a10, 2) :: R12, rfl⟩⟩
            unfold cfg_AR_n_n cfg_CR_n_n
            rw [encRight_mod3 0 b2 ((a10, b11) :: R12), hb4_1, encRight_d0_s1 ((a10, b11) :: R12),
              encRight_mod3 a10 b11 R12, hb13_2, encRight_run_s2 a10 R12, encLeft_d1_s0 L]
            iterate 3 step
            finish
      · refine
          ⟨cfg_CR_n_n (bumpHead L) ((a9, 1) :: R3), ?_, Or.inl
            ⟨.CR_n_n, bumpHead L, (a9, 1) :: R3, rfl⟩⟩
        unfold cfg_AR_n_n cfg_CR_n_n
        rw [encRight_mod3 (a9 + 1) b2 R3, hb4_1, encRight_succ a9 1 R3, encRight_run_s1 a9 R3,
          ← encLeft_cons_one L]
        iterate 3 step
        finish
    · rcases a1 with _ | a17
      · rcases R3 with _ | ⟨⟨a18, b19⟩, R20⟩
        · refine ⟨cfg_AR_n_n ((2, 0) :: L) [], ?_, Or.inl ⟨.AR_n_n, (2, 0) :: L, [], rfl⟩⟩
          unfold cfg_AR_n_n
          rw [encRight_mod3 0 b2 [], hb4_2, encRight_d0_s2 [], encLeft_d2_s0 L]
          iterate 4 step
          finish
        · rcases mod3_cases b19 with hb21_0 | hb21_1 | hb21_2
          · refine
              ⟨cfg_AR_n_n ((2, 0) :: L) ((a18, 0) :: R20), ?_, Or.inl
                ⟨.AR_n_n, (2, 0) :: L, (a18, 0) :: R20, rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod3 0 b2 ((a18, b19) :: R20), hb4_2, encRight_d0_s2 ((a18, b19) :: R20),
              encRight_mod3 a18 b19 R20, hb21_0, encRight_run_s0 a18 R20, encLeft_d2_s0 L]
            iterate 4 step
            finish
          · refine
              ⟨cfg_AR_n_n ((2, 0) :: L) ((a18, 1) :: R20), ?_, Or.inl
                ⟨.AR_n_n, (2, 0) :: L, (a18, 1) :: R20, rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod3 0 b2 ((a18, b19) :: R20), hb4_2, encRight_d0_s2 ((a18, b19) :: R20),
              encRight_mod3 a18 b19 R20, hb21_1, encRight_run_s1 a18 R20, encLeft_d2_s0 L]
            iterate 4 step
            finish
          · refine
              ⟨cfg_AR_n_n ((2, 0) :: L) ((a18, 2) :: R20), ?_, Or.inl
                ⟨.AR_n_n, (2, 0) :: L, (a18, 2) :: R20, rfl⟩⟩
            unfold cfg_AR_n_n
            rw [encRight_mod3 0 b2 ((a18, b19) :: R20), hb4_2, encRight_d0_s2 ((a18, b19) :: R20),
              encRight_mod3 a18 b19 R20, hb21_2, encRight_run_s2 a18 R20, encLeft_d2_s0 L]
            iterate 4 step
            finish
      · refine
          ⟨cfg_CR_n_n (bumpHead L) ((a17, 2) :: R3), ?_, Or.inl
            ⟨.CR_n_n, bumpHead L, (a17, 2) :: R3, rfl⟩⟩
        unfold cfg_AR_n_n cfg_CR_n_n
        rw [encRight_mod3 (a17 + 1) b2 R3, hb4_2, encRight_succ a17 2 R3, encRight_run_s2 a17 R3,
          ← encLeft_cons_one L]
        iterate 3 step
        finish

private theorem mode_CR_n_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · rcases L with _ | ⟨⟨a8, b9⟩, L10⟩
    · refine ⟨cfg_AR_n_n [] [(0, 0), (0, 0)], ?_, Or.inl ⟨.AR_n_n, [], [(0, 0), (0, 0)], rfl⟩⟩
      unfold cfg_CR_n_n cfg_AR_n_n
      rw [encRight_d0_s0 [(0, 0)], encRight_d0_s0 []]
      iterate 4 step
      finish
    · rcases mod2_cases b9 with hb11_0 | hb11_1
      · rcases a8 with _ | a14
        · rcases L10 with _ | ⟨⟨a15, b16⟩, L17⟩
          · refine ⟨cfg_AR_n_n [] [(1, 1)], ?_, Or.inl ⟨.AR_n_n, [], [(1, 1)], rfl⟩⟩
            unfold cfg_CR_n_n cfg_AR_n_n
            rw [encLeft_mod2 0 b9 [], hb11_0, encLeft_d0_s0 [], encRight_d1_s1 []]
            iterate 4 step
            finish
          · rcases mod2_cases b16 with hb18_0 | hb18_1
            · rcases a15 with _ | a21
              · refine
                  ⟨cfg_CR_n_n (bumpHead L17) [(0, 1)], ?_, Or.inl
                    ⟨.CR_n_n, bumpHead L17, [(0, 1)], rfl⟩⟩
                unfold cfg_CR_n_n
                rw [encLeft_mod2 0 b9 (((0), b16) :: L17), hb11_0,
                  encLeft_d0_s0 (((0), b16) :: L17), encLeft_mod2 0 b16 L17, hb18_0,
                    encLeft_d0_s0 L17, ← encLeft_cons_one L17, encRight_d0_s1 []]
                iterate 5 step
                finish
              · refine
                  ⟨cfg_CR_n_n ((a21, 0) :: L17) [(0, 1)], ?_, Or.inl
                    ⟨.CR_n_n, (a21, 0) :: L17, [(0, 1)], rfl⟩⟩
                unfold cfg_CR_n_n
                rw [encLeft_mod2 0 b9 (((a21 + 1), b16) :: L17), hb11_0,
                  encLeft_d0_s0 (((a21 + 1), b16) :: L17), encLeft_mod2 (a21 + 1) b16 L17, hb18_0,
                    encLeft_succ a21 0 L17, encLeft_run_s0 a21 L17, encRight_d0_s1 []]
                iterate 7 step
                finish
            · rcases a15 with _ | a22
              · refine
                  ⟨cfg_CR_n_n ((0, 0) :: L17) [(0, 1)], ?_, Or.inl
                    ⟨.CR_n_n, (0, 0) :: L17, [(0, 1)], rfl⟩⟩
                unfold cfg_CR_n_n
                rw [encLeft_mod2 0 b9 (((0), b16) :: L17), hb11_0,
                  encLeft_d0_s0 (((0), b16) :: L17), encLeft_mod2 0 b16 L17, hb18_1,
                    encLeft_d0_s1 L17, encLeft_d0_s0 L17, encRight_d0_s1 []]
                iterate 5 step
                finish
              · refine
                  ⟨cfg_CR_n_n ((a22, 1) :: L17) [(0, 1)], ?_, Or.inl
                    ⟨.CR_n_n, (a22, 1) :: L17, [(0, 1)], rfl⟩⟩
                unfold cfg_CR_n_n
                rw [encLeft_mod2 0 b9 (((a22 + 1), b16) :: L17), hb11_0,
                  encLeft_d0_s0 (((a22 + 1), b16) :: L17), encLeft_mod2 (a22 + 1) b16 L17, hb18_1,
                    encLeft_succ a22 1 L17, encLeft_run_s1 a22 L17, encRight_d0_s1 []]
                iterate 7 step
                finish
        · rcases a14 with _ | a23
          · refine ⟨cfg_FL_1_n L10 [(0, 0)], ?_, Or.inl ⟨.FL_1_n, L10, [(0, 0)], rfl⟩⟩
            unfold cfg_CR_n_n cfg_FL_1_n
            rw [encLeft_mod2 ((0) + 1) b9 L10, hb11_0, encLeft_d1_s0 L10, encRight_d0_s0 []]
            iterate 3 step
            finish
          · rcases a23 with _ | a24
            · refine
                ⟨cfg_AR_n_n (bumpHead (bumpHead L10)) [(0, 0)], ?_, Or.inl
                  ⟨.AR_n_n, bumpHead (bumpHead L10), [(0, 0)], rfl⟩⟩
              unfold cfg_CR_n_n cfg_AR_n_n
              rw [encLeft_mod2 (((0) + 1) + 1) b9 L10, hb11_0, encLeft_d2_s0 L10,
                ← encLeft_cons_one (bumpHead L10), ← encLeft_cons_one L10, encRight_d0_s0 []]
              iterate 6 step
              finish
            · refine
                ⟨cfg_AL_n_1 ((a24, 0) :: L10) [(0, 0)], ?_, Or.inl
                  ⟨.AL_n_1, (a24, 0) :: L10, [(0, 0)], rfl⟩⟩
              unfold cfg_CR_n_n cfg_AL_n_1
              rw [encLeft_mod2 (((a24 + 1) + 1) + 1) b9 L10, hb11_0,
                encLeft_succ (a24 + 1 + 1) 0 L10, encLeft_succ (a24 + 1) 0 L10,
                  encLeft_succ a24 0 L10, encLeft_run_s0 a24 L10, encRight_d0_s0 []]
              iterate 4 step
              finish
      · rcases a8 with _ | a25
        · refine
            ⟨cfg_AR_n_n (bumpHead (bumpHead (bumpHead L10))) [], ?_, Or.inl
              ⟨.AR_n_n, bumpHead (bumpHead (bumpHead L10)), [], rfl⟩⟩
          unfold cfg_CR_n_n cfg_AR_n_n
          rw [encLeft_mod2 0 b9 L10, hb11_1, encLeft_d0_s1 L10,
            ← encLeft_cons_one (bumpHead (bumpHead L10)), ← encLeft_cons_one (bumpHead L10),
              ← encLeft_cons_one L10]
          iterate 6 step
          finish
        · rcases a25 with _ | a26
          · refine
              ⟨⟨some D,
                ⟨1, encLeft L10,
                  (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank
                    (Fin 2))⟩⟩, ?_, Or.inr rfl⟩
            unfold cfg_CR_n_n
            rw [encLeft_mod2 ((0) + 1) b9 L10, hb11_1, encLeft_d1_s1 L10]
            iterate 4 step
            finish
          · rcases a26 with _ | a27
            · refine
                ⟨cfg_AR_n_n ((1, 0) :: L10) [(0, 0)], ?_, Or.inl
                  ⟨.AR_n_n, (1, 0) :: L10, [(0, 0)], rfl⟩⟩
              unfold cfg_CR_n_n cfg_AR_n_n
              rw [encLeft_mod2 (((0) + 1) + 1) b9 L10, hb11_1, encLeft_d2_s1 L10, encLeft_d1_s0 L10,
                encRight_d0_s0 []]
              iterate 6 step
              finish
            · refine
                ⟨cfg_AL_n_1 ((a27, 1) :: L10) [(0, 0)], ?_, Or.inl
                  ⟨.AL_n_1, (a27, 1) :: L10, [(0, 0)], rfl⟩⟩
              unfold cfg_CR_n_n cfg_AL_n_1
              rw [encLeft_mod2 (((a27 + 1) + 1) + 1) b9 L10, hb11_1,
                encLeft_succ (a27 + 1 + 1) 1 L10, encLeft_succ (a27 + 1) 1 L10,
                  encLeft_succ a27 1 L10, encLeft_run_s1 a27 L10, encRight_d0_s0 []]
              iterate 4 step
              finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · rcases L with _ | ⟨⟨a28, b29⟩, L30⟩
      · refine
          ⟨cfg_AR_n_n [] ((0, 0) :: (0, 0) :: (a1, 0) :: R3), ?_, Or.inl
            ⟨.AR_n_n, [], (0, 0) :: (0, 0) :: (a1, 0) :: R3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_AR_n_n
        rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
          encRight_d0_s0 ((0, 0) :: (a1, 0) :: R3), encRight_d0_s0 ((a1, 0) :: R3),
            encRight_run_s0 a1 R3]
        iterate 4 step
        finish
      · rcases mod2_cases b29 with hb31_0 | hb31_1
        · rcases a28 with _ | a34
          · rcases L30 with _ | ⟨⟨a35, b36⟩, L37⟩
            · refine
                ⟨cfg_AR_n_n [] ((1, 1) :: (a1, 0) :: R3), ?_, Or.inl
                  ⟨.AR_n_n, [], (1, 1) :: (a1, 0) :: R3, rfl⟩⟩
              unfold cfg_CR_n_n cfg_AR_n_n
              rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_mod2 0 b29 [],
                hb31_0, encLeft_d0_s0 [], encRight_d1_s1 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
              iterate 4 step
              finish
            · rcases mod2_cases b36 with hb38_0 | hb38_1
              · rcases a35 with _ | a41
                · refine
                    ⟨cfg_CR_n_n (bumpHead L37) ((0, 1) :: (a1, 0) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, bumpHead L37, (0, 1) :: (a1, 0) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                    encLeft_mod2 0 b29 (((0), b36) :: L37), hb31_0,
                      encLeft_d0_s0 (((0), b36) :: L37), encLeft_mod2 0 b36 L37, hb38_0,
                        encLeft_d0_s0 L37, ← encLeft_cons_one L37, encRight_d0_s1 ((a1, 0) :: R3),
                          encRight_run_s0 a1 R3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_CR_n_n ((a41, 0) :: L37) ((0, 1) :: (a1, 0) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (a41, 0) :: L37, (0, 1) :: (a1, 0) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                    encLeft_mod2 0 b29 (((a41 + 1), b36) :: L37), hb31_0,
                      encLeft_d0_s0 (((a41 + 1), b36) :: L37), encLeft_mod2 (a41 + 1) b36 L37,
                        hb38_0, encLeft_succ a41 0 L37, encLeft_run_s0 a41 L37,
                          encRight_d0_s1 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
                  iterate 7 step
                  finish
              · rcases a35 with _ | a42
                · refine
                    ⟨cfg_CR_n_n ((0, 0) :: L37) ((0, 1) :: (a1, 0) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (0, 0) :: L37, (0, 1) :: (a1, 0) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                    encLeft_mod2 0 b29 (((0), b36) :: L37), hb31_0,
                      encLeft_d0_s0 (((0), b36) :: L37), encLeft_mod2 0 b36 L37, hb38_1,
                        encLeft_d0_s1 L37, encLeft_d0_s0 L37, encRight_d0_s1 ((a1, 0) :: R3),
                          encRight_run_s0 a1 R3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_CR_n_n ((a42, 1) :: L37) ((0, 1) :: (a1, 0) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (a42, 1) :: L37, (0, 1) :: (a1, 0) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                    encLeft_mod2 0 b29 (((a42 + 1), b36) :: L37), hb31_0,
                      encLeft_d0_s0 (((a42 + 1), b36) :: L37), encLeft_mod2 (a42 + 1) b36 L37,
                        hb38_1, encLeft_succ a42 1 L37, encLeft_run_s1 a42 L37,
                          encRight_d0_s1 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
                  iterate 7 step
                  finish
          · rcases a34 with _ | a43
            · refine
                ⟨cfg_FL_1_n L30 ((0, 0) :: (a1, 0) :: R3), ?_, Or.inl
                  ⟨.FL_1_n, L30, (0, 0) :: (a1, 0) :: R3, rfl⟩⟩
              unfold cfg_CR_n_n cfg_FL_1_n
              rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                encLeft_mod2 ((0) + 1) b29 L30, hb31_0, encLeft_d1_s0 L30,
                  encRight_d0_s0 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
              iterate 3 step
              finish
            · rcases a43 with _ | a44
              · refine
                  ⟨cfg_AR_n_n (bumpHead (bumpHead L30)) ((0, 0) :: (a1, 0) :: R3), ?_, Or.inl
                    ⟨.AR_n_n, bumpHead (bumpHead L30), (0, 0) :: (a1, 0) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AR_n_n
                rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                  encLeft_mod2 (((0) + 1) + 1) b29 L30, hb31_0, encLeft_d2_s0 L30,
                    ← encLeft_cons_one (bumpHead L30), ← encLeft_cons_one L30,
                      encRight_d0_s0 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_1 ((a44, 0) :: L30) ((0, 0) :: (a1, 0) :: R3), ?_, Or.inl
                    ⟨.AL_n_1, (a44, 0) :: L30, (0, 0) :: (a1, 0) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AL_n_1
                rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                  encLeft_mod2 (((a44 + 1) + 1) + 1) b29 L30,
                    hb31_0, encLeft_succ (a44 + 1 + 1) 0 L30, encLeft_succ (a44 + 1) 0 L30,
                      encLeft_succ a44 0 L30, encLeft_run_s0 a44 L30,
                        encRight_d0_s0 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
                iterate 4 step
                finish
        · rcases a28 with _ | a45
          · refine
              ⟨cfg_AR_n_n (bumpHead (bumpHead (bumpHead L30))) ((a1, 0) :: R3), ?_, Or.inl
                ⟨.AR_n_n, bumpHead (bumpHead (bumpHead L30)), (a1, 0) :: R3, rfl⟩⟩
            unfold cfg_CR_n_n cfg_AR_n_n
            rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_mod2 0 b29 L30,
              hb31_1, encLeft_d0_s1 L30, ← encLeft_cons_one (bumpHead (bumpHead L30)),
                ← encLeft_cons_one (bumpHead L30), ← encLeft_cons_one L30]
            iterate 6 step
            finish
          · rcases a45 with _ | a46
            · refine
                ⟨⟨some D,
                  ⟨1, encLeft L30,
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (([0] : List (Fin
                      2)) ^ a1) +> ((1 : Fin 2) >> encRight R3)⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_CR_n_n
              rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                encLeft_mod2 ((0) + 1) b29 L30, hb31_1, encLeft_d1_s1 L30]
              iterate 4 step
              finish
            · rcases a46 with _ | a47
              · refine
                  ⟨cfg_AR_n_n ((1, 0) :: L30) ((0, 0) :: (a1, 0) :: R3), ?_, Or.inl
                    ⟨.AR_n_n, (1, 0) :: L30, (0, 0) :: (a1, 0) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AR_n_n
                rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                  encLeft_mod2 (((0) + 1) + 1) b29 L30, hb31_1, encLeft_d2_s1 L30,
                    encLeft_d1_s0 L30, encRight_d0_s0 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_1 ((a47, 1) :: L30) ((0, 0) :: (a1, 0) :: R3), ?_, Or.inl
                    ⟨.AL_n_1, (a47, 1) :: L30, (0, 0) :: (a1, 0) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AL_n_1
                rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3,
                  encLeft_mod2 (((a47 + 1) + 1) + 1) b29 L30,
                    hb31_1, encLeft_succ (a47 + 1 + 1) 1 L30, encLeft_succ (a47 + 1) 1 L30,
                      encLeft_succ a47 1 L30, encLeft_run_s1 a47 L30,
                        encRight_d0_s0 ((a1, 0) :: R3), encRight_run_s0 a1 R3]
                iterate 4 step
                finish
    · rcases L with _ | ⟨⟨a48, b49⟩, L50⟩
      · refine
          ⟨cfg_AR_n_n [] ((0, 0) :: (0, 0) :: (a1, 1) :: R3), ?_, Or.inl
            ⟨.AR_n_n, [], (0, 0) :: (0, 0) :: (a1, 1) :: R3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_AR_n_n
        rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
          encRight_d0_s0 ((0, 0) :: (a1, 1) :: R3), encRight_d0_s0 ((a1, 1) :: R3),
            encRight_run_s1 a1 R3]
        iterate 4 step
        finish
      · rcases mod2_cases b49 with hb51_0 | hb51_1
        · rcases a48 with _ | a54
          · rcases L50 with _ | ⟨⟨a55, b56⟩, L57⟩
            · refine
                ⟨cfg_AR_n_n [] ((1, 1) :: (a1, 1) :: R3), ?_, Or.inl
                  ⟨.AR_n_n, [], (1, 1) :: (a1, 1) :: R3, rfl⟩⟩
              unfold cfg_CR_n_n cfg_AR_n_n
              rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_mod2 0 b49 [],
                hb51_0, encLeft_d0_s0 [], encRight_d1_s1 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
              iterate 4 step
              finish
            · rcases mod2_cases b56 with hb58_0 | hb58_1
              · rcases a55 with _ | a61
                · refine
                    ⟨cfg_CR_n_n (bumpHead L57) ((0, 1) :: (a1, 1) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, bumpHead L57, (0, 1) :: (a1, 1) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                    encLeft_mod2 0 b49 (((0), b56) :: L57), hb51_0,
                      encLeft_d0_s0 (((0), b56) :: L57), encLeft_mod2 0 b56 L57, hb58_0,
                        encLeft_d0_s0 L57, ← encLeft_cons_one L57, encRight_d0_s1 ((a1, 1) :: R3),
                          encRight_run_s1 a1 R3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_CR_n_n ((a61, 0) :: L57) ((0, 1) :: (a1, 1) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (a61, 0) :: L57, (0, 1) :: (a1, 1) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                    encLeft_mod2 0 b49 (((a61 + 1), b56) :: L57), hb51_0,
                      encLeft_d0_s0 (((a61 + 1), b56) :: L57), encLeft_mod2 (a61 + 1) b56 L57,
                        hb58_0, encLeft_succ a61 0 L57, encLeft_run_s0 a61 L57,
                          encRight_d0_s1 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
                  iterate 7 step
                  finish
              · rcases a55 with _ | a62
                · refine
                    ⟨cfg_CR_n_n ((0, 0) :: L57) ((0, 1) :: (a1, 1) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (0, 0) :: L57, (0, 1) :: (a1, 1) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                    encLeft_mod2 0 b49 (((0), b56) :: L57), hb51_0,
                      encLeft_d0_s0 (((0), b56) :: L57), encLeft_mod2 0 b56 L57, hb58_1,
                        encLeft_d0_s1 L57, encLeft_d0_s0 L57, encRight_d0_s1 ((a1, 1) :: R3),
                          encRight_run_s1 a1 R3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_CR_n_n ((a62, 1) :: L57) ((0, 1) :: (a1, 1) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (a62, 1) :: L57, (0, 1) :: (a1, 1) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                    encLeft_mod2 0 b49 (((a62 + 1), b56) :: L57), hb51_0,
                      encLeft_d0_s0 (((a62 + 1), b56) :: L57), encLeft_mod2 (a62 + 1) b56 L57,
                        hb58_1, encLeft_succ a62 1 L57, encLeft_run_s1 a62 L57,
                          encRight_d0_s1 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
                  iterate 7 step
                  finish
          · rcases a54 with _ | a63
            · refine
                ⟨cfg_FL_1_n L50 ((0, 0) :: (a1, 1) :: R3), ?_, Or.inl
                  ⟨.FL_1_n, L50, (0, 0) :: (a1, 1) :: R3, rfl⟩⟩
              unfold cfg_CR_n_n cfg_FL_1_n
              rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                encLeft_mod2 ((0) + 1) b49 L50, hb51_0, encLeft_d1_s0 L50,
                  encRight_d0_s0 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
              iterate 3 step
              finish
            · rcases a63 with _ | a64
              · refine
                  ⟨cfg_AR_n_n (bumpHead (bumpHead L50)) ((0, 0) :: (a1, 1) :: R3), ?_, Or.inl
                    ⟨.AR_n_n, bumpHead (bumpHead L50), (0, 0) :: (a1, 1) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AR_n_n
                rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                  encLeft_mod2 (((0) + 1) + 1) b49 L50, hb51_0, encLeft_d2_s0 L50,
                    ← encLeft_cons_one (bumpHead L50), ← encLeft_cons_one L50,
                      encRight_d0_s0 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_1 ((a64, 0) :: L50) ((0, 0) :: (a1, 1) :: R3), ?_, Or.inl
                    ⟨.AL_n_1, (a64, 0) :: L50, (0, 0) :: (a1, 1) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AL_n_1
                rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                  encLeft_mod2 (((a64 + 1) + 1) + 1) b49 L50,
                    hb51_0, encLeft_succ (a64 + 1 + 1) 0 L50, encLeft_succ (a64 + 1) 0 L50,
                      encLeft_succ a64 0 L50, encLeft_run_s0 a64 L50,
                        encRight_d0_s0 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
                iterate 4 step
                finish
        · rcases a48 with _ | a65
          · refine
              ⟨cfg_AR_n_n (bumpHead (bumpHead (bumpHead L50))) ((a1, 1) :: R3), ?_, Or.inl
                ⟨.AR_n_n, bumpHead (bumpHead (bumpHead L50)), (a1, 1) :: R3, rfl⟩⟩
            unfold cfg_CR_n_n cfg_AR_n_n
            rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_mod2 0 b49 L50,
              hb51_1, encLeft_d0_s1 L50, ← encLeft_cons_one (bumpHead (bumpHead L50)),
                ← encLeft_cons_one (bumpHead L50), ← encLeft_cons_one L50]
            iterate 6 step
            finish
          · rcases a65 with _ | a66
            · refine
                ⟨⟨some D,
                  ⟨1, encLeft L50,
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (([0] : List (Fin
                      2)) ^ a1) +> ((1 : Fin 2) >> (1 : Fin 2) >> encRight R3)⟩⟩, ?_, Or.inr rfl⟩
              unfold cfg_CR_n_n
              rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                encLeft_mod2 ((0) + 1) b49 L50, hb51_1, encLeft_d1_s1 L50]
              iterate 4 step
              finish
            · rcases a66 with _ | a67
              · refine
                  ⟨cfg_AR_n_n ((1, 0) :: L50) ((0, 0) :: (a1, 1) :: R3), ?_, Or.inl
                    ⟨.AR_n_n, (1, 0) :: L50, (0, 0) :: (a1, 1) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AR_n_n
                rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                  encLeft_mod2 (((0) + 1) + 1) b49 L50, hb51_1, encLeft_d2_s1 L50,
                    encLeft_d1_s0 L50, encRight_d0_s0 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_1 ((a67, 1) :: L50) ((0, 0) :: (a1, 1) :: R3), ?_, Or.inl
                    ⟨.AL_n_1, (a67, 1) :: L50, (0, 0) :: (a1, 1) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AL_n_1
                rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3,
                  encLeft_mod2 (((a67 + 1) + 1) + 1) b49 L50,
                    hb51_1, encLeft_succ (a67 + 1 + 1) 1 L50, encLeft_succ (a67 + 1) 1 L50,
                      encLeft_succ a67 1 L50, encLeft_run_s1 a67 L50,
                        encRight_d0_s0 ((a1, 1) :: R3), encRight_run_s1 a1 R3]
                iterate 4 step
                finish
    · rcases L with _ | ⟨⟨a68, b69⟩, L70⟩
      · refine
          ⟨cfg_AR_n_n [] ((0, 0) :: (0, 0) :: (a1, 2) :: R3), ?_, Or.inl
            ⟨.AR_n_n, [], (0, 0) :: (0, 0) :: (a1, 2) :: R3, rfl⟩⟩
        unfold cfg_CR_n_n cfg_AR_n_n
        rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
          encRight_d0_s0 ((0, 0) :: (a1, 2) :: R3), encRight_d0_s0 ((a1, 2) :: R3),
            encRight_run_s2 a1 R3]
        iterate 4 step
        finish
      · rcases mod2_cases b69 with hb71_0 | hb71_1
        · rcases a68 with _ | a74
          · rcases L70 with _ | ⟨⟨a75, b76⟩, L77⟩
            · refine
                ⟨cfg_AR_n_n [] ((1, 1) :: (a1, 2) :: R3), ?_, Or.inl
                  ⟨.AR_n_n, [], (1, 1) :: (a1, 2) :: R3, rfl⟩⟩
              unfold cfg_CR_n_n cfg_AR_n_n
              rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3, encLeft_mod2 0 b69 [],
                hb71_0, encLeft_d0_s0 [], encRight_d1_s1 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
              iterate 4 step
              finish
            · rcases mod2_cases b76 with hb78_0 | hb78_1
              · rcases a75 with _ | a81
                · refine
                    ⟨cfg_CR_n_n (bumpHead L77) ((0, 1) :: (a1, 2) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, bumpHead L77, (0, 1) :: (a1, 2) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                    encLeft_mod2 0 b69 (((0), b76) :: L77), hb71_0,
                      encLeft_d0_s0 (((0), b76) :: L77), encLeft_mod2 0 b76 L77, hb78_0,
                        encLeft_d0_s0 L77, ← encLeft_cons_one L77, encRight_d0_s1 ((a1, 2) :: R3),
                          encRight_run_s2 a1 R3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_CR_n_n ((a81, 0) :: L77) ((0, 1) :: (a1, 2) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (a81, 0) :: L77, (0, 1) :: (a1, 2) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                    encLeft_mod2 0 b69 (((a81 + 1), b76) :: L77), hb71_0,
                      encLeft_d0_s0 (((a81 + 1), b76) :: L77), encLeft_mod2 (a81 + 1) b76 L77,
                        hb78_0, encLeft_succ a81 0 L77, encLeft_run_s0 a81 L77,
                          encRight_d0_s1 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
                  iterate 7 step
                  finish
              · rcases a75 with _ | a82
                · refine
                    ⟨cfg_CR_n_n ((0, 0) :: L77) ((0, 1) :: (a1, 2) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (0, 0) :: L77, (0, 1) :: (a1, 2) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                    encLeft_mod2 0 b69 (((0), b76) :: L77), hb71_0,
                      encLeft_d0_s0 (((0), b76) :: L77), encLeft_mod2 0 b76 L77, hb78_1,
                        encLeft_d0_s1 L77, encLeft_d0_s0 L77, encRight_d0_s1 ((a1, 2) :: R3),
                          encRight_run_s2 a1 R3]
                  iterate 5 step
                  finish
                · refine
                    ⟨cfg_CR_n_n ((a82, 1) :: L77) ((0, 1) :: (a1, 2) :: R3), ?_, Or.inl
                      ⟨.CR_n_n, (a82, 1) :: L77, (0, 1) :: (a1, 2) :: R3, rfl⟩⟩
                  unfold cfg_CR_n_n
                  rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                    encLeft_mod2 0 b69 (((a82 + 1), b76) :: L77), hb71_0,
                      encLeft_d0_s0 (((a82 + 1), b76) :: L77), encLeft_mod2 (a82 + 1) b76 L77,
                        hb78_1, encLeft_succ a82 1 L77, encLeft_run_s1 a82 L77,
                          encRight_d0_s1 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
                  iterate 7 step
                  finish
          · rcases a74 with _ | a83
            · refine
                ⟨cfg_FL_1_n L70 ((0, 0) :: (a1, 2) :: R3), ?_, Or.inl
                  ⟨.FL_1_n, L70, (0, 0) :: (a1, 2) :: R3, rfl⟩⟩
              unfold cfg_CR_n_n cfg_FL_1_n
              rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                encLeft_mod2 ((0) + 1) b69 L70, hb71_0, encLeft_d1_s0 L70,
                  encRight_d0_s0 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
              iterate 3 step
              finish
            · rcases a83 with _ | a84
              · refine
                  ⟨cfg_AR_n_n (bumpHead (bumpHead L70)) ((0, 0) :: (a1, 2) :: R3), ?_, Or.inl
                    ⟨.AR_n_n, bumpHead (bumpHead L70), (0, 0) :: (a1, 2) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AR_n_n
                rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                  encLeft_mod2 (((0) + 1) + 1) b69 L70, hb71_0, encLeft_d2_s0 L70,
                    ← encLeft_cons_one (bumpHead L70), ← encLeft_cons_one L70,
                      encRight_d0_s0 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_1 ((a84, 0) :: L70) ((0, 0) :: (a1, 2) :: R3), ?_, Or.inl
                    ⟨.AL_n_1, (a84, 0) :: L70, (0, 0) :: (a1, 2) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AL_n_1
                rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                  encLeft_mod2 (((a84 + 1) + 1) + 1) b69 L70,
                    hb71_0, encLeft_succ (a84 + 1 + 1) 0 L70, encLeft_succ (a84 + 1) 0 L70,
                      encLeft_succ a84 0 L70, encLeft_run_s0 a84 L70,
                        encRight_d0_s0 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
                iterate 4 step
                finish
        · rcases a68 with _ | a85
          · refine
              ⟨cfg_AR_n_n (bumpHead (bumpHead (bumpHead L70))) ((a1, 2) :: R3), ?_, Or.inl
                ⟨.AR_n_n, bumpHead (bumpHead (bumpHead L70)), (a1, 2) :: R3, rfl⟩⟩
            unfold cfg_CR_n_n cfg_AR_n_n
            rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3, encLeft_mod2 0 b69 L70,
              hb71_1, encLeft_d0_s1 L70, ← encLeft_cons_one (bumpHead (bumpHead L70)),
                ← encLeft_cons_one (bumpHead L70), ← encLeft_cons_one L70]
            iterate 6 step
            finish
          · rcases a85 with _ | a86
            · refine
                ⟨⟨some D,
                  ⟨1, encLeft L70,
                    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (([0] : List (Fin
                      2)) ^ a1) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R3)⟩⟩,
                        ?_, Or.inr rfl⟩
              unfold cfg_CR_n_n
              rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                encLeft_mod2 ((0) + 1) b69 L70, hb71_1, encLeft_d1_s1 L70]
              iterate 4 step
              finish
            · rcases a86 with _ | a87
              · refine
                  ⟨cfg_AR_n_n ((1, 0) :: L70) ((0, 0) :: (a1, 2) :: R3), ?_, Or.inl
                    ⟨.AR_n_n, (1, 0) :: L70, (0, 0) :: (a1, 2) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AR_n_n
                rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                  encLeft_mod2 (((0) + 1) + 1) b69 L70, hb71_1, encLeft_d2_s1 L70,
                    encLeft_d1_s0 L70, encRight_d0_s0 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
                iterate 6 step
                finish
              · refine
                  ⟨cfg_AL_n_1 ((a87, 1) :: L70) ((0, 0) :: (a1, 2) :: R3), ?_, Or.inl
                    ⟨.AL_n_1, (a87, 1) :: L70, (0, 0) :: (a1, 2) :: R3, rfl⟩⟩
                unfold cfg_CR_n_n cfg_AL_n_1
                rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3,
                  encLeft_mod2 (((a87 + 1) + 1) + 1) b69 L70,
                    hb71_1, encLeft_succ (a87 + 1 + 1) 1 L70, encLeft_succ (a87 + 1) 1 L70,
                      encLeft_succ a87 1 L70, encLeft_run_s1 a87 L70,
                        encRight_d0_s0 ((a1, 2) :: R3), encRight_run_s2 a1 R3]
                iterate 4 step
                finish

private theorem mode_FL_1_n_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_FL_1_n L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine
      ⟨cfg_AR_n_n [] ((0, 0) :: (0, 1) :: R), ?_, Or.inl ⟨.AR_n_n, [], (0, 0) :: (0, 1) :: R, rfl⟩⟩
    unfold cfg_FL_1_n cfg_AR_n_n
    rw [encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
    iterate 4 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · rcases L3 with _ | ⟨⟨a8, b9⟩, L10⟩
        · refine ⟨cfg_AR_n_n [] ((1, 2) :: R), ?_, Or.inl ⟨.AR_n_n, [], (1, 2) :: R, rfl⟩⟩
          unfold cfg_FL_1_n cfg_AR_n_n
          rw [encLeft_mod2 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_d1_s2 R]
          iterate 4 step
          finish
        · rcases mod2_cases b9 with hb11_0 | hb11_1
          · rcases a8 with _ | a14
            · refine
                ⟨cfg_CR_n_n (bumpHead L10) ((0, 2) :: R), ?_, Or.inl
                  ⟨.CR_n_n, bumpHead L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((0), b9) :: L10), hb4_0, encLeft_d0_s0 (((0), b9) :: L10),
                encLeft_mod2 0 b9 L10, hb11_0, encLeft_d0_s0 L10, ← encLeft_cons_one L10,
                  encRight_d0_s2 R]
              iterate 5 step
              finish
            · refine
                ⟨cfg_CR_n_n ((a14, 0) :: L10) ((0, 2) :: R), ?_, Or.inl
                  ⟨.CR_n_n, (a14, 0) :: L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((a14 + 1), b9) :: L10),
                hb4_0, encLeft_d0_s0 (((a14 + 1), b9) :: L10), encLeft_mod2 (a14 + 1) b9 L10,
                  hb11_0, encLeft_succ a14 0 L10, encLeft_run_s0 a14 L10, encRight_d0_s2 R]
              iterate 7 step
              finish
          · rcases a8 with _ | a15
            · refine
                ⟨cfg_CR_n_n ((0, 0) :: L10) ((0, 2) :: R), ?_, Or.inl
                  ⟨.CR_n_n, (0, 0) :: L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((0), b9) :: L10), hb4_0, encLeft_d0_s0 (((0), b9) :: L10),
                encLeft_mod2 0 b9 L10, hb11_1, encLeft_d0_s1 L10, encLeft_d0_s0 L10,
                  encRight_d0_s2 R]
              iterate 5 step
              finish
            · refine
                ⟨cfg_CR_n_n ((a15, 1) :: L10) ((0, 2) :: R), ?_, Or.inl
                  ⟨.CR_n_n, (a15, 1) :: L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((a15 + 1), b9) :: L10),
                hb4_0, encLeft_d0_s0 (((a15 + 1), b9) :: L10), encLeft_mod2 (a15 + 1) b9 L10,
                  hb11_1, encLeft_succ a15 1 L10, encLeft_run_s1 a15 L10, encRight_d0_s2 R]
              iterate 7 step
              finish
      · rcases a7 with _ | a16
        · refine ⟨cfg_FL_1_n L3 ((0, 1) :: R), ?_, Or.inl ⟨.FL_1_n, L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_FL_1_n
          rw [encLeft_mod2 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, encRight_d0_s1 R]
          iterate 3 step
          finish
        · rcases a16 with _ | a17
          · refine
              ⟨cfg_AR_n_n (bumpHead (bumpHead L3)) ((0, 1) :: R), ?_, Or.inl
                ⟨.AR_n_n, bumpHead (bumpHead L3), (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AR_n_n
            rw [encLeft_mod2 (((0) + 1) + 1) b2 L3, hb4_0, encLeft_d2_s0 L3,
              ← encLeft_cons_one (bumpHead L3), ← encLeft_cons_one L3, encRight_d0_s1 R]
            iterate 6 step
            finish
          · refine
              ⟨cfg_AL_n_1 ((a17, 0) :: L3) ((0, 1) :: R), ?_, Or.inl
                ⟨.AL_n_1, (a17, 0) :: L3, (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AL_n_1
            rw [encLeft_mod2 (((a17 + 1) + 1) + 1) b2 L3, hb4_0, encLeft_succ (a17 + 1 + 1) 0 L3,
              encLeft_succ (a17 + 1) 0 L3, encLeft_succ a17 0 L3, encLeft_run_s0 a17 L3,
                encRight_d0_s1 R]
            iterate 4 step
            finish
    · rcases a1 with _ | a18
      · rcases R with _ | ⟨⟨a19, b20⟩, R21⟩
        · refine
            ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) [], ?_, Or.inl
              ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), [], rfl⟩⟩
          unfold cfg_FL_1_n cfg_CR_n_n
          rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
            ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
              ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                ← encLeft_cons_one L3]
          iterate 7 step
          finish
        · rcases mod3_cases b20 with hb22_0 | hb22_1 | hb22_2
          · refine
              ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) ((a19, 0) :: R21),
                ?_, Or.inl
                  ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), (a19, 0) :: R21, rfl⟩⟩
            unfold cfg_FL_1_n cfg_CR_n_n
            rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod3 a19 b20 R21, hb22_0,
              encRight_run_s0 a19 R21, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
                ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                  ← encLeft_cons_one L3]
            iterate 7 step
            finish
          · refine
              ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) ((a19, 1) :: R21),
                ?_, Or.inl
                  ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), (a19, 1) :: R21, rfl⟩⟩
            unfold cfg_FL_1_n cfg_CR_n_n
            rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod3 a19 b20 R21, hb22_1,
              encRight_run_s1 a19 R21, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
                ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                  ← encLeft_cons_one L3]
            iterate 7 step
            finish
          · refine
              ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) ((a19, 2) :: R21),
                ?_, Or.inl
                  ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), (a19, 2) :: R21, rfl⟩⟩
            unfold cfg_FL_1_n cfg_CR_n_n
            rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod3 a19 b20 R21, hb22_2,
              encRight_run_s2 a19 R21, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
                ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                  ← encLeft_cons_one L3]
            iterate 7 step
            finish
      · rcases a18 with _ | a26
        · refine
            ⟨⟨some D,
              ⟨1, encLeft L3,
                (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R⟩⟩, ?_,
                  Or.inr rfl⟩
          unfold cfg_FL_1_n
          rw [encLeft_mod2 ((0) + 1) b2 L3, hb4_1, encLeft_d1_s1 L3]
          iterate 4 step
          finish
        · rcases a26 with _ | a27
          · refine
              ⟨cfg_AR_n_n ((1, 0) :: L3) ((0, 1) :: R), ?_, Or.inl
                ⟨.AR_n_n, (1, 0) :: L3, (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AR_n_n
            rw [encLeft_mod2 (((0) + 1) + 1) b2 L3, hb4_1, encLeft_d2_s1 L3, encLeft_d1_s0 L3,
              encRight_d0_s1 R]
            iterate 6 step
            finish
          · refine
              ⟨cfg_AL_n_1 ((a27, 1) :: L3) ((0, 1) :: R), ?_, Or.inl
                ⟨.AL_n_1, (a27, 1) :: L3, (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AL_n_1
            rw [encLeft_mod2 (((a27 + 1) + 1) + 1) b2 L3, hb4_1, encLeft_succ (a27 + 1 + 1) 1 L3,
              encLeft_succ (a27 + 1) 1 L3, encLeft_succ a27 1 L3, encLeft_run_s1 a27 L3,
                encRight_d0_s1 R]
            iterate 4 step
            finish

private theorem mode_AL_n_1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL_n_1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_BR_1_1 [] R, ?_, Or.inl ⟨.BR_1_1, [], R, rfl⟩⟩
    unfold cfg_AL_n_1 cfg_BR_1_1
    iterate 1 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · refine ⟨cfg_BR_11_1 L3 R, ?_, Or.inl ⟨.BR_11_1, L3, R, rfl⟩⟩
        unfold cfg_AL_n_1 cfg_BR_11_1
        rw [encLeft_mod2 0 b2 L3, hb4_0, encLeft_d0_s0 L3]
        iterate 1 step
        finish
      · refine ⟨cfg_BR_1_1 ((a7, 0) :: L3) R, ?_, Or.inl ⟨.BR_1_1, (a7, 0) :: L3, R, rfl⟩⟩
        unfold cfg_AL_n_1 cfg_BR_1_1
        rw [encLeft_mod2 (a7 + 1) b2 L3, hb4_0, encLeft_succ a7 0 L3, encLeft_run_s0 a7 L3]
        iterate 1 step
        finish
    · rcases a1 with _ | a8
      · rcases mode_BR_111_1_closed L3 R with ⟨cfg', hstep, hmem⟩
        refine ⟨cfg', stepStar_stepPlus_stepPlus ?_ hstep, hmem⟩
        unfold cfg_AL_n_1 cfg_BR_111_1
        rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3]
        iterate 1 step
        finish
      · refine ⟨cfg_BR_1_1 ((a8, 1) :: L3) R, ?_, Or.inl ⟨.BR_1_1, (a8, 1) :: L3, R, rfl⟩⟩
        unfold cfg_AL_n_1 cfg_BR_1_1
        rw [encLeft_mod2 (a8 + 1) b2 L3, hb4_1, encLeft_succ a8 1 L3, encLeft_run_s1 a8 L3]
        iterate 1 step
        finish

private theorem mode_BR_1_1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_1_1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_AR_n_n ((0, 0) :: L) [], ?_, Or.inl ⟨.AR_n_n, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_BR_1_1 cfg_AR_n_n
    rw [encLeft_d0_s0 L]
    iterate 1 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · refine
        ⟨cfg_AR_n_n ((0, 0) :: L) ((a1, 0) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 0) :: L, (a1, 0) :: R3, rfl⟩⟩
      unfold cfg_BR_1_1 cfg_AR_n_n
      rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_d0_s0 L]
      iterate 1 step
      finish
    · refine
        ⟨cfg_AR_n_n ((0, 0) :: L) ((a1, 1) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 0) :: L, (a1, 1) :: R3, rfl⟩⟩
      unfold cfg_BR_1_1 cfg_AR_n_n
      rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_d0_s0 L]
      iterate 1 step
      finish
    · refine
        ⟨cfg_AR_n_n ((0, 0) :: L) ((a1, 2) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 0) :: L, (a1, 2) :: R3, rfl⟩⟩
      unfold cfg_BR_1_1 cfg_AR_n_n
      rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3, encLeft_d0_s0 L]
      iterate 1 step
      finish

private theorem mode_BR_11_1_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_11_1 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨a1, b2⟩, R3⟩
  · refine ⟨cfg_AR_n_n ((0, 1) :: L) [], ?_, Or.inl ⟨.AR_n_n, (0, 1) :: L, [], rfl⟩⟩
    unfold cfg_BR_11_1 cfg_AR_n_n
    rw [encLeft_d0_s1 L]
    iterate 1 step
    finish
  · rcases mod3_cases b2 with hb4_0 | hb4_1 | hb4_2
    · refine
        ⟨cfg_AR_n_n ((0, 1) :: L) ((a1, 0) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 1) :: L, (a1, 0) :: R3, rfl⟩⟩
      unfold cfg_BR_11_1 cfg_AR_n_n
      rw [encRight_mod3 a1 b2 R3, hb4_0, encRight_run_s0 a1 R3, encLeft_d0_s1 L]
      iterate 1 step
      finish
    · refine
        ⟨cfg_AR_n_n ((0, 1) :: L) ((a1, 1) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 1) :: L, (a1, 1) :: R3, rfl⟩⟩
      unfold cfg_BR_11_1 cfg_AR_n_n
      rw [encRight_mod3 a1 b2 R3, hb4_1, encRight_run_s1 a1 R3, encLeft_d0_s1 L]
      iterate 1 step
      finish
    · refine
        ⟨cfg_AR_n_n ((0, 1) :: L) ((a1, 2) :: R3), ?_, Or.inl
          ⟨.AR_n_n, (0, 1) :: L, (a1, 2) :: R3, rfl⟩⟩
      unfold cfg_BR_11_1 cfg_AR_n_n
      rw [encRight_mod3 a1 b2 R3, hb4_2, encRight_run_s2 a1 R3, encLeft_d0_s1 L]
      iterate 1 step
      finish

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | AR_n_n => exact mode_AR_n_n_closed L R
  | CR_n_n => exact mode_CR_n_n_closed L R
  | FL_1_n => exact mode_FL_1_n_closed L R
  | AL_n_1 => exact mode_AL_n_1_closed L R
  | BR_1_1 => exact mode_BR_1_1_closed L R
  | BR_11_1 => exact mode_BR_11_1_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AL_n_1, [(1, 0)], [(0, 2), (0, 0)], ?_, by decide, ⟨(1, 0), by decide, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_AL_n_1
  rw [encLeft_succ 0 0 [], encLeft_d0_s0 [], encLeft_nil, encRight_d0_s2 [(0, 0)],
    encRight_d0_s0 [], encRight_nil]
  execute 30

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
  refine Or.inr ⟨.AR_n_n, .AR_n_n, (0, 0), id, fun L => (0, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_AR_n_n
  rw [encRight_d0_s0 (z :: R), encLeft_d0_s0 L]
  execute 2

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 0 := by
  rw [encLeft_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_run_s0] at h
      rcases a with _ | a'
      · rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
        · have h2 := congrArg (fun s => s.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encLeft_head a' b' L''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem audit_encRight_head (a b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((a, b) :: R)).head = 0 := by
  rw [encRight_cons, show 1 * a + 1 = (1 * a + 0) + 1 by omega, pow_succ_list, cons_append_list]
  simp only [listblank_append_cons, Turing.ListBlank.head_cons]

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 0 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.tail.head) h
    simp at h1
  · rw [encRight_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encRight_run_s0] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.head) h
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
        · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction
    · rw [hb2, encRight_run_s2] at h
      rcases a with _ | a'
      · rcases R' with _ | ⟨⟨a', b'⟩, R''⟩
        · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          simp at h2
        · have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
          normalize_at h1
          rw [audit_encRight_head a' b' R''] at h1; contradiction
      · have h1 := congrArg (fun s => s.tail.head) h
        normalize_at h1
        contradiction

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | AR_n_n => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | CR_n_n => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | FL_1_n => exact ⟨F, .id [1], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL_n_1 => exact ⟨A, .id [], .id [1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR_1_1 => exact ⟨B, .id [1], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | BR_11_1 =>
    exact ⟨B, .id [1, 1], .id [1], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(1 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(0 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(0 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(1 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 2, 1, 1, 1, 3, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.AR_n_n, .CR_n_n, .FL_1_n, .AL_n_1, .BR_1_1, .BR_11_1], by decide, fun m => by
    cases m <;> decide⟩

-- ============================================================================
-- Multi-Step Contractions, Return-Mode Non-Halting Closures & ValidStack420
-- ============================================================================

private def push00_420 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (0, 0) :: push00_420 k L

private def push01_420 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => (0, 1) :: push01_420 k R

private def push10_420 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (1, 0) :: push10_420 k L

private def pushTok1_420 : ℕ → List BRTok → List BRTok
  | 0, T => T
  | k + 1, T => .t1 :: pushTok1_420 k T

private theorem push00_420_succ_right (k : ℕ) (L : List (ℕ × ℕ)) :
    push00_420 k ((0, 0) :: L) = (0, 0) :: push00_420 k L := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push00_420, ih]

private theorem push01_420_succ_right (k : ℕ) (R : List (ℕ × ℕ)) :
    push01_420 k ((0, 1) :: R) = (0, 1) :: push01_420 k R := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push01_420, ih]

private theorem step_AR_empty (L : List (ℕ × ℕ)) :
    (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_CR_n_n (bumpHead L) [] := by
  unfold cfg_AR_n_n cfg_CR_n_n
  rw [← encLeft_cons_one L]
  iterate 3 step
  finish

private theorem step_AR_zero_s0 (L : List (ℕ × ℕ)) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 0) :
    (cfg_AR_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg_BR_1_1 L R := by
  unfold cfg_AR_n_n cfg_BR_1_1
  rw [encRight_mod3 0 b R, hb, encRight_d0_s0 R]
  iterate 1 step
  finish

private theorem step_BR_1_1_empty (L : List (ℕ × ℕ)) :
    (cfg_BR_1_1 L []) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) [] := by
  unfold cfg_BR_1_1 cfg_AR_n_n
  rw [encLeft_d0_s0 L]
  iterate 1 step
  finish

private theorem step_BR_1_1_cons (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_BR_1_1 L ((a, b) :: R)) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) ((a, b % 3) :: R) := by
  rcases mod3_cases b with hb0 | hb1 | hb2
  · rw [hb0]
    unfold cfg_BR_1_1 cfg_AR_n_n
    rw [encRight_mod3 a b R, hb0, encRight_run_s0 a R, encLeft_d0_s0 L]
    iterate 1 step
    finish
  · rw [hb1]
    unfold cfg_BR_1_1 cfg_AR_n_n
    rw [encRight_mod3 a b R, hb1, encRight_run_s1 a R, encLeft_d0_s0 L]
    iterate 1 step
    finish
  · rw [hb2]
    unfold cfg_BR_1_1 cfg_AR_n_n
    rw [encRight_mod3 a b R, hb2, encRight_run_s2 a R, encLeft_d0_s0 L]
    iterate 1 step
    finish

private theorem step_BR_11_1_empty (L : List (ℕ × ℕ)) :
    (cfg_BR_11_1 L []) [target_tm]⊢⁺ cfg_AR_n_n ((0, 1) :: L) [] := by
  unfold cfg_BR_11_1 cfg_AR_n_n
  rw [encLeft_d0_s1 L]
  iterate 1 step
  finish

private theorem step_BR_11_1_cons (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_BR_11_1 L ((a, b) :: R)) [target_tm]⊢⁺ cfg_AR_n_n ((0, 1) :: L) ((a, b % 3) :: R) := by
  rcases mod3_cases b with hb0 | hb1 | hb2
  · rw [hb0]
    unfold cfg_BR_11_1 cfg_AR_n_n
    rw [encRight_mod3 a b R, hb0, encRight_run_s0 a R, encLeft_d0_s1 L]
    iterate 1 step
    finish
  · rw [hb1]
    unfold cfg_BR_11_1 cfg_AR_n_n
    rw [encRight_mod3 a b R, hb1, encRight_run_s1 a R, encLeft_d0_s1 L]
    iterate 1 step
    finish
  · rw [hb2]
    unfold cfg_BR_11_1 cfg_AR_n_n
    rw [encRight_mod3 a b R, hb2, encRight_run_s2 a R, encLeft_d0_s1 L]
    iterate 1 step
    finish

private theorem drain_AR_zero_s0 (k : ℕ) : ∀ (L : List (ℕ × ℕ)),
    (cfg_AR_n_n L (push00_420 (k + 1) [])) [target_tm]⊢⁺
    cfg_AR_n_n (push00_420 (k + 1) L) [] := by
  induction k with
  | zero =>
    intro L
    simp only [push00_420]
    exact stepPlus_trans (step_AR_zero_s0 L 0 [] rfl) (step_BR_1_1_empty L)
  | succ k ih =>
    intro L
    have h1 : push00_420 (k + 1 + 1) [] = (0, 0) :: (0, 0) :: push00_420 k [] := rfl
    rw [h1]
    have hstep1 := step_AR_zero_s0 L 0 ((0, 0) :: push00_420 k []) rfl
    have hstep2 := step_BR_1_1_cons L 0 0 (push00_420 k [])
    simp only [Nat.zero_mod] at hstep2
    have hstep3 := ih ((0, 0) :: L)
    rw [push00_420_succ_right (k + 1) L] at hstep3
    exact stepPlus_trans (stepPlus_trans hstep1 hstep2) hstep3

private theorem step_FL1_one_s0 (L R : List (ℕ × ℕ)) :
    (cfg_FL_1_n ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_FL_1_n L ((0, 1) :: R) := by
  unfold cfg_FL_1_n
  rw [encLeft_d1_s0 L, encRight_d0_s1 R]
  iterate 3 step
  finish

private theorem drain_FL1_ones (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_FL_1_n (push10_420 (k + 1) L) R) [target_tm]⊢⁺
    cfg_FL_1_n L (push01_420 (k + 1) R) := by
  induction k with
  | zero =>
    intro L R
    simp only [push10_420, push01_420]
    exact step_FL1_one_s0 L R
  | succ k ih =>
    intro L R
    simp only [push10_420]
    have h1 := step_FL1_one_s0 (push10_420 (k + 1) L) R
    have h2 := ih L ((0, 1) :: R)
    rw [push01_420_succ_right (k + 1) R] at h2
    exact stepPlus_trans h1 h2

private theorem step_br_B_t1 (T : List BRTok) (L R : List (ℕ × ℕ)) :
    (cfg_br_B (.t1 :: T) L R) [target_tm]⊢⁺ cfg_br_B T L ((0, 1) :: R) := by
  unfold cfg_br_B
  rw [encBRToks_t1, encRight_d0_s1 R]
  iterate 5 step
  finish

private theorem drain_br_B_t1 (k : ℕ) : ∀ (T : List BRTok) (L R : List (ℕ × ℕ)),
    (cfg_br_B (pushTok1_420 (k + 1) T) L R) [target_tm]⊢⁺
    cfg_br_B T L (push01_420 (k + 1) R) := by
  induction k with
  | zero =>
    intro T L R
    simp only [pushTok1_420, push01_420]
    exact step_br_B_t1 T L R
  | succ k ih =>
    intro T L R
    simp only [pushTok1_420]
    have h1 := step_br_B_t1 (pushTok1_420 (k + 1) T) L R
    have h2 := ih T L ((0, 1) :: R)
    rw [push01_420_succ_right (k + 1) R] at h2
    exact stepPlus_trans h1 h2

private theorem mode_BR_1_1_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_1_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · exact ⟨cfg_AR_n_n ((0, 0) :: L) [], step_BR_1_1_empty L, ⟨.AR_n_n, (0, 0) :: L, [], rfl⟩⟩
  · exact ⟨cfg_AR_n_n ((0, 0) :: L) ((a, b % 3) :: R'), step_BR_1_1_cons L a b R',
      ⟨.AR_n_n, (0, 0) :: L, (a, b % 3) :: R', rfl⟩⟩

private theorem mode_BR_11_1_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR_11_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · exact ⟨cfg_AR_n_n ((0, 1) :: L) [], step_BR_11_1_empty L, ⟨.AR_n_n, (0, 1) :: L, [], rfl⟩⟩
  · exact ⟨cfg_AR_n_n ((0, 1) :: L) ((a, b % 3) :: R'), step_BR_11_1_cons L a b R',
      ⟨.AR_n_n, (0, 1) :: L, (a, b % 3) :: R', rfl⟩⟩

private theorem step_AR_succ (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_AR_n_n L ((a + 1, b) :: R)) [target_tm]⊢⁺
    cfg_CR_n_n (bumpHead L) ((a, b % 3) :: R) := by
  rcases mod3_cases b with hb0 | hb1 | hb2
  · rw [hb0]
    unfold cfg_AR_n_n cfg_CR_n_n
    rw [encRight_mod3 (a + 1) b R, hb0, encRight_succ a 0 R, encRight_run_s0 a R,
      ← encLeft_cons_one L]
    iterate 3 step
    finish
  · rw [hb1]
    unfold cfg_AR_n_n cfg_CR_n_n
    rw [encRight_mod3 (a + 1) b R, hb1, encRight_succ a 1 R, encRight_run_s1 a R,
      ← encLeft_cons_one L]
    iterate 3 step
    finish
  · rw [hb2]
    unfold cfg_AR_n_n cfg_CR_n_n
    rw [encRight_mod3 (a + 1) b R, hb2, encRight_succ a 2 R, encRight_run_s2 a R,
      ← encLeft_cons_one L]
    iterate 3 step
    finish

private def normHead3_420 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: R => (a, b % 3) :: R

private theorem step_AR_zero_s1 (L : List (ℕ × ℕ)) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 1) :
    (cfg_AR_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg_CR_n_n ((1, 0) :: L) (normHead3_420 R) := by
  rcases R with _ | ⟨⟨a10, b11⟩, R12⟩
  · simp only [normHead3_420]
    unfold cfg_AR_n_n cfg_CR_n_n
    rw [encRight_mod3 0 b [], hb, encRight_d0_s1 [], encLeft_d1_s0 L]
    iterate 3 step
    finish
  · rcases mod3_cases b11 with hb0 | hb1 | hb2
    · simp only [normHead3_420, hb0]
      unfold cfg_AR_n_n cfg_CR_n_n
      rw [encRight_mod3 0 b ((a10, b11) :: R12), hb, encRight_d0_s1 ((a10, b11) :: R12),
          encRight_mod3 a10 b11 R12, hb0, encRight_run_s0 a10 R12, encLeft_d1_s0 L]
      iterate 3 step
      finish
    · simp only [normHead3_420, hb1]
      unfold cfg_AR_n_n cfg_CR_n_n
      rw [encRight_mod3 0 b ((a10, b11) :: R12), hb, encRight_d0_s1 ((a10, b11) :: R12),
          encRight_mod3 a10 b11 R12, hb1, encRight_run_s1 a10 R12, encLeft_d1_s0 L]
      iterate 3 step
      finish
    · simp only [normHead3_420, hb2]
      unfold cfg_AR_n_n cfg_CR_n_n
      rw [encRight_mod3 0 b ((a10, b11) :: R12), hb, encRight_d0_s1 ((a10, b11) :: R12),
          encRight_mod3 a10 b11 R12, hb2, encRight_run_s2 a10 R12, encLeft_d1_s0 L]
      iterate 3 step
      finish

private theorem step_AR_zero_s2 (L : List (ℕ × ℕ)) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 2) :
    (cfg_AR_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg_AR_n_n ((2, 0) :: L) (normHead3_420 R) := by
  rcases R with _ | ⟨⟨a18, b19⟩, R20⟩
  · simp only [normHead3_420]
    unfold cfg_AR_n_n
    rw [encRight_mod3 0 b [], hb, encRight_d0_s2 [], encLeft_d2_s0 L]
    iterate 4 step
    finish
  · rcases mod3_cases b19 with hb0 | hb1 | hb2
    · simp only [normHead3_420, hb0]
      unfold cfg_AR_n_n
      rw [encRight_mod3 0 b ((a18, b19) :: R20), hb, encRight_d0_s2 ((a18, b19) :: R20),
          encRight_mod3 a18 b19 R20, hb0, encRight_run_s0 a18 R20, encLeft_d2_s0 L]
      iterate 4 step
      finish
    · simp only [normHead3_420, hb1]
      unfold cfg_AR_n_n
      rw [encRight_mod3 0 b ((a18, b19) :: R20), hb, encRight_d0_s2 ((a18, b19) :: R20),
          encRight_mod3 a18 b19 R20, hb1, encRight_run_s1 a18 R20, encLeft_d2_s0 L]
      iterate 4 step
      finish
    · simp only [normHead3_420, hb2]
      unfold cfg_AR_n_n
      rw [encRight_mod3 0 b ((a18, b19) :: R20), hb, encRight_d0_s2 ((a18, b19) :: R20),
          encRight_mod3 a18 b19 R20, hb2, encRight_run_s2 a18 R20, encLeft_d2_s0 L]
      iterate 4 step
      finish

private theorem mode_AR_n_n_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | a, b⟩, R3⟩
  · exact ⟨cfg_CR_n_n (bumpHead L) [], step_AR_empty L, ⟨.CR_n_n, bumpHead L, [], rfl⟩⟩
  · rcases mod3_cases b with hb0 | hb1 | hb2
    · exact ⟨cfg_BR_1_1 L R3, step_AR_zero_s0 L b R3 hb0, ⟨.BR_1_1, L, R3, rfl⟩⟩
    · exact ⟨cfg_CR_n_n ((1, 0) :: L) (normHead3_420 R3), step_AR_zero_s1 L b R3 hb1,
        ⟨.CR_n_n, (1, 0) :: L, normHead3_420 R3, rfl⟩⟩
    · exact ⟨cfg_AR_n_n ((2, 0) :: L) (normHead3_420 R3), step_AR_zero_s2 L b R3 hb2,
        ⟨.AR_n_n, (2, 0) :: L, normHead3_420 R3, rfl⟩⟩
  · exact ⟨cfg_CR_n_n (bumpHead L) ((a, b % 3) :: R3), step_AR_succ L a b R3,
      ⟨.CR_n_n, bumpHead L, (a, b % 3) :: R3, rfl⟩⟩

private def SafeAL1_420 : List (ℕ × ℕ) → Prop
  | [] => True
  | (a, b) :: _ => b % 2 = 0 ∨ a ≥ 1

private theorem mode_AL_n_1_safe_nonhalting (L R : List (ℕ × ℕ)) (hL : SafeAL1_420 L) :
    ∃ cfg', ((cfg_AL_n_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L3⟩
  · refine ⟨cfg_BR_1_1 [] R, ?_, ⟨.BR_1_1, [], R, rfl⟩⟩
    unfold cfg_AL_n_1 cfg_BR_1_1
    iterate 1 step
    finish
  · rcases hL with hb0 | ha
    · refine ⟨cfg_BR_11_1 L3 R, ?_, ⟨.BR_11_1, L3, R, rfl⟩⟩
      unfold cfg_AL_n_1 cfg_BR_11_1
      rw [encLeft_mod2 0 b L3, hb0, encLeft_d0_s0 L3]
      iterate 1 step
      finish
    · omega
  · rcases mod2_cases b with hb0 | hb1
    · refine ⟨cfg_BR_1_1 ((a, 0) :: L3) R, ?_, ⟨.BR_1_1, (a, 0) :: L3, R, rfl⟩⟩
      unfold cfg_AL_n_1 cfg_BR_1_1
      rw [encLeft_mod2 (a + 1) b L3, hb0, encLeft_succ a 0 L3, encLeft_run_s0 a L3]
      iterate 1 step
      finish
    · refine ⟨cfg_BR_1_1 ((a, 1) :: L3) R, ?_, ⟨.BR_1_1, (a, 1) :: L3, R, rfl⟩⟩
      unfold cfg_AL_n_1 cfg_BR_1_1
      rw [encLeft_mod2 (a + 1) b L3, hb1, encLeft_succ a 1 L3, encLeft_run_s1 a L3]
      iterate 1 step
      finish

private def AllSep2_420 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 < 2

private def AllSep3_420 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 3

private def normL420 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 2))

private def normR420 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 3))

private theorem encLeft_normL420 (L : List (ℕ × ℕ)) : encLeft (normL420 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 2) :: normL420 L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normR420 (R : List (ℕ × ℕ)) : encRight (normR420 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨a, b⟩
    change encRight ((a, b % 3) :: normR420 R') = encRight ((a, b) :: R')
    simp only [encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_norm420 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normL420 L) (normR420 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_AR_n_n, cfg_CR_n_n, cfg_FL_1_n,
    cfg_AL_n_1, cfg_BR_1_1, cfg_BR_11_1, encLeft_normL420, encRight_normR420]

private theorem allSep2_normL420 (L : List (ℕ × ℕ)) : AllSep2_420 (normL420 L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep3_normR420 (R : List (ℕ × ℕ)) : AllSep3_420 (normR420 R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep2_bumpHead {L : List (ℕ × ℕ)} (h : AllSep2_420 L) :
    AllSep2_420 (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact h
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (a, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private theorem allSep3_bumpHead {R : List (ℕ × ℕ)} (h : AllSep3_420 R) :
    AllSep3_420 (bumpHead R) := by
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · exact h
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (a, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private def ValidStack420 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ AllSep2_420 L ∧ AllSep3_420 R

private theorem validStack420_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack420 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack420 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack420 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normL420 L, normR420 R, (evalStackCfg_norm420 m L R).symm,
    allSep2_normL420 L, allSep3_normR420 R⟩

private theorem init_reaches_validStack420 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack420 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack420 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack420_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack420 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack420 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hmem | hhalt⟩ := stack_system_closed cfg (validStack420_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack420 cfg' hmem)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

private def SafeFL1_420 : List (ℕ × ℕ) → Prop
  | [] => True
  | (a, b) :: _ => b % 2 = 0 ∨ a ≠ 1

private theorem mode_FL_1_n_safe_nonhalting (L R : List (ℕ × ℕ)) (hL : SafeFL1_420 L) :
    ∃ cfg', ((cfg_FL_1_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a1, b2⟩, L3⟩
  · refine ⟨cfg_AR_n_n [] ((0, 0) :: (0, 1) :: R), ?_, ⟨.AR_n_n, [], (0, 0) :: (0, 1) :: R, rfl⟩⟩
    unfold cfg_FL_1_n cfg_AR_n_n
    rw [encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
    iterate 4 step
    finish
  · rcases mod2_cases b2 with hb4_0 | hb4_1
    · rcases a1 with _ | a7
      · rcases L3 with _ | ⟨⟨a8, b9⟩, L10⟩
        · refine ⟨cfg_AR_n_n [] ((1, 2) :: R), ?_, ⟨.AR_n_n, [], (1, 2) :: R, rfl⟩⟩
          unfold cfg_FL_1_n cfg_AR_n_n
          rw [encLeft_mod2 0 b2 [], hb4_0, encLeft_d0_s0 [], encRight_d1_s2 R]
          iterate 4 step
          finish
        · rcases mod2_cases b9 with hb11_0 | hb11_1
          · rcases a8 with _ | a14
            · refine
                ⟨cfg_CR_n_n (bumpHead L10) ((0, 2) :: R), ?_,
                  ⟨.CR_n_n, bumpHead L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((0), b9) :: L10), hb4_0, encLeft_d0_s0 (((0), b9) :: L10),
                encLeft_mod2 0 b9 L10, hb11_0, encLeft_d0_s0 L10, ← encLeft_cons_one L10,
                  encRight_d0_s2 R]
              iterate 5 step
              finish
            · refine
                ⟨cfg_CR_n_n ((a14, 0) :: L10) ((0, 2) :: R), ?_,
                  ⟨.CR_n_n, (a14, 0) :: L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((a14 + 1), b9) :: L10),
                hb4_0, encLeft_d0_s0 (((a14 + 1), b9) :: L10), encLeft_mod2 (a14 + 1) b9 L10,
                  hb11_0, encLeft_succ a14 0 L10, encLeft_run_s0 a14 L10, encRight_d0_s2 R]
              iterate 7 step
              finish
          · rcases a8 with _ | a15
            · refine
                ⟨cfg_CR_n_n ((0, 0) :: L10) ((0, 2) :: R), ?_,
                  ⟨.CR_n_n, (0, 0) :: L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((0), b9) :: L10), hb4_0, encLeft_d0_s0 (((0), b9) :: L10),
                encLeft_mod2 0 b9 L10, hb11_1, encLeft_d0_s1 L10, encLeft_d0_s0 L10,
                  encRight_d0_s2 R]
              iterate 5 step
              finish
            · refine
                ⟨cfg_CR_n_n ((a15, 1) :: L10) ((0, 2) :: R), ?_,
                  ⟨.CR_n_n, (a15, 1) :: L10, (0, 2) :: R, rfl⟩⟩
              unfold cfg_FL_1_n cfg_CR_n_n
              rw [encLeft_mod2 0 b2 (((a15 + 1), b9) :: L10),
                hb4_0, encLeft_d0_s0 (((a15 + 1), b9) :: L10), encLeft_mod2 (a15 + 1) b9 L10,
                  hb11_1, encLeft_succ a15 1 L10, encLeft_run_s1 a15 L10, encRight_d0_s2 R]
              iterate 7 step
              finish
      · rcases a7 with _ | a16
        · refine ⟨cfg_FL_1_n L3 ((0, 1) :: R), ?_, ⟨.FL_1_n, L3, (0, 1) :: R, rfl⟩⟩
          unfold cfg_FL_1_n
          rw [encLeft_mod2 ((0) + 1) b2 L3, hb4_0, encLeft_d1_s0 L3, encRight_d0_s1 R]
          iterate 3 step
          finish
        · rcases a16 with _ | a17
          · refine
              ⟨cfg_AR_n_n (bumpHead (bumpHead L3)) ((0, 1) :: R), ?_,
                ⟨.AR_n_n, bumpHead (bumpHead L3), (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AR_n_n
            rw [encLeft_mod2 (((0) + 1) + 1) b2 L3, hb4_0, encLeft_d2_s0 L3,
              ← encLeft_cons_one (bumpHead L3), ← encLeft_cons_one L3, encRight_d0_s1 R]
            iterate 6 step
            finish
          · refine
              ⟨cfg_AL_n_1 ((a17, 0) :: L3) ((0, 1) :: R), ?_,
                ⟨.AL_n_1, (a17, 0) :: L3, (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AL_n_1
            rw [encLeft_mod2 (((a17 + 1) + 1) + 1) b2 L3, hb4_0, encLeft_succ (a17 + 1 + 1) 0 L3,
              encLeft_succ (a17 + 1) 0 L3, encLeft_succ a17 0 L3, encLeft_run_s0 a17 L3,
                encRight_d0_s1 R]
            iterate 4 step
            finish
    · rcases a1 with _ | a18
      · rcases R with _ | ⟨⟨a19, b20⟩, R21⟩
        · refine
            ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) [], ?_,
              ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), [], rfl⟩⟩
          unfold cfg_FL_1_n cfg_CR_n_n
          rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3,
            ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
              ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                ← encLeft_cons_one L3]
          iterate 7 step
          finish
        · rcases mod3_cases b20 with hb22_0 | hb22_1 | hb22_2
          · refine
              ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) ((a19, 0) :: R21), ?_,
                ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), (a19, 0) :: R21, rfl⟩⟩
            unfold cfg_FL_1_n cfg_CR_n_n
            rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod3 a19 b20 R21, hb22_0,
              encRight_run_s0 a19 R21, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
                ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                  ← encLeft_cons_one L3]
            iterate 7 step
            finish
          · refine
              ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) ((a19, 1) :: R21), ?_,
                ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), (a19, 1) :: R21, rfl⟩⟩
            unfold cfg_FL_1_n cfg_CR_n_n
            rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod3 a19 b20 R21, hb22_1,
              encRight_run_s1 a19 R21, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
                ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                  ← encLeft_cons_one L3]
            iterate 7 step
            finish
          · refine
              ⟨cfg_CR_n_n (bumpHead (bumpHead (bumpHead (bumpHead L3)))) ((a19, 2) :: R21), ?_,
                ⟨.CR_n_n, bumpHead (bumpHead (bumpHead (bumpHead L3))), (a19, 2) :: R21, rfl⟩⟩
            unfold cfg_FL_1_n cfg_CR_n_n
            rw [encLeft_mod2 0 b2 L3, hb4_1, encLeft_d0_s1 L3, encRight_mod3 a19 b20 R21, hb22_2,
              encRight_run_s2 a19 R21, ← encLeft_cons_one (bumpHead (bumpHead (bumpHead L3))),
                ← encLeft_cons_one (bumpHead (bumpHead L3)), ← encLeft_cons_one (bumpHead L3),
                  ← encLeft_cons_one L3]
            iterate 7 step
            finish
      · rcases a18 with _ | a26
        · rcases hL with h0 | hne
          · omega
          · exact False.elim (hne rfl)
        · rcases a26 with _ | a27
          · refine
              ⟨cfg_AR_n_n ((1, 0) :: L3) ((0, 1) :: R), ?_,
                ⟨.AR_n_n, (1, 0) :: L3, (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AR_n_n
            rw [encLeft_mod2 (((0) + 1) + 1) b2 L3, hb4_1, encLeft_d2_s1 L3, encLeft_d1_s0 L3,
              encRight_d0_s1 R]
            iterate 6 step
            finish
          · refine
              ⟨cfg_AL_n_1 ((a27, 1) :: L3) ((0, 1) :: R), ?_,
                ⟨.AL_n_1, (a27, 1) :: L3, (0, 1) :: R, rfl⟩⟩
            unfold cfg_FL_1_n cfg_AL_n_1
            rw [encLeft_mod2 (((a27 + 1) + 1) + 1) b2 L3, hb4_1, encLeft_succ (a27 + 1 + 1) 1 L3,
              encLeft_succ (a27 + 1) 1 L3, encLeft_succ a27 1 L3, encLeft_run_s1 a27 L3,
                encRight_d0_s1 R]
            iterate 4 step
            finish

private theorem mode_FL_1_n_empty_turnaround (R : List (ℕ × ℕ)) :
    (cfg_FL_1_n [] R) [target_tm]⊢⁺ cfg_AR_n_n [] ((0, 0) :: (0, 1) :: R) := by
  unfold cfg_FL_1_n cfg_AR_n_n
  rw [encRight_d0_s0 ((0, 1) :: R), encRight_d0_s1 R]
  iterate 4 step
  finish

private theorem mode_AL_n_1_empty_turnaround (R : List (ℕ × ℕ)) :
    (cfg_AL_n_1 [] R) [target_tm]⊢⁺ cfg_AR_n_n [(0, 0)] (normHead3_420 R) := by
  have h1 : (cfg_AL_n_1 [] R) [target_tm]⊢⁺ cfg_BR_1_1 [] R := by
    unfold cfg_AL_n_1 cfg_BR_1_1
    iterate 1 step
    finish
  rcases R with _ | ⟨⟨a, b⟩, R'⟩
  · exact stepPlus_trans h1 (step_BR_1_1_empty [])
  · exact stepPlus_trans h1 (step_BR_1_1_cons [] a b R')

private theorem mode_FL_1_n_halt (b2 : ℕ) (L3 R : List (ℕ × ℕ)) (hb : b2 % 2 = 1) :
    ∃ cfg', ((cfg_FL_1_n ((1, b2) :: L3) R) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨⟨some D, ⟨1, encLeft L3,
    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_FL_1_n
  rw [encLeft_mod2 ((0) + 1) b2 L3, hb, encLeft_d1_s1 L3]
  iterate 4 step
  finish

private theorem mode_CR_n_n_empty_halt (b9 : ℕ) (L10 : List (ℕ × ℕ)) (hb : b9 % 2 = 1) :
    ∃ cfg', ((cfg_CR_n_n ((1, b9) :: L10) []) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨⟨some D, ⟨1, encLeft L10,
    (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))⟩⟩,
      ?_, rfl⟩
  unfold cfg_CR_n_n
  rw [encLeft_mod2 ((0) + 1) b9 L10, hb, encLeft_d1_s1 L10]
  iterate 4 step
  finish

private theorem mode_AR_empty_preimage_halt (b : ℕ) (L' : List (ℕ × ℕ)) (hb : b % 2 = 1) :
    ∃ cfg', ((cfg_AR_n_n ((0, b) :: L') []) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 := step_AR_empty ((0, b) :: L')
  simp only [bumpHead] at h1
  obtain ⟨cfg', h2, hhalt⟩ := mode_CR_n_n_empty_halt b L' hb
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  ⟨StackMode, (0 : Fin 2), (1 : Fin 2), encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inr ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD
