/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`

Formal `HasStackReduction` proof for `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`,
a 2-mode (`modeA`, `modeC`) asymmetric `(3, 1)`-separator pair-stack (`dSym = 1, sSym = 0`)
with mod-3 separator contractions.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => none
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
@[simp] private theorem init_nil : (init ([] : List (Fin 2))) =
  ⟨some A, ⟨0, default, default⟩⟩ := rfl

omit [Inhabited Γ] in
@[simp]
private theorem list_pow_add (l : List Γ) (n m : Nat) : l^(n + m) = l^n ++ l^m :=
  BusyBeaver.list_pow_add l n m

private theorem nat_two_step_ind {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (ih : ∀ d, P d → P (d + 2)) :
    ∀ d, P d := by
  have h_both : ∀ d, P d ∧ P (d + 1) := by
    intro d
    induction d with
    | zero => exact ⟨h0, h1⟩
    | succ d' hd => exact ⟨hd.2, ih d' hd.1⟩
  exact fun d => (h_both d).1

-- ============================================================================
-- 2nd-Order Digit-Stack Encodings (`maxSepL = 3, maxSepR = 1`)
-- ============================================================================

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 3))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl


private theorem encLeft_mod3 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 3) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep2 (L : List (ℕ × ℕ)) :
    encLeft ((0,
      2) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep2 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      2) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_two_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_two_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_two_sep2 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      2) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 :
        Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_head_tail (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = (1 : Fin 2) >> (encLeft ((a, b) :: L)).tail := by
  rcases a with _ | a'
  · rw [encLeft_mod3 0 b L]
    rcases mod3_cases b with hb | hb | hb
    · rw [hb, encLeft_zero_sep0]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb, encLeft_zero_sep1]; simp only [Turing.ListBlank.tail_cons]
    · rw [hb, encLeft_zero_sep2]; simp only [Turing.ListBlank.tail_cons]
  · rw [encLeft_succ]; simp only [Turing.ListBlank.tail_cons]

private theorem encRight_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, 0) :: R) := by
  simp only [encRight_cons, Nat.mod_one]

private theorem encRight_zero (b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((0, b) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  rw [encRight_mod1]; rfl

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one (b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((1, b) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  rw [encRight_mod1]; rfl

private theorem encRight_one_sep0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two (b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((2,
      b) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  rw [encRight_mod1]; rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def incHeadOrNil : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a + 1, b) :: L

@[simp] private theorem encLeft_cons_one (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

@[simp] private theorem encRight_cons_one (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ d b R').symm

@[simp] private theorem encLeft_incHeadOrNil_tail (L : List (ℕ × ℕ)) :
    (encLeft (incHeadOrNil L)).tail = encLeft L := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rfl
  · simp only [incHeadOrNil]
    rw [encLeft_succ, Turing.ListBlank.tail_cons]

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    encLeft_incHeadOrNil_tail, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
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

private def cfg_A (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, [1, 1, 0] +> (encLeft L).tail, encRight R⟩⟩

private def cfg_E0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, (0 : Fin 2) >> encLeft L, encRight R⟩⟩

private def cfg_E_gt (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{E}}> (encRight R)

private def cfg_C_id (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_C_lt (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private inductive StackMode
  | modeA
  | modeC
  | modeE0
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .modeA, L, R => cfg_A L R
  | .modeC, L, R => cfg_C L R
  | .modeE0, L, R => cfg_E0 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Helper Walks for `cfg_E0`, `cfg_E_gt`, and `Cid_2_s2_cons`
-- ============================================================================

private theorem cfg_E0_cons (d : ℕ) :
    ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_E0 L ((d, b) :: R')) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine @nat_two_step_ind
    (fun d => ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_E0 L ((d, b) :: R')) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone))
    ?_ ?_ ?_ d
  · intro b L R'
    refine ⟨cfg_C (incHeadOrNil L) R', ?_, Or.inl ⟨.modeC, incHeadOrNil L, R', rfl⟩⟩
    unfold cfg_E0 cfg_C
    rw [encRight_zero b R']
    execute 2
  · intro b L R'
    refine ⟨cfg_A ((0, 0) :: (0, 0) :: L) R', ?_, Or.inl ⟨.modeA, (0, 0) :: (0, 0) :: L, R', rfl⟩⟩
    unfold cfg_E0 cfg_A
    rw [encRight_one b R', encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
    execute 5
  · intro d' ih b L R'
    have hstep : (cfg_E0 L ((d' + 2, b) :: R')) [target_tm]⊢⁺ (cfg_E0 ((0, 0) :: L) ((d',
      0) :: R')) := by
      unfold cfg_E0
      rw [encRight_succ (d' + 1) b R', encRight_succ d' b R', encRight_mod1 d' b R',
        encLeft_zero_sep0 L]
      execute 4
    obtain ⟨cfg', hplus, hsys⟩ := ih 0 ((0, 0) :: L) R'
    exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩

private theorem cfg_E0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · refine ⟨cfg_A ((0, 0) :: L) [], ?_, Or.inl ⟨.modeA, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_E0 cfg_A
    rw [encLeft_zero_sep0 L]
    execute 1
  · exact cfg_E0_cons d b L R'

private theorem cfg_E_gt_cons (d' : ℕ) :
    ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_E_gt L ((d', b) :: R')) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine @nat_two_step_ind
    (fun d' => ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_E_gt L ((d', b) :: R')) [target_tm]⊢⁺ cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone))
    ?_ ?_ ?_ d'
  · intro b L R'
    refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> encLeft L, encRight R'⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_E_gt
    rw [encRight_zero b R']
    execute 1
  · intro b L R'
    rcases R' with _ | ⟨⟨d1, b1⟩, R''⟩
    · refine ⟨cfg_A ((1, 0) :: L) [], ?_, Or.inl ⟨.modeA, (1, 0) :: L, [], rfl⟩⟩
      unfold cfg_E_gt cfg_A
      rw [encRight_one b [], encLeft_one_sep0 L]
      execute 3
    · rcases d1 with _ | ⟨_ | d1'⟩
      · have h1 : (cfg_E_gt L ((1, b) :: (0, b1) :: R'')) [target_tm]⊢⁺
            cfg_E0 ((0, 1) :: L) R'' := by
          unfold cfg_E_gt cfg_E0
          rw [encRight_one b ((0, b1) :: R''), encRight_zero b1 R'',
              encLeft_zero_sep1 L]
          execute 12
        obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((0, 1) :: L) R''
        exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: (1, 0) :: L) R'', ?_,
                Or.inl ⟨.modeA, (0, 0) :: (1, 0) :: L, R'', rfl⟩⟩
        unfold cfg_E_gt cfg_A
        rw [encRight_one b ((1, b1) :: R''), encRight_one b1 R'',
            encLeft_zero_sep0 ((1, 0) :: L), encLeft_one_sep0 L]
        execute 7
      · have h1 : (cfg_E_gt L ((1, b) :: (d1' + 2, b1) :: R'')) [target_tm]⊢⁺
            cfg_E0 ((1, 0) :: L) ((d1', 0) :: R'') := by
          unfold cfg_E_gt cfg_E0
          rw [encRight_one b ((d1' + 2, b1) :: R''), encRight_succ (d1' + 1) b1 R'',
              encRight_succ d1' b1 R'', encRight_mod1 d1' b1 R'', encLeft_one_sep0 L]
          execute 6
        obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((1, 0) :: L) ((d1', 0) :: R'')
        exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
  · intro d'' ih b L R'
    have hstep : (cfg_E_gt L ((d'' + 2, b) :: R')) [target_tm]⊢⁺ cfg_E_gt ((0, 0) :: L) ((d'',
      0) :: R') := by
      unfold cfg_E_gt
      rw [encRight_succ (d'' + 1) b R', encRight_succ d'' b R', encRight_mod1 d'' b R',
        encLeft_zero_sep0 L]
      execute 2
    obtain ⟨cfg', hplus, hsys⟩ := ih 0 ((0, 0) :: L) R'
    exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩

private def push01 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, s => s
  | n + 1, s => (0 : Fin 2) >> (1 : Fin 2) >> push01 n s

private theorem push01_comm (n : ℕ) (s : ListBlank (Fin 2)) :
    push01 n ((0 : Fin 2) >> (1 : Fin 2) >> s) = (0 : Fin 2) >> (1 : Fin 2) >> push01 n s := by
  induction n with
  | zero => rfl
  | succ n' ih => simp only [push01, ih]

private theorem encRight_even_split (k : ℕ) (R_tail : List (ℕ × ℕ)) :
    encRight ((2 * k, 0) :: R_tail) =
      (([1, 1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail) := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    have h : 2 * (k' + 1) = (2 * k' + 1) + 1 := by ring
    rw [h, encRight_succ, encRight_succ, ih]
    rfl

private theorem walk_E_01 (n : ℕ) (L_base R_rem : ListBlank (Fin 2)) :
    (⟨some E, ⟨0, L_base, (([1, 1] : List (Fin 2)) ^ n) +> R_rem⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢* ⟨some E, ⟨0, push01 n L_base, R_rem⟩⟩ := by
  induction n generalizing L_base with
  | zero => exact ⟨0, rfl⟩
  | succ n' ih =>
    simp only [pow_succ_list, cons_append_list, nil_append_list, listblank_append_cons]
    have h1 : (⟨some E,
      ⟨0, L_base,
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1,
          1] : List (Fin 2)) ^ n') +> R_rem)⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺
          ⟨some E,
            ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> L_base,
              (([1, 1] : List (Fin 2)) ^ n') +> R_rem⟩⟩ := by
      execute 4
    have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> L_base)
    rw [push01_comm] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private def pushZeroPairs : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | n + 1, R => pushZeroPairs n ((0, 0) :: R)

private theorem walk_C_01 (n : ℕ) (L_base : ListBlank (Fin 2)) (R_cur : List (ℕ × ℕ)) :
    (⟨some C, ⟨1, push01 n L_base, encRight R_cur⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢* ⟨some C, ⟨1, L_base, encRight (pushZeroPairs n R_cur)⟩⟩ := by
  induction n generalizing R_cur with
  | zero => exact ⟨0, rfl⟩
  | succ n' ih =>
    simp only [push01, pushZeroPairs]
    have h1 : (⟨some C,
      ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> push01 n' L_base, encRight R_cur⟩⟩ : Cfg (Fin 2) (Fin 6))
        [target_tm]⊢⁺ ⟨some C, ⟨1, push01 n' L_base, encRight ((0, 0) :: R_cur)⟩⟩ := by
      rw [encRight_zero_sep0 R_cur]
      execute 2
    exact stepStar_trans (stepPlus_stepStar h1) (ih ((0, 0) :: R_cur))

private theorem cid_2_s2_cons_closed (a1 b1 : ℕ) (L'' : List (ℕ × ℕ)) (k : ℕ) (R_tail : List (ℕ ×
  ℕ)) :
    ∃ cfg', ((cfg_C_id ((2, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  let L_rest := (a1, b1) :: L''
  let L_mid := (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L_rest
  let R_final := pushZeroPairs (k + 1) (bumpHead (bumpHead R_tail))
  refine
    ⟨cfg_A ((0, 0) :: (0, 0) :: (a1, b1) :: L'') R_final, ?_, Or.inl
      ⟨.modeA, (0, 0) :: (0, 0) :: (a1, b1) :: L'', R_final, rfl⟩⟩
  have h_start : (cfg_C_id ((2, 2) :: L_rest) ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
      ⟨some E, ⟨0, L_mid, encRight ((2 * (k + 1), 0) :: R_tail)⟩⟩ := by
    unfold cfg_C_id L_mid
    have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [encLeft_two_sep2 L_rest, hk, encRight_succ (2 * k + 1) 0 R_tail,
      encRight_succ (2 * k) 0 R_tail]
    execute 4
  have h_walkE : (⟨some E, ⟨0, L_mid, encRight ((2 * (k + 1), 0) :: R_tail)⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢*
        ⟨some E, ⟨0, push01 (k + 1) L_mid, (1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail⟩⟩ := by
    rw [encRight_even_split (k + 1) R_tail]
    exact walk_E_01 (k + 1) L_mid ((1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail)
  have h_turn : (⟨some E,
    ⟨0, push01 (k + 1) L_mid, (1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺ ⟨some C, ⟨1, push01 (k + 1) L_mid, encRight (bumpHead (bumpHead R_tail))⟩⟩ := by
    execute 4
  have h_walkC : (⟨some C,
    ⟨1, push01 (k + 1) L_mid, encRight (bumpHead (bumpHead R_tail))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢* ⟨some C, ⟨1, L_mid, encRight R_final⟩⟩ :=
    walk_C_01 (k + 1) L_mid (bumpHead (bumpHead R_tail))
  have h_end : (⟨some C, ⟨1, L_mid, encRight R_final⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺ cfg_A ((0, 0) :: (0, 0) :: (a1, b1) :: L'') R_final := by
    unfold L_mid L_rest cfg_A
    rw [encLeft_zero_sep0 ((0, 0) :: (a1, b1) :: L''), encLeft_zero_sep0 ((a1, b1) :: L'')]
    execute 8
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h_start h_walkE)
    (stepPlus_trans (stepPlus_stepStar_stepPlus h_turn h_walkC) h_end)

-- ============================================================================
-- Structural Recursion Helpers `cfg_C_id_closed` and `cfg_C_lt_closed`
-- ============================================================================

private theorem cfg_C_id_closed (L : List (ℕ × ℕ)) :
    ∀ (k : ℕ) (R_tail : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_C_id L ((2 * k, 0) :: R_tail)) [target_tm]⊢* cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction L with
  | nil =>
    intro k R_tail
    rcases k with _ | m
    · refine ⟨cfg_A [(0, 0), (0, 0)] R_tail, ?_, Or.inl ⟨.modeA, [(0, 0), (0, 0)], R_tail, rfl⟩⟩
      apply stepPlus_stepStar
      unfold cfg_C_id cfg_A
      rw [Nat.mul_zero, encRight_zero_sep0 R_tail, encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 []]
      execute 6
    · have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      have h1 : (cfg_C_id [] ((2 * (m + 1), 0) :: R_tail)) [target_tm]⊢⁺
          cfg_E0 [(0, 0)] ((2 * m + 1, 0) :: R_tail) := by
        unfold cfg_C_id cfg_E0
        rw [hm, encRight_succ (2 * m + 1) 0 R_tail, encRight_succ (2 * m) 0 R_tail,
          encLeft_zero_sep0 []]
        execute 5
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed [(0, 0)] ((2 * m + 1, 0) :: R_tail)
      exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro k R_tail
    rcases a with _ | ⟨_ | ⟨_ | a'⟩⟩
    · have hm := encLeft_mod3 0 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C_id ((0, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_C_id L' ((2 * (k + 1), 0) :: R_tail) := by
          unfold cfg_C_id
          have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [hm, hb, encLeft_zero_sep0 L', hk, encRight_succ (2 * k + 1) 0 R_tail,
            encRight_succ (2 * k) 0 R_tail]
          execute 2
        obtain ⟨cfg', h2, hsys⟩ := ih (k + 1) R_tail
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · rcases L' with _ | ⟨⟨a1, b1⟩, L''⟩
        · have h1 : (cfg_C_id [(0, b)] ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_C_id [] ((2 * (k + 1), 0) :: R_tail) := by
            unfold cfg_C_id
            have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
            rw [hm, hb, encLeft_zero_sep1 [], hk, encRight_succ (2 * k + 1) 0 R_tail,
              encRight_succ (2 * k) 0 R_tail]
            execute 2
          obtain ⟨cfg', h2, hsys⟩ := ih (k + 1) R_tail
          exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
        · have h1 : (cfg_C_id ((0, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_E0 ((a1 + 1, b1) :: L'') ((2 * k + 1, 0) :: R_tail) := by
            unfold cfg_C_id cfg_E0
            rw [hm, hb, encLeft_zero_sep1 ((a1, b1) :: L''), encLeft_succ a1 b1 L'',
                encLeft_head_tail a1 b1 L'', encRight_succ (2 * k) 0 R_tail]
            execute 7
          obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((a1 + 1, b1) :: L'') ((2 * k + 1, 0) :: R_tail)
          exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
      · have h1 : (cfg_C_id ((0, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_E0 ((0, 0) :: L') ((2 * k + 1, 0) :: R_tail) := by
          unfold cfg_C_id cfg_E0
          rw [hm, hb, encLeft_zero_sep2 L', encLeft_zero_sep0 L', encRight_succ (2 * k) 0 R_tail]
          execute 7
        obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((0, 0) :: L') ((2 * k + 1, 0) :: R_tail)
        exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
    · have hm := encLeft_mod3 1 b L'
      rcases mod3_cases b with hb | hb | hb
      · refine ⟨cfg_C (incHeadOrNil L') ((2 * k, 0) :: R_tail), ⟨0, ?_⟩,
                Or.inl ⟨.modeC, incHeadOrNil L', (2 * k, 0) :: R_tail, rfl⟩⟩
        unfold cfg_C_id cfg_C
        rw [hm, hb, encLeft_one_sep0 L', encLeft_incHeadOrNil_tail L']
        rfl
      · have h1 : (cfg_C_id ((1, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: (2 * (k + 1), 0) :: R_tail) := by
          unfold cfg_C_id
          have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [hm, hb, encLeft_one_sep1 L', Nat.mul_zero,
              encRight_zero_sep0 ((2 * (k + 1), 0) :: R_tail),
              hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
          execute 4
        obtain ⟨cfg', h2, hsys⟩ := ih 0 ((2 * (k + 1), 0) :: R_tail)
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') ((2 * (k + 1), 0) :: R_tail), ?_,
                Or.inl ⟨.modeA, (0, 0) :: bumpHead L', (2 * (k + 1), 0) :: R_tail, rfl⟩⟩
        apply stepPlus_stepStar
        unfold cfg_C_id cfg_A
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hm, hb, encLeft_one_sep2 L', encLeft_zero_sep0 (bumpHead L'),
            hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
        execute 10
    · have hm := encLeft_mod3 2 b L'
      rcases L' with _ | ⟨⟨a1, b1⟩, L''⟩
      · have h1 : (cfg_C_id [(2, b)] ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_E0 [] ((2 * (k + 1), 0) :: R_tail) := by
          unfold cfg_C_id cfg_E0
          have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [hm, hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
          rcases mod3_cases b with hb | hb | hb
          · rw [hb, encLeft_two_sep0 []]; execute 4
          · rw [hb, encLeft_two_sep1 []]; execute 4
          · rw [hb, encLeft_two_sep2 []]; execute 4
        obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed [] ((2 * (k + 1), 0) :: R_tail)
        exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
      · rcases mod3_cases b with hb | hb | hb
        · have h1 : (cfg_C_id ((2, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_E0 ((0, 1) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) := by
            unfold cfg_C_id cfg_E0
            rw [hm, hb, encLeft_two_sep0 ((a1, b1) :: L''), encLeft_zero_sep1 ((a1, b1) :: L''),
                encLeft_head_tail a1 b1 L'']
            execute 8
          obtain
            ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((0, 1) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)
          exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
        · have h1 : (cfg_C_id ((2, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_E0 ((0, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) := by
            unfold cfg_C_id cfg_E0
            rw [hm, hb, encLeft_two_sep1 ((a1, b1) :: L''), encLeft_zero_sep2 ((a1, b1) :: L''),
                encLeft_head_tail a1 b1 L'']
            execute 8
          obtain
            ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((0, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)
          exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
        · have heq : cfg_C_id ((2, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) =
              cfg_C_id ((2, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) := by
            unfold cfg_C_id; rw [hm, hb]
          rw [heq]
          obtain ⟨cfg', hplus, hsys⟩ := cid_2_s2_cons_closed a1 b1 L'' k R_tail
          exact ⟨cfg', stepPlus_stepStar hplus, hsys⟩
    · have h1 : (cfg_C_id ((a' + 3, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
          cfg_E0 ((a', b) :: L') ((2 * (k + 1), 0) :: R_tail) := by
        unfold cfg_C_id cfg_E0
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [encLeft_succ (a' + 2) b L', encLeft_succ (a' + 1) b L', encLeft_succ a' b L',
            hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
        execute 4
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((a', b) :: L') ((2 * (k + 1), 0) :: R_tail)
      exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩

private theorem cfg_C_lt_closed (L : List (ℕ × ℕ)) :
    ∀ (R_rest : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_C_lt L ((0, 0) :: R_rest)) [target_tm]⊢* cfg') ∧
              (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  induction L with
  | nil =>
    intro R_rest
    have heq : cfg_C_lt [] ((0, 0) :: R_rest) = cfg_C_id [] ((2 * 0, 0) :: R_rest) := rfl
    rw [heq]
    exact cfg_C_id_closed [] 0 R_rest
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro R_rest
    rcases a with _ | a1
    · have hm := encLeft_mod3 0 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C_lt ((0, b) :: L') ((0, 0) :: R_rest)) [target_tm]⊢⁺
            cfg_C_lt L' ((0, 0) :: (0, 0) :: R_rest) := by
          unfold cfg_C_lt
          rw [hm, hb, encLeft_zero_sep0 L', encRight_zero_sep0 ((0, 0) :: R_rest)]
          execute 2
        obtain ⟨cfg', h2, hsys⟩ := ih ((0, 0) :: R_rest)
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · have h1 : (cfg_C_lt ((0, b) :: L') ((0, 0) :: R_rest)) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: (0, 0) :: R_rest) := by
          unfold cfg_C_lt cfg_C_id
          rw [hm, hb, encLeft_zero_sep1 L', Nat.mul_zero, encRight_zero_sep0 ((0, 0) :: R_rest)]
          execute 2
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_id_closed L' 0 ((0, 0) :: R_rest)
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') ((0, 0) :: R_rest), ?_,
                Or.inl ⟨.modeA, (0, 0) :: bumpHead L', (0, 0) :: R_rest, rfl⟩⟩
        apply stepPlus_stepStar
        unfold cfg_C_lt cfg_A
        rw [hm, hb, encLeft_zero_sep2 L', encLeft_zero_sep0 (bumpHead L'),
          encRight_zero_sep0 R_rest]
        execute 8
    · refine ⟨cfg_C ((a1, b) :: L') R_rest, ?_, Or.inl ⟨.modeC, (a1, b) :: L', R_rest, rfl⟩⟩
      apply stepPlus_stepStar
      unfold cfg_C_lt cfg_C
      rw [encLeft_succ a1 b L', encLeft_head_tail a1 b L', encRight_zero_sep0 R_rest]
      execute 4

-- ============================================================================
-- Mode Closure Lemmas (`modeA` and `modeC`)
-- ============================================================================

private theorem mode_A_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · rcases L with _ | ⟨⟨a, bL⟩, L'⟩
    · refine ⟨cfg_A [(0, 0), (0, 0)] [(0, 0)], ?_, Or.inl ⟨.modeA, [(0, 0), (0, 0)], [(0, 0)], rfl⟩⟩
      unfold cfg_A
      rw [encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 [], encRight_zero_sep0 []]
      execute 10
    · refine ⟨cfg_C ((a, bL) :: L') [], ?_, Or.inl ⟨.modeC, (a, bL) :: L', [], rfl⟩⟩
      unfold cfg_A cfg_C
      rw [encLeft_head_tail a bL L']
      execute 6
  · rcases d with _ | ⟨_ | ⟨_ | d'⟩⟩
    · have h1 : (cfg_A L ((0, b) :: R')) [target_tm]⊢⁺ cfg_E0 (bumpHead L) R' := by
        unfold cfg_A cfg_E0
        rw [encRight_zero b R']
        execute 2
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed (bumpHead L) R'
      exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
    · refine
        ⟨⟨some F,
          ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), encRight R'⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_A
      rw [encRight_one b R']
      execute 3
    · rcases R' with _ | ⟨⟨d1, b1⟩, R''⟩
      · refine ⟨cfg_A ((1, 1) :: bumpHead L) [], ?_, Or.inl ⟨.modeA, (1, 1) :: bumpHead L, [], rfl⟩⟩
        unfold cfg_A
        rw [encRight_two b [], encLeft_one_sep1 (bumpHead L)]
        execute 5
      · rcases d1 with _ | ⟨_ | d1'⟩
        · have h1 : (cfg_A L ((2, b) :: (0, b1) :: R'')) [target_tm]⊢⁺
              cfg_E0 ((0, 2) :: bumpHead L) R'' := by
            unfold cfg_A cfg_E0
            rw [encRight_two b ((0, b1) :: R''), encRight_zero b1 R'',
                encLeft_zero_sep2 (bumpHead L)]
            execute 14
          obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((0, 2) :: bumpHead L) R''
          exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
        · refine ⟨cfg_A ((0, 0) :: (1, 1) :: bumpHead L) R'', ?_,
                  Or.inl ⟨.modeA, (0, 0) :: (1, 1) :: bumpHead L, R'', rfl⟩⟩
          unfold cfg_A
          rw [encRight_two b ((1, b1) :: R''), encRight_one b1 R'',
              encLeft_zero_sep0 ((1, 1) :: bumpHead L), encLeft_one_sep1 (bumpHead L)]
          execute 9
        · have h1 : (cfg_A L ((2, b) :: (d1' + 2, b1) :: R'')) [target_tm]⊢⁺
              cfg_E0 ((1, 1) :: bumpHead L) ((d1', 0) :: R'') := by
            unfold cfg_A cfg_E0
            rw [encRight_two b ((d1' + 2, b1) :: R''), encRight_succ (d1' + 1) b1 R'',
                encRight_succ d1' b1 R'', encRight_mod1 d1' b1 R'',
                encLeft_one_sep1 (bumpHead L)]
            execute 8
          obtain ⟨cfg', h2, hsys⟩ := cfg_E0_closed ((1, 1) :: bumpHead L) ((d1', 0) :: R'')
          exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
    · have h1 : (cfg_A L ((d' + 3, b) :: R')) [target_tm]⊢⁺
          cfg_E_gt ((0, 1) :: bumpHead L) ((d', 0) :: R') := by
        unfold cfg_A cfg_E_gt
        rw [encRight_succ (d' + 2) b R', encRight_succ (d' + 1) b R', encRight_succ d' b R',
            encRight_mod1 d' b R', encLeft_zero_sep1 (bumpHead L)]
        execute 4
      obtain ⟨cfg', h2, hsys⟩ := cfg_E_gt_cons d' 0 ((0, 1) :: bumpHead L) R'
      exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩

private theorem mode_C_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_A [(0, 0), (0, 0)] (bumpHead (bumpHead R)), ?_,
            Or.inl ⟨.modeA, [(0, 0), (0, 0)], bumpHead (bumpHead R), rfl⟩⟩
    unfold cfg_C cfg_A
    rw [encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 []]
    execute 10
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod3 0 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C ((0, b) :: L') R) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: bumpHead (bumpHead R)) := by
          unfold cfg_C cfg_C_id
          rw [hm, hb, encLeft_zero_sep0 L', Nat.mul_zero,
            encRight_zero_sep0 (bumpHead (bumpHead R))]
          execute 4
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_id_closed L' 0 (bumpHead (bumpHead R))
        exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') (bumpHead (bumpHead R)), ?_,
                Or.inl ⟨.modeA, (0, 0) :: bumpHead L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C cfg_A
        rw [hm, hb, encLeft_zero_sep1 L', encLeft_zero_sep0 (bumpHead L')]
        execute 10
      · refine ⟨cfg_A ((0, 0) :: (0, 0) :: L') (bumpHead (bumpHead R)), ?_,
                Or.inl ⟨.modeA, (0, 0) :: (0, 0) :: L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C cfg_A
        rw [hm, hb, encLeft_zero_sep2 L', encLeft_zero_sep0 ((0, 0) :: L'), encLeft_zero_sep0 L']
        execute 10
    · have hm := encLeft_mod3 1 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C ((1, b) :: L') R) [target_tm]⊢⁺
            cfg_C_lt L' ((0, 0) :: (0, 0) :: bumpHead (bumpHead R)) := by
          unfold cfg_C cfg_C_lt
          rw [hm, hb, encLeft_one_sep0 L', encRight_zero_sep0 ((0, 0) :: bumpHead (bumpHead R)),
              encRight_zero_sep0 (bumpHead (bumpHead R))]
          execute 6
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_lt_closed L' ((0, 0) :: bumpHead (bumpHead R))
        exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, hsys⟩
      · have h1 : (cfg_C ((1, b) :: L') R) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: (0, 0) :: bumpHead (bumpHead R)) := by
          unfold cfg_C cfg_C_id
          rw [hm, hb, encLeft_one_sep1 L', Nat.mul_zero,
              encRight_zero_sep0 ((0, 0) :: bumpHead (bumpHead R)),
              encRight_zero_sep0 (bumpHead (bumpHead R))]
          execute 6
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_id_closed L' 0 ((0, 0) :: bumpHead (bumpHead R))
        exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') ((0, 0) :: bumpHead (bumpHead R)), ?_,
                Or.inl ⟨.modeA, (0, 0) :: bumpHead L', (0, 0) :: bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C cfg_A
        rw [hm, hb, encLeft_one_sep2 L', encLeft_zero_sep0 (bumpHead L'),
            encRight_zero_sep0 (bumpHead (bumpHead R))]
        execute 12
    · refine ⟨cfg_C ((a', b) :: L') (bumpHead (bumpHead R)), ?_,
              Or.inl ⟨.modeC, (a', b) :: L', bumpHead (bumpHead R), rfl⟩⟩
      unfold cfg_C
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encLeft_head_tail a' b L']
      execute 8

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | modeA => exact mode_A_closed L R
  | modeC => exact mode_C_closed L R
  | modeE0 => exact cfg_E0_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.modeA, [(0, 0), (1, 0), (0, 0)], [], ?_, by decide, ⟨(1, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, cfg_A]
  rw [encLeft_zero_sep0 [(1, 0), (0, 0)], encLeft_succ 0 0 [(0, 0)],
      encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 [], encLeft_nil,
      zero_cons_default, encRight_nil]
  execute 13

-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
-- ============================================================================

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
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb2, encLeft_zero_sep2] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encLeft_head] at h1
    contradiction

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_zero] at h
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
      contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | modeA => exact ⟨A, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | modeC => exact ⟨C, .tail [1, 1, 0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | modeE0 => exact ⟨E, .id [0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩

-- ============================================================================
-- Wave 16: Multi-Step Contractions, Non-Halting Closures, and `ValidStack260`
-- ============================================================================

private theorem cfg_E0_peel2_step (d' b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_E0 L ((d' + 2, b) :: R')) [target_tm]⊢⁺ cfg_E0 ((0, 0) :: L) ((d', 0) :: R') := by
  unfold cfg_E0
  rw [encRight_succ (d' + 1) b R', encRight_succ d' b R', encRight_mod1 d' b R',
    encLeft_zero_sep0 L]
  execute 4

private theorem replicate_zero_sep0_snoc (m : ℕ) (xs : List (ℕ × ℕ)) :
    List.replicate m (0, 0) ++ ((0, 0) :: xs) =
      (0, 0) :: (List.replicate m (0, 0) ++ xs) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem cfg_E0_peel2_loop (m : ℕ) :
    ∀ (d : ℕ) (L R' : List (ℕ × ℕ)),
      (cfg_E0 L ((d + 2 * m, 0) :: R')) [target_tm]⊢*
        cfg_E0 (List.replicate m (0, 0) ++ L) ((d, 0) :: R') := by
  induction m with
  | zero =>
    intro d L R'
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro d L R'
    have hd : d + 2 * (m' + 1) = (d + 2 * m') + 2 := by ring
    rw [hd]
    have h1 := cfg_E0_peel2_step (d + 2 * m') 0 L R'
    have h2 := ih d ((0, 0) :: L) R'
    rw [replicate_zero_sep0_snoc, ← List.cons_append, ← List.replicate_succ] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem cfg_E_gt_peel2_step (d'' b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_E_gt L ((d'' + 2, b) :: R')) [target_tm]⊢⁺ cfg_E_gt ((0, 0) :: L) ((d'', 0) :: R') := by
  unfold cfg_E_gt
  rw [encRight_succ (d'' + 1) b R', encRight_succ d'' b R', encRight_mod1 d'' b R',
    encLeft_zero_sep0 L]
  execute 2

private theorem cfg_E_gt_peel2_loop (m : ℕ) :
    ∀ (d : ℕ) (L R' : List (ℕ × ℕ)),
      (cfg_E_gt L ((d + 2 * m, 0) :: R')) [target_tm]⊢*
        cfg_E_gt (List.replicate m (0, 0) ++ L) ((d, 0) :: R') := by
  induction m with
  | zero =>
    intro d L R'
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro d L R'
    have hd : d + 2 * (m' + 1) = (d + 2 * m') + 2 := by ring
    rw [hd]
    have h1 := cfg_E_gt_peel2_step (d + 2 * m') 0 L R'
    have h2 := ih d ((0, 0) :: L) R'
    rw [replicate_zero_sep0_snoc, ← List.cons_append, ← List.replicate_succ] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem cfg_C_id_zero_sep0_step (L' : List (ℕ × ℕ)) (k : ℕ) (R_tail : List (ℕ × ℕ)) :
    (cfg_C_id ((0, 0) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
      cfg_C_id L' ((2 * (k + 1), 0) :: R_tail) := by
  unfold cfg_C_id
  have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [encLeft_zero_sep0 L', hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
  execute 2

private theorem cfg_C_id_zero_sep0_sweep (m : ℕ) :
    ∀ (k : ℕ) (L R_tail : List (ℕ × ℕ)),
      (cfg_C_id (List.replicate m (0, 0) ++ L) ((2 * k, 0) :: R_tail)) [target_tm]⊢*
        cfg_C_id L ((2 * (k + m), 0) :: R_tail) := by
  induction m with
  | zero =>
    intro k L R_tail
    rw [Nat.add_zero]
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro k L R_tail
    simp only [List.replicate_succ, List.cons_append]
    have h1 := cfg_C_id_zero_sep0_step (List.replicate m' (0, 0) ++ L) k R_tail
    have h2 := ih (k + 1) L R_tail
    have hk : k + 1 + m' = k + (m' + 1) := by ring
    rw [hk] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem cfg_C_lt_zero_sep0_step (L' R_rest : List (ℕ × ℕ)) :
    (cfg_C_lt ((0, 0) :: L') ((0, 0) :: R_rest)) [target_tm]⊢⁺
      cfg_C_lt L' ((0, 0) :: (0, 0) :: R_rest) := by
  unfold cfg_C_lt
  rw [encLeft_zero_sep0 L', encRight_zero_sep0 ((0, 0) :: R_rest)]
  execute 2

private theorem cfg_C_lt_zero_sep0_sweep (m : ℕ) :
    ∀ (L R_rest : List (ℕ × ℕ)),
      (cfg_C_lt (List.replicate m (0, 0) ++ L) ((0, 0) :: R_rest)) [target_tm]⊢*
        cfg_C_lt L (List.replicate (m + 1) (0, 0) ++ R_rest) := by
  induction m with
  | zero =>
    intro L R_rest
    exact ⟨0, rfl⟩
  | succ m' ih =>
    intro L R_rest
    simp only [List.replicate_succ, List.cons_append]
    have h1 := cfg_C_lt_zero_sep0_step (List.replicate m' (0, 0) ++ L) R_rest
    have h2 := ih L ((0, 0) :: R_rest)
    rw [List.replicate_succ, List.cons_append, replicate_zero_sep0_snoc] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem cfg_E0_cons_nonhalting (d : ℕ) :
    ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_E0 L ((d, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine @nat_two_step_ind
    (fun d => ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_E0 L ((d, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg')
    ?_ ?_ ?_ d
  · intro b L R'
    refine ⟨cfg_C (incHeadOrNil L) R', ?_, ⟨.modeC, incHeadOrNil L, R', rfl⟩⟩
    unfold cfg_E0 cfg_C
    rw [encRight_zero b R']
    execute 2
  · intro b L R'
    refine ⟨cfg_A ((0, 0) :: (0, 0) :: L) R', ?_, ⟨.modeA, (0, 0) :: (0, 0) :: L, R', rfl⟩⟩
    unfold cfg_E0 cfg_A
    rw [encRight_one b R', encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
    execute 5
  · intro d' ih b L R'
    have hstep := cfg_E0_peel2_step d' b L R'
    obtain ⟨cfg', hplus, hsys⟩ := ih 0 ((0, 0) :: L) R'
    exact ⟨cfg', stepPlus_trans hstep hplus, hsys⟩

private theorem cfg_E0_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · refine ⟨cfg_A ((0, 0) :: L) [], ?_, ⟨.modeA, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_E0 cfg_A
    rw [encLeft_zero_sep0 L]
    execute 1
  · exact cfg_E0_cons_nonhalting d b L R'

private theorem cid_2_s2_cons_nonhalting (a1 b1 : ℕ) (L'' : List (ℕ × ℕ)) (k : ℕ) (R_tail : List (ℕ
  × ℕ)) :
    ∃ cfg', ((cfg_C_id ((2, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺ cfg') ∧
            IsInStackSystem cfg' := by
  let L_rest := (a1, b1) :: L''
  let L_mid := (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L_rest
  let R_final := pushZeroPairs (k + 1) (bumpHead (bumpHead R_tail))
  refine ⟨cfg_A ((0, 0) :: (0, 0) :: (a1, b1) :: L'') R_final, ?_,
          ⟨.modeA, (0, 0) :: (0, 0) :: (a1, b1) :: L'', R_final, rfl⟩⟩
  have h_start : (cfg_C_id ((2, 2) :: L_rest) ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
      ⟨some E, ⟨0, L_mid, encRight ((2 * (k + 1), 0) :: R_tail)⟩⟩ := by
    unfold cfg_C_id L_mid
    have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [encLeft_two_sep2 L_rest, hk, encRight_succ (2 * k + 1) 0 R_tail,
      encRight_succ (2 * k) 0 R_tail]
    execute 4
  have h_walkE : (⟨some E, ⟨0, L_mid, encRight ((2 * (k + 1), 0) :: R_tail)⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢*
        ⟨some E, ⟨0, push01 (k + 1) L_mid, (1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail⟩⟩ := by
    rw [encRight_even_split (k + 1) R_tail]
    exact walk_E_01 (k + 1) L_mid ((1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail)
  have h_turn : (⟨some E,
    ⟨0, push01 (k + 1) L_mid, (1 : Fin 2) >> (0 : Fin 2) >> encRight R_tail⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺ ⟨some C, ⟨1, push01 (k + 1) L_mid, encRight (bumpHead (bumpHead R_tail))⟩⟩ := by
    execute 4
  have h_walkC : (⟨some C,
    ⟨1, push01 (k + 1) L_mid, encRight (bumpHead (bumpHead R_tail))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢* ⟨some C, ⟨1, L_mid, encRight R_final⟩⟩ :=
    walk_C_01 (k + 1) L_mid (bumpHead (bumpHead R_tail))
  have h_end : (⟨some C, ⟨1, L_mid, encRight R_final⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺ cfg_A ((0, 0) :: (0, 0) :: (a1, b1) :: L'') R_final := by
    unfold L_mid L_rest cfg_A
    rw [encLeft_zero_sep0 ((0, 0) :: (a1, b1) :: L''), encLeft_zero_sep0 ((a1, b1) :: L'')]
    execute 8
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h_start h_walkE)
    (stepPlus_trans (stepPlus_stepStar_stepPlus h_turn h_walkC) h_end)

private theorem cfg_C_id_nonhalting (L : List (ℕ × ℕ)) :
    ∀ (k : ℕ) (R_tail : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_C_id L ((2 * k, 0) :: R_tail)) [target_tm]⊢* cfg') ∧
              IsInStackSystem cfg' := by
  induction L with
  | nil =>
    intro k R_tail
    rcases k with _ | m
    · refine ⟨cfg_A [(0, 0), (0, 0)] R_tail, ?_, ⟨.modeA, [(0, 0), (0, 0)], R_tail, rfl⟩⟩
      apply stepPlus_stepStar
      unfold cfg_C_id cfg_A
      rw [Nat.mul_zero, encRight_zero_sep0 R_tail, encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 []]
      execute 6
    · have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      have h1 : (cfg_C_id [] ((2 * (m + 1), 0) :: R_tail)) [target_tm]⊢⁺
          cfg_E0 [(0, 0)] ((2 * m + 1, 0) :: R_tail) := by
        unfold cfg_C_id cfg_E0
        rw [hm, encRight_succ (2 * m + 1) 0 R_tail, encRight_succ (2 * m) 0 R_tail,
          encLeft_zero_sep0 []]
        execute 5
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting [(0, 0)] ((2 * m + 1, 0) :: R_tail)
      exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro k R_tail
    rcases a with _ | ⟨_ | ⟨_ | a'⟩⟩
    · have hm := encLeft_mod3 0 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C_id ((0, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_C_id L' ((2 * (k + 1), 0) :: R_tail) := by
          unfold cfg_C_id
          have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [hm, hb, encLeft_zero_sep0 L', hk, encRight_succ (2 * k + 1) 0 R_tail,
            encRight_succ (2 * k) 0 R_tail]
          execute 2
        obtain ⟨cfg', h2, hsys⟩ := ih (k + 1) R_tail
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · rcases L' with _ | ⟨⟨a1, b1⟩, L''⟩
        · have h1 : (cfg_C_id [(0, b)] ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_C_id [] ((2 * (k + 1), 0) :: R_tail) := by
            unfold cfg_C_id
            have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
            rw [hm, hb, encLeft_zero_sep1 [], hk, encRight_succ (2 * k + 1) 0 R_tail,
              encRight_succ (2 * k) 0 R_tail]
            execute 2
          obtain ⟨cfg', h2, hsys⟩ := ih (k + 1) R_tail
          exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
        · have h1 : (cfg_C_id ((0, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_E0 ((a1 + 1, b1) :: L'') ((2 * k + 1, 0) :: R_tail) := by
            unfold cfg_C_id cfg_E0
            rw [hm, hb, encLeft_zero_sep1 ((a1, b1) :: L''), encLeft_succ a1 b1 L'',
                encLeft_head_tail a1 b1 L'', encRight_succ (2 * k) 0 R_tail]
            execute 7
          obtain
            ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((a1 + 1, b1) :: L'') ((2 * k + 1, 0) :: R_tail)
          exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
      · have h1 : (cfg_C_id ((0, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_E0 ((0, 0) :: L') ((2 * k + 1, 0) :: R_tail) := by
          unfold cfg_C_id cfg_E0
          rw [hm, hb, encLeft_zero_sep2 L', encLeft_zero_sep0 L', encRight_succ (2 * k) 0 R_tail]
          execute 7
        obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((0, 0) :: L') ((2 * k + 1, 0) :: R_tail)
        exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
    · have hm := encLeft_mod3 1 b L'
      rcases mod3_cases b with hb | hb | hb
      · refine ⟨cfg_C (incHeadOrNil L') ((2 * k, 0) :: R_tail), ⟨0, ?_⟩,
                ⟨.modeC, incHeadOrNil L', (2 * k, 0) :: R_tail, rfl⟩⟩
        unfold cfg_C_id cfg_C
        rw [hm, hb, encLeft_one_sep0 L', encLeft_incHeadOrNil_tail L']
        rfl
      · have h1 : (cfg_C_id ((1, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: (2 * (k + 1), 0) :: R_tail) := by
          unfold cfg_C_id
          have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [hm, hb, encLeft_one_sep1 L', Nat.mul_zero,
              encRight_zero_sep0 ((2 * (k + 1), 0) :: R_tail),
              hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
          execute 4
        obtain ⟨cfg', h2, hsys⟩ := ih 0 ((2 * (k + 1), 0) :: R_tail)
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') ((2 * (k + 1), 0) :: R_tail), ?_,
                ⟨.modeA, (0, 0) :: bumpHead L', (2 * (k + 1), 0) :: R_tail, rfl⟩⟩
        apply stepPlus_stepStar
        unfold cfg_C_id cfg_A
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hm, hb, encLeft_one_sep2 L', encLeft_zero_sep0 (bumpHead L'),
            hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
        execute 10
    · have hm := encLeft_mod3 2 b L'
      rcases L' with _ | ⟨⟨a1, b1⟩, L''⟩
      · have h1 : (cfg_C_id [(2, b)] ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
            cfg_E0 [] ((2 * (k + 1), 0) :: R_tail) := by
          unfold cfg_C_id cfg_E0
          have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [hm, hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
          rcases mod3_cases b with hb | hb | hb
          · rw [hb, encLeft_two_sep0 []]; execute 4
          · rw [hb, encLeft_two_sep1 []]; execute 4
          · rw [hb, encLeft_two_sep2 []]; execute 4
        obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting [] ((2 * (k + 1), 0) :: R_tail)
        exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
      · rcases mod3_cases b with hb | hb | hb
        · have h1 : (cfg_C_id ((2, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_E0 ((0, 1) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) := by
            unfold cfg_C_id cfg_E0
            rw [hm, hb, encLeft_two_sep0 ((a1, b1) :: L''), encLeft_zero_sep1 ((a1, b1) :: L''),
                encLeft_head_tail a1 b1 L'']
            execute 8
          obtain
            ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((0, 1) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)
          exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
        · have h1 : (cfg_C_id ((2, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
              cfg_E0 ((0, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) := by
            unfold cfg_C_id cfg_E0
            rw [hm, hb, encLeft_two_sep1 ((a1, b1) :: L''), encLeft_zero_sep2 ((a1, b1) :: L''),
                encLeft_head_tail a1 b1 L'']
            execute 8
          obtain
            ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((0, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)
          exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩
        · have heq : cfg_C_id ((2, b) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) =
              cfg_C_id ((2, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail) := by
            unfold cfg_C_id; rw [hm, hb]
          rw [heq]
          obtain ⟨cfg', hplus, hsys⟩ := cid_2_s2_cons_nonhalting a1 b1 L'' k R_tail
          exact ⟨cfg', stepPlus_stepStar hplus, hsys⟩
    · have h1 : (cfg_C_id ((a' + 3, b) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺
          cfg_E0 ((a', b) :: L') ((2 * (k + 1), 0) :: R_tail) := by
        unfold cfg_C_id cfg_E0
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [encLeft_succ (a' + 2) b L', encLeft_succ (a' + 1) b L', encLeft_succ a' b L',
            hk, encRight_succ (2 * k + 1) 0 R_tail, encRight_succ (2 * k) 0 R_tail]
        execute 4
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((a', b) :: L') ((2 * (k + 1), 0) :: R_tail)
      exact ⟨cfg', stepPlus_stepStar (stepPlus_trans h1 h2), hsys⟩

private theorem cfg_C_lt_nonhalting (L : List (ℕ × ℕ)) :
    ∀ (R_rest : List (ℕ × ℕ)),
      ∃ cfg', ((cfg_C_lt L ((0, 0) :: R_rest)) [target_tm]⊢* cfg') ∧
              IsInStackSystem cfg' := by
  induction L with
  | nil =>
    intro R_rest
    have heq : cfg_C_lt [] ((0, 0) :: R_rest) = cfg_C_id [] ((2 * 0, 0) :: R_rest) := rfl
    rw [heq]
    exact cfg_C_id_nonhalting [] 0 R_rest
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro R_rest
    rcases a with _ | a1
    · have hm := encLeft_mod3 0 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C_lt ((0, b) :: L') ((0, 0) :: R_rest)) [target_tm]⊢⁺
            cfg_C_lt L' ((0, 0) :: (0, 0) :: R_rest) := by
          unfold cfg_C_lt
          rw [hm, hb, encLeft_zero_sep0 L', encRight_zero_sep0 ((0, 0) :: R_rest)]
          execute 2
        obtain ⟨cfg', h2, hsys⟩ := ih ((0, 0) :: R_rest)
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · have h1 : (cfg_C_lt ((0, b) :: L') ((0, 0) :: R_rest)) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: (0, 0) :: R_rest) := by
          unfold cfg_C_lt cfg_C_id
          rw [hm, hb, encLeft_zero_sep1 L', Nat.mul_zero, encRight_zero_sep0 ((0, 0) :: R_rest)]
          execute 2
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_id_nonhalting L' 0 ((0, 0) :: R_rest)
        exact ⟨cfg', stepStar_trans (stepPlus_stepStar h1) h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') ((0, 0) :: R_rest), ?_,
                ⟨.modeA, (0, 0) :: bumpHead L', (0, 0) :: R_rest, rfl⟩⟩
        apply stepPlus_stepStar
        unfold cfg_C_lt cfg_A
        rw [hm, hb, encLeft_zero_sep2 L', encLeft_zero_sep0 (bumpHead L'),
          encRight_zero_sep0 R_rest]
        execute 8
    · refine ⟨cfg_C ((a1, b) :: L') R_rest, ?_, ⟨.modeC, (a1, b) :: L', R_rest, rfl⟩⟩
      apply stepPlus_stepStar
      unfold cfg_C_lt cfg_C
      rw [encLeft_succ a1 b L', encLeft_head_tail a1 b L', encRight_zero_sep0 R_rest]
      execute 4

private theorem mode_C_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · refine ⟨cfg_A [(0, 0), (0, 0)] (bumpHead (bumpHead R)), ?_,
            ⟨.modeA, [(0, 0), (0, 0)], bumpHead (bumpHead R), rfl⟩⟩
    unfold cfg_C cfg_A
    rw [encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 []]
    execute 10
  · rcases a with _ | ⟨_ | a'⟩
    · have hm := encLeft_mod3 0 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C ((0, b) :: L') R) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: bumpHead (bumpHead R)) := by
          unfold cfg_C cfg_C_id
          rw [hm, hb, encLeft_zero_sep0 L', Nat.mul_zero,
            encRight_zero_sep0 (bumpHead (bumpHead R))]
          execute 4
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_id_nonhalting L' 0 (bumpHead (bumpHead R))
        exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') (bumpHead (bumpHead R)), ?_,
                ⟨.modeA, (0, 0) :: bumpHead L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C cfg_A
        rw [hm, hb, encLeft_zero_sep1 L', encLeft_zero_sep0 (bumpHead L')]
        execute 10
      · refine ⟨cfg_A ((0, 0) :: (0, 0) :: L') (bumpHead (bumpHead R)), ?_,
                ⟨.modeA, (0, 0) :: (0, 0) :: L', bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C cfg_A
        rw [hm, hb, encLeft_zero_sep2 L', encLeft_zero_sep0 ((0, 0) :: L'), encLeft_zero_sep0 L']
        execute 10
    · have hm := encLeft_mod3 1 b L'
      rcases mod3_cases b with hb | hb | hb
      · have h1 : (cfg_C ((1, b) :: L') R) [target_tm]⊢⁺
            cfg_C_lt L' ((0, 0) :: (0, 0) :: bumpHead (bumpHead R)) := by
          unfold cfg_C cfg_C_lt
          rw [hm, hb, encLeft_one_sep0 L', encRight_zero_sep0 ((0, 0) :: bumpHead (bumpHead R)),
              encRight_zero_sep0 (bumpHead (bumpHead R))]
          execute 6
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_lt_nonhalting L' ((0, 0) :: bumpHead (bumpHead R))
        exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, hsys⟩
      · have h1 : (cfg_C ((1, b) :: L') R) [target_tm]⊢⁺
            cfg_C_id L' ((2 * 0, 0) :: (0, 0) :: bumpHead (bumpHead R)) := by
          unfold cfg_C cfg_C_id
          rw [hm, hb, encLeft_one_sep1 L', Nat.mul_zero,
              encRight_zero_sep0 ((0, 0) :: bumpHead (bumpHead R)),
              encRight_zero_sep0 (bumpHead (bumpHead R))]
          execute 6
        obtain ⟨cfg', h2, hsys⟩ := cfg_C_id_nonhalting L' 0 ((0, 0) :: bumpHead (bumpHead R))
        exact ⟨cfg', stepPlus_stepStar_stepPlus h1 h2, hsys⟩
      · refine ⟨cfg_A ((0, 0) :: bumpHead L') ((0, 0) :: bumpHead (bumpHead R)), ?_,
                ⟨.modeA, (0, 0) :: bumpHead L', (0, 0) :: bumpHead (bumpHead R), rfl⟩⟩
        unfold cfg_C cfg_A
        rw [hm, hb, encLeft_one_sep2 L', encLeft_zero_sep0 (bumpHead L'),
            encRight_zero_sep0 (bumpHead (bumpHead R))]
        execute 12
    · refine ⟨cfg_C ((a', b) :: L') (bumpHead (bumpHead R)), ?_,
              ⟨.modeC, (a', b) :: L', bumpHead (bumpHead R), rfl⟩⟩
      unfold cfg_C
      rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encLeft_head_tail a' b L']
      execute 8

private theorem mode_A_nil_R_nonhalting (L : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨a, bL⟩, L'⟩
  · refine ⟨cfg_A [(0, 0), (0, 0)] [(0, 0)], ?_, ⟨.modeA, [(0, 0), (0, 0)], [(0, 0)], rfl⟩⟩
    unfold cfg_A
    rw [encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 [], encRight_zero_sep0 []]
    execute 10
  · refine ⟨cfg_C ((a, bL) :: L') [], ?_, ⟨.modeC, (a, bL) :: L', [], rfl⟩⟩
    unfold cfg_A cfg_C
    rw [encLeft_head_tail a bL L']
    execute 6

private theorem mode_A_zero_R_nonhalting (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L ((0, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have h1 : (cfg_A L ((0, b) :: R')) [target_tm]⊢⁺ cfg_E0 (bumpHead L) R' := by
    unfold cfg_A cfg_E0
    rw [encRight_zero b R']
    execute 2
  obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting (bumpHead L) R'
  exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩

private theorem mode_A_two_R_nonhalting (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L ((2, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R' with _ | ⟨⟨d1, b1⟩, R''⟩
  · refine ⟨cfg_A ((1, 1) :: bumpHead L) [], ?_, ⟨.modeA, (1, 1) :: bumpHead L, [], rfl⟩⟩
    unfold cfg_A
    rw [encRight_two b [], encLeft_one_sep1 (bumpHead L)]
    execute 5
  · rcases d1 with _ | ⟨_ | d1'⟩
    · have h1 : (cfg_A L ((2, b) :: (0, b1) :: R'')) [target_tm]⊢⁺
          cfg_E0 ((0, 2) :: bumpHead L) R'' := by
        unfold cfg_A cfg_E0
        rw [encRight_two b ((0, b1) :: R''), encRight_zero b1 R'',
            encLeft_zero_sep2 (bumpHead L)]
        execute 14
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((0, 2) :: bumpHead L) R''
      exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩
    · refine ⟨cfg_A ((0, 0) :: (1, 1) :: bumpHead L) R'', ?_,
              ⟨.modeA, (0, 0) :: (1, 1) :: bumpHead L, R'', rfl⟩⟩
      unfold cfg_A
      rw [encRight_two b ((1, b1) :: R''), encRight_one b1 R'',
          encLeft_zero_sep0 ((1, 1) :: bumpHead L), encLeft_one_sep1 (bumpHead L)]
      execute 9
    · have h1 : (cfg_A L ((2, b) :: (d1' + 2, b1) :: R'')) [target_tm]⊢⁺
          cfg_E0 ((1, 1) :: bumpHead L) ((d1', 0) :: R'') := by
        unfold cfg_A cfg_E0
        rw [encRight_two b ((d1' + 2, b1) :: R''), encRight_succ (d1' + 1) b1 R'',
            encRight_succ d1' b1 R'', encRight_mod1 d1' b1 R'',
            encLeft_one_sep1 (bumpHead L)]
        execute 8
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((1, 1) :: bumpHead L) ((d1', 0) :: R'')
      exact ⟨cfg', stepPlus_trans h1 h2, hsys⟩

private def normStackL3 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: xs => (a, b % 3) :: normStackL3 xs

private def normStackR1 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (d, _) :: xs => (d, 0) :: normStackR1 xs

private theorem encLeft_normStackL3 (L : List (ℕ × ℕ)) :
    encLeft (normStackL3 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    simp only [normStackL3, encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normStackR1 (R : List (ℕ × ℕ)) :
    encRight (normStackR1 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    simp only [normStackR1, encRight_cons, Nat.mod_one, ih]

private theorem normStackL3_valid (L : List (ℕ × ℕ)) :
    ∀ p ∈ normStackL3 L, p.2 < 3 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons hd L' ih =>
    rcases hd with ⟨a, b⟩
    intro p hp
    simp only [normStackL3, List.mem_cons] at hp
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

private def ValidStack260 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ (m : StackMode) (L R : List (ℕ × ℕ)),
    cfg = evalStackCfg m L R ∧
    (∀ p ∈ L, p.2 < 3) ∧ (∀ p ∈ R, p.2 = 0)

private theorem validStack260_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack260 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_iff_validStack260 (cfg : Cfg (Fin 2) (Fin 6)) :
    IsInStackSystem cfg ↔ ValidStack260 cfg := by
  constructor
  · rintro ⟨m, L, R, rfl⟩
    refine ⟨m, normStackL3 L, normStackR1 R, ?_, normStackL3_valid L, normStackR1_valid R⟩
    cases m with
    | modeA =>
      dsimp only [evalStackCfg, cfg_A]
      rw [encLeft_normStackL3, encRight_normStackR1]
    | modeC =>
      dsimp only [evalStackCfg, cfg_C]
      rw [encLeft_normStackL3, encRight_normStackR1]
    | modeE0 =>
      dsimp only [evalStackCfg, cfg_E0]
      rw [encLeft_normStackL3, encRight_normStackR1]
  · exact validStack260_subset cfg

private theorem init_reaches_validStack260 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack260 cfg₀ := by
  refine ⟨cfg_A [(0, 0), (0, 0)] [(0, 0)], ?_,
          ⟨.modeA, [(0, 0), (0, 0)], [(0, 0)], rfl, by decide, by decide⟩⟩
  rw [init_nil]
  unfold cfg_A
  rw [encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 [], encRight_zero_sep0 []]
  execute 10

private theorem validStack260_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack260 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack260 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hplus, hsys | hhalt⟩ := stack_system_closed cfg (validStack260_subset cfg h)
  · exact ⟨cfg', hplus, Or.inl ((isInStackSystem_iff_validStack260 cfg').mp hsys)⟩
  · exact ⟨cfg', hplus, Or.inr hhalt⟩

-- ============================================================================
-- Section 7B: Safe Mode Shields, Turnaround Lemmas & Halting Preimages
-- ============================================================================

private theorem mode_C_peel2_step (a' b : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_C ((a' + 2, b) :: L') R) [target_tm]⊢⁺ cfg_C ((a', b) :: L') (bumpHead (bumpHead R)) := by
  unfold cfg_C
  rw [encLeft_succ (a' + 1) b L', encLeft_succ a' b L', encLeft_head_tail a' b L']
  execute 8

private theorem turnaround_A_nil_R_cons_L (a bL : ℕ) (L' : List (ℕ × ℕ)) :
    (cfg_A ((a, bL) :: L') []) [target_tm]⊢⁺ cfg_C ((a, bL) :: L') [] := by
  unfold cfg_A cfg_C
  rw [encLeft_head_tail a bL L']
  execute 6

private theorem turnaround_C_nil_L (R : List (ℕ × ℕ)) :
    (cfg_C [] R) [target_tm]⊢⁺ cfg_A [(0, 0), (0, 0)] (bumpHead (bumpHead R)) := by
  unfold cfg_C cfg_A
  rw [encLeft_zero_sep0 [(0, 0)], encLeft_zero_sep0 []]
  execute 10

private theorem mode_A_four_R_nonhalting (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L ((4, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  have h0 : (cfg_A L ((1 + 3, b) :: R')) [target_tm]⊢⁺
      cfg_E_gt ((0, 1) :: bumpHead L) ((1, 0) :: R') := by
    unfold cfg_A cfg_E_gt
    rw [encRight_succ (1 + 2) b R', encRight_succ (1 + 1) b R', encRight_succ 1 b R',
        encRight_mod1 1 b R', encLeft_zero_sep1 (bumpHead L)]
    execute 4
  rcases R' with _ | ⟨⟨d1, b1⟩, R''⟩
  · refine ⟨cfg_A ((1, 0) :: (0, 1) :: bumpHead L) [], stepPlus_trans h0 ?_,
            ⟨.modeA, (1, 0) :: (0, 1) :: bumpHead L, [], rfl⟩⟩
    unfold cfg_E_gt cfg_A
    rw [encRight_one 0 [], encLeft_one_sep0 ((0, 1) :: bumpHead L)]
    execute 3
  · rcases d1 with _ | ⟨_ | d1'⟩
    · have h1 : (cfg_E_gt ((0, 1) :: bumpHead L) ((1, 0) :: (0, b1) :: R'')) [target_tm]⊢⁺
          cfg_E0 ((0, 1) :: (0, 1) :: bumpHead L) R'' := by
        unfold cfg_E_gt cfg_E0
        rw [encRight_one 0 ((0, b1) :: R''), encRight_zero b1 R'',
            encLeft_zero_sep1 ((0, 1) :: bumpHead L)]
        execute 12
      obtain ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((0, 1) :: (0, 1) :: bumpHead L) R''
      exact ⟨cfg', stepPlus_trans h0 (stepPlus_trans h1 h2), hsys⟩
    · refine ⟨cfg_A ((0, 0) :: (1, 0) :: (0, 1) :: bumpHead L) R'', stepPlus_trans h0 ?_,
              ⟨.modeA, (0, 0) :: (1, 0) :: (0, 1) :: bumpHead L, R'', rfl⟩⟩
      unfold cfg_E_gt cfg_A
      rw [encRight_one 0 ((1, b1) :: R''), encRight_one b1 R'',
          encLeft_zero_sep0 ((1, 0) :: (0, 1) :: bumpHead L),
          encLeft_one_sep0 ((0, 1) :: bumpHead L)]
      execute 7
    · have h1 : (cfg_E_gt ((0, 1) :: bumpHead L) ((1, 0) :: (d1' + 2, b1) :: R'')) [target_tm]⊢⁺
          cfg_E0 ((1, 0) :: (0, 1) :: bumpHead L) ((d1', 0) :: R'') := by
        unfold cfg_E_gt cfg_E0
        rw [encRight_one 0 ((d1' + 2, b1) :: R''), encRight_succ (d1' + 1) b1 R'',
            encRight_succ d1' b1 R'', encRight_mod1 d1' b1 R'',
            encLeft_one_sep0 ((0, 1) :: bumpHead L)]
        execute 6
      obtain
        ⟨cfg', h2, hsys⟩ := cfg_E0_nonhalting ((1, 0) :: (0, 1) :: bumpHead L) ((d1', 0) :: R'')
      exact ⟨cfg', stepPlus_trans h0 (stepPlus_trans h1 h2), hsys⟩

private def SafeA260 (R : List (ℕ × ℕ)) : Prop :=
  R = [] ∨ (∃ b R', R = (0, b) :: R') ∨ (∃ b R', R = (2, b) :: R') ∨ (∃ b R', R = (4, b) :: R')

private theorem mode_A_safe_nonhalting (L R : List (ℕ × ℕ)) (hsafe : SafeA260 R) :
    ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases hsafe with rfl | ⟨b, R', rfl⟩ | ⟨b, R', rfl⟩ | ⟨b, R', rfl⟩
  · exact mode_A_nil_R_nonhalting L
  · exact mode_A_zero_R_nonhalting L b R'
  · exact mode_A_two_R_nonhalting L b R'
  · exact mode_A_four_R_nonhalting L b R'

private theorem mode_A_one_R_halt (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L ((1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft (bumpHead L), encRight R'⟩⟩, ?_, rfl⟩
  unfold cfg_A
  rw [encRight_one b R']
  execute 3

private theorem mode_A_three_R_halt (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_A L ((3, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_A L ((0 + 3, b) :: R')) [target_tm]⊢⁺
      cfg_E_gt ((0, 1) :: bumpHead L) ((0, 0) :: R') := by
    unfold cfg_A cfg_E_gt
    rw [encRight_succ (0 + 2) b R', encRight_succ (0 + 1) b R', encRight_succ 0 b R',
        encRight_mod1 0 b R', encLeft_zero_sep1 (bumpHead L)]
    execute 4
  have h2 : (cfg_E_gt ((0, 1) :: bumpHead L) ((0, 0) :: R')) [target_tm]⊢⁺
      ⟨some F, ⟨0, (0 : Fin 2) >> encLeft ((0, 1) :: bumpHead L), encRight R'⟩⟩ := by
    unfold cfg_E_gt
    rw [encRight_zero 0 R']
    execute 1
  exact ⟨_, stepPlus_trans h1 h2, rfl⟩

private theorem preimage_C_nil_L_nil_R_halt :
    ∃ cfg', ((cfg_C [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  have h1 : (cfg_C [] []) [target_tm]⊢⁺ cfg_A [(0, 0), (0, 0)] [(1, 0)] := turnaround_C_nil_L []
  obtain ⟨cfg', h2, hhalt⟩ := mode_A_one_R_halt [(0, 0), (0, 0)] 0 []
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩

private theorem counterexample_validStack260_modeA_one_halts :
    ValidStack260 (cfg_A [] [(1, 0)]) ∧
    ∃ cfg', ((cfg_A [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.modeA, [], [(1, 0)], rfl, by decide, by decide⟩, ?_⟩
  exact mode_A_one_R_halt [] 0 []

private theorem counterexample_validStack260_modeC_nil_halts :
    ValidStack260 (cfg_C [] []) ∧
    ∃ cfg', ((cfg_C [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.modeC, [], [], rfl, by decide, by decide⟩, preimage_C_nil_L_nil_R_halt⟩

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inr
    ⟨.modeE0, .modeA, (1, 0), id, (fun L => (0, 0) :: (0, 0) :: L), by intro s; dsimp; omega, ?_⟩
  intro z L R
  dsimp only [evalStackCfg, cfg_E0, cfg_A, id_eq]
  rw [encRight_one 0 (z :: R), encLeft_zero_sep0 ((0, 0) :: L), encLeft_zero_sep0 L]
  execute 5
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 3, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.modeA, .modeC, .modeE0], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE
