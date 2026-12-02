/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`.

Mixed-separator `(2, 3)` bounded-digit stack counter closed under 2-step peel
contractions (`d0_el_zero_two_steps`, `dl_e0_nil_two_steps`, `el_zero_two_steps`).
Sibling of `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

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
  | (a,
    b) :: L =>
      (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R) := rfl


private theorem encLeft_mod2 (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encLeft ((a, b % 2) :: L) := by
  simp only [encLeft_cons, Nat.mod_mod]

private theorem encLeft_zero_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((0, 0) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_zero_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((0, 1) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((1, 0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_one_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((1,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encLeft_cons_simp (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (1 : Fin 2) >> ((encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ a)) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod3 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 3) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep2 (R : List (ℕ × ℕ)) :
    encRight ((0,
      2) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep0 (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep1 (R : List (ℕ × ℕ)) :
    encRight ((1,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one_sep2 (R : List (ℕ × ℕ)) :
    encRight ((1,
      2) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_two_sep0 (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two_sep1 (R : List (ℕ × ℕ)) :
    encRight ((2,
      1) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 3)) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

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

@[simp] private theorem encLeft_bumpHead_head (L : List (ℕ × ℕ)) :
    (encLeft (bumpHead L)).head = 1 := by
  rw [← encLeft_cons_one]; exact Turing.ListBlank.head_cons _ _

@[simp] private theorem encLeft_bumpHead_tail (L : List (ℕ × ℕ)) :
    (encLeft (bumpHead L)).tail = encLeft L := by
  rw [← encLeft_cons_one]; exact Turing.ListBlank.tail_cons _ _

@[simp] private theorem encRight_bumpHead_head (R : List (ℕ × ℕ)) :
    (encRight (bumpHead R)).head = 1 := by
  rw [← encRight_cons_one]; exact Turing.ListBlank.head_cons _ _

@[simp] private theorem encRight_bumpHead_tail (R : List (ℕ × ℕ)) :
    (encRight (bumpHead R)).tail = encRight R := by
  rw [← encRight_cons_one]; exact Turing.ListBlank.tail_cons _ _

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    encLeft_bumpHead_head, encLeft_bumpHead_tail, encRight_bumpHead_head, encRight_bumpHead_tail,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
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

private def cfg_D0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_E0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_DL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{D}} (encRight R)

private def cfg_EL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{E}} (encRight R)

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_DR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> (encRight R)

private def cfg_AR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft ((0, 0) :: L)) {{A}}> (encRight R)

private inductive StackMode
  | D0
  | E0
  | DL
  | EL
  | BR
  | DR
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .D0, L, R => cfg_D0 L R
  | .E0, L, R => cfg_E0 L R
  | .DL, L, R => cfg_DL L R
  | .EL, L, R => cfg_EL L R
  | .BR, L, R => cfg_BR L R
  | .DR, L, R => cfg_DR L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

-- ============================================================================
-- Helper & Mode Closure Lemmas
-- ============================================================================

private theorem ar_closed : ∀ (d : ℕ) (c : ℕ) (R' L : List (ℕ × ℕ)),
    ∃ cfg', ((cfg_AR L ((d, c) :: R')) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
  | 0, c, R', L => by
    have hm := encRight_mod3 0 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine ⟨cfg_E0 ((1, 0) :: L) R', ?_,
        Or.inl ⟨.E0, (1, 0) :: L, R', rfl⟩⟩
      unfold cfg_AR cfg_E0
      rw [hm, hc, encRight_zero_sep0, encLeft_zero_sep0, encLeft_one_sep0]
      execute 1
    · refine ⟨cfg_DR ((0, 0) :: (1, 0) :: L) R', ?_,
        Or.inl ⟨.DR, (0, 0) :: (1, 0) :: L, R', rfl⟩⟩
      unfold cfg_AR cfg_DR
      rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_one_sep0]
      execute 3
    · refine ⟨cfg_D0 ((0, 0) :: (1, 0) :: L) R', ?_,
        Or.inl ⟨.D0, (0, 0) :: (1, 0) :: L, R', rfl⟩⟩
      unfold cfg_AR cfg_D0
      rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_one_sep0]
      execute 3
  | 1, c, R', L => by
    have hm := encRight_mod3 1 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine ⟨cfg_D0 ((0, 0) :: (0, 0) :: L) R', ?_,
        Or.inl ⟨.D0, (0, 0) :: (0, 0) :: L, R', rfl⟩⟩
      unfold cfg_AR cfg_D0
      rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0, encLeft_zero_sep0]
      execute 6
    · refine ⟨cfg_EL ((0, 0) :: (0, 0) :: L) ((0, 0) :: R'), ?_,
        Or.inl ⟨.EL, (0, 0) :: (0, 0) :: L, (0, 0) :: R', rfl⟩⟩
      unfold cfg_AR cfg_EL
      rw [hm, hc, encRight_one_sep1, encLeft_zero_sep0, encLeft_zero_sep0, encRight_zero_sep0]
      execute 7
    · refine ⟨cfg_EL ((0, 0) :: (0, 0) :: L) ((0, 1) :: R'), ?_,
        Or.inl ⟨.EL, (0, 0) :: (0, 0) :: L, (0, 1) :: R', rfl⟩⟩
      unfold cfg_AR cfg_EL
      rw [hm, hc, encRight_one_sep2, encLeft_zero_sep0, encLeft_zero_sep0, encRight_zero_sep1]
      execute 7
  | d + 2, c, R', L => by
    refine ⟨cfg_DR ((0, 0) :: (0, 0) :: L) ((d, c) :: R'), ?_,
      Or.inl ⟨.DR, (0, 0) :: (0, 0) :: L, (d, c) :: R', rfl⟩⟩
    unfold cfg_AR cfg_DR
    rw [encRight_succ (d + 1) c R', encRight_succ d c R', encRight_cons_simp d c R',
        encLeft_zero_sep0, encLeft_zero_sep0]
    execute 6

private theorem mode_D0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_EL L (bumpHead R), ?_, Or.inl ⟨.EL, L, bumpHead R, rfl⟩⟩
  unfold cfg_D0 cfg_EL
  execute 1

private theorem mode_E0_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_E0 L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
  · refine ⟨cfg_D0 ((0, 0) :: L) [], ?_, Or.inl ⟨.D0, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_E0 cfg_D0
    rw [encRight_nil, encLeft_zero_sep0]
    execute 2
  · have hm := encRight_mod3 0 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine ⟨cfg_BR ((1, 0) :: L) R', ?_, Or.inl ⟨.BR, (1, 0) :: L, R', rfl⟩⟩
      unfold cfg_E0 cfg_BR
      rw [hm, hc, encRight_zero_sep0, encLeft_one_sep0]
      execute 3
    · refine ⟨cfg_DL ((0, 0) :: L) (bumpHead (bumpHead R')), ?_,
        Or.inl ⟨.DL, (0, 0) :: L, bumpHead (bumpHead R'), rfl⟩⟩
      unfold cfg_E0 cfg_DL
      rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0]
      execute 5
    · refine ⟨cfg_DL ((0, 0) :: L) ((1, 0) :: R'), ?_, Or.inl ⟨.DL, (0, 0) :: L, (1, 0) :: R', rfl⟩⟩
      unfold cfg_E0 cfg_DL
      rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0, encRight_one_sep0]
      execute 5
  · have h1 : (cfg_E0 L ((d' + 1, c) :: R')) [target_tm]⊢⁺ cfg_AR L ((d', c) :: R') := by
      unfold cfg_E0 cfg_AR
      rw [encRight_succ d' c R', encRight_cons_simp d' c R', encLeft_zero_sep0]
      execute 2
    obtain ⟨cfg', h2, h3⟩ := ar_closed d' c R' L
    exact ⟨cfg', stepPlus_trans h1 h2, h3⟩

private theorem mode_DL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
  · exact mode_D0_closed [] R
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · rcases L' with _ | ⟨⟨_ | a2, b2⟩, L2⟩
      · refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_DL
        rw [hm, hb, encLeft_zero_sep0, encLeft_nil]
        execute 2
      · have hm2 := encLeft_mod2 0 b2 L2
        rcases mod2_cases b2 with hb2 | hb2
        · refine ⟨cfg_D0 L2 ((1, 0) :: R), ?_, Or.inl ⟨.D0, L2, (1, 0) :: R, rfl⟩⟩
          unfold cfg_DL cfg_D0
          rw [hm, hb, encLeft_zero_sep0, hm2, hb2, encLeft_zero_sep0, encRight_one_sep0]
          execute 3
        · refine ⟨cfg_E0 L2 ((2, 0) :: R), ?_, Or.inl ⟨.E0, L2, (2, 0) :: R, rfl⟩⟩
          unfold cfg_DL cfg_E0
          rw [hm, hb, encLeft_zero_sep0, hm2, hb2, encLeft_zero_sep1, encRight_two_sep0]
          execute 4
      · refine
          ⟨cfg_DL ((a2, b2) :: L2) ((1, 0) :: R), ?_, Or.inl
            ⟨.DL, (a2, b2) :: L2, (1, 0) :: R, rfl⟩⟩
        unfold cfg_DL
        rw [hm, hb, encLeft_zero_sep0, encLeft_succ a2 b2 L2, encLeft_cons_simp a2 b2 L2,
          encRight_one_sep0]
        execute 3
    · refine ⟨⟨some C, ⟨0, encLeft L', (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_DL
      rw [hm, hb, encLeft_zero_sep1]
      execute 2
  · refine ⟨cfg_E0 ((a', b) :: L') R, ?_, Or.inl ⟨.E0, (a', b) :: L', R, rfl⟩⟩
    unfold cfg_DL cfg_E0
    rw [encLeft_succ a' b L', encLeft_cons_simp a' b L']
    execute 2

private def pushZero (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (0, 0) :: R

private theorem el_peel_step (L' R : List (ℕ × ℕ)) (b : ℕ) (hb : b % 2 = 0) :
    ((cfg_EL ((0, b) :: L') R) [target_tm]⊢⁺ cfg_EL L' ((0, 0) :: R)) := by
  unfold cfg_EL
  rw [encLeft_mod2 0 b L', hb, encLeft_zero_sep0, encRight_zero_sep0]
  execute 2

private theorem el_peel_all (L' R : List (ℕ × ℕ)) (k : ℕ) :
    ((cfg_EL (pushZero^[k] L') R) [target_tm]⊢* cfg_EL L' (pushZero^[k] R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hstep : ((cfg_EL (pushZero^[k + 1] L') R) [target_tm]⊢⁺
                  cfg_EL (pushZero^[k] L') (pushZero R)) := by
      rw [Function.iterate_succ_apply']
      exact el_peel_step (pushZero^[k] L') R 0 rfl
    have hrest := ih (pushZero R)
    have hcomb := stepPlus_stepStar (stepPlus_stepStar_stepPlus hstep hrest)
    rw [Function.iterate_succ]
    exact hcomb

private theorem el_peel_all_step (L' R : List (ℕ × ℕ)) (b : ℕ) (hb : b % 2 = 0) (k : ℕ) :
    ((cfg_EL ((0, b) :: pushZero^[k] L') R) [target_tm]⊢⁺ cfg_EL L' (pushZero^[k] (pushZero R))) :=
      by
  have hstep : ((cfg_EL ((0, b) :: pushZero^[k] L') R) [target_tm]⊢⁺
                cfg_EL (pushZero^[k] L') (pushZero R)) := by
    exact el_peel_step (pushZero^[k] L') R b hb
  have hrest := el_peel_all L' (pushZero R) k
  exact stepPlus_stepStar_stepPlus hstep hrest

private theorem mode_EL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a'', b⟩, L'⟩
  · exact mode_E0_closed [] R
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine
        ⟨cfg_EL L' ((0, 0) :: R), el_peel_all_step L' R b hb 0, Or.inl ⟨.EL, L', (0, 0) :: R, rfl⟩⟩
    · refine ⟨cfg_E0 L' ((0, 0) :: R), ?_, Or.inl ⟨.E0, L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_EL cfg_E0
      rw [hm, hb, encLeft_zero_sep1, encRight_zero_sep0]
      execute 2
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · rcases L' with _ | ⟨⟨_ | a2, b2⟩, L2⟩
      · refine
          ⟨⟨some C,
            ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_EL
        rw [hm, hb, encLeft_one_sep0, encLeft_nil]
        execute 3
      · have hm2 := encLeft_mod2 0 b2 L2
        rcases mod2_cases b2 with hb2 | hb2
        · refine ⟨cfg_D0 L2 ((1, 1) :: R), ?_, Or.inl ⟨.D0, L2, (1, 1) :: R, rfl⟩⟩
          unfold cfg_EL cfg_D0
          rw [hm, hb, encLeft_one_sep0, hm2, hb2, encLeft_zero_sep0, encRight_one_sep1]
          execute 4
        · refine ⟨cfg_E0 L2 ((2, 1) :: R), ?_, Or.inl ⟨.E0, L2, (2, 1) :: R, rfl⟩⟩
          unfold cfg_EL cfg_E0
          rw [hm, hb, encLeft_one_sep0, hm2, hb2, encLeft_zero_sep1, encRight_two_sep1]
          execute 5
      · refine
          ⟨cfg_DL ((a2, b2) :: L2) ((1, 1) :: R), ?_, Or.inl
            ⟨.DL, (a2, b2) :: L2, (1, 1) :: R, rfl⟩⟩
        unfold cfg_EL cfg_DL
        rw [hm, hb, encLeft_one_sep0, encLeft_succ a2 b2 L2, encLeft_cons_simp a2 b2 L2,
          encRight_one_sep1]
        execute 4
    · refine
        ⟨⟨some C,
          ⟨0, encLeft L', (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_EL
      rw [hm, hb, encLeft_one_sep1]
      execute 3
  · refine ⟨cfg_DR ((0, 0) :: (a'', b) :: L') R, ?_, Or.inl ⟨.DR, (0, 0) :: (a'', b) :: L', R, rfl⟩⟩
    unfold cfg_EL cfg_DR
    rw [encLeft_succ (a'' + 1) b L', encLeft_succ a'' b L', encLeft_zero_sep0,
      encLeft_cons_simp a'' b L']
    execute 5

private theorem mode_BR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
  · rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
    · refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> default⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_BR
      rw [encLeft_nil, encRight_nil]
      execute 1
    · have hm := encLeft_mod2 0 b L'
      rcases mod2_cases b with hb | hb
      · refine ⟨cfg_D0 L' [(1, 0)], ?_, Or.inl ⟨.D0, L', [(1, 0)], rfl⟩⟩
        unfold cfg_BR cfg_D0
        rw [hm, hb, encLeft_zero_sep0, encRight_one_sep0, encRight_nil]
        execute 2
      · refine ⟨cfg_E0 L' [(2, 0)], ?_, Or.inl ⟨.E0, L', [(2, 0)], rfl⟩⟩
        unfold cfg_BR cfg_E0
        rw [hm, hb, encLeft_zero_sep1, encRight_two_sep0, encRight_nil]
        execute 3
    · refine ⟨cfg_DL ((a', b) :: L') [(1, 0)], ?_, Or.inl ⟨.DL, (a', b) :: L', [(1, 0)], rfl⟩⟩
      unfold cfg_BR cfg_DL
      rw [encLeft_succ a' b L', encLeft_cons_simp a' b L', encRight_one_sep0, encRight_nil]
      execute 2
  · have hm := encRight_mod3 0 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine ⟨cfg_E0 (bumpHead L) R', ?_, Or.inl ⟨.E0, bumpHead L, R', rfl⟩⟩
      unfold cfg_BR cfg_E0
      rw [hm, hc, encRight_zero_sep0]
      execute 1
    · refine ⟨cfg_DR ((0, 0) :: bumpHead L) R', ?_, Or.inl ⟨.DR, (0, 0) :: bumpHead L, R', rfl⟩⟩
      unfold cfg_BR cfg_DR
      rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0]
      execute 3
    · refine ⟨cfg_D0 ((0, 0) :: bumpHead L) R', ?_, Or.inl ⟨.D0, (0, 0) :: bumpHead L, R', rfl⟩⟩
      unfold cfg_BR cfg_D0
      rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0]
      execute 3
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        ((([1] : List (Fin 2)) ^ d') +> ((([0] : List (Fin 2)) ^ (1 + c % 3)) +> encRight R'))⟩⟩,
          ?_, Or.inr rfl⟩
      unfold cfg_BR
      rw [encLeft_nil, encRight_succ d' c R', encRight_cons_simp d' c R']
      execute 4
    · rcases d' with _ | d''
      · have hm := encRight_mod3 1 c R'
        rcases mod3_cases c with hc | hc | hc
        · refine
            ⟨cfg_D0 ((0, 0) :: (a, b) :: L') R', ?_, Or.inl ⟨.D0, (0, 0) :: (a, b) :: L', R', rfl⟩⟩
          unfold cfg_BR cfg_D0
          rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0, encLeft_cons_simp a b L']
          execute 6
        · refine ⟨cfg_EL ((0, 0) :: (a, b) :: L') ((0, 0) :: R'), ?_,
            Or.inl ⟨.EL, (0, 0) :: (a, b) :: L', (0, 0) :: R', rfl⟩⟩
          unfold cfg_BR cfg_EL
          rw [hm, hc, encRight_one_sep1, encLeft_zero_sep0, encLeft_cons_simp a b L',
            encRight_zero_sep0]
          execute 7
        · refine ⟨cfg_EL ((0, 0) :: (a, b) :: L') ((0, 1) :: R'), ?_,
            Or.inl ⟨.EL, (0, 0) :: (a, b) :: L', (0, 1) :: R', rfl⟩⟩
          unfold cfg_BR cfg_EL
          rw [hm, hc, encRight_one_sep2, encLeft_zero_sep0, encLeft_cons_simp a b L',
            encRight_zero_sep1]
          execute 7
      · refine ⟨cfg_DR ((0, 0) :: (a, b) :: L') ((d'', c) :: R'), ?_,
          Or.inl ⟨.DR, (0, 0) :: (a, b) :: L', (d'', c) :: R', rfl⟩⟩
        unfold cfg_BR cfg_DR
        rw [encRight_succ (d'' + 1) c R', encRight_succ d'' c R', encRight_cons_simp d'' c R',
            encLeft_zero_sep0, encLeft_cons_simp a b L']
        execute 6

private theorem mode_DR_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_DR L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
  · exact mode_D0_closed L []
  · have hm := encRight_mod3 0 c R'
    rcases mod3_cases c with hc | hc | hc
    · rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · refine
          ⟨⟨some C,
            ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R'⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_DR
        rw [hm, hc, encRight_zero_sep0, encLeft_nil]
        execute 2
      · refine
          ⟨cfg_DR ((0, 0) :: (a, b) :: L') R', ?_, Or.inl ⟨.DR, (0, 0) :: (a, b) :: L', R', rfl⟩⟩
        unfold cfg_DR
        rw [hm, hc, encRight_zero_sep0, encLeft_zero_sep0, encLeft_cons_simp a b L']
        execute 4
    · rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · refine
          ⟨⟨some C,
            ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R'⟩⟩,
              ?_, Or.inr rfl⟩
        unfold cfg_DR
        rw [hm, hc, encRight_zero_sep1, encLeft_nil]
        execute 2
      · refine
          ⟨cfg_D0 ((0, 0) :: (a, b) :: L') R', ?_, Or.inl ⟨.D0, (0, 0) :: (a, b) :: L', R', rfl⟩⟩
        unfold cfg_DR cfg_D0
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0, encLeft_cons_simp a b L']
        execute 4
    · rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · refine
          ⟨⟨some C,
            ⟨0, default,
              (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight
                R'⟩⟩, ?_, Or.inr rfl⟩
        unfold cfg_DR
        rw [hm, hc, encRight_zero_sep2, encLeft_nil]
        execute 2
      · refine ⟨cfg_EL ((0, 0) :: (a, b) :: L') ((0, 0) :: R'), ?_,
          Or.inl ⟨.EL, (0, 0) :: (a, b) :: L', (0, 0) :: R', rfl⟩⟩
        unfold cfg_DR cfg_EL
        rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0, encLeft_cons_simp a b L',
          encRight_zero_sep0]
        execute 5
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine
        ⟨⟨some C,
          ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encRight ((d', c) :: R')⟩⟩, ?_, Or.inr rfl⟩
      unfold cfg_DR
      rw [encRight_succ d' c R', encLeft_nil]
      execute 2
    · refine
        ⟨cfg_E0 ((a, b) :: L') ((d', c) :: R'), ?_, Or.inl ⟨.E0, (a, b) :: L', (d', c) :: R', rfl⟩⟩
      unfold cfg_DR cfg_E0
      rw [encRight_succ d' c R', encLeft_cons_simp a b L']
      execute 2

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | D0 => exact mode_D0_closed L R
  | E0 => exact mode_E0_closed L R
  | DL => exact mode_DL_closed L R
  | EL => exact mode_EL_closed L R
  | BR => exact mode_BR_closed L R
  | DR => exact mode_DR_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.BR, [(1, 0)], [(0, 0), (0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_BR
  rw [encLeft_one_sep0, encLeft_nil, encRight_zero_sep0, encRight_zero_sep0, encRight_nil]
  execute 20

-- ============================================================================
-- Audit Obligations for `IsStackCryptid`
-- ============================================================================

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) :
    (encRight ((d, b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1]; simp

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encLeft_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encLeft_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
    · rw [hb1, encLeft_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encLeft_head a' b' L''] at h1; contradiction
  · rw [encLeft_succ, encLeft_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod3] at h
    rcases mod3_cases b with hb0 | hb1 | hb2
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
    · rw [hb2, encRight_zero_sep2] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | D0 => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | E0 => exact ⟨E, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | DL => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | EL => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | DR => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7B: Step-Closed Left-Separator & Non-Empty `BR`/`DR` Invariant
-- ============================================================================

/-- Every block pushed onto `L` in `` (``) has even separator `b % 2 = 0`,
 eliminating both `b % 2 = 1` halting branches in `DL` and `EL`. -/
private def AllLeftSepZero : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, b) :: L => b % 2 = 0 ∧ AllLeftSepZero L

private theorem bumpHead_preserves_allLeftSepZero (L : List (ℕ × ℕ)) (hL : AllLeftSepZero L) :
    AllLeftSepZero (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨rfl, trivial⟩
  · exact hL

private theorem bumpHead_nonempty (L : List (ℕ × ℕ)) : bumpHead L ≠ [] := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩ <;> simp [bumpHead]

/-- Step-closed invariant for ``: `AllLeftSepZero L` and `L ≠ []` in `BR` and `DR`.
 This eliminates 8 of the 10 halting branches in the machine (all 6 halting branches
 in `BR` and `DR`, plus the `b % 2 = 1` halting branches in `DL` and `EL`). -/
private def Inv27 (m : StackMode) (L _R : List (ℕ × ℕ)) : Prop :=
  AllLeftSepZero L ∧ ((m = .BR ∨ m = .DR) → L ≠ [])

private theorem init_reaches_inv27 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR [(0, 0)] []) ∧ Inv27 .BR [(0, 0)] [] := by
  refine ⟨?_, ⟨⟨rfl, trivial⟩, fun _ => by simp⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg]
  unfold cfg_BR
  rw [encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_nil]
  execute 1

private theorem ar_closed_inv (d c : ℕ) (R' L : List (ℕ × ℕ)) (hL : AllLeftSepZero L) :
    ∃ m' L' R'', ((cfg_AR L ((d, c) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'') ∧
      Inv27 m' L' R'' := by
  rcases d with _ | _ | d'
  · have hm := encRight_mod3 0 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine ⟨.E0, (1, 0) :: L, R', ?_, ⟨⟨rfl, hL⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AR cfg_E0
      rw [hm, hc, encRight_zero_sep0, encLeft_zero_sep0, encLeft_one_sep0]
      execute 1
    · refine ⟨.DR, (0, 0) :: (1, 0) :: L, R', ?_, ⟨⟨rfl, rfl, hL⟩, fun _ => by simp⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AR cfg_DR
      rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_one_sep0]
      execute 3
    · refine
        ⟨.D0, (0, 0) :: (1, 0) :: L, R', ?_,
          ⟨⟨rfl, rfl, hL⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AR cfg_D0
      rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0, encLeft_zero_sep0, encLeft_one_sep0]
      execute 3
  · have hm := encRight_mod3 1 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine
        ⟨.D0, (0, 0) :: (0, 0) :: L, R', ?_,
          ⟨⟨rfl, rfl, hL⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AR cfg_D0
      rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0, encLeft_zero_sep0]
      execute 6
    · refine
        ⟨.EL, (0, 0) :: (0, 0) :: L, (0, 0) :: R', ?_,
          ⟨⟨rfl, rfl, hL⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AR cfg_EL
      rw [hm, hc, encRight_one_sep1, encLeft_zero_sep0, encLeft_zero_sep0, encRight_zero_sep0]
      execute 7
    · refine
        ⟨.EL, (0, 0) :: (0, 0) :: L, (0, 1) :: R', ?_,
          ⟨⟨rfl, rfl, hL⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_AR cfg_EL
      rw [hm, hc, encRight_one_sep2, encLeft_zero_sep0, encLeft_zero_sep0, encRight_zero_sep1]
      execute 7
  · refine ⟨.DR, (0, 0) :: (0, 0) :: L, (d', c) :: R', ?_, ⟨⟨rfl, rfl, hL⟩, fun _ => by simp⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_AR cfg_DR
    rw [encRight_succ (d' + 1) c R', encRight_succ d' c R', encRight_cons_simp d' c R',
        encLeft_zero_sep0, encLeft_zero_sep0]
    execute 6

/-- Mode `D0` is 100% halt-free and preserves `Inv27`. -/
private theorem mode_D0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv27 .D0 L R) :
    ∃ m' L' R', ((cfg_D0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv27 m' L' R' := by
  refine ⟨.EL, L, bumpHead R, ?_, ⟨hInv.1, by intro h; rcases h with h | h <;> cases h⟩⟩
  dsimp only [evalStackCfg]
  unfold cfg_D0 cfg_EL
  execute 1

/-- Mode `E0` is 100% halt-free and preserves `Inv27`. -/
private theorem mode_E0_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv27 .E0 L R) :
    ∃ m' L' R', ((cfg_E0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv27 m' L' R' := by
  rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
  · refine ⟨.D0, (0, 0) :: L, [], ?_, ⟨⟨rfl, hInv.1⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_E0 cfg_D0
    rw [encRight_nil, encLeft_zero_sep0]
    execute 2
  · have hm := encRight_mod3 0 c R'
    rcases mod3_cases c with hc | hc | hc
    · refine ⟨.BR, (1, 0) :: L, R', ?_, ⟨⟨rfl, hInv.1⟩, fun _ => by simp⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_E0 cfg_BR
      rw [hm, hc, encRight_zero_sep0, encLeft_one_sep0]
      execute 3
    · refine
        ⟨.DL, (0, 0) :: L, bumpHead (bumpHead R'), ?_,
          ⟨⟨rfl, hInv.1⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_E0 cfg_DL
      rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0]
      execute 5
    · refine
        ⟨.DL, (0, 0) :: L, (1, 0) :: R', ?_,
          ⟨⟨rfl, hInv.1⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_E0 cfg_DL
      rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0, encRight_one_sep0]
      execute 5
  · have h1 : (cfg_E0 L ((d' + 1, c) :: R')) [target_tm]⊢⁺ cfg_AR L ((d', c) :: R') := by
      unfold cfg_E0 cfg_AR
      rw [encRight_succ d' c R', encRight_cons_simp d' c R', encLeft_zero_sep0]
      execute 2
    obtain ⟨m', L', R'', h2, h3⟩ := ar_closed_inv d' c R' L hInv.1
    exact ⟨m', L', R'', stepPlus_trans h1 h2, h3⟩

/-- Under `Inv27`, Mode `BR` is 100% halt-free (both `L = []` halting branches are unreachable)
 and preserves `Inv27`. -/
private theorem mode_BR_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv27 .BR L R) :
    ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv27 m' L' R' := by
  have hLne : L ≠ [] := hInv.2 (Or.inl rfl)
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact False.elim (hLne rfl)
  · obtain ⟨hb0, hL'⟩ := hInv.1
    rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
    · rcases a with _ | a'
      · have hm := encLeft_mod2 0 b L'
        refine ⟨.D0, L', [(1, 0)], ?_, ⟨hL', by intro h; rcases h with h | h <;> cases h⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR cfg_D0
        rw [hm, hb0, encLeft_zero_sep0, encRight_one_sep0, encRight_nil]
        execute 2
      · refine
          ⟨.DL, (a', b) :: L', [(1, 0)], ?_,
            ⟨⟨hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR cfg_DL
        rw [encLeft_succ a' b L', encLeft_cons_simp a' b L', encRight_one_sep0, encRight_nil]
        execute 2
    · have hm := encRight_mod3 0 c R'
      rcases mod3_cases c with hc | hc | hc
      · refine
          ⟨.E0, bumpHead ((a, b) :: L'), R', ?_,
            ⟨bumpHead_preserves_allLeftSepZero ((a, b) :: L')
              ⟨hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR cfg_E0
        rw [hm, hc, encRight_zero_sep0]
        execute 1
      · refine
          ⟨.DR, (0, 0) :: bumpHead ((a, b) :: L'), R', ?_,
            ⟨⟨rfl, bumpHead_preserves_allLeftSepZero ((a, b) :: L') ⟨hb0, hL'⟩⟩, fun _ => by simp⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR cfg_DR
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0]
        execute 3
      · refine
          ⟨.D0, (0, 0) :: bumpHead ((a, b) :: L'), R', ?_,
            ⟨⟨rfl, bumpHead_preserves_allLeftSepZero ((a, b) :: L')
              ⟨hb0, hL'⟩⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR cfg_D0
        rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0]
        execute 3
    · rcases d' with _ | d''
      · have hm := encRight_mod3 1 c R'
        rcases mod3_cases c with hc | hc | hc
        · refine
            ⟨.D0, (0, 0) :: (a, b) :: L', R', ?_,
              ⟨⟨rfl, hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR cfg_D0
          rw [hm, hc, encRight_one_sep0, encLeft_zero_sep0, encLeft_cons_simp a b L']
          execute 6
        · refine
            ⟨.EL, (0, 0) :: (a, b) :: L', (0, 0) :: R', ?_,
              ⟨⟨rfl, hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR cfg_EL
          rw [hm, hc, encRight_one_sep1, encLeft_zero_sep0, encLeft_cons_simp a b L',
            encRight_zero_sep0]
          execute 7
        · refine
            ⟨.EL, (0, 0) :: (a, b) :: L', (0, 1) :: R', ?_,
              ⟨⟨rfl, hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
          dsimp only [evalStackCfg]
          unfold cfg_BR cfg_EL
          rw [hm, hc, encRight_one_sep2, encLeft_zero_sep0, encLeft_cons_simp a b L',
            encRight_zero_sep1]
          execute 7
      · refine
          ⟨.DR, (0, 0) :: (a, b) :: L', (d'', c) :: R', ?_, ⟨⟨rfl, hb0, hL'⟩, fun _ => by simp⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_BR cfg_DR
        rw [encRight_succ (d'' + 1) c R', encRight_succ d'' c R', encRight_cons_simp d'' c R',
            encLeft_zero_sep0, encLeft_cons_simp a b L']
        execute 6

/-- Under `Inv27`, Mode `DR` is 100% halt-free (all 4 `L = []` halting branches are unreachable)
 and preserves `Inv27`. -/
private theorem mode_DR_nonhalting_of_inv (L R : List (ℕ × ℕ)) (hInv : Inv27 .DR L R) :
    ∃ m' L' R', ((cfg_DR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv27 m' L' R' := by
  have hLne : L ≠ [] := hInv.2 (Or.inr rfl)
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact False.elim (hLne rfl)
  · obtain ⟨hb0, hL'⟩ := hInv.1
    rcases R with _ | ⟨⟨_ | d', c⟩, R'⟩
    · exact mode_D0_nonhalting_of_inv ((a, b) :: L') []
        ⟨⟨hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩
    · have hm := encRight_mod3 0 c R'
      rcases mod3_cases c with hc | hc | hc
      · refine ⟨.DR, (0, 0) :: (a, b) :: L', R', ?_, ⟨⟨rfl, hb0, hL'⟩, fun _ => by simp⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_DR
        rw [hm, hc, encRight_zero_sep0, encLeft_zero_sep0, encLeft_cons_simp a b L']
        execute 4
      · refine
          ⟨.D0, (0, 0) :: (a, b) :: L', R', ?_,
            ⟨⟨rfl, hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_DR cfg_D0
        rw [hm, hc, encRight_zero_sep1, encLeft_zero_sep0, encLeft_cons_simp a b L']
        execute 4
      · refine
          ⟨.EL, (0, 0) :: (a, b) :: L', (0, 0) :: R', ?_,
            ⟨⟨rfl, hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
        dsimp only [evalStackCfg]
        unfold cfg_DR cfg_EL
        rw [hm, hc, encRight_zero_sep2, encLeft_zero_sep0, encLeft_cons_simp a b L',
          encRight_zero_sep0]
        execute 5
    · refine
        ⟨.E0, (a, b) :: L', (d', c) :: R', ?_,
          ⟨⟨hb0, hL'⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
      dsimp only [evalStackCfg]
      unfold cfg_DR cfg_E0
      rw [encRight_succ d' c R', encLeft_cons_simp a b L']
      execute 2

/-- 2-step `D0 → EL → EL` contraction when `L` begins with `(0, b)` (`b % 2 = 0`). -/
private theorem d0_el_zero_two_steps (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 2 = 0) :
    ((cfg_D0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_EL L ((0, 0) :: bumpHead R)) := by
  have h1 : ((cfg_D0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_EL ((0, b) :: L) (bumpHead R)) := by
    unfold cfg_D0 cfg_EL; execute 1
  have h2 : ((cfg_EL ((0, b) :: L) (bumpHead R)) [target_tm]⊢⁺ cfg_EL L ((0,
    0) :: bumpHead R)) := by
    unfold cfg_EL
    rw [encLeft_mod2 0 b L, hb, encLeft_zero_sep0, encRight_zero_sep0]
    execute 2
  exact stepPlus_trans h1 h2

/-- 2-step `DL → E0 → D0` contraction on empty `R = []` when `a ≥ 1`. -/
private theorem dl_e0_nil_two_steps (a b : ℕ) (L : List (ℕ × ℕ)) :
    ((cfg_DL ((a + 1, b) :: L) []) [target_tm]⊢⁺ cfg_D0 ((0, 0) :: (a, b) :: L) []) := by
  have h1 : ((cfg_DL ((a + 1, b) :: L) []) [target_tm]⊢⁺ cfg_E0 ((a, b) :: L) []) := by
    unfold cfg_DL cfg_E0
    rw [encLeft_succ a b L, encLeft_cons_simp a b L]
    execute 2
  have h2 : ((cfg_E0 ((a, b) :: L) []) [target_tm]⊢⁺ cfg_D0 ((0, 0) :: (a, b) :: L) []) := by
    unfold cfg_E0 cfg_D0
    rw [encRight_nil, encLeft_zero_sep0]
    execute 2
  exact stepPlus_trans h1 h2

/-- 2-step `EL` zero-drain contraction across two `(0, b)` blocks with `b % 2 = 0`. -/
private theorem el_zero_two_steps (b1 b2 : ℕ) (L R : List (ℕ × ℕ)) (hb1 : b1 % 2 = 0) (hb2 : b2 % 2
  = 0) :
    ((cfg_EL ((0, b1) :: (0, b2) :: L) R) [target_tm]⊢⁺ cfg_EL L ((0, 0) :: (0, 0) :: R)) := by
  have h1 : ((cfg_EL ((0, b1) :: (0, b2) :: L) R) [target_tm]⊢⁺ cfg_EL ((0, b2) :: L) ((0,
    0) :: R)) := by
    unfold cfg_EL
    rw [encLeft_mod2 0 b1 ((0, b2) :: L), hb1, encLeft_zero_sep0, encRight_zero_sep0]
    execute 2
  have h2 : ((cfg_EL ((0, b2) :: L) ((0, 0) :: R)) [target_tm]⊢⁺ cfg_EL L ((0, 0) :: (0,
    0) :: R)) := by
    unfold cfg_EL
    rw [encLeft_mod2 0 b2 L, hb2, encLeft_zero_sep0, encRight_zero_sep0]
    execute 2
  exact stepPlus_trans h1 h2

-- ============================================================================
-- Section 7C: Safe `DL`/`EL` Closures, `ValidStack27` & Halting Preimages
-- ============================================================================

/-- Under `Inv27`, `cfg_DL [] R` is non-halting and preserves `Inv27`. -/
private theorem mode_DL_nil_nonhalting_of_inv (R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_DL [] R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv27 m' L' R' :=
  mode_D0_nonhalting_of_inv [] R ⟨trivial, by intro h; rcases h with h | h <;> cases h⟩

/-- Under `Inv27`, `cfg_DL ((0, b) :: (a2, b2) :: L2) R` is non-halting and preserves `Inv27`. -/
private theorem mode_DL_zero_cons_nonhalting_of_inv (b a2 b2 : ℕ) (L2 R : List (ℕ × ℕ))
    (hInv : Inv27 .DL ((0, b) :: (a2, b2) :: L2) R) :
    ∃ m' L' R', ((cfg_DL ((0, b) :: (a2, b2) :: L2) R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      Inv27 m' L' R' := by
  obtain ⟨⟨hb, hb2, hL2⟩, _⟩ := hInv
  have hm := encLeft_mod2 0 b ((a2, b2) :: L2)
  rcases a2 with _ | a2'
  · have hm2 := encLeft_mod2 0 b2 L2
    refine ⟨.D0, L2, (1, 0) :: R, ?_, ⟨hL2, by intro h; rcases h with h | h <;> cases h⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_DL cfg_D0
    rw [hm, hb, encLeft_zero_sep0, hm2, hb2, encLeft_zero_sep0, encRight_one_sep0]
    execute 3
  · refine ⟨.DL, (a2', b2) :: L2, (1, 0) :: R, ?_,
      ⟨⟨hb2, hL2⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_DL
    rw [hm, hb, encLeft_zero_sep0, encLeft_succ a2' b2 L2, encLeft_cons_simp a2' b2 L2,
      encRight_one_sep0]
    execute 3

/-- Under `Inv27`, `cfg_DL ((a + 1, b) :: L') R` is non-halting and preserves `Inv27`. -/
private theorem mode_DL_succ_nonhalting_of_inv (a b : ℕ) (L' R : List (ℕ × ℕ))
    (hInv : Inv27 .DL ((a + 1, b) :: L') R) :
    ∃ m' L'' R', ((cfg_DL ((a + 1, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧
      Inv27 m' L'' R' := by
  refine ⟨.E0, (a, b) :: L', R, ?_, ⟨hInv.1, by intro h; rcases h with h | h <;> cases h⟩⟩
  dsimp only [evalStackCfg]
  unfold cfg_DL cfg_E0
  rw [encLeft_succ a b L', encLeft_cons_simp a b L']
  execute 2

/-- Under `Inv27`, `cfg_EL [] R` is non-halting and preserves `Inv27`. -/
private theorem mode_EL_nil_nonhalting_of_inv (R : List (ℕ × ℕ)) :
    ∃ m' L' R', ((cfg_EL [] R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv27 m' L' R' :=
  mode_E0_nonhalting_of_inv [] R ⟨trivial, by intro h; rcases h with h | h <;> cases h⟩

/-- Under `Inv27`, `cfg_EL ((0, b) :: L') R` is non-halting and preserves `Inv27`. -/
private theorem mode_EL_zero_nonhalting_of_inv (b : ℕ) (L' R : List (ℕ × ℕ))
    (hInv : Inv27 .EL ((0, b) :: L') R) :
    ∃ m' L'' R', ((cfg_EL ((0, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧
      Inv27 m' L'' R' := by
  obtain ⟨⟨hb, hL'⟩, _⟩ := hInv
  exact ⟨.EL, L', (0, 0) :: R, el_peel_step L' R b hb,
    ⟨hL', by intro h; rcases h with h | h <;> cases h⟩⟩

/-- Under `Inv27`, `cfg_EL ((1, b) :: (a2, b2) :: L2) R` is non-halting and preserves `Inv27`. -/
private theorem mode_EL_one_cons_nonhalting_of_inv (b a2 b2 : ℕ) (L2 R : List (ℕ × ℕ))
    (hInv : Inv27 .EL ((1, b) :: (a2, b2) :: L2) R) :
    ∃ m' L' R', ((cfg_EL ((1, b) :: (a2, b2) :: L2) R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧
      Inv27 m' L' R' := by
  obtain ⟨⟨hb, hb2, hL2⟩, _⟩ := hInv
  have hm := encLeft_mod2 1 b ((a2, b2) :: L2)
  rcases a2 with _ | a2'
  · have hm2 := encLeft_mod2 0 b2 L2
    refine ⟨.D0, L2, (1, 1) :: R, ?_, ⟨hL2, by intro h; rcases h with h | h <;> cases h⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_EL cfg_D0
    rw [hm, hb, encLeft_one_sep0, hm2, hb2, encLeft_zero_sep0, encRight_one_sep1]
    execute 4
  · refine ⟨.DL, (a2', b2) :: L2, (1, 1) :: R, ?_,
      ⟨⟨hb2, hL2⟩, by intro h; rcases h with h | h <;> cases h⟩⟩
    dsimp only [evalStackCfg]
    unfold cfg_EL cfg_DL
    rw [hm, hb, encLeft_one_sep0, encLeft_succ a2' b2 L2, encLeft_cons_simp a2' b2 L2,
      encRight_one_sep1]
    execute 4

/-- Under `Inv27`, `cfg_EL ((a + 2, b) :: L') R` is non-halting and preserves `Inv27`. -/
private theorem mode_EL_add2_nonhalting_of_inv (a b : ℕ) (L' R : List (ℕ × ℕ))
    (hInv : Inv27 .EL ((a + 2, b) :: L') R) :
    ∃ m' L'' R', ((cfg_EL ((a + 2, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧
      Inv27 m' L'' R' := by
  refine ⟨.DR, (0, 0) :: (a, b) :: L', R, ?_, ⟨⟨rfl, hInv.1⟩, fun _ => by simp⟩⟩
  dsimp only [evalStackCfg]
  unfold cfg_EL cfg_DR
  rw [encLeft_succ (a + 1) b L', encLeft_succ a b L', encLeft_zero_sep0, encLeft_cons_simp a b L']
  execute 5

/-- Configuration-level step-closed stack invariant for ``. -/
private def ValidStack27 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, Inv27 m L R ∧ cfg = evalStackCfg m L R

private theorem init_reaches_validStack27 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack27 cfg₀ :=
  ⟨evalStackCfg .BR [(0, 0)] [], init_reaches_inv27.1,
    ⟨.BR, [(0, 0)], [], init_reaches_inv27.2, rfl⟩⟩

private theorem validStack27_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack27 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack27 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, hInv, rfl⟩
  cases m with
  | D0 =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_D0_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | E0 =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_E0_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | BR =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_BR_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | DR =>
    obtain ⟨m', L', R', hstep, hInv'⟩ := mode_DR_nonhalting_of_inv L R hInv
    exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
  | DL =>
    rcases L with _ | ⟨⟨_ | a', b⟩, L'⟩
    · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_DL_nil_nonhalting_of_inv R
      exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
    · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
      · obtain ⟨hb, _⟩ := hInv.1
        have hm := encLeft_mod2 0 b []
        refine ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        dsimp only [evalStackCfg]
        unfold cfg_DL
        rw [hm, hb, encLeft_zero_sep0, encLeft_nil]
        execute 2
      · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_DL_zero_cons_nonhalting_of_inv b a2 b2 L2 R hInv
        exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
    · obtain ⟨m', L'', R', hstep, hInv'⟩ := mode_DL_succ_nonhalting_of_inv a' b L' R hInv
      exact ⟨evalStackCfg m' L'' R', hstep, Or.inl ⟨m', L'', R', hInv', rfl⟩⟩
  | EL =>
    rcases L with _ | ⟨⟨_ | _ | a'', b⟩, L'⟩
    · obtain ⟨m', L', R', hstep, hInv'⟩ := mode_EL_nil_nonhalting_of_inv R
      exact ⟨evalStackCfg m' L' R', hstep, Or.inl ⟨m', L', R', hInv', rfl⟩⟩
    · obtain ⟨m', L'', R', hstep, hInv'⟩ := mode_EL_zero_nonhalting_of_inv b L' R hInv
      exact ⟨evalStackCfg m' L'' R', hstep, Or.inl ⟨m', L'', R', hInv', rfl⟩⟩
    · rcases L' with _ | ⟨⟨a2, b2⟩, L2⟩
      · obtain ⟨hb, _⟩ := hInv.1
        have hm := encLeft_mod2 1 b []
        refine
          ⟨⟨some C,
            ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, Or.inr rfl⟩
        dsimp only [evalStackCfg]
        unfold cfg_EL
        rw [hm, hb, encLeft_one_sep0, encLeft_nil]
        execute 3
      · obtain ⟨m', L'', R', hstep, hInv'⟩ := mode_EL_one_cons_nonhalting_of_inv b a2 b2 L2 R hInv
        exact ⟨evalStackCfg m' L'' R', hstep, Or.inl ⟨m', L'', R', hInv', rfl⟩⟩
    · obtain ⟨m', L'', R', hstep, hInv'⟩ := mode_EL_add2_nonhalting_of_inv a'' b L' R hInv
      exact ⟨evalStackCfg m' L'' R', hstep, Or.inl ⟨m', L'', R', hInv', rfl⟩⟩

/-- Explicit halting `ValidStack27` family in Mode `DL`: `cfg_DL [(0, 0)] R` halts in 2 steps. -/
private theorem validStack27_halt_DL_zero_singleton (R : List (ℕ × ℕ)) :
    ValidStack27 (cfg_DL [(0, 0)] R) ∧
    ∃ cfg_halt, ((cfg_DL [(0, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  refine ⟨⟨.DL, [(0, 0)], R, ⟨⟨rfl, trivial⟩, by intro h; rcases h with h | h <;> cases h⟩, rfl⟩,
    ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩⟩
  unfold cfg_DL
  rw [encLeft_zero_sep0, encLeft_nil]
  execute 2

/-- Explicit halting `ValidStack27` family in Mode `EL`: `cfg_EL [(1, 0)] R` halts in 3 steps. -/
private theorem validStack27_halt_EL_one_singleton (R : List (ℕ × ℕ)) :
    ValidStack27 (cfg_EL [(1, 0)] R) ∧
    ∃ cfg_halt, ((cfg_EL [(1, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  refine ⟨⟨.EL, [(1, 0)], R, ⟨⟨rfl, trivial⟩, by intro h; rcases h with h | h <;> cases h⟩, rfl⟩,
    ⟨⟨some C, ⟨0, default, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R⟩⟩, ?_, rfl⟩⟩
  unfold cfg_EL
  rw [encLeft_one_sep0, encLeft_nil]
  execute 3

/-- Multi-step halting preimage in `ValidStack27`: `cfg_D0 [(1, 0)] R` steps to `cfg_EL [(1, 0)]
  (bumpHead R)` and halts. -/
private theorem validStack27_halt_D0_one_singleton (R : List (ℕ × ℕ)) :
    ValidStack27 (cfg_D0 [(1, 0)] R) ∧
    ∃ cfg_halt, ((cfg_D0 [(1, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_D0 [(1, 0)] R) [target_tm]⊢⁺ cfg_EL [(1, 0)] (bumpHead R) := by
    unfold cfg_D0 cfg_EL; execute 1
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack27_halt_EL_one_singleton (bumpHead R)
  exact ⟨⟨.D0, [(1, 0)], R, ⟨⟨rfl, trivial⟩, by intro h; rcases h with h | h <;> cases h⟩, rfl⟩,
    cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack27`: `cfg_BR [(1, 0)] []` steps to `cfg_DL [(0, 0)]
  [(1, 0)]` and halts. -/
private theorem validStack27_halt_BR_one_singleton_nil :
    ValidStack27 (cfg_BR [(1, 0)] []) ∧
    ∃ cfg_halt, ((cfg_BR [(1, 0)] []) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 : (cfg_BR [(1, 0)] []) [target_tm]⊢⁺ cfg_DL [(0, 0)] [(1, 0)] := by
    unfold cfg_BR cfg_DL
    rw [encLeft_succ 0 0 [], encLeft_cons_simp 0 0 [], encRight_one_sep0, encRight_nil]
    execute 2
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack27_halt_DL_zero_singleton [(1, 0)]
  exact ⟨⟨.BR, [(1, 0)], [], ⟨⟨rfl, trivial⟩, fun _ => by simp⟩, rfl⟩,
    cfg_halt, stepPlus_trans h1 h2, hnone⟩

/-- Multi-step halting preimage in `ValidStack27`: `cfg_EL [(0, 0), (1, 0)] R` drains `(0, 0)` to
 `cfg_EL [(1, 0)] ((0, 0) :: R)` and halts. -/
private theorem validStack27_halt_EL_zero_one (R : List (ℕ × ℕ)) :
    ValidStack27 (cfg_EL [(0, 0), (1, 0)] R) ∧
    ∃ cfg_halt, ((cfg_EL [(0, 0), (1, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧
      (step target_tm cfg_halt).isNone := by
  have h1 := el_peel_step [(1, 0)] R 0 rfl
  obtain ⟨_, cfg_halt, h2, hnone⟩ := validStack27_halt_EL_one_singleton ((0, 0) :: R)
  exact
    ⟨⟨.EL, [(0, 0), (1, 0)], R,
      ⟨⟨rfl, rfl, trivial⟩, by intro h; rcases h with h | h <;> cases h⟩, rfl⟩,
    cfg_halt, stepPlus_trans h1 h2, hnone⟩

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
  refine Or.inr ⟨.E0, .BR, (0, 0), id, fun L => (1, 0) :: L, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_E0 cfg_BR
  rw [encRight_zero_sep0 (z :: R), encLeft_one_sep0 L]
  execute 3

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 3, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.D0, .E0, .DL, .EL, .BR, .DR], by decide, ?_⟩,
    valid_stack_modes,
    fun cfg => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩
  intro m; cases m <;> decide

end BusyBeaver.M_1RB1RE_1LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA
