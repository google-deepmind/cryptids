/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`.

In the **Quadratic / Exponential Stack-Ladder** family, the machine reduces to a 5-mode (`BR`,
`D0`, `CL`, `AL`, `C0`) asymmetric `(1, 2)`-separator stack system (`0`-separators on the left,
`00`-separators on the right) closed across single-`1` vs multi-`1` block collapses.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB"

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
  | 3, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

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
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (2 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (2 + b % 1)) +> encRight R) := rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, multiStep_zero]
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

private def cfg_BR (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_D0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, encRight R⟩⟩

private def cfg_CL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_AL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_C0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> encLeft L) <{{C}} (encRight R)

private inductive StackMode
  | BR
  | D0
  | CL
  | AL
  | C0

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => cfg_BR L R
  | .D0, L, R => cfg_D0 L R
  | .CL, L, R => cfg_CL L R
  | .AL, L, R => cfg_AL L R
  | .C0, L, R => cfg_C0 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

@[simp] private theorem bumpHead_nil : bumpHead [] = [(0, 0)] := rfl
@[simp] private theorem bumpHead_cons (a b : ℕ) (L : List (ℕ × ℕ)) : bumpHead ((a,
  b) :: L) = (a + 1, b) :: L := rfl

private def bumpN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | n + 1, L => bumpN n (bumpHead L)

@[simp] private theorem bumpN_zero (L : List (ℕ × ℕ)) : bumpN 0 L = L := rfl
@[simp] private theorem bumpN_succ (n : ℕ) (L : List (ℕ × ℕ)) : bumpN (n + 1) L = bumpN n (bumpHead
  L) := rfl

@[simp] private theorem bumpN_cons (n a b : ℕ) (L : List (ℕ × ℕ)) :
    bumpN n ((a, b) :: L) = (a + n, b) :: L := by
  induction n generalizing a with
  | zero => simp [bumpN]
  | succ n ih =>
    simp only [bumpN, bumpHead, ih]
    ring_nf

@[simp] private theorem bumpN_nil (n : ℕ) : bumpN (n + 1) [] = [(n, 0)] := by
  simp only [bumpN, bumpHead, bumpN_cons, Nat.zero_add]

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  simp [encLeft_cons, Nat.mod_one]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem one_cons_encLeft (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · simp [bumpHead]
  · exact (encLeft_succ a b L').symm

private theorem encRight_zero (b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((0, b) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  simp [encRight_cons, Nat.mod_one]

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem one_cons_encRight (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpHead]
  · exact (encRight_succ d b R').symm

private theorem encRight_pow (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R)) := by
  induction d with
  | zero =>
    simp only [pow_zero_list, listblank_append_nil]
    exact encRight_zero b R
  | succ d ih =>
    rw [encRight_succ, ih]
    rfl

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a,
  b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d,
  b) :: R)).head = 1 := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1]; simp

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

private theorem audit_encRight_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp at h1
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem step_B_one_any (X Z : ListBlank (Fin 2)) :
    (X {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute 5

private theorem step_B_one (X Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> Z)) :=
  step_B_one_any ((1 : Fin 2) >> X) Z

private theorem step_B_absorb_end (X Z : ListBlank (Fin 2)) :
    (X {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> X) {{B}}> Z) := by
  execute 3

private theorem absorb_B_single_zero_any (n : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)),
    ((encLeft L) {{B}}> ((([1] : List (Fin 2)) ^ (n + 2)) +> ((0 : Fin 2) >> Z))) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: bumpN n L)) {{B}}> Z) := by
  induction n with
  | zero =>
    intro L Z
    simp only [Nat.zero_add, bumpN_zero]
    rw [encLeft_succ 0 0 L, encLeft_zero 0 L]
    exact step_B_absorb_end (encLeft L) Z
  | succ n ih =>
    intro L Z
    have hpow1 : ((([1] : List (Fin 2)) ^ (n + 1 + 2)) +> ((0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +>
          ((0 : Fin 2) >> Z)) := by
      have hp : n + 1 + 2 = 3 + n := by ring
      rw [hp, list_pow_add, listblank_append_right_assoc]
      rfl
    have hpow2 : ((([1] : List (Fin 2)) ^ (n + 2)) +> ((0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> Z)) := by
      have hp : n + 2 = 2 + n := by ring
      rw [hp, list_pow_add, listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 := step_B_one_any (encLeft L) ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> Z))
    rw [one_cons_encLeft L, ← hpow2] at h1
    have h2 := ih (bumpHead L) Z
    rw [← bumpN_succ n L] at h2
    exact stepPlus_trans h1 h2

private theorem absorb_B_single_zero (n : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((encLeft (bumpHead L)) {{B}}> ((([1] : List (Fin 2)) ^ (n + 2)) +>
      ((0 : Fin 2) >> Z))) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: bumpN (n + 1) L)) {{B}}> Z) := by
  rw [bumpN_succ]
  exact absorb_B_single_zero_any n (bumpHead L) Z

private theorem step_B_two (X Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> Z)) :=
      by
  execute 10

private theorem step_A_two (X Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> X) <{{A}} Z) [target_tm]⊢⁺
    (X <{{A}} ((1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute 2

private theorem roundtrip_A (m : ℕ) : ∀ (X Y : ListBlank (Fin 2)),
    (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Y)))) [target_tm]⊢⁺
    (X <{{A}} ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Y))) := by
  induction m with
  | zero =>
    intro X Y
    simp only [Nat.mul_zero, pow_zero_list, listblank_append_nil]
    execute 8
  | succ m ih =>
    intro X Y
    have hpow : ∀ Z : ListBlank (Fin 2),
        ((([1] : List (Fin 2)) ^ (2 * (m + 1))) +> Z) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * m)) +> Z) := by
      intro Z
      rw [Nat.mul_succ, Nat.add_comm (2 * m) 2, list_pow_add, listblank_append_right_assoc]
      rfl
    rw [hpow, hpow]
    have h1 := step_B_two X ((([1] : List (Fin 2)) ^ (2 * m)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Y))
    have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> X) Y
    have h3 :=
      step_A_two X ((([1] : List (Fin 2)) ^ (2 * m)) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Y))
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_BR_one (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_BR L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL ((1, 0) :: L) (bumpHead R') := by
  unfold cfg_BR cfg_CL
  rw [encRight_succ, encRight_zero, encLeft_succ, encLeft_zero, ← one_cons_encRight]
  execute 4

private theorem step_BR_two (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_BR L ((2, b) :: R')) [target_tm]⊢⁺ cfg_CL ((0, 0) :: L) ((0, 0) :: R') := by
  unfold cfg_BR cfg_CL
  rw [encRight_succ 1 b, encRight_succ 0 b, encRight_zero, encRight_zero, encLeft_zero]
  execute 3

private theorem step_BR_add_three (d b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_BR L ((d + 3, b) :: R')) [target_tm]⊢⁺ cfg_AL ((1, 0) :: L) ((d, 0) :: R') := by
  unfold cfg_BR cfg_AL
  rw [encRight_succ (d + 2) b, encRight_succ (d + 1) b, encLeft_succ, encLeft_zero]
  have hdb : encRight ((d + 1, b) :: R') = (1 : Fin 2) >> encRight ((d, 0) :: R') := by
    rw [encRight_succ, encRight_cons, encRight_cons]
    simp [Nat.mod_one]
  rw [hdb]
  execute 2

private theorem step_CL_nil (R : List (ℕ × ℕ)) :
    (cfg_CL [] R) [target_tm]⊢⁺ cfg_D0 [(0, 0)] R := by
  unfold cfg_CL cfg_D0; rw [encLeft_zero]; execute 4

private theorem step_CL_zero (b : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_CL ((0, b) :: L') R) [target_tm]⊢⁺ cfg_BR (bumpHead L') (bumpHead R) := by
  unfold cfg_CL cfg_BR
  rw [encLeft_zero, ← one_cons_encLeft, ← one_cons_encRight]
  execute 2

private theorem step_CL_succ (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_CL ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L') (bumpHead R) := by
  unfold cfg_CL cfg_AL
  rw [encLeft_succ, ← one_cons_encRight]
  execute 1

private theorem step_AL_zero (b : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_AL ((0, b) :: L') R) [target_tm]⊢⁺ cfg_C0 L' (bumpHead R) := by
  unfold cfg_AL cfg_C0
  rw [encLeft_zero, ← one_cons_encRight]
  execute 1

private theorem step_AL_succ (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    (cfg_AL ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L') (bumpHead R) := by
  unfold cfg_AL cfg_CL
  rw [encLeft_succ, ← one_cons_encRight]
  execute 1

private theorem step_C0_one (b' : ℕ) (M' S : List (ℕ × ℕ)) :
    (cfg_C0 ((1, b') :: M') S) [target_tm]⊢⁺ cfg_C0 M' ((0, 0) :: S) := by
  unfold cfg_C0
  rw [encLeft_succ 0 b' M', encLeft_zero b' M', encRight_zero 0 S]
  execute 3

private theorem step_C0_nil (S : List (ℕ × ℕ)) :
    (cfg_C0 [] S) [target_tm]⊢⁺ cfg_D0 [(0, 0)] S := by
  unfold cfg_C0 cfg_D0
  rw [encLeft_zero]
  execute 4

private theorem step_C0_zero_singleton (b' : ℕ) (S : List (ℕ × ℕ)) :
    (cfg_C0 [(0, b')] S) [target_tm]⊢⁺ cfg_BR [(1, 0), (0, 0)] S := by
  unfold cfg_C0 cfg_BR
  rw [encLeft_zero b' [], encLeft_succ 0 0 [(0, 0)], encLeft_zero 0 [(0, 0)], encLeft_zero 0 [],
    encLeft_nil]
  execute 9

private theorem step_C0_add_two (a'' b' : ℕ) (M' S : List (ℕ × ℕ)) :
    (cfg_C0 ((a'' + 2, b') :: M') S) [target_tm]⊢⁺ cfg_CL ((a'', b') :: M') ((0, 0) :: S) := by
  unfold cfg_C0 cfg_CL
  rw [encLeft_succ (a'' + 1) b' M', encLeft_succ a'' b' M', encRight_zero 0 S]
  execute 3

private theorem step_BR_C0 (d : ℕ) : ∀ (b : ℕ) (L R' : List (ℕ × ℕ)),
    (cfg_BR L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_C0 (bumpN d L) (bumpN 3 R') := by
  induction d with
  | zero =>
    intro b L R'
    have h1 := step_BR_one b L R'
    have h2 := step_CL_succ 0 0 L (bumpHead R')
    have h3 := step_AL_zero 0 L (bumpHead (bumpHead R'))
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)
  | succ d ih =>
    intro b L R'
    rcases d with _ | d'
    · have h1 := step_BR_two b L R'
      have h2 := step_CL_zero 0 L ((0, 0) :: R')
      have h3 := ih 0 (bumpHead L) R'
      exact stepPlus_trans h1 (stepPlus_trans h2 h3)
    · have h1 := step_BR_add_three d' b L R'
      have h2 := step_AL_succ 0 0 L ((d', 0) :: R')
      have h3 := step_CL_zero 0 L ((d' + 1, 0) :: R')
      have h4 := ih 0 (bumpHead L) R'
      exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 h4))

private theorem step_CL_even (k : ℕ) : ∀ (b : ℕ) (L' R : List (ℕ × ℕ)),
    (cfg_CL ((2 * k, b) :: L') R) [target_tm]⊢⁺ cfg_BR (bumpHead L') (bumpN (2 * k + 1) R) := by
  induction k with
  | zero =>
    intro b L' R
    exact step_CL_zero b L' R
  | succ k ih =>
    intro b L' R
    have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [hk]
    have h1 := step_CL_succ (2 * k + 1) b L' R
    have h2 := step_AL_succ (2 * k) b L' (bumpHead R)
    have h3 := ih b L' (bumpHead (bumpHead R))
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_CL_odd (k : ℕ) : ∀ (b : ℕ) (L' R : List (ℕ × ℕ)),
    (cfg_CL ((2 * k + 1, b) :: L') R) [target_tm]⊢⁺ cfg_C0 L' (bumpN (2 * k + 2) R) := by
  induction k with
  | zero =>
    intro b L' R
    have h1 := step_CL_succ 0 b L' R
    have h2 := step_AL_zero b L' (bumpHead R)
    exact stepPlus_trans h1 h2
  | succ k ih =>
    intro b L' R
    have hk : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [hk]
    have h1 := step_CL_succ ((2 * k + 1) + 1) b L' R
    have h2 := step_AL_succ (2 * k + 1) b L' (bumpHead R)
    have h3 := ih b L' (bumpHead (bumpHead R))
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_C0_even (k b' : ℕ) (M' S : List (ℕ × ℕ)) :
    (cfg_C0 ((2 * k + 2, b') :: M') S) [target_tm]⊢⁺ cfg_C0 (bumpN (2 * k + 1) M') (bumpN 3 S) := by
  have h1 := step_C0_add_two (2 * k) b' M' S
  have h2 := step_CL_even k b' M' ((0, 0) :: S)
  have hS : bumpN (2 * k + 1) ((0, 0) :: S) = (2 * k + 1, 0) :: S := by
    rw [bumpN_cons, Nat.zero_add]
  rw [hS] at h2
  have h3 := step_BR_C0 (2 * k) 0 (bumpHead M') S
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_C0_odd_add_three (k b' : ℕ) (M' S : List (ℕ × ℕ)) :
    (cfg_C0 ((2 * k + 3, b') :: M') S) [target_tm]⊢⁺ cfg_C0 M' ((2 * k + 2, 0) :: S) := by
  have hk : 2 * k + 3 = (2 * k + 1) + 2 := by ring
  rw [hk]
  have h1 := step_C0_add_two (2 * k + 1) b' M' S
  have h2 := step_CL_odd k b' M' ((0, 0) :: S)
  have hS : bumpN (2 * k + 2) ((0, 0) :: S) = (2 * k + 2, 0) :: S := by
    rw [bumpN_cons, Nat.zero_add]
  rw [hS] at h2
  exact stepPlus_trans h1 h2

private theorem step_C0_zero_raw (b' : ℕ) (M' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((0, b') :: M')) <{{C}} Z) [target_tm]⊢⁺
    ((encLeft (bumpHead M')) <{{C}} ((1 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  rw [encLeft_zero b' M', ← one_cons_encLeft M']
  execute 4

private theorem step_CL_zero_raw (b : ℕ) (L' : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)) :
    ((encLeft ((0, b) :: L')) <{{C}} Y) [target_tm]⊢⁺
    ((encLeft (bumpHead L')) {{B}}> ((1 : Fin 2) >> Y)) := by
  rw [encLeft_zero, ← one_cons_encLeft]
  execute 2

private theorem step_CL_succ_raw (a b : ℕ) (L' : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)) :
    ((encLeft ((a + 1, b) :: L')) <{{C}} Y) [target_tm]⊢⁺
    ((encLeft ((a, b) :: L')) <{{A}} ((1 : Fin 2) >> Y)) := by
  rw [encLeft_succ]
  execute 1

private theorem step_AL_zero_raw (b : ℕ) (L' : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)) :
    ((encLeft ((0, b) :: L')) <{{A}} Y) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft L') <{{C}} ((1 : Fin 2) >> Y)) := by
  rw [encLeft_zero]
  execute 1

private theorem step_AL_succ_raw (a b : ℕ) (L' : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)) :
    ((encLeft ((a + 1, b) :: L')) <{{A}} Y) [target_tm]⊢⁺
    ((encLeft ((a, b) :: L')) <{{C}} ((1 : Fin 2) >> Y)) := by
  rw [encLeft_succ]
  execute 1

private theorem step_CL_even_raw (k : ℕ) : ∀ (b : ℕ) (L' : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)),
    ((encLeft ((2 * k, b) :: L')) <{{C}} Y) [target_tm]⊢⁺
    ((encLeft (bumpHead L')) {{B}}> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> Y)) := by
  induction k with
  | zero =>
    intro b L' Y
    exact step_CL_zero_raw b L' Y
  | succ k ih =>
    intro b L' Y
    have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [hk]
    have h1 := step_CL_succ_raw (2 * k + 1) b L' Y
    have h2 := step_AL_succ_raw (2 * k) b L' ((1 : Fin 2) >> Y)
    have h3 := ih b L' ((1 : Fin 2) >> (1 : Fin 2) >> Y)
    have hpow : ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> Y)) =
        ((([1] : List (Fin 2)) ^ (2 * k + 1 + 1 + 1)) +> Y) := by
      have hp : 2 * k + 1 + 1 + 1 = (2 * k + 1) + 2 := by ring
      rw [hp, list_pow_add [1] (2 * k + 1) 2, listblank_append_right_assoc]
      rfl
    rw [hpow] at h3
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_CL_odd_raw (k : ℕ) : ∀ (b : ℕ) (L' : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)),
    ((encLeft ((2 * k + 1, b) :: L')) <{{C}} Y) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft L') <{{C}} ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> Y)) := by
  induction k with
  | zero =>
    intro b L' Y
    have h1 := step_CL_succ_raw 0 b L' Y
    have h2 := step_AL_zero_raw b L' ((1 : Fin 2) >> Y)
    exact stepPlus_trans h1 h2
  | succ k ih =>
    intro b L' Y
    have hk : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [hk]
    have h1 := step_CL_succ_raw ((2 * k + 1) + 1) b L' Y
    have h2 := step_AL_succ_raw (2 * k + 1) b L' ((1 : Fin 2) >> Y)
    have h3 := ih b L' ((1 : Fin 2) >> (1 : Fin 2) >> Y)
    have hpow : ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((1 : Fin 2) >> (1 : Fin 2) >> Y)) =
        ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 1 + 1)) +> Y) := by
      have hp : 2 * (k + 1) + 1 + 1 = (2 * k + 2) + 2 := by ring
      rw [hp, list_pow_add [1] (2 * k + 2) 2, listblank_append_right_assoc]
      rfl
    rw [hpow] at h3
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_C0_zero_even_raw (k b' b₂ : ℕ) (M'' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((0, b') :: (2 * k, b₂) :: M'')) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft M'') <{{C}} ((([1] : List (Fin 2)) ^ (2 * k + 3)) +>
      ((0 : Fin 2) >> Z))) := by
  have h1 := step_C0_zero_raw b' ((2 * k, b₂) :: M'') Z
  simp only [bumpHead_cons] at h1
  have h2 := step_CL_odd_raw k b₂ M'' ((1 : Fin 2) >> (0 : Fin 2) >> Z)
  have hpow : ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) =
      ((([1] : List (Fin 2)) ^ (2 * k + 3)) +> ((0 : Fin 2) >> Z)) := by
    have hp : 2 * k + 3 = (2 * k + 2) + 1 := by ring
    rw [hp, list_pow_add [1] (2 * k + 2) 1, listblank_append_right_assoc]
    rfl
  rw [hpow] at h2
  exact stepPlus_trans h1 h2

private theorem step_C0_zero_odd_raw (k b' b₂ : ℕ) (M'' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((0, b') :: (2 * k + 1, b₂) :: M'')) <{{C}} Z) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: bumpN (2 * k + 3) M'')) {{B}}> Z) := by
  have h1 := step_C0_zero_raw b' ((2 * k + 1, b₂) :: M'') Z
  simp only [bumpHead_cons] at h1
  have hk : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
  rw [hk] at h1
  have h2 := step_CL_even_raw (k + 1) b₂ M'' ((1 : Fin 2) >> (0 : Fin 2) >> Z)
  have hpow : ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 1)) +> ((1 : Fin 2) >> (0 : Fin 2) >> Z)) =
      ((([1] : List (Fin 2)) ^ ((2 * k + 2) + 2)) +> ((0 : Fin 2) >> Z)) := by
    have hp : (2 * k + 2) + 2 = (2 * (k + 1) + 1) + 1 := by ring
    rw [hp, list_pow_add [1] (2 * (k + 1) + 1) 1, listblank_append_right_assoc]
    rfl
  rw [hpow] at h2
  have h3 := absorb_B_single_zero (2 * k + 2) M'' Z
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_C0_zero_odd (k b' b₂ : ℕ) (M'' S : List (ℕ × ℕ)) :
    (cfg_C0 ((0, b') :: (2 * k + 1, b₂) :: M'') S) [target_tm]⊢⁺ cfg_BR ((1,
      0) :: bumpN (2 * k + 3) M'') S :=
  step_C0_zero_odd_raw k b' b₂ M'' (encRight S)

private theorem step_C0_zero_empty_S (b' : ℕ) (M' : List (ℕ × ℕ)) :
    (cfg_C0 ((0, b') :: M') []) [target_tm]⊢⁺ cfg_BR (bumpHead M') [] := by
  unfold cfg_C0 cfg_BR
  rw [encLeft_zero b' M', ← one_cons_encLeft M', encRight_nil]
  execute 3

private theorem step_C_triple_zero (X Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> X) <{{C}} Z) [target_tm]⊢⁺
    ⟨some D, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> X, Z⟩⟩ := by
  execute 4

private theorem step_C0_nil_raw (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft []) <{{C}} Z) [target_tm]⊢⁺
    ⟨some D, ⟨0, (0 : Fin 2) >> encLeft [(0, 0)], Z⟩⟩ := by
  rw [encLeft_zero 0 [], encLeft_nil]
  execute 4

private theorem step_C0_zero_singleton_raw (b' : ℕ) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft [(0, b')]) <{{C}} Z) [target_tm]⊢⁺
    ((encLeft [(1, 0), (0, 0)]) {{B}}> Z) := by
  rw [encLeft_zero b' [], encLeft_succ 0 0 [(0, 0)], encLeft_zero 0 [(0, 0)], encLeft_zero 0 [],
    encLeft_nil]
  execute 9

private theorem step_D0_sgl_two (W Y : ListBlank (Fin 2)) :
    (⟨some D, ⟨0, (0 : Fin 2) >> W, (1 : Fin 2) >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W) {{B}}> Y) := by
  execute 2

private def wBase (c : ℕ) (L : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L))

private theorem one_cons_wBase (c : ℕ) (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> wBase c L = wBase (c + 1) L := by
  simp only [wBase]
  have hp : c + 1 = 1 + c := by ring
  rw [hp, list_pow_add [1] 1 c, listblank_append_right_assoc]
  rfl

private theorem pow_one_wBase (n c : ℕ) (L : List (ℕ × ℕ)) :
    ((([1] : List (Fin 2)) ^ n) +> wBase c L) = wBase (c + n) L := by
  simp only [wBase]
  have hp : c + n = n + c := by ring
  rw [hp, list_pow_add [1] n c, listblank_append_right_assoc]

private def encU (W : ListBlank (Fin 2)) : List ℕ → ListBlank (Fin 2)
  | [] => W
  | u :: U => ((([1] : List (Fin 2)) ^ (u + 2)) +> ((0 : Fin 2) >> encU W U))

@[simp] private theorem encU_nil (W : ListBlank (Fin 2)) : encU W [] = W := rfl
@[simp] private theorem encU_cons (W : ListBlank (Fin 2)) (u : ℕ) (U : List ℕ) :
    encU W (u :: U) = ((([1] : List (Fin 2)) ^ (u + 2)) +> ((0 : Fin 2) >> encU W U)) := rfl

private theorem one_cons_encU (W : ListBlank (Fin 2)) (u : ℕ) (U : List ℕ) :
    (1 : Fin 2) >> encU W (u :: U) = encU W ((u + 1) :: U) := by
  simp only [encU_cons]
  have hp : u + 1 + 2 = 1 + (u + 2) := by ring
  rw [hp, list_pow_add [1] 1 (u + 2), listblank_append_right_assoc]
  rfl

private theorem pow_one_encU (n : ℕ) (W : ListBlank (Fin 2)) (u : ℕ) (U : List ℕ) :
    ((([1] : List (Fin 2)) ^ n) +> encU W (u :: U)) = encU W ((u + n) :: U) := by
  simp only [encU_cons]
  have hp : u + n + 2 = n + (u + 2) := by ring
  rw [hp, list_pow_add [1] n (u + 2), listblank_append_right_assoc]

private inductive RItem where
  | sgl (m : ℕ)
  | dbl (d : ℕ)

private def encItems (Z : ListBlank (Fin 2)) : List RItem → ListBlank (Fin 2)
  | [] => Z
  | .sgl m :: rest => ((([1] : List (Fin 2)) ^ (m + 3)) +> ((0 : Fin 2) >> encItems Z rest))
  | .dbl d :: rest =>
    ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> encItems Z rest))

private def bumpItems (n : ℕ) : List RItem → List RItem
  | [] => []
  | .sgl m :: rest => .sgl (m + n) :: rest
  | .dbl d :: rest => .dbl (d + n) :: rest

@[simp] private theorem bumpItems_zero (items : List RItem) : bumpItems 0 items = items := by
  cases items with
  | nil => rfl
  | cons x rest => cases x <;> simp [bumpItems]

@[simp] private theorem bumpItems_length (n : ℕ) (items : List RItem) :
    (bumpItems n items).length = items.length := by
  cases items with
  | nil => rfl
  | cons x rest => cases x <;> rfl

private theorem bumpItems_add (m n : ℕ) (items : List RItem) :
    bumpItems m (bumpItems n items) = bumpItems (m + n) items := by
  cases items with
  | nil => rfl
  | cons x rest =>
    cases x with
    | sgl a => simp [bumpItems, Nat.add_assoc, Nat.add_comm m n]
    | dbl d => simp [bumpItems, Nat.add_assoc, Nat.add_comm m n]

private theorem one_cons_encItems (Z : ListBlank (Fin 2)) (x : RItem) (rest : List RItem) :
    (1 : Fin 2) >> encItems Z (x :: rest) = encItems Z (bumpItems 1 (x :: rest)) := by
  cases x with
  | sgl m =>
    simp only [encItems, bumpItems]
    have hp : m + 1 + 3 = 1 + (m + 3) := by ring
    rw [hp, list_pow_add [1] 1 (m + 3), listblank_append_right_assoc]
    rfl
  | dbl d =>
    simp only [encItems, bumpItems]
    have hp : d + 1 + 1 = 1 + (d + 1) := by ring
    rw [hp, list_pow_add [1] 1 (d + 1), listblank_append_right_assoc]
    rfl

private theorem pow_one_append_encItems (n : ℕ) (Z : ListBlank (Fin 2)) (x : RItem) (rest : List
  RItem) :
    ((([1] : List (Fin 2)) ^ n) +> encItems Z (x :: rest)) = encItems Z (bumpItems n (x :: rest)) :=
      by
  induction n generalizing x with
  | zero => simp [bumpItems_zero]
  | succ n ih =>
    rw [list_pow_add [1] n 1, listblank_append_right_assoc]
    change ((([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> encItems Z (x :: rest))) = _
    rw [one_cons_encItems]
    cases x with
    | sgl m =>
      simp only [bumpItems]
      rw [ih (.sgl (m + 1))]
      simp only [bumpItems]
      have h : m + 1 + n = m + (n + 1) := by ring
      rw [h]
    | dbl d =>
      simp only [bumpItems]
      rw [ih (.dbl (d + 1))]
      simp only [bumpItems]
      have h : d + 1 + n = d + (n + 1) := by ring
      rw [h]

private def wL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(0, _)] => 0
  | (0, _) :: _ :: L' => 1 + wL L'
  | (_ + 1, _) :: L' => 1 + wL L'

private def zL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | (0, _) :: _ :: L' => 1 + zL L'
  | (_ + 1, _) :: x₂ :: L' => zL (x₂ :: L')

private def sglCount : List RItem → ℕ
  | [] => 0
  | .sgl _ :: rest => 1 + sglCount rest
  | .dbl _ :: rest => sglCount rest

private def dblCount : List RItem → ℕ
  | [] => 0
  | .sgl _ :: rest => dblCount rest
  | .dbl _ :: rest => 1 + dblCount rest

private def dblsToR : List RItem → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], S => S
  | .sgl _ :: rest, S => dblsToR rest S
  | .dbl d :: rest, S => (d, 0) :: dblsToR rest S

private theorem encItems_dblsToR (items : List RItem) (S : List (ℕ × ℕ)) (h : sglCount items = 0) :
    encItems (encRight S) items = encRight (dblsToR items S) := by
  induction items with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | sgl m =>
      simp [sglCount] at h
    | dbl d =>
      simp only [sglCount] at h
      simp only [encItems, dblsToR, encRight_cons, Nat.one_mul, Nat.mod_one, Nat.add_zero]
      rw [ih h]
      rfl

@[simp]
private theorem sglCount_bumpItems (n : ℕ) (items : List RItem) :
    sglCount (bumpItems n items) = sglCount items := by
  rcases items with _ | ⟨x, rest⟩
  · rfl
  · cases x <;> rfl

@[simp]
private theorem dblCount_bumpItems (n : ℕ) (items : List RItem) :
    dblCount (bumpItems n items) = dblCount items := by
  rcases items with _ | ⟨x, rest⟩
  · rfl
  · cases x <;> rfl

@[simp]
private theorem length_bumpItems (n : ℕ) (items : List RItem) :
    (bumpItems n items).length = items.length := by
  rcases items with _ | ⟨x, rest⟩
  · rfl
  · cases x <;> rfl

private theorem pow_one_encRight (n : ℕ) (S : List (ℕ × ℕ)) :
    ((([1] : List (Fin 2)) ^ n) +> encRight S) = encRight (bumpN n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [list_pow_add [1] n 1, listblank_append_right_assoc]
    change ((([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> encRight S)) = _
    rw [one_cons_encRight S, ih (bumpHead S), ← bumpN_succ n S]

private def bumpS (n : ℕ) (items : List RItem) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match items with
  | [] => bumpN n S
  | _ :: _ => S

private theorem pow_one_append_encItems_S (n : ℕ) (items : List RItem) (S : List (ℕ × ℕ)) :
    ((([1] : List (Fin 2)) ^ n) +> encItems (encRight S) items) =
    encItems (encRight (bumpS n items S)) (bumpItems n items) := by
  cases items with
  | nil =>
    simp only [encItems, bumpS, bumpItems]
    exact pow_one_encRight n S
  | cons x rest =>
    simp only [bumpS]
    exact pow_one_append_encItems n (encRight S) x rest

private theorem step_B_peel_one (X Y : ListBlank (Fin 2)) :
    (X {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Y)) [target_tm]⊢⁺
    (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> Y)) := by
  execute 5

private theorem step_BR_C0_zero_raw (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((encLeft L) {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z))
      [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft L) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  execute 6

private theorem step_BR_C0_raw (d : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)),
    ((encLeft L) {{B}}> ((([1] : List (Fin 2)) ^ (d + 2)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft (bumpN d L)) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  induction d with
  | zero =>
    intro L Z
    simp only [Nat.zero_add, bumpN_zero]
    exact step_BR_C0_zero_raw L Z
  | succ d ih =>
    intro L Z
    have hpow1 : ((([1] : List (Fin 2)) ^ (d + 1 + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
      have hp : d + 1 + 2 = 3 + d := by ring
      rw [hp, list_pow_add, listblank_append_right_assoc]
      rfl
    have hpow2 : ((([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
      have hp : d + 2 = 2 + d := by ring
      rw [hp, list_pow_add, listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 :=
      step_B_peel_one (encLeft L) ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z))
    rw [one_cons_encLeft L, ← hpow2] at h1
    have h2 := ih (bumpHead L) Z
    rw [← bumpN_succ d L] at h2
    exact stepPlus_trans h1 h2

private theorem step_C0_one_raw (b' : ℕ) (M' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((1, b') :: M')) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft M') <{{C}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  rw [encLeft_succ 0 b' M', encLeft_zero b' M']
  execute 3

private theorem step_C0_add_two_raw (a'' b' : ℕ) (M' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((a'' + 2, b') :: M')) <{{C}} Z) [target_tm]⊢⁺
    ((encLeft ((a'', b') :: M')) <{{C}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  rw [encLeft_succ (a'' + 1) b' M', encLeft_succ a'' b' M']
  execute 3

private theorem step_C0_odd_raw (k b' : ℕ) (M' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((2 * k + 1, b') :: M')) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft M') <{{C}} ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))) := by
  rcases k with _ | k'
  · exact step_C0_one_raw b' M' Z
  · have hk : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by ring
    rw [hk]
    have h1 := step_C0_add_two_raw (2 * k' + 1) b' M' Z
    have h2 := step_CL_odd_raw k' b' M' ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)
    have hpow : ((([1] : List (Fin 2)) ^ (2 * k' + 2)) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) =
        ((([1] : List (Fin 2)) ^ (2 * k' + 1 + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
      have hp : 2 * k' + 1 + 2 = (2 * k' + 2) + 1 := by ring
      rw [hp, list_pow_add [1] (2 * k' + 2) 1, listblank_append_right_assoc]
      rfl
    rw [hpow] at h2
    exact stepPlus_trans h1 h2

private theorem step_C0_even_raw (k b' : ℕ) (M' : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> encLeft ((2 * k + 2, b') :: M')) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft (bumpN (2 * k + 1) M')) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  have h1 := step_C0_add_two_raw (2 * k) b' M' Z
  have h2 := step_CL_even_raw k b' M' ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)
  have hpow : ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
    ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) =
      ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
    have hp : 2 * k + 2 = (2 * k + 1) + 1 := by ring
    rw [hp, list_pow_add [1] (2 * k + 1) 1, listblank_append_right_assoc]
    rfl
  rw [hpow] at h2
  have h3 := step_BR_C0_raw (2 * k) (bumpHead M') Z
  rw [← bumpN_succ (2 * k) M'] at h3
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_D0_dbl_zero_raw (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some D, ⟨0, (0 : Fin 2) >> encLeft (bumpN 2 L), ((([1] : List (Fin 2)) ^ 1) +> Z)⟩⟩ := by
  have hb : bumpN 2 L = bumpHead (bumpHead L) := rfl
  rw [hb, ← one_cons_encLeft, ← one_cons_encLeft]
  execute 14

private theorem step_D0_dbl_two_raw (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ 3) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some D, ⟨0, (0 : Fin 2) >> encLeft ((0, 0) :: L), ((([1] : List (Fin 2)) ^ 3) +> Z)⟩⟩ := by
  rw [encLeft_zero 0 L]
  change (⟨some D,
    ⟨0, (0 : Fin 2) >> encLeft L,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2)
        (Fin 6)) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L,
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z⟩⟩
  execute 12

private theorem step_D0_dbl_three_raw (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ 4) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: (0, 0) :: L)) {{B}}> ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  rw [encLeft_succ 0 0 ((0, 0) :: L), encLeft_zero 0 ((0, 0) :: L), encLeft_zero 0 L]
  change (⟨some D,
    ⟨0, (0 : Fin 2) >> encLeft L,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z⟩⟩
        : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L) {{B}}>
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z))
  execute 22

private theorem step_D0_dbl_five_raw (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ 6) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: bumpHead L)) {{B}}> ((([1] : List (Fin 2)) ^ 6) +> Z)) := by
  rw [encLeft_succ 0 0 (bumpHead L), encLeft_zero 0 (bumpHead L), ← one_cons_encLeft]
  change (⟨some D,
    ⟨0, (0 : Fin 2) >> encLeft L,
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0
        : Fin 2) >> (0 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{B}}> ((1 : Fin 2) >>
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z))
  execute 43

private theorem step_CL_zero_any (X Y : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> X) <{{C}} Y) [target_tm]⊢⁺
    (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> Y)) := by
  execute 2

private theorem step_CL_succ_any (X Y : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> X) <{{C}} Y) [target_tm]⊢⁺
    (X <{{A}} ((1 : Fin 2) >> Y)) := by
  execute 1

private theorem step_AL_zero_any (X Y : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> X) <{{A}} Y) [target_tm]⊢⁺
    (((0 : Fin 2) >> X) <{{C}} ((1 : Fin 2) >> Y)) := by
  execute 1

private theorem step_AL_succ_any (X Y : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> X) <{{A}} Y) [target_tm]⊢⁺
    (X <{{C}} ((1 : Fin 2) >> Y)) := by
  execute 1

private theorem step_CL_even_any (k : ℕ) : ∀ (X Y : ListBlank (Fin 2)),
    ((((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((0 : Fin 2) >> X)) <{{C}} Y)) [target_tm]⊢⁺
    (((1 : Fin 2) >> X) {{B}}> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> Y)) := by
  induction k with
  | zero =>
    intro X Y
    exact step_CL_zero_any X Y
  | succ k ih =>
    intro X Y
    have hpow1 : ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 1)) +> ((0 : Fin 2) >> X)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
          ((0 : Fin 2) >> X)) := by
      have hp : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by ring
      rw [hp, list_pow_add [1] 2 (2 * k + 1), listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 :=
      step_CL_succ_any ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
        ((0 : Fin 2) >> X))) Y
    have h2 :=
      step_AL_succ_any (((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
        ((0 : Fin 2) >> X))) ((1 : Fin 2) >> Y)
    have h3 := ih X ((1 : Fin 2) >> (1 : Fin 2) >> Y)
    have hpow2 : ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> Y)) =
        ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 1)) +> Y) := by
      have hp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [hp, list_pow_add [1] (2 * k + 1) 2, listblank_append_right_assoc]
      rfl
    rw [hpow2] at h3
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_CL_odd_any (k : ℕ) : ∀ (X Y : ListBlank (Fin 2)),
    ((((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((0 : Fin 2) >> X)) <{{C}} Y)) [target_tm]⊢⁺
    (((0 : Fin 2) >> X) <{{C}} ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> Y)) := by
  induction k with
  | zero =>
    intro X Y
    change (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> X) <{{C}} Y) [target_tm]⊢⁺
      (((0 : Fin 2) >> X) <{{C}} ((1 : Fin 2) >> (1 : Fin 2) >> Y))
    have h1 := step_CL_succ_any ((1 : Fin 2) >> (0 : Fin 2) >> X) Y
    have h2 := step_AL_zero_any X ((1 : Fin 2) >> Y)
    exact stepPlus_trans h1 h2
  | succ k ih =>
    intro X Y
    have hpow1 : ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 2)) +> ((0 : Fin 2) >> X)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 2)) +>
          ((0 : Fin 2) >> X)) := by
      have hp : 2 * (k + 1) + 2 = 2 + (2 * k + 2) := by ring
      rw [hp, list_pow_add [1] 2 (2 * k + 2), listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 :=
      step_CL_succ_any ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 2)) +>
        ((0 : Fin 2) >> X))) Y
    have h2 :=
      step_AL_succ_any (((([1] : List (Fin 2)) ^ (2 * k + 2)) +>
        ((0 : Fin 2) >> X))) ((1 : Fin 2) >> Y)
    have h3 := ih X ((1 : Fin 2) >> (1 : Fin 2) >> Y)
    have hpow2 : ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((1 : Fin 2) >> (1 : Fin 2) >> Y)) =
        ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 2)) +> Y) := by
      have hp : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by ring
      rw [hp, list_pow_add [1] (2 * k + 2) 2, listblank_append_right_assoc]
      rfl
    rw [hpow2] at h3
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_BR_C0_any (d : ℕ) : ∀ (X Z : ListBlank (Fin 2)),
    ((X {{B}}> ((([1] : List (Fin 2)) ^ (d + 2)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))) [target_tm]⊢⁺
    (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> X)) <{{C}} ((([1] : List (Fin 2)) ^ 3) +>
      Z))) := by
  induction d with
  | zero =>
    intro X Z
    change (X {{B}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
      (((0 : Fin 2) >> X) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> Z))
    execute 6
  | succ d ih =>
    intro X Z
    have hpow1 : ((([1] : List (Fin 2)) ^ (d + 1 + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
      have hp : d + 1 + 2 = 3 + d := by ring
      rw [hp, list_pow_add [1] 3 d, listblank_append_right_assoc]
      rfl
    have hpow2 : ((([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
      have hp : d + 2 = 2 + d := by ring
      rw [hp, list_pow_add [1] 2 d, listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 := step_B_peel_one X ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z))
    rw [← hpow2] at h1
    have h2 := ih ((1 : Fin 2) >> X) Z
    have hpow3 : ((([1] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> X)) =
        ((([1] : List (Fin 2)) ^ (d + 1)) +> X) := by
      rw [list_pow_add [1] d 1, listblank_append_right_assoc]
      rfl
    rw [hpow3] at h2
    exact stepPlus_trans h1 h2

private theorem step_C0_one_any (X Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> X) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> X) <{{C}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem step_C0_add_two_any (X Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> X) <{{C}} Z) [target_tm]⊢⁺
    (X <{{C}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
  execute 3

private theorem step_C0_odd_any (k : ℕ) (X Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 2)) +>
      ((0 : Fin 2) >> X))) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> X) <{{C}} ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))) := by
  rcases k with _ | k'
  · exact step_C0_one_any X Z
  · have hpow1 : ((([1] : List (Fin 2)) ^ (2 * (k' + 1) + 2)) +> ((0 : Fin 2) >> X)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k' + 2)) +>
          ((0 : Fin 2) >> X)) := by
      have hp : 2 * (k' + 1) + 2 = 2 + (2 * k' + 2) := by ring
      rw [hp, list_pow_add [1] 2 (2 * k' + 2), listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 := step_C0_add_two_any (((([1] : List (Fin 2)) ^ (2 * k' + 2)) +> ((0 : Fin 2) >> X))) Z
    have h2 := step_CL_odd_any k' X ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)
    have hpow2 : ((([1] : List (Fin 2)) ^ (2 * k' + 2)) +>
      ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) =
        ((([1] : List (Fin 2)) ^ (2 * (k' + 1) + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
      have hp : 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 := by ring
      rw [hp, list_pow_add [1] (2 * k' + 2) 1, listblank_append_right_assoc]
      rfl
    rw [hpow2] at h2
    exact stepPlus_trans h1 h2

private theorem step_C0_even_any (k : ℕ) (X Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 3)) +>
      ((0 : Fin 2) >> X))) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
      X)) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  have hpow1 : ((([1] : List (Fin 2)) ^ (2 * k + 3)) +> ((0 : Fin 2) >> X)) =
      (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((0 : Fin 2) >> X)) :=
        by
    have hp : 2 * k + 3 = 2 + (2 * k + 1) := by ring
    rw [hp, list_pow_add [1] 2 (2 * k + 1), listblank_append_right_assoc]
    rfl
  rw [hpow1]
  have h1 := step_C0_add_two_any (((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((0 : Fin 2) >> X))) Z
  have h2 := step_CL_even_any k X ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)
  have hpow2 : ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
    ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) =
      ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
    have hp : 2 * k + 2 = (2 * k + 1) + 1 := by ring
    rw [hp, list_pow_add [1] (2 * k + 1) 1, listblank_append_right_assoc]
    rfl
  rw [hpow2] at h2
  have h3 := step_BR_C0_any (2 * k) ((1 : Fin 2) >> X) Z
  have hpow3 : ((([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> X)) =
      ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> X) := by
    rw [list_pow_add [1] (2 * k) 1, listblank_append_right_assoc]
    rfl
  rw [hpow3] at h3
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem absorb_B_single_zero_gen (n : ℕ) : ∀ (X Z : ListBlank (Fin 2)),
    ((X {{B}}> ((([1] : List (Fin 2)) ^ (n + 2)) +> ((0 : Fin 2) >> Z))) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> X)) {{B}}> Z)) :=
      by
  induction n with
  | zero =>
    intro X Z
    simp only [Nat.zero_add, pow_zero_list, listblank_append_nil]
    exact step_B_absorb_end X Z
  | succ n ih =>
    intro X Z
    have hpow1 : ((([1] : List (Fin 2)) ^ (n + 1 + 2)) +> ((0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +>
          ((0 : Fin 2) >> Z)) := by
      have hp : n + 1 + 2 = 3 + n := by ring
      rw [hp, list_pow_add [1] 3 n, listblank_append_right_assoc]
      rfl
    have hpow2 : ((([1] : List (Fin 2)) ^ (n + 2)) +> ((0 : Fin 2) >> Z)) =
        (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> Z)) := by
      have hp : n + 2 = 2 + n := by ring
      rw [hp, list_pow_add [1] 2 n, listblank_append_right_assoc]
      rfl
    rw [hpow1]
    have h1 := step_B_one_any X ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> Z))
    rw [← hpow2] at h1
    have h2 := ih ((1 : Fin 2) >> X) Z
    have hpow3 : ((([1] : List (Fin 2)) ^ n) +> ((1 : Fin 2) >> X)) =
        ((([1] : List (Fin 2)) ^ (n + 1)) +> X) := by
      rw [list_pow_add [1] n 1, listblank_append_right_assoc]
      rfl
    rw [hpow3] at h2
    exact stepPlus_trans h1 h2

private theorem step_D0_sgl_wBase (m : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ (m + 3)) +>
          ((0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ((encU (wBase m L) [0]) {{B}}> Z) := by
  have hpow : ((([1] : List (Fin 2)) ^ (m + 3)) +> ((0 : Fin 2) >> Z)) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> Z)) := by
    have hp : m + 3 = 1 + (m + 2) := by ring
    rw [hp, list_pow_add [1] 1 (m + 2), listblank_append_right_assoc]
    rfl
  rw [hpow]
  have h1 := step_D0_sgl_two (encLeft L) ((([1] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> Z))
  have hw0 : ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) = wBase 0 L := rfl
  rw [hw0] at h1
  have h2 := absorb_B_single_zero_gen m (wBase 0 L) Z
  rw [pow_one_wBase m 0 L, Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

private theorem step_B_sgl_encU (m : ℕ) (W : ListBlank (Fin 2)) (u : ℕ) (U : List ℕ) (Z : ListBlank
  (Fin 2)) :
    ((encU W (u :: U)) {{B}}> ((([1] : List (Fin 2)) ^ (m + 3)) +>
      ((0 : Fin 2) >> Z))) [target_tm]⊢⁺
    ((encU W (0 :: (u + m + 1) :: U)) {{B}}> Z) := by
  have hm : m + 3 = (m + 1) + 2 := by ring
  rw [hm]
  have h1 := absorb_B_single_zero_gen (m + 1) (encU W (u :: U)) Z
  rw [pow_one_encU (m + 1) W u U, ← Nat.add_assoc u m 1] at h1
  exact h1

private theorem step_B_dbl_encU (d : ℕ) (W : ListBlank (Fin 2)) (u : ℕ) (U : List ℕ) (Z : ListBlank
  (Fin 2)) :
    ((encU W (u :: U)) {{B}}> ((([1] : List (Fin 2)) ^ (d + 2)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))) [target_tm]⊢⁺
    (((0 : Fin 2) >> encU W ((u + d) :: U)) <{{C}} ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  have h1 := step_BR_C0_any d (encU W (u :: U)) Z
  rw [pow_one_encU d W u U] at h1
  exact h1

private theorem step_wBase_zero (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase 0 L) <{{C}} Z) [target_tm]⊢⁺
    ⟨some D, ⟨0, (0 : Fin 2) >> encLeft ((0, 0) :: L), Z⟩⟩ := by
  simp only [wBase, pow_zero_list, listblank_append_nil, encLeft_zero]
  exact step_C_triple_zero ((0 : Fin 2) >> encLeft L) Z

private theorem step_wBase_one (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase 1 L) <{{C}} Z) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: (0, 0) :: L)) {{B}}> Z) := by
  rw [encLeft_succ 0 0 ((0, 0) :: L), encLeft_zero 0 ((0, 0) :: L), encLeft_zero 0 L]
  change (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L)
    <{{C}} Z) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L) {{B}}>
      Z)
  execute 9

private theorem step_wBase_even_add_two (k : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase (2 * k + 2) L) <{{C}} Z) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft (bumpHead L),
        ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ := by
  simp only [wBase]
  have h1 := step_C0_odd_any k ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) Z
  have h2 :=
    step_C_triple_zero (encLeft L) ((([1] : List (Fin 2)) ^ (2 * k + 1)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))
  rw [one_cons_encLeft L] at h2
  exact stepPlus_trans h1 h2

private theorem step_wBase_three (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase 3 L) <{{C}} Z) [target_tm]⊢⁺
    ((encLeft ((1, 0) :: bumpHead L)) {{B}}> ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
  have h1 := step_C0_even_any 0 ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) Z
  have h2 : (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * 0 + 1)) +>
    ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L))) <{{C}} ((([1] : List (Fin 2)) ^ 3) +>
      Z)) [target_tm]⊢⁺
      ((encLeft ((1, 0) :: bumpHead L)) {{B}}> ((([1] : List (Fin 2)) ^ 3) +> Z)) := by
    rw [encLeft_succ 0 0 (bumpHead L), encLeft_zero 0 (bumpHead L), ← one_cons_encLeft L]
    change (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) <{{C}} ((([1] :
      List (Fin 2)) ^ 3) +> Z)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{B}}> ((([1] : List
        (Fin 2)) ^ 3) +> Z))
    execute 9
  exact stepPlus_trans h1 h2

private theorem step_wBase_odd_add_five (k : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase (2 * k + 5) L) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft ((2 * k, 0) :: L)) <{{C}} ((([1] : List (Fin 2)) ^ 6) +> Z)) := by
  have hk : 2 * k + 5 = 2 * (k + 1) + 3 := by ring
  unfold wBase
  rw [hk]
  have h1 := step_C0_even_any (k + 1) ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) Z
  have hk2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  rw [hk2] at h1
  have h2 := step_C0_even_any k ((0 : Fin 2) >> encLeft L) ((([1] : List (Fin 2)) ^ 3) +> Z)
  have hL : ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> ((0 : Fin 2) >> encLeft L)) = encLeft ((2 * k,
    0) :: L) := by
    simp [encLeft_cons]
  have hp : ((([1] : List (Fin 2)) ^ 3) +>
    ((([1] : List (Fin 2)) ^ 3) +> Z)) = ((([1] : List (Fin 2)) ^ 6) +> Z) := rfl
  rw [hL, hp] at h2
  exact stepPlus_trans h1 h2

private def cfg_inner_C0 (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ)) : Cfg (Fin 2)
  (Fin 6) :=
  ((0 : Fin 2) >> encLeft L) <{{C}} encItems (encRight S) items

private def cfg_inner_BR (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ)) : Cfg (Fin 2)
  (Fin 6) :=
  (encLeft L) {{B}}> encItems (encRight S) items

private def cfg_inner_D0 (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ)) : Cfg (Fin 2)
  (Fin 6) :=
  ⟨some D, ⟨0, (0 : Fin 2) >> encLeft L, encItems (encRight S) items⟩⟩

private inductive InnerMode where
  | C0
  | BR
  | D0
  deriving DecidableEq

private def evalInner (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ)) :
  Cfg (Fin 2) (Fin 6) :=
  match m with
  | .C0 => cfg_inner_C0 Lw items S
  | .BR => cfg_inner_BR ((1, 0) :: Lw) items S
  | .D0 => cfg_inner_D0 Lw items S

private def ClosesToStack (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem ClosesToStack.stepPlus {cfg₁ cfg₂ : Cfg (Fin 2) (Fin 6)}
    (h1 : cfg₁ [target_tm]⊢⁺ cfg₂) (h2 : ClosesToStack cfg₂) : ClosesToStack cfg₁ := by
  rcases h2 with ⟨cfg', h2, h3⟩
  exact ⟨cfg', stepPlus_trans h1 h2, h3⟩

private theorem isInStack_inner_C0 (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ))
    (h : sglCount items = 0) : IsInStackSystem (cfg_inner_C0 L items S) := by
  refine ⟨.C0, L, dblsToR items S, ?_⟩
  simp only [cfg_inner_C0, evalStackCfg, cfg_C0, encItems_dblsToR items S h]

private theorem isInStack_inner_BR (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ))
    (h : sglCount items = 0) : IsInStackSystem (cfg_inner_BR L items S) := by
  refine ⟨.BR, L, dblsToR items S, ?_⟩
  simp only [cfg_inner_BR, evalStackCfg, cfg_BR, encItems_dblsToR items S h]

private theorem isInStack_inner_D0 (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ))
    (h : sglCount items = 0) : IsInStackSystem (cfg_inner_D0 L items S) := by
  refine ⟨.D0, L, dblsToR items S, ?_⟩
  simp only [cfg_inner_D0, evalStackCfg, cfg_D0, encItems_dblsToR items S h]

private theorem isInStack_evalInner (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) (S :
  List (ℕ × ℕ))
    (h : sglCount items = 0) : IsInStackSystem (evalInner m Lw items S) := by
  cases m with
  | C0 => exact isInStack_inner_C0 Lw items S h
  | BR => exact isInStack_inner_BR ((1, 0) :: Lw) items S h
  | D0 => exact isInStack_inner_D0 Lw items S h

private theorem step_B_halt_zero_zero (X Z : ListBlank (Fin 2)) :
    (X {{B}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z)) [target_tm]⊢⁺
    ⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> X, Z⟩⟩ := by
  execute 2

private theorem step_B_empty_right (X : ListBlank (Fin 2)) :
    (X {{B}}> default) [target_tm]⊢⁺
    (X <{{C}} encRight [(0, 0)]) := by
  rw [encRight_zero 0 [], encRight_nil]
  execute 1

private theorem step_D0_dbl_one_halt (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6))
          [target_tm]⊢⁺
    ⟨some F,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L,
        Z⟩⟩ := by
  execute 4

private def WL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (0, _) :: L' => 1 + WL L'
  | (_ + 1, _) :: L' => 2 + WL L'

@[simp] private theorem WL_nil : WL [] = 0 := rfl
@[simp] private theorem WL_zero (b : ℕ) (L' : List (ℕ × ℕ)) : WL ((0, b) :: L') = 1 + WL L' := rfl
@[simp] private theorem WL_succ (a b : ℕ) (L' : List (ℕ × ℕ)) : WL ((a + 1,
  b) :: L') = 2 + WL L' := rfl

@[simp] private theorem WL_bumpHead (x : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    WL (bumpHead (x :: L')) = 2 + WL L' := by
  rcases x with ⟨a, b⟩; rfl

@[simp] private theorem WL_bumpN_succ (n : ℕ) (x : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    WL (bumpN (n + 1) (x :: L')) = 2 + WL L' := by
  rcases x with ⟨a, b⟩
  simp only [bumpN_cons]
  have h : a + (n + 1) = (a + n) + 1 := by omega
  rw [h, WL_succ]

private theorem WL_pos_of_cons (x : ℕ × ℕ) (L' : List (ℕ × ℕ)) : WL (x :: L') ≥ 1 := by
  rcases x with ⟨_ | a, b⟩ <;> simp
  all_goals omega

private theorem ne_nil_of_WL_pos {L : List (ℕ × ℕ)} (h : WL L ≥ 1) : L ≠ [] := by
  intro hnil; subst hnil; simp at h

private def zeroCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (0, _) :: L' => 1 + zeroCount L'
  | (_ + 1, _) :: L' => zeroCount L'

@[simp] private theorem zeroCount_nil : zeroCount [] = 0 := rfl
@[simp] private theorem zeroCount_zero (b : ℕ) (L' : List (ℕ × ℕ)) : zeroCount ((0,
  b) :: L') = 1 + zeroCount L' := rfl
@[simp] private theorem zeroCount_succ (a b : ℕ) (L' : List (ℕ × ℕ)) : zeroCount ((a + 1,
  b) :: L') = zeroCount L' := rfl

@[simp] private theorem zeroCount_bumpHead (x : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    zeroCount (bumpHead (x :: L')) = zeroCount L' := by
  rcases x with ⟨a, b⟩; rfl

@[simp] private theorem zeroCount_bumpN_succ (n : ℕ) (x : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    zeroCount (bumpN (n + 1) (x :: L')) = zeroCount L' := by
  rcases x with ⟨a, b⟩
  simp only [bumpN_cons]
  have h : a + (n + 1) = (a + n) + 1 := by omega
  rw [h, zeroCount_succ]

private theorem zeroCount_add_length_le (L : List (ℕ × ℕ)) :
    2 * zeroCount L + L.length ≤ 3 * WL L := by
  induction L with
  | nil => simp
  | cons x L' ih =>
    rcases x with ⟨_ | a, b⟩ <;> simp <;> omega

private theorem sglCount_le_length (items : List RItem) : sglCount items ≤ items.length := by
  induction items with
  | nil => simp [sglCount]
  | cons x rest ih =>
    cases x <;> simp [sglCount] <;> omega

private def lastA : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(a, _)] => a
  | _ :: x₂ :: L' => lastA (x₂ :: L')

@[simp] private theorem lastA_nil : lastA [] = 0 := rfl
@[simp] private theorem lastA_singleton (a b : ℕ) : lastA [(a, b)] = a := rfl
@[simp] private theorem lastA_cons_cons (x₁ x₂ : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    lastA (x₁ :: x₂ :: L') = lastA (x₂ :: L') := rfl

private theorem lastA_cons_of_ne_nil (x : ℕ × ℕ) {L : List (ℕ × ℕ)} (h : L ≠ []) :
    lastA (x :: L) = lastA L := by
  cases L with
  | nil => contradiction
  | cons x₂ L' => rfl

@[simp] private theorem lastA_bumpHead_cons_cons (x₁ x₂ : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    lastA (bumpHead (x₁ :: x₂ :: L')) = lastA (x₂ :: L') := by
  rcases x₁ with ⟨a, b⟩; rfl

@[simp] private theorem lastA_bumpN_cons_cons (n : ℕ) (x₁ x₂ : ℕ × ℕ) (L' : List (ℕ × ℕ)) :
    lastA (bumpN n (x₁ :: x₂ :: L')) = lastA (x₂ :: L') := by
  rcases x₁ with ⟨a, b⟩; simp [bumpN_cons]

private theorem WL_bumpN_pos_cases (m : ℕ) (hm : m > 0) {Lw : List (ℕ × ℕ)} (h : WL Lw ≥ 1) :
    WL (bumpN m Lw) ≥ 2 ∧
    (bumpN m Lw).length = Lw.length ∧
    zeroCount (bumpN m Lw) ≤ zeroCount Lw ∧
    (WL (bumpN m Lw) = WL Lw ∨
      (WL (bumpN m Lw) = WL Lw + 1 ∧
       zeroCount (bumpN m Lw) + 1 = zeroCount Lw ∧
       (WL Lw ≥ 2 → lastA (bumpN m Lw) = lastA Lw))) := by
  rcases m with _ | n
  · omega
  · rcases Lw with _ | ⟨⟨_ | a, b⟩, L'⟩
    · simp at h
    · have h1 : bumpN (n + 1) ((0, b) :: L') = (n + 1, b) :: L' := by
        rw [bumpN_cons, Nat.zero_add]
      rw [h1]
      refine ⟨by simp, rfl, by simp, Or.inr ⟨by simp; omega, by simp; omega, ?_⟩⟩
      intro h2
      rcases L' with _ | ⟨x₂, L''⟩
      · simp at h2
      · rfl
    · have ha : a + 1 + (n + 1) = (a + 1 + n) + 1 := by omega
      have h1 : bumpN (n + 1) ((a + 1, b) :: L') = ((a + 1 + n) + 1, b) :: L' := by
        rw [bumpN_cons, ha]
      rw [h1]
      refine ⟨by simp, rfl, by simp, Or.inl (by simp)⟩

private theorem WL_bumpHead_cases {Lw : List (ℕ × ℕ)} (h : WL Lw ≥ 1) :
    WL (bumpHead Lw) ≥ 2 ∧
    (bumpHead Lw).length = Lw.length ∧
    zeroCount (bumpHead Lw) ≤ zeroCount Lw ∧
    (WL (bumpHead Lw) = WL Lw ∨
      (WL (bumpHead Lw) = WL Lw + 1 ∧
       zeroCount (bumpHead Lw) + 1 = zeroCount Lw ∧
       (WL Lw ≥ 2 → lastA (bumpHead Lw) = lastA Lw))) :=
  WL_bumpN_pos_cases 1 (by omega) h

private def headD : List RItem → ℕ
  | [] => 0
  | .sgl m :: _ => m
  | .dbl d :: _ => d

@[simp] private theorem headD_nil : headD [] = 0 := rfl
@[simp] private theorem headD_sgl (m : ℕ) (rest : List RItem) : headD (.sgl m :: rest) = m := rfl
@[simp] private theorem headD_dbl (d : ℕ) (rest : List RItem) : headD (.dbl d :: rest) = d := rfl

private def isD0 : InnerMode → ℕ
  | .D0 => 1
  | _ => 0

private def isC0 : InnerMode → ℕ
  | .C0 => 1
  | _ => 0

private def W2 (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) : ℕ :=
  WL Lw + 2 * items.length - isD0 m

private def mid (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) : ℕ :=
  match m with
  | .D0 => 3 * (W2 .D0 Lw items + 1) + items.length
  | _ => 2 * (zeroCount Lw + sglCount items) + Lw.length

private def c0Part (m : InnerMode) (items : List RItem) : ℕ :=
  2 * headD items + isC0 m

private def Lex4 (u' b' md' cp' u b md cp : ℕ) : Prop :=
  u' < u ∨ (u' = u ∧ (b' < b ∨ (b' = b ∧ (md' < md ∨ (md' = md ∧ cp' < cp)))))

private def StepDec (m' : InnerMode) (Lw' : List (ℕ × ℕ)) (items' : List RItem)
    (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) : Prop :=
  Lex4 (W2 m' Lw' items') (lastA Lw') (mid m' Lw' items') (c0Part m' items')
       (W2 m Lw items) (lastA Lw) (mid m Lw items) (c0Part m items)

private theorem mid_nonD0_lt_three_W2_succ (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem)
    (hm : m ≠ .D0) : mid m Lw items < 3 * (W2 m Lw items + 1) := by
  have h1 := zeroCount_add_length_le Lw
  have h2 := sglCount_le_length items
  cases m with
  | D0 => contradiction
  | C0 =>
    simp only [mid, W2, isD0]
    omega
  | BR =>
    simp only [mid, W2, isD0]
    omega

private theorem step_D0_even_start (W Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> W,
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z⟩⟩ : Cfg (Fin
          2) (Fin 6)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W) {{B}}> ((1 :
      Fin 2) >> (1 : Fin 2) >> Z)) := by
  execute 12

private theorem step_D0_even_end (W Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W) <{{A}} Z) [target_tm]⊢⁺
    ⟨some D, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> W, (1 : Fin 2) >> Z⟩⟩ := by
  execute 5

private theorem step_D0_odd_start (W Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> W,
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z⟩⟩ : Cfg (Fin 2) (Fin 6))
          [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> W) {{B}}> ((1 : Fin 2) >> (1 :
      Fin 2) >> Z)) := by
  execute 7

private theorem step_A_zero (W Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> W) <{{A}} Z) [target_tm]⊢⁺
    (((1 : Fin 2) >> W) {{B}}> Z) := by
  execute 1

private theorem step_D0_dbl_add_four_even_raw (m : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ (2 * m + 5)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft (bumpHead L),
        ((([1] : List (Fin 2)) ^ (2 * m + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 3) +> Z)))⟩⟩ := by
  have hpow1 : ((([1] : List (Fin 2)) ^ (2 * m + 5)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin
        2)) ^ (2 * m)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
    have hp : 2 * m + 5 = 5 + 2 * m := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  have hpow2 : ((([1] : List (Fin 2)) ^ (2 * m + 1)) +>
    ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 3) +> Z))) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * m)) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z)) := by
    have hp : 2 * m + 1 = 1 + 2 * m := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow1, hpow2, ← one_cons_encLeft]
  have h1 :=
    step_D0_even_start (encLeft L) ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))
  have h2 := roundtrip_A m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) Z
  have h3 :=
    step_D0_even_end (encLeft L) ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z))
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

private theorem step_D0_dbl_four_mul_raw (q : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)),
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ (4 * q + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft (bumpN (q + 2) L),
        ((([1] : List (Fin 2)) ^ (3 * q + 1)) +> Z)⟩⟩ := by
  induction q with
  | zero =>
    intro L Z
    simp only [Nat.mul_zero, Nat.zero_add]
    exact step_D0_dbl_zero_raw L Z
  | succ q ih =>
    intro L Z
    have hq : 4 * (q + 1) + 1 = 2 * (2 * q) + 5 := by ring
    rw [hq]
    have h1 := step_D0_dbl_add_four_even_raw (2 * q) L Z
    have hq2 : 2 * (2 * q) + 1 = 4 * q + 1 := by ring
    rw [hq2] at h1
    have h2 := ih (bumpHead L) ((([1] : List (Fin 2)) ^ 3) +> Z)
    have hb : bumpN (q + 2) (bumpHead L) = bumpN (q + 1 + 2) L := by
      have hq3 : q + 1 + 2 = (q + 2) + 1 := by ring
      rw [hq3, bumpN_succ (q + 2) L]
    have hp : ((([1] : List (Fin 2)) ^ (3 * q + 1)) +> ((([1] : List (Fin 2)) ^ 3) +> Z)) =
        ((([1] : List (Fin 2)) ^ (3 * (q + 1) + 1)) +> Z) := by
      have h3 : 3 * (q + 1) + 1 = (3 * q + 1) + 3 := by ring
      rw [h3, list_pow_add [1] (3 * q + 1) 3, listblank_append_right_assoc]
    rw [hb, hp] at h2
    exact stepPlus_trans h1 h2

private theorem step_D0_dbl_four_mul_add_two_raw (q : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : ListBlank (Fin
  2)),
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ (4 * q + 3)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft ((0, 0) :: bumpN q L),
        ((([1] : List (Fin 2)) ^ (3 * q + 3)) +> Z)⟩⟩ := by
  induction q with
  | zero =>
    intro L Z
    simp only [Nat.mul_zero, Nat.zero_add, bumpN_zero]
    exact step_D0_dbl_two_raw L Z
  | succ q ih =>
    intro L Z
    have hq : 4 * (q + 1) + 3 = 2 * (2 * q + 1) + 5 := by ring
    rw [hq]
    have h1 := step_D0_dbl_add_four_even_raw (2 * q + 1) L Z
    have hq2 : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by ring
    rw [hq2] at h1
    have h2 := ih (bumpHead L) ((([1] : List (Fin 2)) ^ 3) +> Z)
    have hb : bumpN q (bumpHead L) = bumpN (q + 1) L := by
      rw [← bumpN_succ q L]
    have hp : ((([1] : List (Fin 2)) ^ (3 * q + 3)) +> ((([1] : List (Fin 2)) ^ 3) +> Z)) =
        ((([1] : List (Fin 2)) ^ (3 * (q + 1) + 3)) +> Z) := by
      have h3 : 3 * (q + 1) + 3 = (3 * q + 3) + 3 := by ring
      rw [h3, list_pow_add [1] (3 * q + 3) 3, listblank_append_right_assoc]
    rw [hb, hp] at h2
    exact stepPlus_trans h1 h2

private theorem step_D0_dbl_add_seven_odd_raw (m' : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft L,
        ((([1] : List (Fin 2)) ^ (2 * m' + 8)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft ((2 * m', 0) :: L)) <{{C}} ((([1] : List (Fin 2)) ^ 9) +> Z)) := by
  have hpow1 : ((([1] : List (Fin 2)) ^ (2 * m' + 8)) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m'
        + 2))) +> ((0 : Fin 2) >> (0 : Fin 2) >> Z)) := by
    have hp : 2 * m' + 8 = 4 + 2 * (m' + 2) := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow1]
  have h1 :=
    step_D0_odd_start (encLeft L) ((([1] : List (Fin 2)) ^ (2 * (m' + 2))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> Z))
  have h2 := roundtrip_A (m' + 2) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) Z
  have hpow2 : ((([1] : List (Fin 2)) ^ (2 * (m' + 2))) +>
    ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Z)) =
      (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 3) +> Z))) := by
    have hp : 2 * (m' + 2) = 2 + 2 * (m' + 1) := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow2] at h2
  have h3 := step_A_zero ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L)
    ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 3) +> Z))))
  have h4 :=
    roundtrip_A (m' + 1) ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) ((([1] : List (Fin 2)) ^ 3) +> Z)
  have hpow3 : ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ 3) +>
    Z)) = ((([1] : List (Fin 2)) ^ 6) +> Z) := by
    rfl
  rw [hpow3] at h4
  have h5 := step_A_zero ((0 : Fin 2) >> encLeft L)
    ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ 6) +> Z)))
  rw [← encLeft_zero 0 L] at h5
  have hpow4 : 2 * (m' + 1) = 2 * m' + 2 := by ring
  rw [hpow4] at h5
  have h6 := step_BR_C0_raw (2 * m') ((0, 0) :: L) ((([1] : List (Fin 2)) ^ 6) +> Z)
  simp only [bumpN_cons, Nat.zero_add] at h6
  have hpow5 : ((([1] : List (Fin 2)) ^ 3) +>
    ((([1] : List (Fin 2)) ^ 6) +> Z)) = ((([1] : List (Fin 2)) ^ 9) +> Z) := by
    rfl
  rw [hpow5] at h6
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans
    h5 h6))))

private theorem step_wBase_four_mul_add_two (q : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase (4 * q + 2) L) <{{C}} Z) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft (bumpN (q + 3) L),
        ((([1] : List (Fin 2)) ^ (3 * q + 1)) +> Z)⟩⟩ := by
  have hq : 4 * q + 2 = 2 * (2 * q) + 2 := by ring
  rw [hq]
  have h1 := step_wBase_even_add_two (2 * q) L Z
  have hq2 : 2 * (2 * q) + 1 = 4 * q + 1 := by ring
  rw [hq2] at h1
  have h2 := step_D0_dbl_four_mul_raw q (bumpHead L) Z
  rw [← bumpN_succ (q + 2) L] at h2
  exact stepPlus_trans h1 h2

private theorem step_wBase_four_mul_add_four (q : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase (4 * q + 4) L) <{{C}} Z) [target_tm]⊢⁺
    ⟨some D,
      ⟨0, (0 : Fin 2) >> encLeft ((0, 0) :: bumpN (q + 1) L),
        ((([1] : List (Fin 2)) ^ (3 * q + 3)) +> Z)⟩⟩ := by
  have hq : 4 * q + 4 = 2 * (2 * q + 1) + 2 := by ring
  rw [hq]
  have h1 := step_wBase_even_add_two (2 * q + 1) L Z
  have hq2 : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by ring
  rw [hq2] at h1
  have h2 := step_D0_dbl_four_mul_add_two_raw q (bumpHead L) Z
  rw [← bumpN_succ q L] at h2
  exact stepPlus_trans h1 h2

private theorem step_wBase_odd_add_seven (kp : ℕ) (L : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> wBase (2 * kp + 7) L) <{{C}} Z) [target_tm]⊢⁺
    (((0 : Fin 2) >> encLeft (bumpN (2 * kp + 1) L)) <{{C}} ((([1] : List (Fin 2)) ^ 9) +> Z)) := by
  have hk : 2 * kp + 7 = 2 * (kp + 1) + 5 := by ring
  rw [hk]
  have h1 := step_wBase_odd_add_five (kp + 1) L Z
  have hk2 : 2 * (kp + 1) = 2 * kp + 2 := by ring
  rw [hk2] at h1
  have h2 := step_C0_even_raw kp 0 L ((([1] : List (Fin 2)) ^ 6) +> Z)
  have hp : ((([1] : List (Fin 2)) ^ 3) +>
    ((([1] : List (Fin 2)) ^ 6) +> Z)) = ((([1] : List (Fin 2)) ^ 9) +> Z) := rfl
  rw [hp] at h2
  exact stepPlus_trans h1 h2

private theorem step_wBase_closes_of_sglCount_zero (c : ℕ) (L : List (ℕ × ℕ)) (items : List RItem)
  (S : List (ℕ × ℕ))
    (h0 : sglCount items = 0) :
    ClosesToStack (((0 : Fin 2) >> wBase c L) <{{C}} encItems (encRight S) items) := by
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m'
    · exact
        ⟨evalInner .D0 ((0, 0) :: L) items S, step_wBase_zero L _,
          Or.inl (isInStack_evalInner .D0 _ _ _ h0)⟩
    · rcases Nat.even_or_odd m' with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq : q + q + 1 + (q + q + 1) = 4 * q + 2 := by omega
        rw [hq]
        have h1 := step_wBase_four_mul_add_two q L (encItems (encRight S) items)
        rw [pow_one_append_encItems_S (3 * q + 1) items S] at h1
        exact
          ⟨evalInner .D0 (bumpN (q + 3) L) (bumpItems (3 * q + 1) items) (bumpS (3 * q + 1) items
            S),
          h1, Or.inl (isInStack_evalInner .D0 _ _ _ (by simp [h0]))⟩
      · have hq : 2 * q + 1 + 1 + (2 * q + 1 + 1) = 4 * q + 4 := by omega
        rw [hq]
        have h1 := step_wBase_four_mul_add_four q L (encItems (encRight S) items)
        rw [pow_one_append_encItems_S (3 * q + 3) items S] at h1
        exact
          ⟨evalInner .D0 ((0,
            0) :: bumpN (q + 1) L) (bumpItems (3 * q + 3) items) (bumpS (3 * q + 3) items S),
          h1, Or.inl (isInStack_evalInner .D0 _ _ _ (by simp [h0]))⟩
  · rcases m with _ | _ | _ | kp
    · exact
        ⟨evalInner .BR ((0, 0) :: L) items S, step_wBase_one L _,
          Or.inl (isInStack_evalInner .BR _ _ _ h0)⟩
    · have h1 := step_wBase_three L (encItems (encRight S) items)
      rw [pow_one_append_encItems_S 3 items S] at h1
      exact ⟨evalInner .BR (bumpHead L) (bumpItems 3 items) (bumpS 3 items S),
        h1, Or.inl (isInStack_evalInner .BR _ _ _ (by simp [h0]))⟩
    · have h1 := step_wBase_odd_add_five 0 L (encItems (encRight S) items)
      rw [pow_one_append_encItems_S 6 items S] at h1
      exact ⟨evalInner .C0 ((0, 0) :: L) (bumpItems 6 items) (bumpS 6 items S),
        h1, Or.inl (isInStack_evalInner .C0 _ _ _ (by simp [h0]))⟩
    · have hk : 2 * (kp + 3) + 1 = 2 * kp + 7 := by omega
      rw [hk]
      have h1 := step_wBase_odd_add_seven kp L (encItems (encRight S) items)
      rw [pow_one_append_encItems_S 9 items S] at h1
      exact ⟨evalInner .C0 (bumpN (2 * kp + 1) L) (bumpItems 9 items) (bumpS 9 items S),
        h1, Or.inl (isInStack_evalInner .C0 _ _ _ (by simp [h0]))⟩

private theorem step_U_C0_aux (n : ℕ) :
    ∀ (c u : ℕ) (U' : List ℕ) (L : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ)),
      U'.length = n →
      ∃ c' items' S',
        ((((0 : Fin 2) >> encU (wBase c L) (u :: U')) <{{C}} encItems (encRight S) items)
          [target_tm]⊢⁺
          (((0 : Fin 2) >> wBase c' L) <{{C}} encItems (encRight S') items')) ∧
        sglCount items' = sglCount items ∧
        ((c' = c ∧ items'.length ≤ U'.length + 1 + items.length) ∨
          items'.length ≤ U'.length + items.length) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c u U' L items S hlen
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k + k = 2 * k := by ring
      rw [hk]
      have h1 := step_C0_odd_any k (encU (wBase c L) U') (encItems (encRight S) items)
      change ((((0 : Fin 2) >> encU (wBase c L) ((2 * k) :: U')) <{{C}} encItems (encRight S)
        items) [target_tm]⊢⁺
        (((0 : Fin 2) >> encU (wBase c L) U') <{{C}} encItems (encRight S) (.dbl (2 * k) ::
          items))) at h1
      rcases U' with _ | ⟨u₂, U''⟩
      · refine ⟨c, .dbl (2 * k) :: items, S, h1, rfl, Or.inl ⟨rfl, by simp⟩⟩
      · obtain ⟨c', items', S', h2, hsgl, hlen'⟩ :=
          ih U''.length (by simp [← hlen]) c u₂ U'' L (.dbl (2 * k) :: items) S rfl
        refine ⟨c', items', S', stepPlus_trans h1 h2, hsgl, ?_⟩
        simp only [List.length_cons] at hlen' ⊢
        rcases hlen' with ⟨rfl, hle⟩ | hle
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr (by omega)
    · have h1 := step_C0_even_any k (encU (wBase c L) U') (encItems (encRight S) items)
      change ((((0 : Fin 2) >> encU (wBase c L) ((2 * k + 1) :: U')) <{{C}} encItems (encRight S)
        items) [target_tm]⊢⁺
        (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k + 1)) +> encU (wBase c L) U')) <{{C}}
          ((([1] : List (Fin 2)) ^ 3) +> encItems (encRight S) items))) at h1
      rw [pow_one_append_encItems_S 3 items S] at h1
      rcases U' with _ | ⟨u₂, U''⟩
      · simp only [encU_nil, pow_one_wBase] at h1
        refine ⟨c + (2 * k + 1), bumpItems 3 items, bumpS 3 items S, h1, by simp, Or.inr (by simp)⟩
      · rw [pow_one_encU (2 * k + 1) (wBase c L) u₂ U''] at h1
        obtain ⟨c', items', S', h2, hsgl, hlen'⟩ :=
          ih U''.length (by
            simp [← hlen]) c (u₂ + (2 * k + 1)) U'' L (bumpItems 3 items) (bumpS 3 items S) rfl
        refine ⟨c', items', S', stepPlus_trans h1 h2, by simpa using hsgl, ?_⟩
        simp only [List.length_cons, length_bumpItems] at hlen' ⊢
        rcases hlen' with ⟨_, hle⟩ | hle <;> exact Or.inr (by omega)

private theorem closes_of_encU_C0 (c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (S : List (ℕ × ℕ)) :
    ClosesToStack (((0 : Fin 2) >> encU (wBase c L) U) <{{C}} encRight S) := by
  rcases U with _ | ⟨u, U'⟩
  · exact step_wBase_closes_of_sglCount_zero c L [] S rfl
  · obtain ⟨c', items', S', h2, hsgl, _⟩ := step_U_C0_aux U'.length c u U' L [] S rfl
    exact ClosesToStack.stepPlus h2
      (step_wBase_closes_of_sglCount_zero c' L items' S' (by simpa [sglCount] using hsgl))

private theorem closes_of_pow_encU_C0 (n c : ℕ) (L : List (ℕ × ℕ)) (U : List ℕ) (S : List (ℕ × ℕ)) :
    ClosesToStack (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +>
      encU (wBase c L) U)) <{{C}} encRight S) := by
  rcases U with _ | ⟨u, U'⟩
  · simp only [encU_nil, pow_one_wBase]
    exact closes_of_encU_C0 (c + n) L [] S
  · rw [pow_one_encU]
    exact closes_of_encU_C0 c L ((u + n) :: U') S

private theorem step_B_empty_right_encU (c u : ℕ) (U' : List ℕ) (L : List (ℕ × ℕ)) :
    ClosesToStack ((encU (wBase c L) (u :: U')) {{B}}> default) := by
  have h1 := step_B_empty_right (encU (wBase c L) (u :: U'))
  apply ClosesToStack.stepPlus h1
  simp only [encU_cons]
  rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k + k = 2 * k := by ring
    rw [hk]
    have h2 := step_CL_odd_any k (encU (wBase c L) U') (encRight [(0, 0)])
    rw [pow_one_encRight (2 * k + 2) [(0, 0)]] at h2
    exact ClosesToStack.stepPlus h2 (closes_of_encU_C0 c L U' (bumpN (2 * k + 2) [(0, 0)]))
  · have hk : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [hk]
    have h2 := step_CL_even_any (k + 1) (encU (wBase c L) U') (encRight [(0, 0)])
    have hpow1 : ((([1] : List (Fin 2)) ^ (2 * (k + 1) + 1)) +> encRight [(0, 0)]) =
        ((([1] : List (Fin 2)) ^ ((2 * k + 2) + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> default)) :=
          by
      rw [encRight_zero 0 [], encRight_nil]
      have hp : (2 * k + 2) + 2 = (2 * (k + 1) + 1) + 1 := by ring
      rw [hp, list_pow_add [1] (2 * (k + 1) + 1) 1, listblank_append_right_assoc]
      rfl
    rw [hpow1] at h2
    have h3 := step_BR_C0_any (2 * k + 2) ((1 : Fin 2) >> encU (wBase c L) U') default
    have hpow2 : ((([1] : List (Fin 2)) ^ (2 * k + 2)) +> ((1 : Fin 2) >> encU (wBase c L) U')) =
        ((([1] : List (Fin 2)) ^ (2 * k + 3)) +> encU (wBase c L) U') := by
      have hp : 2 * k + 3 = (2 * k + 2) + 1 := by ring
      rw [hp, list_pow_add [1] (2 * k + 2) 1, listblank_append_right_assoc]
      rfl
    have hpow3 : ((([1] : List (Fin 2)) ^ 3) +> default) = encRight (bumpN 3 []) := by
      rw [← encRight_nil, pow_one_encRight 3 []]
    rw [hpow2, hpow3] at h3
    exact ClosesToStack.stepPlus (stepPlus_trans h2 h3)
      (closes_of_pow_encU_C0 (2 * k + 3) c L U' (bumpN 3 []))

private theorem step_U_B_aux (c : ℕ) (L : List (ℕ × ℕ)) (rest : List RItem) (S : List (ℕ × ℕ)) :
    ∀ (u : ℕ) (U' : List ℕ),
      ClosesToStack ((encU (wBase c L) (u :: U')) {{B}}> encItems (encRight S) rest) ∨
      ∃ c' items' S',
        (((encU (wBase c L) (u :: U')) {{B}}> encItems (encRight S) rest) [target_tm]⊢⁺
          (((0 : Fin 2) >> wBase c' L) <{{C}} encItems (encRight S') items')) ∧
        sglCount items' ≤ sglCount rest ∧
        ((c' = c ∧ items'.length ≤ U'.length + rest.length) ∨
          items'.length + 1 ≤ U'.length + rest.length) := by
  induction rest with
  | nil =>
    intro u U'
    left
    simp only [encItems]
    rcases S with _ | ⟨⟨_ | d, b⟩, S'⟩
    · rw [encRight_nil]
      exact step_B_empty_right_encU c u U' L
    · rw [encRight_zero]
      exact ⟨_, step_B_halt_zero_zero _ _, Or.inr rfl⟩
    · rw [encRight_pow (d + 1) b S']
      have h1 := step_B_dbl_encU d (wBase c L) u U' (encRight S')
      rw [pow_one_encRight 3 S'] at h1
      exact ClosesToStack.stepPlus h1 (closes_of_encU_C0 c L ((u + d) :: U') (bumpN 3 S'))
  | cons x rest₂ ih =>
    intro u U'
    cases x with
    | sgl m' =>
      have h1 := step_B_sgl_encU m' (wBase c L) u U' (encItems (encRight S) rest₂)
      change (((encU (wBase c L) (u :: U')) {{B}}> encItems (encRight S) (.sgl m' :: rest₂))
        [target_tm]⊢⁺
        ((encU (wBase c L) (0 :: (u + m' + 1) :: U')) {{B}}> encItems (encRight S) rest₂)) at h1
      rcases ih 0 ((u + m' + 1) :: U') with hcl | ⟨c', items', S', h2, hsgl, hlen'⟩
      · exact Or.inl (ClosesToStack.stepPlus h1 hcl)
      · right
        refine ⟨c', items', S', stepPlus_trans h1 h2, ?_, ?_⟩
        · simp only [sglCount]; omega
        · simp only [List.length_cons] at hlen' ⊢
          rcases hlen' with ⟨rfl, hle⟩ | hle
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr (by omega)
    | dbl d =>
      rcases d with _ | d'
      · left
        exact ⟨_, step_B_halt_zero_zero _ _, Or.inr rfl⟩
      · right
        have h1 := step_B_dbl_encU d' (wBase c L) u U' (encItems (encRight S) rest₂)
        change (((encU (wBase c L) (u :: U')) {{B}}> encItems (encRight S) (.dbl (d' + 1) ::
          rest₂)) [target_tm]⊢⁺
          (((0 : Fin 2) >> encU (wBase c L) ((u + d') :: U')) <{{C}} ((([1] : List (Fin 2)) ^ 3) +>
            encItems (encRight S) rest₂))) at h1
        rw [pow_one_append_encItems_S 3 rest₂ S] at h1
        obtain ⟨c', items', S', h2, hsgl, hlen'⟩ :=
          step_U_C0_aux U'.length c (u + d') U' L (bumpItems 3 rest₂) (bumpS 3 rest₂ S) rfl
        refine ⟨c', items', S', stepPlus_trans h1 h2, ?_, ?_⟩
        · simp only [sglCount, sglCount_bumpItems] at hsgl ⊢; omega
        · simp only [List.length_cons, length_bumpItems] at hlen' ⊢
          rcases hlen' with ⟨rfl, hle⟩ | hle
          · exact Or.inl ⟨rfl, by omega⟩
          · exact Or.inr (by omega)

private def Inv (m : InnerMode) (Lw : List (ℕ × ℕ)) : Prop :=
  WL Lw ≥ 1 ∧ (m = .D0 → WL Lw ≥ 2)

private theorem Inv_C0 {Lw : List (ℕ × ℕ)} (h : WL Lw ≥ 1) : Inv .C0 Lw := ⟨h, fun h0 => by
  cases h0⟩
private theorem Inv_BR {Lw : List (ℕ × ℕ)} (h : WL Lw ≥ 1) : Inv .BR Lw := ⟨h, fun h0 => by
  cases h0⟩
private theorem Inv_D0 {Lw : List (ℕ × ℕ)} (h : WL Lw ≥ 2) : Inv .D0 Lw := ⟨by omega, fun _ => h⟩

private theorem StepDec.of_W2 {m' m : InnerMode} {Lw' Lw : List (ℕ × ℕ)} {items' items : List RItem}
    (h : W2 m' Lw' items' < W2 m Lw items) : StepDec m' Lw' items' m Lw items :=
  Or.inl h

private theorem StepDec.of_lastA {m' m : InnerMode} {Lw' Lw : List (ℕ × ℕ)} {items' items : List
  RItem}
    (h1 : W2 m' Lw' items' = W2 m Lw items) (h2 : lastA Lw' < lastA Lw) :
    StepDec m' Lw' items' m Lw items :=
  Or.inr ⟨h1, Or.inl h2⟩

private theorem StepDec.of_mid {m' m : InnerMode} {Lw' Lw : List (ℕ × ℕ)} {items' items : List
  RItem}
    (h1 : W2 m' Lw' items' = W2 m Lw items) (h2 : lastA Lw' = lastA Lw)
    (h3 : mid m' Lw' items' < mid m Lw items) :
    StepDec m' Lw' items' m Lw items :=
  Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩

private theorem StepDec.of_c0Part {m' m : InnerMode} {Lw' Lw : List (ℕ × ℕ)} {items' items : List
  RItem}
    (h1 : W2 m' Lw' items' = W2 m Lw items) (h2 : lastA Lw' = lastA Lw)
    (h3 : mid m' Lw' items' = mid m Lw items) (h4 : c0Part m' items' < c0Part m items) :
    StepDec m' Lw' items' m Lw items :=
  Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, h4⟩⟩⟩

private theorem StepDec.of_D0_to_nonD0 {m' : InnerMode} {Lw' Lw : List (ℕ × ℕ)} {items' items :
  List RItem}
    (hm' : m' ≠ .D0)
    (hW : W2 m' Lw' items' ≤ W2 .D0 Lw items)
    (hL : W2 m' Lw' items' = W2 .D0 Lw items → lastA Lw' = lastA Lw) :
    StepDec m' Lw' items' .D0 Lw items := by
  rcases Nat.lt_or_eq_of_le hW with hlt | heq
  · exact StepDec.of_W2 hlt
  · apply StepDec.of_mid heq (hL heq)
    have hmid := mid_nonD0_lt_three_W2_succ m' Lw' items' hm'
    have hmidD0 : mid .D0 Lw items = 3 * (W2 .D0 Lw items + 1) + items.length := rfl
    omega

private theorem StepDec.of_D0_to_D0 {Lw' Lw : List (ℕ × ℕ)} {items' items : List RItem}
    (hlen : items'.length < items.length)
    (hW : W2 .D0 Lw' items' ≤ W2 .D0 Lw items)
    (hL : W2 .D0 Lw' items' = W2 .D0 Lw items → lastA Lw' = lastA Lw) :
    StepDec .D0 Lw' items' .D0 Lw items := by
  rcases Nat.lt_or_eq_of_le hW with hlt | heq
  · exact StepDec.of_W2 hlt
  · apply StepDec.of_mid heq (hL heq)
    simp only [mid, heq]
    omega

private theorem step_wBase_from_D0 (c' : ℕ) (Lw : List (ℕ × ℕ)) (items items' : List RItem) (S' :
  List (ℕ × ℕ))
    (hWL : WL Lw ≥ 2) (hlen : items'.length < items.length) :
    ∃ m' Lw' items'' S'',
      ((((0 : Fin 2) >> wBase c' Lw) <{{C}} encItems (encRight S') items') [target_tm]⊢⁺
        evalInner m' Lw' items'' S'') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items'' .D0 Lw items := by
  have hWL1 : WL Lw ≥ 1 := by omega
  have hne : Lw ≠ [] := ne_nil_of_WL_pos hWL1
  rcases Nat.even_or_odd c' with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m'
    · refine ⟨.D0, (0, 0) :: Lw, items', S', step_wBase_zero Lw _, Inv_D0 (by simp; omega), ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, WL_zero]
      omega
    · rcases Nat.even_or_odd m' with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq : q + q + 1 + (q + q + 1) = 4 * q + 2 := by omega
        rw [hq]
        have h1 := step_wBase_four_mul_add_two q Lw (encItems (encRight S') items')
        rw [pow_one_append_encItems_S (3 * q + 1) items' S'] at h1
        have hb := WL_bumpN_pos_cases (q + 3) (by omega) hWL1
        refine ⟨.D0, bumpN (q + 3) Lw, bumpItems (3 * q + 1) items', bumpS (3 * q + 1) items' S',
          h1, Inv_D0 hb.1, ?_⟩
        apply StepDec.of_W2
        simp only [W2, isD0, length_bumpItems]
        rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
      · have hq : 2 * q + 1 + 1 + (2 * q + 1 + 1) = 4 * q + 4 := by omega
        rw [hq]
        have h1 := step_wBase_four_mul_add_four q Lw (encItems (encRight S') items')
        rw [pow_one_append_encItems_S (3 * q + 3) items' S'] at h1
        have hb := WL_bumpN_pos_cases (q + 1) (by omega) hWL1
        have hne' : bumpN (q + 1) Lw ≠ [] := ne_nil_of_WL_pos (by have := hb.1; omega)
        refine
          ⟨.D0, (0, 0) :: bumpN (q + 1) Lw, bumpItems (3 * q + 3) items',
            bumpS (3 * q + 3) items' S',
          h1, Inv_D0 (by simp only [WL_zero]; have := hb.1; omega), ?_⟩
        apply StepDec.of_D0_to_D0 (by simp [hlen])
        · simp only [W2, isD0, WL_zero, length_bumpItems]
          rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
        · intro heq
          simp only [W2, isD0, WL_zero, length_bumpItems] at heq
          rcases hb.2.2.2 with h1' | ⟨h1', _, hlast⟩
          · omega
          · rw [lastA_cons_of_ne_nil (0, 0) hne', hlast hWL]
  · rcases m with _ | _ | _ | kp
    · refine ⟨.BR, (0, 0) :: Lw, items', S', step_wBase_one Lw _, Inv_BR (by simp), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, WL_zero]; omega
      · intro _; exact lastA_cons_of_ne_nil (0, 0) hne
    · have h1 := step_wBase_three Lw (encItems (encRight S') items')
      rw [pow_one_append_encItems_S 3 items' S'] at h1
      have hb := WL_bumpHead_cases hWL1
      refine ⟨.BR, bumpHead Lw, bumpItems 3 items', bumpS 3 items' S',
        h1, Inv_BR (by have := hb.1; omega), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, length_bumpItems]
        rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
      · intro heq
        simp only [W2, isD0, length_bumpItems] at heq
        rcases hb.2.2.2 with h1' | ⟨h1', _, hlast⟩
        · omega
        · exact hlast hWL
    · have h1 := step_wBase_odd_add_five 0 Lw (encItems (encRight S') items')
      rw [pow_one_append_encItems_S 6 items' S'] at h1
      refine ⟨.C0, (0, 0) :: Lw, bumpItems 6 items', bumpS 6 items' S',
        h1, Inv_C0 (by simp), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, WL_zero, length_bumpItems]; omega
      · intro _; exact lastA_cons_of_ne_nil (0, 0) hne
    · have hk : 2 * (kp + 3) + 1 = 2 * kp + 7 := by omega
      rw [hk]
      have h1 := step_wBase_odd_add_seven kp Lw (encItems (encRight S') items')
      rw [pow_one_append_encItems_S 9 items' S'] at h1
      have hb := WL_bumpN_pos_cases (2 * kp + 1) (by omega) hWL1
      refine ⟨.C0, bumpN (2 * kp + 1) Lw, bumpItems 9 items', bumpS 9 items' S',
        h1, Inv_C0 (by have := hb.1; omega), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, length_bumpItems]
        rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
      · intro heq
        simp only [W2, isD0, length_bumpItems] at heq
        rcases hb.2.2.2 with h1' | ⟨h1', _, hlast⟩
        · omega
        · exact hlast hWL

private theorem step_wBase_from_C0_pair (k b' b₂ c' : ℕ) (items items' : List RItem) (S' : List (ℕ
  × ℕ))
    (hlen' : (c' = 2 * k ∧ items'.length ≤ items.length) ∨ items'.length + 1 ≤ items.length) :
    ∃ m' Lw' items'' S'',
      ((((0 : Fin 2) >> wBase c' [(0, 0)]) <{{C}} encItems (encRight S') items') [target_tm]⊢⁺
        evalInner m' Lw' items'' S'') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items'' .C0 [(0, b'), (2 * k, b₂)] items := by
  have hWL_pair : WL [(2 * k, b₂)] ≥ 1 ∧ (k > 0 → WL [(2 * k, b₂)] = 2) := by
    rcases k with _ | k'
    · simp
    · have hk : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [hk]; simp
  rcases Nat.even_or_odd c' with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m'
    · refine ⟨.D0, [(0, 0), (0, 0)], items', S', step_wBase_zero [(0, 0)] _, Inv_D0 (by simp), ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, WL_zero, WL_nil]
      rcases hlen' with ⟨_, hle⟩ | hle <;> omega
    · rcases Nat.even_or_odd m' with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq : q + q + 1 + (q + q + 1) = 4 * q + 2 := by omega
        rw [hq]
        have h1 := step_wBase_four_mul_add_two q [(0, 0)] (encItems (encRight S') items')
        rw [pow_one_append_encItems_S (3 * q + 1) items' S'] at h1
        have hb := WL_bumpN_pos_cases (q + 3) (by omega) (by simp : WL [(0, 0)] ≥ 1)
        refine
          ⟨.D0, bumpN (q + 3) [(0, 0)], bumpItems (3 * q + 1) items', bumpS (3 * q + 1) items' S',
          h1, Inv_D0 hb.1, ?_⟩
        apply StepDec.of_W2
        simp only [W2, isD0, length_bumpItems, WL_bumpN_succ, WL_zero, WL_nil]
        rcases hlen' with ⟨_, hle⟩ | hle <;> omega
      · have hq : 2 * q + 1 + 1 + (2 * q + 1 + 1) = 4 * q + 4 := by omega
        rw [hq]
        have h1 := step_wBase_four_mul_add_four q [(0, 0)] (encItems (encRight S') items')
        rw [pow_one_append_encItems_S (3 * q + 3) items' S'] at h1
        have hb := WL_bumpN_pos_cases (q + 1) (by omega) (by simp : WL [(0, 0)] ≥ 1)
        refine
          ⟨.D0, (0, 0) :: bumpN (q + 1) [(0, 0)], bumpItems (3 * q + 3) items',
            bumpS (3 * q + 3) items' S',
          h1, Inv_D0 (by simp only [WL_zero]; have := hb.1; omega), ?_⟩
        apply StepDec.of_W2
        simp only [W2, isD0, WL_zero, WL_bumpN_succ, WL_nil, length_bumpItems]
        rcases hlen' with ⟨hc, hle⟩ | hle
        · have hkpos : k > 0 := by omega
          have h3 := hWL_pair.2 hkpos
          omega
        · omega
  · have hle : items'.length + 1 ≤ items.length := by
      rcases hlen' with ⟨hc, _⟩ | hle
      · omega
      · exact hle
    rcases m with _ | _ | _ | kp
    · refine ⟨.BR, [(0, 0), (0, 0)], items', S', step_wBase_one [(0, 0)] _, Inv_BR (by simp), ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, WL_zero, WL_nil]
      omega
    · have h1 := step_wBase_three [(0, 0)] (encItems (encRight S') items')
      rw [pow_one_append_encItems_S 3 items' S'] at h1
      refine ⟨.BR, bumpHead [(0, 0)], bumpItems 3 items', bumpS 3 items' S',
        h1, Inv_BR (by simp), ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, WL_bumpHead, WL_zero, WL_nil, length_bumpItems]
      omega
    · have h1 := step_wBase_odd_add_five 0 [(0, 0)] (encItems (encRight S') items')
      rw [pow_one_append_encItems_S 6 items' S'] at h1
      refine ⟨.C0, [(0, 0), (0, 0)], bumpItems 6 items', bumpS 6 items' S',
        h1, Inv_C0 (by simp), ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, WL_zero, WL_nil, length_bumpItems]
      omega
    · have hk : 2 * (kp + 3) + 1 = 2 * kp + 7 := by omega
      rw [hk]
      have h1 := step_wBase_odd_add_seven kp [(0, 0)] (encItems (encRight S') items')
      rw [pow_one_append_encItems_S 9 items' S'] at h1
      have hb := WL_bumpN_pos_cases (2 * kp + 1) (by omega) (by simp : WL [(0, 0)] ≥ 1)
      refine ⟨.C0, bumpN (2 * kp + 1) [(0, 0)], bumpItems 9 items', bumpS 9 items' S',
        h1, Inv_C0 (by have := hb.1; omega), ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, WL_bumpN_succ, WL_zero, WL_nil, length_bumpItems]
      omega

private theorem step_inner_D0_sgl (m₀ : ℕ) (Lw : List (ℕ × ℕ)) (rest : List RItem) (S : List (ℕ ×
  ℕ))
    (hInv : Inv .D0 Lw) :
    ClosesToStack (evalInner .D0 Lw (.sgl m₀ :: rest) S) ∨
    ∃ m' Lw' items' S',
      ((evalInner .D0 Lw (.sgl m₀ :: rest) S) [target_tm]⊢⁺ evalInner m' Lw' items' S') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items' .D0 Lw (.sgl m₀ :: rest) := by
  have hWL : WL Lw ≥ 2 := hInv.2 rfl
  have h1 := step_D0_sgl_wBase m₀ Lw (encItems (encRight S) rest)
  change ((evalInner .D0 Lw (.sgl m₀ :: rest) S) [target_tm]⊢⁺
    ((encU (wBase m₀ Lw) [0]) {{B}}> encItems (encRight S) rest)) at h1
  rcases step_U_B_aux m₀ Lw rest S 0 [] with hcl | ⟨c', items', S', h2, _, hlen'⟩
  · exact Or.inl (ClosesToStack.stepPlus h1 hcl)
  · right
    have hlt : items'.length < (.sgl m₀ :: rest).length := by
      simp only [List.length_cons, List.length_nil] at hlen' ⊢
      rcases hlen' with ⟨_, hle⟩ | hle <;> omega
    obtain ⟨m', Lw', items'', S'', h3, hInv', hDec⟩ :=
      step_wBase_from_D0 c' Lw (.sgl m₀ :: rest) items' S' hWL hlt
    exact ⟨m', Lw', items'', S'', stepPlus_trans h1 (stepPlus_trans h2 h3), hInv', hDec⟩

private theorem step_inner_D0_dbl (d : ℕ) (Lw : List (ℕ × ℕ)) (rest : List RItem) (S : List (ℕ × ℕ))
    (hInv : Inv .D0 Lw) :
    ClosesToStack (evalInner .D0 Lw (.dbl d :: rest) S) ∨
    ∃ m' Lw' items' S',
      ((evalInner .D0 Lw (.dbl d :: rest) S) [target_tm]⊢⁺ evalInner m' Lw' items' S') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items' .D0 Lw (.dbl d :: rest) := by
  have hWL : WL Lw ≥ 2 := hInv.2 rfl
  have hWL1 : WL Lw ≥ 1 := by omega
  have hne : Lw ≠ [] := ne_nil_of_WL_pos hWL1
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · right
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hd : q + q + (q + q) = 4 * q := by ring
      rw [hd]
      have h1 := step_D0_dbl_four_mul_raw q Lw (encItems (encRight S) rest)
      rw [pow_one_append_encItems_S (3 * q + 1) rest S] at h1
      have hb := WL_bumpN_pos_cases (q + 2) (by omega) hWL1
      refine ⟨.D0, bumpN (q + 2) Lw, bumpItems (3 * q + 1) rest, bumpS (3 * q + 1) rest S,
        h1, Inv_D0 hb.1, ?_⟩
      apply StepDec.of_W2
      simp only [W2, isD0, List.length_cons, length_bumpItems]
      rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
    · have hd : 2 * q + 1 + (2 * q + 1) = 4 * q + 2 := by ring
      rw [hd]
      have h1 := step_D0_dbl_four_mul_add_two_raw q Lw (encItems (encRight S) rest)
      rw [pow_one_append_encItems_S (3 * q + 3) rest S] at h1
      rcases q with _ | q'
      · simp only [Nat.mul_zero, Nat.zero_add, bumpN_zero] at h1 ⊢
        refine ⟨.D0, (0, 0) :: Lw, bumpItems 3 rest, bumpS 3 rest S,
          h1, Inv_D0 (by simp; omega), ?_⟩
        apply StepDec.of_W2
        simp only [W2, isD0, WL_zero, List.length_cons, length_bumpItems]
        omega
      · have hb := WL_bumpN_pos_cases (q' + 1) (by omega) hWL1
        have hne' : bumpN (q' + 1) Lw ≠ [] := ne_nil_of_WL_pos (by have := hb.1; omega)
        refine
          ⟨.D0, (0, 0) :: bumpN (q' + 1) Lw, bumpItems (3 * (q' + 1) + 3) rest,
            bumpS (3 * (q' + 1) + 3) rest S,
          h1, Inv_D0 (by simp only [WL_zero]; have := hb.1; omega), ?_⟩
        apply StepDec.of_D0_to_D0 (by simp)
        · simp only [W2, isD0, WL_zero, List.length_cons, length_bumpItems]
          rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
        · intro heq
          simp only [W2, isD0, WL_zero, List.length_cons, length_bumpItems] at heq
          rcases hb.2.2.2 with h1' | ⟨h1', _, hlast⟩
          · omega
          · rw [lastA_cons_of_ne_nil (0, 0) hne', hlast hWL]
  · rcases m with _ | _ | _ | _ | mp
    · left
      exact ⟨_, step_D0_dbl_one_halt Lw _, Or.inr rfl⟩
    · right
      have h1 := step_D0_dbl_three_raw Lw (encItems (encRight S) rest)
      rw [pow_one_append_encItems_S 3 rest S] at h1
      refine ⟨.BR, (0, 0) :: Lw, bumpItems 3 rest, bumpS 3 rest S,
        h1, Inv_BR (by simp), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, WL_zero, List.length_cons, length_bumpItems]; omega
      · intro _; exact lastA_cons_of_ne_nil (0, 0) hne
    · right
      have h1 := step_D0_dbl_five_raw Lw (encItems (encRight S) rest)
      rw [pow_one_append_encItems_S 6 rest S] at h1
      have hb := WL_bumpHead_cases hWL1
      refine ⟨.BR, bumpHead Lw, bumpItems 6 rest, bumpS 6 rest S,
        h1, Inv_BR (by have := hb.1; omega), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, List.length_cons, length_bumpItems]
        rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
      · intro heq
        simp only [W2, isD0, List.length_cons, length_bumpItems] at heq
        rcases hb.2.2.2 with h1' | ⟨h1', _, hlast⟩
        · omega
        · exact hlast hWL
    · right
      have h1 := step_D0_dbl_add_seven_odd_raw 0 Lw (encItems (encRight S) rest)
      rw [pow_one_append_encItems_S 9 rest S] at h1
      refine ⟨.C0, (0, 0) :: Lw, bumpItems 9 rest, bumpS 9 rest S,
        h1, Inv_C0 (by simp), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, WL_zero, List.length_cons, length_bumpItems]; omega
      · intro _; exact lastA_cons_of_ne_nil (0, 0) hne
    · right
      have hd : 2 * (mp + 4) + 1 = 2 * (mp + 1) + 7 := by ring
      rw [hd]
      have h1 := step_D0_dbl_add_seven_odd_raw (mp + 1) Lw (encItems (encRight S) rest)
      change ((evalInner .D0 Lw (.dbl (2 * (mp + 1) + 7) :: rest) S) [target_tm]⊢⁺
        (((0 : Fin 2) >> encLeft ((2 * mp + 2,
          0) :: Lw)) <{{C}} ((([1] : List (Fin 2)) ^ 9) +> encItems (encRight S) rest))) at h1
      have h2 := step_C0_even_raw mp 0 Lw ((([1] : List (Fin 2)) ^ 9) +> encItems (encRight S) rest)
      have hp : ((([1] : List (Fin 2)) ^ 3) +>
        ((([1] : List (Fin 2)) ^ 9) +> encItems (encRight S) rest)) =
          ((([1] : List (Fin 2)) ^ 12) +> encItems (encRight S) rest) := rfl
      rw [hp, pow_one_append_encItems_S 12 rest S] at h2
      have hb := WL_bumpN_pos_cases (2 * mp + 1) (by omega) hWL1
      refine ⟨.C0, bumpN (2 * mp + 1) Lw, bumpItems 12 rest, bumpS 12 rest S,
        stepPlus_trans h1 h2, Inv_C0 (by have := hb.1; omega), ?_⟩
      apply StepDec.of_D0_to_nonD0 (by decide)
      · simp only [W2, isD0, List.length_cons, length_bumpItems]
        rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
      · intro heq
        simp only [W2, isD0, List.length_cons, length_bumpItems] at heq
        rcases hb.2.2.2 with h1' | ⟨h1', _, hlast⟩
        · omega
        · exact hlast hWL

private theorem step_inner_BR (Lw : List (ℕ × ℕ)) (x : RItem) (rest : List RItem) (S : List (ℕ × ℕ))
    (hInv : Inv .BR Lw) :
    ClosesToStack (evalInner .BR Lw (x :: rest) S) ∨
    ∃ m' Lw' items' S',
      ((evalInner .BR Lw (x :: rest) S) [target_tm]⊢⁺ evalInner m' Lw' items' S') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items' .BR Lw (x :: rest) := by
  have hWL1 : WL Lw ≥ 1 := hInv.1
  have hne : Lw ≠ [] := ne_nil_of_WL_pos hWL1
  cases x with
  | sgl d =>
    right
    have h1 := absorb_B_single_zero_any (d + 1) ((1, 0) :: Lw) (encItems (encRight S) rest)
    have hd : d + 1 + 2 = d + 3 := by ring
    have hb : bumpN (d + 1) ((1, 0) :: Lw) = (d + 2, 0) :: Lw := by
      simp only [bumpN_cons]
      have : 1 + (d + 1) = d + 2 := by ring
      rw [this]
    rw [hd, hb] at h1
    refine ⟨.BR, (d + 2, 0) :: Lw, rest, S, h1, Inv_BR (WL_pos_of_cons _ _), ?_⟩
    apply StepDec.of_mid
    · simp only [W2, isD0, WL_succ, List.length_cons]; omega
    · exact lastA_cons_of_ne_nil (d + 2, 0) hne
    · simp only [mid, zeroCount_succ, sglCount, List.length_cons]; omega
  | dbl d =>
    rcases d with _ | d'
    · left
      exact ⟨_, step_B_halt_zero_zero _ _, Or.inr rfl⟩
    · right
      rcases Nat.even_or_odd d' with ⟨kk, rfl⟩ | ⟨kk, rfl⟩
      · have hd : kk + kk = 2 * kk := by ring
        rw [hd]
        have h1 := step_BR_C0_raw (2 * kk) ((1, 0) :: Lw) (encItems (encRight S) rest)
        have hb : bumpN (2 * kk) ((1, 0) :: Lw) = (2 * kk + 1, 0) :: Lw := by
          simp only [bumpN_cons, Nat.add_comm 1 (2 * kk)]
        rw [hb, pow_one_append_encItems_S 3 rest S] at h1
        have h2 := step_C0_odd_raw kk 0 Lw (encItems (encRight (bumpS 3 rest S)) (bumpItems 3 rest))
        refine ⟨.C0, Lw, .dbl (2 * kk) :: bumpItems 3 rest, bumpS 3 rest S,
          stepPlus_trans h1 h2, Inv_C0 hWL1, ?_⟩
        apply StepDec.of_c0Part
        · simp [W2, isD0]
        · rfl
        · simp [mid, sglCount]
        · simp only [c0Part, headD_dbl, isC0]; omega
      · have h1 := step_BR_C0_raw (2 * kk + 1) ((1, 0) :: Lw) (encItems (encRight S) rest)
        have hb : bumpN (2 * kk + 1) ((1, 0) :: Lw) = (2 * kk + 2, 0) :: Lw := by
          simp only [bumpN_cons]
          have : 1 + (2 * kk + 1) = 2 * kk + 2 := by ring
          rw [this]
        rw [hb] at h1
        have h2 :=
          step_C0_even_raw kk 0 Lw ((([1] : List (Fin 2)) ^ 3) +> encItems (encRight S) rest)
        have hp : ((([1] : List (Fin 2)) ^ 3) +>
          ((([1] : List (Fin 2)) ^ 3) +> encItems (encRight S) rest)) =
            ((([1] : List (Fin 2)) ^ 6) +> encItems (encRight S) rest) := rfl
        rw [hp, pow_one_append_encItems_S 6 rest S] at h2
        have hbc := WL_bumpN_pos_cases (2 * kk + 1) (by omega) hWL1
        refine ⟨.C0, bumpN (2 * kk + 1) Lw, bumpItems 6 rest, bumpS 6 rest S,
          stepPlus_trans h1 h2, Inv_C0 (by have := hbc.1; omega), ?_⟩
        apply StepDec.of_W2
        simp only [W2, isD0, List.length_cons, length_bumpItems]
        rcases hbc.2.2.2 with h1' | ⟨h1', _⟩ <;> omega

private theorem step_inner_C0 (Lw : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ))
    (hInv : Inv .C0 Lw) :
    ClosesToStack (evalInner .C0 Lw items S) ∨
    ∃ m' Lw' items' S',
      ((evalInner .C0 Lw items S) [target_tm]⊢⁺ evalInner m' Lw' items' S') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items' .C0 Lw items := by
  have hWL1 : WL Lw ≥ 1 := hInv.1
  rcases Lw with _ | ⟨⟨_ | a', b'⟩, M⟩
  · simp at hWL1
  · rcases M with _ | ⟨⟨a₂, b₂⟩, M''⟩
    · right
      have h1 := step_C0_zero_singleton_raw b' (encItems (encRight S) items)
      refine ⟨.BR, [(0, 0)], items, S, h1, Inv_BR (by simp), ?_⟩
      apply StepDec.of_c0Part
      · simp [W2, isD0]
      · rfl
      · simp [mid]
      · simp only [c0Part, isC0]; omega
    · rcases Nat.even_or_odd a₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k + k = 2 * k := by ring
        rw [hk]
        rcases M'' with _ | ⟨x₃, M'''⟩
        · have h1 := step_C0_zero_even_raw k b' b₂ [] (encItems (encRight S) items)
          have h2 := step_C0_nil_raw (encItems (encRight S) (.sgl (2 * k) :: items))
          have h3 := step_D0_sgl_wBase (2 * k) [(0, 0)] (encItems (encRight S) items)
          have h123 : ((evalInner .C0 [(0, b'), (2 * k, b₂)] items S) [target_tm]⊢⁺
              ((encU (wBase (2 * k) [(0, 0)]) [0]) {{B}}> encItems (encRight S) items)) :=
            stepPlus_trans h1 (stepPlus_trans h2 h3)
          rcases step_U_B_aux (2 * k) [(0, 0)] items S 0 [] with hcl |
            ⟨c', items', S', h4, _, hlen'⟩
          · exact Or.inl (ClosesToStack.stepPlus h123 hcl)
          · right
            have hlen'' : (c' = 2 * k ∧ items'.length ≤ items.length) ∨
              items'.length + 1 ≤ items.length := by
              simpa using hlen'
            obtain ⟨m', Lw', items'', S'', h5, hInv', hDec⟩ :=
              step_wBase_from_C0_pair k b' b₂ c' items items' S' hlen''
            exact ⟨m', Lw', items'', S'', stepPlus_trans h123 (stepPlus_trans h4 h5), hInv', hDec⟩
        · right
          have h1 := step_C0_zero_even_raw k b' b₂ (x₃ :: M''') (encItems (encRight S) items)
          refine
            ⟨.C0, x₃ :: M''', .sgl (2 * k) :: items, S, h1, Inv_C0 (WL_pos_of_cons x₃ M'''), ?_⟩
          rcases k with _ | k'
          · simp only [Nat.mul_zero]
            apply StepDec.of_mid
            · simp only [W2, isD0, WL_zero, List.length_cons]; omega
            · simp [lastA_cons_cons]
            · simp only [mid, zeroCount_zero, sglCount, List.length_cons]; omega
          · apply StepDec.of_W2
            have hk' : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
            rw [hk']
            simp only [W2, isD0, WL_zero, WL_succ, List.length_cons]
            omega
      · right
        have h1 := step_C0_zero_odd_raw k b' b₂ M'' (encItems (encRight S) items)
        rcases M'' with _ | ⟨x₃, M'''⟩
        · refine ⟨.BR, bumpN (2 * k + 3) [], items, S, h1, Inv_BR (by
            simp only [bumpN_nil]; exact WL_pos_of_cons _ _), ?_⟩
          apply StepDec.of_W2
          simp only [W2, isD0, bumpN_nil, WL_succ, WL_zero, WL_nil]
          omega
        · have hb := WL_bumpN_pos_cases (2 * k + 3) (by omega) (WL_pos_of_cons x₃ M''')
          refine ⟨.BR, bumpN (2 * k + 3) (x₃ :: M'''), items, S, h1, Inv_BR (by
            have := hb.1; omega), ?_⟩
          apply StepDec.of_W2
          simp only [W2, isD0, WL_zero, WL_succ]
          rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega
  · right
    rcases Nat.even_or_odd a' with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k + k = 2 * k := by ring
      rw [hk]
      rcases M with _ | ⟨x₂, M'⟩
      · rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have hq : 2 * (q + q) + 1 = 2 * (2 * q) + 1 := by ring
          rw [hq]
          have h1 := step_C0_odd_raw (2 * q) b' [] (encItems (encRight S) items)
          have h2 :=
            step_C0_nil_raw ((([1] : List (Fin 2)) ^ (2 * (2 * q) + 1)) +>
              ((0 : Fin 2) >> (0 : Fin 2) >> encItems (encRight S) items))
          have h12 := stepPlus_trans h1 h2
          have hq2 : 2 * (2 * q) + 1 = 4 * q + 1 := by ring
          rw [hq2] at h12 ⊢
          have h3 := step_D0_dbl_four_mul_raw q [(0, 0)] (encItems (encRight S) items)
          rw [pow_one_append_encItems_S (3 * q + 1) items S] at h3
          have hb := WL_bumpN_pos_cases (q + 2) (by omega) (by simp : WL [(0, 0)] ≥ 1)
          refine
            ⟨.D0, bumpN (q + 2) [(0, 0)], bumpItems (3 * q + 1) items, bumpS (3 * q + 1) items S,
            stepPlus_trans h12 h3, Inv_D0 hb.1, ?_⟩
          apply StepDec.of_W2
          simp only [W2, isD0, WL_bumpN_succ, WL_succ, WL_nil, length_bumpItems]
          omega
        · have h1 := step_C0_odd_raw (2 * q + 1) b' [] (encItems (encRight S) items)
          have h2 :=
            step_C0_nil_raw ((([1] : List (Fin 2)) ^ (2 * (2 * q + 1) + 1)) +>
              ((0 : Fin 2) >> (0 : Fin 2) >> encItems (encRight S) items))
          have h12 := stepPlus_trans h1 h2
          have hq2 : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by ring
          rw [hq2] at h12 ⊢
          have h3 := step_D0_dbl_four_mul_add_two_raw q [(0, 0)] (encItems (encRight S) items)
          rw [pow_one_append_encItems_S (3 * q + 3) items S] at h3
          rcases q with _ | q'
          · simp only [Nat.mul_zero, Nat.zero_add, bumpN_zero] at h12 h3 ⊢
            refine ⟨.D0, [(0, 0), (0, 0)], bumpItems 3 items, bumpS 3 items S,
              stepPlus_trans h12 h3, Inv_D0 (by simp), ?_⟩
            apply StepDec.of_W2
            simp only [W2, isD0, WL_zero, WL_succ, WL_nil, length_bumpItems]
            omega
          · have hb := WL_bumpN_pos_cases (q' + 1) (by omega) (by simp : WL [(0, 0)] ≥ 1)
            refine
              ⟨.D0, (0, 0) :: bumpN (q' + 1) [(0, 0)], bumpItems (3 * (q' + 1) + 3) items,
                bumpS (3 * (q' + 1) + 3) items S,
              stepPlus_trans h12 h3, Inv_D0 (by simp only [WL_zero]; have := hb.1; omega), ?_⟩
            apply StepDec.of_lastA
            · simp only [W2, isD0, WL_zero, WL_bumpN_succ, WL_succ, WL_nil, length_bumpItems]; omega
            · simp only [bumpN_cons, Nat.zero_add, lastA_cons_cons, lastA_singleton]; omega
      · have h1 := step_C0_odd_raw k b' (x₂ :: M') (encItems (encRight S) items)
        refine ⟨.C0, x₂ :: M', .dbl (2 * k) :: items, S, h1, Inv_C0 (WL_pos_of_cons x₂ M'), ?_⟩
        apply StepDec.of_mid
        · simp only [W2, isD0, WL_succ, List.length_cons]; omega
        · simp [lastA_cons_cons]
        · simp only [mid, zeroCount_succ, sglCount, List.length_cons]; omega
    · have hk : 2 * k + 1 + 1 = 2 * k + 2 := by ring
      rw [hk]
      have h1 := step_C0_even_raw k b' M (encItems (encRight S) items)
      rw [pow_one_append_encItems_S 3 items S] at h1
      rcases M with _ | ⟨x₂, M'⟩
      · rcases k with _ | k'
        · simp only [Nat.mul_zero, Nat.zero_add, bumpN_nil] at h1 ⊢
          refine ⟨.C0, [(0, 0)], bumpItems 3 items, bumpS 3 items S, h1, Inv_C0 (by simp), ?_⟩
          apply StepDec.of_W2
          simp only [W2, isD0, WL_zero, WL_succ, WL_nil, length_bumpItems]
          omega
        · refine ⟨.C0, bumpN (2 * (k' + 1) + 1) [], bumpItems 3 items, bumpS 3 items S,
            h1, Inv_C0 (by simp only [bumpN_nil]; exact WL_pos_of_cons _ _), ?_⟩
          have hk' : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
          apply StepDec.of_lastA
          · simp only [W2, isD0, bumpN_nil, hk', WL_succ, WL_nil, length_bumpItems]
          · simp only [bumpN_nil, lastA_singleton]; omega
      · have hb := WL_bumpN_pos_cases (2 * k + 1) (by omega) (WL_pos_of_cons x₂ M')
        refine ⟨.C0, bumpN (2 * k + 1) (x₂ :: M'), bumpItems 3 items, bumpS 3 items S,
          h1, Inv_C0 (by have := hb.1; omega), ?_⟩
        apply StepDec.of_W2
        simp only [W2, isD0, WL_succ, length_bumpItems]
        rcases hb.2.2.2 with h1' | ⟨h1', _⟩ <;> omega

private theorem step_inner_one (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) (S : List
  (ℕ × ℕ))
    (hInv : Inv m Lw) (hsgl : sglCount items > 0) :
    ClosesToStack (evalInner m Lw items S) ∨
    ∃ m' Lw' items' S',
      ((evalInner m Lw items S) [target_tm]⊢⁺ evalInner m' Lw' items' S') ∧
      Inv m' Lw' ∧
      StepDec m' Lw' items' m Lw items := by
  cases m with
  | C0 => exact step_inner_C0 Lw items S hInv
  | BR =>
    rcases items with _ | ⟨x, rest⟩
    · simp [sglCount] at hsgl
    · exact step_inner_BR Lw x rest S hInv
  | D0 =>
    rcases items with _ | ⟨x, rest⟩
    · simp [sglCount] at hsgl
    · cases x with
      | sgl m₀ => exact step_inner_D0_sgl m₀ Lw rest S hInv
      | dbl d => exact step_inner_D0_dbl d Lw rest S hInv

private theorem close_inner (u : ℕ) :
    ∀ (b md cp : ℕ) (m : InnerMode) (Lw : List (ℕ × ℕ)) (items : List RItem) (S : List (ℕ × ℕ)),
      Inv m Lw →
      sglCount items > 0 →
      W2 m Lw items = u →
      lastA Lw = b →
      mid m Lw items = md →
      c0Part m items = cp →
      ClosesToStack (evalInner m Lw items S) := by
  induction u using Nat.strong_induction_on with
  | h u ih_u =>
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih_b =>
      intro md
      induction md using Nat.strong_induction_on with
      | h md ih_md =>
        intro cp
        induction cp using Nat.strong_induction_on with
        | h cp ih_cp =>
          intro m Lw items S hInv hsgl hu hb hmd hcp
          rcases step_inner_one m Lw items S hInv hsgl with hcl |
            ⟨m', Lw', items', S', hstep, hInv', hDec⟩
          · exact hcl
          · rcases Nat.eq_zero_or_pos (sglCount items') with h0 | hpos
            · exact
                ⟨evalInner m' Lw' items' S', hstep,
                  Or.inl (isInStack_evalInner m' Lw' items' S' h0)⟩
            · apply ClosesToStack.stepPlus hstep
              subst hu hb hmd hcp
              rcases hDec with hW | ⟨hW, hL | ⟨hL, hM | ⟨hM, hC⟩⟩⟩
              · exact ih_u _ hW _ _ _ m' Lw' items' S' hInv' hpos rfl rfl rfl rfl
              · exact ih_b _ hL _ _ m' Lw' items' S' hInv' hpos hW rfl rfl rfl
              · exact ih_md _ hM _ m' Lw' items' S' hInv' hpos hW hL rfl rfl
              · exact ih_cp _ hC m' Lw' items' S' hInv' hpos hW hL hM rfl

private theorem close_C0_singleton (a b' : ℕ) (S : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0 [(a, b')] S) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases a with _ | _ | a'
  · refine ⟨cfg_BR [(1, 0), (0, 0)] S, step_C0_zero_singleton b' S,
      Or.inl ⟨.BR, [(1, 0), (0, 0)], S, rfl⟩⟩
  · refine ⟨cfg_D0 [(0, 0)] ((0, 0) :: S),
      stepPlus_trans (step_C0_one b' [] S) (step_C0_nil ((0, 0) :: S)),
      Or.inl ⟨.D0, [(0, 0)], (0, 0) :: S, rfl⟩⟩
  · refine ⟨cfg_CL [(a', b')] ((0, 0) :: S),
      step_C0_add_two a' b' [] S,
      Or.inl ⟨.CL, [(a', b')], (0, 0) :: S, rfl⟩⟩

private theorem close_C0 (M S : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_C0 M S) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases M with _ | ⟨⟨a, b'⟩, _ | ⟨⟨a₂, b₂⟩, M''⟩⟩
  · exact ⟨cfg_D0 [(0, 0)] S, step_C0_nil S, Or.inl ⟨.D0, [(0, 0)], S, rfl⟩⟩
  · exact close_C0_singleton a b' S
  · rcases a with _ | _ | a'
    · rcases Nat.even_or_odd a₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k + k = 2 * k := by ring
        rw [hk]
        have h1 := step_C0_zero_even_raw k b' b₂ M'' (encRight S)
        change ((cfg_C0 ((0, b') :: (2 * k, b₂) :: M'') S) [target_tm]⊢⁺
          (((0 : Fin 2) >> encLeft M'') <{{C}} encItems (encRight S) [.sgl (2 * k)])) at h1
        rcases M'' with _ | ⟨x₃, M'''⟩
        · have h2 := step_C0_nil_raw (encItems (encRight S) [.sgl (2 * k)])
          have h3 := step_D0_sgl_wBase (2 * k) [(0, 0)] (encItems (encRight S) [])
          have h123 : ((cfg_C0 [(0, b'), (2 * k, b₂)] S) [target_tm]⊢⁺
              ((encU (wBase (2 * k) [(0, 0)]) [0]) {{B}}> encItems (encRight S) [])) :=
            stepPlus_trans h1 (stepPlus_trans h2 h3)
          rcases step_U_B_aux (2 * k) [(0, 0)] [] S 0 [] with hcl | ⟨c', items', S', h4, hsgl, _⟩
          · exact ClosesToStack.stepPlus h123 hcl
          · exact ClosesToStack.stepPlus h123
              (ClosesToStack.stepPlus h4
                (step_wBase_closes_of_sglCount_zero c' [(0, 0)] items' S' (by
                  simpa [sglCount] using hsgl)))
        · exact ClosesToStack.stepPlus h1
            (close_inner _ _ _ _ .C0 (x₃ :: M''') [.sgl (2 * k)] S
              (Inv_C0 (WL_pos_of_cons x₃ M''')) (by simp [sglCount]) rfl rfl rfl rfl)
      · exact ⟨cfg_BR ((1, 0) :: bumpN (2 * k + 3) M'') S,
          step_C0_zero_odd k b' b₂ M'' S,
          Or.inl ⟨.BR, (1, 0) :: bumpN (2 * k + 3) M'', S, rfl⟩⟩
    · exact ⟨cfg_C0 ((a₂, b₂) :: M'') ((0, 0) :: S),
        step_C0_one b' ((a₂, b₂) :: M'') S,
        Or.inl ⟨.C0, (a₂, b₂) :: M'', (0, 0) :: S, rfl⟩⟩
    · exact ⟨cfg_CL ((a', b') :: (a₂, b₂) :: M'') ((0, 0) :: S),
        step_C0_add_two a' b' ((a₂, b₂) :: M'') S,
        Or.inl ⟨.CL, (a', b') :: (a₂, b₂) :: M'', (0, 0) :: S, rfl⟩⟩

private theorem close_BR (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_CL L [(0, 0)], ?_, Or.inl ⟨.CL, L, [(0, 0)], rfl⟩⟩
    unfold cfg_BR cfg_CL
    rw [encRight_nil, encRight_zero 0 [], encRight_nil]
    execute 1
  · refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R'⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_BR
    rw [encRight_zero]
    execute 2
  · exact ⟨cfg_C0 (bumpN d L) (bumpN 3 R'),
      step_BR_C0 d b L R',
      Or.inl ⟨.C0, bumpN d L, bumpN 3 R', rfl⟩⟩

private theorem close_CL (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨cfg_D0 [(0, 0)] R, step_CL_nil R, Or.inl ⟨.D0, [(0, 0)], R, rfl⟩⟩
  · rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k + k = 2 * k := by ring
      rw [hk]
      exact ⟨cfg_BR (bumpHead L') (bumpN (2 * k + 1) R),
        step_CL_even k b L' R,
        Or.inl ⟨.BR, bumpHead L', bumpN (2 * k + 1) R, rfl⟩⟩
    · exact ⟨cfg_C0 L' (bumpN (2 * k + 2) R),
        step_CL_odd k b L' R,
        Or.inl ⟨.C0, L', bumpN (2 * k + 2) R, rfl⟩⟩

private theorem close_AL (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · refine ⟨cfg_BR [(0, 0)] R, ?_, Or.inl ⟨.BR, [(0, 0)], R, rfl⟩⟩
    unfold cfg_AL cfg_BR
    rw [encLeft_nil, encLeft_zero 0 [], encLeft_nil]
    execute 1
  · exact ⟨cfg_C0 L' (bumpHead R),
      step_AL_zero b L' R,
      Or.inl ⟨.C0, L', bumpHead R, rfl⟩⟩
  · exact ⟨cfg_CL ((a, b) :: L') (bumpHead R),
      step_AL_succ a b L' R,
      Or.inl ⟨.CL, (a, b) :: L', bumpHead R, rfl⟩⟩

private theorem close_D0_add_four (d b : ℕ) (L R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0 L ((d + 4, b) :: R')) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- d = m + m (so d + 4 = 2 * m + 4)
    have hm : m + m = 2 * m := by ring
    rw [hm]
    let R₃ := bumpHead (bumpHead (bumpHead R'))
    refine
      ⟨cfg_D0 (bumpHead L) ((2 * m, 0) :: R₃), ?_, Or.inl ⟨.D0, bumpHead L, (2 * m, 0) :: R₃, rfl⟩⟩
    unfold cfg_D0
    rw [encRight_succ (2 * m + 3) b, encRight_succ (2 * m + 2) b, encRight_succ (2 * m + 1) b,
      encRight_succ (2 * m) b, encRight_pow (2 * m) b R']
    rw [← one_cons_encLeft, encRight_pow (2 * m) 0 R₃]
    have hR3 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R' = encRight R₃ := by
      simp only [R₃, ← one_cons_encRight]
    have h1 :=
      step_D0_even_start (encLeft L) ((([1] : List (Fin 2)) ^ (2 * m)) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R'))
    have h2 :=
      roundtrip_A m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L)
        (encRight R')
    have h3 :=
      step_D0_even_end (encLeft L) ((([1] : List (Fin 2)) ^ (2 * m)) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R'))
    rw [hR3] at h2 h3
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)
  · -- d = 2 * m + 1
    rcases m with _ | m'
    · -- m = 0, so d + 4 = 5
      change ∃ cfg', ((cfg_D0 L ((5, b) :: R')) [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
      let R₆ := bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead R')))))
      refine ⟨cfg_BR ((1, 0) :: bumpHead L) R₆, ?_, Or.inl ⟨.BR, (1, 0) :: bumpHead L, R₆, rfl⟩⟩
      unfold cfg_D0 cfg_BR
      rw [encRight_succ 4 b, encRight_succ 3 b, encRight_succ 2 b, encRight_succ 1 b,
        encRight_succ 0 b, encRight_zero]
      rw [encLeft_succ 0 0, encLeft_zero 0, ← one_cons_encLeft]
      simp only [R₆, ← one_cons_encRight]
      execute 43
    · -- m = m' + 1, so d + 4 = 2 * m' + 7
      let R₃ := bumpHead (bumpHead (bumpHead R'))
      let R₆ := bumpHead (bumpHead (bumpHead R₃))
      refine
        ⟨cfg_BR ((0, 0) :: L) ((2 * m' + 1, 0) :: R₆), ?_, Or.inl
          ⟨.BR, (0, 0) :: L, (2 * m' + 1, 0) :: R₆, rfl⟩⟩
      unfold cfg_D0 cfg_BR
      have hd : 2 * (m' + 1) + 1 + 4 = 2 * (m' + 2) + 3 := by ring
      rw [hd, encRight_succ (2 * (m' + 2) + 2) b, encRight_succ (2 * (m' + 2) + 1) b,
        encRight_succ (2 * (m' + 2)) b, encRight_pow (2 * (m' + 2)) b R']
      have h1 :=
        step_D0_odd_start (encLeft L) ((([1] : List (Fin 2)) ^ (2 * (m' + 2))) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> encRight R'))
      have h2 :=
        roundtrip_A (m' + 2) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) (encRight R')
      have hR3 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R' = encRight R₃ := by
        simp only [R₃, ← one_cons_encRight]
      rw [hR3] at h2
      have hpow2 : ((([1] : List (Fin 2)) ^ (2 * (m' + 2))) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₃)) =
          (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
            ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₃)) := by
        have hp : 2 * (m' + 2) = 2 + 2 * (m' + 1) := by ring
        rw [hp, list_pow_add, listblank_append_right_assoc]
        rfl
      rw [hpow2] at h2
      have h3 := step_A_zero ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L)
        ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₃)))
      have h4 := roundtrip_A (m' + 1) ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) (encRight R₃)
      have hR6 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R₃ = encRight R₆ := by
        simp only [R₆, ← one_cons_encRight]
      rw [hR6] at h4
      have h5 := step_A_zero ((0 : Fin 2) >> encLeft L)
        ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₆))
      have hpow3 : ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₆)) =
          encRight ((2 * m' + 1, 0) :: R₆) := by
        rw [encRight_pow (2 * m' + 1) 0 R₆]
        have hp : 2 * (m' + 1) = 1 + (2 * m' + 1) := by ring
        rw [hp, list_pow_add, listblank_append_right_assoc]
        rfl
      rw [hpow3] at h4 h5
      rw [← encLeft_zero 0 L] at h5
      exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5)))

private theorem close_D0 (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | _ | _ | d, b⟩, R'⟩
  · refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, default⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_D0; execute 1
  · refine
      ⟨cfg_D0 (bumpHead (bumpHead L)) (bumpHead R'), ?_, Or.inl
        ⟨.D0, bumpHead (bumpHead L), bumpHead R', rfl⟩⟩
    unfold cfg_D0
    rw [encRight_zero, ← one_cons_encRight, ← one_cons_encLeft, ← one_cons_encLeft]
    execute 14
  · refine
      ⟨⟨some F,
        ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L,
          encRight R'⟩⟩, ?_, Or.inr rfl⟩
    unfold cfg_D0; rw [encRight_succ, encRight_zero]; execute 4
  · let R₃ := bumpHead (bumpHead (bumpHead R'))
    refine ⟨cfg_D0 ((0, 0) :: L) R₃, ?_, Or.inl ⟨.D0, (0, 0) :: L, R₃, rfl⟩⟩
    unfold cfg_D0
    rw [encRight_succ 1 b, encRight_succ 0 b, encRight_zero, encLeft_zero]
    simp only [R₃, ← one_cons_encRight]
    execute 12
  · let R₃ := bumpHead (bumpHead (bumpHead R'))
    refine ⟨cfg_BR ((1, 0) :: (0, 0) :: L) R₃, ?_, Or.inl ⟨.BR, (1, 0) :: (0, 0) :: L, R₃, rfl⟩⟩
    unfold cfg_D0 cfg_BR
    rw [encRight_succ 2 b, encRight_succ 1 b, encRight_succ 0 b, encRight_zero,
      encLeft_succ 0 0, encLeft_zero 0 ((0, 0) :: L), encLeft_zero 0 L]
    simp only [R₃, ← one_cons_encRight]
    execute 22
  · exact close_D0_add_four d b L R'

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | BR => exact close_BR L R
  | D0 => exact close_D0 L R
  | CL => exact close_CL L R
  | AL => exact close_AL L R
  | C0 => exact close_C0 L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.CL, [(1, 0), (0, 0)], [(0, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_CL
  rw [encLeft_succ 0 0 [(0, 0)], encLeft_zero 0 [(0, 0)], encLeft_zero 0 [], encLeft_nil,
    zero_cons_default, encRight_zero 0 [], encRight_nil, zero_cons_default]
  execute 8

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
  refine Or.inl ⟨.AL, .C0, (0, 0), id, bumpHead, ?_, ?_⟩
  · intro s; rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> simp [bumpHead]
  · intro z L R
    dsimp only [evalStackCfg, id]
    unfold cfg_AL cfg_C0
    rw [← one_cons_encRight R]
    exact step_AL_zero_raw 0 (z :: L) (encRight R)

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
  refine ⟨1, 1, 1, 1, 1, 1, 2, 1,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b L; rfl
  · intro d b R; rfl

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.BR, .D0, .CL, .AL, .C0], by decide, ?_⟩
  intro m; cases m with
  | BR => exact List.Mem.head _
  | D0 => exact List.Mem.tail _ (List.Mem.head _)
  | CL => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | AL => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | C0 =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | BR => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | D0 => exact ⟨D, .id [0], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | CL => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | C0 => exact ⟨C, .id [0], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

-- ============================================================================
-- Section 7C: 2-Block Left-Boundary Countdown & Repeated 1-Block (`1^N`) Collapse
-- ============================================================================

/-- A singleton `(0, b)` on the left stack encodes as `(1 : Fin 2) >> default`
 because the trailing separator `0` merges into the blank tape `default`. -/
private theorem encLeft_zero_singleton (b : ℕ) :
    encLeft [(0, b)] = (1 : Fin 2) >> default := by
  rw [encLeft_zero, encLeft_nil, zero_cons_default]

/-- Left-boundary bounce in `cfg_AL`: `cfg_AL [] R ⊢⁺ cfg_BR [(0, 0)] R` in 1 step. -/
private theorem step_AL_nil (R : List (ℕ × ℕ)) :
    (cfg_AL [] R) [target_tm]⊢⁺ cfg_BR [(0, 0)] R := by
  unfold cfg_AL cfg_BR
  rw [encLeft_nil, encLeft_zero 0 [], encLeft_nil]
  execute 1

/-- Left-boundary `BR -> A` roundtrip across `2 * m + 2` ones at the head of `R`:
 peels `2` ones from the first right block and adds `3` ones (`bumpN 3 R'`) to the next block. -/
private theorem br_zero_roundtrip_A (m b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_BR [(0, 0)] ((2 * m + 1, b) :: R')) [target_tm]⊢⁺
    (default <{{A}} ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> encRight (bumpN 3 R')))) := by
  unfold cfg_BR
  rw [encLeft_zero_singleton 0, encRight_succ (2 * m) b R', encRight_pow (2 * m) b R']
  have h1 := roundtrip_A m default (encRight R')
  have hR3 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R' = encRight (bumpN 3 R') := by
    rw [← pow_one_encRight 3 R']
    rfl
  rw [hR3] at h1
  exact h1

/-- Single 2-block countdown step in `cfg_AL []`:
 `cfg_AL [] ((2 * k + 3, b) :: R') ⊢⁺ cfg_AL [] ((2 * k + 1, 0) :: bumpN 3 R')`. -/
private theorem al_two_block_countdown_step (k b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_AL [] ((2 * k + 3, b) :: R')) [target_tm]⊢⁺
    cfg_AL [] ((2 * k + 1, 0) :: bumpN 3 R') := by
  have h1 := step_AL_nil ((2 * k + 3, b) :: R')
  have hk : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
  rw [hk] at h1
  have h2 := br_zero_roundtrip_A (k + 1) b R'
  have hpow : ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> encRight (bumpN 3 R'))) =
      encRight ((2 * k + 1, 0) :: bumpN 3 R') := by
    rw [encRight_pow (2 * k + 1) 0 (bumpN 3 R')]
    have hp : 2 * (k + 1) = 1 + (2 * k + 1) := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow] at h2
  exact stepPlus_trans h1 h2

/-- Single 2-block countdown step in `cfg_BR [(0, 0)]`:
 `cfg_BR [(0, 0)] ((2 * k + 3, b) :: R') ⊢⁺ cfg_BR [(0, 0)] ((2 * k + 1, 0) :: bumpN 3 R')`. -/
private theorem br_two_block_countdown_step (k b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_BR [(0, 0)] ((2 * k + 3, b) :: R')) [target_tm]⊢⁺
    cfg_BR [(0, 0)] ((2 * k + 1, 0) :: bumpN 3 R') := by
  have hk : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
  rw [hk]
  have h1 := br_zero_roundtrip_A (k + 1) b R'
  have hpow : ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> encRight (bumpN 3 R'))) =
      encRight ((2 * k + 1, 0) :: bumpN 3 R') := by
    rw [encRight_pow (2 * k + 1) 0 (bumpN 3 R')]
    have hp : 2 * (k + 1) = 1 + (2 * k + 1) := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow] at h1
  exact stepPlus_trans h1 (step_AL_nil ((2 * k + 1, 0) :: bumpN 3 R'))

private theorem bumpN_add (m n : ℕ) (S : List (ℕ × ℕ)) :
    bumpN m (bumpN n S) = bumpN (m + n) S := by
  induction n generalizing m S with
  | zero => simp [bumpN]
  | succ n ih =>
    rw [bumpN_succ, ih m (bumpHead S), Nat.add_succ, bumpN_succ]

/-- Multi-step 2-block countdown contraction in `cfg_AL []`:
 `cfg_AL [] ((2 * k + 1, 0) :: R') ⊢* cfg_AL [] ((1, 0) :: bumpN (3 * k) R')`. -/
private theorem al_two_block_countdown_all (k : ℕ) :
    ∀ R' : List (ℕ × ℕ),
      (cfg_AL [] ((2 * k + 1, 0) :: R')) [target_tm]⊢*
      cfg_AL [] ((1, 0) :: bumpN (3 * k) R') := by
  induction k with
  | zero =>
    intro R'
    simp only [Nat.mul_zero, Nat.zero_add, bumpN_zero]
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro R'
    have hk : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [hk]
    have h1 := stepPlus_stepStar (al_two_block_countdown_step k 0 R')
    have h2 := ih (bumpN 3 R')
    rw [bumpN_add (3 * k) 3 R'] at h2
    have hmul : 3 * k + 3 = 3 * (k + 1) := by ring
    rw [hmul] at h2
    exact stepStar_trans h1 h2

/-- Multi-step 2-block countdown contraction in `cfg_BR [(0, 0)]`:
 `cfg_BR [(0, 0)] ((2 * k + 1, 0) :: R') ⊢* cfg_BR [(0, 0)] ((1, 0) :: bumpN (3 * k) R')`. -/
private theorem br_two_block_countdown_all (k : ℕ) :
    ∀ R' : List (ℕ × ℕ),
      (cfg_BR [(0, 0)] ((2 * k + 1, 0) :: R')) [target_tm]⊢*
      cfg_BR [(0, 0)] ((1, 0) :: bumpN (3 * k) R') := by
  induction k with
  | zero =>
    intro R'
    simp only [Nat.mul_zero, Nat.zero_add, bumpN_zero]
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro R'
    have hk : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [hk]
    have h1 := stepPlus_stepStar (br_two_block_countdown_step k 0 R')
    have h2 := ih (bumpN 3 R')
    rw [bumpN_add (3 * k) 3 R'] at h2
    have hmul : 3 * k + 3 = 3 * (k + 1) := by ring
    rw [hmul] at h2
    exact stepStar_trans h1 h2

/-- Collapsed 1-block left-boundary configuration `cfg_OneBlock R`:
 when `R = [(N - 1, 0)]`, the entire non-blank tape is a single contiguous block `1^N`
 with the head in state `A` at offset `-3` to the left. -/
private def cfg_OneBlock (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  default <{{A}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight R)

/-- Terminal step of the 2-block countdown from `cfg_BR [(0, 0)] ((1, b) :: R')`
 into the collapsed 1-block configuration `cfg_OneBlock (bumpN 3 R')`. -/
private theorem br_one_to_oneBlock (b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_BR [(0, 0)] ((1, b) :: R')) [target_tm]⊢⁺ cfg_OneBlock (bumpN 3 R') := by
  simpa [cfg_OneBlock] using br_zero_roundtrip_A 0 b R'

/-- Terminal step of the 2-block countdown from `cfg_AL [] ((1, b) :: R')`
 into the collapsed 1-block configuration `cfg_OneBlock (bumpN 3 R')`. -/
private theorem al_one_to_oneBlock (b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_AL [] ((1, b) :: R')) [target_tm]⊢⁺ cfg_OneBlock (bumpN 3 R') :=
  stepPlus_trans (step_AL_nil ((1, b) :: R')) (br_one_to_oneBlock b R')

/-- 7-step launch from `cfg_OneBlock` into `absorb_B_single_zero`. -/
private theorem step_oneBlock_launch (Z : ListBlank (Fin 2)) :
    (default <{{A}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Z)) [target_tm]⊢⁺
    ((encLeft (bumpHead [(0, 0), (0, 0)])) {{B}}> ((1 : Fin 2) >> Z)) := by
  rw [bumpHead_cons, encLeft_succ 0 0 [(0, 0)], encLeft_zero 0 [(0, 0)],
    encLeft_zero 0 [], encLeft_nil]
  execute 7

/-- Re-absorption of a collapsed 1-block tape `cfg_OneBlock [(n + 1, b)]` (`1^{n+2}` on blank tape)
 into `cfg_BR [(1, 0), (n + 1, 0), (0, 0)] []`. -/
private theorem oneBlock_singleton_to_BR (n b : ℕ) :
    (cfg_OneBlock [(n + 1, b)]) [target_tm]⊢⁺ cfg_BR [(1, 0), (n + 1, 0), (0, 0)] [] := by
  unfold cfg_OneBlock cfg_BR
  rw [encRight_succ n b [], encRight_pow n b [], encRight_nil, zero_cons_default]
  have h1 :=
    step_oneBlock_launch ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> default)))
  have h2 := absorb_B_single_zero n [(0, 0), (0, 0)] default
  simp only [bumpN_cons, Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

/-- Complete 2-block countdown and 1-block collapse theorem (`al_two_block_countdown_to_BR`):
 `cfg_AL [] [(2 * k + 1, 0), (c, 0)]` (`A` at left of `1^{2k+2} 00 1^{c+1}`) drains `2k + 2`
 into `1^{c + 3k + 4}` (`cfg_OneBlock [(c + 3 * k + 3, 0)]`) and re-absorbs the collapsed
 1-block tape into `cfg_BR [(1, 0), (c + 3 * k + 3, 0), (0, 0)] []`. -/
private theorem al_two_block_countdown_to_BR (k c : ℕ) :
    (cfg_AL [] [(2 * k + 1, 0), (c, 0)]) [target_tm]⊢⁺
    cfg_BR [(1, 0), (c + 3 * k + 3, 0), (0, 0)] [] := by
  have h1 := al_two_block_countdown_all k [(c, 0)]
  simp only [bumpN_cons] at h1
  have h2 := al_one_to_oneBlock 0 [(c + 3 * k, 0)]
  simp only [bumpN_cons] at h2
  have h3 := oneBlock_singleton_to_BR (c + 3 * k + 2) 0
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_trans h2 h3)

/-- Post-collapse entry into `cfg_C0`:
 `cfg_AL [] [(2 * k + 1, 0), (c, 0)] ⊢⁺ cfg_C0 [(c + 3 * k + 3, 0), (0, 0)] [(2, 0)]`. -/
private theorem al_two_block_countdown_to_C0 (k c : ℕ) :
    (cfg_AL [] [(2 * k + 1, 0), (c, 0)]) [target_tm]⊢⁺
    cfg_C0 [(c + 3 * k + 3, 0), (0, 0)] [(2, 0)] := by
  have h1 := al_two_block_countdown_to_BR k c
  have h2 : (cfg_BR [(1, 0), (c + 3 * k + 3, 0), (0, 0)] []) [target_tm]⊢⁺
      cfg_CL [(1, 0), (c + 3 * k + 3, 0), (0, 0)] [(0, 0)] := by
    unfold cfg_BR cfg_CL
    rw [encRight_nil, encRight_zero 0 [], encRight_nil]
    execute 1
  have h3 := step_CL_odd 0 0 [(c + 3 * k + 3, 0), (0, 0)] [(0, 0)]
  simp only [Nat.mul_zero, Nat.zero_add, bumpN_cons] at h3
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Multi-step `C0` even-singleton countdown (`c0_even_singleton_countdown_all`):
 `cfg_C0 [(2 * m, 0)] S ⊢* cfg_C0 [(0, 0)] (bumpN (3 * m) S)`. -/
private theorem c0_even_singleton_countdown_all (m : ℕ) :
    ∀ S : List (ℕ × ℕ),
      (cfg_C0 [(2 * m, 0)] S) [target_tm]⊢* cfg_C0 [(0, 0)] (bumpN (3 * m) S) := by
  induction m with
  | zero =>
    intro S
    simp only [Nat.mul_zero, bumpN_zero]
    exact ⟨0, rfl⟩
  | succ m ih =>
    intro S
    have hm : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [hm]
    have h1 := step_C0_even m 0 [] S
    rw [bumpN_nil (2 * m)] at h1
    have h2 := ih (bumpN 3 S)
    rw [bumpN_add (3 * m) 3 S] at h2
    have hmul : 3 * m + 3 = 3 * (m + 1) := by ring
    rw [hmul] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

/-- Complete `C0` even-singleton drain to `cfg_BR [(1, 0), (0, 0)] (bumpN (3 * m) S)`. -/
private theorem c0_even_singleton_drain_to_BR (m : ℕ) (S : List (ℕ × ℕ)) :
    (cfg_C0 [(2 * m, 0)] S) [target_tm]⊢⁺ cfg_BR [(1, 0), (0, 0)] (bumpN (3 * m) S) :=
  stepStar_stepPlus_stepPlus (c0_even_singleton_countdown_all m S)
    (step_C0_zero_singleton 0 (bumpN (3 * m) S))

/-- Single `D0` even-block countdown step (`d + 4 = 2 * m + 4 ↦ 2 * m`). -/
private theorem step_D0_even_four (m b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((2 * m + 4, b) :: R')) [target_tm]⊢⁺
    cfg_D0 (bumpHead L) ((2 * m, 0) :: bumpN 3 R') := by
  let R₃ := bumpHead (bumpHead (bumpHead R'))
  change (cfg_D0 L ((2 * m + 4, b) :: R')) [target_tm]⊢⁺ cfg_D0 (bumpHead L) ((2 * m, 0) :: R₃)
  unfold cfg_D0
  rw [encRight_succ (2 * m + 3) b, encRight_succ (2 * m + 2) b, encRight_succ (2 * m + 1) b,
    encRight_succ (2 * m) b, encRight_pow (2 * m) b R']
  rw [← one_cons_encLeft, encRight_pow (2 * m) 0 R₃]
  have hR3 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R' = encRight R₃ := by
    simp only [R₃, ← one_cons_encRight]
  have h1 :=
    step_D0_even_start (encLeft L) ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> encRight R'))
  have h2 :=
    roundtrip_A m ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) (encRight
      R')
  have h3 :=
    step_D0_even_end (encLeft L) ((([1] : List (Fin 2)) ^ (2 * m)) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R'))
  rw [hR3] at h2 h3
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Multi-step `D0` mod-4 countdown contraction across `4 * q + 2 * r`:
 `cfg_D0 L ((4 * q + 2 * r, 0) :: R') ⊢* cfg_D0 (bumpN q L) ((2 * r, 0) :: bumpN (3 * q) R')`. -/
private theorem d0_four_mul_countdown_all (q r : ℕ) :
    ∀ L R' : List (ℕ × ℕ),
      (cfg_D0 L ((4 * q + 2 * r, 0) :: R')) [target_tm]⊢*
      cfg_D0 (bumpN q L) ((2 * r, 0) :: bumpN (3 * q) R') := by
  induction q with
  | zero =>
    intro L R'
    simp only [Nat.mul_zero, Nat.zero_add, bumpN_zero]
    exact ⟨0, rfl⟩
  | succ q ih =>
    intro L R'
    have h1 := step_D0_even_four (2 * q + r) 0 L R'
    have hq1 : 4 * (q + 1) + 2 * r = 4 * q + 2 * r + 4 := by ring
    have hq2 : 2 * (2 * q + r) = 4 * q + 2 * r := by ring
    rw [hq1]
    rw [hq2] at h1
    have h2 := ih (bumpHead L) (bumpN 3 R')
    rw [← bumpN_succ q L, bumpN_add (3 * q) 3 R'] at h2
    have hmul : 3 * q + 3 = 3 * (q + 1) := by ring
    rw [hmul] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

/-- Canonical zero-separator invariant `AllZeroSep S` (`∀ p ∈ S, p.2 = 0`). -/
private def AllZeroSep (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.2 = 0

private theorem allZeroSep_nil : AllZeroSep [] := by
  intro p hp; cases hp

private theorem allZeroSep_cons (a : ℕ) (S : List (ℕ × ℕ)) (h : AllZeroSep S) :
    AllZeroSep ((a, 0) :: S) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hm
  · rfl
  · exact h p hm

private theorem allZeroSep_bumpHead (S : List (ℕ × ℕ)) (h : AllZeroSep S) :
    AllZeroSep (bumpHead S) := by
  rcases S with _ | ⟨⟨a, b⟩, S'⟩
  · exact allZeroSep_cons 0 [] allZeroSep_nil
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h (a, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hm)

private theorem allZeroSep_bumpN (n : ℕ) :
    ∀ S : List (ℕ × ℕ), AllZeroSep S → AllZeroSep (bumpN n S) := by
  induction n with
  | zero => intro S h; exact h
  | succ n ih => intro S h; exact ih (bumpHead S) (allZeroSep_bumpHead S h)

-- ============================================================================
-- Section 7D: Post-Collapse Re-Expansion, Mod-4 Exit & Zero-Separator Invariant
-- ============================================================================

/-- Standalone `D0` residue `0` transition (`step_D0_zero`):
 `cfg_D0 L ((0, b) :: R') ⊢⁺ cfg_D0 (bumpN 2 L) (bumpHead R')`. -/
private theorem step_D0_zero (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((0, b) :: R')) [target_tm]⊢⁺ cfg_D0 (bumpN 2 L) (bumpHead R') := by
  change (cfg_D0 L ((0, b) :: R')) [target_tm]⊢⁺ cfg_D0 (bumpHead (bumpHead L)) (bumpHead R')
  unfold cfg_D0
  rw [encRight_zero, ← one_cons_encRight, ← one_cons_encLeft, ← one_cons_encLeft]
  execute 14

/-- Standalone `D0` residue `2` transition (`step_D0_two`):
 `cfg_D0 L ((2, b) :: R') ⊢⁺ cfg_D0 ((0, 0) :: L) (bumpN 3 R')`. -/
private theorem step_D0_two (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((2, b) :: R')) [target_tm]⊢⁺ cfg_D0 ((0, 0) :: L) (bumpN 3 R') := by
  let R₃ := bumpHead (bumpHead (bumpHead R'))
  change (cfg_D0 L ((2, b) :: R')) [target_tm]⊢⁺ cfg_D0 ((0, 0) :: L) R₃
  unfold cfg_D0
  rw [encRight_succ 1 b, encRight_succ 0 b, encRight_zero, encLeft_zero]
  simp only [R₃, ← one_cons_encRight]
  execute 12

/-- Standalone `D0` residue `3` transition (`step_D0_three`):
 `cfg_D0 L ((3, b) :: R') ⊢⁺ cfg_BR ((1, 0) :: (0, 0) :: L) (bumpN 3 R')`. -/
private theorem step_D0_three (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((3, b) :: R')) [target_tm]⊢⁺ cfg_BR ((1, 0) :: (0, 0) :: L) (bumpN 3 R') := by
  let R₃ := bumpHead (bumpHead (bumpHead R'))
  change (cfg_D0 L ((3, b) :: R')) [target_tm]⊢⁺ cfg_BR ((1, 0) :: (0, 0) :: L) R₃
  unfold cfg_D0 cfg_BR
  rw [encRight_succ 2 b, encRight_succ 1 b, encRight_succ 0 b, encRight_zero,
    encLeft_succ 0 0, encLeft_zero 0 ((0, 0) :: L), encLeft_zero 0 L]
  simp only [R₃, ← one_cons_encRight]
  execute 22

/-- Two-element `C0` even-head transition into `cfg_D0` (`c0_pair_even_succ_to_D0`):
 `cfg_C0 [(2 * k + 2, 0), (0, 0)] R ⊢⁺ cfg_D0 [(0, 0)] ((2 * k, 0) :: bumpN 3 R)`. -/
private theorem c0_pair_even_succ_to_D0 (k : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(2 * k + 2, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_D0 [(0, 0)] ((2 * k, 0) :: bumpN 3 R) := by
  have h1 : (cfg_C0 [(2 * k + 2, 0), (0, 0)] R) [target_tm]⊢⁺
      cfg_C0 [(2 * k + 1, 0)] (bumpN 3 R) := by
    have h := step_C0_even k 0 [(0, 0)] R
    simp only [bumpN_cons, Nat.zero_add] at h
    exact h
  rcases k with _ | k'
  · simp only [Nat.mul_zero, Nat.zero_add] at h1 ⊢
    have h2 := step_C0_one 0 [] (bumpN 3 R)
    have h3 := step_C0_nil ((0, 0) :: bumpN 3 R)
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)
  · have h_odd : 2 * (k' + 1) + 1 = 2 * k' + 3 := by omega
    have h_even : 2 * (k' + 1) = 2 * k' + 2 := by omega
    rw [h_odd] at h1
    rw [h_even]
    have h2 := step_C0_odd_add_three k' 0 [] (bumpN 3 R)
    have h3 := step_C0_nil ((2 * k' + 2, 0) :: bumpN 3 R)
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Two-element `C0` odd-head reduction to even-head (`c0_pair_odd_to_even`):
 `cfg_C0 [(2 * k + 3, 0), (0, 0)] R ⊢⁺ cfg_C0 [(2 * k + 2, 0), (0, 0)] (bumpN 3 R)`. -/
private theorem c0_pair_odd_to_even (k : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(2 * k + 3, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_C0 [(2 * k + 2, 0), (0, 0)] (bumpN 3 R) := by
  have h1 := step_C0_odd_add_three k 0 [(0, 0)] R
  have h2 := step_C0_zero_singleton 0 ((2 * k + 2, 0) :: R)
  have h3 : (cfg_BR [(1, 0), (0, 0)] ((2 * k + 2, 0) :: R)) [target_tm]⊢⁺
      cfg_C0 [(2 * k + 2, 0), (0, 0)] (bumpN 3 R) := by
    have h_eq : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    rw [h_eq]
    have h := step_BR_C0 (2 * k + 1) 0 [(1, 0), (0, 0)] R
    simp only [bumpN_cons] at h
    have h_eq2 : 1 + (2 * k + 1) = 2 * k + 2 := by omega
    rw [h_eq2] at h
    exact h
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Two-element `C0` odd-head transition into `cfg_D0` (`c0_pair_odd_to_D0`):
 `cfg_C0 [(2 * k + 3, 0), (0, 0)] R ⊢⁺ cfg_D0 [(0, 0)] ((2 * k, 0) :: bumpN 6 R)`. -/
private theorem c0_pair_odd_to_D0 (k : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(2 * k + 3, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_D0 [(0, 0)] ((2 * k, 0) :: bumpN 6 R) := by
  have h1 := c0_pair_odd_to_even k R
  have h2 := c0_pair_even_succ_to_D0 k (bumpN 3 R)
  rw [bumpN_add 3 3 R] at h2
  exact stepPlus_trans h1 h2

/-- Mod-4 `C0` countdown and exit for `a = 4 * q + 2` (`c0_mod4_two_to_exit`):
 `cfg_C0 [(4 * q + 2, 0), (0, 0)] R ⊢⁺ cfg_D0 [(q + 2, 0)] (bumpN (3 * q + 4) R)`. -/
private theorem c0_mod4_two_to_exit (q : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(4 * q + 2, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_D0 [(q + 2, 0)] (bumpN (3 * q + 4) R) := by
  have h1 : (cfg_C0 [(4 * q + 2, 0), (0, 0)] R) [target_tm]⊢⁺
      cfg_D0 [(0, 0)] ((4 * q, 0) :: bumpN 3 R) := by
    have h := c0_pair_even_succ_to_D0 (2 * q) R
    have h_eq : 2 * (2 * q) = 4 * q := by omega
    rw [h_eq] at h
    exact h
  have h2 : (cfg_D0 [(0, 0)] ((4 * q, 0) :: bumpN 3 R)) [target_tm]⊢*
      cfg_D0 [(q, 0)] ((0, 0) :: bumpN (3 * q + 3) R) := by
    have h := d0_four_mul_countdown_all q 0 [(0, 0)] (bumpN 3 R)
    simp only [Nat.mul_zero, Nat.add_zero, bumpN_cons, Nat.zero_add] at h
    rw [bumpN_add (3 * q) 3 R] at h
    exact h
  have h3 : (cfg_D0 [(q, 0)] ((0, 0) :: bumpN (3 * q + 3) R)) [target_tm]⊢⁺
      cfg_D0 [(q + 2, 0)] (bumpN (3 * q + 4) R) := by
    have h := step_D0_zero 0 [(q, 0)] (bumpN (3 * q + 3) R)
    simp only [bumpN_cons] at h
    change (cfg_D0 [(q, 0)] ((0, 0) :: bumpN (3 * q + 3) R)) [target_tm]⊢⁺
      cfg_D0 [(q + 2, 0)] (bumpN 1 (bumpN (3 * q + 3) R)) at h
    rw [bumpN_add 1 (3 * q + 3) R] at h
    have h_eq : 1 + (3 * q + 3) = 3 * q + 4 := by omega
    rw [h_eq] at h
    exact h
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3

/-- Mod-4 `C0` countdown and exit for `a = 4 * q + 3` (`c0_mod4_three_to_exit`):
 `cfg_C0 [(4 * q + 3, 0), (0, 0)] R ⊢⁺ cfg_D0 [(q + 2, 0)] (bumpN (3 * q + 7) R)`. -/
private theorem c0_mod4_three_to_exit (q : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(4 * q + 3, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_D0 [(q + 2, 0)] (bumpN (3 * q + 7) R) := by
  have h1 : (cfg_C0 [(4 * q + 3, 0), (0, 0)] R) [target_tm]⊢⁺
      cfg_D0 [(0, 0)] ((4 * q, 0) :: bumpN 6 R) := by
    have h := c0_pair_odd_to_D0 (2 * q) R
    have h_eq : 2 * (2 * q) = 4 * q := by omega
    rw [h_eq] at h
    exact h
  have h2 : (cfg_D0 [(0, 0)] ((4 * q, 0) :: bumpN 6 R)) [target_tm]⊢*
      cfg_D0 [(q, 0)] ((0, 0) :: bumpN (3 * q + 6) R) := by
    have h := d0_four_mul_countdown_all q 0 [(0, 0)] (bumpN 6 R)
    simp only [Nat.mul_zero, Nat.add_zero, bumpN_cons, Nat.zero_add] at h
    rw [bumpN_add (3 * q) 6 R] at h
    exact h
  have h3 : (cfg_D0 [(q, 0)] ((0, 0) :: bumpN (3 * q + 6) R)) [target_tm]⊢⁺
      cfg_D0 [(q + 2, 0)] (bumpN (3 * q + 7) R) := by
    have h := step_D0_zero 0 [(q, 0)] (bumpN (3 * q + 6) R)
    simp only [bumpN_cons] at h
    change (cfg_D0 [(q, 0)] ((0, 0) :: bumpN (3 * q + 6) R)) [target_tm]⊢⁺
      cfg_D0 [(q + 2, 0)] (bumpN 1 (bumpN (3 * q + 6) R)) at h
    rw [bumpN_add 1 (3 * q + 6) R] at h
    have h_eq : 1 + (3 * q + 6) = 3 * q + 7 := by omega
    rw [h_eq] at h
    exact h
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3

/-- Mod-4 `C0` countdown and exit for `a = 4 * q + 4` (`c0_mod4_zero_to_exit`):
 `cfg_C0 [(4 * q + 4, 0), (0, 0)] R ⊢⁺ cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 6) R)`. -/
private theorem c0_mod4_zero_to_exit (q : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(4 * q + 4, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 6) R) := by
  have h1 : (cfg_C0 [(4 * q + 4, 0), (0, 0)] R) [target_tm]⊢⁺
      cfg_D0 [(0, 0)] ((4 * q + 2, 0) :: bumpN 3 R) := by
    have h := c0_pair_even_succ_to_D0 (2 * q + 1) R
    have h_eq1 : 2 * (2 * q + 1) = 4 * q + 2 := by omega
    rw [h_eq1] at h
    have h_eq2 : 4 * q + 2 + 2 = 4 * q + 4 := by omega
    rw [h_eq2] at h
    exact h
  have h2 : (cfg_D0 [(0, 0)] ((4 * q + 2, 0) :: bumpN 3 R)) [target_tm]⊢*
      cfg_D0 [(q, 0)] ((2, 0) :: bumpN (3 * q + 3) R) := by
    have h := d0_four_mul_countdown_all q 1 [(0, 0)] (bumpN 3 R)
    simp only [Nat.mul_one, bumpN_cons, Nat.zero_add] at h
    rw [bumpN_add (3 * q) 3 R] at h
    exact h
  have h3 : (cfg_D0 [(q, 0)] ((2, 0) :: bumpN (3 * q + 3) R)) [target_tm]⊢⁺
      cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 6) R) := by
    have h := step_D0_two 0 [(q, 0)] (bumpN (3 * q + 3) R)
    rw [bumpN_add 3 (3 * q + 3) R] at h
    have h_eq : 3 + (3 * q + 3) = 3 * q + 6 := by omega
    rw [h_eq] at h
    exact h
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3

/-- Mod-4 `C0` countdown and exit for `a = 4 * q + 5` (`c0_mod4_one_to_exit`):
 `cfg_C0 [(4 * q + 5, 0), (0, 0)] R ⊢⁺ cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 9) R)`. -/
private theorem c0_mod4_one_to_exit (q : ℕ) (R : List (ℕ × ℕ)) :
    (cfg_C0 [(4 * q + 5, 0), (0, 0)] R) [target_tm]⊢⁺
    cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 9) R) := by
  have h1 : (cfg_C0 [(4 * q + 5, 0), (0, 0)] R) [target_tm]⊢⁺
      cfg_D0 [(0, 0)] ((4 * q + 2, 0) :: bumpN 6 R) := by
    have h := c0_pair_odd_to_D0 (2 * q + 1) R
    have h_eq1 : 2 * (2 * q + 1) = 4 * q + 2 := by omega
    rw [h_eq1] at h
    have h_eq2 : 4 * q + 2 + 3 = 4 * q + 5 := by omega
    rw [h_eq2] at h
    exact h
  have h2 : (cfg_D0 [(0, 0)] ((4 * q + 2, 0) :: bumpN 6 R)) [target_tm]⊢*
      cfg_D0 [(q, 0)] ((2, 0) :: bumpN (3 * q + 6) R) := by
    have h := d0_four_mul_countdown_all q 1 [(0, 0)] (bumpN 6 R)
    simp only [Nat.mul_one, bumpN_cons, Nat.zero_add] at h
    rw [bumpN_add (3 * q) 6 R] at h
    exact h
  have h3 : (cfg_D0 [(q, 0)] ((2, 0) :: bumpN (3 * q + 6) R)) [target_tm]⊢⁺
      cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 9) R) := by
    have h := step_D0_two 0 [(q, 0)] (bumpN (3 * q + 6) R)
    rw [bumpN_add 3 (3 * q + 6) R] at h
    have h_eq : 3 + (3 * q + 6) = 3 * q + 9 := by omega
    rw [h_eq] at h
    exact h
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3

/-- Unified mod-4 `C0` countdown-to-exit theorem (`one_block_C0_mod4_countdown_to_exit`):
 Every post-collapse state `cfg_C0 [(m + 2, 0), (0, 0)] R` contracts via `C0` and `D0`
 mod-4 countdown into `cfg_D0 L' (bumpN n' R)` with `AllZeroSep L'`. -/
private theorem one_block_C0_mod4_countdown_to_exit (m : ℕ) (R : List (ℕ × ℕ)) :
    ∃ (L' : List (ℕ × ℕ)) (n' : ℕ),
      AllZeroSep L' ∧
      ((cfg_C0 [(m + 2, 0), (0, 0)] R) [target_tm]⊢⁺ cfg_D0 L' (bumpN n' R)) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨[(q + 2, 0)], 3 * q + 4, allZeroSep_cons (q + 2) [] allZeroSep_nil, ?_⟩
      have h_eq : q + q + (q + q) + 2 = 4 * q + 2 := by omega
      rw [h_eq]
      exact c0_mod4_two_to_exit q R
    · refine ⟨[(0, 0), (q, 0)], 3 * q + 6,
        allZeroSep_cons 0 [(q, 0)] (allZeroSep_cons q [] allZeroSep_nil), ?_⟩
      have h_eq : (2 * q + 1) + (2 * q + 1) + 2 = 4 * q + 4 := by omega
      rw [h_eq]
      exact c0_mod4_zero_to_exit q R
  · rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨[(q + 2, 0)], 3 * q + 7, allZeroSep_cons (q + 2) [] allZeroSep_nil, ?_⟩
      have h_eq : 2 * (q + q) + 1 + 2 = 4 * q + 3 := by omega
      rw [h_eq]
      exact c0_mod4_three_to_exit q R
    · refine ⟨[(0, 0), (q, 0)], 3 * q + 9,
        allZeroSep_cons 0 [(q, 0)] (allZeroSep_cons q [] allZeroSep_nil), ?_⟩
      have h_eq : 2 * (2 * q + 1) + 1 + 2 = 4 * q + 5 := by omega
      rw [h_eq]
      exact c0_mod4_one_to_exit q R

/-- Full-cycle 2-block-countdown-to-D0-exit theorem (`full_cycle_al_two_block_to_D0_exit`):
 Every 2-block configuration `cfg_AL [] [(2 * k + 1, 0), (c, 0)]` collapses to 1 block,
 re-expands into `cfg_C0 [(c + 3 * k + 3, 0), (0, 0)] [(2, 0)]`, and completes its
 `C0`/`D0` mod-4 countdown to `cfg_D0 L' [(n' + 2, 0)]` with `AllZeroSep L'`. -/
private theorem full_cycle_al_two_block_to_D0_exit (k c : ℕ) :
    ∃ (L' : List (ℕ × ℕ)) (n' : ℕ),
      AllZeroSep L' ∧
      ((cfg_AL [] [(2 * k + 1, 0), (c, 0)]) [target_tm]⊢⁺ cfg_D0 L' [(2 + n', 0)]) := by
  have h1 := al_two_block_countdown_to_C0 k c
  have h_eq : c + 3 * k + 3 = (c + 3 * k + 1) + 2 := by omega
  rw [h_eq] at h1
  rcases one_block_C0_mod4_countdown_to_exit (c + 3 * k + 1) [(2, 0)] with ⟨L', n', hL', h2⟩
  simp only [bumpN_cons] at h2
  exact ⟨L', n', hL', stepPlus_trans h1 h2⟩

/-- Projection of a pair stack to its canonical zero-separator form `(a, 0)`. -/
private def zeroSep (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, 0))

private theorem allZeroSep_zeroSep (S : List (ℕ × ℕ)) : AllZeroSep (zeroSep S) := by
  induction S with
  | nil => exact allZeroSep_nil
  | cons p S' ih =>
    rcases p with ⟨a, b⟩
    exact allZeroSep_cons a (zeroSep S') ih

private theorem encLeft_zeroSep (L : List (ℕ × ℕ)) : encLeft (zeroSep L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, 0) :: zeroSep L') = encLeft ((a, b) :: L')
    rw [encLeft_cons, encLeft_cons, Nat.mod_one, Nat.mod_one, ih]

private theorem encRight_zeroSep (R : List (ℕ × ℕ)) : encRight (zeroSep R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, 0) :: zeroSep R') = encRight ((d, b) :: R')
    rw [encRight_cons, encRight_cons, Nat.mod_one, Nat.mod_one, ih]

private theorem evalStackCfg_zeroSep (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (zeroSep L) (zeroSep R) = evalStackCfg m L R := by
  cases m <;> simp only [evalStackCfg, cfg_BR, cfg_D0, cfg_CL, cfg_AL, cfg_C0,
    encLeft_zeroSep, encRight_zeroSep]

/-- Step-closed zero-separator pair-stack invariant (`ValidStack630`), eliminating all
 non-zero separator widths (`b > 0`). -/
private def ValidStack630 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, AllZeroSep L ∧ AllZeroSep R ∧ cfg = evalStackCfg m L R

private theorem validStack630_iff_isInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) :
    ValidStack630 cfg ↔ IsInStackSystem cfg := by
  constructor
  · rintro ⟨m, L, R, _, _, h⟩
    exact ⟨m, L, R, h⟩
  · rintro ⟨m, L, R, h⟩
    exact ⟨m, zeroSep L, zeroSep R, allZeroSep_zeroSep L, allZeroSep_zeroSep R,
      h.trans (evalStackCfg_zeroSep m L R).symm⟩

private theorem init_reaches_validStack630 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack630 cfg₀ := by
  rcases init_reaches_stack_system with ⟨m_g, L_g, R_g, hstep, _, _⟩
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    (validStack630_iff_isInStackSystem (evalStackCfg m_g L_g R_g)).mpr ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack630_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack630 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (ValidStack630 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases stack_system_closed cfg ((validStack630_iff_isInStackSystem cfg).mp h) with
    ⟨cfg', hstep, hnext | hhalt⟩
  · exact ⟨cfg', hstep, Or.inl ((validStack630_iff_isInStackSystem cfg').mpr hnext)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

-- ============================================================================
-- Section 7E: Odd `D0` Exit into `.sgl`/`.dbl` Transducer & `ValidStack630` Halting Preimages
-- ============================================================================

/-- Standalone `D0` odd-block `d = 5` transition (`step_D0_five`):
 `cfg_D0 L ((5, b) :: R') ⊢⁺ cfg_BR ((1, 0) :: bumpHead L) (bumpN 6 R')`. -/
private theorem step_D0_five (b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((5, b) :: R')) [target_tm]⊢⁺
    cfg_BR ((1, 0) :: bumpHead L) (bumpN 6 R') := by
  let R₆ := bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead R')))))
  change (cfg_D0 L ((5, b) :: R')) [target_tm]⊢⁺ cfg_BR ((1, 0) :: bumpHead L) R₆
  unfold cfg_D0 cfg_BR
  rw [encRight_succ 4 b, encRight_succ 3 b, encRight_succ 2 b, encRight_succ 1 b, encRight_succ 0 b,
    encRight_zero]
  rw [encLeft_succ 0 0, encLeft_zero 0, ← one_cons_encLeft]
  simp only [R₆, ← one_cons_encRight]
  execute 43

/-- Standalone `D0` odd-block `2 * m' + 7` transition (`step_D0_odd_seven`):
 `cfg_D0 L ((2 * m' + 7, b) :: R') ⊢⁺ cfg_BR ((0, 0) :: L) ((2 * m' + 1, 0) :: bumpN 6 R')`. -/
private theorem step_D0_odd_seven (m' b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((2 * m' + 7, b) :: R')) [target_tm]⊢⁺
    cfg_BR ((0, 0) :: L) ((2 * m' + 1, 0) :: bumpN 6 R') := by
  let R₃ := bumpHead (bumpHead (bumpHead R'))
  let R₆ := bumpHead (bumpHead (bumpHead R₃))
  change (cfg_D0 L ((2 * m' + 7, b) :: R')) [target_tm]⊢⁺ cfg_BR ((0, 0) :: L) ((2 * m' + 1,
    0) :: R₆)
  unfold cfg_D0 cfg_BR
  have hd : 2 * m' + 7 = 2 * (m' + 2) + 3 := by ring
  rw [hd, encRight_succ (2 * (m' + 2) + 2) b, encRight_succ (2 * (m' + 2) + 1) b,
    encRight_succ (2 * (m' + 2)) b, encRight_pow (2 * (m' + 2)) b R']
  have h1 :=
    step_D0_odd_start (encLeft L) ((([1] : List (Fin 2)) ^ (2 * (m' + 2))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> encRight R'))
  have h2 :=
    roundtrip_A (m' + 2) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L) (encRight R')
  have hR3 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R' = encRight R₃ := by
    simp only [R₃, ← one_cons_encRight]
  rw [hR3] at h2
  have hpow2 : ((([1] : List (Fin 2)) ^ (2 * (m' + 2))) +>
    ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₃)) =
      (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
        ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₃)) := by
    have hp : 2 * (m' + 2) = 2 + 2 * (m' + 1) := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow2] at h2
  have h3 := step_A_zero ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L)
    ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
      ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₃)))
  have h4 := roundtrip_A (m' + 1) ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L) (encRight R₃)
  have hR6 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R₃ = encRight R₆ := by
    simp only [R₆, ← one_cons_encRight]
  rw [hR6] at h4
  have h5 := step_A_zero ((0 : Fin 2) >> encLeft L)
    ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +> ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₆))
  have hpow3 : ((([1] : List (Fin 2)) ^ (2 * (m' + 1))) +>
    ((0 : Fin 2) >> (0 : Fin 2) >> encRight R₆)) =
      encRight ((2 * m' + 1, 0) :: R₆) := by
    rw [encRight_pow (2 * m' + 1) 0 R₆]
    have hp : 2 * (m' + 1) = 1 + (2 * m' + 1) := by ring
    rw [hp, list_pow_add, listblank_append_right_assoc]
    rfl
  rw [hpow3] at h4 h5
  rw [← encLeft_zero 0 L] at h5
  exact stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 h5)))

/-- Odd `D0` exit (`2 * m' + 7`) into `cfg_C0` (`d0_odd_seven_to_C0`):
 `cfg_D0 L ((2 * m' + 7, b) :: R')` steps via `step_D0_odd_seven` and `step_BR_C0`
 into `cfg_C0 ((2 * m', 0) :: L) (bumpN 9 R')` (`⊢⁺`). -/
private theorem d0_odd_seven_to_C0 (m' b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((2 * m' + 7, b) :: R')) [target_tm]⊢⁺
    cfg_C0 ((2 * m', 0) :: L) (bumpN 9 R') := by
  have h1 := step_D0_odd_seven m' b L R'
  have h2 := step_BR_C0 (2 * m') 0 ((0, 0) :: L) (bumpN 6 R')
  simp only [bumpN_cons, Nat.zero_add] at h2
  rw [bumpN_add 3 6 R'] at h2
  exact stepPlus_trans h1 h2

/-- Odd `D0` exit at `d = 7` (`m' = 0`) into the multi-block `.sgl` transducer `evalInner`
 (`d0_seven_to_inner_sgl`):
 `cfg_D0 ((2 * k, 0) :: M'') ((7, b) :: R') ⊢⁺ evalInner .C0 M'' [.sgl (2 * k)] (bumpN 9 R')`. -/
private theorem d0_seven_to_inner_sgl (k b : ℕ) (M'' R' : List (ℕ × ℕ)) :
    (cfg_D0 ((2 * k, 0) :: M'') ((7, b) :: R')) [target_tm]⊢⁺
    evalInner .C0 M'' [.sgl (2 * k)] (bumpN 9 R') := by
  have h1 := d0_odd_seven_to_C0 0 b ((2 * k, 0) :: M'') R'
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  have h2 := step_C0_zero_even_raw k 0 0 M'' (encRight (bumpN 9 R'))
  exact stepPlus_trans h1 h2

/-- Odd `D0` exit at `2 * m + 9` on `L = [(0, 0), (q, 0)]` into the multi-block `.dbl`
 transducer `evalInner` (`d0_odd_nine_to_inner_dbl`):
 `cfg_D0 [(0, 0),
   (q, 0)] ((2 * m + 9, b) :: R') ⊢⁺ evalInner .C0 [(q, 0)] [.dbl (2 * m)] (bumpN 12 R')`. -/
private theorem d0_odd_nine_to_inner_dbl (m q b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_D0 [(0, 0), (q, 0)] ((2 * m + 9, b) :: R')) [target_tm]⊢⁺
    evalInner .C0 [(q, 0)] [.dbl (2 * m)] (bumpN 12 R') := by
  have hd : 2 * m + 9 = 2 * (m + 1) + 7 := by ring
  rw [hd]
  have h1 := d0_odd_seven_to_C0 (m + 1) b [(0, 0), (q, 0)] R'
  have hm1 : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [hm1] at h1
  have h2 := step_C0_even m 0 [(0, 0), (q, 0)] (bumpN 9 R')
  simp only [bumpN_cons, Nat.zero_add] at h2
  rw [bumpN_add 3 9 R'] at h2
  have h39 : 3 + 9 = 12 := rfl
  rw [h39] at h2
  have h3 := step_C0_odd_raw m 0 [(q, 0)] (encRight (bumpN 12 R'))
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Halting `ValidStack630` configuration in `cfg_D0 L []` (`validStack630_halt_D0_nil`). -/
private theorem validStack630_halt_D0_nil (L : List (ℕ × ℕ)) (hL : AllZeroSep L) :
    ValidStack630 (cfg_D0 L []) ∧
    ∃ cfg', ((cfg_D0 L []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.D0, L, [], hL, allZeroSep_nil, rfl⟩,
    ⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, default⟩⟩, ?_, rfl⟩
  unfold cfg_D0; execute 1

/-- Halting `ValidStack630` configuration in `cfg_D0 L ((1, 0) :: R')`
  (`validStack630_halt_D0_one`). -/
private theorem validStack630_halt_D0_one (L R' : List (ℕ × ℕ))
    (hL : AllZeroSep L) (hR : AllZeroSep R') :
    ValidStack630 (cfg_D0 L ((1, 0) :: R')) ∧
    ∃ cfg', ((cfg_D0 L ((1, 0) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.D0, L, (1, 0) :: R', hL, allZeroSep_cons 1 R' hR, rfl⟩,
    ⟨some F,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L,
        encRight R'⟩⟩,
    ?_, rfl⟩
  unfold cfg_D0; rw [encRight_succ, encRight_zero]; execute 4

/-- Halting `ValidStack630` configuration in `cfg_BR L ((0, 0) :: R')`
  (`validStack630_halt_BR_zero`). -/
private theorem validStack630_halt_BR_zero (L R' : List (ℕ × ℕ))
    (hL : AllZeroSep L) (hR : AllZeroSep R') :
    ValidStack630 (cfg_BR L ((0, 0) :: R')) ∧
    ∃ cfg', ((cfg_BR L ((0, 0) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨⟨.BR, L, (0, 0) :: R', hL, allZeroSep_cons 0 R' hR, rfl⟩,
    ⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> encLeft L, encRight R'⟩⟩, ?_, rfl⟩
  unfold cfg_BR; rw [encRight_zero]; execute 2

/-- Multi-step halting preimage from `cfg_AL [(0, 0)] ((0, 0) :: R')` inside `ValidStack630`
 (`validStack630_halt_AL_zero_zero`). -/
private theorem validStack630_halt_AL_zero_zero (R' : List (ℕ × ℕ)) (hR : AllZeroSep R') :
    ValidStack630 (cfg_AL [(0, 0)] ((0, 0) :: R')) ∧
    ∃ cfg', ((cfg_AL [(0, 0)] ((0, 0) :: R')) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨.AL, [(0, 0)], (0, 0) :: R', allZeroSep_cons 0 [] allZeroSep_nil,
    allZeroSep_cons 0 R' hR, rfl⟩, ?_⟩
  have h1 := step_AL_zero 0 [] ((0, 0) :: R')
  simp only [bumpHead_cons] at h1
  have h2 := step_C0_nil ((1, 0) :: R')
  obtain ⟨_, cfg', h3, hnone⟩ := validStack630_halt_D0_one [(0, 0)] R'
    (allZeroSep_cons 0 [] allZeroSep_nil) hR
  exact ⟨cfg', stepPlus_trans h1 (stepPlus_trans h2 h3), hnone⟩

-- ============================================================================
-- Section 7F: Mode-Wise Non-Halting Shields (`SafeStack630`) & `IsNotHalt` Reduction
-- ============================================================================

/-- Mode `.CL` is unconditionally halt-free and always steps in `⊢⁺` into `ValidStack630`. -/
private theorem mode_CL_valid_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧ ValidStack630 cfg' := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · exact ⟨cfg_D0 [(0, 0)] R, step_CL_nil R,
      (validStack630_iff_isInStackSystem _).mpr ⟨.D0, [(0, 0)], R, rfl⟩⟩
  · rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k + k = 2 * k := by ring
      rw [hk]
      exact ⟨cfg_BR (bumpHead L') (bumpN (2 * k + 1) R), step_CL_even k b L' R,
        (validStack630_iff_isInStackSystem _).mpr ⟨.BR, bumpHead L', bumpN (2 * k + 1) R, rfl⟩⟩
    · exact ⟨cfg_C0 L' (bumpN (2 * k + 2) R), step_CL_odd k b L' R,
        (validStack630_iff_isInStackSystem _).mpr ⟨.C0, L', bumpN (2 * k + 2) R, rfl⟩⟩

/-- Mode `.AL` is unconditionally halt-free and always steps in `⊢⁺` into `ValidStack630`. -/
private theorem mode_AL_valid_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ ValidStack630 cfg' := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact ⟨cfg_BR [(0, 0)] R, step_AL_nil R,
      (validStack630_iff_isInStackSystem _).mpr ⟨.BR, [(0, 0)], R, rfl⟩⟩
  · exact ⟨cfg_C0 L' (bumpHead R), step_AL_zero b L' R,
      (validStack630_iff_isInStackSystem _).mpr ⟨.C0, L', bumpHead R, rfl⟩⟩
  · exact ⟨cfg_CL ((a, b) :: L') (bumpHead R), step_AL_succ a b L' R,
      (validStack630_iff_isInStackSystem _).mpr ⟨.CL, (a, b) :: L', bumpHead R, rfl⟩⟩

/-- Safe right-stack predicate for Mode `.BR` (excludes the halting gate `(0, b) :: R'`). -/
private def SafeBR630 (R : List (ℕ × ℕ)) : Prop :=
  ∀ b R', R ≠ (0, b) :: R'

/-- Under `SafeBR630 R`, Mode `.BR` steps in `⊢⁺` into `ValidStack630` without halting. -/
private theorem mode_BR_safe_valid_nonhalting (L R : List (ℕ × ℕ)) (hR : SafeBR630 R) :
    ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ ValidStack630 cfg' := by
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · refine ⟨cfg_CL L [(0, 0)], ?_,
      (validStack630_iff_isInStackSystem _).mpr ⟨.CL, L, [(0, 0)], rfl⟩⟩
    unfold cfg_BR cfg_CL
    rw [encRight_nil, encRight_zero 0 [], encRight_nil]
    execute 1
  · exact False.elim (hR b R' rfl)
  · exact ⟨cfg_C0 (bumpN d L) (bumpN 3 R'), step_BR_C0 d b L R',
      (validStack630_iff_isInStackSystem _).mpr ⟨.C0, bumpN d L, bumpN 3 R', rfl⟩⟩

/-- Safe right-stack predicate for Mode `.D0` (excludes `[]` and `(1, b) :: R'`). -/
private def SafeD0630 (R : List (ℕ × ℕ)) : Prop :=
  R ≠ [] ∧ ∀ b R', R ≠ (1, b) :: R'

/-- Under `SafeD0630 R`, Mode `.D0` steps in `⊢⁺` into `ValidStack630` without halting. -/
private theorem mode_D0_safe_valid_nonhalting (L R : List (ℕ × ℕ)) (hR : SafeD0630 R) :
    ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack630 cfg' := by
  rcases R with _ | ⟨⟨_ | _ | _ | _ | d, b⟩, R'⟩
  · exact False.elim (hR.1 rfl)
  · exact ⟨cfg_D0 (bumpN 2 L) (bumpHead R'), step_D0_zero b L R',
      (validStack630_iff_isInStackSystem _).mpr ⟨.D0, bumpN 2 L, bumpHead R', rfl⟩⟩
  · exact False.elim (hR.2 b R' rfl)
  · exact ⟨cfg_D0 ((0, 0) :: L) (bumpN 3 R'), step_D0_two b L R',
      (validStack630_iff_isInStackSystem _).mpr ⟨.D0, (0, 0) :: L, bumpN 3 R', rfl⟩⟩
  · exact ⟨cfg_BR ((1, 0) :: (0, 0) :: L) (bumpN 3 R'), step_D0_three b L R',
      (validStack630_iff_isInStackSystem _).mpr ⟨.BR, (1, 0) :: (0, 0) :: L, bumpN 3 R', rfl⟩⟩
  · rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨_ | m', rfl⟩
    · have hm : m + m + 4 = 2 * m + 4 := by ring
      rw [hm]
      exact ⟨cfg_D0 (bumpHead L) ((2 * m, 0) :: bumpN 3 R'), step_D0_even_four m b L R',
        (validStack630_iff_isInStackSystem _).mpr ⟨.D0, bumpHead L, (2 * m, 0) :: bumpN 3 R', rfl⟩⟩
    · exact ⟨cfg_BR ((1, 0) :: bumpHead L) (bumpN 6 R'), step_D0_five b L R',
        (validStack630_iff_isInStackSystem _).mpr ⟨.BR, (1, 0) :: bumpHead L, bumpN 6 R', rfl⟩⟩
    · have hd : 2 * (m' + 1) + 1 + 4 = 2 * m' + 7 := by ring
      rw [hd]
      exact ⟨cfg_BR ((0, 0) :: L) ((2 * m' + 1, 0) :: bumpN 6 R'),
        step_D0_odd_seven m' b L R',
        (validStack630_iff_isInStackSystem _).mpr
          ⟨.BR, (0, 0) :: L, (2 * m' + 1, 0) :: bumpN 6 R', rfl⟩⟩

/-- Safe left-stack predicate for Mode `.C0` (excludes the `.sgl` inner-loop entry `(0, b') :: (2 *
  k, b₂) :: M''`). -/
private def SafeC0630 (M : List (ℕ × ℕ)) : Prop :=
  ∀ b' k b₂ M'', M ≠ (0, b') :: (2 * k, b₂) :: M''

/-- Under `SafeC0630 M`, Mode `.C0` steps in `⊢⁺` into `ValidStack630` without halting. -/
private theorem mode_C0_safe_valid_nonhalting (M S : List (ℕ × ℕ)) (hM : SafeC0630 M) :
    ∃ cfg', ((cfg_C0 M S) [target_tm]⊢⁺ cfg') ∧ ValidStack630 cfg' := by
  rcases M with _ | ⟨⟨_ | _ | a', b'⟩, _ | ⟨⟨a₂, b₂⟩, M''⟩⟩
  · exact ⟨cfg_D0 [(0, 0)] S, step_C0_nil S,
      (validStack630_iff_isInStackSystem _).mpr ⟨.D0, [(0, 0)], S, rfl⟩⟩
  · exact ⟨cfg_BR [(1, 0), (0, 0)] S, step_C0_zero_singleton b' S,
      (validStack630_iff_isInStackSystem _).mpr ⟨.BR, [(1, 0), (0, 0)], S, rfl⟩⟩
  · rcases Nat.even_or_odd a₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k + k = 2 * k := by ring
      rw [hk] at hM
      exact False.elim (hM b' k b₂ M'' rfl)
    · exact ⟨cfg_BR ((1, 0) :: bumpN (2 * k + 3) M'') S,
        step_C0_zero_odd k b' b₂ M'' S,
        (validStack630_iff_isInStackSystem _).mpr
          ⟨.BR, (1, 0) :: bumpN (2 * k + 3) M'', S, rfl⟩⟩
  · exact ⟨cfg_D0 [(0, 0)] ((0, 0) :: S),
      stepPlus_trans (step_C0_one b' [] S) (step_C0_nil ((0, 0) :: S)),
      (validStack630_iff_isInStackSystem _).mpr ⟨.D0, [(0, 0)], (0, 0) :: S, rfl⟩⟩
  · exact ⟨cfg_C0 ((a₂, b₂) :: M'') ((0, 0) :: S),
      step_C0_one b' ((a₂, b₂) :: M'') S,
      (validStack630_iff_isInStackSystem _).mpr ⟨.C0, (a₂, b₂) :: M'', (0, 0) :: S, rfl⟩⟩
  · exact ⟨cfg_CL [(a', b')] ((0, 0) :: S),
      step_C0_add_two a' b' [] S,
      (validStack630_iff_isInStackSystem _).mpr ⟨.CL, [(a', b')], (0, 0) :: S, rfl⟩⟩
  · exact ⟨cfg_CL ((a', b') :: (a₂, b₂) :: M'') ((0, 0) :: S),
      step_C0_add_two a' b' ((a₂, b₂) :: M'') S,
      (validStack630_iff_isInStackSystem _).mpr
        ⟨.CL, (a', b') :: (a₂, b₂) :: M'', (0, 0) :: S, rfl⟩⟩

/-- Unified 1-macro-step non-halting configuration shield across all 5 stack modes of this
    machine. -/
private def SafeStack630 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ L R, cfg = cfg_CL L R) ∨
  (∃ L R, cfg = cfg_AL L R) ∨
  (∃ L R, cfg = cfg_BR L R ∧ SafeBR630 R) ∨
  (∃ L R, cfg = cfg_D0 L R ∧ SafeD0630 R) ∨
  (∃ L R, cfg = cfg_C0 L R ∧ SafeC0630 L)

/-- Every configuration in `SafeStack630` steps in `⊢⁺` into `ValidStack630` without halting. -/
private theorem safeStack630_steps_to_validStack630 (cfg : Cfg (Fin 2) (Fin 6)) (h : SafeStack630
  cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ ValidStack630 cfg' := by
  rcases h with ⟨L, R, rfl⟩ | ⟨L, R, rfl⟩ | ⟨L, R, rfl, hR⟩ | ⟨L, R, rfl, hR⟩ | ⟨L, R, rfl, hL⟩
  · exact mode_CL_valid_nonhalting L R
  · exact mode_AL_valid_nonhalting L R
  · exact mode_BR_safe_valid_nonhalting L R hR
  · exact mode_D0_safe_valid_nonhalting L R hR
  · exact mode_C0_safe_valid_nonhalting L R hL

/-- Any `⊢⁺`-closed invariant `Inv` initialized at `cfg_CL [(1, 0), (0, 0)] [(0, 0)]`
 implies `IsNotHalt target_tm`. -/
private theorem is_not_halt_of_safeStack630_invariant (Inv : Cfg (Fin 2) (Fin 6) → Prop)
    (h0 : Inv (cfg_CL [(1, 0), (0, 0)] [(0, 0)]))
    (hstep : ∀ cfg, Inv cfg → ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ Inv cfg') :
    IsNotHalt target_tm := by
  have hinit : ((init []) [target_tm]⊢⁺ cfg_CL [(1, 0), (0, 0)] [(0, 0)]) := by
    rw [init_nil]
    unfold cfg_CL
    rw [encLeft_succ 0 0 [(0, 0)], encLeft_zero 0 [(0, 0)], encLeft_zero 0 [], encLeft_nil,
      zero_cons_default, encRight_zero 0 [], encRight_nil, zero_cons_default]
    execute 8
  exact IsNotHalt.of_reachesPlus_invariant (stepPlus_stepStar hinit) h0 hstep

/-- Complete 2-block countdown and 1-block collapse theorem from `cfg_BR [(0, 0)]`:
 `cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)]` drains `2k + 2` into `cfg_OneBlock [(c + 3 * k + 3, 0)]`
 and re-absorbs the collapsed 1-block tape into `cfg_BR [(1, 0), (c + 3 * k + 3, 0), (0, 0)] []`. -/
private theorem br_two_block_countdown_to_BR (k c : ℕ) :
    (cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)]) [target_tm]⊢⁺
    cfg_BR [(1, 0), (c + 3 * k + 3, 0), (0, 0)] [] := by
  have h1 := br_two_block_countdown_all k [(c, 0)]
  simp only [bumpN_cons] at h1
  have h2 := br_one_to_oneBlock 0 [(c + 3 * k, 0)]
  simp only [bumpN_cons] at h2
  have h3 := oneBlock_singleton_to_BR (c + 3 * k + 2) 0
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_trans h2 h3)

/-- Post-collapse entry into `cfg_C0` from `cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)]`:
 `cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)] ⊢⁺ cfg_C0 [(c + 3 * k + 3, 0), (0, 0)] [(2, 0)]`. -/
private theorem br_two_block_countdown_to_C0 (k c : ℕ) :
    (cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)]) [target_tm]⊢⁺
    cfg_C0 [(c + 3 * k + 3, 0), (0, 0)] [(2, 0)] := by
  have h1 := br_two_block_countdown_to_BR k c
  have h2 : (cfg_BR [(1, 0), (c + 3 * k + 3, 0), (0, 0)] []) [target_tm]⊢⁺
      cfg_CL [(1, 0), (c + 3 * k + 3, 0), (0, 0)] [(0, 0)] := by
    unfold cfg_BR cfg_CL
    rw [encRight_nil, encRight_zero 0 [], encRight_nil]
    execute 1
  have h3 := step_CL_odd 0 0 [(c + 3 * k + 3, 0), (0, 0)] [(0, 0)]
  simp only [Nat.mul_zero, Nat.zero_add, bumpN_cons] at h3
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Full-cycle 2-block-countdown-to-D0-exit theorem from `cfg_BR [(0, 0)]`
 (`full_cycle_br_two_block_to_D0_exit`):
 Every 2-block configuration `cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)]` collapses to 1 block,
 re-expands into `cfg_C0 [(c + 3 * k + 3, 0), (0, 0)] [(2, 0)]`, and completes its
 `C0`/`D0` mod-4 countdown to `cfg_D0 L' [(2 + n', 0)]` with `AllZeroSep L'`. -/
private theorem full_cycle_br_two_block_to_D0_exit (k c : ℕ) :
    ∃ (L' : List (ℕ × ℕ)) (n' : ℕ),
      AllZeroSep L' ∧
      ((cfg_BR [(0, 0)] [(2 * k + 1, 0), (c, 0)]) [target_tm]⊢⁺ cfg_D0 L' [(2 + n', 0)]) := by
  have h1 := br_two_block_countdown_to_C0 k c
  have h_eq : c + 3 * k + 3 = (c + 3 * k + 1) + 2 := by omega
  rw [h_eq] at h1
  rcases one_block_C0_mod4_countdown_to_exit (c + 3 * k + 1) [(2, 0)] with ⟨L', n', hL', h2⟩
  simp only [bumpN_cons] at h2
  exact ⟨L', n', hL', stepPlus_trans h1 h2⟩

/-- General `D0` mod-4 countdown and exit for `d = 4 * q` (`d ≡ 0 (mod 4)`) on arbitrary `L, R'`:
 `cfg_D0 L ((4 * q, 0) :: R') ⊢⁺ cfg_D0 (bumpN 2 (bumpN q L)) (bumpHead (bumpN (3 * q) R'))`. -/
private theorem d0_four_mul_zero_to_D0 (q : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((4 * q, 0) :: R')) [target_tm]⊢⁺
    cfg_D0 (bumpN 2 (bumpN q L)) (bumpHead (bumpN (3 * q) R')) := by
  have h1 : (cfg_D0 L ((4 * q, 0) :: R')) [target_tm]⊢*
      cfg_D0 (bumpN q L) ((0, 0) :: bumpN (3 * q) R') := by
    simpa [Nat.mul_zero, Nat.add_zero] using d0_four_mul_countdown_all q 0 L R'
  exact stepStar_stepPlus_stepPlus h1 (step_D0_zero 0 (bumpN q L) (bumpN (3 * q) R'))

/-- General `D0` mod-4 countdown and exit for `d = 4 * q + 2` (`d ≡ 2 (mod 4)`) on arbitrary `L,
  R'`:
 `cfg_D0 L ((4 * q + 2, 0) :: R') ⊢⁺ cfg_D0 ((0, 0) :: bumpN q L) (bumpN (3 + 3 * q) R')`. -/
private theorem d0_four_mul_two_to_D0 (q : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((4 * q + 2, 0) :: R')) [target_tm]⊢⁺
    cfg_D0 ((0, 0) :: bumpN q L) (bumpN (3 + 3 * q) R') := by
  have h1 : (cfg_D0 L ((4 * q + 2, 0) :: R')) [target_tm]⊢*
      cfg_D0 (bumpN q L) ((2, 0) :: bumpN (3 * q) R') := by
    simpa [Nat.mul_one] using d0_four_mul_countdown_all q 1 L R'
  have h2 := step_D0_two 0 (bumpN q L) (bumpN (3 * q) R')
  rw [bumpN_add 3 (3 * q) R'] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

/-- From `init []`, the machine reaches `cfg_C0 [(0, 0)] [(2, 0)]` in `⊢⁺`. -/
private theorem init_reaches_C0_zero_two :
    ((init []) [target_tm]⊢⁺ cfg_C0 [(0, 0)] [(2, 0)]) := by
  have h1 : ((init []) [target_tm]⊢⁺ cfg_CL [(1, 0), (0, 0)] [(0, 0)]) := by
    rw [init_nil]
    unfold cfg_CL
    rw [encLeft_succ 0 0 [(0, 0)], encLeft_zero 0 [(0, 0)], encLeft_zero 0 [], encLeft_nil,
      zero_cons_default, encRight_zero 0 [], encRight_nil, zero_cons_default]
    execute 8
  have h2 := step_CL_odd 0 0 [(0, 0)] [(0, 0)]
  simp only [Nat.mul_zero, Nat.zero_add, bumpN_cons] at h2
  exact stepPlus_trans h1 h2

/-- End-to-end `IsNotHalt target_tm` reduction to a `Mode CL` return invariant
 `InvCL : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop` initialized at `InvCL [(1, 0), (0, 0)] [(0, 0)]`. -/
private theorem is_not_halt_of_CL_return_invariant
    (InvCL : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    (h0 : InvCL [(1, 0), (0, 0)] [(0, 0)])
    (hstep : ∀ L R, InvCL L R → ∃ L' R', ((cfg_CL L R) [target_tm]⊢⁺ cfg_CL L' R') ∧ InvCL L' R') :
    IsNotHalt target_tm := by
  refine is_not_halt_of_safeStack630_invariant (fun cfg => ∃ L R, InvCL L R ∧ cfg = cfg_CL L R)
    ⟨[(1, 0), (0, 0)], [(0, 0)], h0, rfl⟩ ?_
  rintro _ ⟨L, R, hLR, rfl⟩
  obtain ⟨L', R', hplus, hLR'⟩ := hstep L R hLR
  exact ⟨cfg_CL L' R', hplus, ⟨L', R', hLR', rfl⟩⟩

/-- End-to-end `IsNotHalt target_tm` reduction to a `Mode C0` return invariant
 `InvC0 : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop` initialized at `InvC0 [(0, 0)] [(2, 0)]`. -/
private theorem is_not_halt_of_C0_return_invariant
    (InvC0 : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    (h0 : InvC0 [(0, 0)] [(2, 0)])
    (hstep : ∀ L R, InvC0 L R → ∃ L' R', ((cfg_C0 L R) [target_tm]⊢⁺ cfg_C0 L' R') ∧ InvC0 L' R') :
    IsNotHalt target_tm := by
  refine IsNotHalt.of_reachesPlus_invariant (P := fun cfg => ∃ L R, InvC0 L R ∧ cfg = cfg_C0 L R)
    (stepPlus_stepStar init_reaches_C0_zero_two) ⟨[(0, 0)], [(2, 0)], h0, rfl⟩ ?_
  rintro _ ⟨L, R, hLR, rfl⟩
  obtain ⟨L', R', hplus, hLR'⟩ := hstep L R hLR
  exact ⟨cfg_C0 L' R', hplus, ⟨L', R', hLR', rfl⟩⟩

-- ============================================================================
-- Section 7G: General Odd `D0` (`2 * k + 9`) & Singleton `C0` Contractions
-- ============================================================================

/-- General odd `D0` (`2 * k + 9`) contraction across `BR` and `C0` back into `cfg_C0`:
 For EVERY `k, b : ℕ` and EVERY `L, R' : List (ℕ × ℕ)`,
 `cfg_D0 L ((2 * k + 9, b) :: R')` steps via `d0_odd_seven_to_C0 (k + 1)` to
 `cfg_C0 ((2 * k + 2, 0) :: L) (bumpN 9 R')` and immediately drains `(2 * k + 2, 0)`
 via `step_C0_even` into `cfg_C0 (bumpN (2 * k + 1) L) (bumpN 12 R')` (`⊢⁺`). -/
private theorem d0_odd_nine_to_C0 (k b : ℕ) (L R' : List (ℕ × ℕ)) :
    (cfg_D0 L ((2 * k + 9, b) :: R')) [target_tm]⊢⁺
    cfg_C0 (bumpN (2 * k + 1) L) (bumpN 12 R') := by
  have hd : 2 * k + 9 = 2 * (k + 1) + 7 := by ring
  rw [hd]
  have h1 := d0_odd_seven_to_C0 (k + 1) b L R'
  have hk : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [hk] at h1
  have h2 := step_C0_even k 0 L (bumpN 9 R')
  rw [bumpN_add 3 9 R'] at h2
  have h39 : 3 + 9 = 12 := rfl
  rw [h39] at h2
  exact stepPlus_trans h1 h2

/-- Complete contraction from `cfg_D0 [(2 * m + 1, 0)] ((2 * k + 9, b) :: R')` into `cfg_BR`:
 drains `2 * k + 9` to `cfg_C0 [(2 * (m + k + 1), 0)] (bumpN 12 R')` and drains the
 resulting even singleton in `C0` to
 `cfg_BR [(1, 0), (0, 0)] (bumpN (3 * m + 3 * k + 15) R')` (`⊢⁺`). -/
private theorem d0_odd_nine_odd_singleton_to_BR (k m b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_D0 [(2 * m + 1, 0)] ((2 * k + 9, b) :: R')) [target_tm]⊢⁺
    cfg_BR [(1, 0), (0, 0)] (bumpN (3 * m + 3 * k + 15) R') := by
  have h1 := d0_odd_nine_to_C0 k b [(2 * m + 1, 0)] R'
  simp only [bumpN_cons] at h1
  have hm : 2 * m + 1 + (2 * k + 1) = 2 * (m + k + 1) := by ring
  rw [hm] at h1
  have h2 := c0_even_singleton_drain_to_BR (m + k + 1) (bumpN 12 R')
  rw [bumpN_add (3 * (m + k + 1)) 12 R'] at h2
  have h_add : 3 * (m + k + 1) + 12 = 3 * m + 3 * k + 15 := by ring
  rw [h_add] at h2
  exact stepPlus_trans h1 h2

/-- Singleton `C0` transition for `[(1, 0)]` into `cfg_D0 [(2, 0)] (bumpHead S)`. -/
private theorem c0_one_singleton_to_D0 (S : List (ℕ × ℕ)) :
    (cfg_C0 [(1, 0)] S) [target_tm]⊢⁺ cfg_D0 [(2, 0)] (bumpHead S) := by
  have h1 := step_C0_one 0 [] S
  have h2 := step_C0_nil ((0, 0) :: S)
  have h3 := step_D0_zero 0 [(0, 0)] S
  simp only [bumpN_cons, Nat.zero_add] at h3
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- Singleton `C0` transition for `[(2 * k + 3, 0)]` into `cfg_D0 [(0, 0)] ((2 * k + 2, 0) ::
    S)`. -/
private theorem c0_odd_ge3_singleton_to_D0 (k : ℕ) (S : List (ℕ × ℕ)) :
    (cfg_C0 [(2 * k + 3, 0)] S) [target_tm]⊢⁺
    cfg_D0 [(0, 0)] ((2 * k + 2, 0) :: S) :=
  stepPlus_trans (step_C0_odd_add_three k 0 [] S) (step_C0_nil ((2 * k + 2, 0) :: S))

/-- Mod-4 singleton `C0` countdown and exit for `[(4 * q + 3, 0)]`:
 `cfg_C0 [(4 * q + 3, 0)] S ⊢⁺ cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 3) S)`. -/
private theorem c0_singleton_mod4_three_to_D0 (q : ℕ) (S : List (ℕ × ℕ)) :
    (cfg_C0 [(4 * q + 3, 0)] S) [target_tm]⊢⁺
    cfg_D0 [(0, 0), (q, 0)] (bumpN (3 * q + 3) S) := by
  have h1 : (cfg_C0 [(4 * q + 3, 0)] S) [target_tm]⊢⁺
      cfg_D0 [(0, 0)] ((4 * q + 2, 0) :: S) := by
    have h := c0_odd_ge3_singleton_to_D0 (2 * q) S
    have h_eq : 2 * (2 * q) = 4 * q := by ring
    rw [h_eq] at h
    exact h
  have h2 := d0_four_mul_two_to_D0 q [(0, 0)] S
  simp only [bumpN_cons, Nat.zero_add] at h2
  have h_add : 3 + 3 * q = 3 * q + 3 := by ring
  rw [h_add] at h2
  exact stepPlus_trans h1 h2

/-- Mod-4 singleton `C0` countdown and exit for `[(4 * q + 5, 0)]`:
 `cfg_C0 [(4 * q + 5, 0)] S ⊢⁺ cfg_D0 [(q + 3, 0)] (bumpN (3 * q + 4) S)`. -/
private theorem c0_singleton_mod4_one_to_D0 (q : ℕ) (S : List (ℕ × ℕ)) :
    (cfg_C0 [(4 * q + 5, 0)] S) [target_tm]⊢⁺
    cfg_D0 [(q + 3, 0)] (bumpN (3 * q + 4) S) := by
  have h1 : (cfg_C0 [(4 * q + 5, 0)] S) [target_tm]⊢⁺
      cfg_D0 [(0, 0)] ((4 * (q + 1), 0) :: S) := by
    have h := c0_odd_ge3_singleton_to_D0 (2 * q + 1) S
    have h_eq1 : 2 * (2 * q + 1) + 3 = 4 * q + 5 := by ring
    have h_eq2 : 2 * (2 * q + 1) + 2 = 4 * (q + 1) := by ring
    rw [h_eq1, h_eq2] at h
    exact h
  have h2 := d0_four_mul_zero_to_D0 (q + 1) [(0, 0)] S
  simp only [bumpN_cons, Nat.zero_add] at h2
  change (cfg_D0 [(0, 0)] ((4 * (q + 1), 0) :: S)) [target_tm]⊢⁺
    cfg_D0 [(q + 1 + 2, 0)] (bumpN 1 (bumpN (3 * (q + 1)) S)) at h2
  rw [bumpN_add 1 (3 * (q + 1)) S] at h2
  have hq : q + 1 + 2 = q + 3 := by ring
  have h_add : 1 + 3 * (q + 1) = 3 * q + 4 := by ring
  rw [hq, h_add] at h2
  exact stepPlus_trans h1 h2

/-- Unified odd-singleton `C0` countdown-to-D0-exit theorem:
 For EVERY `m : ℕ` and `S : List (ℕ × ℕ)`, `cfg_C0 [(2 * m + 1, 0)] S` contracts
 through `C0` and `D0` mod-4 countdown into `cfg_D0 L' (bumpN n' S)` with `AllZeroSep L'`. -/
private theorem one_block_C0_singleton_odd_to_D0_exit (m : ℕ) (S : List (ℕ × ℕ)) :
    ∃ (L' : List (ℕ × ℕ)) (n' : ℕ),
      AllZeroSep L' ∧
      ((cfg_C0 [(2 * m + 1, 0)] S) [target_tm]⊢⁺ cfg_D0 L' (bumpN n' S)) := by
  rcases m with _ | m'
  · refine ⟨[(2, 0)], 1, allZeroSep_cons 2 [] allZeroSep_nil, ?_⟩
    exact c0_one_singleton_to_D0 S
  · rcases Nat.even_or_odd m' with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨[(0, 0), (q, 0)], 3 * q + 3,
        allZeroSep_cons 0 [(q, 0)] (allZeroSep_cons q [] allZeroSep_nil), ?_⟩
      have h_eq : 2 * (q + q + 1) + 1 = 4 * q + 3 := by omega
      rw [h_eq]
      exact c0_singleton_mod4_three_to_D0 q S
    · refine ⟨[(q + 3, 0)], 3 * q + 4, allZeroSep_cons (q + 3) [] allZeroSep_nil, ?_⟩
      have h_eq : 2 * (2 * q + 1 + 1) + 1 = 4 * q + 5 := by omega
      rw [h_eq]
      exact c0_singleton_mod4_one_to_D0 q S

/-- Complete `D0 -> C0 -> D0` cycle contraction for an even singleton left stack `[(2 * m, 0)]`
 and an odd right head `(2 * k + 9, b) :: R'`:
 `cfg_D0 [(2 * m, 0)] ((2 * k + 9, b) :: R')` steps via `d0_odd_nine_to_C0` to
 `cfg_C0 [(2 * (m + k) + 1, 0)] (bumpN 12 R')` and exits via
 `one_block_C0_singleton_odd_to_D0_exit` back to `cfg_D0 L' (bumpN n' R')` with `AllZeroSep L'`. -/
private theorem d0_odd_nine_even_singleton_to_D0_exit (k m b : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ (L' : List (ℕ × ℕ)) (n' : ℕ),
      AllZeroSep L' ∧
      ((cfg_D0 [(2 * m, 0)] ((2 * k + 9, b) :: R')) [target_tm]⊢⁺ cfg_D0 L' (bumpN n' R')) := by
  have h1 := d0_odd_nine_to_C0 k b [(2 * m, 0)] R'
  simp only [bumpN_cons] at h1
  have hm : 2 * m + (2 * k + 1) = 2 * (m + k) + 1 := by ring
  rw [hm] at h1
  obtain ⟨L', n', hL', h2⟩ := one_block_C0_singleton_odd_to_D0_exit (m + k) (bumpN 12 R')
  rw [bumpN_add n' 12 R'] at h2
  exact ⟨L', n' + 12, hL', stepPlus_trans h1 h2⟩

/-- Standalone `D0` (`d = 7`) transition on empty left stack `L = []` into `cfg_BR`:
 `cfg_D0 [] ((7, b) :: R') ⊢⁺ cfg_BR [(1, 0), (0, 0)] (bumpN 9 R')`. -/
private theorem d0_seven_nil_to_BR (b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_D0 [] ((7, b) :: R')) [target_tm]⊢⁺
    cfg_BR [(1, 0), (0, 0)] (bumpN 9 R') := by
  have h1 := d0_odd_seven_to_C0 0 b [] R'
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  exact stepPlus_trans h1 (step_C0_zero_singleton 0 (bumpN 9 R'))

/-- Standalone `D0` (`d = 7`) transition on an odd-headed left stack `(2 * k + 1, b₂) :: M''`
 into `cfg_BR`:
 `cfg_D0 ((2 * k + 1, b₂) :: M'') ((7, b) :: R') ⊢⁺
 cfg_BR ((1, 0) :: bumpN (2 * k + 3) M'') (bumpN 9 R')`. -/
private theorem d0_seven_odd_head_to_BR (k b₂ b : ℕ) (M'' R' : List (ℕ × ℕ)) :
    (cfg_D0 ((2 * k + 1, b₂) :: M'') ((7, b) :: R')) [target_tm]⊢⁺
    cfg_BR ((1, 0) :: bumpN (2 * k + 3) M'') (bumpN 9 R') := by
  have h1 := d0_odd_seven_to_C0 0 b ((2 * k + 1, b₂) :: M'') R'
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  exact stepPlus_trans h1 (step_C0_zero_odd k 0 b₂ M'' (bumpN 9 R'))

/-- Standalone `D0` (`d = 7`) transition on an odd singleton left stack `[(2 * k + 1, b₂)]`
 into `cfg_BR`:
 `cfg_D0 [(2 * k + 1, b₂)] ((7, b) :: R') ⊢⁺
 cfg_BR [(1, 0), (2 * k + 2, 0)] (bumpN 9 R')`. -/
private theorem d0_seven_odd_singleton_to_BR (k b₂ b : ℕ) (R' : List (ℕ × ℕ)) :
    (cfg_D0 [(2 * k + 1, b₂)] ((7, b) :: R')) [target_tm]⊢⁺
    cfg_BR [(1, 0), (2 * k + 2, 0)] (bumpN 9 R') := by
  have h := d0_seven_odd_head_to_BR k b₂ b [] R'
  rwa [bumpN_nil] at h

/-- Complete `D0` (`d = 5`) contraction across `BR` into `cfg_C0` on a non-empty right tail
 `(r, bR) :: R''`:
 `cfg_D0 L ((5, b) :: (r, bR) :: R'') ⊢⁺ cfg_C0 ((r + 6, 0) :: bumpHead L) (bumpN 3 R'')`. -/
private theorem d0_five_cons_to_C0 (b r bR : ℕ) (L R'' : List (ℕ × ℕ)) :
    (cfg_D0 L ((5, b) :: (r, bR) :: R'')) [target_tm]⊢⁺
    cfg_C0 ((r + 6, 0) :: bumpHead L) (bumpN 3 R'') := by
  have h1 := step_D0_five b L ((r, bR) :: R'')
  simp only [bumpN_cons] at h1
  have hr : r + 6 = (r + 5) + 1 := by omega
  rw [hr] at h1
  have h2 := step_BR_C0 (r + 5) bR ((1, 0) :: bumpHead L) R''
  simp only [bumpN_cons] at h2
  have hr2 : 1 + (r + 5) = r + 6 := by omega
  rw [hr2] at h2
  exact stepPlus_trans h1 h2

/-- Complete `D0` (`d = 5`) contraction across `BR` and `C0` for an even second right element
 `(2 * k, bR) :: R''`:
 `cfg_D0 L ((5, b) :: (2 * k, bR) :: R'') ⊢⁺ cfg_C0 (bumpN (2 * k + 6) L) (bumpN 6 R'')`. -/
private theorem d0_five_even_cons_to_C0 (k b bR : ℕ) (L R'' : List (ℕ × ℕ)) :
    (cfg_D0 L ((5, b) :: (2 * k, bR) :: R'')) [target_tm]⊢⁺
    cfg_C0 (bumpN (2 * k + 6) L) (bumpN 6 R'') := by
  have h1 := d0_five_cons_to_C0 b (2 * k) bR L R''
  have hk : 2 * k + 6 = 2 * (k + 2) + 2 := by ring
  rw [hk] at h1
  have h2 := step_C0_even (k + 2) 0 (bumpHead L) (bumpN 3 R'')
  rw [← bumpN_succ (2 * (k + 2) + 1) L, bumpN_add 3 3 R''] at h2
  have hk2 : 2 * (k + 2) + 1 + 1 = 2 * k + 6 := by ring
  have h33 : 3 + 3 = 6 := rfl
  rw [hk2, h33] at h2
  exact stepPlus_trans h1 h2

/-- Complete `D0` (`d = 5`) contraction across `BR` and `C0` for an odd second right element
 `(2 * k + 1, bR) :: R''`:
 `cfg_D0 L ((5, b) :: (2 * k + 1, bR) :: R'') ⊢⁺
 cfg_C0 (bumpHead L) ((2 * k + 6, 0) :: bumpN 3 R'')`. -/
private theorem d0_five_odd_cons_to_C0 (k b bR : ℕ) (L R'' : List (ℕ × ℕ)) :
    (cfg_D0 L ((5, b) :: (2 * k + 1, bR) :: R'')) [target_tm]⊢⁺
    cfg_C0 (bumpHead L) ((2 * k + 6, 0) :: bumpN 3 R'') := by
  have h1 := d0_five_cons_to_C0 b (2 * k + 1) bR L R''
  have hk : 2 * k + 1 + 6 = 2 * (k + 2) + 3 := by ring
  rw [hk] at h1
  have h2 := step_C0_odd_add_three (k + 2) 0 (bumpHead L) (bumpN 3 R'')
  have hk2 : 2 * (k + 2) + 2 = 2 * k + 6 := by ring
  rw [hk2] at h2
  exact stepPlus_trans h1 h2

-- ============================================================================
-- Section 8: Anti-Cheat & Non-Vacuity Witnesses
-- ============================================================================

private theorem audit_stack_nonempty : ∃ cfg, IsInStackSystem cfg :=
  ⟨cfg_BR [(0, 0)] [], .BR, [(0, 0)], [], rfl⟩

private theorem audit_init_neq_cfg0 : (init ([] : List (Fin 2))) ≠ cfg_BR [(0, 0)] [] := by
  intro h
  have hq : (init ([] : List (Fin 2))).tape.left.head = (cfg_BR [(0, 0)] []).tape.left.head :=
    congrArg (fun c => c.tape.left.head) h
  revert hq; decide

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

end BusyBeaver.M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB
