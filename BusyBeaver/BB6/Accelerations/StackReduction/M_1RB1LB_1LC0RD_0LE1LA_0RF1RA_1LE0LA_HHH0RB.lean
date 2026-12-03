/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Machine `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`
(https://wiki.bbchallenge.org/wiki/User:RobinCodes/Next_Steps).

The machine reduces to an asymmetric 4-mode (`EL`, `AL0`, `AL1`, `AL2`) two-sided digit-stack
system whose left stack encodes `1^{a+1}` blocks separated by single `0`s while the right stack
allows both `0` and `00` separators (`1 + (b mod 2)`). From `init []`, an explicit finite trace
enters `.AL0` with non-trivial multi-block stacks, closed under bidirectional sweeps and arbitrary
stack transfer.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 4, Stmt.write 1 Dir.left)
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

private theorem zero_pow_default (n : ℕ) : ((([0] : List (Fin 2)) ^ n) +>
  (default : ListBlank (Fin 2))) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> default) = default
    rw [ih, zero_cons_default]

private theorem zero_pow_one_add (n : ℕ) (Z : ListBlank (Fin 2)) :
    ((([0] : List (Fin 2)) ^ (1 + n)) +> Z) = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> Z) := by
  rw [Nat.add_comm 1 n]
  rfl

/-- Left pair-stack encoder (`strideL = 1, offsetL = 1, sepL = 1, maxSepL = 1`)
 and right pair-stack encoder (`strideR = 1, offsetR = 1, sepR = 1, maxSepR = 2`). -/
private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    b) :: L =>
      (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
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

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_mod2 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, b % 2) :: R) := by
  simp only [encRight_cons, Nat.mod_mod]

private theorem encRight_zero_sep0 (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_zero_sep1 (R : List (ℕ × ℕ)) :
    encRight ((0, 1) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_cons_simp (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm d 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def bumpR : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (d, b) :: R => (d + 1, b) :: R

private theorem one_cons_encRight (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bumpR R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bumpR]
  · exact (encRight_succ d b R').symm

private def pushOne : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => bumpR R
  | 1, R => (0, 0) :: R
  | _, R => (0, 1) :: R

private theorem one_cons_pfx_encRight (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ p) +> encRight R) = encRight (pushOne p R) := by
  rcases p with _ | _ | _ | p'
  · exact one_cons_encRight R
  · rfl
  · rfl
  · omega

private def pushTwo (p : ℕ) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bumpR (pushOne p R)

private theorem two_ones_pfx_encRight (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ p) +>
      encRight R) = encRight (pushTwo p R) := by
  rw [one_cons_pfx_encRight p hp R, one_cons_encRight]
  rfl

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, default_head, default_tail, encLeft_nil, encRight_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
  try rfl))
local macro "step" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Turing.Tape.write,
    zero_cons_default, default_head, default_tail]))
local macro "execute" n:num : tactic => `(tactic| (
  iterate $n step
  finish))

-- ============================================================================
-- Canonical Stack Modes (`EL, AL0, AL1, AL2`)
-- ============================================================================

private def cfg_EL (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{E}} (encRight R)

private def cfg_AL0 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} (encRight R)

private def cfg_AL1 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} ((0 : Fin 2) >> encRight R)

private def cfg_AL2 (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{A}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight R)

private inductive StackMode
  | EL
  | AL0
  | AL1
  | AL2
  deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .EL, L, R => cfg_EL L R
  | .AL0, L, R => cfg_AL0 L R
  | .AL1, L, R => cfg_AL1 L R
  | .AL2, L, R => cfg_AL2 L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def pfxACfg (X : ListBlank (Fin 2)) (p : ℕ) (R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  X <{{A}} ((([0] : List (Fin 2)) ^ p) +> encRight R)

private theorem pfxACfg_in_stack (L : List (ℕ × ℕ)) (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) :
    IsInStackSystem (pfxACfg (encLeft L) p R) := by
  rcases p with _ | _ | _ | p'
  · exact ⟨.AL0, L, R, rfl⟩
  · exact ⟨.AL1, L, R, rfl⟩
  · exact ⟨.AL2, L, R, rfl⟩
  · omega

private def Halts (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone

private theorem halts_stepPlus {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : Halts
  c₂) :
    Halts c₁ := by
  rcases h₂ with ⟨cfg', hstep, hnone⟩
  exact ⟨cfg', stepPlus_trans h₁ hstep, hnone⟩

private def ReachesA (X : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  Halts cfg ∨ ∃ p R_out, p < 3 ∧ (cfg [target_tm]⊢⁺ pfxACfg X p R_out)

private theorem reachesA_stepPlus {X : ListBlank (Fin 2)} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesA X c₂) : ReachesA X c₁ := by
  rcases h₂ with hhalt | ⟨p, R_out, hp, hstep⟩
  · exact Or.inl (halts_stepPlus h₁ hhalt)
  · exact Or.inr ⟨p, R_out, hp, stepPlus_trans h₁ hstep⟩

private theorem reachesA_closes (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesA (encLeft L) cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨cfg', hstep, hnone⟩ | ⟨p, R_out, hp, hstep⟩
  · exact ⟨cfg', hstep, Or.inr hnone⟩
  · exact ⟨_, hstep, Or.inl (pfxACfg_in_stack L p hp R_out)⟩

-- ============================================================================
-- Shift Loops (`loop_ABD` and `loop_E`) and `reachesA_pop`
-- ============================================================================

private theorem step_ABD_one (U Z : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> U) {{A}}> ((1 : Fin 2) >> Z)) [target_tm]⊢⁺
    (((1 : Fin 2) >> (0 : Fin 2) >> U) {{A}}> Z) := by
  execute 3

private theorem loop_ABD (m : ℕ) : ∀ (U Y : ListBlank (Fin 2)),
    (((1 : Fin 2) >> U) {{A}}> ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> Y))) [target_tm]⊢⁺
    (((1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ m) +> U)) {{B}}> Y) := by
  induction m with
  | zero =>
    intro U Y
    simp only [pow_zero_list, listblank_append_nil]
    execute 1
  | succ m ih =>
    intro U Y
    have hpow1 : ((([1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> Y)) =
        (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> Y)) := rfl
    have hpow0 : ((([0] : List (Fin 2)) ^ (m + 1)) +> U) =
        ((([0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> U)) := by
      rw [list_pow_add [0] m 1, listblank_append_right_assoc]
      rfl
    rw [hpow1, hpow0]
    exact stepPlus_trans (step_ABD_one U _) (ih ((0 : Fin 2) >> U) Y)

private theorem step_B_zero_turn (U : ListBlank (Fin 2)) (R' : List (ℕ × ℕ)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> U) {{B}}> ((([0] : List (Fin 2)) ^ 1) +>
      encRight R')) [target_tm]⊢⁺
    pfxACfg ((1 : Fin 2) >> U) 0 (pushTwo 0 R') := by
  change (((1 : Fin 2) >> (1 : Fin 2) >> U) {{B}}> ((0 : Fin 2) >> encRight R')) [target_tm]⊢⁺
    (((1 : Fin 2) >> U) <{{A}} encRight (pushTwo 0 R'))
  rw [← two_ones_pfx_encRight 0 (by decide) R']
  execute 2

private theorem step_E_zero (U Z : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> U) <{{E}} Z) [target_tm]⊢⁺
    (U <{{E}} ((1 : Fin 2) >> Z)) := by
  execute 1

private theorem loop_E (m : ℕ) : ∀ (X Z : ListBlank (Fin 2)),
    ((((([0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> X))) <{{E}} Z) [target_tm]⊢⁺
    (X <{{A}} ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ m) +> Z))) := by
  induction m with
  | zero =>
    intro X Z
    simp only [pow_zero_list, listblank_append_nil]
    execute 1
  | succ m ih =>
    intro X Z
    have hpow0 : ((([0] : List (Fin 2)) ^ (m + 1)) +> ((1 : Fin 2) >> X)) =
        (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> X)) := rfl
    have hpow1 : ((([1] : List (Fin 2)) ^ (m + 1)) +> Z) =
        ((([1] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> Z)) := by
      rw [list_pow_add [1] m 1, listblank_append_right_assoc]
      rfl
    rw [hpow0, hpow1]
    exact stepPlus_trans (step_E_zero _ Z) (ih X ((1 : Fin 2) >> Z))

private theorem pop_block (c : ℕ) (X : ListBlank (Fin 2)) (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) :
    ReachesA X (pfxACfg ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (c + 1)) +>
      ((1 : Fin 2) >> X))) p R) := by
  rcases c with _ | c'
  · -- c = 0
    right
    refine ⟨0, bumpR (pushTwo p R), by decide, ?_⟩
    unfold pfxACfg
    have h1 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ p) +>
      encRight R) =
        encRight (bumpR (pushTwo p R)) := by
      rw [two_ones_pfx_encRight p hp R, one_cons_encRight]
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil]
    rw [← h1]
    execute 3
  · -- c = c' + 1
    have hstep1 : (pfxACfg ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (c' + 1 + 1)) +>
      ((1 : Fin 2) >> X))) p R) [target_tm]⊢⁺
        ((((([0] : List (Fin 2)) ^ c') +>
          ((1 : Fin 2) >> X))) <{{E}} ((0 : Fin 2) >> encRight (pushTwo p R))) := by
      unfold pfxACfg
      have hpow : ((([0] : List (Fin 2)) ^ (c' + 1 + 1)) +> ((1 : Fin 2) >> X)) =
          (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ c') +> ((1 : Fin 2) >> X)) := by
        rw [show c' + 1 + 1 = 2 + c' by omega, list_pow_add [0] 2 c', listblank_append_right_assoc]
        rfl
      rw [hpow, ← two_ones_pfx_encRight p hp R]
      execute 3
    have hstep2 := loop_E c' X ((0 : Fin 2) >> encRight (pushTwo p R))
    have hstep12 := stepPlus_trans hstep1 hstep2
    rcases c' with _ | d
    · -- c' = 0 -> p' = 2
      right
      refine ⟨2, pushTwo p R, by decide, ?_⟩
      exact hstep12
    · -- c' = d + 1 -> p' = 1, R_out = (d, 0) :: pushTwo p R
      right
      refine ⟨1, (d, 0) :: pushTwo p R, by decide, ?_⟩
      have henc : ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> encRight (pushTwo p R))) =
          encRight ((d, 0) :: pushTwo p R) := by
        rw [encRight_cons_simp d 0]
        rfl
      rw [henc] at hstep12
      exact hstep12

private theorem reachesA_pop (c : ℕ) (X : ListBlank (Fin 2)) {cfg : Cfg (Fin 2) (Fin 6)}
    (h : ReachesA ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (c + 1)) +> ((1 : Fin 2) >> X))) cfg) :
    ReachesA X cfg := by
  rcases h with hhalt | ⟨p, R_out, hp, hstep⟩
  · exact Or.inl hhalt
  · exact reachesA_stepPlus hstep (pop_block c X p hp R_out)

-- ============================================================================
-- Rightward Pass (`right_pass` by structural induction on `R`)
-- ============================================================================

private theorem right_pass (R : List (ℕ × ℕ)) :
    (∀ X : ListBlank (Fin 2), ReachesA X (((1 : Fin 2) >> X) {{B}}> encRight R)) ∧
    (∀ (k : ℕ) (X : ListBlank (Fin 2)),
      ReachesA X (((([0] : List (Fin 2)) ^ (k + 1)) +>
        ((1 : Fin 2) >> X)) {{D}}> ((0 : Fin 2) >> encRight R))) := by
  induction R with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro X
      right
      refine ⟨0, [(1, 0)], by decide, ?_⟩
      unfold pfxACfg
      simp only [pow_zero_list, listblank_append_nil, encRight_nil, encRight_succ 0 0 [],
        encRight_zero_sep0 [], zero_cons_default]
      execute 2
    · intro k X
      left
      refine
        ⟨⟨some F,
          ⟨0, (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (k + 1)) +> ((1 : Fin 2) >> X)), default⟩⟩,
            ?_, rfl⟩
      simp only [encRight_nil, zero_cons_default]
      execute 1
  | cons hd R' ih =>
    rcases hd with ⟨d, b⟩
    have ihB := ih.1
    have ihD := ih.2
    refine ⟨?_, ?_⟩
    · -- B_pass on (d, b) :: R'
      intro X
      rcases d with _ | m
      · -- d = 0
        rw [encRight_mod2 0 b R']
        rcases mod2_cases b with hb0 | hb1
        · -- b % 2 = 0 -> 1 step to D_pass (k = 0)
          rw [hb0, encRight_zero_sep0 R']
          have hstep : (((1 : Fin 2) >> X) {{B}}> ((1 : Fin 2) >> (0 : Fin 2) >> encRight R'))
            [target_tm]⊢⁺
              ((((([0] : List (Fin 2)) ^ 1) +>
                ((1 : Fin 2) >> X))) {{D}}> ((0 : Fin 2) >> encRight R')) := by
            execute 1
          exact reachesA_stepPlus hstep (ihD 0 X)
        · -- b % 2 = 1 -> Halts in 2 steps
          rw [hb1, encRight_zero_sep1 R']
          left
          refine
            ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> X, encRight R'⟩⟩, ?_, rfl⟩
          execute 2
      · -- d = m + 1
        have hstep1 : (((1 : Fin 2) >> X) {{B}}> encRight ((m + 1, b) :: R')) [target_tm]⊢⁺
            (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> X) {{A}}> ((([1] : List (Fin 2)) ^ m) +>
              ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 2)) +> encRight R')))) := by
          rw [encRight_succ m b R', encRight_cons_simp m b R', zero_pow_one_add]
          execute 2
        have hstep2 :=
          loop_ABD m ((0 : Fin 2) >> (1 : Fin 2) >> X) ((([0] : List (Fin 2)) ^ (b % 2)) +>
            encRight R')
        have hpow0 : ((([0] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> (1 : Fin 2) >> X)) =
            ((([0] : List (Fin 2)) ^ (m + 1)) +> ((1 : Fin 2) >> X)) := by
          rw [list_pow_add [0] m 1, listblank_append_right_assoc]
          rfl
        rw [hpow0] at hstep2
        have hstep12 := stepPlus_trans hstep1 hstep2
        rcases mod2_cases b with hb0 | hb1
        · -- b % 2 = 0 -> B_pass on R'
          rw [hb0, pow_zero_list, listblank_append_nil] at hstep12
          exact reachesA_pop m X (reachesA_stepPlus hstep12 (ihB _))
        · -- b % 2 = 1 -> 2 steps to pfxACfg 0 (pushTwo 0 R')
          rw [hb1] at hstep12
          have hstep3 :=
            step_B_zero_turn ((([0] : List (Fin 2)) ^ (m + 1)) +> ((1 : Fin 2) >> X)) R'
          exact reachesA_pop m X (Or.inr
            ⟨0, pushTwo 0 R', by decide, stepPlus_trans hstep12 hstep3⟩)
    · -- D_pass on (d, b) :: R'
      intro k X
      rcases d with _ | _ | m
      · -- d = 0 -> 4 steps + loop_E
        have hb : b % 2 < 3 := by have := mod2_cases b; omega
        have hstep1 : (((([0] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> X)) {{D}}> ((0 : Fin 2) >> encRight ((0, b) :: R'))) [target_tm]⊢⁺
            ((((([0] : List (Fin 2)) ^ (k + 2)) +>
              ((1 : Fin 2) >> X))) <{{E}} ((0 : Fin 2) >> encRight (pushOne (b % 2) R'))) := by
          rw [encRight_cons_simp 0 b R', zero_pow_one_add, ← one_cons_pfx_encRight (b % 2) hb R']
          simp only [pow_zero_list, listblank_append_nil]
          change (((([0] : List (Fin 2)) ^ (k + 1)) +>
            ((1 : Fin 2) >> X)) {{D}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List
              (Fin 2)) ^ (b % 2)) +> encRight R'))) [target_tm]⊢⁺
            (((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (k + 1)) +>
              ((1 : Fin 2) >> X))) <{{E}} ((0 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^
                (b % 2)) +> encRight R')))
          execute 4
        have hstep2 := loop_E (k + 2) X ((0 : Fin 2) >> encRight (pushOne (b % 2) R'))
        have hstep12 := stepPlus_trans hstep1 hstep2
        have henc : ((([1] : List (Fin 2)) ^ (k + 2)) +>
          ((0 : Fin 2) >> encRight (pushOne (b % 2) R'))) =
            encRight ((k + 1, 0) :: pushOne (b % 2) R') := by
          rw [encRight_cons_simp (k + 1) 0 (pushOne (b % 2) R')]
          rfl
        right
        refine ⟨1, (k + 1, 0) :: pushOne (b % 2) R', by decide, ?_⟩
        rw [henc] at hstep12
        exact hstep12
      · -- d = 1
        rw [encRight_succ 0 b R', encRight_mod2 0 b R']
        rcases mod2_cases b with hb0 | hb1
        · -- b % 2 = 0 -> 3 steps to D_pass (k + 3)
          rw [hb0, encRight_zero_sep0 R']
          have hstep : (((([0] : List (Fin 2)) ^ (k + 1)) +>
            ((1 : Fin 2) >> X)) {{D}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              encRight R')) [target_tm]⊢⁺
              ((((([0] : List (Fin 2)) ^ (k + 3 + 1)) +>
                ((1 : Fin 2) >> X))) {{D}}> ((0 : Fin 2) >> encRight R')) := by
            have hpow : ((([0] : List (Fin 2)) ^ (k + 3 + 1)) +> ((1 : Fin 2) >> X)) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (k + 1)) +>
                  ((1 : Fin 2) >> X)) := by
              rw [show k + 3 + 1 = 3 + (k + 1) by omega, list_pow_add [0] 3 (k + 1),
                listblank_append_right_assoc]
              rfl
            rw [hpow]
            execute 3
          exact reachesA_stepPlus hstep (ihD (k + 3) X)
        · -- b % 2 = 1 -> Halts in 4 steps
          rw [hb1, encRight_zero_sep1 R']
          left
          refine
            ⟨⟨some F,
              ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin
                2)) ^ (k + 1)) +> ((1 : Fin 2) >> X)), encRight R'⟩⟩, ?_, rfl⟩
          execute 4
      · -- d = m + 2
        have hstep1 : (((([0] : List (Fin 2)) ^ (k + 1)) +>
          ((1 : Fin 2) >> X)) {{D}}> ((0 : Fin 2) >> encRight ((m + 2, b) :: R'))) [target_tm]⊢⁺
            (((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (k + 4)) +>
              ((1 : Fin 2) >> X))) {{A}}> ((([1] : List (Fin 2)) ^ m) +>
                ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b % 2)) +> encRight R')))) := by
          rw [encRight_succ (m + 1) b R', encRight_succ m b R', encRight_cons_simp m b R',
            zero_pow_one_add]
          have hpow : ((([0] : List (Fin 2)) ^ (k + 4)) +> ((1 : Fin 2) >> X)) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (k + 1)) +>
                ((1 : Fin 2) >> X)) := by
            rw [show k + 4 = 3 + (k + 1) by omega, list_pow_add [0] 3 (k + 1),
              listblank_append_right_assoc]
            rfl
          rw [hpow]
          execute 4
        have hstep2 :=
          loop_ABD m ((([0] : List (Fin 2)) ^ (k + 4)) +>
            ((1 : Fin 2) >> X)) ((([0] : List (Fin 2)) ^ (b % 2)) +> encRight R')
        have hpow0 : ((([0] : List (Fin 2)) ^ m) +>
          ((([0] : List (Fin 2)) ^ (k + 4)) +> ((1 : Fin 2) >> X))) =
            ((([0] : List (Fin 2)) ^ (m + k + 3 + 1)) +> ((1 : Fin 2) >> X)) := by
          rw [show m + k + 3 + 1 = m + (k + 4) by omega, list_pow_add [0] m (k + 4),
            listblank_append_right_assoc]
        rw [hpow0] at hstep2
        have hstep12 := stepPlus_trans hstep1 hstep2
        rcases mod2_cases b with hb0 | hb1
        · -- b % 2 = 0
          rw [hb0, pow_zero_list, listblank_append_nil] at hstep12
          exact reachesA_pop (m + k + 3) X (reachesA_stepPlus hstep12 (ihB _))
        · -- b % 2 = 1
          rw [hb1] at hstep12
          have hstep3 :=
            step_B_zero_turn ((([0] : List (Fin 2)) ^ (m + k + 3 + 1)) +> ((1 : Fin 2) >> X)) R'
          exact reachesA_pop (m + k + 3) X (Or.inr
            ⟨0, pushTwo 0 R', by decide, stepPlus_trans hstep12 hstep3⟩)

private theorem b_pass_closes (L R : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)}
    (hstep : cfg [target_tm]⊢⁺ (((1 : Fin 2) >> encLeft L) {{B}}> encRight R)) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) :=
  reachesA_closes L (reachesA_stepPlus hstep ((right_pass R).1 (encLeft L)))

private theorem close_pfxA_zero_encLeft (L'' : List (ℕ × ℕ)) (p' : ℕ) (hp' : p' < 3) (R_out : List
  (ℕ × ℕ)) :
    ∃ cfg', ((pfxACfg ((0 : Fin 2) >> encLeft L'') p' R_out) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases p' with _ | _ | _ | p''
  · -- p' = 0
    refine b_pass_closes L'' R_out ?_
    unfold pfxACfg
    simp only [pow_zero_list, listblank_append_nil]
    execute 1
  · -- p' = 1
    refine ⟨cfg_AL0 L'' (pushTwo 0 R_out), ?_, Or.inl ⟨.AL0, L'', pushTwo 0 R_out, rfl⟩⟩
    unfold pfxACfg cfg_AL0
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil]
    rw [← two_ones_pfx_encRight 0 (by decide) R_out]
    execute 3
  · -- p' = 2
    refine ⟨cfg_AL0 L'' (pushTwo 1 R_out), ?_, Or.inl ⟨.AL0, L'', pushTwo 1 R_out, rfl⟩⟩
    unfold pfxACfg cfg_AL0
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil]
    rw [← two_ones_pfx_encRight 1 (by decide) R_out]
    execute 3
  · omega

-- ============================================================================
-- Top-Level Closure of `StackMode` (`EL, AL0, AL1, AL2`)
-- ============================================================================

private theorem mode_EL_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · -- L = []
    refine ⟨cfg_EL [] (bumpR R), ?_, Or.inl ⟨.EL, [], bumpR R, rfl⟩⟩
    unfold cfg_EL
    rw [encLeft_nil, ← one_cons_encRight R]
    execute 1
  · -- L = (0, b) :: L'
    refine ⟨cfg_AL0 L' (pushTwo 0 R), ?_, Or.inl ⟨.AL0, L', pushTwo 0 R, rfl⟩⟩
    unfold cfg_EL cfg_AL0
    rw [encLeft_zero b L', ← two_ones_pfx_encRight 0 (by decide) R]
    execute 4
  · -- L = (a + 1, b) :: L'
    refine ⟨cfg_AL1 ((a, b) :: L') R, ?_, Or.inl ⟨.AL1, (a, b) :: L', R, rfl⟩⟩
    unfold cfg_EL cfg_AL1
    rw [encLeft_succ a b L']
    execute 1

private theorem close_one_zero_plus (c : ℕ) (L' : List (ℕ × ℕ)) (p : ℕ) (hp : p < 3) (R : List (ℕ ×
  ℕ)) :
    ∃ cfg',
      ((pfxACfg ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (c + 1)) +>
        encLeft L')) p R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L' with _ | ⟨⟨_ | a₂, b₂⟩, L''⟩
  · -- L' = [] -> 4 steps to EL
    refine ⟨cfg_EL [] ((0, 0) :: pushTwo p R), ?_, Or.inl ⟨.EL, [], (0, 0) :: pushTwo p R, rfl⟩⟩
    unfold pfxACfg cfg_EL
    rw [encLeft_nil, zero_pow_default (c + 1), encRight_zero_sep0 (pushTwo p R),
      ← two_ones_pfx_encRight p hp R]
    execute 4
  · -- L' = (0, b₂) :: L''
    have hL' : encLeft ((0,
      b₂) :: L'') = (1 : Fin 2) >> ((0 : Fin 2) >> encLeft L'') := encLeft_zero b₂ L''
    rw [hL']
    rcases pop_block c ((0 : Fin 2) >> encLeft L'') p hp R with hhalt | ⟨p', R_out, hp', hstep⟩
    · rcases hhalt with ⟨cfg', hs, hn⟩; exact ⟨cfg', hs, Or.inr hn⟩
    · obtain ⟨cfg', hs2, hout⟩ := close_pfxA_zero_encLeft L'' p' hp' R_out
      exact ⟨cfg', stepPlus_trans hstep hs2, hout⟩
  · -- L' = (a₂ + 1, b₂) :: L''
    have hL' : encLeft ((a₂ + 1, b₂) :: L'') = (1 : Fin 2) >> encLeft ((a₂,
      b₂) :: L'') := encLeft_succ a₂ b₂ L''
    rw [hL']
    exact reachesA_closes ((a₂, b₂) :: L'') (pop_block c (encLeft ((a₂, b₂) :: L'')) p hp R)

private theorem mode_AL_closed (p : ℕ) (hp : p < 3) (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((pfxACfg (encLeft L) p R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a', b⟩, L'⟩
  · -- L = []
    rcases p with _ | _ | _ | p'
    · refine b_pass_closes [] R ?_
      unfold pfxACfg
      simp only [pow_zero_list, listblank_append_nil, encLeft_nil]
      execute 1
    · refine ⟨cfg_AL0 [] (pushTwo 0 R), ?_, Or.inl ⟨.AL0, [], pushTwo 0 R, rfl⟩⟩
      unfold pfxACfg cfg_AL0
      simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil, encLeft_nil]
      rw [← two_ones_pfx_encRight 0 (by decide) R]
      execute 3
    · refine ⟨cfg_AL0 [] (pushTwo 1 R), ?_, Or.inl ⟨.AL0, [], pushTwo 1 R, rfl⟩⟩
      unfold pfxACfg cfg_AL0
      simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
        listblank_append_cons, listblank_append_nil, encLeft_nil]
      rw [← two_ones_pfx_encRight 1 (by decide) R]
      execute 3
    · omega
  · -- L = (0, b) :: L'
    have hL : encLeft ((0,
      b) :: L') = (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 1) +> encLeft L') := encLeft_zero b L'
    rw [hL]
    exact close_one_zero_plus 0 L' p hp R
  · -- L = (1, b) :: L'
    have hL : encLeft ((1, b) :: L') = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L' := by
      rw [encLeft_succ 0 b L', encLeft_zero b L']
    rw [hL]
    rcases p with _ | _ | _ | p'
    · -- p = 0
      rcases R with _ | ⟨⟨d, b_r⟩, R'⟩
      · -- R = [] -> 4 steps to B_pass on [] with X = 1 >> 0 >> 0 >> encLeft L'
        have hstep1 : (pfxACfg ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L') 0 [])
          [target_tm]⊢⁺
            (((1 : Fin 2) >> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +>
              encLeft L'))) {{B}}> encRight []) := by
          unfold pfxACfg
          simp only [pow_zero_list, pow_succ_list, cons_append_list, nil_append_list,
            listblank_append_nil, listblank_append_cons, encRight_nil]
          execute 4
        rcases reachesA_stepPlus hstep1 ((right_pass []).1 _) with ⟨cfg', hs, hn⟩ |
          ⟨p', R_out, hp', hstep2⟩
        · exact ⟨cfg', hs, Or.inr hn⟩
        · obtain ⟨cfg', hs3, hout⟩ := close_one_zero_plus 1 L' p' hp' R_out
          exact ⟨cfg', stepPlus_trans hstep2 hs3, hout⟩
      · -- R = (d, b_r) :: R'
        have hstep1 : (pfxACfg ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L') 0 ((d,
          b_r) :: R')) [target_tm]⊢⁺
            (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L') {{A}}> ((([1] : List (Fin
              2)) ^ (d + 1)) +>
                ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (b_r % 2)) +> encRight R')))) := by
          unfold pfxACfg
          simp only [pow_zero_list, listblank_append_nil, encRight_cons, Nat.one_mul]
          rw [zero_pow_one_add]
          execute 3
        have hstep2 :=
          loop_ABD (d + 1) ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L') ((([0] : List (Fin 2)) ^ (b_r
            % 2)) +> encRight R')
        have hpow0 : ((([0] : List (Fin 2)) ^ (d + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> encLeft L')) =
            ((([0] : List (Fin 2)) ^ (d + 2 + 1)) +> encLeft L') := by
          rw [show d + 2 + 1 = (d + 1) + 2 by omega, list_pow_add [0] (d + 1) 2,
            listblank_append_right_assoc]
          rfl
        rw [hpow0] at hstep2
        have hstep12 := stepPlus_trans hstep1 hstep2
        rcases mod2_cases b_r with hb0 | hb1
        · -- b_r % 2 = 0
          rw [hb0, pow_zero_list, listblank_append_nil] at hstep12
          rcases reachesA_stepPlus hstep12 ((right_pass R').1 _) with ⟨cfg', hs, hn⟩ |
            ⟨p', R_out, hp', hstep3⟩
          · exact ⟨cfg', hs, Or.inr hn⟩
          · obtain ⟨cfg', hs4, hout⟩ := close_one_zero_plus (d + 2) L' p' hp' R_out
            exact ⟨cfg', stepPlus_trans hstep3 hs4, hout⟩
        · -- b_r % 2 = 1
          rw [hb1] at hstep12
          have hstep3 := step_B_zero_turn ((([0] : List (Fin 2)) ^ (d + 2 + 1)) +> encLeft L') R'
          obtain ⟨cfg', hs4, hout⟩ := close_one_zero_plus (d + 2) L' 0 (by decide) (pushTwo 0 R')
          exact ⟨cfg', stepPlus_trans (stepPlus_trans hstep12 hstep3) hs4, hout⟩
    · -- p = 1 -> 4 steps to B_pass on R with X = 1 >> 0 >> 0 >> encLeft L'
      have hstep1 : (pfxACfg ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L') 1 R)
        [target_tm]⊢⁺
          (((1 : Fin 2) >> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +>
            encLeft L'))) {{B}}> encRight R) := by
        unfold pfxACfg
        simp only [pow_zero_list, pow_succ_list, cons_append_list, nil_append_list,
          listblank_append_nil, listblank_append_cons]
        execute 4
      rcases reachesA_stepPlus hstep1 ((right_pass R).1 _) with ⟨cfg', hs, hn⟩ |
        ⟨p', R_out, hp', hstep2⟩
      · exact ⟨cfg', hs, Or.inr hn⟩
      · obtain ⟨cfg', hs3, hout⟩ := close_one_zero_plus 1 L' p' hp' R_out
        exact ⟨cfg', stepPlus_trans hstep2 hs3, hout⟩
    · -- p = 2 -> 6 steps to pfxACfg (1 >> [0]^2 +> encLeft L') 0 (pushTwo 0 R)
      have hstep1 : (pfxACfg ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L') 2 R)
        [target_tm]⊢⁺
          pfxACfg ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft L')) 0 (pushTwo 0 R) := by
        unfold pfxACfg
        simp only [pow_zero_list, pow_succ_list, cons_append_list, nil_append_list,
          listblank_append_nil, listblank_append_cons]
        rw [← two_ones_pfx_encRight 0 (by decide) R]
        execute 6
      obtain ⟨cfg', hs2, hout⟩ := close_one_zero_plus 1 L' 0 (by decide) (pushTwo 0 R)
      exact ⟨cfg', stepPlus_trans hstep1 hs2, hout⟩
    · omega
  · -- L = (a' + 2, b) :: L'
    rcases a' with _ | a''
    · -- a' = 0 (L = (2, b) :: L')
      have hstep1 : (pfxACfg (encLeft ((2, b) :: L')) p R) [target_tm]⊢⁺
          (((1 : Fin 2) >> ((0 : Fin 2) >> encLeft L')) {{B}}> encRight (pushTwo p R)) := by
        unfold pfxACfg
        rw [encLeft_succ 1 b L', encLeft_succ 0 b L', encLeft_zero b L',
          ← two_ones_pfx_encRight p hp R]
        execute 1
      rcases reachesA_stepPlus hstep1 ((right_pass (pushTwo p R)).1 ((0 : Fin 2) >> encLeft L'))
        with ⟨cfg', hs, hn⟩ | ⟨p', R_out, hp', hstep2⟩
      · exact ⟨cfg', hs, Or.inr hn⟩
      · obtain ⟨cfg', hs3, hout⟩ := close_pfxA_zero_encLeft L' p' hp' R_out
        exact ⟨cfg', stepPlus_trans hstep2 hs3, hout⟩
    · -- a' = a'' + 1 (L = (a'' + 3, b) :: L')
      refine b_pass_closes ((a'', b) :: L') (pushTwo p R) ?_
      unfold pfxACfg
      rw [encLeft_succ (a'' + 2) b L', encLeft_succ (a'' + 1) b L', encLeft_succ a'' b L',
        ← two_ones_pfx_encRight p hp R]
      execute 1

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | EL => exact mode_EL_closed L R
  | AL0 => exact mode_AL_closed 0 (by decide) L R
  | AL1 => exact mode_AL_closed 1 (by decide) L R
  | AL2 => exact mode_AL_closed 2 (by decide) L R

-- ============================================================================
-- Audit Obligations for `HasStackReduction`
-- ============================================================================

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.AL0, [(0, 0), (0, 0)], [(1, 0)], ?_, by decide, ⟨(1, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_AL0
  rw [encLeft_zero 0 [(0, 0)], encLeft_zero 0 [], encLeft_nil, zero_cons_default,
    encRight_succ 0 0 [], encRight_zero_sep0 [], encRight_nil, zero_cons_default]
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
  refine Or.inl ⟨.EL, .AL0, (0, 0), id, pushTwo 0, ?_, ?_⟩
  · intro s; rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> simp [pushTwo, pushOne, bumpR]
  · intro z L R
    dsimp only [evalStackCfg, id]
    unfold cfg_EL cfg_AL0
    rw [encLeft_zero 0 (z :: L), ← two_ones_pfx_encRight 0 (by decide) R]
    execute 4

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
  refine
    ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro R h
  rcases R with _ | ⟨⟨_ | d, b⟩, R'⟩
  · have h1 := congrArg (fun s => s.head) h
    simp at h1
  · rw [encRight_mod2] at h
    rcases mod2_cases b with hb0 | hb1
    · rw [hb0, encRight_zero_sep0] at h
      have h1 := congrArg (fun s => s.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
    · rw [hb1, encRight_zero_sep1] at h
      have h1 := congrArg (fun s => s.tail.tail.tail.head) h
      simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
      rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
      · have h2 := congrArg (fun s => s.tail.tail.tail.tail.head) h
        simp at h2
      · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ, encRight_cons_simp] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp at h1

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | EL => exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL0 => exact ⟨A, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL1 => exact ⟨A, .id [], .id [0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | AL2 => exact ⟨A, .id [], .id [0, 0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL maxSepL strideR offsetR sepR maxSepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧ 1 ≤ maxSepL ∧ maxSepL ≤ 4 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧ 1 ≤ maxSepR ∧ maxSepR ≤ 4 ∧
      (∀ a b L, encLeft ((a, b) :: L) =
        (encLeft L <+ (([(0 : Fin 2)] : List (Fin 2)) ^ (sepL + b % maxSepL))) <+
          (([(1 : Fin 2)] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d b R, encRight ((d, b) :: R) =
        (([(1 : Fin 2)] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([(0 : Fin 2)] : List (Fin 2)) ^ (sepR + b % maxSepR)) +> encRight R)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.EL, .AL0, .AL1, .AL2], by decide, fun m => by cases m <;> decide⟩

-- ============================================================================
-- Multi-Step Contractions, Return-Mode Non-Halting Closures & ValidStack4
-- ============================================================================

private def push10_4 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | m + 1, R => (1, 0) :: push10_4 m R

private def push20_4 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (2, 0) :: push20_4 k L

private def iterPushTwo0_4 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => iterPushTwo0_4 k (pushTwo 0 (pushTwo 0 R))

private theorem step_EL_empty (R : List (ℕ × ℕ)) :
    (cfg_EL [] R) [target_tm]⊢⁺ cfg_EL [] (bumpR R) := by
  unfold cfg_EL
  rw [encLeft_nil, ← one_cons_encRight R]
  execute 1

private theorem step_EL_zero (b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_EL ((0, b) :: L) R) [target_tm]⊢⁺ cfg_AL0 L (pushTwo 0 R) := by
  unfold cfg_EL cfg_AL0
  rw [encLeft_zero b L, ← two_ones_pfx_encRight 0 (by decide) R]
  execute 4

private theorem step_EL_succ (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_EL ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_AL1 ((a, b) :: L) R := by
  unfold cfg_EL cfg_AL1
  rw [encLeft_succ a b L]
  execute 1

private theorem step_AL0_zero_succ (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL0 ((0, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺
    cfg_AL0 ((a, b₂) :: L) (bumpR (pushTwo 0 R)) := by
  unfold cfg_AL0
  rw [encLeft_zero b ((a + 1, b₂) :: L), encLeft_succ a b₂ L]
  have h1 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encRight R =
      encRight (bumpR (pushTwo 0 R)) := by
    have h2 := two_ones_pfx_encRight 0 (by decide) R
    simp only [pow_zero_list, listblank_append_nil] at h2
    rw [h2, one_cons_encRight]
  rw [← h1]
  execute 3

private theorem step_AL2_one_succ (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL2 ((1, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺
    cfg_AL2 ((a, b₂) :: L) (pushTwo 0 (pushTwo 0 R)) := by
  have hstep1 : (cfg_AL2 ((1, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺
      pfxACfg ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((a + 1,
        b₂) :: L))) 0 (pushTwo 0 R) := by
    unfold cfg_AL2 pfxACfg
    rw [encLeft_succ 0 b ((a + 1, b₂) :: L), encLeft_zero b ((a + 1, b₂) :: L)]
    simp only [pow_zero_list, pow_succ_list, cons_append_list, nil_append_list,
      listblank_append_nil, listblank_append_cons]
    rw [← two_ones_pfx_encRight 0 (by decide) R]
    execute 6
  have hstep2 : (pfxACfg ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 2) +> encLeft ((a + 1,
    b₂) :: L))) 0 (pushTwo 0 R)) [target_tm]⊢⁺
      cfg_AL2 ((a, b₂) :: L) (pushTwo 0 (pushTwo 0 R)) := by
    unfold pfxACfg cfg_AL2
    rw [encLeft_succ a b₂ L]
    simp only [pow_zero_list, pow_succ_list, cons_append_list, nil_append_list,
      listblank_append_nil, listblank_append_cons]
    rw [← two_ones_pfx_encRight 0 (by decide) (pushTwo 0 R)]
    execute 4
  exact stepPlus_trans hstep1 hstep2

private theorem drain_AL2_twos (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_AL2 ((1, 0) :: push20_4 (k + 1) L) R) [target_tm]⊢⁺
    cfg_AL2 ((1, 0) :: L) (iterPushTwo0_4 (k + 1) R) := by
  induction k with
  | zero =>
    intro L R
    simp only [push20_4, iterPushTwo0_4]
    exact step_AL2_one_succ 0 1 0 L R
  | succ k ih =>
    intro L R
    simp only [push20_4, iterPushTwo0_4]
    exact stepPlus_trans (step_AL2_one_succ 0 1 0 (push20_4 (k + 1) L) R)
      (ih L (pushTwo 0 (pushTwo 0 R)))

private theorem step_D_one_s0 (k : ℕ) (X : ListBlank (Fin 2)) (R' : List (ℕ × ℕ)) :
    ((((([0] : List (Fin 2)) ^ (k + 1)) +> ((1 : Fin 2) >> X))) {{D}}> ((0 : Fin 2) >> encRight ((1,
      0) :: R'))) [target_tm]⊢⁺
    ((((([0] : List (Fin 2)) ^ (k + 3 + 1)) +>
      ((1 : Fin 2) >> X))) {{D}}> ((0 : Fin 2) >> encRight R')) := by
  rw [encRight_succ 0 0 R', encRight_zero_sep0 R']
  have hpow : ((([0] : List (Fin 2)) ^ (k + 3 + 1)) +> ((1 : Fin 2) >> X)) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (k + 1)) +>
        ((1 : Fin 2) >> X)) := by
    rw [show k + 3 + 1 = 3 + (k + 1) by omega, list_pow_add [0] 3 (k + 1),
      listblank_append_right_assoc]
    rfl
  rw [hpow]
  execute 3

private theorem drain_D_ones (m : ℕ) : ∀ (k : ℕ) (X : ListBlank (Fin 2)) (R : List (ℕ × ℕ)),
    ((((([0] : List (Fin 2)) ^ (k + 1)) +>
      ((1 : Fin 2) >> X))) {{D}}> ((0 : Fin 2) >> encRight (push10_4 (m + 1) R))) [target_tm]⊢⁺
    ((((([0] : List (Fin 2)) ^ (k + 3 * (m + 1) + 1)) +>
      ((1 : Fin 2) >> X))) {{D}}> ((0 : Fin 2) >> encRight R)) := by
  induction m with
  | zero =>
    intro k X R
    simp only [push10_4]
    exact step_D_one_s0 k X R
  | succ m ih =>
    intro k X R
    simp only [push10_4]
    have h1 := step_D_one_s0 k X (push10_4 (m + 1) R)
    have h2 := ih (k + 3) X R
    have heq : (k + 3) + 3 * (m + 1) + 1 = k + 3 * (m + 1 + 1) + 1 := by omega
    rw [heq] at h2
    exact stepPlus_trans h1 h2

private theorem mode_EL_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_EL L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · exact ⟨cfg_EL [] (bumpR R), step_EL_empty R, ⟨.EL, [], bumpR R, rfl⟩⟩
  · exact ⟨cfg_AL0 L' (pushTwo 0 R), step_EL_zero b L' R, ⟨.AL0, L', pushTwo 0 R, rfl⟩⟩
  · exact ⟨cfg_AL1 ((a, b) :: L') R, step_EL_succ a b L' R, ⟨.AL1, (a, b) :: L', R, rfl⟩⟩

private theorem mode_AL1_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_AL0 [] (pushTwo 0 R), ?_, ⟨.AL0, [], pushTwo 0 R, rfl⟩⟩
  unfold cfg_AL1 cfg_AL0
  rw [encLeft_nil]
  have h1 := two_ones_pfx_encRight 0 (by decide) R
  simp only [pow_zero_list, listblank_append_nil] at h1
  rw [← h1]
  execute 3

private theorem mode_AL2_nil_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL2 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_AL0 [] (pushTwo 1 R), ?_, ⟨.AL0, [], pushTwo 1 R, rfl⟩⟩
  unfold cfg_AL2 cfg_AL0
  rw [encLeft_nil]
  have h1 := two_ones_pfx_encRight 1 (by decide) R
  simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
    listblank_append_cons, listblank_append_nil] at h1
  rw [← h1]
  execute 3

private theorem mode_AL_zero_nil_nonhalting (b : ℕ) (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((pfxACfg (encLeft [(0, b)]) p R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  refine ⟨cfg_EL [] ((0, 0) :: pushTwo p R), ?_, ⟨.EL, [], (0, 0) :: pushTwo p R, rfl⟩⟩
  unfold pfxACfg cfg_EL
  rw [encLeft_zero b [], encLeft_nil, encRight_zero_sep0 (pushTwo p R),
    ← two_ones_pfx_encRight p hp R]
  execute 4

private def AllSep1_4 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 < 1

private def AllSep2_4 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 2

private def normL4 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 1))

private def normR4 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 2))

private theorem encLeft_normL4 (L : List (ℕ × ℕ)) : encLeft (normL4 L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, b % 1) :: normL4 L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_mod, ih]

private theorem encRight_normR4 (R : List (ℕ × ℕ)) : encRight (normR4 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 2) :: normR4 R') = encRight ((d, b) :: R')
    simp only [encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_norm4 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normL4 L) (normR4 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_EL, cfg_AL0, cfg_AL1, cfg_AL2,
    encLeft_normL4, encRight_normR4]

private theorem allSep1_normL4 (L : List (ℕ × ℕ)) : AllSep1_4 (normL4 L) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep2_normR4 (R : List (ℕ × ℕ)) : AllSep2_4 (normR4 R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private theorem allSep2_bumpR {R : List (ℕ × ℕ)} (h : AllSep2_4 R) :
    AllSep2_4 (bumpR R) := by
  rcases R with _ | ⟨⟨d, b⟩, R'⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · decide
    · cases hp'
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h (d, b) (List.Mem.head _)
    · exact h p (List.Mem.tail _ hp')

private def ValidStack4 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ AllSep1_4 L ∧ AllSep2_4 R

private theorem validStack4_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack4 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack4 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack4 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normL4 L, normR4 R, (evalStackCfg_norm4 m L R).symm,
    allSep1_normL4 L, allSep2_normR4 R⟩

private theorem init_reaches_validStack4 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack4 cfg₀ := by
  obtain ⟨m_g, L_g, R_g, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m_g L_g R_g, hstep,
    isInStackSystem_to_validStack4 (evalStackCfg m_g L_g R_g) ⟨m_g, L_g, R_g, rfl⟩⟩

private theorem validStack4_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack4 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack4 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hmem | hhalt⟩ := stack_system_closed cfg (validStack4_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack4 cfg' hmem)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

-- ============================================================================
-- Wave 4 Section 7B: Boundary Non-Halting Closures & Halting Preimages (this machine)
-- ============================================================================

/-- Empty-stack turnaround in `AL0`: `cfg_AL0 [] []` steps in 3 TM steps to
 `cfg_AL0 [] [(1, 0)]`. -/
private theorem step_AL0_nil_nil :
    (cfg_AL0 [] []) [target_tm]⊢⁺ cfg_AL0 [] [(1, 0)] := by
  unfold cfg_AL0
  rw [encLeft_nil, encRight_succ 0 0 [], encRight_zero_sep0 [], encRight_nil, zero_cons_default]
  execute 3

private theorem mode_AL0_nil_nil_nonhalting :
    ∃ cfg', ((cfg_AL0 [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack4 cfg' :=
  ⟨cfg_AL0 [] [(1, 0)], step_AL0_nil_nil,
    isInStackSystem_to_validStack4 _ ⟨.AL0, [], [(1, 0)], rfl⟩⟩

/-- Left-stack `(0, b) :: (a + 1, b₂) :: L` pop in `AL1` (`p = 1`). -/
private theorem step_AL1_zero_succ (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL1 ((0, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺
    cfg_AL0 ((a, b₂) :: L) (bumpR (pushTwo 1 R)) := by
  unfold cfg_AL1 cfg_AL0
  rw [encLeft_zero b ((a + 1, b₂) :: L), encLeft_succ a b₂ L]
  have h1 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((0 : Fin 2) >> encRight R) =
      encRight (bumpR (pushTwo 1 R)) := by
    have h2 := two_ones_pfx_encRight 1 (by decide) R
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] at h2
    rw [h2, one_cons_encRight]
  rw [← h1]
  execute 3

/-- Left-stack `(0, b) :: (a + 1, b₂) :: L` pop in `AL2` (`p = 2`). -/
private theorem step_AL2_zero_succ (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_AL2 ((0, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺
    cfg_AL0 ((a, b₂) :: L) (bumpR (pushTwo 2 R)) := by
  unfold cfg_AL2 cfg_AL0
  rw [encLeft_zero b ((a + 1, b₂) :: L), encLeft_succ a b₂ L]
  have h1 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((0 : Fin 2) >> (0 : Fin 2) >> encRight R)
    =
      encRight (bumpR (pushTwo 2 R)) := by
    have h2 := two_ones_pfx_encRight 2 (by decide) R
    simp only [pow_succ_list, pow_zero_list, cons_append_list, nil_append_list,
      listblank_append_cons, listblank_append_nil] at h2
    rw [h2, one_cons_encRight]
  rw [← h1]
  execute 3

/-- Non-halting right-stack `(0, 0) :: (0, 0) :: R` bounce in `AL0` on empty `L`:
 steps in 9 TM steps to `cfg_AL1 [] ((1, 0) :: bumpR R)`. -/
private theorem step_AL0_nil_double_00 (R : List (ℕ × ℕ)) :
    (cfg_AL0 [] ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺
    cfg_AL1 [] ((1, 0) :: bumpR R) := by
  unfold cfg_AL0 cfg_AL1
  rw [encLeft_nil, encRight_zero_sep0 ((0, 0) :: R), encRight_zero_sep0 R,
    encRight_succ 0 0 (bumpR R), encRight_zero_sep0 (bumpR R), ← one_cons_encRight R]
  execute 9

private theorem mode_AL0_nil_double_00_nonhalting (R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_AL0 [] ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg') ∧ ValidStack4 cfg' :=
  ⟨cfg_AL1 [] ((1, 0) :: bumpR R), step_AL0_nil_double_00 R,
    isInStackSystem_to_validStack4 _ ⟨.AL1, [], (1, 0) :: bumpR R, rfl⟩⟩

/-- Direct halting gate 1 (`D` on empty right stack after `B` consumes `(0, 0)`):
 `cfg_AL0 [] [(0, 0)]` satisfies `ValidStack4` and halts in 3 TM steps. -/
private theorem counterexample_validStack4_AL0_nil_00_halts :
    ValidStack4 (cfg_AL0 [] [(0, 0)]) ∧
    ∃ cfg', ((cfg_AL0 [] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack4 _ ⟨.AL0, [], [(0, 0)], rfl⟩, ?_⟩
  refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, default⟩⟩, ?_, rfl⟩
  unfold cfg_AL0
  rw [encLeft_nil, encRight_zero_sep0 [], encRight_nil, zero_cons_default]
  execute 3

/-- Direct halting gate 2 (`B` on `(0, 1) :: R`):
 `cfg_AL0 [] ((0, 1) :: R)` satisfies `ValidStack4` and halts in 3 TM steps. -/
private theorem counterexample_validStack4_AL0_nil_01_halts (R : List (ℕ × ℕ)) :
    ValidStack4 (cfg_AL0 [] ((0, 1) :: R)) ∧
    ∃ cfg', ((cfg_AL0 [] ((0, 1) :: R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack4 _ ⟨.AL0, [], (0, 1) :: R, rfl⟩, ?_⟩
  refine ⟨⟨some F, ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_AL0
  rw [encLeft_nil, encRight_zero_sep1 R]
  execute 3

/-- Direct halting gate 3 (`D` on `(1, 1) :: R` after `B` consumes `(0, 0)`):
 `cfg_AL0 [] ((0, 0) :: (1, 1) :: R)` satisfies `ValidStack4` and halts in 6 TM steps. -/
private theorem counterexample_validStack4_AL0_nil_00_11_halts (R : List (ℕ × ℕ)) :
    ValidStack4 (cfg_AL0 [] ((0, 0) :: (1, 1) :: R)) ∧
    ∃ cfg', ((cfg_AL0 [] ((0, 0) :: (1, 1) :: R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack4 _ ⟨.AL0, [], (0, 0) :: (1, 1) :: R, rfl⟩, ?_⟩
  refine
    ⟨⟨some F,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        default, encRight R⟩⟩, ?_, rfl⟩
  unfold cfg_AL0
  rw [encLeft_nil, encRight_zero_sep0 ((1, 1) :: R), encRight_succ 0 1 R, encRight_zero_sep1 R]
  execute 6

/-- Preimage halting theorem in `AL1` with separator-0-only stacks:
 `cfg_AL1 ((1, 0) :: L) [(0, 0)]` satisfies `ValidStack4` and halts in 6 TM steps. -/
private theorem counterexample_validStack4_AL1_one_00_halts (L : List (ℕ × ℕ)) :
    ValidStack4 (cfg_AL1 ((1, 0) :: L) [(0, 0)]) ∧
    ∃ cfg', ((cfg_AL1 ((1, 0) :: L) [(0, 0)]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack4 _ ⟨.AL1, (1, 0) :: L, [(0, 0)], rfl⟩, ?_⟩
  refine
    ⟨⟨some F,
      ⟨0, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
        encLeft L, default⟩⟩, ?_, rfl⟩
  unfold cfg_AL1
  rw [encLeft_succ 0 0 L, encLeft_zero 0 L, encRight_zero_sep0 [], encRight_nil, zero_cons_default]
  execute 6

/-- Multi-mode halting preimage starting in the 100%-halt-free mode `EL` with only
 separator-0 blocks on both stacks: `cfg_EL ((2, 0) :: L) [(0, 0)]` steps via
 `step_EL_succ` to `cfg_AL1 ((1, 0) :: L) [(0, 0)]` and halts in 7 TM steps. -/
private theorem counterexample_validStack4_EL_two_00_halts (L : List (ℕ × ℕ)) :
    ValidStack4 (cfg_EL ((2, 0) :: L) [(0, 0)]) ∧
    ∃ cfg', ((cfg_EL ((2, 0) :: L) [(0, 0)]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨isInStackSystem_to_validStack4 _ ⟨.EL, (2, 0) :: L, [(0, 0)], rfl⟩, ?_⟩
  have h1 := step_EL_succ 1 0 L [(0, 0)]
  obtain ⟨_, cfg', h2, hnone⟩ := counterexample_validStack4_AL1_one_00_halts L
  exact ⟨cfg', stepPlus_trans h1 h2, hnone⟩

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

end BusyBeaver.M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB
