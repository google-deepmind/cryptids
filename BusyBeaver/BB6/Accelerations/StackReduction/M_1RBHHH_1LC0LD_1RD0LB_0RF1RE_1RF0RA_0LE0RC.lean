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
# Busy Beaver Holdout `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`

Formal `HasStackReduction` proof for `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`,
a 5-mode (`LC`, `ZB`, `ZD`, `RB`, `RD`) asymmetric `(2, 1)`-separator pair-stack
(`dSym = 1, sSym = 0`) discharged via the shared `BusyBeaver.RunWin` run-window engine.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

open BusyBeaver.RunWin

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
    (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
    (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl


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

private theorem encLeft_two_sep0 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      0) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := rfl

private theorem encLeft_two_sep1 (L : List (ℕ × ℕ)) :
    encLeft ((2,
      1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft
        L := rfl

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

@[simp] private theorem encLeft_cons_head (a b : ℕ) (L : List (ℕ × ℕ)) :
    (encLeft ((a, b) :: L)).head = 1 := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm a 1]; simp

private theorem encLeft_cons_head_tail (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = (1 : Fin 2) >> (encLeft ((a, b) :: L)).tail := by
  rcases a with _ | a'
  · rw [encLeft_mod2 0 b L]
    rcases mod2_cases b with hb | hb
    · rw [hb, encLeft_zero_sep0, Turing.ListBlank.tail_cons]
    · rw [hb, encLeft_zero_sep1, Turing.ListBlank.tail_cons]
  · rw [encLeft_succ a' b L, Turing.ListBlank.tail_cons]

private theorem encRight_mod1 (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d, b) :: R) = encRight ((d, 0) :: R) := by
  simp only [encRight_cons, Nat.mod_one]

private theorem encRight_zero (R : List (ℕ × ℕ)) :
    encRight ((0, 0) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_one (R : List (ℕ × ℕ)) :
    encRight ((1, 0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_two (R : List (ℕ × ℕ)) :
    encRight ((2,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRight R := rfl

private theorem encRight_three (R : List (ℕ × ℕ)) :
    encRight ((3,
      0) :: R) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encRight R := rfl

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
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

private def normL : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a, b) :: L => (a, b % 2) :: normL L

private theorem encLeft_normL (L : List (ℕ × ℕ)) : encLeft (normL L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    simp only [normL, encLeft_cons, Nat.mod_mod, ih]

private theorem normL_snd_lt_two (L : List (ℕ × ℕ)) : ∀ p ∈ normL L, p.2 < 2 := by
  induction L with
  | nil => intro p hp; cases hp
  | cons p L' ih =>
    intro q hq
    rcases p with ⟨a, b⟩
    simp only [normL, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact Nat.mod_lt b (by decide)
    · exact ih q hq'

private theorem bumpHead_snd_lt_two {L : List (ℕ × ℕ)} (h : ∀ p ∈ L, p.2 < 2) :
    ∀ p ∈ bumpHead L, p.2 < 2 := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · intro p hp
    simp only [bumpHead, List.mem_singleton] at hp
    subst hp; decide
  · intro p hp
    simp only [bumpHead, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact h (a, b) List.mem_cons_self
    · exact h p (List.mem_cons_of_mem _ hp')

-- ============================================================================
-- 5 Stack Modes (`StackMode`) & `IsInStackSystem`
-- ============================================================================

private def cfg_LC (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{C}} (encRight R)

private def cfg_ZB (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_ZD (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

private def cfg_RB (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{B}}> (encRight R)

private def cfg_RD (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) {{D}}> (encRight R)

private inductive StackMode
  | LC
  | ZB
  | ZD
  | RB
  | RD
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .LC, L, R => cfg_LC L R
  | .ZB, L, R => cfg_ZB L R
  | .ZD, L, R => cfg_ZD L R
  | .RB, L, R => cfg_RB L R
  | .RD, L, R => cfg_RD L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private def ReachesTarget0 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢* cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private theorem reachesTarget0_of_stepStar {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : ReachesTarget0 c₂) : ReachesTarget0 c₁ := by
  rcases h₂ with ⟨c₃, h₂₃, h₃⟩
  exact ⟨c₃, stepStar_trans h₁ h₂₃, h₃⟩

private theorem stepPlus_of_stepPlus_reachesTarget0 {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesTarget0 c₂) :
    ∃ cfg', (c₁ [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h₂ with ⟨c₃, h₂₃, h₃⟩
  exact ⟨c₃, stepPlus_stepStar_stepPlus h₁ h₂₃, h₃⟩

-- ============================================================================
-- Token Cleanup Encoding (`Tok`, `encTok`) & Token States (`TMode`, `evalTok`)
-- ============================================================================

private inductive Tok
  | Z
  | B (d : ℕ)
deriving DecidableEq

private def encTok : List Tok → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], Z0 => Z0
  | .Z :: W, Z0 => (0 : Fin 2) >> encTok W Z0
  | .B d :: W, Z0 => (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((0 : Fin 2) >> encTok W Z0)

@[simp] private theorem encTok_nil (Z0 : ListBlank (Fin 2)) : encTok [] Z0 = Z0 := rfl
@[simp] private theorem encTok_Z (W : List Tok) (Z0 : ListBlank (Fin 2)) :
    encTok (.Z :: W) Z0 = (0 : Fin 2) >> encTok W Z0 := rfl
@[simp] private theorem encTok_B (d : ℕ) (W : List Tok) (Z0 : ListBlank (Fin 2)) :
    encTok (.B d :: W) Z0 = (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((0 : Fin 2) >> encTok W Z0) :=
      rfl

private theorem encTok_B_zero (W : List Tok) (Z0 : ListBlank (Fin 2)) :
    encTok (.B 0 :: W) Z0 = (1 : Fin 2) >> (0 : Fin 2) >> encTok W Z0 := rfl

private theorem encTok_B_one (W : List Tok) (Z0 : ListBlank (Fin 2)) :
    encTok (.B 1 :: W) Z0 = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok W Z0 := rfl

private theorem encTok_B_two (W : List Tok) (Z0 : ListBlank (Fin 2)) :
    encTok (.B 2 :: W) Z0 = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encTok W Z0
      := rfl

private theorem encTok_B_succ (d : ℕ) (W : List Tok) (Z0 : ListBlank (Fin 2)) :
    encTok (.B (d + 1) :: W) Z0 = (1 : Fin 2) >> encTok (.B d :: W) Z0 := by
  simp only [encTok_B, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def isClean : List Tok → Bool
  | [] => true
  | .Z :: _ => false
  | .B _ :: W => isClean W

private def toBlocks : List Tok → List (ℕ × ℕ)
  | [] => []
  | .Z :: W => toBlocks W
  | .B d :: W => (d, 0) :: toBlocks W

private theorem encTok_clean (W : List Tok) (Rt : List (ℕ × ℕ)) (h : isClean W = true) :
    encTok W (encRight Rt) = encRight (toBlocks W ++ Rt) := by
  induction W with
  | nil => rfl
  | cons t W' ih =>
    cases t with
    | Z => simp [isClean] at h
    | B d =>
      simp only [isClean] at h
      simp only [toBlocks, List.cons_append, encTok_B, encRight_cons, Nat.mod_one,
        Nat.add_zero, pow_succ_list, pow_zero_list, append_nil_list, listblank_append_cons,
        listblank_append_nil, ih h]

private inductive TMode
  | C
  | B
  | D
  | F
deriving DecidableEq

private def evalTok : TMode → List (ℕ × ℕ) → List Tok → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .C, L, W, Rt => (encLeft L) <{{C}} ((1 : Fin 2) >> (0 : Fin 2) >> encTok W (encRight Rt))
  | .B, L, W, Rt => (encLeft L) {{B}}> (encTok W (encRight Rt))
  | .D, L, W, Rt => (encLeft L) {{D}}> (encTok W (encRight Rt))
  | .F, L, W, Rt => (encLeft L) {{F}}> (encTok W (encRight Rt))

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, default_head, default_tail, encLeft_nil, encRight_nil,
    encLeft_cons_one, encRight_cons_one, encLeft_bumpHead_head, encLeft_bumpHead_tail,
    encRight_bumpHead_head, encRight_bumpHead_tail, encTok_nil,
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

-- ============================================================================
-- Clean Exits & 22 Constant-Step Token Rules
-- ============================================================================

private theorem clean_exit_C (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ))
    (hc : isClean W = true) : ReachesTarget0 (evalTok .C L W Rt) := by
  refine ⟨cfg_LC L ((0, 0) :: (toBlocks W ++ Rt)), ⟨0, ?_⟩, Or.inl ⟨.LC, _, _, rfl⟩⟩
  dsimp only [evalTok, cfg_LC, multiStep_zero]
  rw [encTok_clean W Rt hc, encRight_zero]

private theorem clean_exit_RB (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ))
    (hc : isClean W = true) : ReachesTarget0 (evalTok .B L W Rt) := by
  refine ⟨cfg_RB L (toBlocks W ++ Rt), ⟨0, ?_⟩, Or.inl ⟨.RB, _, _, rfl⟩⟩
  dsimp only [evalTok, cfg_RB, multiStep_zero]
  rw [encTok_clean W Rt hc]

private theorem clean_exit_ZB (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ))
    (hc : isClean W = true) : ReachesTarget0 (evalTok .B L (.Z :: W) Rt) := by
  refine ⟨cfg_ZB L (toBlocks W ++ Rt), ⟨0, ?_⟩, Or.inl ⟨.ZB, _, _, rfl⟩⟩
  simp only [evalTok, cfg_ZB, encTok_Z, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, multiStep_zero, encTok_clean W Rt hc]

private theorem clean_exit_RD (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ))
    (hc : isClean W = true) : ReachesTarget0 (evalTok .D L W Rt) := by
  refine ⟨cfg_RD L (toBlocks W ++ Rt), ⟨0, ?_⟩, Or.inl ⟨.RD, _, _, rfl⟩⟩
  dsimp only [evalTok, cfg_RD, multiStep_zero]
  rw [encTok_clean W Rt hc]

private theorem clean_exit_ZD (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ))
    (hc : isClean W = true) : ReachesTarget0 (evalTok .D L (.Z :: W) Rt) := by
  refine ⟨cfg_ZD L (toBlocks W ++ Rt), ⟨0, ?_⟩, Or.inl ⟨.ZD, _, _, rfl⟩⟩
  simp only [evalTok, cfg_ZD, encTok_Z, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, multiStep_zero, encTok_clean W Rt hc]

private theorem tok_C_nil (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .C [] W Rt) [target_tm]⊢* (evalTok .F [(2, 0)] W Rt) := by
  dsimp only [evalTok]
  rw [encLeft_nil, encLeft_two_sep0, encLeft_nil, zero_cons_default]
  execute 3

private theorem tok_C_00 (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .C ((0, 0) :: L) W Rt) [target_tm]⊢* (evalTok .C L (.B 0 :: W) Rt) := by
  dsimp only [evalTok]
  rw [encLeft_zero_sep0, encTok_B_zero]
  execute 2

private theorem tok_C_01 (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .C ((0,
      1) :: L) W Rt) [target_tm]⊢* (evalTok .D (bumpHead L) (.B 0 :: .B 0 :: W) Rt) := by
  dsimp only [evalTok]
  rw [encLeft_zero_sep1, encTok_B_zero, encTok_B_zero]
  execute 3

private theorem tok_C_10 (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .C ((1, 0) :: L) W Rt) [target_tm]⊢* (evalTok .C L (.B 1 :: W) Rt) := by
  dsimp only [evalTok]
  rw [encLeft_one_sep0, encTok_B_one]
  execute 11

private theorem tok_C_11 (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .C ((1,
      1) :: L) W Rt) [target_tm]⊢* (evalTok .D (bumpHead L) (.B 0 :: .B 1 :: W) Rt) := by
  dsimp only [evalTok]
  rw [encLeft_one_sep1, encTok_B_zero, encTok_B_one]
  execute 12

private theorem tok_C_ge2 (a b : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .C ((a + 2, b) :: L) W Rt) [target_tm]⊢*
      (evalTok .B ((0, 0) :: (0, 0) :: (a, b) :: L) W Rt) := by
  dsimp only [evalTok]
  rw [encLeft_succ (a + 1) b L, encLeft_succ a b L, encLeft_zero_sep0, encLeft_zero_sep0,
    encLeft_cons_head_tail a b L]
  execute 13

private theorem tok_B_ZZ (bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .B ((0, bL) :: L) (.Z :: .Z :: W) Rt) [target_tm]⊢*
      (evalTok .C ((0, bL) :: L) W Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encLeft_mod2 0 bL L]
  rcases mod2_cases bL with hb | hb
  · rw [hb, encLeft_zero_sep0]; execute 1
  · rw [hb, encLeft_zero_sep1]; execute 1

private theorem tok_B_ZB_0 (d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .B ((0, 0) :: L) (.Z :: .B d :: W) Rt) [target_tm]⊢*
      (evalTok .C L (.B (d + 1) :: W) Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encLeft_zero_sep0, encTok_B_succ]
  rcases d with _ | d'
  · rw [encTok_B_zero]; execute 3
  · rw [encTok_B_succ]; execute 3

private theorem tok_B_ZB_1 (d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .B ((0, 1) :: L) (.Z :: .B d :: W) Rt) [target_tm]⊢*
      (evalTok .D (bumpHead L) (.B 0 :: .B (d + 1) :: W) Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encLeft_zero_sep1, encTok_B_zero, encTok_B_succ]
  rcases d with _ | d'
  · rw [encTok_B_zero]; execute 4
  · rw [encTok_B_succ]; execute 4

private theorem tok_B_B0 (bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .B ((0, bL) :: L) (.B 0 :: W) Rt) [target_tm]⊢*
      (evalTok .B ((0, 0) :: (0, bL) :: L) W Rt) := by
  dsimp only [evalTok]
  rw [encTok_B_zero, encLeft_zero_sep0, encLeft_mod2 0 bL L]
  rcases mod2_cases bL with hb | hb
  · rw [hb, encLeft_zero_sep0]; execute 6
  · rw [hb, encLeft_zero_sep1]; execute 6

private theorem tok_B_Bge1 (d bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .B ((0, bL) :: L) (.B (d + 1) :: W) Rt) [target_tm]⊢*
      (evalTok .F ((1, bL) :: L) (.B d :: W) Rt) := by
  dsimp only [evalTok]
  rw [encTok_B_succ, encLeft_succ 0 bL L, encLeft_mod2 0 bL L]
  rcases mod2_cases bL with hb | hb
  · rw [hb, encLeft_zero_sep0]
    rcases d with _ | d'
    · rw [encTok_B_zero]; execute 3
    · rw [encTok_B_succ]; execute 3
  · rw [hb, encLeft_zero_sep1]
    rcases d with _ | d'
    · rw [encTok_B_zero]; execute 3
    · rw [encTok_B_succ]; execute 3

private theorem tok_D_ZZ (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .D ((a, bL) :: L) (.Z :: .Z :: W) Rt) [target_tm]⊢*
      (evalTok .B ((0, 0) :: (a, bL) :: L) W Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encLeft_zero_sep0]
  execute 6

private theorem tok_D_ZB0 (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .D ((a, bL) :: L) (.Z :: .B 0 :: W) Rt) [target_tm]⊢*
      (evalTok .D ((0, 1) :: (a, bL) :: L) W Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encTok_B_zero, encLeft_zero_sep1]
  execute 3

private theorem tok_D_ZB1 (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .D ((a, bL) :: L) (.Z :: .B 1 :: W) Rt) [target_tm]⊢*
      (evalTok .B ((0, 0) :: (a + 2, bL) :: L) W Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encTok_B_one, encLeft_zero_sep0, encLeft_succ (a + 1) bL L, encLeft_succ a bL L]
  execute 10

private theorem tok_D_ZBge2 (a bL d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .D ((a, bL) :: L) (.Z :: .B (d + 2) :: W) Rt) [target_tm]⊢*
      (evalTok .D ((a + 1, bL) :: L) (.B 0 :: .B d :: W) Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encTok_B_succ (d + 1), encTok_B_succ d, encLeft_succ a bL L, encTok_B_zero]
  rcases d with _ | d'
  · rw [encTok_B_zero]; execute 5
  · rw [encTok_B_succ]; execute 5

private theorem tok_D_B0 (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .D ((a, bL) :: L) (.B 0 :: W) Rt) [target_tm]⊢*
      (evalTok .F ((a + 2, bL) :: L) W Rt) := by
  dsimp only [evalTok]
  rw [encTok_B_zero, encLeft_succ (a + 1) bL L, encLeft_succ a bL L]
  execute 2

private theorem tok_D_B1 (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .D ((a, bL) :: L) (.B 1 :: W) Rt) [target_tm]⊢*
      (evalTok .B ((0, 0) :: (a + 1, bL) :: L) W Rt) := by
  dsimp only [evalTok]
  rw [encTok_B_one, encLeft_zero_sep0, encLeft_succ a bL L]
  execute 3

private theorem tok_D_Bge2_halt (a bL d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    ReachesTarget0 (evalTok .D ((a, bL) :: L) (.B (d + 2) :: W) Rt) := by
  refine ⟨((0 : Fin 2) >> (1 : Fin 2) >> encLeft ((a, bL) :: L)) {{A}}>
      (encTok (.B d :: W) (encRight Rt)), ?_, Or.inr ?_⟩
  · dsimp only [evalTok]
    rw [encTok_B_succ (d + 1), encTok_B_succ d]
    execute 2
  · rcases d with _ | d'
    · rw [encTok_B_zero]; simp [step, target_tm, A, Turing.ListBlank.head_cons]
    · rw [encTok_B_succ]; simp [step, target_tm, A, Turing.ListBlank.head_cons]

private theorem tok_F_Z (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .F ((a + 1, bL) :: L) (.Z :: W) Rt) [target_tm]⊢*
      (evalTok .B ((0, 0) :: (a, bL) :: L) W Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encLeft_succ a bL L, encLeft_zero_sep0]
  execute 3

private theorem tok_F_B0 (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .F ((a + 1, bL) :: L) (.B 0 :: W) Rt) [target_tm]⊢*
      (evalTok .D ((0, 0) :: (a + 1, bL) :: L) W Rt) := by
  dsimp only [evalTok]
  rw [encTok_B_zero, encLeft_zero_sep0]
  execute 2

private theorem tok_F_B1 (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .F ((a + 1, bL) :: L) (.B 1 :: W) Rt) [target_tm]⊢*
      (evalTok .C ((a + 1, bL) :: L) (.Z :: W) Rt) := by
  dsimp only [evalTok, encTok_Z]
  rw [encTok_B_one]
  execute 3

private theorem tok_F_Bge2 (a bL d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) :
    (evalTok .F ((a + 1, bL) :: L) (.B (d + 2) :: W) Rt) [target_tm]⊢*
      (evalTok .C ((a + 1, bL) :: L) (.B d :: W) Rt) := by
  dsimp only [evalTok]
  rw [encTok_B_succ (d + 1), encTok_B_succ d]
  rcases d with _ | d'
  · rw [encTok_B_zero]; execute 3
  · rw [encTok_B_succ]; execute 3

-- ============================================================================
-- Single-Block Invariants & Potentials (`ValidSB`, `vSB`, `phiSB`, `pSB`)
-- ============================================================================

private def ValidSB : TMode → ℕ → List Tok → Prop
  | .C, _, _ => True
  | .B, a, _ => a = 0
  | .D, a, W => a = 0 ∨ (a = 1 ∧ ∃ W', W = .B 0 :: W')
  | .F, a, _ => a ≥ 1

private def qA (a : ℕ) : ℕ := if a ≥ 2 then a - 2 else a
private def qL (a b : ℕ) : ℕ := qA a + b

private def qTok : Tok → ℕ
  | .Z => 1
  | .B d => d

private def qW : List Tok → ℕ
  | [] => 0
  | t :: W => qTok t + qW W

private def vTok : Tok → ℕ
  | .Z => 1
  | .B d => d + 2

private def vW : List Tok → ℕ
  | [] => 0
  | t :: W => vTok t + vW W

private def vSt : TMode → ℕ
  | .C => 2
  | .B => 0
  | .D => 0
  | .F => 0

private def vSB (st : TMode) (a b : ℕ) (W : List Tok) : ℕ :=
  vSt st + (a + 2 + b) + vW W

private def phiSt : TMode → ℕ
  | .C => 0
  | .B => 1
  | .D => 4
  | .F => 1

private def phiSB (st : TMode) (a : ℕ) (W : List Tok) : ℕ :=
  a + 5 * qW W + phiSt st

private def countB : List Tok → ℕ
  | [] => 0
  | .Z :: W => countB W
  | .B _ :: W => 1 + countB W

private def pRet : List Tok → ℕ
  | [] => 0
  | .Z :: W => 2 * countB W + pRet W
  | .B d :: W => 2 * d * countB W + (if d ≥ 2 then 1 else 0) + pRet W

private def nbSt : TMode → ℕ
  | .C => 1
  | .B => 0
  | .D => 0
  | .F => 0

private def nbAge2 (a : ℕ) : ℕ := if a ≥ 2 then 1 else 0

private def pSB (st : TMode) (a b : ℕ) (W : List Tok) : ℕ :=
  pRet W + 2 * qW W +
    2 * qA a * (countB W + nbSt st + nbAge2 a) +
    2 * b * (countB W + nbSt st + nbAge2 a + 2)

private def pPop (b : ℕ) (W_out : List Tok) : ℕ :=
  pRet W_out + 2 * qW W_out + 2 * b * countB W_out

private def countB_W_plus (st : TMode) (a b : ℕ) (W : List Tok) : ℕ :=
  countB W + nbSt st + nbAge2 a + b

private def StrictStart (st : TMode) (a : ℕ) (W : List Tok) : Prop :=
  st = .B ∨
  (st = .D ∧ a = 0) ∨
  (st = .F ∧ a = 2) ∨
  (st = .C ∧ a = 2) ∨
  (st = .F ∧ a = 1 ∧ ∃ d W', d ≠ 1 ∧ W = .B d :: W')

private def PoppedCfg (b : ℕ) (L_below : List (ℕ × ℕ)) (W_out : List Tok) (Rt : List (ℕ × ℕ)) :
    Cfg (Fin 2) (Fin 6) :=
  if b = 0 then evalTok .C L_below W_out Rt
  else evalTok .D (bumpHead L_below) W_out Rt

private def PopSpec (st0 : TMode) (a0 b0 : ℕ) (W0 W_out : List Tok) : Prop :=
  isClean W_out = false ∧
  (2 - b0) + vW W_out = vSB st0 a0 b0 W0 ∧
  qW W_out + b0 ≤ qL a0 b0 + qW W0 ∧
  (b0 = 1 → ∃ W_tail, W_out = .B 0 :: W_tail) ∧
  (qW W_out + b0 = qL a0 b0 + qW W0 →
    countB W_out = countB_W_plus st0 a0 b0 W0 ∧
    pPop b0 W_out ≤ pSB st0 a0 b0 W0 ∧
    (StrictStart st0 a0 W0 → pPop b0 W_out + 1 ≤ pSB st0 a0 b0 W0))

@[simp] private theorem qW_cons_Z (W : List Tok) : qW (.Z :: W) = 1 + qW W := rfl
@[simp] private theorem qW_cons_B (d : ℕ) (W : List Tok) : qW (.B d :: W) = d + qW W := rfl
@[simp] private theorem vW_cons_Z (W : List Tok) : vW (.Z :: W) = 1 + vW W := rfl
@[simp] private theorem vW_cons_B (d : ℕ) (W : List Tok) : vW (.B d :: W) = d + 2 + vW W := rfl
@[simp] private theorem countB_cons_Z (W : List Tok) : countB (.Z :: W) = countB W := rfl
@[simp] private theorem countB_cons_B (d : ℕ) (W : List Tok) : countB (.B d :: W) = 1 + countB W :=
  rfl
@[simp] private theorem isClean_cons_Z (W : List Tok) : isClean (.Z :: W) = false := rfl
@[simp] private theorem isClean_cons_B (d : ℕ) (W : List Tok) : isClean (.B d :: W) = isClean W :=
  rfl
@[simp] private theorem qA_zero : qA 0 = 0 := rfl
@[simp] private theorem qA_one : qA 1 = 1 := rfl
@[simp] private theorem qA_two : qA 2 = 0 := rfl
@[simp] private theorem qA_add_two (a : ℕ) : qA (a + 2) = a := by simp [qA]
@[simp] private theorem qL_zero (b : ℕ) : qL 0 b = b := Nat.zero_add b
@[simp] private theorem qL_one (b : ℕ) : qL 1 b = 1 + b := rfl
@[simp] private theorem qL_two (b : ℕ) : qL 2 b = b := Nat.zero_add b
@[simp] private theorem qL_add_two (a b : ℕ) : qL (a + 2) b = a + b := by simp [qL]
@[simp] private theorem nbAge2_zero : nbAge2 0 = 0 := rfl
@[simp] private theorem nbAge2_one : nbAge2 1 = 0 := rfl
@[simp] private theorem nbAge2_two : nbAge2 2 = 1 := rfl
@[simp] private theorem nbAge2_add_two (a : ℕ) : nbAge2 (a + 2) = 1 := by simp [nbAge2]

private theorem qW_pos_of_not_clean {W : List Tok} (h : isClean W = false) : qW W ≥ 1 := by
  induction W with
  | nil => simp [isClean] at h
  | cons t W' ih =>
    cases t with
    | Z => simp [qW, qTok]
    | B d =>
      simp only [isClean] at h
      have := ih h
      simp only [qW, qTok]; omega

private theorem vW_eq_qW_add_two_countB (W : List Tok) : vW W = qW W + 2 * countB W := by
  induction W with
  | nil => rfl
  | cons t W' ih =>
    cases t with
    | Z => simp [vW, qW, countB, vTok, qTok, ih]; omega
    | B d => simp [vW, qW, countB, vTok, qTok, ih]; omega

-- ============================================================================
-- Helper Lemmas for Composing Steps and Sub-runs into `PopSpec`
-- ============================================================================

private theorem popSpec_of_direct_step
    {st0 st1 : TMode} {a0 a1 b0 : ℕ} {W0 W1 W_out : List Tok}
    (hv : vSB st1 a1 b0 W1 = vSB st0 a0 b0 W0)
    (hq : qL a1 b0 + qW W1 ≤ qL a0 b0 + qW W0)
    (hcb : qL a1 b0 + qW W1 = qL a0 b0 + qW W0 →
      countB_W_plus st1 a1 b0 W1 = countB_W_plus st0 a0 b0 W0)
    (hp : qL a1 b0 + qW W1 = qL a0 b0 + qW W0 →
      pSB st1 a1 b0 W1 ≤ pSB st0 a0 b0 W0)
    (hs : qL a1 b0 + qW W1 = qL a0 b0 + qW W0 → StrictStart st0 a0 W0 →
      pSB st1 a1 b0 W1 + 1 ≤ pSB st0 a0 b0 W0 ∨ StrictStart st1 a1 W1)
    (h1 : PopSpec st1 a1 b0 W1 W_out) :
    PopSpec st0 a0 b0 W0 W_out := by
  rcases h1 with ⟨hcl, hv1, hq1, hb1, heq1⟩
  refine ⟨hcl, by omega, by omega, hb1, ?_⟩
  intro heq0
  have hq_eq : qL a1 b0 + qW W1 = qL a0 b0 + qW W0 := by omega
  have heq1' : qW W_out + b0 = qL a1 b0 + qW W1 := by omega
  rcases heq1 heq1' with ⟨hcb1, hp1, hs1⟩
  have hcb0 := hcb hq_eq
  have hp0 := hp hq_eq
  refine ⟨by omega, by omega, ?_⟩
  intro hst0
  rcases hs hq_eq hst0 with hdrop | hst1
  · omega
  · have := hs1 hst1; omega

private theorem popSpec_of_subrun_b0
    {st0 st_up : TMode} {a0 a_up a_bot b0 : ℕ} {W0 W_in W_mid W_out : List Tok}
    (h_sub : PopSpec st_up a_up 0 W_in W_mid)
    (hv_step : vSB st_up a_up 0 W_in + (a_bot + 2 + b0) = vSB st0 a0 b0 W0)
    (hq_step : qL a_up 0 + qW W_in + qL a_bot b0 ≤ qL a0 b0 + qW W0)
    (hcb_step : qL a_up 0 + qW W_in + qL a_bot b0 = qL a0 b0 + qW W0 →
      countB_W_plus st_up a_up 0 W_in + 1 + nbAge2 a_bot + b0 = countB_W_plus st0 a0 b0 W0)
    (hp_step : qW W_mid = qL a_up 0 + qW W_in →
      qL a_bot b0 + qW W_mid = qL a0 b0 + qW W0 →
      countB W_mid = countB_W_plus st_up a_up 0 W_in →
      pPop 0 W_mid + 1 ≤ pSB st_up a_up 0 W_in →
      pSB .C a_bot b0 W_mid + 1 ≤ pSB st0 a0 b0 W0)
    (hst_up : StrictStart st_up a_up W_in)
    (h_rest : PopSpec .C a_bot b0 W_mid W_out) :
    PopSpec st0 a0 b0 W0 W_out := by
  rcases h_sub with ⟨_, hv_mid, hq_mid, _, heq_mid⟩
  rcases h_rest with ⟨hcl_out, hv_out, hq_out, hb_out, heq_out⟩
  have hv_next : vSB .C a_bot b0 W_mid = vSB st0 a0 b0 W0 := by
    dsimp only [vSB, vSt] at hv_mid hv_step ⊢; omega
  refine ⟨hcl_out, by omega, by omega, hb_out, ?_⟩
  intro heq0
  have hq_mid_eq : qW W_mid + 0 = qL a_up 0 + qW W_in := by omega
  have hq_step_eq : qL a_up 0 + qW W_in + qL a_bot b0 = qL a0 b0 + qW W0 := by omega
  have hq_out_eq : qW W_out + b0 = qL a_bot b0 + qW W_mid := by omega
  rcases heq_mid hq_mid_eq with ⟨hcb_mid, _, hs_mid⟩
  rcases heq_out hq_out_eq with ⟨hcb_out, hp_out, _⟩
  have hdrop_mid := hs_mid hst_up
  have hcb_s := hcb_step hq_step_eq
  have hp_s := hp_step (by omega) (by omega) hcb_mid hdrop_mid
  refine ⟨?_, by omega, fun _ => by omega⟩
  dsimp only [countB_W_plus, nbSt] at hcb_mid hcb_s hcb_out ⊢
  omega

-- ============================================================================
-- Main Single-Block Theorem (`single_block_run`)
-- ============================================================================

private theorem single_block_run_aux :
    ∀ (v0 : ℕ) (phi0 : ℕ) (st : TMode) (a b : ℕ) (W : List Tok) (L_below Rt : List (ℕ × ℕ)),
      vSB st a b W ≤ v0 →
      phiSB st a W ≤ phi0 →
      b < 2 →
      ValidSB st a W →
      isClean W = false →
      ReachesTarget0 (evalTok st ((a, b) :: L_below) W Rt) ∨
      ∃ W_out, ((evalTok st ((a, b) :: L_below) W Rt) [target_tm]⊢* PoppedCfg b L_below W_out Rt) ∧
               PopSpec st a b W W_out := by
  intro v0
  induction v0 using Nat.strong_induction_on with
  | h v0 ihV =>
    intro phi0
    induction phi0 using Nat.strong_induction_on with
    | h phi0 ihPhi =>
      intro st a b W L_below Rt hv0 hphi0 hb2 hval hnc
      have hb_cases : b = 0 ∨ b = 1 := by omega
      cases st with
      | C =>
        rcases a with _ | _ | a'
        · rcases hb_cases with rfl | rfl
          · right
            refine ⟨.B 0 :: W, tok_C_00 L_below W Rt, ?_⟩
            refine ⟨by simp [hnc], ?_, ?_, fun h => by omega, ?_⟩
            · simp [vSB, vSt]; try omega
            · simp [qL, qA]
            · intro _
              refine ⟨?_, ?_, ?_⟩
              · simp [countB_W_plus, nbSt, nbAge2]; try omega
              · simp [pPop, pSB, pRet, qA, nbSt, nbAge2]
              · intro hs; rcases hs with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · right
            refine ⟨.B 0 :: .B 0 :: W, tok_C_01 L_below W Rt, ?_⟩
            refine ⟨by simp [hnc], ?_, ?_, fun _ => ⟨.B 0 :: W, rfl⟩, ?_⟩
            · simp [vSB, vSt]; try omega
            · simp [qL, qA]
            · intro _
              refine ⟨?_, ?_, ?_⟩
              · simp [countB_W_plus, nbSt, nbAge2]; try omega
              · simp [pPop, pSB, pRet, qA, nbSt, nbAge2]; try omega
              · intro hs; rcases hs with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        · simp only [Nat.zero_add] at *
          rcases hb_cases with rfl | rfl
          · right
            refine ⟨.B 1 :: W, tok_C_10 L_below W Rt, ?_⟩
            refine ⟨by simp [hnc], ?_, ?_, fun h => by omega, ?_⟩
            · simp [vSB, vSt]; try omega
            · simp [qL, qA]
            · intro _
              refine ⟨?_, ?_, ?_⟩
              · simp [countB_W_plus, nbSt, nbAge2]; try omega
              · simp [pPop, pSB, pRet, qA, nbSt, nbAge2]; try omega
              · intro hs; rcases hs with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · right
            refine ⟨.B 0 :: .B 1 :: W, tok_C_11 L_below W Rt, ?_⟩
            refine ⟨by simp [hnc], ?_, ?_, fun _ => ⟨.B 1 :: W, rfl⟩, ?_⟩
            · simp [vSB, vSt]; try omega
            · simp [qL, qA]; try omega
            · intro _
              refine ⟨?_, ?_, ?_⟩
              · simp [countB_W_plus, nbSt, nbAge2]; try omega
              · simp [pPop, pSB, pRet, qA, nbSt, nbAge2]; try omega
              · intro hs; rcases hs with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        · -- C_ge2: (a' + 2, b) -> .B ((0,0)::(0,0)::(a',b)::L_below) W
          rw [show a' + 1 + 1 = a' + 2 from rfl] at *
          have hStep := tok_C_ge2 a' b L_below W Rt
          have hv_sub1 : vSB .B 0 0 W < v0 := by
            dsimp only [vSB, vSt] at hv0 ⊢; omega
          rcases ihV (vSB .B 0 0 W) hv_sub1 (phiSB .B 0 W) .B 0 0 W
              ((0, 0) :: (a', b) :: L_below) Rt le_rfl le_rfl (by decide) rfl hnc with
            hT1 | ⟨W_mid1, hS1, hSpec1⟩
          · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
          · dsimp only [PoppedCfg, ↓reduceIte] at hS1
            rcases hSpec1 with ⟨hnc1, hv_m1, hq_m1, _, heq_m1⟩
            have hv_sub2 : vSB .C 0 0 W_mid1 < v0 := by
              dsimp only [vSB, vSt] at hv0 hv_m1 ⊢; omega
            rcases ihV (vSB .C 0 0 W_mid1) hv_sub2 (phiSB .C 0 W_mid1) .C 0 0 W_mid1
                ((a', b) :: L_below) Rt le_rfl le_rfl (by decide) trivial hnc1 with
              hT2 | ⟨W_mid2, hS2, hSpec2⟩
            · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
            · dsimp only [PoppedCfg, ↓reduceIte] at hS2
              rcases hSpec2 with ⟨hnc2, hv_m2, hq_m2, _, heq_m2⟩
              have hv_next : vSB .C a' b W_mid2 ≤ v0 := by
                dsimp only [vSB, vSt] at hv0 hv_m1 hv_m2 ⊢; omega
              have hphi_next : phiSB .C a' W_mid2 < phi0 := by
                simp [phiSB, phiSt, qL, qA] at hphi0 hq_m1 hq_m2 ⊢; try omega
              rcases ihPhi (phiSB .C a' W_mid2) hphi_next .C a' b W_mid2 L_below Rt
                  hv_next le_rfl hb2 trivial hnc2 with
                hT3 | ⟨W_out, hS3, hSpec3⟩
              · exact Or.inl (reachesTarget0_of_stepStar
                  (stepStar_trans hStep (stepStar_trans hS1 hS2)) hT3)
              · right
                refine
                  ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 (stepStar_trans hS2 hS3)), ?_⟩
                rcases hSpec3 with ⟨hcl_out, hv_out, hq_out, hb_out, heq_out⟩
                have hv_tot : (2 - b) + vW W_out = vSB .C (a' + 2) b W := by
                  dsimp only [vSB, vSt] at hv_m1 hv_m2 hv_out ⊢; omega
                have hq_step : qL a' b + qW W_mid2 ≤ qL (a' + 2) b + qW W := by
                  simp [qL, qA] at hq_m1 hq_m2 ⊢
                  split_ifs at * <;> omega
                refine ⟨hcl_out, hv_tot, by omega, hb_out, ?_⟩
                intro heq0
                have hq_a_eq : qL a' b + qW W_mid2 = qL (a' + 2) b + qW W := by omega
                have ha_lt2 : a' < 2 := by
                  simp [qL, qA] at hq_m1 hq_m2 hq_a_eq
                  split_ifs at hq_a_eq <;> omega
                have hq_m1_eq : qW W_mid1 + 0 = qL 0 0 + qW W := by
                  simp [qL, qA] at hq_m1 hq_m2 hq_a_eq ⊢
                  split_ifs at hq_a_eq <;> omega
                have hq_m2_eq : qW W_mid2 + 0 = qL 0 0 + qW W_mid1 := by
                  simp [qL, qA] at hq_m1 hq_m2 hq_a_eq ⊢
                  split_ifs at hq_a_eq <;> omega
                have hq_out_eq : qW W_out + b = qL a' b + qW W_mid2 := by omega
                rcases heq_m1 hq_m1_eq with ⟨hcb1, _, hs1⟩
                rcases heq_m2 hq_m2_eq with ⟨hcb2, hp2, _⟩
                rcases heq_out hq_out_eq with ⟨hcb_out, hp_out, _⟩
                have hs1' := hs1 (Or.inl rfl)
                have ha_cases : a' = 0 ∨ a' = 1 := by omega
                refine ⟨?_, ?_, fun _ => ?_⟩
                · rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
                    (simp [countB_W_plus, nbSt, nbAge2] at hcb1 hcb2 hcb_out ⊢; try omega)
                · rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
                    (simp [pPop, pSB, qA, countB_W_plus, nbSt, nbAge2]
                      at hcb1 hcb2 hs1' hp2 hp_out ⊢; try omega)
                · rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
                    (simp [pPop, pSB, qA, countB_W_plus, nbSt, nbAge2]
                      at hcb1 hcb2 hs1' hp2 hp_out ⊢; try omega)
      | B =>
        subst hval
        rcases W with _ | ⟨t1, W'⟩
        · simp [isClean] at hnc
        · cases t1 with
          | Z =>
            by_cases hc' : isClean W' = true
            · exact Or.inl (clean_exit_ZB ((0, b) :: L_below) W' Rt hc')
            · simp only [Bool.not_eq_true] at hc'
              rcases W' with _ | ⟨t2, W''⟩
              · simp [isClean] at hc'
              · cases t2 with
                | Z =>
 -- B_ZZ: .B 0 b (.Z :: .Z :: W'') -> .C 0 b W''
                  have hStep := tok_B_ZZ b L_below W'' Rt
                  by_cases hc'' : isClean W'' = true
                  · exact Or.inl (reachesTarget0_of_stepStar hStep
                      (clean_exit_C ((0, b) :: L_below) W'' Rt hc''))
                  · simp only [Bool.not_eq_true] at hc''
                    have hv_next : vSB .C 0 b W'' = vSB .B 0 b (.Z :: .Z :: W'') := by
                      simp [vSB, vSt]; try omega
                    have hphi_next : phiSB .C 0 W'' < phi0 := by
                      simp [phiSB, phiSt, qW, qTok] at hphi0 ⊢; try omega
                    rcases ihPhi (phiSB .C 0 W'') hphi_next .C 0 b W'' L_below Rt
                        (by omega) le_rfl hb2 trivial hc'' with
                      hT | ⟨W_out, hS, hSpec⟩
                    · exact Or.inl (reachesTarget0_of_stepStar hStep hT)
                    · right
                      refine ⟨W_out, stepStar_trans hStep hS, ?_⟩
                      apply popSpec_of_direct_step hv_next _ _ _ _ hSpec
                      · simp [qL, qA, qW, qTok]; try omega
                      · intro h; simp [qL, qA, qW, qTok] at h; omega
                      · intro h; simp [qL, qA, qW, qTok] at h; omega
                      · intro h; simp [qL, qA, qW, qTok] at h; omega
                | B d =>
                  have hmul : 2 * (d + 1) * countB W'' = 2 * d * countB W'' + 2 * countB W'' := by
                    ring
                  rcases hb_cases with rfl | rfl
                  · -- B_ZB_0: pops immediately
                    right
                    refine ⟨.B (d + 1) :: W'', tok_B_ZB_0 d L_below W'' Rt, ?_⟩
                    refine ⟨hc', ?_, ?_, fun h => by omega, ?_⟩
                    · simp [vSB, vSt]; try omega
                    · simp [qL, qA]; try omega
                    · intro _
                      refine ⟨?_, ?_, ?_⟩
                      · simp [countB_W_plus, nbSt, nbAge2]
                      · simp only [pPop, pSB, pRet, qA, nbSt, nbAge2, countB, qW, qTok]
                        rw [hmul]; split_ifs <;> omega
                      · intro _
                        simp only [pPop, pSB, pRet, qA, nbSt, nbAge2, countB, qW, qTok]
                        rw [hmul]; split_ifs <;> omega
                  · -- B_ZB_1: pops immediately
                    right
                    refine ⟨.B 0 :: .B (d + 1) :: W'', tok_B_ZB_1 d L_below W'' Rt, ?_⟩
                    refine ⟨hc', ?_, ?_, fun _ => ⟨.B (d + 1) :: W'', rfl⟩, ?_⟩
                    · simp [vSB, vSt]; try omega
                    · simp [qL, qA]; try omega
                    · intro _
                      refine ⟨?_, ?_, ?_⟩
                      · simp [countB_W_plus, nbSt, nbAge2]; try omega
                      · simp only [pPop, pSB, pRet, qA, nbSt, nbAge2, countB, qW, qTok]
                        rw [hmul]; split_ifs <;> omega
                      · intro _
                        simp only [pPop, pSB, pRet, qA, nbSt, nbAge2, countB, qW, qTok]
                        rw [hmul]; split_ifs <;> omega
          | B d =>
            rcases d with _ | d'
            · -- B_B0: pushes (0, 0) on top of (0, b)
              have hStep := tok_B_B0 b L_below W' Rt
              have hv_sub : vSB .B 0 0 W' < v0 := by
                dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
              rcases ihV (vSB .B 0 0 W') hv_sub (phiSB .B 0 W') .B 0 0 W'
                  ((0, b) :: L_below) Rt le_rfl le_rfl (by decide) rfl hnc with
                hT1 | ⟨W_mid, hS1, hSpec1⟩
              · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
              · dsimp only [PoppedCfg, ↓reduceIte] at hS1
                have hnc_mid := hSpec1.1
                have hv_m := hSpec1.2.1
                have hq_m := hSpec1.2.2.1
                have hv_next : vSB .C 0 b W_mid = vSB .B 0 b (.B 0 :: W') := by
                  dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                have hphi_next : phiSB .C 0 W_mid < phi0 := by
                  simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                rcases ihPhi (phiSB .C 0 W_mid) hphi_next .C 0 b W_mid L_below Rt
                    (by omega) le_rfl hb2 trivial hnc_mid with
                  hT2 | ⟨W_out, hS2, hSpec2⟩
                · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                · right
                  refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                  apply popSpec_of_subrun_b0 hSpec1 _ _ _ _ (Or.inl rfl) hSpec2
                  · simp [vSB, vSt]; try omega
                  · simp [qL, qA]; try omega
                  · intro _; simp [countB_W_plus, nbSt, nbAge2]; try omega
                  · intro hq1 hq2 hcb1 hdrop
                    rcases hb_cases with rfl | rfl <;>
                      (simp [pPop, pSB, pRet, qL, qA, countB_W_plus, nbSt, nbAge2,
                        countB, qW, qTok] at hq1 hq2 hcb1 hdrop ⊢; try omega)
            · -- B_Bge1: .B 0 b (.B (d' + 1) :: W') -> .F 1 b (.B d' :: W')
              have hStep := tok_B_Bge1 d' b L_below W' Rt
              have hmul : 2 * (d' + 1) * countB W' = 2 * d' * countB W' + 2 * countB W' := by ring
              have hv_next : vSB .F 1 b (.B d' :: W') = vSB .B 0 b (.B (d' + 1) :: W') := by
                simp [vSB, vSt]; try omega
              have hphi_next : phiSB .F 1 (.B d' :: W') < phi0 := by
                simp [phiSB, phiSt, qW, qTok] at hphi0 ⊢; try omega
              rcases ihPhi (phiSB .F 1 (.B d' :: W')) hphi_next .F 1 b (.B d' :: W') L_below Rt
                  (by omega) le_rfl hb2 (by simp [ValidSB]) hnc with
                hT | ⟨W_out, hS, hSpec⟩
              · exact Or.inl (reachesTarget0_of_stepStar hStep hT)
              · right
                refine ⟨W_out, stepStar_trans hStep hS, ?_⟩
                apply popSpec_of_direct_step hv_next _ _ _ _ hSpec
                · simp [qL, qA]; try omega
                · intro _; simp [countB_W_plus, nbSt, nbAge2]
                · intro _
                  rcases hb_cases with rfl | rfl <;>
                    (simp only [pSB, pRet, qA, nbSt, nbAge2, countB, qW, qTok];
                     rw [hmul]; split_ifs <;> omega)
                · intro _ _
                  by_cases hd1 : d' = 1
                  · subst hd1
                    left
                    rcases hb_cases with rfl | rfl <;>
                      (simp [pSB, pRet, qA, nbSt, nbAge2, countB, qW, qTok]; try omega)
                  · right; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, d', W', hd1, rfl⟩)))
      | D =>
        rcases W with _ | ⟨t1, W'⟩
        · simp [isClean] at hnc
        · cases t1 with
          | Z =>
            have ha0 : a = 0 := by
              rcases hval with rfl | ⟨_, W_tmp, h_eq⟩
              · rfl
              · cases h_eq
            subst ha0
            by_cases hc' : isClean W' = true
            · exact Or.inl (clean_exit_ZD ((0, b) :: L_below) W' Rt hc')
            · simp only [Bool.not_eq_true] at hc'
              rcases W' with _ | ⟨t2, W''⟩
              · simp [isClean] at hc'
              · cases t2 with
                | Z =>
 -- D_ZZ: pushes (0, 0) on top of (0, b), ΔQ = -2
                  have hStep := tok_D_ZZ 0 b L_below W'' Rt
                  by_cases hc'' : isClean W'' = true
                  · exact Or.inl (reachesTarget0_of_stepStar hStep
                      (clean_exit_RB ((0, 0) :: (0, b) :: L_below) W'' Rt hc''))
                  · simp only [Bool.not_eq_true] at hc''
                    have hv_sub : vSB .B 0 0 W'' < v0 := by
                      dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
                    rcases ihV (vSB .B 0 0 W'') hv_sub (phiSB .B 0 W'') .B 0 0 W''
                        ((0, b) :: L_below) Rt le_rfl le_rfl (by decide) rfl hc'' with
                      hT1 | ⟨W_mid, hS1, hSpec1⟩
                    · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
                    · dsimp only [PoppedCfg, ↓reduceIte] at hS1
                      have hnc_mid := hSpec1.1
                      have hv_m := hSpec1.2.1
                      have hq_m := hSpec1.2.2.1
                      have hv_next : vSB .C 0 b W_mid = vSB .D 0 b (.Z :: .Z :: W'') := by
                        dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                      have hphi_next : phiSB .C 0 W_mid < phi0 := by
                        simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                      rcases ihPhi (phiSB .C 0 W_mid) hphi_next .C 0 b W_mid L_below Rt
                          (by omega) le_rfl hb2 trivial hnc_mid with
                        hT2 | ⟨W_out, hS2, hSpec2⟩
                      · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                      · right
                        refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                        rcases hSpec2 with ⟨hcl_out, hv_out, hq_out, hb_out, _⟩
                        refine ⟨hcl_out, by omega, ?_, hb_out, ?_⟩
                        · simp [qL, qA, qW, qTok] at hq_m hq_out ⊢; try omega
                        · intro h_abs
                          simp [qL, qA, qW, qTok] at hq_m hq_out h_abs; try omega
                | B d =>
                  rcases d with _ | _ | d'
                  · -- D_ZB0: pushes (0, 1) on top of (0, b)!
                    have hStep := tok_D_ZB0 0 b L_below W'' Rt
                    have hv_sub : vSB .D 0 1 W'' < v0 := by
                      dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
                    rcases ihV (vSB .D 0 1 W'') hv_sub (phiSB .D 0 W'') .D 0 1 W''
                        ((0, b) :: L_below) Rt le_rfl le_rfl (by decide) (Or.inl rfl) hc' with
                      hT1 | ⟨W_mid, hS1, hSpec1⟩
                    · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
                    · dsimp only [PoppedCfg, Nat.one_ne_zero, ↓reduceIte, bumpHead] at hS1
                      rcases hSpec1 with ⟨hnc_mid, hv_m, hq_m, hb_m, heq_m⟩
                      rcases hb_m rfl with ⟨W_mid_tail, hW_mid_eq⟩
                      have hval_next : ValidSB .D 1 W_mid := Or.inr ⟨rfl, W_mid_tail, hW_mid_eq⟩
                      have hv_next : vSB .D 1 b W_mid = vSB .D 0 b (.Z :: .B 0 :: W'') := by
                        dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                      have hphi_next : phiSB .D 1 W_mid < phi0 := by
                        simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                      rcases ihPhi (phiSB .D 1 W_mid) hphi_next .D 1 b W_mid L_below Rt
                          (by omega) le_rfl hb2 hval_next hnc_mid with
                        hT2 | ⟨W_out, hS2, hSpec2⟩
                      · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                      · right
                        refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                        rcases hSpec2 with ⟨hcl_out, hv_out, hq_out, hb_out, heq_out⟩
                        refine ⟨hcl_out, by omega, ?_, hb_out, ?_⟩
                        · simp [qL, qA, qW, qTok] at hq_m hq_out ⊢; try omega
                        · intro heq0
                          have hq_m_eq : qW W_mid + 1 = qL 0 1 + qW W'' := by
                            simp [qL, qA, qW, qTok] at hq_m hq_out heq0 ⊢; try omega
                          have hq_out_eq : qW W_out + b = qL 1 b + qW W_mid := by
                            simp [qL, qA, qW, qTok] at hq_m hq_out heq0 ⊢; try omega
                          rcases heq_m hq_m_eq with ⟨hcb_m, _, hs_m⟩
                          rcases heq_out hq_out_eq with ⟨hcb_out, hp_out, _⟩
                          have hdrop_m := hs_m (Or.inr (Or.inl ⟨rfl, rfl⟩))
                          refine ⟨?_, ?_, fun _ => ?_⟩
                          · rcases hb_cases with rfl | rfl <;>
                              (simp [countB_W_plus, nbSt, nbAge2, countB]
                                at hcb_m hcb_out ⊢; try omega)
                          · rcases hb_cases with rfl | rfl <;>
                              (simp [pPop, pSB, pRet, qA, countB_W_plus, nbSt, nbAge2,
                                countB, qW, qTok] at hcb_m hcb_out hdrop_m hp_out ⊢; try omega)
                          · rcases hb_cases with rfl | rfl <;>
                              (simp [pPop, pSB, pRet, qA, countB_W_plus, nbSt, nbAge2,
                                countB, qW, qTok] at hcb_m hcb_out hdrop_m hp_out ⊢; try omega)
                  · -- D_ZB1: pushes (0, 0) on top of (2, b), ΔQ = -2
                    simp only [Nat.zero_add] at *
                    have hStep := tok_D_ZB1 0 b L_below W'' Rt
                    have hv_sub : vSB .B 0 0 W'' < v0 := by
                      dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
                    rcases ihV (vSB .B 0 0 W'') hv_sub (phiSB .B 0 W'') .B 0 0 W''
                        ((2, b) :: L_below) Rt le_rfl le_rfl (by decide) rfl hc' with
                      hT1 | ⟨W_mid, hS1, hSpec1⟩
                    · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
                    · dsimp only [PoppedCfg, ↓reduceIte] at hS1
                      have hnc_mid := hSpec1.1
                      have hv_m := hSpec1.2.1
                      have hq_m := hSpec1.2.2.1
                      have hv_next : vSB .C 2 b W_mid = vSB .D 0 b (.Z :: .B 1 :: W'') := by
                        dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                      have hphi_next : phiSB .C 2 W_mid < phi0 := by
                        simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                      rcases ihPhi (phiSB .C 2 W_mid) hphi_next .C 2 b W_mid L_below Rt
                          (by omega) le_rfl hb2 trivial hnc_mid with
                        hT2 | ⟨W_out, hS2, hSpec2⟩
                      · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                      · right
                        refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                        rcases hSpec2 with ⟨hcl_out, hv_out, hq_out, hb_out, _⟩
                        refine ⟨hcl_out, by omega, ?_, hb_out, ?_⟩
                        · simp [qL, qA, qW, qTok] at hq_m hq_out ⊢; try omega
                        · intro h_abs
                          simp [qL, qA, qW, qTok] at hq_m hq_out h_abs; try omega
                  · -- D_ZBge2: direct step to (.D, 1, b, .B 0 :: .B d' :: W''), ΔQ = -2
                    rw [show d' + 1 + 1 = d' + 2 from rfl] at *
                    have hStep := tok_D_ZBge2 0 b d' L_below W'' Rt
                    have hval_next : ValidSB .D 1 (.B 0 :: .B d' :: W'') :=
                      Or.inr ⟨rfl, .B d' :: W'', rfl⟩
                    have hv_next : vSB .D 1 b (.B 0 :: .B d' :: W'') =
                        vSB .D 0 b (.Z :: .B (d' + 2) :: W'') := by
                      simp [vSB, vSt]; try omega
                    have hphi_next : phiSB .D 1 (.B 0 :: .B d' :: W'') < phi0 := by
                      simp [phiSB, phiSt, qW, qTok] at hphi0 ⊢; try omega
                    rcases ihPhi (phiSB .D 1 (.B 0 :: .B d' :: W'')) hphi_next .D 1 b
                        (.B 0 :: .B d' :: W'') L_below Rt (by omega) le_rfl hb2 hval_next hc' with
                      hT | ⟨W_out, hS, hSpec⟩
                    · exact Or.inl (reachesTarget0_of_stepStar hStep hT)
                    · right
                      refine ⟨W_out, stepStar_trans hStep hS, ?_⟩
                      apply popSpec_of_direct_step hv_next _ _ _ _ hSpec
                      · simp [qL, qA, qW, qTok]; try omega
                      · intro h; simp [qL, qA, qW, qTok] at h; try omega
                      · intro h; simp [qL, qA, qW, qTok] at h; try omega
                      · intro h; simp [qL, qA, qW, qTok] at h; try omega
          | B d =>
            rcases d with _ | _ | d'
            · -- D_B0: direct step to (.F, a + 2, b, W')
              have ha_le1 : a = 0 ∨ a = 1 := by
                rcases hval with rfl | ⟨rfl, _⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
              have hStep := tok_D_B0 a b L_below W' Rt
              have hv_next : vSB .F (a + 2) b W' = vSB .D a b (.B 0 :: W') := by
                simp [vSB, vSt]; try omega
              have hphi_next : phiSB .F (a + 2) W' < phi0 := by
                simp [phiSB, phiSt, qW, qTok] at hphi0 ⊢; try omega
              rcases ihPhi (phiSB .F (a + 2) W') hphi_next .F (a + 2) b W' L_below Rt
                  (by omega) le_rfl hb2 (by simp [ValidSB]) hnc with
                hT | ⟨W_out, hS, hSpec⟩
              · exact Or.inl (reachesTarget0_of_stepStar hStep hT)
              · right
                refine ⟨W_out, stepStar_trans hStep hS, ?_⟩
                apply popSpec_of_direct_step hv_next _ _ _ _ hSpec
                · rcases ha_le1 with rfl | rfl <;> simp [qL, qA]
                · intro _
                  rcases ha_le1 with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
                    (simp [countB_W_plus, nbSt, nbAge2]; try omega)
                · intro _
                  rcases ha_le1 with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
                    (simp [pSB, pRet, qA, nbSt, nbAge2]; try omega)
                · intro _ hs0
                  rcases ha_le1 with rfl | rfl
                  · right; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                  · rcases hs0 with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
            · -- D_B1: pushes (0, 0) on top of (a + 1, b)
              simp only [Nat.zero_add] at *
              have ha0 : a = 0 := by
                rcases hval with rfl | ⟨_, W_tmp, h_eq⟩
                · rfl
                · cases h_eq
              subst ha0
              have hStep := tok_D_B1 0 b L_below W' Rt
              have hv_sub : vSB .B 0 0 W' < v0 := by
                dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
              rcases ihV (vSB .B 0 0 W') hv_sub (phiSB .B 0 W') .B 0 0 W'
                  ((1, b) :: L_below) Rt le_rfl le_rfl (by decide) rfl hnc with
                hT1 | ⟨W_mid, hS1, hSpec1⟩
              · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
              · dsimp only [PoppedCfg, ↓reduceIte] at hS1
                have hnc_mid := hSpec1.1
                have hv_m := hSpec1.2.1
                have hq_m := hSpec1.2.2.1
                have hv_next : vSB .C 1 b W_mid = vSB .D 0 b (.B 1 :: W') := by
                  dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                have hphi_next : phiSB .C 1 W_mid < phi0 := by
                  simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                rcases ihPhi (phiSB .C 1 W_mid) hphi_next .C 1 b W_mid L_below Rt
                    (by omega) le_rfl hb2 trivial hnc_mid with
                  hT2 | ⟨W_out, hS2, hSpec2⟩
                · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                · right
                  refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                  apply popSpec_of_subrun_b0 hSpec1 _ _ _ _ (Or.inl rfl) hSpec2
                  · simp [vSB, vSt]; try omega
                  · simp [qL, qA]; try omega
                  · intro _; simp [countB_W_plus, nbSt, nbAge2]; try omega
                  · intro hq1 hq2 hcb1 hdrop
                    rcases hb_cases with rfl | rfl <;>
                      (simp [pPop, pSB, pRet, qL, qA, countB_W_plus, nbSt, nbAge2,
                        countB, qW, qTok] at hq1 hq2 hcb1 hdrop ⊢; try omega)
            · -- D_Bge2_halt: halts in 2 steps!
              exact Or.inl (tok_D_Bge2_halt a b d' L_below W' Rt)
      | F =>
        rcases a with _ | a'
        · dsimp only [ValidSB] at hval; omega
        · rcases W with _ | ⟨t1, W'⟩
          · simp [isClean] at hnc
          · cases t1 with
            | Z =>
 -- F_Z: pushes (0, 0) on top of (a', b)
              have hStep := tok_F_Z a' b L_below W' Rt
              by_cases hc' : isClean W' = true
              · exact Or.inl (reachesTarget0_of_stepStar hStep
                  (clean_exit_RB ((0, 0) :: (a', b) :: L_below) W' Rt hc'))
              · simp only [Bool.not_eq_true] at hc'
                have hv_sub : vSB .B 0 0 W' < v0 := by
                  dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
                rcases ihV (vSB .B 0 0 W') hv_sub (phiSB .B 0 W') .B 0 0 W'
                    ((a', b) :: L_below) Rt le_rfl le_rfl (by decide) rfl hc' with
                  hT1 | ⟨W_mid, hS1, hSpec1⟩
                · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
                · dsimp only [PoppedCfg, ↓reduceIte] at hS1
                  have hnc_mid := hSpec1.1
                  have hv_m := hSpec1.2.1
                  have hq_m := hSpec1.2.2.1
                  have hv_next : vSB .C a' b W_mid = vSB .F (a' + 1) b (.Z :: W') := by
                    dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                  have hphi_next : phiSB .C a' W_mid < phi0 := by
                    simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                  rcases ihPhi (phiSB .C a' W_mid) hphi_next .C a' b W_mid L_below Rt
                      (by omega) le_rfl hb2 trivial hnc_mid with
                    hT2 | ⟨W_out, hS2, hSpec2⟩
                  · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                  · right
                    refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                    apply popSpec_of_subrun_b0 hSpec1 _ _ _ _ (Or.inl rfl) hSpec2
                    · simp [vSB, vSt]; try omega
                    · simp [qL, qA, qW, qTok]; split_ifs <;> omega
                    · intro hq_eq
                      simp only [qL, qA, qW, qTok, Nat.add_zero] at hq_eq
                      have ha1 : a' = 1 := by split_ifs at hq_eq <;> omega
                      subst ha1
                      simp [countB_W_plus, nbSt, nbAge2]; try omega
                    · intro hq1 hq2 hcb1 hdrop
                      have ha1 : a' = 1 := by
                        simp only [qL, qA, qW, qTok, Nat.add_zero] at hq1 hq2
                        split_ifs at hq1 hq2 <;> omega
                      subst ha1
                      rcases hb_cases with rfl | rfl <;>
                        (simp [pPop, pSB, pRet, qL, qA, countB_W_plus, nbSt, nbAge2,
                          countB, qW, qTok] at hq1 hq2 hcb1 hdrop ⊢; try omega)
            | B d =>
              rcases d with _ | _ | d'
              · -- F_B0: pushes (0, 0) in state .D on top of (a' + 1, b)
                have hStep := tok_F_B0 a' b L_below W' Rt
                have hv_sub : vSB .D 0 0 W' < v0 := by
                  dsimp only [vSB, vSt, vW, vTok] at hv0 ⊢; omega
                rcases ihV (vSB .D 0 0 W') hv_sub (phiSB .D 0 W') .D 0 0 W'
                    ((a' + 1, b) :: L_below) Rt le_rfl le_rfl (by decide) (Or.inl rfl) hnc with
                  hT1 | ⟨W_mid, hS1, hSpec1⟩
                · exact Or.inl (reachesTarget0_of_stepStar hStep hT1)
                · dsimp only [PoppedCfg, ↓reduceIte] at hS1
                  have hnc_mid := hSpec1.1
                  have hv_m := hSpec1.2.1
                  have hq_m := hSpec1.2.2.1
                  have hv_next : vSB .C (a' + 1) b W_mid = vSB .F (a' + 1) b (.B 0 :: W') := by
                    dsimp only [vSB, vSt, vW, vTok] at hv_m ⊢; omega
                  have hphi_next : phiSB .C (a' + 1) W_mid < phi0 := by
                    simp [phiSB, phiSt, qL, qA, qW, qTok] at hphi0 hq_m ⊢; try omega
                  rcases ihPhi (phiSB .C (a' + 1) W_mid) hphi_next .C (a' + 1) b W_mid L_below Rt
                      (by omega) le_rfl hb2 trivial hnc_mid with
                    hT2 | ⟨W_out, hS2, hSpec2⟩
                  · exact Or.inl (reachesTarget0_of_stepStar (stepStar_trans hStep hS1) hT2)
                  · right
                    refine ⟨W_out, stepStar_trans hStep (stepStar_trans hS1 hS2), ?_⟩
                    apply popSpec_of_subrun_b0 hSpec1 _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) hSpec2
                    · simp [vSB, vSt]; try omega
                    · simp [qL, qA]; try omega
                    · intro _; simp [countB_W_plus, nbSt, nbAge2]; try omega
                    · intro hq1 hq2 hcb1 hdrop
                      simp only [qL_zero, countB_W_plus, nbSt, nbAge2_zero,
                        Nat.zero_add, Nat.add_zero] at hq1 hcb1
                      simp only [pPop, pSB, pRet, countB_cons_B, qW_cons_B, nbSt,
                        qA_zero, nbAge2_zero,
                        Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hdrop ⊢
                      rw [hcb1, hq1, Nat.add_comm (countB W') 1]
                      omega
              · -- F_B1: direct step to (.C, a' + 1, b, .Z :: W')
                simp only [Nat.zero_add] at *
                have hStep := tok_F_B1 a' b L_below W' Rt
                have hv_next : vSB .C (a' + 1) b (.Z :: W') = vSB .F (a' + 1) b (.B 1 :: W') := by
                  simp [vSB, vSt]; try omega
                have hphi_next : phiSB .C (a' + 1) (.Z :: W') < phi0 := by
                  simp [phiSB, phiSt, qW, qTok] at hphi0 ⊢; try omega
                rcases ihPhi (phiSB .C (a' + 1) (.Z :: W')) hphi_next .C (a' + 1) b (.Z :: W')
                    L_below Rt (by omega) le_rfl hb2 trivial rfl with
                  hT | ⟨W_out, hS, hSpec⟩
                · exact Or.inl (reachesTarget0_of_stepStar hStep hT)
                · right
                  refine ⟨W_out, stepStar_trans hStep hS, ?_⟩
                  apply popSpec_of_direct_step hv_next _ _ _ _ hSpec
                  · simp [qL, qA]
                  · intro _; simp [countB_W_plus, nbSt, nbAge2]; try omega
                  · intro _
                    simp only [pSB, pRet, countB, qW, qTok, nbSt,
                      Nat.mul_one, Nat.add_zero]
                    rw [Nat.add_comm 1 (countB W')]
                    omega
                  · intro _ hs0
                    rcases hs0 with h | ⟨h, _⟩ | ⟨_, ha2⟩ | ⟨h, _⟩ | ⟨_, _, d_tmp, W_tmp, hd1, h_eq⟩
                    · cases h
                    · cases h
                    · have ha1 : a' = 1 := by omega
                      subst ha1
                      right; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                    · cases h
                    · cases h_eq; exact absurd rfl hd1
              · -- F_Bge2: direct step to (.C, a' + 1, b, .B d' :: W'), ΔQ = -2
                rw [show d' + 1 + 1 = d' + 2 from rfl] at *
                have hStep := tok_F_Bge2 a' b d' L_below W' Rt
                by_cases hc' : isClean (.B d' :: W') = true
                · exact Or.inl (reachesTarget0_of_stepStar hStep
                    (clean_exit_C ((a' + 1, b) :: L_below) (.B d' :: W') Rt hc'))
                · simp only [Bool.not_eq_true] at hc'
                  have hv_next : vSB .C (a' + 1) b (.B d' :: W') =
                      vSB .F (a' + 1) b (.B (d' + 2) :: W') := by
                    simp [vSB, vSt]; try omega
                  have hphi_next : phiSB .C (a' + 1) (.B d' :: W') < phi0 := by
                    simp [phiSB, phiSt, qW, qTok] at hphi0 ⊢; try omega
                  rcases ihPhi (phiSB .C (a' + 1) (.B d' :: W')) hphi_next .C (a' + 1) b
                      (.B d' :: W') L_below Rt (by omega) le_rfl hb2 trivial hc' with
                    hT | ⟨W_out, hS, hSpec⟩
                  · exact Or.inl (reachesTarget0_of_stepStar hStep hT)
                  · right
                    refine ⟨W_out, stepStar_trans hStep hS, ?_⟩
                    apply popSpec_of_direct_step hv_next _ _ _ _ hSpec
                    · simp [qL, qA]; try omega
                    · intro h; simp [qL, qA] at h; try omega
                    · intro h; simp [qL, qA] at h; try omega
                    · intro h; simp [qL, qA] at h; try omega

private theorem single_block_run (st : TMode) (a b : ℕ) (W : List Tok) (L_below Rt : List (ℕ × ℕ))
    (hb2 : b < 2) (hval : ValidSB st a W) (hnc : isClean W = false) :
    ReachesTarget0 (evalTok st ((a, b) :: L_below) W Rt) ∨
    ∃ W_out, ((evalTok st ((a, b) :: L_below) W Rt) [target_tm]⊢* PoppedCfg b L_below W_out Rt) ∧
             PopSpec st a b W W_out :=
  single_block_run_aux (vSB st a b W) (phiSB st a W) st a b W L_below Rt le_rfl le_rfl hb2 hval hnc

-- ============================================================================
-- Base Loop (`L = []`) and Full Stack Cleanup (`tok_cleanup`)
-- ============================================================================

private theorem empty_L_loop_aux :
    ∀ (q0 : ℕ) (p0 : ℕ) (W0 : List Tok) (Rt : List (ℕ × ℕ)),
      qW W0 ≤ q0 →
      pRet W0 ≤ p0 →
      ReachesTarget0 (evalTok .C [] W0 Rt) := by
  intro q0
  induction q0 using Nat.strong_induction_on with
  | h q0 ihQ =>
    intro p0
    induction p0 using Nat.strong_induction_on with
    | h p0 ihP =>
      intro W0 Rt hq0 hp0
      by_cases hc : isClean W0 = true
      · exact clean_exit_C [] W0 Rt hc
      · simp only [Bool.not_eq_true] at hc
        have hStep := tok_C_nil W0 Rt
        rcases single_block_run .F 2 0 W0 [] Rt (by decide) (by simp [ValidSB]) hc with
          hT | ⟨W1, hS, hSpec⟩
        · exact reachesTarget0_of_stepStar hStep hT
        · dsimp only [PoppedCfg, ↓reduceIte] at hS
          rcases hSpec with ⟨_, _, hq1, _, heq1⟩
          have hq1' : qW W1 ≤ qW W0 := by simpa [qL, qA] using hq1
          by_cases hq_lt : qW W1 < qW W0
          · exact reachesTarget0_of_stepStar (stepStar_trans hStep hS)
              (ihQ (qW W1) (by omega) (pRet W1) W1 Rt le_rfl le_rfl)
          · have hq_eq : qW W1 = qL 2 0 + qW W0 := by
              have : qW W1 = qW W0 := by omega
              simpa [qL, qA] using this
            rcases heq1 hq_eq with ⟨_, _, hs1⟩
            have hdrop := hs1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            simp [pPop, pSB, qA, nbSt, nbAge2] at hdrop
            have hp_lt : pRet W1 < p0 := by omega
            exact reachesTarget0_of_stepStar (stepStar_trans hStep hS)
              (ihP (pRet W1) hp_lt W1 Rt (by omega) le_rfl)

private theorem empty_L_loop (W0 : List Tok) (Rt : List (ℕ × ℕ)) :
    ReachesTarget0 (evalTok .C [] W0 Rt) :=
  empty_L_loop_aux (qW W0) (pRet W0) W0 Rt le_rfl le_rfl

private theorem stack_pop_all (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, p.2 < 2) (Rt : List (ℕ × ℕ)) :
    (∀ W, isClean W = false → ReachesTarget0 (evalTok .C L W Rt)) ∧
    (∀ W_tail, isClean W_tail = false →
      ReachesTarget0 (evalTok .D (bumpHead L) (.B 0 :: W_tail) Rt)) := by
  induction L with
  | nil =>
    refine ⟨fun W _ => empty_L_loop W Rt, fun W_tail hnc => ?_⟩
    dsimp only [bumpHead]
    rcases single_block_run .D 0 0 (.B 0 :: W_tail) [] Rt (by decide) (Or.inl rfl) hnc with
      hT | ⟨W_out, hS, _⟩
    · exact hT
    · dsimp only [PoppedCfg, ↓reduceIte] at hS
      exact reachesTarget0_of_stepStar hS (empty_L_loop W_out Rt)
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    have hb2 : b < 2 := hL (a, b) List.mem_cons_self
    have hL' : ∀ q ∈ L', q.2 < 2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    rcases ih hL' with ⟨ihC, ihD⟩
    have hb_cases : b = 0 ∨ b = 1 := by omega
    refine ⟨fun W hnc => ?_, fun W_tail hnc => ?_⟩
    · rcases single_block_run .C a b W L' Rt hb2 trivial hnc with
        hT | ⟨W_out, hS, hSpec⟩
      · exact hT
      · rcases hb_cases with rfl | rfl
        · dsimp only [PoppedCfg, ↓reduceIte] at hS
          exact reachesTarget0_of_stepStar hS (ihC W_out hSpec.1)
        · dsimp only [PoppedCfg, Nat.one_ne_zero, ↓reduceIte] at hS
          rcases hSpec.2.2.2.1 rfl with ⟨W_t, rfl⟩
          exact reachesTarget0_of_stepStar hS (ihD W_t hSpec.1)
    · dsimp only [bumpHead]
      have hStep := tok_D_B0 (a + 1) b L' W_tail Rt
      rcases single_block_run .F (a + 3) b W_tail L' Rt hb2 (by simp [ValidSB]) hnc with
        hT | ⟨W_out, hS, hSpec⟩
      · exact reachesTarget0_of_stepStar hStep hT
      · rcases hb_cases with rfl | rfl
        · dsimp only [PoppedCfg, ↓reduceIte] at hS
          exact reachesTarget0_of_stepStar (stepStar_trans hStep hS) (ihC W_out hSpec.1)
        · dsimp only [PoppedCfg, Nat.one_ne_zero, ↓reduceIte] at hS
          rcases hSpec.2.2.2.1 rfl with ⟨W_t, rfl⟩
          exact reachesTarget0_of_stepStar (stepStar_trans hStep hS) (ihD W_t hSpec.1)

private theorem tok_cleanup_entry (L : List (ℕ × ℕ)) (Rt : List (ℕ × ℕ)) :
    ReachesTarget0 (evalTok .C L [.Z] Rt) := by
  have hNorm : evalTok .C L [.Z] Rt = evalTok .C (normL L) [.Z] Rt := by
    dsimp only [evalTok]; rw [encLeft_normL]
  rw [hNorm]
  exact (stack_pop_all (normL L) (normL_snd_lt_two L) Rt).1 [.Z] rfl

-- ============================================================================
-- Local Closures for All 5 Stack Modes (`mode_*_closed`)
-- ============================================================================

private theorem mode_ZB_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ZB L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  refine ⟨cfg_LC L (bumpHead R), ?_, Or.inl ⟨.LC, _, _, rfl⟩⟩
  unfold cfg_ZB cfg_LC
  execute 1

private theorem mode_LC_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_LC L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
  · refine ⟨cfg_RD [(0, 0)] R, ?_, Or.inl ⟨.RD, _, _, rfl⟩⟩
    unfold cfg_LC cfg_RD
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil, zero_cons_default]
    execute 1
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_LC L' ((0, 0) :: R), ?_, Or.inl ⟨.LC, _, _, rfl⟩⟩
      unfold cfg_LC
      rw [hm, hb, encLeft_zero_sep0, encRight_zero]
      execute 2
    · refine ⟨cfg_RD (bumpHead L') ((0, 0) :: R), ?_, Or.inl ⟨.RD, _, _, rfl⟩⟩
      unfold cfg_LC cfg_RD
      rw [hm, hb, encLeft_zero_sep1, encRight_zero]
      execute 3
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_ZB ((0, 0) :: L') R, ?_, Or.inl ⟨.ZB, _, _, rfl⟩⟩
      unfold cfg_LC cfg_ZB
      rw [hm, hb, encLeft_one_sep0, encLeft_zero_sep0]
      exact symRun_open_plus_of_eq (encLeft L') (encRight R) target_tm ⟨some C, .mid [1, 0] 1 []⟩
        ⟨some B, .mid [1, 0] 0 []⟩ 7
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headLeft_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
    · refine ⟨cfg_ZB ((0, 1) :: L') R, ?_, Or.inl ⟨.ZB, _, _, rfl⟩⟩
      unfold cfg_LC cfg_ZB
      rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep1]
      exact symRun_open_plus_of_eq (encLeft L') (encRight R) target_tm ⟨some C, .mid [1, 0, 0] 1 []⟩
        ⟨some B, .mid [1, 0, 0] 0 []⟩ 7
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headLeft_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
  · refine ⟨cfg_RB ((0, 0) :: (a, b) :: L') R, ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
    unfold cfg_LC cfg_RB
    rw [encLeft_succ (a + 1) b L', encLeft_succ a b L', encLeft_zero_sep0,
      encLeft_cons_head_tail a b L']
    exact symRun_open_plus_of_eq ((encLeft ((a, b) :: L')).tail) (encRight R) target_tm
      ⟨some C, .mid [1, 1] 1 []⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 6
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headLeft_cons])
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl

private theorem mode_ZD_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ZD L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | d, bR⟩, R'⟩
  · refine ⟨cfg_RB ((0, 0) :: L) [], ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
    unfold cfg_ZD cfg_RB
    rw [encRight_nil, encLeft_zero_sep0]
    exact symRun_blankR_plus_of_eq (encLeft L) target_tm ⟨some D, .mid [] 0 []⟩
      ⟨some B, .mid [1, 0] 0 []⟩ 5
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil])
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.head_default, ListBlank.tail_default]; rfl) rfl
  · refine ⟨cfg_RD ((0, 1) :: L) R', ?_, Or.inl ⟨.RD, _, _, rfl⟩⟩
    unfold cfg_ZD cfg_RD
    rw [encRight_mod1 0 bR R', encRight_zero, encLeft_zero_sep1]
    execute 3
  · refine ⟨cfg_RB ((0, 0) :: bumpHead (bumpHead L)) R', ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
    unfold cfg_ZD cfg_RB
    rw [encRight_mod1 1 bR R', encRight_one, encLeft_zero_sep0]
    exact symRun_open_plus_of_eq (encLeft L) (encRight R') target_tm ⟨some D, .mid [] 0 [1, 1, 0]⟩
      ⟨some B, .rightHead [1, 0, 1, 1]⟩ 9
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil])
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ← encLeft_cons_one]) rfl
  · refine ⟨cfg_RD (bumpHead L) ((0, 0) :: (d, 0) :: R'), ?_, Or.inl ⟨.RD, _, _, rfl⟩⟩
    unfold cfg_ZD cfg_RD
    rw [encRight_mod1 (d + 2) bR R', encRight_succ (d + 1) 0 R', encRight_succ d 0 R',
      encRight_zero]
    rcases d with _ | d'
    · rw [encRight_zero]; execute 5
    · rw [encRight_succ]; execute 5

private theorem mode_RD_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_RD L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | d, bR⟩, R'⟩
  · refine ⟨cfg_RB ((0, 0) :: L) [], ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
    unfold cfg_RD cfg_RB
    rw [encRight_nil, encLeft_zero_sep0]
    exact symRun_blankR_plus_of_eq (encLeft L) target_tm ⟨some D, .mid [] 0 []⟩
      ⟨some B, .mid [1, 0] 0 []⟩ 5
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
            ListBlank.tail_default]; rfl)
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default]; rfl) rfl
  · rcases R' with _ | ⟨⟨_ | _ | d2, bR2⟩, R''⟩
    · refine ⟨cfg_RB ((0, 0) :: bumpHead L) [], ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
      unfold cfg_RD cfg_RB
      rw [encRight_mod1 0 bR [], encRight_zero, encRight_nil, encLeft_zero_sep0]
      execute 5
    · refine ⟨cfg_RD ((0, 0) :: bumpHead (bumpHead L)) R'', ?_, Or.inl ⟨.RD, _, _, rfl⟩⟩
      unfold cfg_RD
      rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 0 bR2 R'', encRight_zero,
        encLeft_zero_sep0]
      execute 4
    · rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · have h1 : (cfg_RD [] ((0, bR) :: (1, bR2) :: R'')) [target_tm]⊢⁺
            (evalTok .C [(1, 0)] [.Z] R'') := by
          unfold cfg_RD; dsimp only [evalTok, encTok_Z, encTok_nil]
          rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 1 bR2 R'', encRight_one,
            encLeft_nil, encLeft_one_sep0, encLeft_nil, zero_cons_default]
          execute 5
        exact stepPlus_of_stepPlus_reachesTarget0 h1 (tok_cleanup_entry [(1, 0)] R'')
      · refine ⟨cfg_ZB ((0, 0) :: (0, 0) :: (a, b) :: L') R'', ?_, Or.inl ⟨.ZB, _, _, rfl⟩⟩
        unfold cfg_RD cfg_ZB
        rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 1 bR2 R'', encRight_one,
          encLeft_zero_sep0, encLeft_zero_sep0, encLeft_mod2 a b L']
        rcases a with _ | a'
        · rcases mod2_cases b with hb | hb
          · rw [hb, encLeft_zero_sep0];
              exact symRun_open_plus_of_eq (encLeft L') (encRight R'') target_tm
                ⟨some D, .mid [1, 0] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
          · rw [hb, encLeft_zero_sep1];
              exact symRun_open_plus_of_eq (encLeft L') (encRight R'') target_tm
                ⟨some D, .mid [1, 0, 0] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0, 0] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
        · rcases mod2_cases b with hb | hb
          · rw [hb, encLeft_succ a' 0 L'];
              exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L')) (encRight R'') target_tm
                ⟨some D, .mid [1] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
          · rw [hb, encLeft_succ a' 1 L'];
              exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L')) (encRight R'') target_tm
                ⟨some D, .mid [1] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
    · refine
        ⟨cfg_LC (bumpHead (bumpHead L)) ((0, 0) :: (d2, 0) :: R''), ?_, Or.inl ⟨.LC, _, _, rfl⟩⟩
      unfold cfg_RD cfg_LC
      rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 (d2 + 2) bR2 R'',
        encRight_succ (d2 + 1) 0 R'', encRight_succ d2 0 R'', encRight_zero]
      rcases d2 with _ | d2'
      · rw [encRight_zero]; execute 5
      · rw [encRight_succ]; execute 5
  · refine ⟨cfg_RB ((0, 0) :: bumpHead L) R', ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
    unfold cfg_RD cfg_RB
    rw [encRight_mod1 1 bR R', encRight_one, encLeft_zero_sep0]
    execute 3
  · refine ⟨((0 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{A}}>
        (encRight ((d, 0) :: R')), ?_, Or.inr ?_⟩
    · unfold cfg_RD
      rw [encRight_mod1 (d + 2) bR R', encRight_succ (d + 1) 0 R', encRight_succ d 0 R']
      execute 2
    · rcases d with _ | d'
      · rw [encRight_zero]; simp [step, target_tm, A, Turing.ListBlank.head_cons]
      · rw [encRight_succ]; simp [step, target_tm, A, Turing.ListBlank.head_cons]

private theorem mode_RB_closed (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_RB L R) [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨_ | _ | _ | d, bR⟩, R'⟩
  · refine ⟨cfg_LC L [(0, 0)], ?_, Or.inl ⟨.LC, _, _, rfl⟩⟩
    unfold cfg_RB cfg_LC
    rw [encRight_nil, encRight_zero, encRight_nil, zero_cons_default]
    execute 1
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_ZB [(0, 0)] R', ?_, Or.inl ⟨.ZB, _, _, rfl⟩⟩
      unfold cfg_RB cfg_ZB
      rw [encLeft_nil, encRight_mod1 0 bR R', encRight_zero,
        encLeft_zero_sep0, encLeft_nil, zero_cons_default]
      exact symRun_blankL_plus_of_eq (encRight R') target_tm ⟨some B, .mid [] 1 [0]⟩
        ⟨some B, .mid [1] 0 []⟩ 6
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
    · refine ⟨cfg_RB ((0, 0) :: (a, b) :: L') R', ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
      unfold cfg_RB
      rw [encRight_mod1 0 bR R', encRight_zero, encLeft_zero_sep0, encLeft_mod2 a b L']
      rcases a with _ | a'
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_zero_sep0];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 0] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1, 0]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_zero_sep1];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 0, 0] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1, 0, 0]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_succ a' 0 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_succ a' 1 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_RB [(0, 0)] ((0, 0) :: R'), ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
      unfold cfg_RB
      rw [encLeft_nil, encRight_mod1 1 bR R', encRight_one,
        encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_zero]
      exact symRun_blankL_plus_of_eq (encRight R') target_tm ⟨some B, .mid [] 1 [1, 0]⟩
        ⟨some B, .mid [1] 1 [0]⟩ 6
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · refine ⟨cfg_RD ((0, 0) :: (a + 1, b) :: L') R', ?_, Or.inl ⟨.RD, _, _, rfl⟩⟩
      unfold cfg_RB cfg_RD
      rw [encRight_mod1 1 bR R', encRight_one, encLeft_zero_sep0, encLeft_succ a b L',
        encLeft_cons_head_tail a b L']
      execute 5
  · rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · refine ⟨cfg_RB [(0, 0)] ((1, 0) :: R'), ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
      unfold cfg_RB
      rw [encLeft_nil, encRight_mod1 2 bR R', encRight_two,
        encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_one]
      exact symRun_blankL_plus_of_eq (encRight R') target_tm ⟨some B, .mid [] 1 [1, 1, 0]⟩
        ⟨some B, .mid [1] 1 [1, 0]⟩ 6
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · -- Non-local token cleanup entry: L = (0, b) :: L', R = (2, bR) :: R'
      have h1 : (cfg_RB ((0, b) :: L') ((2, bR) :: R')) [target_tm]⊢⁺
          (evalTok .C ((1, b % 2) :: L') [.Z] R') := by
        unfold cfg_RB; dsimp only [evalTok, encTok_Z, encTok_nil]
        rw [encLeft_mod2 0 b L', encRight_mod1 2 bR R', encRight_two]
        rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_zero_sep0, encLeft_one_sep0];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 0] 1 [1, 1, 0]⟩ ⟨some C, .mid [1, 0] 1 [1, 0, 0]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headLeft_cons]) rfl
        · rw [hb, encLeft_zero_sep1, encLeft_one_sep1];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 0, 0] 1 [1, 1, 0]⟩ ⟨some C, .mid [1, 0, 0] 1 [1, 0, 0]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil, eval_headLeft_cons]) rfl
      exact stepPlus_of_stepPlus_reachesTarget0 h1 (tok_cleanup_entry ((1, b % 2) :: L') R')
    · refine ⟨cfg_ZB ((0, 0) :: (0, 0) :: (a, b) :: L') R', ?_, Or.inl ⟨.ZB, _, _, rfl⟩⟩
      unfold cfg_RB cfg_ZB
      rw [encLeft_succ a b L', encRight_mod1 2 bR R', encRight_two,
        encLeft_zero_sep0, encLeft_zero_sep0, encLeft_mod2 a b L']
      rcases a with _ | a'
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_zero_sep0];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 1, 0] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_zero_sep1];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 1, 0, 0] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0, 0] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_succ a' 0 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1, 1] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_succ a' 1 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1, 1] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_RB [(0, 0)] ((d + 2, 0) :: R'), ?_, Or.inl ⟨.RB, _, _, rfl⟩⟩
      unfold cfg_RB
      rw [encLeft_nil, encRight_mod1 (d + 3) bR R', encRight_succ (d + 2) 0 R',
        encRight_succ (d + 1) 0 R', encRight_succ d 0 R',
        encLeft_zero_sep0, encLeft_nil, zero_cons_default]
      rcases d with _ | d'
      · rw [encRight_zero]; exact symRun_blankL_plus_of_eq (encRight R') target_tm
          ⟨some B, .mid [] 1 [1, 1, 1, 0]⟩ ⟨some B, .mid [1] 1 [1, 1, 0]⟩ 6
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons])
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
      · rw [encRight_succ]; exact symRun_blankL_plus_of_eq (encRight ((d', 0) :: R')) target_tm
          ⟨some B, .mid [] 1 [1, 1, 1]⟩ ⟨some B, .mid [1] 1 [1, 1]⟩ 6
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons])
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
    · refine ⟨cfg_LC ((a + 1, b) :: L') ((0, 0) :: (d, 0) :: R'), ?_, Or.inl ⟨.LC, _, _, rfl⟩⟩
      unfold cfg_RB cfg_LC
      rw [encRight_mod1 (d + 3) bR R', encRight_succ (d + 2) 0 R',
        encRight_succ (d + 1) 0 R', encRight_succ d 0 R',
        encLeft_succ a b L', encRight_zero, encLeft_cons_head_tail a b L']
      rcases d with _ | d'
      · rw [encRight_zero];
          exact symRun_open_plus_of_eq ((encLeft ((a, b) :: L')).tail) (encRight R') target_tm
            ⟨some B, .mid [1] 1 [1, 1, 1, 0]⟩ ⟨some C, .mid [1] 1 [1, 0, 1, 0]⟩ 5
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, eval_headRight_cons])
                    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headLeft_cons]) rfl
      · rw [encRight_succ];
          exact symRun_open_plus_of_eq ((encLeft ((a, b) :: L')).tail) (encRight ((d',
            0) :: R')) target_tm ⟨some B, .mid [1] 1 [1, 1, 1]⟩ ⟨some C, .mid [1] 1 [1, 0, 1]⟩ 5
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, eval_headRight_cons])
                    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headLeft_cons]) rfl

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  cases m with
  | LC => exact mode_LC_closed L R
  | ZB => exact mode_ZB_closed L R
  | ZD => exact mode_ZD_closed L R
  | RB => exact mode_RB_closed L R
  | RD => exact mode_RD_closed L R

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.ZB, [(0, 0), (0, 0), (2, 0)], [], ?_, by decide, ⟨(2, 0), by simp, by decide⟩⟩
  dsimp only [evalStackCfg]
  rw [init_nil]
  unfold cfg_ZB
  rw [encLeft_zero_sep0, encLeft_zero_sep0, encLeft_two_sep0, encLeft_nil, encRight_nil]
  exact symRun_blank_plus_of_eq target_tm ⟨some A, .mid [] 0 []⟩
    ⟨some B, .mid [1, 0, 1, 0, 1, 1, 1] 0 []⟩ 14
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil])
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            ListBlank.cons_zero_default]) rfl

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
  · rw [encRight_mod1, encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h
      simp at h2
    · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

private theorem valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m
  cases m with
  | LC => exact ⟨C, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | ZB => exact ⟨B, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | ZD => exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | RB => exact ⟨B, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | RD => exact ⟨D, .id [], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

-- ============================================================================
-- Multi-Step Contractions, Return-Mode Non-Halting Closures & ValidStack473
-- ============================================================================

private def push00_473 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, S => S
  | k + 1, S => (0, 0) :: push00_473 k S

private def push10_473 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | k + 1, L => (1, 0) :: push10_473 k L

private def iterBump00_473 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | k + 1, R => iterBump00_473 k ((0, 0) :: bumpHead R)

private theorem push00_473_succ_right (k : ℕ) (S : List (ℕ × ℕ)) :
    push00_473 k ((0, 0) :: S) = (0, 0) :: push00_473 k S := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [push00_473, ih]

private theorem step_ZB (L R : List (ℕ × ℕ)) :
    (cfg_ZB L R) [target_tm]⊢⁺ cfg_LC L (bumpHead R) := by
  unfold cfg_ZB cfg_LC
  execute 1

private theorem step_LC_zero_s0 (L R : List (ℕ × ℕ)) :
    (cfg_LC ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_LC L ((0, 0) :: R) := by
  unfold cfg_LC
  rw [encLeft_zero_sep0, encRight_zero]
  execute 2

private theorem drain_LC_zeros (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_LC (push00_473 (k + 1) L) R) [target_tm]⊢⁺
    cfg_LC L (push00_473 (k + 1) R) := by
  induction k with
  | zero =>
    intro L R
    simp only [push00_473]
    exact step_LC_zero_s0 L R
  | succ k ih =>
    intro L R
    simp only [push00_473]
    have h1 := step_LC_zero_s0 (push00_473 (k + 1) L) R
    have h2 := ih L ((0, 0) :: R)
    rw [push00_473_succ_right (k + 1) R] at h2
    exact stepPlus_trans h1 h2

private theorem step_LC_one_s0 (L R : List (ℕ × ℕ)) :
    (cfg_LC ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_ZB ((0, 0) :: L) R := by
  unfold cfg_LC cfg_ZB
  rw [encLeft_one_sep0, encLeft_zero_sep0]
  exact symRun_open_plus_of_eq (encLeft L) (encRight R) target_tm ⟨some C, .mid [1, 0] 1 []⟩
    ⟨some B, .mid [1, 0] 0 []⟩ 7
      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
          eval_headLeft_cons])
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                ListBlank.append_nil]) rfl

private theorem step_LC_one_s0_sweep (L R : List (ℕ × ℕ)) :
    (cfg_LC ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_LC L ((0, 0) :: bumpHead R) :=
  stepPlus_trans (stepPlus_trans (step_LC_one_s0 L R) (step_ZB ((0, 0) :: L) R))
    (step_LC_zero_s0 L (bumpHead R))

private theorem drain_LC_ones_s0 (k : ℕ) : ∀ (L R : List (ℕ × ℕ)),
    (cfg_LC (push10_473 (k + 1) L) R) [target_tm]⊢⁺
    cfg_LC L (iterBump00_473 (k + 1) R) := by
  induction k with
  | zero =>
    intro L R
    simp only [push10_473, iterBump00_473]
    exact step_LC_one_s0_sweep L R
  | succ k ih =>
    intro L R
    simp only [push10_473, iterBump00_473]
    exact stepPlus_trans (step_LC_one_s0_sweep (push10_473 (k + 1) L) R)
      (ih L ((0, 0) :: bumpHead R))

private theorem step_RB_cons_zero (a b : ℕ) (L R : List (ℕ × ℕ)) :
    (cfg_RB ((a, b) :: L) ((0, 0) :: R)) [target_tm]⊢⁺
    cfg_RB ((0, 0) :: (a, b) :: L) R := by
  unfold cfg_RB
  rw [encRight_zero R, encLeft_zero_sep0, encLeft_mod2 a b L]
  rcases a with _ | a'
  · rcases mod2_cases b with hb | hb
    · rw [hb, encLeft_zero_sep0]; exact symRun_open_plus_of_eq (encLeft L) (encRight R) target_tm
        ⟨some B, .mid [1, 0] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1, 0]⟩ 5
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
    · rw [hb, encLeft_zero_sep1]; exact symRun_open_plus_of_eq (encLeft L) (encRight R) target_tm
        ⟨some B, .mid [1, 0, 0] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1, 0, 0]⟩ 5
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
  · rcases mod2_cases b with hb | hb
    · rw [hb, encLeft_succ a' 0 L];
        exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L)) (encRight R) target_tm
          ⟨some B, .mid [1] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 5
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons])
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil]) rfl
    · rw [hb, encLeft_succ a' 1 L];
        exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L)) (encRight R) target_tm
          ⟨some B, .mid [1] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 5
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons])
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil]) rfl

private theorem drain_RB_zeros (k : ℕ) : ∀ (a b : ℕ) (L R : List (ℕ × ℕ)),
    (cfg_RB ((a, b) :: L) (push00_473 (k + 1) R)) [target_tm]⊢⁺
    cfg_RB (push00_473 (k + 1) ((a, b) :: L)) R := by
  induction k with
  | zero =>
    intro a b L R
    simp only [push00_473]
    exact step_RB_cons_zero a b L R
  | succ k ih =>
    intro a b L R
    have h1 : push00_473 (k + 1 + 1) R = (0, 0) :: push00_473 (k + 1) R := rfl
    rw [h1]
    have hstep1 := step_RB_cons_zero a b L (push00_473 (k + 1) R)
    have hstep2 := ih 0 0 ((a, b) :: L) R
    rw [push00_473_succ_right (k + 1) ((a, b) :: L)] at hstep2
    exact stepPlus_trans hstep1 hstep2

private theorem mode_ZB_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ZB L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' :=
  ⟨cfg_LC L (bumpHead R), step_ZB L R, ⟨.LC, L, bumpHead R, rfl⟩⟩

private theorem mode_LC_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_LC L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases L with _ | ⟨⟨_ | _ | a, b⟩, L'⟩
  · refine ⟨cfg_RD [(0, 0)] R, ?_, ⟨.RD, [(0, 0)], R, rfl⟩⟩
    unfold cfg_LC cfg_RD
    rw [encLeft_nil, encLeft_zero_sep0, encLeft_nil, zero_cons_default]
    execute 1
  · have hm := encLeft_mod2 0 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_LC L' ((0, 0) :: R), ?_, ⟨.LC, L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_LC
      rw [hm, hb, encLeft_zero_sep0, encRight_zero]
      execute 2
    · refine ⟨cfg_RD (bumpHead L') ((0, 0) :: R), ?_, ⟨.RD, bumpHead L', (0, 0) :: R, rfl⟩⟩
      unfold cfg_LC cfg_RD
      rw [hm, hb, encLeft_zero_sep1, encRight_zero]
      execute 3
  · have hm := encLeft_mod2 1 b L'
    rcases mod2_cases b with hb | hb
    · refine ⟨cfg_ZB ((0, 0) :: L') R, ?_, ⟨.ZB, (0, 0) :: L', R, rfl⟩⟩
      unfold cfg_LC cfg_ZB
      rw [hm, hb, encLeft_one_sep0, encLeft_zero_sep0]
      exact symRun_open_plus_of_eq (encLeft L') (encRight R) target_tm ⟨some C, .mid [1, 0] 1 []⟩
        ⟨some B, .mid [1, 0] 0 []⟩ 7
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headLeft_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
    · refine ⟨cfg_ZB ((0, 1) :: L') R, ?_, ⟨.ZB, (0, 1) :: L', R, rfl⟩⟩
      unfold cfg_LC cfg_ZB
      rw [hm, hb, encLeft_one_sep1, encLeft_zero_sep1]
      exact symRun_open_plus_of_eq (encLeft L') (encRight R) target_tm ⟨some C, .mid [1, 0, 0] 1 []⟩
        ⟨some B, .mid [1, 0, 0] 0 []⟩ 7
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headLeft_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
  · refine ⟨cfg_RB ((0, 0) :: (a, b) :: L') R, ?_, ⟨.RB, (0, 0) :: (a, b) :: L', R, rfl⟩⟩
    unfold cfg_LC cfg_RB
    rw [encLeft_succ (a + 1) b L', encLeft_succ a b L', encLeft_zero_sep0,
      encLeft_cons_head_tail a b L']
    exact symRun_open_plus_of_eq ((encLeft ((a, b) :: L')).tail) (encRight R) target_tm
      ⟨some C, .mid [1, 1] 1 []⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 6
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
            eval_headLeft_cons])
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil]) rfl

private theorem mode_ZD_nonhalting (L R : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_ZD L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | _ | d, bR⟩, R'⟩
  · refine ⟨cfg_RB ((0, 0) :: L) [], ?_, ⟨.RB, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_ZD cfg_RB
    rw [encRight_nil, encLeft_zero_sep0]
    exact symRun_blankR_plus_of_eq (encLeft L) target_tm ⟨some D, .mid [] 0 []⟩
      ⟨some B, .mid [1, 0] 0 []⟩ 5
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil])
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.head_default, ListBlank.tail_default]; rfl) rfl
  · refine ⟨cfg_RD ((0, 1) :: L) R', ?_, ⟨.RD, (0, 1) :: L, R', rfl⟩⟩
    unfold cfg_ZD cfg_RD
    rw [encRight_mod1 0 bR R', encRight_zero, encLeft_zero_sep1]
    execute 3
  · refine
      ⟨cfg_RB ((0, 0) :: bumpHead (bumpHead L)) R', ?_,
        ⟨.RB, (0, 0) :: bumpHead (bumpHead L), R', rfl⟩⟩
    unfold cfg_ZD cfg_RB
    rw [encRight_mod1 1 bR R', encRight_one, encLeft_zero_sep0]
    exact symRun_open_plus_of_eq (encLeft L) (encRight R') target_tm ⟨some D, .mid [] 0 [1, 1, 0]⟩
      ⟨some B, .rightHead [1, 0, 1, 1]⟩ 9
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil])
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ← encLeft_cons_one]) rfl
  · refine
      ⟨cfg_RD (bumpHead L) ((0, 0) :: (d, 0) :: R'), ?_,
        ⟨.RD, bumpHead L, (0, 0) :: (d, 0) :: R', rfl⟩⟩
    unfold cfg_ZD cfg_RD
    rw [encRight_mod1 (d + 2) bR R', encRight_succ (d + 1) 0 R', encRight_succ d 0 R',
      encRight_zero]
    rcases d with _ | d'
    · rw [encRight_zero]; execute 5
    · rw [encRight_succ]; execute 5

private def SafeRB473 (L R : List (ℕ × ℕ)) : Prop :=
  ∀ b L' bR R', L = (0, b) :: L' → R ≠ (2, bR) :: R'

private theorem mode_RB_safe_nonhalting (L R : List (ℕ × ℕ)) (h : SafeRB473 L R) :
    ∃ cfg', ((cfg_RB L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | _ | _ | d, bR⟩, R'⟩
  · refine ⟨cfg_LC L [(0, 0)], ?_, ⟨.LC, L, [(0, 0)], rfl⟩⟩
    unfold cfg_RB cfg_LC
    rw [encRight_nil, encRight_zero, encRight_nil, zero_cons_default]
    execute 1
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_ZB [(0, 0)] R', ?_, ⟨.ZB, [(0, 0)], R', rfl⟩⟩
      unfold cfg_RB cfg_ZB
      rw [encLeft_nil, encRight_mod1 0 bR R', encRight_zero,
        encLeft_zero_sep0, encLeft_nil, zero_cons_default]
      exact symRun_blankL_plus_of_eq (encRight R') target_tm ⟨some B, .mid [] 1 [0]⟩
        ⟨some B, .mid [1] 0 []⟩ 6
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil]) rfl
    · refine ⟨cfg_RB ((0, 0) :: (a, b) :: L') R', ?_, ⟨.RB, (0, 0) :: (a, b) :: L', R', rfl⟩⟩
      unfold cfg_RB
      rw [encRight_mod1 0 bR R', encRight_zero, encLeft_zero_sep0, encLeft_mod2 a b L']
      rcases a with _ | a'
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_zero_sep0];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 0] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1, 0]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_zero_sep1];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 0, 0] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1, 0, 0]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_succ a' 0 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_succ a' 1 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1] 1 [0]⟩ ⟨some B, .rightHead [1, 0, 1]⟩ 5
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_RB [(0, 0)] ((0, 0) :: R'), ?_, ⟨.RB, [(0, 0)], (0, 0) :: R', rfl⟩⟩
      unfold cfg_RB
      rw [encLeft_nil, encRight_mod1 1 bR R', encRight_one,
        encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_zero]
      exact symRun_blankL_plus_of_eq (encRight R') target_tm ⟨some B, .mid [] 1 [1, 0]⟩
        ⟨some B, .mid [1] 1 [0]⟩ 6
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · refine
        ⟨cfg_RD ((0, 0) :: (a + 1, b) :: L') R', ?_, ⟨.RD, (0, 0) :: (a + 1, b) :: L', R', rfl⟩⟩
      unfold cfg_RB cfg_RD
      rw [encRight_mod1 1 bR R', encRight_one, encLeft_zero_sep0, encLeft_succ a b L',
        encLeft_cons_head_tail a b L']
      execute 5
  · rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
    · refine ⟨cfg_RB [(0, 0)] ((1, 0) :: R'), ?_, ⟨.RB, [(0, 0)], (1, 0) :: R', rfl⟩⟩
      unfold cfg_RB
      rw [encLeft_nil, encRight_mod1 2 bR R', encRight_two,
        encLeft_zero_sep0, encLeft_nil, zero_cons_default, encRight_one]
      exact symRun_blankL_plus_of_eq (encRight R') target_tm ⟨some B, .mid [] 1 [1, 1, 0]⟩
        ⟨some B, .mid [1] 1 [1, 0]⟩ 6
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              eval_headRight_cons])
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons]) rfl
    · exact False.elim (h b L' bR R' rfl rfl)
    · refine
        ⟨cfg_ZB ((0, 0) :: (0, 0) :: (a, b) :: L') R', ?_,
          ⟨.ZB, (0, 0) :: (0, 0) :: (a, b) :: L', R', rfl⟩⟩
      unfold cfg_RB cfg_ZB
      rw [encLeft_succ a b L', encRight_mod1 2 bR R', encRight_two,
        encLeft_zero_sep0, encLeft_zero_sep0, encLeft_mod2 a b L']
      rcases a with _ | a'
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_zero_sep0];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 1, 0] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_zero_sep1];
            exact symRun_open_plus_of_eq (encLeft L') (encRight R') target_tm
              ⟨some B, .mid [1, 1, 0, 0] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0, 0] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
      · rcases mod2_cases b with hb | hb
        · rw [hb, encLeft_succ a' 0 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1, 1] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
        · rw [hb, encLeft_succ a' 1 L'];
            exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L')) (encRight R') target_tm
              ⟨some B, .mid [1, 1] 1 [1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 18
                (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                    ListBlank.append_nil, eval_headRight_cons])
                      (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                          ListBlank.append_nil]) rfl
  · rcases L with _ | ⟨⟨a, b⟩, L'⟩
    · refine ⟨cfg_RB [(0, 0)] ((d + 2, 0) :: R'), ?_, ⟨.RB, [(0, 0)], (d + 2, 0) :: R', rfl⟩⟩
      unfold cfg_RB
      rw [encLeft_nil, encRight_mod1 (d + 3) bR R', encRight_succ (d + 2) 0 R',
        encRight_succ (d + 1) 0 R', encRight_succ d 0 R',
        encLeft_zero_sep0, encLeft_nil, zero_cons_default]
      rcases d with _ | d'
      · rw [encRight_zero]; exact symRun_blankL_plus_of_eq (encRight R') target_tm
          ⟨some B, .mid [] 1 [1, 1, 1, 0]⟩ ⟨some B, .mid [1] 1 [1, 1, 0]⟩ 6
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons])
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
      · rw [encRight_succ]; exact symRun_blankL_plus_of_eq (encRight ((d', 0) :: R')) target_tm
          ⟨some B, .mid [] 1 [1, 1, 1]⟩ ⟨some B, .mid [1] 1 [1, 1]⟩ 6
            (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
                eval_headRight_cons])
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons]) rfl
    · refine
        ⟨cfg_LC ((a + 1, b) :: L') ((0, 0) :: (d, 0) :: R'), ?_,
          ⟨.LC, (a + 1, b) :: L', (0, 0) :: (d, 0) :: R', rfl⟩⟩
      unfold cfg_RB cfg_LC
      rw [encRight_mod1 (d + 3) bR R', encRight_succ (d + 2) 0 R',
        encRight_succ (d + 1) 0 R', encRight_succ d 0 R',
        encLeft_succ a b L', encRight_zero, encLeft_cons_head_tail a b L']
      rcases d with _ | d'
      · rw [encRight_zero];
          exact symRun_open_plus_of_eq ((encLeft ((a, b) :: L')).tail) (encRight R') target_tm
            ⟨some B, .mid [1] 1 [1, 1, 1, 0]⟩ ⟨some C, .mid [1] 1 [1, 0, 1, 0]⟩ 5
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, eval_headRight_cons])
                    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headLeft_cons]) rfl
      · rw [encRight_succ];
          exact symRun_open_plus_of_eq ((encLeft ((a, b) :: L')).tail) (encRight ((d',
            0) :: R')) target_tm ⟨some B, .mid [1] 1 [1, 1, 1]⟩ ⟨some C, .mid [1] 1 [1, 0, 1]⟩ 5
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, eval_headRight_cons])
                    (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                        ListBlank.append_nil, eval_headLeft_cons]) rfl

private def AllSep2_473 (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, p.2 < 2

private def AllSep1_473 (R : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ R, p.2 < 1

private def normR473 : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.map (fun p => (p.1, p.2 % 1))

private theorem encRight_normR473 (R : List (ℕ × ℕ)) : encRight (normR473 R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, b % 1) :: normR473 R') = encRight ((d, b) :: R')
    simp only [encRight_cons, Nat.mod_mod, ih]

private theorem evalStackCfg_norm473 (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (normL L) (normR473 R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, cfg_LC, cfg_ZB, cfg_ZD, cfg_RB, cfg_RD,
    encLeft_normL, encRight_normR473]

private theorem allSep2_normL473 (L : List (ℕ × ℕ)) : AllSep2_473 (normL L) :=
  normL_snd_lt_two L

private theorem allSep1_normR473 (R : List (ℕ × ℕ)) : AllSep1_473 (normR473 R) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact Nat.mod_lt q.2 (by decide)

private def ValidStack473 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R ∧ AllSep2_473 L ∧ AllSep1_473 R

private theorem validStack473_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack473 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, rfl, _, _⟩
  exact ⟨m, L, R, rfl⟩

private theorem isInStackSystem_to_validStack473 (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem
  cfg) :
    ValidStack473 cfg := by
  rcases h with ⟨m, L, R, rfl⟩
  exact ⟨m, normL L, normR473 R, (evalStackCfg_norm473 m L R).symm,
    allSep2_normL473 L, allSep1_normR473 R⟩

private theorem init_reaches_validStack473 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack473 cfg₀ := by
  obtain ⟨m, L, R, hstep, _⟩ := init_reaches_stack_system
  exact ⟨_, hstep, isInStackSystem_to_validStack473 _ ⟨m, L, R, rfl⟩⟩

private theorem validStack473_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack473 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack473 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hmem | hhalt⟩ := stack_system_closed cfg (validStack473_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl (isInStackSystem_to_validStack473 cfg' hmem)⟩
  · exact ⟨cfg', hstep, Or.inr hhalt⟩

private def SafeRD473 (L R : List (ℕ × ℕ)) : Prop :=
  (∀ d bR R', R ≠ (d + 2, bR) :: R') ∧
  (L = [] → ∀ bR bR2 R'', R ≠ (0, bR) :: (1, bR2) :: R'')

private theorem mode_RD_safe_nonhalting (L R : List (ℕ × ℕ)) (h : SafeRD473 L R) :
    ∃ cfg', ((cfg_RD L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases R with _ | ⟨⟨_ | _ | d, bR⟩, R'⟩
  · refine ⟨cfg_RB ((0, 0) :: L) [], ?_, ⟨.RB, (0, 0) :: L, [], rfl⟩⟩
    unfold cfg_RD cfg_RB
    rw [encRight_nil, encLeft_zero_sep0]
    exact symRun_blankR_plus_of_eq (encLeft L) target_tm ⟨some D, .mid [] 0 []⟩
      ⟨some B, .mid [1, 0] 0 []⟩ 5
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
            ListBlank.tail_default]; rfl)
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default]; rfl) rfl
  · rcases R' with _ | ⟨⟨_ | _ | d2, bR2⟩, R''⟩
    · refine ⟨cfg_RB ((0, 0) :: bumpHead L) [], ?_, ⟨.RB, (0, 0) :: bumpHead L, [], rfl⟩⟩
      unfold cfg_RD cfg_RB
      rw [encRight_mod1 0 bR [], encRight_zero, encRight_nil, encLeft_zero_sep0]
      execute 5
    · refine ⟨cfg_RD ((0, 0) :: bumpHead (bumpHead L)) R'', ?_,
        ⟨.RD, (0, 0) :: bumpHead (bumpHead L), R'', rfl⟩⟩
      unfold cfg_RD
      rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 0 bR2 R'', encRight_zero,
        encLeft_zero_sep0]
      execute 4
    · rcases L with _ | ⟨⟨a, b⟩, L'⟩
      · exact False.elim (h.2 rfl bR bR2 R'' rfl)
      · refine ⟨cfg_ZB ((0, 0) :: (0, 0) :: (a, b) :: L') R'', ?_,
          ⟨.ZB, (0, 0) :: (0, 0) :: (a, b) :: L', R'', rfl⟩⟩
        unfold cfg_RD cfg_ZB
        rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 1 bR2 R'', encRight_one,
          encLeft_zero_sep0, encLeft_zero_sep0, encLeft_mod2 a b L']
        rcases a with _ | a'
        · rcases mod2_cases b with hb | hb
          · rw [hb, encLeft_zero_sep0];
              exact symRun_open_plus_of_eq (encLeft L') (encRight R'') target_tm
                ⟨some D, .mid [1, 0] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
          · rw [hb, encLeft_zero_sep1];
              exact symRun_open_plus_of_eq (encLeft L') (encRight R'') target_tm
                ⟨some D, .mid [1, 0, 0] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1, 0, 0] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
        · rcases mod2_cases b with hb | hb
          · rw [hb, encLeft_succ a' 0 L'];
              exact symRun_open_plus_of_eq (encLeft ((a', 0) :: L')) (encRight R'') target_tm
                ⟨some D, .mid [1] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
          · rw [hb, encLeft_succ a' 1 L'];
              exact symRun_open_plus_of_eq (encLeft ((a', 1) :: L')) (encRight R'') target_tm
                ⟨some D, .mid [1] 1 [0, 1, 1, 0]⟩ ⟨some B, .mid [1, 0, 1, 0, 1] 0 []⟩ 17
                  (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                      ListBlank.append_nil, eval_headRight_cons])
                        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                            ListBlank.append_nil]) rfl
    · refine ⟨cfg_LC (bumpHead (bumpHead L)) ((0, 0) :: (d2, 0) :: R''), ?_,
        ⟨.LC, bumpHead (bumpHead L), (0, 0) :: (d2, 0) :: R'', rfl⟩⟩
      unfold cfg_RD cfg_LC
      rw [encRight_mod1 0 bR _, encRight_zero, encRight_mod1 (d2 + 2) bR2 R'',
        encRight_succ (d2 + 1) 0 R'', encRight_succ d2 0 R'', encRight_zero]
      rcases d2 with _ | d2'
      · rw [encRight_zero]; execute 5
      · rw [encRight_succ]; execute 5
  · refine ⟨cfg_RB ((0, 0) :: bumpHead L) R', ?_, ⟨.RB, (0, 0) :: bumpHead L, R', rfl⟩⟩
    unfold cfg_RD cfg_RB
    rw [encRight_mod1 1 bR R', encRight_one, encLeft_zero_sep0]
    execute 3
  · exact False.elim (h.1 d bR R' rfl)

private theorem mode_RD_empty_turnaround (L : List (ℕ × ℕ)) :
    (cfg_RD L []) [target_tm]⊢⁺ cfg_LC ((0, 0) :: L) [(0, 0)] := by
  have h1 : (cfg_RD L []) [target_tm]⊢⁺ cfg_RB ((0, 0) :: L) [] := by
    unfold cfg_RD cfg_RB
    rw [encRight_nil, encLeft_zero_sep0]
    exact symRun_blankR_plus_of_eq (encLeft L) target_tm ⟨some D, .mid [] 0 []⟩
      ⟨some B, .mid [1, 0] 0 []⟩ 5
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil, ListBlank.head_default,
            ListBlank.tail_default]; rfl)
              (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons,
                  ListBlank.append_nil, ListBlank.head_default, ListBlank.tail_default]; rfl) rfl
  have h2 : (cfg_RB ((0, 0) :: L) []) [target_tm]⊢⁺ cfg_LC ((0, 0) :: L) [(0, 0)] := by
    unfold cfg_RB cfg_LC
    rw [encRight_nil, encRight_zero, encRight_nil, zero_cons_default]
    execute 1
  exact stepPlus_trans h1 h2

private theorem mode_ZD_empty_turnaround (L : List (ℕ × ℕ)) :
    (cfg_ZD L []) [target_tm]⊢⁺ cfg_LC ((0, 0) :: L) [(0, 0)] := by
  have h1 : (cfg_ZD L []) [target_tm]⊢⁺ cfg_RB ((0, 0) :: L) [] := by
    unfold cfg_ZD cfg_RB
    rw [encRight_nil, encLeft_zero_sep0]
    exact symRun_blankR_plus_of_eq (encLeft L) target_tm ⟨some D, .mid [] 0 []⟩
      ⟨some B, .mid [1, 0] 0 []⟩ 5
        (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_nil])
          (by simp only [SymCfg.eval, SymCursor.eval, ListBlank.append_cons, ListBlank.append_nil,
              ListBlank.head_default, ListBlank.tail_default]; rfl) rfl
  have h2 : (cfg_RB ((0, 0) :: L) []) [target_tm]⊢⁺ cfg_LC ((0, 0) :: L) [(0, 0)] := by
    unfold cfg_RB cfg_LC
    rw [encRight_nil, encRight_zero, encRight_nil, zero_cons_default]
    execute 1
  exact stepPlus_trans h1 h2

private theorem mode_RD_halt (L : List (ℕ × ℕ)) (d bR : ℕ) (R' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_RD L ((d + 2, bR) :: R')) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  refine ⟨((0 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{A}}>
      (encRight ((d, 0) :: R')), ?_, ?_⟩
  · unfold cfg_RD
    rw [encRight_mod1 (d + 2) bR R', encRight_succ (d + 1) 0 R', encRight_succ d 0 R']
    execute 2
  · rcases d with _ | d'
    · rw [encRight_zero]; simp [step, target_tm, A, Turing.ListBlank.head_cons]
    · rw [encRight_succ]; simp [step, target_tm, A, Turing.ListBlank.head_cons]

private theorem mode_RB_one_ge2_halt (a b bR1 d bR2 : ℕ) (L' R'' : List (ℕ × ℕ)) :
    ∃ cfg', ((cfg_RB ((a, b) :: L') ((1, bR1) :: (d + 2, bR2) :: R'')) [target_tm]⊢⁺ cfg') ∧
            (step target_tm cfg').isNone := by
  have h1 : (cfg_RB ((a, b) :: L') ((1, bR1) :: (d + 2, bR2) :: R'')) [target_tm]⊢⁺
      cfg_RD ((0, 0) :: (a + 1, b) :: L') ((d + 2, bR2) :: R'') := by
    unfold cfg_RB cfg_RD
    rw [encRight_mod1 1 bR1 _, encRight_one, encLeft_zero_sep0, encLeft_succ a b L',
      encLeft_cons_head_tail a b L']
    execute 5
  obtain ⟨cfg', h2, hhalt⟩ := mode_RD_halt ((0, 0) :: (a + 1, b) :: L') d bR2 R''
  exact ⟨cfg', stepPlus_trans h1 h2, hhalt⟩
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
  refine Or.inl ⟨.LC, .LC, (0, 0), id, fun R => (0, 0) :: R, fun s => by simp, ?_⟩
  intro z L R
  dsimp only [evalStackCfg]
  unfold cfg_LC
  rw [encLeft_zero_sep0 (z :: L), encRight_zero R]
  execute 2

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸ by
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩,
    rfl, rfl, audit_encLeft_head, audit_encRight_head,
    audit_encLeft_not_surjective, audit_encRight_not_surjective,
    ⟨1, 1, 1, 2, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide,
     fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.LC, .ZB, .ZD, .RB, .RD], by decide, by intro m; cases m <;> decide⟩,
    valid_stack_modes,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    stack_system_closed⟩

end BusyBeaver.M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC
