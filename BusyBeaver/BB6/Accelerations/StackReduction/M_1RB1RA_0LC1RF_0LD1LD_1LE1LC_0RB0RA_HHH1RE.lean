/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Stack

/-!
# Busy Beaver Holdout `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`.

In the **Halving Tower (2-Adic Stack)** family, the machine reduces to a 3-mode (`modeC`, `modeD`,
`modeE`) single-zero-separated digit-stack system featuring parity-driven even-block drains
(`modeC_even_replicate_drain`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
open BusyBeaver.PairStack

-- this machine (1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE)
-- 3-mode IsStackCryptid proof via structural induction on stack length and parity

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

private theorem stepStar_stepPlus {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ}
    (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃ := by
  obtain ⟨n, hn⟩ := h₁; obtain ⟨m, m_pos, hm⟩ := h₂
  exact ⟨n + m, lt_of_lt_of_le m_pos (Nat.le_add_left m n), multiStep_trans M c₁ c₂ c₃ n m hn hm⟩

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

local macro "finish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, multiStep_zero]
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

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a,
    b) :: L =>
      (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+ (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d,
    b) :: R =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R)

@[simp] private theorem encLeft_nil : encLeft [] = default := rfl
@[simp] private theorem encLeft_cons (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a,
      b) :: L) = (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 1))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1)) := rfl
@[simp] private theorem encRight_nil : encRight [] = default := rfl
@[simp] private theorem encRight_cons (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d,
      b) :: R) = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 1)) +> encRight R) := rfl

private theorem encLeft_zero (b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((0, b) :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L := by
  simp [encLeft_cons, Nat.mod_one]

private theorem encLeft_succ (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a + 1, b) :: L) = (1 : Fin 2) >> encLeft ((a, b) :: L) := by
  simp only [encLeft_cons, Nat.one_mul]
  rw [Nat.add_comm (a + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private theorem encRight_zero (b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((0, b) :: R) = (1 : Fin 2) >> (0 : Fin 2) >> encRight R := by
  simp [encRight_cons, Nat.mod_one]

private theorem encRight_succ (d b : ℕ) (R : List (ℕ × ℕ)) :
    encRight ((d + 1, b) :: R) = (1 : Fin 2) >> encRight ((d, b) :: R) := by
  simp only [encRight_cons, Nat.one_mul]
  rw [Nat.add_comm (d + 1) 1, list_pow_add, listblank_append_right_assoc]
  rfl

private def bump (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match S with
  | [] => [(0, 0)]
  | (a, b) :: S' => (a + 1, b) :: S'

@[simp] private theorem bump_nil : bump [] = [(0, 0)] := rfl
@[simp] private theorem bump_cons (a b : ℕ) (S : List (ℕ × ℕ)) : bump ((a, b) :: S) = (a + 1,
  b) :: S := rfl

private theorem one_cons_encRight (R : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encRight R = encRight (bump R) := by
  rcases L : R with _ | ⟨⟨d, b⟩, R'⟩
  · simp [bump]
  · exact (encRight_succ d b R').symm

private theorem audit_encLeft_head (a b : ℕ) (L : List (ℕ × ℕ)) : (encLeft ((a,
  b) :: L)).head = 1 := by
  cases a with
  | zero => rw [encLeft_zero]; exact Turing.ListBlank.head_cons 1 _
  | succ a' => rw [encLeft_succ]; exact Turing.ListBlank.head_cons 1 _

private theorem audit_encRight_head (d b : ℕ) (R : List (ℕ × ℕ)) : (encRight ((d,
  b) :: R)).head = 1 := by
  cases d with
  | zero => rw [encRight_zero]; exact Turing.ListBlank.head_cons 1 _
  | succ d' => rw [encRight_succ]; exact Turing.ListBlank.head_cons 1 _

private theorem audit_encLeft_not_surjective :
    ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
  refine ⟨(1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, rfl, ?_⟩
  intro L h
  rcases L with _ | ⟨⟨_ | a, b⟩, L'⟩
  · have h1 := congrArg (fun s => s.head) h; simp at h1
  · rw [encLeft_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases L' with _ | ⟨⟨a', b'⟩, L''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h; simp at h2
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
  · have h1 := congrArg (fun s => s.head) h; simp at h1
  · rw [encRight_zero] at h
    have h1 := congrArg (fun s => s.tail.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons] at h1
    rcases R' with _ | ⟨⟨d', b'⟩, R''⟩
    · have h2 := congrArg (fun s => s.tail.tail.tail.head) h; simp at h2
    · rw [audit_encRight_head d' b' R''] at h1; contradiction
  · rw [encRight_succ] at h
    have h1 := congrArg (fun s => s.tail.head) h
    simp only [Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons, audit_encRight_head] at h1
    contradiction

-- Stack modes for this machine
@[simp] private def ModeC (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft L, encRight R⟩⟩

@[simp] private def ModeD (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft L, encRight R⟩⟩

@[simp] private def ModeE (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (encLeft L) <{{E}} (encRight R)

private def InModes (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ L R, cfg = ModeC L R ∨ cfg = ModeD L R ∨ cfg = ModeE L R) ∨ (step target_tm cfg).isNone

-- Unified left-prefix encoding encU (where 0 represents an extra '0' separator and u+1 represents
-- 1^(u+1)0)
private def encU : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], Z => Z
  | u :: U, Z => (([1] : List (Fin 2)) ^ u ++ [0]) +> encU U Z

@[simp] private theorem encU_nil (Z : ListBlank (Fin 2)) : encU [] Z = Z := rfl
@[simp] private theorem encU_zero (U : List ℕ) (Z : ListBlank (Fin 2)) :
    encU (0 :: U) Z = (0 : Fin 2) >> encU U Z := rfl
@[simp] private theorem encU_succ (u : ℕ) (U : List ℕ) (Z : ListBlank (Fin 2)) :
    encU ((u + 1) :: U) Z = (1 : Fin 2) >> encU (u :: U) Z := rfl

private theorem encLeft_eq_encU (a b : ℕ) (L : List (ℕ × ℕ)) :
    encLeft ((a, b) :: L) = encU [a + 1] (encLeft L) := by
  induction a with
  | zero =>
    rw [encLeft_zero]
    rfl
  | succ a' ih =>
    rw [encLeft_succ, ih, ← encU_succ]

private def CfgB (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (encU U Z) {{B}}> (encRight R)

private def CfgC (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encU U Z, encRight R⟩⟩

private def CfgE (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  (encU U Z) <{{E}} (encRight R)

private def ExitCfg (Z : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (∃ R', cfg = CfgC [] R' Z ∨ cfg = CfgE [] R' Z) ∨ (step target_tm cfg).isNone

private theorem exitCfg_to_inModes (L' : List (ℕ × ℕ)) (cfg : Cfg (Fin 2) (Fin 6))
    (h : ExitCfg (encLeft L') cfg) : InModes cfg := by
  rcases h with ⟨R', rfl | rfl⟩ | hnone
  · exact Or.inl ⟨L', R', Or.inl rfl⟩
  · exact Or.inl ⟨L', R', Or.inr (Or.inr rfl)⟩
  · exact Or.inr hnone

private theorem nat_parity (n : ℕ) : (∃ m, n = 2 * m) ∨ (∃ m, n = 2 * m + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n' ih =>
    rcases ih with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr ⟨m, rfl⟩
    · exact Or.inl ⟨m + 1, by omega⟩

-- Rightward shift in state A across encRight ((d, b) :: R)
private theorem shift_A_encRight (d : ℕ) (b : ℕ) (u : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z :
  ListBlank (Fin 2)) :
    (((encU (u :: U) Z) {{A}}> (encRight ((d,
      b) :: R))) [target_tm]⊢⁺ CfgB ((u + d + 2) :: U) R Z) := by
  induction d generalizing u with
  | zero =>
    unfold CfgB
    rw [encRight_zero, Nat.add_zero, encU_succ (u + 1), encU_succ u]
    execute 2
  | succ d' ih =>
    have h1 : (((encU (u :: U) Z) {{A}}> (encRight ((d' + 1, b) :: R))) [target_tm]⊢⁺
        ((encU ((u + 1) :: U) Z) {{A}}> (encRight ((d', b) :: R)))) := by
      rw [encRight_succ, encU_succ u]
      execute 1
    have h2 := ih (u + 1)
    have heq : u + 1 + d' + 2 = u + (d' + 1) + 2 := by omega
    rw [heq] at h2
    exact stepPlus_trans h1 h2

-- Leftward scan in states C/D across encU
private theorem scan_C_even (m : ℕ) (U : List ℕ) (d : ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2))
  :
    (((encU ((2 * m) :: U) Z) <{{C}} (encRight ((d, 0) :: R))) [target_tm]⊢* CfgC U ((d + 2 * m,
      0) :: R) Z) := by
  induction m generalizing d with
  | zero =>
    unfold CfgC
    rw [Nat.mul_zero, Nat.add_zero, encU_zero]
    refine ⟨0, ?_⟩
    simp only [multiStep_zero, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  | succ m' ih =>
    have h1 : (((encU ((2 * (m' + 1)) :: U) Z) <{{C}} (encRight ((d, 0) :: R))) [target_tm]⊢⁺
        ((encU ((2 * m') :: U) Z) <{{C}} (encRight ((d + 2, 0) :: R)))) := by
      have hm : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
      rw [hm, encU_succ (2 * m' + 1), encU_succ (2 * m'),
        encRight_succ (d + 1) 0 R, encRight_succ d 0 R]
      execute 2
    have h2 := ih (d + 2)
    have heq : d + 2 + 2 * m' = d + 2 * (m' + 1) := by omega
    rw [heq] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private theorem scan_C_odd (m : ℕ) (U : List ℕ) (d : ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    (((encU ((2 * m + 1) :: U) Z) <{{C}} (encRight ((d,
      0) :: R))) [target_tm]⊢⁺ CfgE U ((d + 2 * m + 2, 0) :: R) Z) := by
  induction m generalizing d with
  | zero =>
    unfold CfgE
    have hm : d + 2 * 0 + 2 = (d + 1) + 1 := by omega
    rw [Nat.mul_zero, Nat.add_zero, hm, encU_succ 0, encU_zero,
      encRight_succ (d + 1) 0 R, encRight_succ d 0 R]
    execute 2
  | succ m' ih =>
    have h1 : (((encU ((2 * (m' + 1) + 1) :: U) Z) <{{C}} (encRight ((d, 0) :: R))) [target_tm]⊢⁺
        ((encU ((2 * m' + 1) :: U) Z) <{{C}} (encRight ((d + 2, 0) :: R)))) := by
      have hm : 2 * (m' + 1) + 1 = (2 * m' + 1 + 1) + 1 := by omega
      rw [hm, encU_succ (2 * m' + 1 + 1), encU_succ (2 * m' + 1),
        encRight_succ (d + 1) 0 R, encRight_succ d 0 R]
      execute 2
    have h2 := ih (d + 2)
    have heq : d + 2 + 2 * m' + 2 = d + 2 * (m' + 1) + 2 := by omega
    rw [heq] at h2
    exact stepPlus_trans h1 h2

-- Rightward transitions from CfgB
private theorem step_B_zero (v b : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ∃ cfg, ((CfgB (v :: U) ((0, b) :: R) Z) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone := by
  refine ⟨⟨some F, ⟨0, (1 : Fin 2) >> encU (v :: U) Z, encRight R⟩⟩, ?_, rfl⟩
  unfold CfgB
  rw [encRight_zero]
  execute 1

private theorem step_B_succ (d b v : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((CfgB (v :: U) ((d + 1, b) :: R) Z) [target_tm]⊢⁺ CfgB (d :: (v + 2) :: U) R Z) := by
  rcases d with _ | _ | d''
  · unfold CfgB
    rw [encRight_succ 0 b R, encRight_zero b R, encU_zero, encU_succ (v + 1), encU_succ v]
    execute 3
  · unfold CfgB
    rw [encRight_succ 1 b R, encRight_succ 0 b R, encRight_zero b R,
      encU_succ 0, encU_zero, encU_succ (v + 1), encU_succ v]
    execute 4
  · have h1 : ((CfgB (v :: U) ((d'' + 3, b) :: R) Z) [target_tm]⊢⁺
        ((encU (0 :: (v + 2) :: U) Z) {{A}}> (encRight ((d'', b) :: R)))) := by
      unfold CfgB
      rw [encRight_succ (d'' + 2) b R, encRight_succ (d'' + 1) b R, encRight_succ d'' b R,
        encU_zero, encU_succ (v + 1), encU_succ v]
      execute 3
    have h2 := shift_A_encRight d'' b 0 ((v + 2) :: U) R Z
    rw [Nat.zero_add] at h2
    exact stepPlus_trans h1 h2

private theorem drain_B_prefix (R_pfx R_sfx : List (ℕ × ℕ)) (v : ℕ) (U : List ℕ) (Z : ListBlank
  (Fin 2)) :
    (∃ cfg, ((CfgB (v :: U) (R_pfx ++ R_sfx) Z) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone) ∨
    (∃ v' U', ((CfgB (v :: U) (R_pfx ++ R_sfx) Z) [target_tm]⊢* CfgB (v' :: U') R_sfx Z) ∧
      U'.length = U.length + R_pfx.length) := by
  induction R_pfx generalizing v U with
  | nil =>
    exact Or.inr ⟨v, U, ⟨0, rfl⟩, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨_ | d, b⟩
    · obtain ⟨cfg, hstep, hnone⟩ := step_B_zero v b U (tl ++ R_sfx) Z
      exact Or.inl ⟨cfg, hstep, hnone⟩
    · have h1 := step_B_succ d b v U (tl ++ R_sfx) Z
      rcases ih d ((v + 2) :: U) with ⟨cfg, hstep2, hnone⟩ | ⟨v', U', hstar2, hlen⟩
      · exact Or.inl ⟨cfg, stepPlus_trans h1 hstep2, hnone⟩
      · refine Or.inr ⟨v', U', stepStar_trans (stepPlus_stepStar h1) hstar2, ?_⟩
        simp only [List.length_cons] at hlen ⊢
        omega

private theorem drain_B_any_last (R_pfx : List (ℕ × ℕ)) (d_last b_last v : ℕ) (U : List ℕ) (Z :
  ListBlank (Fin 2)) :
    (∃ cfg, ((CfgB (v :: U) (R_pfx ++ [(d_last, b_last)]) Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨
    (∃ d' U_rest', d_last = d' + 1 ∧
      ((CfgB (v :: U) (R_pfx ++ [(d_last, b_last)]) Z) [target_tm]⊢⁺ CfgB (d' :: U_rest') [] Z) ∧
      U_rest'.length = U.length + R_pfx.length + 1) := by
  rcases drain_B_prefix R_pfx [(d_last, b_last)] v U Z with ⟨cfg, hstep, hnone⟩ |
    ⟨v', U', hstar, hlen⟩
  · exact Or.inl ⟨cfg, hstep, Or.inr hnone⟩
  · cases d_last with
    | zero =>
      obtain ⟨cfg, hstep2, hnone⟩ := step_B_zero v' b_last U' [] Z
      exact Or.inl ⟨cfg, stepStar_stepPlus hstar hstep2, Or.inr hnone⟩
    | succ d' =>
      have hstep2 := step_B_succ d' b_last v' U' [] Z
      refine Or.inr ⟨d', (v' + 2) :: U', rfl, stepStar_stepPlus hstar hstep2, ?_⟩
      simp only [List.length_cons]
      omega

-- Transitions from CfgE
private theorem step_E_zero (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((CfgE (0 :: U) R Z) [target_tm]⊢⁺ CfgB (0 :: U) R Z) := by
  unfold CfgE CfgB
  rw [encU_zero]
  execute 1

private theorem step_E_succ_nil (a : ℕ) (U : List ℕ) (Z : ListBlank (Fin 2)) :
    ((CfgE ((a + 1) :: U) [] Z) [target_tm]⊢⁺ CfgB (1 :: a :: U) [] Z) := by
  unfold CfgE CfgB
  rw [encU_succ a, encU_succ 0, encU_zero, encRight_nil]
  execute 2

private theorem step_E_succ_cons (a d b : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin
  2)) :
    ((CfgE ((a + 1) :: U) ((d, b) :: R) Z) [target_tm]⊢⁺ CfgB ((d + 2) :: a :: U) R Z) := by
  have h1 : ((CfgE ((a + 1) :: U) ((d, b) :: R) Z) [target_tm]⊢⁺
      ((encU (0 :: a :: U) Z) {{A}}> (encRight ((d, b) :: R)))) := by
    unfold CfgE
    rw [encU_succ a, encU_zero]
    execute 1
  have h2 := shift_A_encRight d b 0 (a :: U) R Z
  rw [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

-- Transitions from CfgC
private theorem step_C_zero (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((CfgC (0 :: U) R Z) [target_tm]⊢⁺ CfgE U ((0, 0) :: R) Z) := by
  unfold CfgC CfgE
  rw [encU_zero, encRight_zero 0 R]
  execute 2

private theorem step_C_odd (m : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((CfgC ((2 * m + 1) :: U) R Z) [target_tm]⊢⁺ CfgC U ((2 * m, 0) :: R) Z) := by
  have h1 : ((CfgC ((2 * m + 1) :: U) R Z) [target_tm]⊢⁺
      ((encU ((2 * m) :: U) Z) <{{C}} (encRight ((0, 0) :: R)))) := by
    unfold CfgC
    rw [encU_succ (2 * m), encRight_zero 0 R]
    execute 2
  have h2 := scan_C_even m U 0 R Z
  rw [Nat.zero_add] at h2
  exact stepPlus_stepStar_stepPlus h1 h2

private theorem step_C_even (m : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ((CfgC ((2 * m + 2) :: U) R Z) [target_tm]⊢⁺ CfgE U ((2 * m + 2, 0) :: R) Z) := by
  have h1 : ((CfgC ((2 * m + 2) :: U) R Z) [target_tm]⊢⁺
      ((encU ((2 * m + 1) :: U) Z) <{{C}} (encRight ((0, 0) :: R)))) := by
    unfold CfgC
    have hm : 2 * m + 2 = (2 * m + 1) + 1 := rfl
    rw [hm, encU_succ (2 * m + 1), encRight_zero 0 R]
    execute 2
  have h2 := scan_C_odd m U 0 R Z
  rw [Nat.zero_add] at h2
  exact stepPlus_trans h1 h2

-- Transitions from CfgB at R = []
private theorem step_B_nil_zero (U : List ℕ) (Z : ListBlank (Fin 2)) :
    ((CfgB (0 :: U) [] Z) [target_tm]⊢⁺ CfgC U [] Z) := by
  unfold CfgB CfgC
  rw [encU_zero, encRight_nil]
  execute 1

private theorem step_B_nil_even_succ (k : ℕ) (U : List ℕ) (Z : ListBlank (Fin 2)) :
    ((CfgB ((2 * k + 2) :: U) [] Z) [target_tm]⊢⁺ CfgC U [(2 * k + 1, 0)] Z) := by
  have h1 : ((CfgB ((2 * k + 2) :: U) [] Z) [target_tm]⊢⁺
      ((encU ((2 * k) :: U) Z) <{{C}} (encRight [(1, 0)]))) := by
    unfold CfgB
    have hk : 2 * k + 2 = (2 * k + 1) + 1 := rfl
    rw [hk, encU_succ (2 * k + 1), encU_succ (2 * k), encRight_succ 0 0 [], encRight_zero 0 [],
      encRight_nil]
    execute 3
  have h2 := scan_C_even k U 1 [] Z
  have heq : 1 + 2 * k = 2 * k + 1 := by omega
  rw [heq] at h2
  exact stepPlus_stepStar_stepPlus h1 h2

private theorem step_B_nil_odd (k : ℕ) (U : List ℕ) (Z : ListBlank (Fin 2)) :
    ((CfgB ((2 * k + 1) :: U) [] Z) [target_tm]⊢⁺ CfgE U [(2 * k + 1, 0)] Z) := by
  cases k with
  | zero =>
    unfold CfgB CfgE
    rw [Nat.mul_zero, Nat.zero_add, encU_succ 0, encU_zero, encRight_succ 0 0 [],
      encRight_zero 0 [], encRight_nil]
    execute 3
  | succ k' =>
    have h1 : ((CfgB ((2 * (k' + 1) + 1) :: U) [] Z) [target_tm]⊢⁺
        ((encU ((2 * k' + 1) :: U) Z) <{{C}} (encRight [(1, 0)]))) := by
      unfold CfgB
      have hk : 2 * (k' + 1) + 1 = (2 * k' + 1 + 1) + 1 := by omega
      rw [hk, encU_succ (2 * k' + 1 + 1), encU_succ (2 * k' + 1), encRight_succ 0 0 [],
        encRight_zero 0 [], encRight_nil]
      execute 3
    have h2 := scan_C_odd k' U 1 [] Z
    have heq : 1 + 2 * k' + 2 = 2 * (k' + 1) + 1 := by omega
    rw [heq] at h2
    exact stepPlus_trans h1 h2

-- Lemma 2: Bottom-preserving left bounce
private theorem bounce_E_any_bottom (U_e : List ℕ) (d_top : ℕ) (R_pfx : List (ℕ × ℕ)) (d_last : ℕ)
  (Z : ListBlank (Fin 2)) :
    (∃ cfg, ((CfgE U_e (((d_top, 0) :: R_pfx) ++ [(d_last, 0)]) Z) [target_tm]⊢* cfg) ∧
      ExitCfg Z cfg) ∨
    (∃ d' U_rest', d_last = d' + 1 ∧
      ((CfgE U_e (((d_top, 0) :: R_pfx) ++ [(d_last,
        0)]) Z) [target_tm]⊢⁺ CfgB (d' :: U_rest') [] Z) ∧
      U_rest'.length = U_e.length + R_pfx.length + 1) := by
  rcases U_e with _ | ⟨_ | a, U''⟩
  · exact Or.inl ⟨_, ⟨0, rfl⟩, Or.inl ⟨_, Or.inr rfl⟩⟩
  · have h1 := step_E_zero U'' (((d_top, 0) :: R_pfx) ++ [(d_last, 0)]) Z
    rcases drain_B_any_last ((d_top, 0) :: R_pfx) d_last 0 0 U'' Z with ⟨cfg, hstep2, hexit⟩ |
      ⟨d', U_rest', hd, hstep2, hlen⟩
    · exact Or.inl ⟨cfg, stepPlus_stepStar (stepPlus_trans h1 hstep2), hexit⟩
    · refine Or.inr ⟨d', U_rest', hd, stepPlus_trans h1 hstep2, ?_⟩
      simp only [List.length_cons] at hlen ⊢
      omega
  · have h1 := step_E_succ_cons a d_top 0 U'' (R_pfx ++ [(d_last, 0)]) Z
    rcases drain_B_any_last R_pfx d_last 0 (d_top + 2) (a :: U'') Z with ⟨cfg, hstep2, hexit⟩ |
      ⟨d', U_rest', hd, hstep2, hlen⟩
    · exact Or.inl ⟨cfg, stepPlus_stepStar (stepPlus_trans h1 hstep2), hexit⟩
    · refine Or.inr ⟨d', U_rest', hd, stepPlus_trans h1 hstep2, ?_⟩
      simp only [List.length_cons] at hlen ⊢
      omega

private theorem bounce_C_any_bottom (U_c : List ℕ) (R_pfx : List (ℕ × ℕ)) (d_last : ℕ) (Z :
  ListBlank (Fin 2)) :
    (∃ cfg, ((CfgC U_c (R_pfx ++ [(d_last, 0)]) Z) [target_tm]⊢* cfg) ∧ ExitCfg Z cfg) ∨
    (∃ d' U_rest', d_last = d' + 1 ∧
      ((CfgC U_c (R_pfx ++ [(d_last, 0)]) Z) [target_tm]⊢⁺ CfgB (d' :: U_rest') [] Z) ∧
      U_rest'.length = U_c.length + R_pfx.length) := by
  induction U_c generalizing R_pfx with
  | nil =>
    exact Or.inl ⟨_, ⟨0, rfl⟩, Or.inl ⟨_, Or.inl rfl⟩⟩
  | cons u U' ih =>
    cases u with
    | zero =>
      have h1 := step_C_zero U' (R_pfx ++ [(d_last, 0)]) Z
      rcases bounce_E_any_bottom U' 0 R_pfx d_last Z with ⟨cfg, hstar2, hexit⟩ |
        ⟨d', U_rest', hd, hstep2, hlen⟩
      · exact Or.inl ⟨cfg, stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 hstar2), hexit⟩
      · refine Or.inr ⟨d', U_rest', hd, stepPlus_trans h1 hstep2, ?_⟩
        simp only [List.length_cons]
        omega
    | succ u' =>
      rcases nat_parity u' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 := step_C_odd m U' (R_pfx ++ [(d_last, 0)]) Z
        rcases ih ((2 * m, 0) :: R_pfx) with ⟨cfg, hstar2, hexit⟩ | ⟨d', U_rest', hd, hstep2, hlen⟩
        · exact Or.inl ⟨cfg, stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 hstar2), hexit⟩
        · refine Or.inr ⟨d', U_rest', hd, stepPlus_trans h1 hstep2, ?_⟩
          simp only [List.length_cons] at hlen ⊢
          omega
      · have hm : 2 * m + 1 + 1 = 2 * m + 2 := rfl
        rw [hm]
        have h1 := step_C_even m U' (R_pfx ++ [(d_last, 0)]) Z
        rcases bounce_E_any_bottom U' (2 * m + 2) R_pfx d_last Z with ⟨cfg, hstar2, hexit⟩ |
          ⟨d', U_rest', hd, hstep2, hlen⟩
        · exact Or.inl ⟨cfg, stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 hstar2), hexit⟩
        · refine Or.inr ⟨d', U_rest', hd, stepPlus_trans h1 hstep2, ?_⟩
          simp only [List.length_cons]
          omega

-- Lemma 3: Even-top CfgB reduction at R = []
private theorem close_B_nil_even (k : ℕ) (U_rest : List ℕ) (Z : ListBlank (Fin 2)) :
    (∃ cfg, ((CfgB ((2 * k) :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨
    (∃ U_next, ((CfgB ((2 * k) :: U_rest) [] Z) [target_tm]⊢⁺ CfgC U_next [] Z) ∧
      U_next.length = U_rest.length) := by
  induction k generalizing U_rest with
  | zero =>
    rw [Nat.mul_zero]
    exact Or.inr ⟨U_rest, step_B_nil_zero U_rest Z, rfl⟩
  | succ k' ih =>
    have hk : 2 * (k' + 1) = 2 * k' + 2 := by omega
    rw [hk]
    have h1 := step_B_nil_even_succ k' U_rest Z
    rcases bounce_C_any_bottom U_rest [] (2 * k' + 1) Z with ⟨cfg, hstar2, hexit⟩ |
      ⟨d', U_rest', hd, hstep2, hlen⟩
    · exact Or.inl ⟨cfg, stepPlus_stepStar_stepPlus h1 hstar2, hexit⟩
    · have hd' : d' = 2 * k' := by omega
      subst hd'
      have h12 := stepPlus_trans h1 hstep2
      rcases ih U_rest' with ⟨cfg, hstep3, hexit⟩ | ⟨U_next, hstep3, hlen3⟩
      · exact Or.inl ⟨cfg, stepPlus_trans h12 hstep3, hexit⟩
      · refine Or.inr ⟨U_next, stepPlus_trans h12 hstep3, ?_⟩
        simp only [List.length_nil, Nat.add_zero] at hlen
        omega

-- Lemma 4: Odd-top CfgB reduction at R = []
private theorem close_B_nil_odd_cons (u₁ : ℕ) (k : ℕ) (U_tail : List ℕ) (Z : ListBlank (Fin 2)) :
    (∃ cfg, ((CfgB ((2 * k + 1) :: u₁ :: U_tail) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨
    (∃ U_next, ((CfgB ((2 * k + 1) :: u₁ :: U_tail) [] Z) [target_tm]⊢⁺ CfgC U_next [] Z) ∧
      U_next.length = (u₁ :: U_tail).length) := by
  induction u₁ generalizing k with
  | zero =>
    have h1 := step_B_nil_odd k (0 :: U_tail) Z
    have h2 := step_E_zero U_tail [(2 * k + 1, 0)] Z
    have h3 := step_B_succ (2 * k) 0 0 U_tail [] Z
    have h123 := stepPlus_trans (stepPlus_trans h1 h2) h3
    rcases close_B_nil_even k (2 :: U_tail) Z with ⟨cfg, hstep4, hexit⟩ | ⟨U_next, hstep4, hlen4⟩
    · exact Or.inl ⟨cfg, stepPlus_trans h123 hstep4, hexit⟩
    · refine Or.inr ⟨U_next, stepPlus_trans h123 hstep4, ?_⟩
      simp only [List.length_cons] at hlen4 ⊢
      exact hlen4
  | succ a ih =>
    have h1 := step_B_nil_odd k ((a + 1) :: U_tail) Z
    have h2 := step_E_succ_cons a (2 * k + 1) 0 U_tail [] Z
    have hk : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [hk] at h2
    have h12 := stepPlus_trans h1 h2
    rcases ih (k + 1) with ⟨cfg, hstep3, hexit⟩ | ⟨U_next, hstep3, hlen3⟩
    · exact Or.inl ⟨cfg, stepPlus_trans h12 hstep3, hexit⟩
    · refine Or.inr ⟨U_next, stepPlus_trans h12 hstep3, ?_⟩
      simp only [List.length_cons] at hlen3 ⊢
      exact hlen3

private theorem close_B_nil_any (v : ℕ) (U_rest : List ℕ) (Z : ListBlank (Fin 2)) :
    (∃ cfg, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨
    (∃ U_next, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ CfgC U_next [] Z) ∧
      U_next.length = U_rest.length) := by
  rcases nat_parity v with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact close_B_nil_even k U_rest Z
  · rcases U_rest with _ | ⟨u₁, U_tail⟩
    · have h1 := step_B_nil_odd k [] Z
      exact Or.inl ⟨CfgE [] [(2 * k + 1, 0)] Z, h1, Or.inl ⟨[(2 * k + 1, 0)], Or.inr rfl⟩⟩
    · exact close_B_nil_odd_cons u₁ k U_tail Z

-- Lemma 5: Outer length induction for CfgC U [] Z and CfgB (v :: U) [] Z
private theorem close_C_nil_by_len (n : ℕ) :
    ∀ U : List ℕ, U.length = n → ∀ Z : ListBlank (Fin 2),
      ∃ cfg, ((CfgC U [] Z) [target_tm]⊢* cfg) ∧ ExitCfg Z cfg := by
  induction n with
  | zero =>
    intro U hlen Z
    cases U with
    | nil => exact ⟨CfgC [] [] Z, ⟨0, rfl⟩, Or.inl ⟨[], Or.inl rfl⟩⟩
    | cons _ _ => simp at hlen
  | succ n' ih =>
    intro U hlen Z
    have hB : ∀ v : ℕ, ∀ U_rest : List ℕ, U_rest.length = n' →
        ∃ cfg, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg := by
      intro v U_rest hlen_rest
      rcases close_B_nil_any v U_rest Z with ⟨cfg, hstep, hexit⟩ | ⟨U_next, hstep, hlen_next⟩
      · exact ⟨cfg, hstep, hexit⟩
      · obtain ⟨cfg, hstar2, hexit⟩ := ih U_next (by omega) Z
        exact ⟨cfg, stepPlus_stepStar_stepPlus hstep hstar2, hexit⟩
    rcases U with _ | ⟨_ | u', U'⟩
    · simp at hlen
    · have hlen' : U'.length = n' := by simpa [List.length_cons] using hlen
      have h1 := step_C_zero U' [] Z
      rcases U' with _ | ⟨_ | a, U''⟩
      · exact ⟨CfgE [] [(0, 0)] Z, stepPlus_stepStar h1, Or.inl ⟨[(0, 0)], Or.inr rfl⟩⟩
      · have h2 := step_E_zero U'' [(0, 0)] Z
        obtain ⟨cfg, h3, hnone⟩ := step_B_zero 0 0 U'' [] Z
        exact ⟨cfg, stepPlus_stepStar (stepPlus_trans (stepPlus_trans h1 h2) h3), Or.inr hnone⟩
      · have h2 := step_E_succ_cons a 0 0 U'' [] Z
        obtain ⟨cfg, h3, hexit⟩ := hB 2 (a :: U'') (by simpa [List.length_cons] using hlen')
        exact ⟨cfg, stepPlus_stepStar (stepPlus_trans (stepPlus_trans h1 h2) h3), hexit⟩
    · have hlen' : U'.length = n' := by simpa [List.length_cons] using hlen
      rcases nat_parity u' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 := step_C_odd m U' [] Z
        rcases bounce_C_any_bottom U' [] (2 * m) Z with ⟨cfg, hstar2, hexit⟩ |
          ⟨d', U_rest', _, hstep2, hlen_rest⟩
        · exact ⟨cfg, stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 hstar2), hexit⟩
        · simp only [List.length_nil, Nat.add_zero] at hlen_rest
          obtain ⟨cfg, h3, hexit⟩ := hB d' U_rest' (by omega)
          exact ⟨cfg, stepPlus_stepStar (stepPlus_trans (stepPlus_trans h1 hstep2) h3), hexit⟩
      · have hm : 2 * m + 1 + 1 = 2 * m + 2 := rfl
        rw [hm]
        have h1 := step_C_even m U' [] Z
        rcases U' with _ | ⟨_ | a, U''⟩
        · exact
            ⟨CfgE [] [(2 * m + 2, 0)] Z, stepPlus_stepStar h1, Or.inl
              ⟨[(2 * m + 2, 0)], Or.inr rfl⟩⟩
        · have h2 := step_E_zero U'' [(2 * m + 2, 0)] Z
          have h3 := step_B_succ (2 * m + 1) 0 0 U'' [] Z
          obtain ⟨cfg, h4, hexit⟩ := hB (2 * m + 1) (2 :: U'')
            (by simpa [List.length_cons] using hlen')
          exact
            ⟨cfg, stepPlus_stepStar (stepPlus_trans (stepPlus_trans (stepPlus_trans h1 h2) h3) h4),
              hexit⟩
        · have h2 := step_E_succ_cons a (2 * m + 2) 0 U'' [] Z
          obtain ⟨cfg, h3, hexit⟩ := hB (2 * m + 4) (a :: U'')
            (by simpa [List.length_cons] using hlen')
          exact ⟨cfg, stepPlus_stepStar (stepPlus_trans (stepPlus_trans h1 h2) h3), hexit⟩

private theorem close_B_nil_total (v : ℕ) (U_rest : List ℕ) (Z : ListBlank (Fin 2)) :
    ∃ cfg, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg := by
  rcases close_B_nil_any v U_rest Z with ⟨cfg, hstep, hexit⟩ | ⟨U_next, hstep, _⟩
  · exact ⟨cfg, hstep, hexit⟩
  · obtain ⟨cfg, hstar2, hexit⟩ := close_C_nil_by_len U_next.length U_next rfl Z
    exact ⟨cfg, stepPlus_stepStar_stepPlus hstep hstar2, hexit⟩

private theorem close_B_any_R (v : ℕ) (U_rest : List ℕ) (R : List (ℕ × ℕ)) (Z : ListBlank (Fin 2)) :
    ∃ cfg, ((CfgB (v :: U_rest) R Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg := by
  have hlen : R = R ++ [] := (List.append_nil R).symm
  rw [hlen]
  rcases drain_B_prefix R [] v U_rest Z with ⟨cfg, hstep, hnone⟩ | ⟨v', U', hstar, _⟩
  · exact ⟨cfg, hstep, Or.inr hnone⟩
  · obtain ⟨cfg, hstep2, hexit⟩ := close_B_nil_total v' U' Z
    exact ⟨cfg, stepStar_stepPlus hstar hstep2, hexit⟩

-- Closure of ModeD, ModeC, ModeE
private theorem close_ModeD (L R : List (ℕ × ℕ)) :
    ∃ cfg, ((ModeD L R) [target_tm]⊢⁺ cfg) ∧ InModes cfg := by
  refine ⟨ModeE L (bump R), ?_, Or.inl ⟨L, bump R, Or.inr (Or.inr rfl)⟩⟩
  unfold ModeD ModeE
  rw [← one_cons_encRight]
  execute 1

private theorem close_ModeC (L R : List (ℕ × ℕ)) :
    ∃ cfg, ((ModeC L R) [target_tm]⊢⁺ cfg) ∧ InModes cfg := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · rcases R with _ | ⟨⟨d, b'⟩, R'⟩
    · refine ⟨ModeD [] [], ?_, Or.inl ⟨[], [], Or.inr (Or.inl rfl)⟩⟩
      unfold ModeC ModeD
      rw [encLeft_nil, encRight_nil]
      execute 1
    · refine ⟨⟨some F, ⟨0, (1 : Fin 2) >> default, encRight ((d, b') :: R')⟩⟩, ?_, Or.inr rfl⟩
      unfold ModeC
      rw [encLeft_nil]
      execute 4
  · rcases nat_parity a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨ModeC L' ((2 * m, 0) :: R), ?_, Or.inl ⟨L', (2 * m, 0) :: R, Or.inl rfl⟩⟩
      have heq : ModeC ((2 * m, b) :: L') R = CfgC [2 * m + 1] R (encLeft L') := by
        unfold ModeC CfgC; rw [encLeft_eq_encU]
      rw [heq]
      exact step_C_odd m [] R (encLeft L')
    · refine
        ⟨ModeE L' ((2 * m + 2, 0) :: R), ?_, Or.inl ⟨L', (2 * m + 2, 0) :: R, Or.inr (Or.inr rfl)⟩⟩
      have heq : ModeC ((2 * m + 1, b) :: L') R = CfgC [2 * m + 2] R (encLeft L') := by
        unfold ModeC CfgC; rw [encLeft_eq_encU]
      rw [heq]
      exact step_C_even m [] R (encLeft L')

private theorem close_ModeE (L R : List (ℕ × ℕ)) :
    ∃ cfg, ((ModeE L R) [target_tm]⊢⁺ cfg) ∧ InModes cfg := by
  rcases L with _ | ⟨⟨a, b⟩, L'⟩
  · have h1 : ((ModeE [] R) [target_tm]⊢⁺ CfgB [0] R (encLeft [])) := by
      unfold ModeE CfgB
      rw [encLeft_nil, encU_zero, encU_nil]
      execute 1
    obtain ⟨cfg, h2, hexit⟩ := close_B_any_R 0 [] R (encLeft [])
    exact ⟨cfg, stepPlus_trans h1 h2, exitCfg_to_inModes [] cfg hexit⟩
  · have heq : ModeE ((a, b) :: L') R = CfgE [a + 1] R (encLeft L') := by
      unfold ModeE CfgE; rw [encLeft_eq_encU]
    rw [heq]
    rcases R with _ | ⟨⟨d, b'⟩, R'⟩
    · have h1 := step_E_succ_nil a [] (encLeft L')
      obtain ⟨cfg, h2, hexit⟩ := close_B_nil_total 1 [a] (encLeft L')
      exact ⟨cfg, stepPlus_trans h1 h2, exitCfg_to_inModes L' cfg hexit⟩
    · have h1 := step_E_succ_cons a d b' [] R' (encLeft L')
      obtain ⟨cfg, h2, hexit⟩ := close_B_any_R (d + 2) [a] R' (encLeft L')
      exact ⟨cfg, stepPlus_trans h1 h2, exitCfg_to_inModes L' cfg hexit⟩

private inductive StackMode
  | modeC
  | modeD
  | modeE
deriving DecidableEq

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .modeC, L, R => ModeC L R
  | .modeD, L, R => ModeD L R
  | .modeE, L, R => ModeE L R

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private theorem init_reaches_211 :
    ((init []) [target_tm]⊢⁺ evalStackCfg .modeD [] [(0, 0)]) := by
  change ((init []) [target_tm]⊢⁺ ModeD [] [(0, 0)])
  unfold ModeD
  rw [init_nil, encLeft_nil, encRight_zero, encRight_nil]
  execute 3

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
  ⟨1, 1, 1, 1, 1, 1, 1, 1, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, encLeft_cons, encRight_cons⟩

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.modeC, .modeD, .modeE], by decide, ?_⟩
  intro m; cases m <;> decide

private theorem audit_valid_stack_modes : IsValidStackModes encLeft encRight evalStackCfg := by
  intro m; cases m
  · exact ⟨C, .id [], .id [], by decide, by decide, Or.inl (fun L R => rfl)⟩
  · exact ⟨D, .id [], .id [], by decide, by decide, Or.inl (fun L R => rfl)⟩
  · exact ⟨E, .id [], .id [], by decide, by decide, Or.inr (Or.inl (fun L R => rfl))⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)),
      ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1) := by
  refine ⟨.modeE, [(3, 0), (1, 0)], [(0, 0)], ?_, by decide, ⟨(3, 0), by decide, by decide⟩⟩
  rw [init_nil]
  dsimp only [evalStackCfg, ModeE]
  rw [encLeft_succ 2 0 [(1, 0)], encLeft_succ 1 0 [(1, 0)], encLeft_succ 0 0 [(1, 0)],
      encLeft_zero 0 [(1, 0)], encLeft_succ 0 0 [], encLeft_zero 0 [], encLeft_nil,
      encRight_zero 0 [], encRight_nil]
  execute 67

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h with ⟨m, L, R, rfl⟩
  have hclose : ∃ cfg', ((evalStackCfg m L R) [target_tm]⊢⁺ cfg') ∧ InModes cfg' := by
    cases m
    · exact close_ModeC L R
    · exact close_ModeD L R
    · exact close_ModeE L R
  obtain ⟨cfg', hstep, hmode⟩ := hclose
  refine ⟨cfg', hstep, ?_⟩
  rcases hmode with ⟨L', R', rfl | rfl | rfl⟩ | hnone
  · exact Or.inl ⟨.modeC, L', R', rfl⟩
  · exact Or.inl ⟨.modeD, L', R', rfl⟩
  · exact Or.inl ⟨.modeE, L', R', rfl⟩
  · exact Or.inr hnone

-- ============================================================================
-- Wave 15: Return-Mode Non-Halting Closures, Trajectory Shield, and Contractions
-- ============================================================================

private theorem mode_D_nonhalting (L R : List (ℕ × ℕ)) :
    ((ModeD L R) [target_tm]⊢⁺ ModeE L (bump R)) ∧
    IsInStackSystem (ModeE L (bump R)) := by
  refine ⟨?_, ⟨.modeE, L, bump R, rfl⟩⟩
  unfold ModeD ModeE
  rw [← one_cons_encRight]
  execute 1

private theorem mode_C_nil_nil_nonhalting :
    ((ModeC [] []) [target_tm]⊢⁺ ModeD [] []) ∧
    IsInStackSystem (ModeD [] []) := by
  refine ⟨?_, ⟨.modeD, [], [], rfl⟩⟩
  unfold ModeC ModeD
  rw [encLeft_nil, encRight_nil]
  execute 1

private theorem mode_C_nil_nil_to_modeE :
    ((ModeC [] []) [target_tm]⊢⁺ ModeE [] [(0, 0)]) ∧
    IsInStackSystem (ModeE [] [(0, 0)]) := by
  exact ⟨stepPlus_trans mode_C_nil_nil_nonhalting.1 (mode_D_nonhalting [] []).1,
    ⟨.modeE, [], [(0, 0)], rfl⟩⟩

private theorem mode_C_nonempty_nonhalting (a b : ℕ) (L' R : List (ℕ × ℕ)) :
    ∃ cfg', ((ModeC ((a, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg' := by
  rcases nat_parity a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨ModeC L' ((2 * m, 0) :: R), ?_, ⟨.modeC, L', (2 * m, 0) :: R, rfl⟩⟩
    have heq : ModeC ((2 * m, b) :: L') R = CfgC [2 * m + 1] R (encLeft L') := by
      unfold ModeC CfgC; rw [encLeft_eq_encU]
    rw [heq]
    exact step_C_odd m [] R (encLeft L')
  · refine ⟨ModeE L' ((2 * m + 2, 0) :: R), ?_, ⟨.modeE, L', (2 * m + 2, 0) :: R, rfl⟩⟩
    have heq : ModeC ((2 * m + 1, b) :: L') R = CfgC [2 * m + 2] R (encLeft L') := by
      unfold ModeC CfgC; rw [encLeft_eq_encU]
    rw [heq]
    exact step_C_even m [] R (encLeft L')

private theorem modeC_even_step (m b : ℕ) (L R : List (ℕ × ℕ)) :
    ((ModeC ((2 * m, b) :: L) R) [target_tm]⊢⁺ ModeC L ((2 * m, 0) :: R)) := by
  have heq : ModeC ((2 * m, b) :: L) R = CfgC [2 * m + 1] R (encLeft L) := by
    unfold ModeC CfgC; rw [encLeft_eq_encU]
  rw [heq]
  exact step_C_odd m [] R (encLeft L)

private theorem replicate_cons_append {α : Type*} (k : ℕ) (x : α) (R : List α) :
    List.replicate k x ++ (x :: R) = List.replicate (k + 1) x ++ R := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (x :: ·) ih

private theorem modeC_even_replicate_drain (k m : ℕ) (L R : List (ℕ × ℕ)) :
    ((ModeC (List.replicate k (2 * m, 0) ++ L) R) [target_tm]⊢*
      ModeC L (List.replicate k (2 * m, 0) ++ R)) := by
  induction k generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 := modeC_even_step m 0 (List.replicate k (2 * m, 0) ++ L) R
    have h2 := ih ((2 * m, 0) :: R)
    rw [replicate_cons_append k (2 * m, 0) R] at h2
    exact stepStar_trans (stepPlus_stepStar h1) h2

private def AllZeroSep (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.2 = 0

private def zeroSep (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map (fun p => (p.1, 0))

private theorem allZeroSep_zeroSep (S : List (ℕ × ℕ)) : AllZeroSep (zeroSep S) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  rfl

private theorem encLeft_zeroSep (L : List (ℕ × ℕ)) :
    encLeft (zeroSep L) = encLeft L := by
  induction L with
  | nil => rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    change encLeft ((a, 0) :: zeroSep L') = encLeft ((a, b) :: L')
    simp only [encLeft_cons, Nat.mod_one, ih]

private theorem encRight_zeroSep (R : List (ℕ × ℕ)) :
    encRight (zeroSep R) = encRight R := by
  induction R with
  | nil => rfl
  | cons p R' ih =>
    rcases p with ⟨d, b⟩
    change encRight ((d, 0) :: zeroSep R') = encRight ((d, b) :: R')
    simp only [encRight_cons, Nat.mod_one, ih]

private theorem evalStackCfg_zeroSep (m : StackMode) (L R : List (ℕ × ℕ)) :
    evalStackCfg m (zeroSep L) (zeroSep R) = evalStackCfg m L R := by
  cases m <;> simp [evalStackCfg, ModeC, ModeD, ModeE, encLeft_zeroSep, encRight_zeroSep]

private def ValidStack211 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, AllZeroSep L ∧ AllZeroSep R ∧ cfg = evalStackCfg m L R

private theorem validStack211_subset (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack211 cfg) :
    IsInStackSystem cfg := by
  rcases h with ⟨m, L, R, _, _, rfl⟩
  exact ⟨m, L, R, rfl⟩

private theorem validStack211_iff_isInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) :
    ValidStack211 cfg ↔ IsInStackSystem cfg := by
  refine ⟨validStack211_subset cfg, ?_⟩
  rintro ⟨m, L, R, rfl⟩
  exact ⟨m, zeroSep L, zeroSep R, allZeroSep_zeroSep L, allZeroSep_zeroSep R,
    (evalStackCfg_zeroSep m L R).symm⟩

private theorem init_reaches_validStack211 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack211 cfg₀ := by
  obtain ⟨m₀, L₀, R₀, hstep, _, _⟩ := init_reaches_stack_system
  exact ⟨evalStackCfg m₀ L₀ R₀, hstep, (validStack211_iff_isInStackSystem _).mpr ⟨m₀, L₀, R₀, rfl⟩⟩

private theorem validStack211_step_closed (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack211 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
            (ValidStack211 cfg' ∨ (step target_tm cfg').isNone) := by
  obtain ⟨cfg', hstep, hin | hnone⟩ := stack_system_closed cfg (validStack211_subset cfg h)
  · exact ⟨cfg', hstep, Or.inl ((validStack211_iff_isInStackSystem cfg').mpr hin)⟩
  · exact ⟨cfg', hstep, Or.inr hnone⟩


private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R))) := by
  refine Or.inl ⟨.modeC, .modeC, (0, 0), id, (fun R => (0, 0) :: R), by intro s; simp, ?_⟩
  intro z L R
  simpa [evalStackCfg, id_eq] using modeC_even_step 0 0 (z :: L) R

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

end BusyBeaver.M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE
