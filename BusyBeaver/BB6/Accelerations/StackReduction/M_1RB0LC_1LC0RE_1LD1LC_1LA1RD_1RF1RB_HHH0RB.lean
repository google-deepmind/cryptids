/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.BB6.Accelerations.Stack
public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Holdout `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`.

In the **Halving Tower (2-Adic Stack)** family, the machine enters a 3-mode (`mode0`, `modeD0`,
`modeD1`) unary stack system (`encUnary`) whose right-stack exhaustion branch is ruled out by a
certified weight growth law (`weightS` grows by `+4` modulo `4`).
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private theorem multiStep_step {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h₁ : step target_tm c₁ = some c₂)
    (h₂ : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (n + 1) = some c₃ := by
  rw [multiStep, Function.iterate_succ_apply]
  dsimp [Option.bind]
  rw [h₁]
  exact h₂

private theorem step_one {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm c₁ = some c₂) :
    c₁ [target_tm]⊢⁺ c₂ :=
  ⟨1, Nat.one_pos, multiStep_step h rfl⟩

private theorem step_plus_of_step_star {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : step target_tm c₁ = some c₂)
    (h₂ : c₂ [target_tm]⊢* c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h₂ with ⟨n, hn⟩
  exact ⟨n + 1, Nat.succ_pos n, multiStep_step h₁ hn⟩

private theorem multiStep_trans_aux :
    ∀ {n₁ n₂ : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)},
      multiStep target_tm c₁ n₁ = some c₂ →
      multiStep target_tm c₂ n₂ = some c₃ →
      multiStep target_tm c₁ (n₁ + n₂) = some c₃
  | 0, _, _, _, _, rfl, h₂ => by simpa using h₂
  | n₁ + 1, n₂, c₁, c₂, c₃, h₁, h₂ => by
    rw [multiStep, Function.iterate_succ_apply] at h₁
    change ((fun x => Option.bind x (step target_tm))^[n₁] (step target_tm c₁)) = some c₂ at h₁
    cases hs : step target_tm c₁ with
    | none =>
      rw [hs] at h₁
      have hnone : ∀ k, ((fun x => Option.bind x (step target_tm))^[k] none) = none := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply]; exact ih
      rw [hnone] at h₁
      nomatch h₁
    | some cmid =>
      rw [hs] at h₁
      have hmid : multiStep target_tm cmid (n₁ + n₂) = some c₃ :=
        multiStep_trans_aux h₁ h₂
      have heq : (n₁ + 1) + n₂ = (n₁ + n₂) + 1 := by omega
      rw [heq]
      exact multiStep_step hs hmid

private theorem step_star_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : c₂ [target_tm]⊢* c₃) :
    c₁ [target_tm]⊢* c₃ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  exact ⟨n₁ + n₂, multiStep_trans_aux hn₁ hn₂⟩

private theorem step_plus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h₁ with ⟨n₁, hp₁, hn₁⟩
  rcases h₂ with ⟨n₂, _, hn₂⟩
  exact ⟨n₁ + n₂, by omega, multiStep_trans_aux hn₁ hn₂⟩

private theorem step_star_plus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hp₂, hn₂⟩
  exact ⟨n₁ + n₂, by omega, multiStep_trans_aux hn₁ hn₂⟩

private theorem step_plus_star_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢* c₃) :
    c₁ [target_tm]⊢⁺ c₃ := by
  rcases h₁ with ⟨n₁, hp₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  exact ⟨n₁ + n₂, by omega, multiStep_trans_aux hn₁ hn₂⟩

@[simp] private theorem pow_succ_one (k : ℕ) (s : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (k + 1)) +> s = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> s) := rfl

@[simp] private theorem pow_zero_one (s : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ 0) +> s = s := rfl

@[simp] private theorem pow_one_zero (s : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ 1) +> s = (0 : Fin 2) >> s := rfl

@[simp] private theorem head_default_fin2 : ((default : ListBlank (Fin 2)).head) = (0 : Fin 2) :=
  rfl

@[simp] private theorem tail_default_fin2 : ((default : ListBlank (Fin 2)).tail) = default := rfl

@[simp] private theorem cons_zero_default_fin2 : (0 : Fin 2) >> (default : ListBlank (Fin 2)) =
  default := by
  apply ListBlank.ext
  intro n
  cases n <;> rfl

private theorem append_ones_cons :
    ∀ (k : ℕ) (s : ListBlank (Fin 2)),
      (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> s) =
      (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> s)
  | 0, _ => rfl
  | k + 1, s => by
    rw [pow_succ_one, append_ones_cons k s, pow_succ_one]

private theorem append_ones_add :
    ∀ (k₁ k₂ : ℕ) (s : ListBlank (Fin 2)),
      (([1] : List (Fin 2)) ^ k₁) +> ((([1] : List (Fin 2)) ^ k₂) +> s) =
      (([1] : List (Fin 2)) ^ (k₁ + k₂)) +> s
  | 0, k₂, s => by simp
  | k₁ + 1, k₂, s => by
    have h : (k₁ + 1) + k₂ = (k₁ + k₂) + 1 := by omega
    rw [h, pow_succ_one, pow_succ_one, append_ones_add k₁ k₂ s]

private theorem shift_D_right_1 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      (l {{(3 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +> r)) [target_tm]⊢*
      ((l <+ (([1] : List (Fin 2)) ^ k)) {{(3 : Fin 6)}}> r)
  | 0, _, _ => ⟨0, rfl⟩
  | k + 1, l, r => by
    have h₁ : step target_tm (l {{(3 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (k + 1)) +> r)) =
        some ((l << (1 : Fin 2)) {{(3 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +> r)) := by
      simp [step, target_tm, Tape.move, Tape.write]
    have h₂ := shift_D_right_1 k (l << (1 : Fin 2)) r
    have h₃ := (step_plus_of_step_star h₁ h₂)
    rcases h₃ with ⟨n, _, hn⟩
    refine ⟨n, ?_⟩
    simpa [append_ones_cons k l] using hn

private theorem shift_C_left_1 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(2 : Fin 6)}} r) [target_tm]⊢*
      (l <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ k) +> r))
  | 0, _, _ => ⟨0, rfl⟩
  | k + 1, l, r => by
    have h₁ : step target_tm ((l <+ (([1] : List (Fin 2)) ^ (k + 1))) <{{(2 : Fin 6)}} r) =
        some ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) := by
      simp [step, target_tm, Tape.move, Tape.write]
    have h₂ := shift_C_left_1 k l ((1 : Fin 2) >> r)
    rcases step_plus_of_step_star h₁ h₂ with ⟨n, _, hn⟩
    refine ⟨n, ?_⟩
    simpa [append_ones_cons k r] using hn

private theorem sweep_D_to_C (l : ListBlank (Fin 2)) (c : ℕ) (r : ListBlank (Fin 2)) :
    ((l << (1 : Fin 2)) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
      ((0 : Fin 2) >> r))) [target_tm]⊢⁺
    (l <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))) := by
  have h₁ : step target_tm
      ((l << (1 : Fin 2)) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> r))) =
      some ((l << (1 : Fin 2)) {{(3 : Fin 6)}}> ((([1] : List (Fin 2)) ^ c) +>
        ((0 : Fin 2) >> r))) := by
    simp [step, target_tm, Tape.move, Tape.write]
  have h₂ := shift_D_right_1 c (l << (1 : Fin 2)) ((0 : Fin 2) >> r)
  have h₁₂ :
      ((l << (1 : Fin 2)) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
        ((0 : Fin 2) >> r))) [target_tm]⊢⁺
      (((1 : Fin 2) >> (l <+ (([1] : List (Fin 2)) ^ c))) {{(3 : Fin 6)}}> ((0 : Fin 2) >> r)) := by
    simpa [append_ones_cons c l] using step_plus_of_step_star h₁ h₂
  have h₃ :
      (((1 : Fin 2) >> (l <+
        (([1] : List (Fin 2)) ^ c))) {{(3 : Fin 6)}}> ((0 : Fin 2) >> r)) [target_tm]⊢⁺
      ((l <+ (([1] : List (Fin 2)) ^ c)) <{{(2 : Fin 6)}} ((0 : Fin 2) >> ((1 : Fin 2) >> r))) :=
    ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write]⟩
  exact step_plus_star_trans (step_plus_trans h₁₂ h₃)
    (shift_C_left_1 c l ((0 : Fin 2) >> ((1 : Fin 2) >> r)))

private inductive StackMode where
  | mode0  : StackMode
  | modeD0 : StackMode
  | modeD1 : StackMode
  deriving DecidableEq

private def encUnary : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encUnary R)

private def evalStackCfg : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mode0,  L, R => ⟨some 0, ⟨(0 : Fin 2), encUnary L, encUnary R⟩⟩
  | .modeD0, L, R => ((encUnary L) <{{(3 : Fin 6)}} ((0 : Fin 2) >> encUnary R))
  | .modeD1, L, R => ((encUnary L) <{{(3 : Fin 6)}} ((1 : Fin 2) >> ((0 : Fin 2) >> encUnary R)))

private abbrev evalStackCfg1 := evalStackCfg

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R

private abbrev IsInStackSystem1 := IsInStackSystem

private def bumpR : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R

private theorem zero_cons_encUnary_eq (R : List ℕ) :
    (0 : Fin 2) >> ((1 : Fin 2) >> encUnary R) =
    (0 : Fin 2) >> encUnary (bumpR R) := by
  cases R with
  | nil => simp [encUnary, bumpR]
  | cons d R' =>
    have h : 1 * (d + 1) + 1 = (1 * d + 1) + 1 := by omega
    change (0 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * d + 1)) +> _)) =
      (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * (d + 1) + 1)) +> _)
    rw [h]
    simp

private def nonSurjWitness : ListBlank (Fin 2) :=
  (1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> default)))

private theorem encUnary_ne_witness (L : List ℕ) : encUnary L ≠ nonSurjWitness := by
  intro h
  cases L with
  | nil =>
    have hh : (encUnary []).head = nonSurjWitness.head := congrArg ListBlank.head h
    revert hh; simp [encUnary, nonSurjWitness]
  | cons d L' =>
    cases d with
    | zero =>
      cases L' with
      | nil =>
        have hh : (encUnary [0]).tail.tail.tail.head = nonSurjWitness.tail.tail.tail.head :=
          congrArg (fun s => s.tail.tail.tail.head) h
        revert hh; simp [encUnary, nonSurjWitness]
      | cons d₂ L'' =>
        have hh : (encUnary (0 :: d₂ :: L'')).tail.tail.head = nonSurjWitness.tail.tail.head :=
          congrArg (fun s => s.tail.tail.head) h
        revert hh; simp [encUnary, nonSurjWitness]
    | succ d₁ =>
      have hh : (encUnary ((d₁ + 1) :: L')).tail.head = nonSurjWitness.tail.head :=
        congrArg (fun s => s.tail.head) h
      revert hh; simp [encUnary, nonSurjWitness]

private inductive ScanWord0555 where
  | w10  : ScanWord0555
  | w010 : ScanWord0555

private def evalScanLeft (base : ListBlank (Fin 2)) : List ScanWord0555 → ListBlank (Fin 2)
  | [] => base << (1 : Fin 2)
  | .w10 :: ws => ((evalScanLeft base ws) << (0 : Fin 2)) << (1 : Fin 2)
  | .w010 :: ws => (((evalScanLeft base ws) << (0 : Fin 2)) << (1 : Fin 2)) << (0 : Fin 2)

private theorem drain_encUnary_D :
    ∀ (L : List ℕ) (c : ℕ) (R : List ℕ),
      ∃ cfg', (((encUnary L) <{{(3 : Fin 6)}}
        ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺ cfg') ∧
        IsInStackSystem cfg'
  | [], c, R => by
    have hc : 1 * c + 1 = c + 1 := by omega
    have hs : step target_tm
        ((encUnary []) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
          ((0 : Fin 2) >> encUnary R))) =
        some
          ⟨some 0,
            ⟨(0 : Fin 2), encUnary [],
              ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R))⟩⟩ := by
      simp [step, target_tm, Tape.move, Tape.write, encUnary]
    have heq : evalStackCfg .mode0 [] (c :: R) =
        ⟨some 0,
          ⟨(0 : Fin 2), encUnary [],
            ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R))⟩⟩ := by
      simp [evalStackCfg, encUnary]
    rw [← heq] at hs
    exact ⟨evalStackCfg .mode0 [] (c :: R), step_one hs, ⟨.mode0, [], c :: R, rfl⟩⟩
  | a :: L, c, R => by
    let l₀ : ListBlank (Fin 2) := (0 : Fin 2) >> encUnary L
    have ha : 1 * a + 1 = a + 1 := by omega
    have h_enc : encUnary (a :: L) = (l₀ <+ (([1] : List (Fin 2)) ^ a)) << (1 : Fin 2) := by
      change (([1] : List (Fin 2)) ^ (1 * a + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encUnary L) = _
      rw [ha, pow_succ_one, pow_one_zero]
    have h₁ := sweep_D_to_C (l₀ <+ (([1] : List (Fin 2)) ^ a)) c (encUnary R)
    rw [zero_cons_encUnary_eq R] at h₁
    have h₂ :=
      shift_C_left_1 a l₀ ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary (bumpR R)))
    have h₁₂ :
        ((encUnary (a :: L)) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
          ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
        (l₀ <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ (a + c)) +>
          ((0 : Fin 2) >> encUnary (bumpR R)))) := by
      rw [h_enc]
      simpa only [append_ones_add a c ((0 : Fin 2) >> encUnary (bumpR R))] using
        step_plus_star_trans h₁ h₂
    have h₃ : step target_tm
        (l₀ <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ (a + c)) +>
          ((0 : Fin 2) >> encUnary (bumpR R)))) =
        some ((encUnary L) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ ((a + c) + 1)) +>
          ((0 : Fin 2) >> encUnary (bumpR R)))) := by
      simp [step, target_tm, Tape.move, Tape.write, l₀]
    rcases drain_encUnary_D L ((a + c) + 1) (bumpR R) with ⟨cfg', h₄, h_in⟩
    exact ⟨cfg', step_plus_trans (step_plus_trans h₁₂ (step_one h₃)) h₄, h_in⟩

private theorem rule_modeD_pop_left (a : ℕ) (L : List ℕ) (c : ℕ) (R : List ℕ) :
    ((encUnary (a :: L)) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
      ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
    ((encUnary L) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ ((a + c) + 1)) +>
      ((0 : Fin 2) >> encUnary (bumpR R)))) := by
  let l₀ : ListBlank (Fin 2) := (0 : Fin 2) >> encUnary L
  have ha : 1 * a + 1 = a + 1 := by omega
  have h_enc : encUnary (a :: L) = (l₀ <+ (([1] : List (Fin 2)) ^ a)) << (1 : Fin 2) := by
    change (([1] : List (Fin 2)) ^ (1 * a + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encUnary L) = _
    rw [ha, pow_succ_one, pow_one_zero]
  have h₁ := sweep_D_to_C (l₀ <+ (([1] : List (Fin 2)) ^ a)) c (encUnary R)
  rw [zero_cons_encUnary_eq R] at h₁
  have h₂ := shift_C_left_1 a l₀ ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary (bumpR R)))
  have h₁₂ :
      ((encUnary (a :: L)) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
        ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
      (l₀ <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ (a + c)) +>
        ((0 : Fin 2) >> encUnary (bumpR R)))) := by
    rw [h_enc]
    simpa only [append_ones_add a c ((0 : Fin 2) >> encUnary (bumpR R))] using step_plus_star_trans
      h₁ h₂
  have h₃ : step target_tm
      (l₀ <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ (a + c)) +>
        ((0 : Fin 2) >> encUnary (bumpR R)))) =
      some ((encUnary L) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ ((a + c) + 1)) +>
        ((0 : Fin 2) >> encUnary (bumpR R)))) := by
    simp [step, target_tm, Tape.move, Tape.write, l₀]
  exact step_plus_trans h₁₂ (step_one h₃)

private theorem drain_scan_ws (L : List ℕ) :
    ∀ (ws : List ScanWord0555) (c : ℕ) (R : List ℕ),
      ∃ cfg', (((evalScanLeft (encUnary L) ws) <{{(3 : Fin 6)}}
        ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺ cfg') ∧
        IsInStackSystem cfg'
  | [], c, R => by
    have h₁ := sweep_D_to_C (encUnary L) c (encUnary R)
    rw [zero_cons_encUnary_eq R] at h₁
    cases L with
    | nil =>
      have h₂ : step target_tm
          ((encUnary []) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
            ((0 : Fin 2) >> encUnary (bumpR R)))) =
          some ((encUnary []) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ (c + 1)) +>
            ((0 : Fin 2) >> encUnary (bumpR R)))) := by
        simp [step, target_tm, Tape.move, Tape.write, encUnary]
      rcases drain_encUnary_D [] (c + 1) (bumpR R) with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans h₁ (step_one h₂)) h₃, h_in⟩
    | cons a L' =>
      let l₀ : ListBlank (Fin 2) := (0 : Fin 2) >> encUnary L'
      have h_enc : encUnary (a :: L') = l₀ <+ (([1] : List (Fin 2)) ^ (1 * a + 1)) := by
        change (([1] : List (Fin 2)) ^ (1 * a + 1)) +>
          ((([0] : List (Fin 2)) ^ 1) +> encUnary L') = _
        rw [pow_one_zero]
      have h₂ := shift_C_left_1 (1 * a + 1) l₀
          ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary (bumpR R)))
      have h₁₂ :
          (((encUnary (a :: L')) << (1 : Fin 2)) <{{(3 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
          (l₀ <{{(2 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ ((1 * a + 1) + c)) +> ((0 : Fin 2) >> encUnary (bumpR R)))) :=
              by
        simpa only [h_enc, append_ones_add (1 * a + 1) c ((0 : Fin 2) >> encUnary (bumpR R))] using
          step_plus_star_trans h₁ h₂
      have h₃ : step target_tm
          (l₀ <{{(2 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ ((1 * a + 1) + c)) +> ((0 : Fin 2) >> encUnary (bumpR R)))) =
          some ((encUnary L') <{{(3 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ (((1 * a + 1) + c) + 1)) +>
              ((0 : Fin 2) >> encUnary (bumpR R)))) := by
        simp [step, target_tm, Tape.move, Tape.write, l₀]
      rcases drain_encUnary_D L' (((1 * a + 1) + c) + 1) (bumpR R) with ⟨cfg', h₄, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans h₁₂ (step_one h₃)) h₄, h_in⟩
  | .w10 :: ws, c, R => by
    have h₁ := sweep_D_to_C ((evalScanLeft (encUnary L) ws) << (0 : Fin 2)) c (encUnary R)
    rw [zero_cons_encUnary_eq R] at h₁
    have h₂ : step target_tm
        (((evalScanLeft (encUnary L) ws) << (0 : Fin 2)) <{{(2 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary (bumpR R)))) =
        some ((evalScanLeft (encUnary L) ws) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary (bumpR R)))) := by
      simp [step, target_tm, Tape.move, Tape.write]
    rcases drain_scan_ws L ws (c + 1) (bumpR R) with ⟨cfg', h₃, h_in⟩
    exact ⟨cfg', step_plus_trans (step_plus_trans h₁ (step_one h₂)) h₃, h_in⟩
  | .w010 :: ws, c, R => by
    have hc : 1 * c + 1 = c + 1 := by omega
    have h₁₂₃ :
        ((evalScanLeft (encUnary L) (.w010 :: ws)) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
        ((evalScanLeft (encUnary L) ws) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ 1) +>
            ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R))))) :=
      ⟨3, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft]⟩
    have h_enc :
        ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R)) = encUnary (c :: R) := by
      change _ = (([1] : List (Fin 2)) ^ (1 * c + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encUnary R)
      rw [hc, pow_one_zero]
    rw [h_enc] at h₁₂₃
    rcases drain_scan_ws L ws 1 (c :: R) with ⟨cfg', h₄, h_in⟩
    exact ⟨cfg', step_plus_trans h₁₂₃ h₄, h_in⟩

private theorem turn_B_on_zero (L : List ℕ) (ws : List ScanWord0555) (R : List ℕ) :
    ∃ cfg',
      (((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary R)) [target_tm]⊢⁺
        cfg') ∧
      IsInStackSystem cfg' := by
  have h_to_C : ∃ (c₀ : ℕ) (R₀ : List ℕ),
      ((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary R)) [target_tm]⊢⁺
      ((evalScanLeft (encUnary L) ws) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c₀) +>
        ((0 : Fin 2) >> encUnary R₀))) := by
    cases R with
    | nil =>
      refine ⟨1, [], step_one ?_⟩
      simp [step, target_tm, Tape.move, Tape.write, encUnary]
    | cons d R' =>
      refine ⟨(1 * d + 1) + 1, R', step_one ?_⟩
      simp [step, target_tm, Tape.move, Tape.write, encUnary]
  rcases h_to_C with ⟨c₀, R₀, hC⟩
  cases ws with
  | nil =>
    cases L with
    | nil =>
      have h₂ :
          ((evalScanLeft (encUnary []) []) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c₀) +>
            ((0 : Fin 2) >> encUnary R₀))) [target_tm]⊢⁺
          ((encUnary []) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ (c₀ + 2)) +>
            ((0 : Fin 2) >> encUnary R₀))) :=
        ⟨2, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft, encUnary]⟩
      rcases drain_encUnary_D [] (c₀ + 2) R₀ with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans hC h₂) h₃, h_in⟩
    | cons a L' =>
      let l₀ : ListBlank (Fin 2) := (0 : Fin 2) >> encUnary L'
      have h_enc : evalScanLeft (encUnary (a :: L')) [] = l₀ <+
        (([1] : List (Fin 2)) ^ ((1 * a + 1) + 1)) := by
        change ((encUnary (a :: L')) << (1 : Fin 2)) =
          ((([1] : List (Fin 2)) ^ ((1 * a + 1) + 1)) +> l₀)
        rw [pow_succ_one]
        change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * a + 1)) +>
          ((([0] : List (Fin 2)) ^ 1) +> encUnary L')) = _
        rw [pow_one_zero]
      have h₂ :=
        shift_C_left_1 ((1 * a + 1) + 1) l₀ ((([1] : List (Fin 2)) ^ c₀) +>
          ((0 : Fin 2) >> encUnary R₀))
      have h₁₂ :
          ((evalScanLeft (encUnary (a :: L')) []) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary R))
            [target_tm]⊢⁺
          (l₀ <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ (((1 * a + 1) + 1) + c₀)) +>
            ((0 : Fin 2) >> encUnary R₀))) := by
        simpa only [h_enc, append_ones_add ((1 * a + 1) + 1) c₀ ((0 : Fin 2) >> encUnary R₀)] using
          step_plus_star_trans hC h₂
      have h₃ : step target_tm
          (l₀ <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ (((1 * a + 1) + 1) + c₀)) +>
            ((0 : Fin 2) >> encUnary R₀))) =
          some ((encUnary L') <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ ((((1 * a + 1) + 1) + c₀) +
            1)) +> ((0 : Fin 2) >> encUnary R₀))) := by
        simp [step, target_tm, Tape.move, Tape.write, l₀]
      rcases drain_encUnary_D L' ((((1 * a + 1) + 1) + c₀) + 1) R₀ with ⟨cfg', h₄, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans h₁₂ (step_one h₃)) h₄, h_in⟩
  | cons w ws' =>
    cases w with
    | w10 =>
      have h₂ :
          ((evalScanLeft (encUnary L) (.w10 :: ws')) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c₀)
            +> ((0 : Fin 2) >> encUnary R₀))) [target_tm]⊢⁺
          ((evalScanLeft (encUnary L) ws') <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ (c₀ + 2)) +>
            ((0 : Fin 2) >> encUnary R₀))) :=
        ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft]⟩
      rcases drain_scan_ws L ws' (c₀ + 2) R₀ with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans hC h₂) h₃, h_in⟩
    | w010 =>
      have h₂ : step target_tm
          ((evalScanLeft (encUnary L) (.w010 :: ws')) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c₀)
            +> ((0 : Fin 2) >> encUnary R₀))) =
          some ((evalScanLeft (encUnary L) (.w10 :: ws')) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^
            (c₀ + 1)) +> ((0 : Fin 2) >> encUnary R₀))) := by
        simp [step, target_tm, Tape.move, Tape.write, evalScanLeft]
      rcases drain_scan_ws L (.w10 :: ws') (c₀ + 1) R₀ with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans hC (step_one h₂)) h₃, h_in⟩

private theorem eat_pairs_B (L : List ℕ) (r : ListBlank (Fin 2)) :
    ∀ (k : ℕ) (ws : List ScanWord0555),
      ∃ (ws' : List ScanWord0555),
        ((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +>
          r)) [target_tm]⊢*
        ((evalScanLeft (encUnary L) ws') {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (k % 2)) +> r))
  | 0, ws => ⟨ws, ⟨0, rfl⟩⟩
  | 1, ws => ⟨ws, ⟨0, rfl⟩⟩
  | k + 2, ws => by
    have h₁ :
        ((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (k + 2)) +>
          r)) [target_tm]⊢*
        ((evalScanLeft (encUnary L) (.w10 :: ws)) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +>
          r)) :=
      ⟨2, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft]⟩
    rcases eat_pairs_B L r k (.w10 :: ws) with ⟨ws', h₂⟩
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    refine ⟨ws', ?_⟩
    rw [hmod]
    exact step_star_trans h₁ h₂

private theorem scan_encUnary (L : List ℕ) :
    ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555),
      ∃ cfg', (((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}>
        ((([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
  | [], k, ws => by
    rcases eat_pairs_B L ((0 : Fin 2) >> encUnary []) k ws with ⟨ws', h_eat⟩
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at h_eat
      rcases turn_B_on_zero L ws' [] with ⟨cfg', h_turn, h_in⟩
      exact ⟨cfg', step_star_plus_trans h_eat h_turn, Or.inl h_in⟩
    · rw [h1] at h_eat
      let cfg_halt : Cfg (Fin 2) (Fin 6) :=
        ⟨some 5,
          ⟨(0 : Fin 2), ((evalScanLeft (encUnary L) ws') << (0 : Fin 2)) << (1 : Fin 2), default⟩⟩
      have h_halt :
          ((evalScanLeft (encUnary L) ws') {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ 1) +>
            ((0 : Fin 2) >> encUnary []))) [target_tm]⊢⁺
          cfg_halt :=
            ⟨2, by omega,
              by simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary, cfg_halt]⟩
      exact ⟨cfg_halt, step_star_plus_trans h_eat h_halt, Or.inr (by
        simp [step, target_tm, cfg_halt])⟩
  | d :: R', k, ws => by
    rcases eat_pairs_B L ((0 : Fin 2) >> encUnary (d :: R')) k ws with ⟨ws', h_eat⟩
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at h_eat
      rcases turn_B_on_zero L ws' (d :: R') with ⟨cfg', h_turn, h_in⟩
      exact ⟨cfg', step_star_plus_trans h_eat h_turn, Or.inl h_in⟩
    · rw [h1] at h_eat
      have h_cross :
          ((evalScanLeft (encUnary L) ws') {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ 1) +>
            ((0 : Fin 2) >> encUnary (d :: R')))) [target_tm]⊢⁺
          ((evalScanLeft (encUnary L) (.w010 :: ws')) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (1
            * d)) +> ((0 : Fin 2) >> encUnary R'))) :=
        ⟨3, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft, encUnary]⟩
      rcases scan_encUnary L R' (1 * d) (.w010 :: ws') with ⟨cfg', h_rest, h_res⟩
      exact ⟨cfg', step_star_plus_trans h_eat (step_plus_trans h_cross h_rest), h_res⟩

private theorem step_stack0555 (m : StackMode) (L R : List ℕ) :
    ∃ cfg', ((evalStackCfg m L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mode0 =>
    cases R with
    | nil =>
      have h₁ : step target_tm (evalStackCfg .mode0 L []) =
          some ((evalScanLeft (encUnary L) []) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary [])) := by
        simp [step, target_tm, Tape.move, Tape.write, evalStackCfg, evalScanLeft, encUnary]
      rcases turn_B_on_zero L [] [] with ⟨cfg', h₂, h_in⟩
      exact ⟨cfg', step_plus_trans (step_one h₁) h₂, Or.inl h_in⟩
    | cons d R' =>
      have h₁ : step target_tm (evalStackCfg .mode0 L (d :: R')) =
          some ((evalScanLeft (encUnary L) []) {{(1 : Fin 6)}}>
            ((([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((0 : Fin 2) >> encUnary R'))) := by
        simp [step, target_tm, Tape.move, Tape.write, evalStackCfg, evalScanLeft, encUnary]
      rcases scan_encUnary L R' (1 * d + 1) [] with ⟨cfg', h₂, h_res⟩
      exact ⟨cfg', step_plus_trans (step_one h₁) h₂, h_res⟩
  | modeD0 =>
    rcases drain_encUnary_D L 0 R with ⟨cfg', hstep, hin⟩
    exact ⟨cfg', hstep, Or.inl hin⟩
  | modeD1 =>
    rcases drain_encUnary_D L 1 R with ⟨cfg', hstep, hin⟩
    exact ⟨cfg', hstep, Or.inl hin⟩

private theorem init_reaches_stack0555 : (init []) [target_tm]⊢⁺ evalStackCfg .mode0 [] [3] := by
  refine ⟨5, by omega, ?_⟩
  simp [multiStep, step, target_tm, Tape.move, Tape.write, init, Tape.mk₁, evalStackCfg, encUnary,
    Tape.mk₂]


private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encUnary (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encUnary (R.map Prod.fst)

/-- Total unary block weight `W(R) = ∑ (dᵢ + 1)` on the active stack `R`. -/
private def weightS : List ℕ → ℕ
  | [] => 0
  | d :: R => (d + 1) + weightS R

@[simp] private theorem weightS_nil : weightS [] = 0 := rfl
@[simp] private theorem weightS_cons (d : ℕ) (R : List ℕ) : weightS (d :: R) = (d + 1) + weightS R
  := rfl

private theorem weightS_bumpR (R : List ℕ) : weightS (bumpR R) = weightS R + 1 := by
  cases R with
  | nil => simp [bumpR, weightS]
  | cons d R' => simp [bumpR, weightS]; omega

/-- Exact stack output of `drain_scan_ws [] ws c R`. -/
private def drainScanOut : List ScanWord0555 → ℕ → List ℕ → List ℕ
  | [], c, R => (c + 1) :: bumpR R
  | .w10 :: ws, c, R => drainScanOut ws (c + 1) (bumpR R)
  | .w010 :: ws, c, R => drainScanOut ws 1 (c :: R)

private theorem weightS_drainScanOut :
    ∀ (ws : List ScanWord0555) (c : ℕ) (R : List ℕ),
      weightS (drainScanOut ws c R) = c + weightS R + 2 * ws.length + 3
  | [], c, R => by
    simp only [drainScanOut, weightS_cons, weightS_bumpR, List.length_nil]
    omega
  | .w10 :: ws, c, R => by
    simp only [drainScanOut, weightS_drainScanOut ws (c + 1) (bumpR R),
      weightS_bumpR, List.length_cons]
    omega
  | .w010 :: ws, c, R => by
    simp only [drainScanOut, weightS_drainScanOut ws 1 (c :: R),
      weightS_cons, List.length_cons]
    omega

private theorem drain_encUnary_D_nil (c : ℕ) (R : List ℕ) :
    (((encUnary []) <{{(3 : Fin 6)}}
      ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
    evalStackCfg .mode0 [] (c :: R)) := by
  have hs : step target_tm
      ((encUnary []) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) =
      some
        ⟨some 0,
          ⟨(0 : Fin 2), encUnary [],
            ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R))⟩⟩ := by
    simp [step, target_tm, Tape.move, Tape.write, encUnary]
  have heq : evalStackCfg .mode0 [] (c :: R) =
      ⟨some 0,
        ⟨(0 : Fin 2), encUnary [],
          ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R))⟩⟩ := by
    simp [evalStackCfg, encUnary]
  rw [← heq] at hs
  exact step_one hs

private theorem drain_scan_ws_nil_exact :
    ∀ (ws : List ScanWord0555) (c : ℕ) (R : List ℕ),
      (((evalScanLeft (encUnary []) ws) <{{(3 : Fin 6)}}
        ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
      evalStackCfg .mode0 [] (drainScanOut ws c R))
  | [], c, R => by
    have h₁ := sweep_D_to_C (encUnary []) c (encUnary R)
    rw [zero_cons_encUnary_eq R] at h₁
    have h₂ : step target_tm
        ((encUnary []) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ c) +>
          ((0 : Fin 2) >> encUnary (bumpR R)))) =
        some ((encUnary []) <{{(3 : Fin 6)}} ((([1] : List (Fin 2)) ^ (c + 1)) +>
          ((0 : Fin 2) >> encUnary (bumpR R)))) := by
      simp [step, target_tm, Tape.move, Tape.write, encUnary]
    exact step_plus_trans (step_plus_trans h₁ (step_one h₂)) (drain_encUnary_D_nil (c + 1) (bumpR
      R))
  | .w10 :: ws, c, R => by
    have h₁ := sweep_D_to_C ((evalScanLeft (encUnary []) ws) << (0 : Fin 2)) c (encUnary R)
    rw [zero_cons_encUnary_eq R] at h₁
    have h₂ : step target_tm
        (((evalScanLeft (encUnary []) ws) << (0 : Fin 2)) <{{(2 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary (bumpR R)))) =
        some ((evalScanLeft (encUnary []) ws) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary (bumpR R)))) := by
      simp [step, target_tm, Tape.move, Tape.write]
    exact step_plus_trans (step_plus_trans h₁ (step_one h₂))
      (drain_scan_ws_nil_exact ws (c + 1) (bumpR R))
  | .w010 :: ws, c, R => by
    have hc : 1 * c + 1 = c + 1 := by omega
    have h₁₂₃ :
        ((evalScanLeft (encUnary []) (.w010 :: ws)) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ c) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
        ((evalScanLeft (encUnary []) ws) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ 1) +>
            ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R))))) :=
      ⟨3, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft]⟩
    have h_enc :
        ((([1] : List (Fin 2)) ^ (c + 1)) +> ((0 : Fin 2) >> encUnary R)) = encUnary (c :: R) := by
      change _ = (([1] : List (Fin 2)) ^ (1 * c + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encUnary R)
      rw [hc, pow_one_zero]
    rw [h_enc] at h₁₂₃
    exact step_plus_trans h₁₂₃ (drain_scan_ws_nil_exact ws 1 (c :: R))

private def turnBc0 : List ℕ → ℕ
  | [] => 1
  | d :: _ => (1 * d + 1) + 1

private def turnBR0 : List ℕ → List ℕ
  | [] => []
  | _ :: R' => R'

private theorem turnBc0_add_weightS (R : List ℕ) :
    turnBc0 R + weightS (turnBR0 R) = weightS R + 1 := by
  cases R with
  | nil => simp [turnBc0, turnBR0, weightS]
  | cons d R' => simp [turnBc0, turnBR0, weightS]; omega

private def turnBOut (ws : List ScanWord0555) (R : List ℕ) : List ℕ :=
  match ws with
  | [] => (turnBc0 R + 2) :: turnBR0 R
  | .w10 :: ws' => drainScanOut ws' (turnBc0 R + 2) (turnBR0 R)
  | .w010 :: ws' => drainScanOut (.w10 :: ws') (turnBc0 R + 1) (turnBR0 R)

/-- Indicator for whether the scan word list at a turnaround starts with `.w010`
 (which occurs iff `h_cross` just crossed a `d = 0` block with `k = 0`). -/
private def turnHeadBonus : List ScanWord0555 → ℕ
  | .w010 :: _ => 1
  | _ => 0

private theorem turnHeadBonus_le_one (ws : List ScanWord0555) : turnHeadBonus ws ≤ 1 := by
  cases ws with
  | nil => simp [turnHeadBonus]
  | cons w _ => cases w <;> simp [turnHeadBonus]

private theorem weightS_turnBOut (ws : List ScanWord0555) (R : List ℕ) :
    weightS (turnBOut ws R) = weightS R + 2 * ws.length + 4 + turnHeadBonus ws := by
  have h0 := turnBc0_add_weightS R
  cases ws with
  | nil =>
    simp only [turnBOut, turnHeadBonus, weightS_cons, List.length_nil]
    omega
  | cons w ws' =>
    cases w with
    | w10 =>
      simp only [turnBOut, turnHeadBonus, List.length_cons]
      rw [weightS_drainScanOut ws' (turnBc0 R + 2) (turnBR0 R)]
      omega
    | w010 =>
      simp only [turnBOut, turnHeadBonus, List.length_cons]
      rw [weightS_drainScanOut (.w10 :: ws') (turnBc0 R + 1) (turnBR0 R)]
      simp only [List.length_cons]
      omega

private theorem turn_B_on_zero_nil_exact (ws : List ScanWord0555) (R : List ℕ) :
    (((evalScanLeft (encUnary []) ws) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary R)) [target_tm]⊢⁺
    evalStackCfg .mode0 [] (turnBOut ws R)) := by
  have hC :
      ((evalScanLeft (encUnary []) ws) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary R)) [target_tm]⊢⁺
      ((evalScanLeft (encUnary []) ws) <{{(2 : Fin 6)}}
        ((([1] : List (Fin 2)) ^ (turnBc0 R)) +> ((0 : Fin 2) >> encUnary (turnBR0 R)))) := by
    cases R with
    | nil =>
      refine step_one ?_
      simp [step, target_tm, Tape.move, Tape.write, encUnary, turnBc0, turnBR0]
    | cons d R' =>
      refine step_one ?_
      simp [step, target_tm, Tape.move, Tape.write, encUnary, turnBc0, turnBR0]
  cases ws with
  | nil =>
    have h₂ :
        ((evalScanLeft (encUnary []) []) <{{(2 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ (turnBc0 R)) +>
            ((0 : Fin 2) >> encUnary (turnBR0 R)))) [target_tm]⊢⁺
        ((encUnary []) <{{(3 : Fin 6)}}
          ((([1] : List (Fin 2)) ^ (turnBc0 R + 2)) +> ((0 : Fin 2) >> encUnary (turnBR0 R)))) :=
      ⟨2, by omega,
        by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft, encUnary]⟩
    exact step_plus_trans (step_plus_trans hC h₂)
      (drain_encUnary_D_nil (turnBc0 R + 2) (turnBR0 R))
  | cons w ws' =>
    cases w with
    | w10 =>
      have h₂ :
          ((evalScanLeft (encUnary []) (.w10 :: ws')) <{{(2 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ (turnBc0 R)) +>
              ((0 : Fin 2) >> encUnary (turnBR0 R)))) [target_tm]⊢⁺
          ((evalScanLeft (encUnary []) ws') <{{(3 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ (turnBc0 R + 2)) +> ((0 : Fin 2) >> encUnary (turnBR0 R)))) :=
        ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft]⟩
      exact step_plus_trans (step_plus_trans hC h₂)
        (drain_scan_ws_nil_exact ws' (turnBc0 R + 2) (turnBR0 R))
    | w010 =>
      have h₂ : step target_tm
          ((evalScanLeft (encUnary []) (.w010 :: ws')) <{{(2 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ (turnBc0 R)) +> ((0 : Fin 2) >> encUnary (turnBR0 R)))) =
          some ((evalScanLeft (encUnary []) (.w10 :: ws')) <{{(3 : Fin 6)}}
            ((([1] : List (Fin 2)) ^ (turnBc0 R + 1)) +> ((0 : Fin 2) >> encUnary (turnBR0 R)))) :=
              by
        simp [step, target_tm, Tape.move, Tape.write, evalScanLeft]
      exact step_plus_trans (step_plus_trans hC (step_one h₂))
        (drain_scan_ws_nil_exact (.w10 :: ws') (turnBc0 R + 1) (turnBR0 R))

private def eatPairsWs : ℕ → List ScanWord0555 → List ScanWord0555
  | 0, ws => ws
  | 1, ws => ws
  | k + 2, ws => eatPairsWs k (.w10 :: ws)

private theorem length_eatPairsWs :
    ∀ (k : ℕ) (ws : List ScanWord0555),
      2 * (eatPairsWs k ws).length + k % 2 = 2 * ws.length + k
  | 0, ws => by simp [eatPairsWs]
  | 1, ws => by simp [eatPairsWs]
  | k + 2, ws => by
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    have ih := length_eatPairsWs k (.w10 :: ws)
    simp only [eatPairsWs, hmod, List.length_cons] at ih ⊢
    omega

private theorem eat_pairs_B_exact (L : List ℕ) (r : ListBlank (Fin 2)) :
    ∀ (k : ℕ) (ws : List ScanWord0555),
      ((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +>
        r)) [target_tm]⊢*
      ((evalScanLeft (encUnary L) (eatPairsWs k ws)) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (k %
        2)) +> r))
  | 0, ws => ⟨0, rfl⟩
  | 1, ws => ⟨0, rfl⟩
  | k + 2, ws => by
    have h₁ :
        ((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (k + 2)) +>
          r)) [target_tm]⊢*
        ((evalScanLeft (encUnary L) (.w10 :: ws)) {{(1 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +>
          r)) :=
      ⟨2, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft]⟩
    have h₂ := eat_pairs_B_exact L r k (.w10 :: ws)
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    simp only [eatPairsWs, hmod]
    exact step_star_trans h₁ h₂

/-- Exact output of `scan_encUnary [] R k ws` under the parity invariant `(weightS R + k) % 2 =
    0`. -/
private def scanOut : List ℕ → ℕ → List ScanWord0555 → List ℕ
  | [], k, ws => turnBOut (eatPairsWs k ws) []
  | d :: R', k, ws =>
    if k % 2 = 0 then
      turnBOut (eatPairsWs k ws) (d :: R')
    else
      scanOut R' (1 * d) (.w010 :: eatPairsWs k ws)

private theorem turnHeadBonus_eatPairsWs :
    ∀ (k : ℕ) (ws : List ScanWord0555),
      turnHeadBonus (eatPairsWs k ws) ≤ turnHeadBonus ws
  | 0, ws => le_refl _
  | 1, ws => le_refl _
  | k + 2, ws => by
    simp only [eatPairsWs]
    have ih := turnHeadBonus_eatPairsWs k (.w10 :: ws)
    have h0 : turnHeadBonus (.w10 :: ws) = 0 := rfl
    omega

private theorem weightS_scanOut :
    ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555),
      (weightS R + k) % 2 = 0 →
      weightS R + k + 2 * ws.length + 4 ≤ weightS (scanOut R k ws) ∧
      weightS (scanOut R k ws) ≤ weightS R + k + 2 * ws.length + 5
  | [], k, ws, hev => by
    have hk0 : k % 2 = 0 := by simpa [weightS] using hev
    have hlen := length_eatPairsWs k ws
    have hb := turnHeadBonus_le_one (eatPairsWs k ws)
    simp only [scanOut, weightS_turnBOut, weightS_nil]
    omega
  | d :: R', k, ws, hev => by
    have hlen := length_eatPairsWs k ws
    have hb := turnHeadBonus_le_one (eatPairsWs k ws)
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp only [scanOut, h0, ↓reduceIte, weightS_turnBOut]
      omega
    · have h_not0 : ¬(k % 2 = 0) := by omega
      have hev' : (weightS R' + 1 * d) % 2 = 0 := by
        simp only [weightS_cons] at hev
        omega
      have ih := weightS_scanOut R' (1 * d) (.w010 :: eatPairsWs k ws) hev'
      simp only [scanOut, h_not0, ↓reduceIte, List.length_cons, weightS_cons] at ih ⊢
      omega

/-- Parity-Scan / Non-Halting Shield Lemma: whenever `(weightS R + k) % 2 = 0`,
 `scan_encUnary [] R k ws` never reaches the `R = [] ∧ k % 2 = 1` halting branch
 and always returns to `evalStackCfg .mode0 [] (scanOut R k ws)`. -/
private theorem scan_encUnary_nil_exact :
    ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555),
      (weightS R + k) % 2 = 0 →
      (((evalScanLeft (encUnary []) ws) {{(1 : Fin 6)}}>
        ((([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺
      evalStackCfg .mode0 [] (scanOut R k ws))
  | [], k, ws, hev => by
    have hk0 : k % 2 = 0 := by simpa [weightS] using hev
    have h_eat := eat_pairs_B_exact [] ((0 : Fin 2) >> encUnary []) k ws
    rw [hk0] at h_eat
    exact step_star_plus_trans h_eat (turn_B_on_zero_nil_exact (eatPairsWs k ws) [])
  | d :: R', k, ws, hev => by
    have h_eat := eat_pairs_B_exact [] ((0 : Fin 2) >> encUnary (d :: R')) k ws
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at h_eat
      simp only [scanOut, h0, ↓reduceIte]
      exact step_star_plus_trans h_eat (turn_B_on_zero_nil_exact (eatPairsWs k ws) (d :: R'))
    · rw [h1] at h_eat
      have h_not0 : ¬(k % 2 = 0) := by omega
      have hev' : (weightS R' + 1 * d) % 2 = 0 := by
        simp only [weightS_cons] at hev
        omega
      have h_cross :
          ((evalScanLeft (encUnary []) (eatPairsWs k ws)) {{(1 : Fin 6)}}>
            ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encUnary (d :: R')))) [target_tm]⊢⁺
          ((evalScanLeft (encUnary []) (.w010 :: eatPairsWs k ws)) {{(1 : Fin 6)}}>
            ((([1] : List (Fin 2)) ^ (1 * d)) +> ((0 : Fin 2) >> encUnary R'))) :=
        ⟨3, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft, encUnary]⟩
      have h_rest := scan_encUnary_nil_exact R' (1 * d) (.w010 :: eatPairsWs k ws) hev'
      simp only [scanOut, h_not0, ↓reduceIte]
      exact step_star_plus_trans h_eat (step_plus_trans h_cross h_rest)

private def nextStack516 : List ℕ → List ℕ
  | [] => turnBOut [] []
  | d :: R' => scanOut R' (1 * d + 1) []

/-- Exact Weight Growth Theorem for this machine on odd-head stacks `(2 * j + 1) :: R'`:
 `weightS (nextStack516 ((2 * j + 1) :: R')) = weightS ((2 * j + 1) :: R') + 4`. -/
private theorem weightS_nextStack516_odd_head (j : ℕ) (R' : List ℕ) :
    weightS (nextStack516 ((2 * j + 1) :: R')) = weightS ((2 * j + 1) :: R') + 4 := by
  let k := 1 * (2 * j + 1) + 1
  have hk : k = 2 * j + 2 := by omega
  have hk0 : k % 2 = 0 := by omega
  have hlen := length_eatPairsWs k []
  have hb : turnHeadBonus (eatPairsWs k []) = 0 := by
    have hle := turnHeadBonus_eatPairsWs k []
    have h0 : turnHeadBonus [] = 0 := rfl
    omega
  change weightS (scanOut R' k []) = (2 * j + 1 + 1) + weightS R' + 4
  cases R' with
  | nil =>
    change weightS (turnBOut (eatPairsWs k []) []) = _
    rw [weightS_turnBOut, hb]
    simp only [hk0, weightS_nil, List.length_nil] at hlen ⊢
    omega
  | cons d2 R'' =>
    change weightS (if k % 2 = 0 then turnBOut (eatPairsWs k []) (d2 :: R'') else scanOut R'' (1 *
      d2) (.w010 :: eatPairsWs k [])) = _
    simp only [hk0, ↓reduceIte]
    rw [weightS_turnBOut, hb]
    simp only [hk0, List.length_nil] at hlen ⊢
    omega

/-- Weight Growth Bounds Theorem for this machine: every macro-step from `evalStackCfg .mode0 [] R`
 with `weightS R % 2 = 0` increases `weightS` by `+4` (or `+5` if a turnaround occurs on `d =
    0`). -/
private theorem weightS_nextStack516 (R : List ℕ) (hev : weightS R % 2 = 0) :
    weightS R + 4 ≤ weightS (nextStack516 R) ∧ weightS (nextStack516 R) ≤ weightS R + 5 := by
  cases R with
  | nil =>
    simp [nextStack516, weightS_turnBOut, turnHeadBonus]
  | cons d R' =>
    have hev' : (weightS R' + (1 * d + 1)) % 2 = 0 := by
      simp only [weightS_cons] at hev
      omega
    have hw := weightS_scanOut R' (1 * d + 1) [] hev'
    simp only [nextStack516, List.length_nil, weightS_cons] at hw ⊢
    omega

private theorem step_mode0_exact (R : List ℕ) (hev : weightS R % 2 = 0) :
    (evalStackCfg .mode0 [] R) [target_tm]⊢⁺
    (evalStackCfg .mode0 [] (nextStack516 R)) := by
  cases R with
  | nil =>
    have h₁ : step target_tm (evalStackCfg .mode0 [] []) =
        some ((evalScanLeft (encUnary []) []) {{(1 : Fin 6)}}> ((0 : Fin 2) >> encUnary [])) := by
      simp [step, target_tm, Tape.move, Tape.write, evalStackCfg, evalScanLeft, encUnary]
    exact step_plus_trans (step_one h₁) (turn_B_on_zero_nil_exact [] [])
  | cons d R' =>
    have hev' : (weightS R' + (1 * d + 1)) % 2 = 0 := by
      simp only [weightS_cons] at hev
      omega
    have h₁ : step target_tm (evalStackCfg .mode0 [] (d :: R')) =
        some ((evalScanLeft (encUnary []) []) {{(1 : Fin 6)}}>
          ((([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((0 : Fin 2) >> encUnary R'))) := by
      simp [step, target_tm, Tape.move, Tape.write, evalStackCfg, evalScanLeft, encUnary]
    exact step_plus_trans (step_one h₁) (scan_encUnary_nil_exact R' (1 * d + 1) [] hev')

/-- Even-weight non-halting shield predicate for this machine: `evalStackCfg .mode0 [] R` with
`weightS R
  % 2 = 0`. -/
private def EraInv516 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ R : List ℕ, weightS R % 2 = 0 ∧ cfg = evalStackCfg .mode0 [] R

private theorem init_reaches_eraInv516 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ EraInv516 cfg₀ :=
  ⟨evalStackCfg .mode0 [] [3], init_reaches_stack0555, [3], rfl, rfl⟩

private theorem eraInv516_nonhalting_step (cfg : Cfg (Fin 2) (Fin 6)) (h : EraInv516 cfg) :
    ∃ R' : List ℕ, (cfg [target_tm]⊢⁺ evalStackCfg .mode0 [] R') ∧ weightS R' ≥ 4 := by
  rcases h with ⟨R, hev, rfl⟩
  have hw := weightS_nextStack516 R hev
  exact ⟨nextStack516 R, step_mode0_exact R hev, by omega⟩

-- ============================================================================
-- Section 8: 3-Element 2-Counter Hub H_c(a, z), Residue Dispatch & Era Map
-- ============================================================================

/-- 3-element 2-counter Hub family `H_c(a, z) = [2a + 4, 2z + a + c, z]` for this machine. -/
private def hubCfg (c a z : ℕ) : List ℕ :=
  [2 * a + 4, 2 * z + a + c, z]

/-- Weight of `hubCfg c a z`: `W(H_c(a, z)) = 3 * a + 3 * z + c + 7`. -/
private theorem weightS_hubCfg (c a z : ℕ) :
    weightS (hubCfg c a z) = 3 * a + 3 * z + c + 7 := by
  simp only [hubCfg, weightS_cons, weightS_nil]
  omega

/-- Whenever `a + z + c` is odd, `hubCfg c a z` has even weight `W(H_c(a, z)) ≡ 0 (mod 2)`
 and lies inside the non-halting parity shield `EraInv516`. -/
private theorem weightS_hubCfg_even (c a z : ℕ) (h : (a + z + c) % 2 = 1) :
    weightS (hubCfg c a z) % 2 = 0 := by
  rw [weightS_hubCfg]
  omega

private theorem eatPairsWs_two_mul :
    ∀ (m : ℕ) (ws : List ScanWord0555),
      eatPairsWs (2 * m) ws = List.replicate m ScanWord0555.w10 ++ ws
  | 0, ws => rfl
  | m + 1, ws => by
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, eatPairsWs, eatPairsWs_two_mul m (.w10 :: ws),
      List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem eatPairsWs_two_mul_add_one :
    ∀ (m : ℕ) (ws : List ScanWord0555),
      eatPairsWs (2 * m + 1) ws = List.replicate m ScanWord0555.w10 ++ ws
  | 0, ws => rfl
  | m + 1, ws => by
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, eatPairsWs, eatPairsWs_two_mul_add_one m (.w10 :: ws),
      List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem drainScanOut_replicate_w10_cons :
    ∀ (m c d : ℕ) (R : List ℕ),
      drainScanOut (List.replicate m ScanWord0555.w10) c (d :: R) =
        (c + m + 1) :: (d + m + 1) :: R
  | 0, c, d, R => by simp [drainScanOut, bumpR]
  | m + 1, c, d, R => by
    rw [List.replicate_succ, drainScanOut]
    dsimp [bumpR]
    rw [drainScanOut_replicate_w10_cons m (c + 1) (d + 1) R]
    have h1 : c + 1 + m + 1 = c + (m + 1) + 1 := by omega
    have h2 : d + 1 + m + 1 = d + (m + 1) + 1 := by omega
    rw [h1, h2]

private theorem drainScanOut_replicate_w10_nil (m c : ℕ) :
    drainScanOut (List.replicate m ScanWord0555.w10) c [] =
      [c + m + 1, m] := by
  cases m with
  | zero => simp only [List.replicate_zero, drainScanOut, bumpR]
  | succ m =>
    rw [List.replicate_succ, drainScanOut]
    dsimp [bumpR]
    rw [drainScanOut_replicate_w10_cons m (c + 1) 0 []]
    have h1 : c + 1 + m + 1 = c + (m + 1) + 1 := by omega
    have h2 : 0 + m + 1 = m + 1 := by omega
    rw [h1, h2]

private theorem drainScanOut_replicate_append :
    ∀ (m : ℕ) (ws : List ScanWord0555) (c d : ℕ) (R : List ℕ),
      drainScanOut (List.replicate m ScanWord0555.w10 ++ ws) c (d :: R) =
        drainScanOut ws (c + m) ((d + m) :: R)
  | 0, ws, c, d, R => by simp
  | m + 1, ws, c, d, R => by
    rw [List.replicate_succ, List.cons_append, drainScanOut]
    dsimp [bumpR]
    rw [drainScanOut_replicate_append m ws (c + 1) (d + 1) R]
    have h1 : c + 1 + m = c + (m + 1) := by omega
    have h2 : d + 1 + m = d + (m + 1) := by omega
    rw [h1, h2]

private theorem scanOut_cons_even_succ (d : ℕ) (R : List ℕ) (m : ℕ) (ws : List ScanWord0555) :
    scanOut (d :: R) (2 * (m + 1)) ws =
      drainScanOut (List.replicate m ScanWord0555.w10 ++ ws) (d + 4) R := by
  have hmod : (2 * (m + 1)) % 2 = 0 := by omega
  have heat : eatPairsWs (2 * (m + 1)) ws = .w10 :: (List.replicate m ScanWord0555.w10 ++ ws) := by
    rw [eatPairsWs_two_mul (m + 1) ws, List.replicate_succ, List.cons_append]
  have hd : 1 * d + 1 + 1 + 2 = d + 4 := by omega
  simp only [scanOut, hmod, ↓reduceIte, heat, turnBOut, turnBc0, turnBR0, hd]

private theorem scanOut_cons_odd (d : ℕ) (R : List ℕ) (m : ℕ) (ws : List ScanWord0555) :
    scanOut (d :: R) (2 * m + 1) ws =
      scanOut R d (.w010 :: (List.replicate m ScanWord0555.w10 ++ ws)) := by
  have hmod : ¬((2 * m + 1) % 2 = 0) := by omega
  have hd : 1 * d = d := Nat.one_mul d
  simp only [scanOut, hmod, ↓reduceIte, eatPairsWs_two_mul_add_one, hd]

/-- 1-step symbolic rule for `[2M + 1, d]`. -/
private theorem step516_odd2 (M d : ℕ) :
    nextStack516 [2 * M + 1, d] = [d + M + 5, M] := by
  have hk : 1 * (2 * M + 1) + 1 = 2 * (M + 1) := by omega
  change scanOut [d] (1 * (2 * M + 1) + 1) [] = _
  rw [hk, scanOut_cons_even_succ d [] M [], List.append_nil,
    drainScanOut_replicate_w10_nil M (d + 4)]
  have h1 : d + 4 + M + 1 = d + M + 5 := by omega
  rw [h1]

/-- 1-step symbolic rule for `(2M + 1) :: d :: e :: R`. -/
private theorem step516_odd_cons (M d e : ℕ) (R : List ℕ) :
    nextStack516 ((2 * M + 1) :: d :: e :: R) = (d + M + 5) :: (e + M + 1) :: R := by
  have hk : 1 * (2 * M + 1) + 1 = 2 * (M + 1) := by omega
  change scanOut (d :: e :: R) (1 * (2 * M + 1) + 1) [] = _
  rw [hk, scanOut_cons_even_succ d (e :: R) M [], List.append_nil,
    drainScanOut_replicate_w10_cons M (d + 4) e R]
  have h1 : d + 4 + M + 1 = d + M + 5 := by omega
  have h2 : e + M + 1 = e + M + 1 := rfl
  rw [h1]

/-- 1-step symbolic rule for `[2M, 2(N + 2)]`. -/
private theorem step516_even_even2 (M N : ℕ) :
    nextStack516 [2 * M, 2 * (N + 2)] = [M + 2, N + M + 5, N] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * (N + 2)] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * (N + 2)) [] M [], List.append_nil]
  have hmod : (2 * (N + 2)) % 2 = 0 := by omega
  have heat : eatPairsWs (2 * (N + 2)) (.w010 :: List.replicate M ScanWord0555.w10) =
      .w10 :: (List.replicate (N + 1) ScanWord0555.w10 ++ (.w010 :: List.replicate M
        ScanWord0555.w10)) := by
    rw [eatPairsWs_two_mul (N + 2), List.replicate_succ, List.cons_append]
  change turnBOut (eatPairsWs (2 * (N + 2)) (.w010 :: List.replicate M ScanWord0555.w10)) [] = _
  rw [heat]
  dsimp only [turnBOut, turnBc0, turnBR0]
  rw [List.replicate_succ, List.cons_append, drainScanOut]
  dsimp [bumpR]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord0555.w10) 4 0 []]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M 1 (4 + N) [0 + N]]
  have h1 : 1 + M + 1 = M + 2 := by omega
  have h2 : 4 + N + M + 1 = N + M + 5 := by omega
  have h3 : 0 + N = N := by omega
  rw [h1, h2, h3]

/-- 1-step symbolic rule for `[2M, 2(N + 2), e]`. -/
private theorem step516_even_even3 (M N e : ℕ) :
    nextStack516 [2 * M, 2 * (N + 2), e] = [M + 2, e + N + M + 6, N] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * (N + 2), e] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * (N + 2)) [e] M [], List.append_nil,
    scanOut_cons_even_succ e [] (N + 1) (.w010 :: List.replicate M ScanWord0555.w10)]
  rw [List.replicate_succ, List.cons_append, drainScanOut]
  dsimp [bumpR]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord0555.w10) (e + 4 + 1) 0 []]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M 1 (e + 4 + 1 + N) [0 + N]]
  have h1 : 1 + M + 1 = M + 2 := by omega
  have h2 : e + 4 + 1 + N + M + 1 = e + N + M + 6 := by omega
  have h3 : 0 + N = N := by omega
  rw [h1, h2, h3]

/-- 1-step symbolic rule for `[2M, 2(N + 1), e, f]`. -/
private theorem step516_even_even4 (M N e f : ℕ) :
    nextStack516 [2 * M, 2 * (N + 1), e, f] = [M + 2, e + N + M + 5, f + N] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * (N + 1), e, f] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * (N + 1)) [e, f] M [], List.append_nil,
    scanOut_cons_even_succ e [f] N (.w010 :: List.replicate M ScanWord0555.w10)]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord0555.w10) (e + 4) f []]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M 1 (e + 4 + N) [f + N]]
  have h1 : 1 + M + 1 = M + 2 := by omega
  have h2 : e + 4 + N + M + 1 = e + N + M + 5 := by omega
  rw [h1, h2]

/-- 1-step symbolic rule for `[2M, 2N + 1, 2(K + 2)]`. -/
private theorem step516_even_odd_even3 (M N K : ℕ) :
    nextStack516 [2 * M, 2 * N + 1, 2 * (K + 2)] = [M + 2, N + M + 2, K + N + 4, K] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * N + 1, 2 * (K + 2)] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * N + 1) [2 * (K + 2)] M [], List.append_nil,
    scanOut_cons_odd (2 * (K + 2)) [] N (.w010 :: List.replicate M ScanWord0555.w10)]
  have heat : eatPairsWs (2 * (K + 2))
      (.w010 :: (List.replicate N ScanWord0555.w10 ++ (.w010 :: List.replicate M
        ScanWord0555.w10))) =
      .w10 :: (List.replicate (K + 1) ScanWord0555.w10 ++
        (.w010 :: (List.replicate N ScanWord0555.w10 ++ (.w010 :: List.replicate M
          ScanWord0555.w10)))) := by
    rw [eatPairsWs_two_mul (K + 2), List.replicate_succ, List.cons_append]
  change turnBOut (eatPairsWs (2 * (K + 2))
    (.w010 :: (List.replicate N ScanWord0555.w10 ++ (.w010 :: List.replicate M ScanWord0555.w10))))
      [] = _
  rw [heat]
  dsimp only [turnBOut, turnBc0, turnBR0]
  rw [List.replicate_succ, List.cons_append, drainScanOut]
  dsimp [bumpR]
  rw [drainScanOut_replicate_append K
    (.w010 :: (List.replicate N ScanWord0555.w10 ++ (.w010 :: List.replicate M ScanWord0555.w10)))
      4 0 []]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord0555.w10) 1 (4 + K) [0 +
    K]]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M 1 (1 + N) [4 + K + N, 0 + K]]
  have h1 : 1 + M + 1 = M + 2 := by omega
  have h2 : 1 + N + M + 1 = N + M + 2 := by omega
  have h3 : 4 + K + N = K + N + 4 := by omega
  have h4 : 0 + K = K := by omega
  rw [h1, h2, h3, h4]

private theorem step516_odd2_of_eq (d0 d1 M r0 r1 : ℕ)
    (h0 : d0 = 2 * M + 1) (hr0 : r0 = d1 + M + 5) (hr1 : r1 = M) :
    nextStack516 [d0, d1] = [r0, r1] := by
  rw [h0, hr0, hr1]; exact step516_odd2 M d1

private theorem step516_odd3_of_eq (d0 d1 d2 M r0 r1 : ℕ)
    (h0 : d0 = 2 * M + 1) (hr0 : r0 = d1 + M + 5) (hr1 : r1 = d2 + M + 1) :
    nextStack516 [d0, d1, d2] = [r0, r1] := by
  rw [h0, hr0, hr1]; exact step516_odd_cons M d1 d2 []

private theorem step516_odd4_of_eq (d0 d1 d2 d3 M r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M + 1) (hr0 : r0 = d1 + M + 5) (hr1 : r1 = d2 + M + 1) (hr2 : r2 = d3) :
    nextStack516 [d0, d1, d2, d3] = [r0, r1, r2] := by
  rw [h0, hr0, hr1, hr2]; exact step516_odd_cons M d1 d2 [d3]

private theorem step516_ee2_of_eq (d0 d1 M N r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * (N + 2))
    (hr0 : r0 = M + 2) (hr1 : r1 = N + M + 5) (hr2 : r2 = N) :
    nextStack516 [d0, d1] = [r0, r1, r2] := by
  rw [h0, h1, hr0, hr1, hr2]; exact step516_even_even2 M N

private theorem step516_ee3_of_eq (d0 d1 d2 M N r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * (N + 2))
    (hr0 : r0 = M + 2) (hr1 : r1 = d2 + N + M + 6) (hr2 : r2 = N) :
    nextStack516 [d0, d1, d2] = [r0, r1, r2] := by
  rw [h0, h1, hr0, hr1, hr2]; exact step516_even_even3 M N d2

private theorem step516_ee4_of_eq (d0 d1 d2 d3 M N r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * (N + 1))
    (hr0 : r0 = M + 2) (hr1 : r1 = d2 + N + M + 5) (hr2 : r2 = d3 + N) :
    nextStack516 [d0, d1, d2, d3] = [r0, r1, r2] := by
  rw [h0, h1, hr0, hr1, hr2]; exact step516_even_even4 M N d2 d3

private theorem step516_eoe3_of_eq (d0 d1 d2 M N K r0 r1 r2 r3 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * N + 1) (h2 : d2 = 2 * (K + 2))
    (hr0 : r0 = M + 2) (hr1 : r1 = N + M + 2) (hr2 : r2 = K + N + 4) (hr3 : r3 = K) :
    nextStack516 [d0, d1, d2] = [r0, r1, r2, r3] := by
  rw [h0, h1, h2, hr0, hr1, hr2, hr3]; exact step516_even_odd_even3 M N K

private theorem iter_nextStack516_one {R₁ R₂ : List ℕ} (h : nextStack516 R₁ = R₂) :
    nextStack516^[1] R₁ = R₂ := h

private theorem iter_nextStack516_step {n : ℕ} {R₁ R₂ R₃ : List ℕ}
    (h₁ : nextStack516 R₁ = R₂) (h₂ : nextStack516^[n] R₂ = R₃) :
    nextStack516^[n + 1] R₁ = R₃ := by
  rw [Function.iterate_succ_apply, h₁, h₂]

private theorem step_mode0_iter_exact :
    ∀ (n : ℕ) (R : List ℕ),
      (∀ j < n, weightS (nextStack516^[j] R) % 2 = 0) →
      (evalStackCfg .mode0 [] R) [target_tm]⊢*
      (evalStackCfg .mode0 [] (nextStack516^[n] R))
  | 0, R, _ => ⟨0, rfl⟩
  | n + 1, R, hpar => by
    have h0 : weightS R % 2 = 0 := hpar 0 (by omega)
    have hstep := step_mode0_exact R h0
    have hpar' : ∀ j < n, weightS (nextStack516^[j] (nextStack516 R)) % 2 = 0 := by
      intro j hj
      have hj' := hpar (j + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using hj'
    have hrest := step_mode0_iter_exact n (nextStack516 R) hpar'
    rw [Function.iterate_succ_apply]
    rcases step_plus_star_trans hstep hrest with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- Halving Hub Transition (`c = 8` for this machine):
 `H_8(2m, z) ->^1 H_6(m, z + m + 2)`. -/
private theorem hub516_c8_halve (m z : ℕ) :
    nextStack516^[1] (hubCfg 8 (2 * m) z) =
      hubCfg 6 m (z + m + 2) := by
  dsimp only [hubCfg]
  exact step516_ee3_of_eq _ _ _ (2 * m + 2) (z + m + 2) _ _ _ (by omega) (by omega) (by omega) (by
    omega) (by omega)

/-- Halving Hub Transition (`c = 6` for this machine):
 `H_6(2m, z) ->^1 H_7(m, z + m + 1)`. -/
private theorem hub516_c6_halve (m z : ℕ) :
    nextStack516^[1] (hubCfg 6 (2 * m) z) =
      hubCfg 7 m (z + m + 1) := by
  dsimp only [hubCfg]
  exact step516_ee3_of_eq _ _ _ (2 * m + 2) (z + m + 1) _ _ _ (by omega) (by omega) (by omega) (by
    omega) (by omega)

/-- Halving Hub Transition (`c = 10` for this machine):
 `H_10(2m, z) ->^1 H_5(m, z + m + 3)`. -/
private theorem hub516_c10_halve (m z : ℕ) :
    nextStack516^[1] (hubCfg 10 (2 * m) z) =
      hubCfg 5 m (z + m + 3) := by
  dsimp only [hubCfg]
  exact step516_ee3_of_eq _ _ _ (2 * m + 2) (z + m + 3) _ _ _ (by omega) (by omega) (by omega) (by
    omega) (by omega)

/-- Quartering Hub Transition (`c = 4q + 1` for this machine):
 `H_{4q + 1}(4m, 2k + 4) ->^2 H_{q + 12}(m, 2k + 3m + q + 3)`. -/
private theorem hub516_mod4_quarter (q m k : ℕ) :
    nextStack516^[2] (hubCfg (4 * q + 1) (4 * m) (2 * k + 4)) =
      hubCfg (q + 12) m (2 * k + 3 * m + q + 3) := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (4 * m + 2) (2 * k + 2 * m + 2 * q + 4)
    (k) (4 * m + 4) (2 * k + 6 * m + 2 * q + 8) (3 * k + 2 * m + 2 * q + 8) (k) (by omega) (by
      omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_ee4_of_eq _ _ _ _ (2 * m + 2) (k + 3 * m + q + 3) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Quartering Hub Transition (`c = 5` for this machine):
 `H_5(4m, 2k + 4) ->^2 H_13(m, (2k + 4) + 3m)`. -/
private theorem hub516_c5_quarter (m k : ℕ) :
    nextStack516^[2] (hubCfg 5 (4 * m) (2 * k + 4)) =
      hubCfg 13 m (2 * k + 3 * m + 4) := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (4 * m + 2) (2 * k + 2 * m + 6) (k) (4 *
    m + 4) (2 * k + 6 * m + 10) (3 * k + 2 * m + 10) (k) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_ee4_of_eq _ _ _ _ (2 * m + 2) (k + 3 * m + 4) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Odd-`a` Hub Exit (`c = 6` for this machine):
 `H_6(2m + 1, 2k + 4) ->^3 [4k + 4m + 28, 2k + 2m + 10]`. -/
private theorem hub516_c6_odd_exit (m k : ℕ) :
    nextStack516^[3] (hubCfg 6 (2 * m + 1) (2 * k + 4)) =
      [4 * k + 4 * m + 28, 2 * k + 2 * m + 10] := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (2 * m + 3) (2 * k + m + 7) (k) (2 * m +
    5) (2 * k + 3 * m + 12) (3 * k + m + 11) (k) (by omega) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd4_of_eq _ _ _ _ (m + 2) (2 * k + 4 * m + 19) (3 * k + 2
    * m + 14) (k) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_odd3_of_eq _ _ _ (k + 2 * m + 9) _ _ (by omega) (by
    omega) (by omega))

/-- Odd-`a` Hub Re-Entry (`c = 6 -> c = 10` in 4 steps for this machine):
 `H_6(2m + 1, 2k + 4) ->^4 H_10(k + m + 6, k + m + 3)`. -/
private theorem hub516_c6_odd_to_c10 (m k : ℕ) :
    nextStack516^[4] (hubCfg 6 (2 * m + 1) (2 * k + 4)) =
      hubCfg 10 (k + m + 6) (k + m + 3) := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (2 * m + 3) (2 * k + m + 7) (k) (2 * m +
    5) (2 * k + 3 * m + 12) (3 * k + m + 11) (k) (by omega) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd4_of_eq _ _ _ _ (m + 2) (2 * k + 4 * m + 19) (3 * k + 2
    * m + 14) (k) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (k + 2 * m + 9) (4 * k + 4 * m + 28) (2 *
    k + 2 * m + 10) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_ee2_of_eq _ _ (2 * k + 2 * m + 14) (k + m + 3) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Odd-`a` Hub Exit (`c = 7` for this machine):
 `H_7(2m + 1, z) ->^2 [2z + 4m + 18, z + 2m + 5]`. -/
private theorem hub516_c7_odd_exit (m z : ℕ) :
    nextStack516^[2] (hubCfg 7 (2 * m + 1) z) =
      [2 * z + 4 * m + 18, z + 2 * m + 5] := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (2 * m + 3) (z + m + 2) (2 * m + 5) (2 * z
    + 3 * m + 11) (z + m + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_odd3_of_eq _ _ _ (m + 2) _ _ (by omega) (by omega) (by
    omega))

/-- Odd-`a` Hub Re-Entry (`c = 7 -> c = 10` in 3 steps for this machine):
 `H_7(2m + 1, 2k + 1) ->^3 H_10(k + m + 4, k + m + 1)`. -/
private theorem hub516_c7_odd_to_c10 (m k : ℕ) :
    nextStack516^[3] (hubCfg 7 (2 * m + 1) (2 * k + 1)) =
      hubCfg 10 (k + m + 4) (k + m + 1) := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (2 * m + 3) (2 * k + m + 3) (2 * m + 5) (4
    * k + 3 * m + 13) (2 * k + m + 3) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (m + 2) (4 * k + 4 * m + 20) (2 * k + 2 *
    m + 6) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_ee2_of_eq _ _ (2 * k + 2 * m + 10) (k + m + 1) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Canonical Trunk-to-Hub Entry (`trunk_to_hub` for this machine):
 `C_0(k + 1) = [72(k + 1) + 8, 36(k + 1) + 2] ->^16 H_6(9(k + 1) + 5, 27(k + 1) + 16)`. -/
private theorem trunk516_to_hub (k : ℕ) :
    nextStack516^[16] [72 * (k + 1) + 8, 36 * (k + 1) + 2] =
      hubCfg 6 (9 * (k + 1) + 5) (27 * (k + 1) + 16) := by
  dsimp only [hubCfg]
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (36 * k + 40) (18 * k + 17) (36 * k + 42)
    (54 * k + 62) (18 * k + 17) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (18 * k + 21) (27 * k + 29) (18 * k + 23)
    (63 * k + 73) (27 * k + 29) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (9 * k + 11) (72 * k + 89) (36 * k + 41)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (36 * k + 44) (72 * k + 90) (36 * k + 44)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (36 * k + 45) (18 * k + 20) (36 * k + 47)
    (54 * k + 70) (18 * k + 20) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (18 * k + 23) (72 * k + 98) (36 * k + 44)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (36 * k + 49) (18 * k + 20) (36 * k + 51)
    (54 * k + 74) (18 * k + 20) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (18 * k + 25) (72 * k + 104) (36 * k +
    46) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (36 * k + 52) (18 * k + 21) (36 * k + 54)
    (54 * k + 78) (18 * k + 21) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (18 * k + 27) (27 * k + 37) (18 * k + 29)
    (63 * k + 91) (27 * k + 37) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (9 * k + 14) (72 * k + 110) (36 * k + 52)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (36 * k + 55) (18 * k + 24) (36 * k + 57)
    (54 * k + 84) (18 * k + 24) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (18 * k + 28) (72 * k + 117) (36 * k +
    53) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (36 * k + 58) (72 * k + 116) (36 * k + 58)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (36 * k + 58) (18 * k + 27) (36 * k + 60)
    (54 * k + 90) (18 * k + 27) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_ee3_of_eq _ _ _ (18 * k + 30) (27 * k + 43) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Period-27 Full Era Closure on Even `k = 2m + 2` (`C_0(2k + 2) ->^27 C_0(2k + 3)` for this
    machine). -/
private theorem era516_even (k : ℕ) :
    nextStack516^[27] [72 * (2 * k + 2) + 8, 36 * (2 * k + 2) + 2] =
      [72 * (2 * k + 3) + 8, 36 * (2 * k + 3) + 2] := by
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 76) (36 * k + 35) (72 * k + 78)
    (108 * k + 116) (36 * k + 35) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (36 * k + 39) (54 * k + 56) (36 * k + 41)
    (126 * k + 136) (54 * k + 56) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (18 * k + 20) (144 * k + 161) (72 * k +
    77) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (72 * k + 80) (144 * k + 162) (72 * k + 80)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 81) (36 * k + 38) (72 * k + 83)
    (108 * k + 124) (36 * k + 38) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (36 * k + 41) (144 * k + 170) (72 * k +
    80) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 85) (36 * k + 38) (72 * k + 87)
    (108 * k + 128) (36 * k + 38) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (36 * k + 43) (144 * k + 176) (72 * k +
    82) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 88) (36 * k + 39) (72 * k + 90)
    (108 * k + 132) (36 * k + 39) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (36 * k + 45) (54 * k + 64) (36 * k + 47)
    (126 * k + 154) (54 * k + 64) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (18 * k + 23) (144 * k + 182) (72 * k +
    88) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 91) (36 * k + 42) (72 * k + 93)
    (108 * k + 138) (36 * k + 42) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (36 * k + 46) (144 * k + 189) (72 * k +
    89) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (72 * k + 94) (144 * k + 188) (72 * k + 94)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 94) (36 * k + 45) (72 * k + 96)
    (108 * k + 144) (36 * k + 45) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (36 * k + 48) (54 * k + 70) (36 * k + 50)
    (126 * k + 169) (54 * k + 70) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (18 * k + 25) (63 * k + 84) (27 * k + 33)
    (18 * k + 27) (81 * k + 111) (90 * k + 121) (27 * k + 33) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd4_of_eq _ _ _ _ (9 * k + 13) (90 * k + 129) (99 * k +
    135) (27 * k + 33) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (45 * k + 64) (144 * k + 204) (72 * k +
    98) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (72 * k + 102) (36 * k + 47) (72 * k + 104)
    (108 * k + 154) (36 * k + 47) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (36 * k + 52) (54 * k + 75) (36 * k + 54)
    (126 * k + 180) (54 * k + 75) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (18 * k + 27) (63 * k + 88) (18 * k + 29)
    (135 * k + 196) (63 * k + 88) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (9 * k + 14) (144 * k + 215) (72 * k +
    103) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (72 * k + 107) (144 * k + 215) (72 * k +
    107) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (72 * k + 107) (144 * k + 219) (72 * k +
    107) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (72 * k + 109) (144 * k + 221) (72 * k +
    109) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_odd2_of_eq _ _ (72 * k + 110) _ _ (by omega) (by omega) (by
    omega))

/-- Period-27 Full Era Closure on `k ≡ 5 (mod 8)` (`C_0(8k + 5) ->^27 C_0(8k + 6)` for this
    machine). -/
private theorem era516_mod8_5 (k : ℕ) :
    nextStack516^[27] [72 * (8 * k + 5) + 8, 36 * (8 * k + 5) + 2] =
      [72 * (8 * k + 6) + 8, 36 * (8 * k + 6) + 2] := by
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 184) (144 * k + 89) (288 * k +
    186) (432 * k + 278) (144 * k + 89) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 93) (216 * k + 137) (144 * k +
    95) (504 * k + 325) (216 * k + 137) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (72 * k + 47) (576 * k + 377) (288 * k +
    185) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 188) (576 * k + 378) (288 * k +
    188) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 189) (144 * k + 92) (288 * k +
    191) (432 * k + 286) (144 * k + 92) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 95) (576 * k + 386) (288 * k +
    188) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 193) (144 * k + 92) (288 * k +
    195) (432 * k + 290) (144 * k + 92) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 97) (576 * k + 392) (288 * k +
    190) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 196) (144 * k + 93) (288 * k +
    198) (432 * k + 294) (144 * k + 93) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 99) (216 * k + 145) (144 * k +
    101) (504 * k + 343) (216 * k + 145) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (72 * k + 50) (576 * k + 398) (288 * k +
    196) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 199) (144 * k + 96) (288 * k +
    201) (432 * k + 300) (144 * k + 96) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 100) (576 * k + 405) (288 * k
    + 197) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 202) (576 * k + 404) (288 * k +
    202) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 202) (144 * k + 99) (288 * k +
    204) (432 * k + 306) (144 * k + 99) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 102) (216 * k + 151) (144 * k +
    104) (504 * k + 358) (216 * k + 151) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (72 * k + 52) (252 * k + 177) (72 * k +
    54) (540 * k + 386) (252 * k + 177) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (36 * k + 27) (270 * k + 191) (36 * k +
    29) (558 * k + 401) (270 * k + 191) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (18 * k + 14) (576 * k + 420) (288 * k +
    206) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 210) (144 * k + 101) (288 * k +
    212) (432 * k + 316) (144 * k + 101) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 106) (216 * k + 156) (144 * k +
    108) (504 * k + 369) (216 * k + 156) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (72 * k + 54) (252 * k + 184) (108 * k +
    76) (72 * k + 56) (324 * k + 240) (360 * k + 264) (108 * k + 76) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee4_of_eq _ _ _ _ (36 * k + 28) (162 * k + 119) (36 * k +
    30) (558 * k + 416) (270 * k + 195) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (18 * k + 15) (279 * k + 206) (18 * k +
    17) (567 * k + 422) (279 * k + 206) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (9 * k + 8) (576 * k + 435) (288 * k +
    215) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 217) (576 * k + 437) (288 * k +
    217) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_odd2_of_eq _ _ (288 * k + 218) _ _ (by omega) (by omega) (by
    omega))

/-- Period-27 Full Era Closure on `k ≡ 7 (mod 8)` (`C_0(8k + 7) ->^27 C_0(8k + 8)` for this
    machine). -/
private theorem era516_mod8_7 (k : ℕ) :
    nextStack516^[27] [72 * (8 * k + 7) + 8, 36 * (8 * k + 7) + 2] =
      [72 * (8 * k + 8) + 8, 36 * (8 * k + 8) + 2] := by
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 256) (144 * k + 125) (288 * k +
    258) (432 * k + 386) (144 * k + 125) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 129) (216 * k + 191) (144 * k +
    131) (504 * k + 451) (216 * k + 191) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (72 * k + 65) (576 * k + 521) (288 * k +
    257) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 260) (576 * k + 522) (288 * k +
    260) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 261) (144 * k + 128) (288 * k +
    263) (432 * k + 394) (144 * k + 128) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 131) (576 * k + 530) (288 * k
    + 260) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 265) (144 * k + 128) (288 * k +
    267) (432 * k + 398) (144 * k + 128) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 133) (576 * k + 536) (288 * k
    + 262) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 268) (144 * k + 129) (288 * k +
    270) (432 * k + 402) (144 * k + 129) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 135) (216 * k + 199) (144 * k +
    137) (504 * k + 469) (216 * k + 199) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (72 * k + 68) (576 * k + 542) (288 * k +
    268) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 271) (144 * k + 132) (288 * k +
    273) (432 * k + 408) (144 * k + 132) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 136) (576 * k + 549) (288 * k
    + 269) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 274) (576 * k + 548) (288 * k +
    274) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 274) (144 * k + 135) (288 * k +
    276) (432 * k + 414) (144 * k + 135) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (144 * k + 138) (216 * k + 205) (144 * k +
    140) (504 * k + 484) (216 * k + 205) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee3_of_eq _ _ _ (72 * k + 70) (252 * k + 240) (72 * k +
    72) (540 * k + 521) (252 * k + 240) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_eoe3_of_eq _ _ _ (36 * k + 36) (270 * k + 260) (126 * k +
    118) (36 * k + 38) (306 * k + 298) (396 * k + 382) (126 * k + 118) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee4_of_eq _ _ _ _ (18 * k + 19) (153 * k + 148) (18 * k +
    21) (567 * k + 554) (279 * k + 266) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (9 * k + 10) (576 * k + 569) (288 * k +
    277) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 284) (576 * k + 566) (288 * k +
    284) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_ee2_of_eq _ _ (288 * k + 283) (144 * k + 140) (288 * k +
    285) (432 * k + 428) (144 * k + 140) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd3_of_eq _ _ _ (144 * k + 142) (576 * k + 575) (288 * k
    + 283) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 287) (576 * k + 575) (288 * k +
    287) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 287) (576 * k + 579) (288 * k +
    287) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack516_step (step516_odd2_of_eq _ _ (288 * k + 289) (576 * k + 581) (288 * k +
    289) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack516_one (step516_odd2_of_eq _ _ (288 * k + 290) _ _ (by omega) (by omega) (by
    omega))

-- ============================================================================
-- Section 8B: Odd-Weight Parity Escape & Canonical Hub Halting Counterexamples
-- ============================================================================

/-- Any rightward scan in state `B` with odd remainder `k % 2 = 1` across a tail `R` of all-odd
 digits (`∀ d ∈ R,
   d % 2 = 1`) crosses every separator without turning around and halts at `R = []`. -/
private theorem scan_odd_tail_halts (L : List ℕ) :
    ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555),
      k % 2 = 1 → (∀ d ∈ R, d % 2 = 1) →
      ∃ cfg', (((evalScanLeft (encUnary L) ws) {{(1 : Fin 6)}}>
        ((([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> encUnary R))) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone
  | [], k, ws, hk, _ => by
    rcases eat_pairs_B L ((0 : Fin 2) >> encUnary []) k ws with ⟨ws', h_eat⟩
    rw [hk] at h_eat
    let cfg_halt : Cfg (Fin 2) (Fin 6) :=
      ⟨some 5,
        ⟨(0 : Fin 2), ((evalScanLeft (encUnary L) ws') << (0 : Fin 2)) << (1 : Fin 2), default⟩⟩
    have h_halt :
        ((evalScanLeft (encUnary L) ws') {{(1 : Fin 6)}}>
          ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encUnary []))) [target_tm]⊢⁺
        cfg_halt :=
      ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary, cfg_halt]⟩
    exact ⟨cfg_halt, step_star_plus_trans h_eat h_halt, by simp [step, target_tm, cfg_halt]⟩
  | d :: R', k, ws, hk, hR => by
    rcases eat_pairs_B L ((0 : Fin 2) >> encUnary (d :: R')) k ws with ⟨ws', h_eat⟩
    rw [hk] at h_eat
    have h_cross :
        ((evalScanLeft (encUnary L) ws') {{(1 : Fin 6)}}>
          ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encUnary (d :: R')))) [target_tm]⊢⁺
        ((evalScanLeft (encUnary L) (.w010 :: ws')) {{(1 : Fin 6)}}>
          ((([1] : List (Fin 2)) ^ (1 * d)) +> ((0 : Fin 2) >> encUnary R'))) :=
      ⟨3, by omega,
        by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanLeft, encUnary]⟩
    have hd : (1 * d) % 2 = 1 := by
      have hd0 := hR d (List.Mem.head _)
      omega
    have hR' : ∀ x ∈ R', x % 2 = 1 := fun x hx => hR x (List.Mem.tail _ hx)
    rcases scan_odd_tail_halts L R' (1 * d) (.w010 :: ws') hd hR' with ⟨cfg', h_rest, h_halt⟩
    exact ⟨cfg', step_star_plus_trans h_eat (step_plus_trans h_cross h_rest), h_halt⟩

/-- Any configuration `evalStackCfg .mode0 L (d :: R')` with even head `d % 2 = 0` and all-odd tail
 `∀ x ∈ R', x % 2 = 1` halts in a single scan pass (`⊢⁺`). -/
private theorem step_mode0_even_head_odd_tail_halts (L : List ℕ) (d : ℕ) (R' : List ℕ)
    (hd : d % 2 = 0) (hR' : ∀ x ∈ R', x % 2 = 1) :
    ∃ cfg', ((evalStackCfg .mode0 L (d :: R')) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h₁ : step target_tm (evalStackCfg .mode0 L (d :: R')) =
      some ((evalScanLeft (encUnary L) []) {{(1 : Fin 6)}}>
        ((([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((0 : Fin 2) >> encUnary R'))) := by
    simp [step, target_tm, Tape.move, Tape.write, evalStackCfg, evalScanLeft, encUnary]
  have hk : (1 * d + 1) % 2 = 1 := by omega
  rcases scan_odd_tail_halts L R' (1 * d + 1) [] hk hR' with ⟨cfg', h₂, h_halt⟩
  exact ⟨cfg', step_plus_trans (step_one h₁) h₂, h_halt⟩

/-- Concrete 2-round halting counterexample inside `EraInv516`:
 `R = [0, 0]` has even weight `weightS [0, 0] = 2 ≡ 0 (mod 2)` (`EraInv516`), steps in 1 round
 to `[4, 1]` with odd weight `7` (`turnHeadBonus = 1`), and halts on Round 2. -/
private theorem eraInv516_counterexample_0_0_halts :
    EraInv516 (evalStackCfg .mode0 [] [0, 0]) ∧
    ∃ cfg', ((evalStackCfg .mode0 [] [0, 0]) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨[0, 0], rfl, rfl⟩, ?_⟩
  have h1 : (evalStackCfg .mode0 [] [0, 0]) [target_tm]⊢⁺ (evalStackCfg .mode0 [] [4, 1]) :=
    step_mode0_exact [0, 0] rfl
  have hR' : ∀ x ∈ ([1] : List ℕ), x % 2 = 1 := by
    intro x hx; rcases List.mem_singleton.mp hx with rfl; rfl
  rcases step_mode0_even_head_odd_tail_halts [] 4 [1] rfl hR' with ⟨cfg', h2, hhalt⟩
  exact ⟨cfg', step_plus_trans h1 h2, hhalt⟩

/-- Concrete 4-round halting counterexample inside the canonical even-weight 3-element Hub `H_c(a,
  z)`:
 `hubCfg 8 5 4 = H_8(5, 4) = [14, 21, 4]` has `a + z + c = 17` odd (`weightS = 42` even, satisfying
 `EraInv516`), steps via `[14, 21, 4] ↦ [9, 19, 14, 0] ↦ [28, 19, 0] ↦ [16, 27, 9]` (where crossing
 into the trailing `0` flips `weightS` to `55` odd), and halts on Round 4. -/
private theorem hub516_c8_5_4_halts :
    EraInv516 (evalStackCfg .mode0 [] (hubCfg 8 5 4)) ∧
    nextStack516^[3] (hubCfg 8 5 4) = [16, 27, 9] ∧
    ∃ cfg', ((evalStackCfg .mode0 [] (hubCfg 8 5 4)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨hubCfg 8 5 4, weightS_hubCfg_even 8 5 4 rfl, rfl⟩, rfl, ?_⟩
  have h1 : (evalStackCfg .mode0 [] (hubCfg 8 5 4)) [target_tm]⊢⁺
      (evalStackCfg .mode0 [] [9, 19, 14, 0]) :=
    step_mode0_exact (hubCfg 8 5 4) rfl
  have h2 : (evalStackCfg .mode0 [] [9, 19, 14, 0]) [target_tm]⊢⁺
      (evalStackCfg .mode0 [] [28, 19, 0]) :=
    step_mode0_exact [9, 19, 14, 0] rfl
  have h3 : (evalStackCfg .mode0 [] [28, 19, 0]) [target_tm]⊢⁺
      (evalStackCfg .mode0 [] [16, 27, 9]) :=
    step_mode0_exact [28, 19, 0] rfl
  have hR' : ∀ x ∈ ([27, 9] : List ℕ), x % 2 = 1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · rcases List.mem_singleton.mp hx' with rfl; rfl
  rcases step_mode0_even_head_odd_tail_halts [] 16 [27, 9] rfl hR' with ⟨cfg', h4, hhalt⟩
  exact ⟨cfg', step_plus_trans h1 (step_plus_trans h2 (step_plus_trans h3 h4)), hhalt⟩

private theorem audit_modes_valid : IsValidStackModes encUnary encUnary evalStackCfg1 := by
  intro m
  cases m with
  | mode0 =>
    exact ⟨0, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | modeD0 =>
    exact ⟨3, .id [], .id [0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | modeD1 =>
    exact ⟨3, .id [], .id [1, 0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  have h0 := init_reaches_stack0555
  have h1 : (evalStackCfg1 .mode0 [] [3]) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [] [5, 1]) :=
    step_mode0_exact [3] rfl
  have h2 : (evalStackCfg1 .mode0 [] [5, 1]) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [] [8, 2]) :=
    step_mode0_exact [5, 1] rfl
  have h3 : (evalStackCfg1 .mode0 [] [8, 2]) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [] [6, 8]) :=
    step_mode0_exact [8, 2] rfl
  have h4 : (evalStackCfg1 .mode0 [] [6, 8]) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [] [5, 10, 2]) :=
    step_mode0_exact [6, 8] rfl
  refine ⟨.mode0, [], [5, 10, 2], ?_, by decide, ⟨5, by decide, by decide⟩⟩
  exact step_plus_trans h0 (step_plus_trans h1 (step_plus_trans h2 (step_plus_trans h3 h4)))

private theorem stack_transfer :
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f
          R))) ∨
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ),
      (∀ s, s.length ≤ (f s).length) ∧
      ∀ z L R,
        ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z ::
          R))) :=
  Or.inl ⟨.modeD0, .modeD1, 0, id, bumpR,
    fun s => by cases s <;> simp [bumpR],
    fun z L R => rule_modeD_pop_left 0 (z :: L) 0 R⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encUnary encUnary evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl,
    (fun _ _ => by simp [encUnary]), (fun _ _ => by simp [encUnary]),
    ⟨nonSurjWitness, rfl, encUnary_ne_witness⟩,
    ⟨nonSurjWitness, rfl, encUnary_ne_witness⟩,
    ⟨1, 1, 1, 1, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega,
      (fun _ _ => rfl), (fun _ _ => rfl)⟩,
    ⟨[.mode0, .modeD0, .modeD1], by decide, fun m => by cases m <;> simp⟩,
    audit_modes_valid,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system,
    stack_transfer,
    fun cfg ⟨m, L, R, heq⟩ => by rw [heq]; exact step_stack0555 m L R⟩

end BusyBeaver.M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB
