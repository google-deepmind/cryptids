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
# Busy Beaver Holdout `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`

Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`.

In the **Halving Tower (2-Adic Stack)** family, the machine enters a 3-mode (`mode0`, `modeD`,
`mode4`) unary stack system (`encUnary`) whose stack-exhaustion branches are excluded by an exact
`weightS` modulo-4 growth invariant.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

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
  | 0, _, _, _, _, rfl, h₂ => by simpa using! h₂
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

private theorem shift_A_right_1 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      (l {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +> r)) [target_tm]⊢*
      ((l <+ (([1] : List (Fin 2)) ^ k)) {{(0 : Fin 6)}}> r)
  | 0, _, _ => ⟨0, rfl⟩
  | k + 1, l, r => by
    have h₁ : step target_tm (l {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (k + 1)) +> r)) =
        some ((l << (1 : Fin 2)) {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ k) +> r)) := by
      simp [step, target_tm, Tape.move, Tape.write]
    have h₂ := shift_A_right_1 k (l << (1 : Fin 2)) r
    have h₃ := (step_plus_of_step_star h₁ h₂)
    rcases h₃ with ⟨n, _, hn⟩
    refine ⟨n, ?_⟩
    simpa [append_ones_cons k l] using! hn

private theorem shift_B_left_1 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(1 : Fin 6)}} r) [target_tm]⊢*
      (l <{{(1 : Fin 6)}} ((([1] : List (Fin 2)) ^ k) +> r))
  | 0, _, _ => ⟨0, rfl⟩
  | k + 1, l, r => by
    have h₁ : step target_tm ((l <+ (([1] : List (Fin 2)) ^ (k + 1))) <{{(1 : Fin 6)}} r) =
        some ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(1 : Fin 6)}} ((1 : Fin 2) >> r)) := by
      simp [step, target_tm, Tape.move, Tape.write]
    have h₂ := shift_B_left_1 k l ((1 : Fin 2) >> r)
    rcases step_plus_of_step_star h₁ h₂ with ⟨n, _, hn⟩
    refine ⟨n, ?_⟩
    simpa [append_ones_cons k r] using! hn

private theorem bounce_A (l : ListBlank (Fin 2)) (c : ℕ) (r : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> l) <+
      (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
        [target_tm]⊢⁺
    ((((0 : Fin 2) >> ((1 : Fin 2) >> l)) <+
      (([1] : List (Fin 2)) ^ (c + 1))) {{(0 : Fin 6)}}> r) := by
  have h₁ :
      ((((0 : Fin 2) >> l) <+
        (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
          [target_tm]⊢⁺
      ((((0 : Fin 2) >> l) <+
        (([1] : List (Fin 2)) ^ (c + 1))) <{{(1 : Fin 6)}} ((1 : Fin 2) >> r)) :=
    ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write]⟩
  have h₂ := shift_B_left_1 (c + 1) ((0 : Fin 2) >> l) ((1 : Fin 2) >> r)
  have h₁₂ :
      ((((0 : Fin 2) >> l) <+
        (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}> ((0 : Fin 2) >> ((1 : Fin 2) >> r)))
          [target_tm]⊢⁺
      (((0 : Fin 2) >> l) <{{(1 : Fin 6)}} ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (c + 1)) +>
        r))) := by
    simpa [append_ones_cons (c + 1) r] using! step_plus_star_trans h₁ h₂
  have h₃ :
      (((0 : Fin 2) >> l) <{{(1 : Fin 6)}} ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (c + 1)) +>
        r))) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((1 : Fin 2) >> l)) {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (c + 1)) +>
        r)) :=
    ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write]⟩
  exact step_plus_star_trans (step_plus_trans h₁₂ h₃)
    (shift_A_right_1 (c + 1) ((0 : Fin 2) >> ((1 : Fin 2) >> l)) r)

private inductive StackMode where
  | mode0 : StackMode
  | modeD : StackMode
  | mode4 : StackMode

private def encUnary : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (1 * d + 1)) +> ((([0] : List (Fin 2)) ^ 1) +> encUnary R)

private def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mode0, L, R => ⟨some 2, ⟨(0 : Fin 2), encUnary L, encUnary R⟩⟩
  | .modeD, L, R => (encUnary L) <{{(3 : Fin 6)}} ((1 : Fin 2) >> encUnary R)
  | .mode4,
    L, R =>
      ((0 : Fin 2) >> encUnary L) <{{(4 : Fin 6)}} ((0 : Fin 2) >> ((1 : Fin 2) >> encUnary R))

private def IsInStackSystem1 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg1 m L R

private def bumpL : List ℕ → List ℕ
  | [] => [0]
  | d :: L => (d + 1) :: L

private theorem zero_cons_encUnary_eq (L : List ℕ) :
    (0 : Fin 2) >> ((1 : Fin 2) >> encUnary L) =
    (0 : Fin 2) >> encUnary (bumpL L) := by
  cases L with
  | nil => simp [encUnary, bumpL]
  | cons d L' =>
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

private inductive ScanWord752 where
  | w10  : ScanWord752
  | w010 : ScanWord752

private def evalScanRight (base : ListBlank (Fin 2)) : List ScanWord752 → ListBlank (Fin 2)
  | [] => (1 : Fin 2) >> base
  | .w10 :: ws => (1 : Fin 2) >> ((0 : Fin 2) >> evalScanRight base ws)
  | .w010 :: ws => (0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> evalScanRight base ws))

private theorem drain_encUnary_A :
    ∀ (R : List ℕ) (L : List ℕ) (c : ℕ),
      ∃ cfg', (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> encUnary R)) [target_tm]⊢⁺ cfg') ∧
        IsInStackSystem1 cfg'
  | [], L, c => by
    have hs :
        ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> encUnary [])) [target_tm]⊢⁺
        ⟨some 2,
          ⟨(0 : Fin 2), (([1] : List (Fin 2)) ^ ((c + 1) + 1)) +> ((0 : Fin 2) >> encUnary L),
            encUnary []⟩⟩ :=
      ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary]⟩
    have heq : evalStackCfg1 .mode0 ((c + 1) :: L) [] =
        ⟨some 2,
          ⟨(0 : Fin 2), (([1] : List (Fin 2)) ^ ((c + 1) + 1)) +> ((0 : Fin 2) >> encUnary L),
            encUnary []⟩⟩ := by
      simp [evalStackCfg1, encUnary]
    rw [← heq] at hs
    exact ⟨evalStackCfg1 .mode0 ((c + 1) :: L) [], hs, ⟨.mode0, (c + 1) :: L, [], rfl⟩⟩
  | d :: R, L, c => by
    have hd : 1 * d + 1 = d + 1 := by omega
    have h_enc : (0 : Fin 2) >> encUnary (d :: R) =
        (0 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +>
          ((0 : Fin 2) >> encUnary R))) := by
      change (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ 1) +> encUnary R)) = _
      rw [hd, pow_succ_one, pow_one_zero]
    have h₁ := bounce_A (encUnary L) c ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encUnary R))
    rw [zero_cons_encUnary_eq L] at h₁
    have h₂ := shift_A_right_1 d
        (((0 : Fin 2) >> encUnary (bumpL L)) <+ (([1] : List (Fin 2)) ^ (c + 1)))
        ((0 : Fin 2) >> encUnary R)
    have h₁₂ :
        ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> encUnary (d :: R))) [target_tm]⊢⁺
        ((((0 : Fin 2) >> encUnary (bumpL L)) <+
          (([1] : List (Fin 2)) ^ (d + (c + 1)))) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> encUnary R)) := by
      rw [h_enc]
      simpa only [append_ones_add d (c + 1) ((0 : Fin 2) >> encUnary (bumpL L))] using!
        step_plus_star_trans h₁ h₂
    rcases drain_encUnary_A R (bumpL L) (d + (c + 1)) with ⟨cfg', h₃, h_in⟩
    exact ⟨cfg', step_plus_trans h₁₂ h₃, h_in⟩

private theorem drain_scan_ws (R : List ℕ) :
    ∀ (ws : List ScanWord752) (L : List ℕ) (c : ℕ),
      ∃ cfg', (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧
        IsInStackSystem1 cfg'
  | [], L, c => by
    have h₁ := bounce_A (encUnary L) c (encUnary R)
    rw [zero_cons_encUnary_eq L] at h₁
    cases R with
    | nil =>
      have h_eq : encUnary [] = (0 : Fin 2) >> encUnary [] := by simp [encUnary]
      have h₁' :
          ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> evalScanRight (encUnary []) [])) [target_tm]⊢⁺
          ((((0 : Fin 2) >> encUnary (bumpL L)) <+
            (([1] : List (Fin 2)) ^ (c + 1))) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> encUnary [])) := by
        simpa [evalScanRight] using! h₁
      rcases drain_encUnary_A [] (bumpL L) (c + 1) with ⟨cfg', h₂, h_in⟩
      exact ⟨cfg', step_plus_trans h₁' h₂, h_in⟩
    | cons d R' =>
      have h_enc : encUnary (d :: R') = (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((0 : Fin 2) >> encUnary R') := by
        change (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
          ((([0] : List (Fin 2)) ^ 1) +> encUnary R') = _
        rw [pow_one_zero]
      have h₂ := shift_A_right_1 (1 * d + 1)
          (((0 : Fin 2) >> encUnary (bumpL L)) <+ (([1] : List (Fin 2)) ^ (c + 1)))
          ((0 : Fin 2) >> encUnary R')
      have h₁₂ :
          ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> evalScanRight (encUnary (d :: R')) [])) [target_tm]⊢⁺
          ((((0 : Fin 2) >> encUnary (bumpL L)) <+
            (([1] : List (Fin 2)) ^ ((1 * d + 1) + (c + 1)))) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> encUnary R')) := by
        change ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> ((1 : Fin 2) >> encUnary (d :: R')))) [target_tm]⊢⁺ _
        rw [h_enc] at h₁
        simpa only [append_ones_add (1 * d + 1) (c + 1) ((0 : Fin 2) >> encUnary (bumpL L))] using!
          step_plus_star_trans h₁ h₂
      rcases drain_encUnary_A R' (bumpL L) ((1 * d + 1) + (c + 1)) with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans h₁₂ h₃, h_in⟩
  | .w10 :: ws, L, c => by
    have h₁ := bounce_A (encUnary L) c ((0 : Fin 2) >> evalScanRight (encUnary R) ws)
    rw [zero_cons_encUnary_eq L] at h₁
    rcases drain_scan_ws R ws (bumpL L) (c + 1) with ⟨cfg', h₂, h_in⟩
    exact ⟨cfg', step_plus_trans h₁ h₂, h_in⟩
  | .w010 :: ws, L, c => by
    have h₁₂₃ :
        ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> evalScanRight (encUnary R) (.w010 :: ws))) [target_tm]⊢⁺
        ((((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ ((c + 1) + 1)) +>
          ((0 : Fin 2) >> encUnary L))) <+ (([1] : List (Fin 2)) ^ 0)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> evalScanRight (encUnary R) ws)) :=
      ⟨3, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight]⟩
    have h_enc :
        ((([1] : List (Fin 2)) ^ ((c + 1) + 1)) +>
          ((0 : Fin 2) >> encUnary L)) = encUnary ((c + 1) :: L) := by
      have hc : 1 * (c + 1) + 1 = (c + 1) + 1 := by omega
      change _ = (([1] : List (Fin 2)) ^ (1 * (c + 1) + 1)) +>
        ((([0] : List (Fin 2)) ^ 1) +> encUnary L)
      rw [hc, pow_one_zero]
    rw [h_enc] at h₁₂₃
    rcases drain_scan_ws R ws ((c + 1) :: L) 0 with ⟨cfg', h₄, h_in⟩
    exact ⟨cfg', step_plus_trans h₁₂₃ h₄, h_in⟩

private theorem turn_D_on_zero (L : List ℕ) (ws : List ScanWord752) (R : List ℕ) :
    ∃ cfg',
      ((((0 : Fin 2) >> encUnary L) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺
        cfg') ∧
      IsInStackSystem1 cfg' := by
  have h_to_A : ∃ (L₀ : List ℕ) (c₀ : ℕ),
      (((0 : Fin 2) >> encUnary L) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺
      ((((0 : Fin 2) >> encUnary L₀) <+
        (([1] : List (Fin 2)) ^ c₀)) {{(0 : Fin 6)}}> (evalScanRight (encUnary R) ws)) := by
    cases L with
    | nil =>
      refine ⟨[0], 0, ⟨3, by omega, ?_⟩⟩
      simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary]
    | cons a L' =>
      refine ⟨bumpL L', 1 * a + 1, ?_⟩
      have h₁ : step target_tm
          (((0 : Fin 2) >> encUnary (a :: L')) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws)) =
          some ((((0 : Fin 2) >> encUnary L') <+
            (([1] : List (Fin 2)) ^ (1 * a + 1))) <{{(1 : Fin 6)}}
            ((1 : Fin 2) >> evalScanRight (encUnary R) ws)) := by
        simp [step, target_tm, Tape.move, Tape.write, encUnary]
      have h₂ := shift_B_left_1 (1 * a + 1) ((0 : Fin 2) >> encUnary L')
          ((1 : Fin 2) >> evalScanRight (encUnary R) ws)
      have h₁₂ :
          (((0 : Fin 2) >> encUnary (a :: L')) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws))
            [target_tm]⊢⁺
          (((0 : Fin 2) >> encUnary L') <{{(1 : Fin 6)}}
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * a + 1)) +>
              evalScanRight (encUnary R) ws))) := by
        simpa [append_ones_cons a (evalScanRight (encUnary R) ws)] using!
          step_plus_of_step_star h₁ h₂
      have h₃ :
          (((0 : Fin 2) >> encUnary L') <{{(1 : Fin 6)}}
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * a + 1)) +>
              evalScanRight (encUnary R) ws))) [target_tm]⊢⁺
          (((0 : Fin 2) >> ((1 : Fin 2) >> encUnary L')) {{(0 : Fin 6)}}>
            ((([1] : List (Fin 2)) ^ (1 * a + 1)) +> evalScanRight (encUnary R) ws)) :=
        ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write]⟩
      rw [zero_cons_encUnary_eq L'] at h₃
      exact step_plus_star_trans (step_plus_trans h₁₂ h₃)
        (shift_A_right_1 (1 * a + 1) ((0 : Fin 2) >> encUnary (bumpL L')) (evalScanRight (encUnary
          R) ws))
  rcases h_to_A with ⟨L₀, c₀, hA⟩
  cases ws with
  | nil =>
    cases R with
    | nil =>
      have h₂ : step target_tm
          ((((0 : Fin 2) >> encUnary L₀) <+ (([1] : List (Fin 2)) ^ c₀)) {{(0 : Fin 6)}}>
            (evalScanRight (encUnary []) [])) =
          some ((((0 : Fin 2) >> encUnary L₀) <+ (([1] : List (Fin 2)) ^ (c₀ + 1))) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> encUnary [])) := by
        simp [step, target_tm, Tape.move, Tape.write, evalScanRight, encUnary]
      rcases drain_encUnary_A [] L₀ (c₀ + 1) with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans hA (step_one h₂)) h₃, h_in⟩
    | cons d R' =>
      have h_enc : evalScanRight (encUnary (d :: R')) [] =
          (([1] : List (Fin 2)) ^ ((1 * d + 1) + 1)) +> ((0 : Fin 2) >> encUnary R') := by
        simp [evalScanRight, encUnary]
      have h₂ := shift_A_right_1 ((1 * d + 1) + 1)
          (((0 : Fin 2) >> encUnary L₀) <+ (([1] : List (Fin 2)) ^ c₀))
          ((0 : Fin 2) >> encUnary R')
      have h₁₂ :
          (((0 : Fin 2) >> encUnary L) <{{(3 : Fin 6)}} (evalScanRight (encUnary (d :: R')) []))
            [target_tm]⊢⁺
          ((((0 : Fin 2) >> encUnary L₀) <+
            (([1] : List (Fin 2)) ^ (((1 * d + 1) + 1) + c₀))) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> encUnary R')) := by
        simpa only [h_enc, append_ones_add ((1 * d + 1) + 1) c₀ ((0 : Fin 2) >> encUnary L₀)] using!
          step_plus_star_trans hA h₂
      rcases drain_encUnary_A R' L₀ (((1 * d + 1) + 1) + c₀) with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans h₁₂ h₃, h_in⟩
  | cons w ws' =>
    cases w with
    | w10 =>
      have h₂ : step target_tm
          ((((0 : Fin 2) >> encUnary L₀) <+ (([1] : List (Fin 2)) ^ c₀)) {{(0 : Fin 6)}}>
            (evalScanRight (encUnary R) (.w10 :: ws'))) =
          some ((((0 : Fin 2) >> encUnary L₀) <+ (([1] : List (Fin 2)) ^ (c₀ + 1))) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> evalScanRight (encUnary R) ws')) := by
        simp [step, target_tm, Tape.move, Tape.write, evalScanRight]
      rcases drain_scan_ws R ws' L₀ (c₀ + 1) with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans (step_plus_trans hA (step_one h₂)) h₃, h_in⟩
    | w010 =>
      have h_eq : evalScanRight (encUnary R) (.w010 :: ws') =
          (0 : Fin 2) >> evalScanRight (encUnary R) (.w10 :: ws') := rfl
      rw [h_eq] at hA
      rcases drain_scan_ws R (.w10 :: ws') L₀ c₀ with ⟨cfg', h₃, h_in⟩
      exact ⟨cfg', step_plus_trans hA h₃, h_in⟩

private theorem eat_pairs_D (l : ListBlank (Fin 2)) (R : List ℕ) :
    ∀ (k : ℕ) (ws : List ScanWord752),
      ∃ (ws' : List ScanWord752),
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws))
          [target_tm]⊢*
        ((l <+ (([1] : List (Fin 2)) ^ (k % 2))) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws'))
  | 0, ws => ⟨ws, ⟨0, rfl⟩⟩
  | 1, ws => ⟨ws, ⟨0, rfl⟩⟩
  | k + 2, ws => by
    have h₁ :
        ((l <+ (([1] : List (Fin 2)) ^ (k + 2))) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws))
          [target_tm]⊢*
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) (.w10 ::
          ws))) :=
      ⟨2, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight]⟩
    rcases eat_pairs_D l R k (.w10 :: ws) with ⟨ws', h₂⟩
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    refine ⟨ws', ?_⟩
    rw [hmod]
    exact step_star_trans h₁ h₂

private theorem scan_encUnary (R : List ℕ) :
    ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752),
      ∃ cfg', (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}}
        (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧
        (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
  | [], k, ws => by
    rcases eat_pairs_D ((0 : Fin 2) >> encUnary []) R k ws with ⟨ws', h_eat⟩
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at h_eat
      rcases turn_D_on_zero [] ws' R with ⟨cfg', h_turn, h_in⟩
      exact ⟨cfg', step_star_plus_trans h_eat h_turn, Or.inl h_in⟩
    · rw [h1] at h_eat
      let cfg_halt : Cfg (Fin 2) (Fin 6) :=
        ⟨some 5,
          ⟨(0 : Fin 2), default, (1 : Fin 2) >> ((0 : Fin 2) >> evalScanRight (encUnary R) ws')⟩⟩
      have h_halt :
          ((((0 : Fin 2) >> encUnary []) <+ (([1] : List (Fin 2)) ^ 1)) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary R) ws')) [target_tm]⊢⁺
          cfg_halt :=
            ⟨2, by omega,
              by simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary, cfg_halt]⟩
      exact ⟨cfg_halt, step_star_plus_trans h_eat h_halt, Or.inr (by
        simp [step, target_tm, cfg_halt])⟩
  | d :: L', k, ws => by
    rcases eat_pairs_D ((0 : Fin 2) >> encUnary (d :: L')) R k ws with ⟨ws', h_eat⟩
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at h_eat
      rcases turn_D_on_zero (d :: L') ws' R with ⟨cfg', h_turn, h_in⟩
      exact ⟨cfg', step_star_plus_trans h_eat h_turn, Or.inl h_in⟩
    · rw [h1] at h_eat
      have h_cross :
          ((((0 : Fin 2) >> encUnary (d :: L')) <+ (([1] : List (Fin 2)) ^ 1)) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary R) ws')) [target_tm]⊢⁺
          ((((0 : Fin 2) >> encUnary L') <+ (([1] : List (Fin 2)) ^ (1 * d))) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary R) (.w010 :: ws'))) :=
        ⟨3, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight, encUnary]⟩
      rcases scan_encUnary R L' (1 * d) (.w010 :: ws') with ⟨cfg', h_rest, h_res⟩
      exact ⟨cfg', step_star_plus_trans h_eat (step_plus_trans h_cross h_rest), h_res⟩

private theorem step_stack752 (m : StackMode) (L R : List ℕ) :
    ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mode0 =>
    cases L with
    | nil =>
      have h₁ : step target_tm (evalStackCfg1 .mode0 [] R) =
          some (((0 : Fin 2) >> encUnary []) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) [])) := by
        simp [step, target_tm, Tape.move, Tape.write, evalStackCfg1, evalScanRight, encUnary]
      rcases turn_D_on_zero [] [] R with ⟨cfg', h₂, h_in⟩
      exact ⟨cfg', step_plus_trans (step_one h₁) h₂, Or.inl h_in⟩
    | cons d L' =>
      have h₁ : step target_tm (evalStackCfg1 .mode0 (d :: L') R) =
          some ((((0 : Fin 2) >> encUnary L') <+
            (([1] : List (Fin 2)) ^ (1 * d + 1))) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary R) [])) := by
        simp [step, target_tm, Tape.move, Tape.write, evalStackCfg1, evalScanRight, encUnary]
      rcases scan_encUnary R L' (1 * d + 1) [] with ⟨cfg', h₂, h_res⟩
      exact ⟨cfg', step_plus_trans (step_one h₁) h₂, h_res⟩
  | modeD =>
    cases L with
    | nil =>
      have heq : evalStackCfg1 .modeD [] R =
          (((0 : Fin 2) >> encUnary []) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) [])) := by
        simp [evalStackCfg1, evalScanRight, encUnary]
      rw [heq]
      rcases turn_D_on_zero [] [] R with ⟨cfg', h₂, h_in⟩
      exact ⟨cfg', h₂, Or.inl h_in⟩
    | cons d L' =>
      have heq : evalStackCfg1 .modeD (d :: L') R =
          ((((0 : Fin 2) >> encUnary L') <+ (([1] : List (Fin 2)) ^ (1 * d + 1))) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary R) [])) := by
        simp [evalStackCfg1, evalScanRight, encUnary]
      rw [heq]
      exact scan_encUnary R L' (1 * d + 1) []
  | mode4 =>
    cases L with
    | nil =>
      let cfg_halt : Cfg (Fin 2) (Fin 6) :=
        ⟨some 5,
          ⟨(0 : Fin 2), default, (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encUnary R))⟩⟩
      have h_halt : (evalStackCfg1 .mode4 [] R) [target_tm]⊢⁺ cfg_halt :=
        ⟨1, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalStackCfg1, encUnary,
            cfg_halt]⟩
      exact ⟨cfg_halt, h_halt, Or.inr (by simp [step, target_tm, cfg_halt])⟩
    | cons d L' =>
      have h_cross :
          (evalStackCfg1 .mode4 (d :: L') R) [target_tm]⊢⁺
          ((((0 : Fin 2) >> encUnary L') <+ (([1] : List (Fin 2)) ^ (1 * d))) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary R) [.w010])) :=
        ⟨2, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalStackCfg1, evalScanRight,
            encUnary]⟩
      rcases scan_encUnary R L' (1 * d) [.w010] with ⟨cfg', h_rest, h_res⟩
      exact ⟨cfg', step_plus_trans h_cross h_rest, h_res⟩

private theorem init_reaches_stack752 : (init []) [target_tm]⊢⁺ evalStackCfg1 .mode0 [1] [] := by
  refine ⟨2, by omega, ?_⟩
  simp [multiStep, step, target_tm, Tape.move, Tape.write, init, Tape.mk₁, evalStackCfg1, encUnary,
    Tape.mk₂]




private def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) := encUnary (L.map Prod.fst)
private def encRight (R : List (ℕ × ℕ)) : ListBlank (Fin 2) := encUnary (R.map Prod.fst)

private def evalStackCfg (m : StackMode) (L R : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  evalStackCfg1 m (L.map Prod.fst) (R.map Prod.fst)

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalStackCfg m L R


/-- Total unary block weight `W(L) = ∑ (dᵢ + 1)` on the active stack `L`. -/
private def weightS : List ℕ → ℕ
  | [] => 0
  | d :: L => (d + 1) + weightS L

@[simp] private theorem weightS_nil : weightS [] = 0 := rfl
@[simp] private theorem weightS_cons (d : ℕ) (L : List ℕ) : weightS (d :: L) = (d + 1) + weightS L
  := rfl

private theorem weightS_bumpL (L : List ℕ) : weightS (bumpL L) = weightS L + 1 := by
  cases L with
  | nil => simp [bumpL, weightS]
  | cons a L' => simp [bumpL, weightS]; omega

/-- Exact stack output of `drain_scan_ws [] ws L c`. -/
private def drainScanOut : List ScanWord752 → List ℕ → ℕ → List ℕ
  | [], L, c => (c + 1 + 1) :: bumpL L
  | .w10 :: ws, L, c => drainScanOut ws (bumpL L) (c + 1)
  | .w010 :: ws, L, c => drainScanOut ws ((c + 1) :: L) 0

private theorem weightS_drainScanOut :
    ∀ (ws : List ScanWord752) (L : List ℕ) (c : ℕ),
      weightS (drainScanOut ws L c) = c + weightS L + 2 * ws.length + 4
  | [], L, c => by
    simp only [drainScanOut, weightS_cons, weightS_bumpL, List.length_nil]
    omega
  | .w10 :: ws, L, c => by
    simp only [drainScanOut, weightS_drainScanOut ws (bumpL L) (c + 1),
      weightS_bumpL, List.length_cons]
    omega
  | .w010 :: ws, L, c => by
    simp only [drainScanOut, weightS_drainScanOut ws ((c + 1) :: L) 0,
      weightS_cons, List.length_cons]
    omega

private theorem drain_encUnary_A_nil (L : List ℕ) (c : ℕ) :
    (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
      ((0 : Fin 2) >> encUnary [])) [target_tm]⊢⁺
    evalStackCfg1 .mode0 ((c + 1) :: L) []) := by
  have hs :
      ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> encUnary [])) [target_tm]⊢⁺
      ⟨some 2,
        ⟨(0 : Fin 2), (([1] : List (Fin 2)) ^ ((c + 1) + 1)) +> ((0 : Fin 2) >> encUnary L),
          encUnary []⟩⟩ :=
    ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary]⟩
  have heq : evalStackCfg1 .mode0 ((c + 1) :: L) [] =
      ⟨some 2,
        ⟨(0 : Fin 2), (([1] : List (Fin 2)) ^ ((c + 1) + 1)) +> ((0 : Fin 2) >> encUnary L),
          encUnary []⟩⟩ := by
    simp [evalStackCfg1, encUnary]
  rw [← heq] at hs
  exact hs

private theorem drain_scan_ws_nil_exact :
    ∀ (ws : List ScanWord752) (L : List ℕ) (c : ℕ),
      (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
        ((0 : Fin 2) >> evalScanRight (encUnary []) ws)) [target_tm]⊢⁺
      evalStackCfg1 .mode0 (drainScanOut ws L c) [])
  | [], L, c => by
    have h₁ := bounce_A (encUnary L) c (encUnary [])
    rw [zero_cons_encUnary_eq L] at h₁
    have h₁' :
        ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> evalScanRight (encUnary []) [])) [target_tm]⊢⁺
        ((((0 : Fin 2) >> encUnary (bumpL L)) <+ (([1] : List (Fin 2)) ^ (c + 1))) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> encUnary [])) := by
      simpa [evalScanRight] using! h₁
    exact step_plus_trans h₁' (drain_encUnary_A_nil (bumpL L) (c + 1))
  | .w10 :: ws, L, c => by
    have h₁ := bounce_A (encUnary L) c ((0 : Fin 2) >> evalScanRight (encUnary []) ws)
    rw [zero_cons_encUnary_eq L] at h₁
    exact step_plus_trans h₁ (drain_scan_ws_nil_exact ws (bumpL L) (c + 1))
  | .w010 :: ws, L, c => by
    have h₁₂₃ :
        ((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ c)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> evalScanRight (encUnary []) (.w010 :: ws))) [target_tm]⊢⁺
        ((((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ ((c + 1) + 1)) +>
          ((0 : Fin 2) >> encUnary L))) <+ (([1] : List (Fin 2)) ^ 0)) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> evalScanRight (encUnary []) ws)) :=
      ⟨3, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight]⟩
    have h_enc :
        ((([1] : List (Fin 2)) ^ ((c + 1) + 1)) +>
          ((0 : Fin 2) >> encUnary L)) = encUnary ((c + 1) :: L) := by
      have hc : 1 * (c + 1) + 1 = (c + 1) + 1 := by omega
      change _ = (([1] : List (Fin 2)) ^ (1 * (c + 1) + 1)) +>
        ((([0] : List (Fin 2)) ^ 1) +> encUnary L)
      rw [hc, pow_one_zero]
    rw [h_enc] at h₁₂₃
    exact step_plus_trans h₁₂₃ (drain_scan_ws_nil_exact ws ((c + 1) :: L) 0)

private def turnDL0 : List ℕ → List ℕ
  | [] => [0]
  | _ :: L' => bumpL L'

private def turnDc0 : List ℕ → ℕ
  | [] => 0
  | a :: _ => 1 * a + 1

private theorem turnDc0_add_weightS (L : List ℕ) :
    turnDc0 L + weightS (turnDL0 L) = weightS L + 1 := by
  cases L with
  | nil => simp [turnDc0, turnDL0, weightS]
  | cons a L' =>
    simp only [turnDc0, turnDL0, weightS_bumpL, weightS_cons]
    omega

private def turnDOut (L : List ℕ) (ws : List ScanWord752) : List ℕ :=
  match ws with
  | [] => (turnDc0 L + 1 + 1) :: turnDL0 L
  | .w10 :: ws' => drainScanOut ws' (turnDL0 L) (turnDc0 L + 1)
  | .w010 :: ws' => drainScanOut (.w10 :: ws') (turnDL0 L) (turnDc0 L)

/-- Indicator for whether the scan word list at a turnaround starts with `.w010`
 (which occurs iff `h_cross` just crossed a `d = 0` block with `k = 0`). -/
private def turnHeadBonus : List ScanWord752 → ℕ
  | .w010 :: _ => 1
  | _ => 0

private theorem turnHeadBonus_le_one (ws : List ScanWord752) : turnHeadBonus ws ≤ 1 := by
  cases ws with
  | nil => simp [turnHeadBonus]
  | cons w _ => cases w <;> simp [turnHeadBonus]

private theorem weightS_turnDOut (L : List ℕ) (ws : List ScanWord752) :
    weightS (turnDOut L ws) = weightS L + 2 * ws.length + 4 + turnHeadBonus ws := by
  have h0 := turnDc0_add_weightS L
  cases ws with
  | nil =>
    simp only [turnDOut, turnHeadBonus, weightS_cons, List.length_nil]
    omega
  | cons w ws' =>
    cases w with
    | w10 =>
      simp only [turnDOut, turnHeadBonus, List.length_cons]
      rw [weightS_drainScanOut ws' (turnDL0 L) (turnDc0 L + 1)]
      omega
    | w010 =>
      simp only [turnDOut, turnHeadBonus, List.length_cons]
      rw [weightS_drainScanOut (.w10 :: ws') (turnDL0 L) (turnDc0 L)]
      simp only [List.length_cons]
      omega

private theorem turn_D_on_zero_nil_exact (L : List ℕ) (ws : List ScanWord752) :
    ((((0 : Fin 2) >> encUnary L) <{{(3 : Fin 6)}} (evalScanRight (encUnary []) ws)) [target_tm]⊢⁺
    evalStackCfg1 .mode0 (turnDOut L ws) []) := by
  have hA :
      (((0 : Fin 2) >> encUnary L) <{{(3 : Fin 6)}} (evalScanRight (encUnary []) ws)) [target_tm]⊢⁺
      ((((0 : Fin 2) >> encUnary (turnDL0 L)) <+
        (([1] : List (Fin 2)) ^ (turnDc0 L))) {{(0 : Fin 6)}}>
        (evalScanRight (encUnary []) ws)) := by
    cases L with
    | nil =>
      refine ⟨3, by omega, ?_⟩
      simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary, turnDL0, turnDc0]
    | cons a L' =>
      dsimp [turnDL0, turnDc0]
      have h₁ : step target_tm
          (((0 : Fin 2) >> encUnary (a :: L')) <{{(3 : Fin 6)}} (evalScanRight (encUnary []) ws)) =
          some ((((0 : Fin 2) >> encUnary L') <+
            (([1] : List (Fin 2)) ^ (1 * a + 1))) <{{(1 : Fin 6)}}
            ((1 : Fin 2) >> evalScanRight (encUnary []) ws)) := by
        simp [step, target_tm, Tape.move, Tape.write, encUnary]
      have h₂ := shift_B_left_1 (1 * a + 1) ((0 : Fin 2) >> encUnary L')
          ((1 : Fin 2) >> evalScanRight (encUnary []) ws)
      have h₁₂ :
          (((0 : Fin 2) >> encUnary (a :: L')) <{{(3 : Fin 6)}} (evalScanRight (encUnary []) ws))
            [target_tm]⊢⁺
          (((0 : Fin 2) >> encUnary L') <{{(1 : Fin 6)}}
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * a + 1)) +>
              evalScanRight (encUnary []) ws))) := by
        simpa [append_ones_cons a (evalScanRight (encUnary []) ws)] using!
          step_plus_of_step_star h₁ h₂
      have h₃ :
          (((0 : Fin 2) >> encUnary L') <{{(1 : Fin 6)}}
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (1 * a + 1)) +>
              evalScanRight (encUnary []) ws))) [target_tm]⊢⁺
          (((0 : Fin 2) >> ((1 : Fin 2) >> encUnary L')) {{(0 : Fin 6)}}>
            ((([1] : List (Fin 2)) ^ (1 * a + 1)) +> evalScanRight (encUnary []) ws)) :=
        ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write]⟩
      rw [zero_cons_encUnary_eq L'] at h₃
      exact step_plus_star_trans (step_plus_trans h₁₂ h₃)
        (shift_A_right_1 (1 * a + 1) ((0 : Fin 2) >> encUnary (bumpL L')) (evalScanRight (encUnary
          []) ws))
  cases ws with
  | nil =>
    have h₂ : step target_tm
        ((((0 : Fin 2) >> encUnary (turnDL0 L)) <+
          (([1] : List (Fin 2)) ^ (turnDc0 L))) {{(0 : Fin 6)}}>
          (evalScanRight (encUnary []) [])) =
        some ((((0 : Fin 2) >> encUnary (turnDL0 L)) <+
          (([1] : List (Fin 2)) ^ (turnDc0 L + 1))) {{(0 : Fin 6)}}>
          ((0 : Fin 2) >> encUnary [])) := by
      simp [step, target_tm, Tape.move, Tape.write, evalScanRight, encUnary]
    exact step_plus_trans (step_plus_trans hA (step_one h₂))
      (drain_encUnary_A_nil (turnDL0 L) (turnDc0 L + 1))
  | cons w ws' =>
    cases w with
    | w10 =>
      have h₂ : step target_tm
          ((((0 : Fin 2) >> encUnary (turnDL0 L)) <+
            (([1] : List (Fin 2)) ^ (turnDc0 L))) {{(0 : Fin 6)}}>
            (evalScanRight (encUnary []) (.w10 :: ws'))) =
          some ((((0 : Fin 2) >> encUnary (turnDL0 L)) <+
            (([1] : List (Fin 2)) ^ (turnDc0 L + 1))) {{(0 : Fin 6)}}>
            ((0 : Fin 2) >> evalScanRight (encUnary []) ws')) := by
        simp [step, target_tm, Tape.move, Tape.write, evalScanRight]
      exact step_plus_trans (step_plus_trans hA (step_one h₂))
        (drain_scan_ws_nil_exact ws' (turnDL0 L) (turnDc0 L + 1))
    | w010 =>
      have h_eq : evalScanRight (encUnary []) (.w010 :: ws') =
          (0 : Fin 2) >> evalScanRight (encUnary []) (.w10 :: ws') := rfl
      rw [h_eq] at hA
      exact step_plus_trans hA (drain_scan_ws_nil_exact (.w10 :: ws') (turnDL0 L) (turnDc0 L))

private def eatPairsWs : ℕ → List ScanWord752 → List ScanWord752
  | 0, ws => ws
  | 1, ws => ws
  | k + 2, ws => eatPairsWs k (.w10 :: ws)

private theorem length_eatPairsWs :
    ∀ (k : ℕ) (ws : List ScanWord752),
      2 * (eatPairsWs k ws).length + k % 2 = 2 * ws.length + k
  | 0, ws => by simp [eatPairsWs]
  | 1, ws => by simp [eatPairsWs]
  | k + 2, ws => by
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    have ih := length_eatPairsWs k (.w10 :: ws)
    simp only [eatPairsWs, hmod, List.length_cons] at ih ⊢
    omega

private theorem eat_pairs_D_exact (l : ListBlank (Fin 2)) (R : List ℕ) :
    ∀ (k : ℕ) (ws : List ScanWord752),
      ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws))
        [target_tm]⊢*
      ((l <+ (([1] : List (Fin 2)) ^ (k % 2))) <{{(3 : Fin 6)}} (evalScanRight (encUnary R)
        (eatPairsWs k ws)))
  | 0, ws => ⟨0, rfl⟩
  | 1, ws => ⟨0, rfl⟩
  | k + 2, ws => by
    have h₁ :
        ((l <+ (([1] : List (Fin 2)) ^ (k + 2))) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) ws))
          [target_tm]⊢*
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}} (evalScanRight (encUnary R) (.w10 ::
          ws))) :=
      ⟨2, by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight]⟩
    have h₂ := eat_pairs_D_exact l R k (.w10 :: ws)
    have hmod : (k + 2) % 2 = k % 2 := Nat.add_mod_right k 2
    simp only [eatPairsWs, hmod]
    exact step_star_trans h₁ h₂

/-- Exact output of `scan_encUnary [] L k ws` under the parity invariant `(weightS L + k) % 2 =
    0`. -/
private def scanOut : List ℕ → ℕ → List ScanWord752 → List ℕ
  | [], k, ws => turnDOut [] (eatPairsWs k ws)
  | d :: L', k, ws =>
    if k % 2 = 0 then
      turnDOut (d :: L') (eatPairsWs k ws)
    else
      scanOut L' (1 * d) (.w010 :: eatPairsWs k ws)

private theorem turnHeadBonus_eatPairsWs :
    ∀ (k : ℕ) (ws : List ScanWord752),
      turnHeadBonus (eatPairsWs k ws) ≤ turnHeadBonus ws
  | 0, ws => le_refl _
  | 1, ws => le_refl _
  | k + 2, ws => by
    simp only [eatPairsWs]
    have ih := turnHeadBonus_eatPairsWs k (.w10 :: ws)
    have h0 : turnHeadBonus (.w10 :: ws) = 0 := rfl
    omega

private theorem weightS_scanOut :
    ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752),
      (weightS L + k) % 2 = 0 →
      weightS L + k + 2 * ws.length + 4 ≤ weightS (scanOut L k ws) ∧
      weightS (scanOut L k ws) ≤ weightS L + k + 2 * ws.length + 5
  | [], k, ws, hev => by
    have hk0 : k % 2 = 0 := by simpa [weightS] using hev
    have hlen := length_eatPairsWs k ws
    have hb := turnHeadBonus_le_one (eatPairsWs k ws)
    simp only [scanOut, weightS_turnDOut, weightS_nil]
    omega
  | d :: L', k, ws, hev => by
    have hlen := length_eatPairsWs k ws
    have hb := turnHeadBonus_le_one (eatPairsWs k ws)
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp only [scanOut, h0, ↓reduceIte, weightS_turnDOut]
      omega
    · have h_not0 : ¬(k % 2 = 0) := by omega
      have hev' : (weightS L' + 1 * d) % 2 = 0 := by
        simp only [weightS_cons] at hev
        omega
      have ih := weightS_scanOut L' (1 * d) (.w010 :: eatPairsWs k ws) hev'
      simp only [scanOut, h_not0, ↓reduceIte, List.length_cons, weightS_cons] at ih ⊢
      omega

/-- Parity-Scan / Non-Halting Shield Lemma: whenever `(weightS L + k) % 2 = 0`,
 `scan_encUnary [] L k ws` never reaches the `L = [] ∧ k % 2 = 1` halting branch
 and always returns to `evalStackCfg1 .mode0 (scanOut L k ws) []`. -/
private theorem scan_encUnary_nil_exact :
    ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752),
      (weightS L + k) % 2 = 0 →
      (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}}
        (evalScanRight (encUnary []) ws)) [target_tm]⊢⁺
      evalStackCfg1 .mode0 (scanOut L k ws) [])
  | [], k, ws, hev => by
    have hk0 : k % 2 = 0 := by simpa [weightS] using hev
    have h_eat := eat_pairs_D_exact ((0 : Fin 2) >> encUnary []) [] k ws
    rw [hk0] at h_eat
    exact step_star_plus_trans h_eat (turn_D_on_zero_nil_exact [] (eatPairsWs k ws))
  | d :: L', k, ws, hev => by
    have h_eat := eat_pairs_D_exact ((0 : Fin 2) >> encUnary (d :: L')) [] k ws
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at h_eat
      simp only [scanOut, h0, ↓reduceIte]
      exact step_star_plus_trans h_eat (turn_D_on_zero_nil_exact (d :: L') (eatPairsWs k ws))
    · rw [h1] at h_eat
      have h_not0 : ¬(k % 2 = 0) := by omega
      have hev' : (weightS L' + 1 * d) % 2 = 0 := by
        simp only [weightS_cons] at hev
        omega
      have h_cross :
          ((((0 : Fin 2) >> encUnary (d :: L')) <+ (([1] : List (Fin 2)) ^ 1)) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary []) (eatPairsWs k ws))) [target_tm]⊢⁺
          ((((0 : Fin 2) >> encUnary L') <+ (([1] : List (Fin 2)) ^ (1 * d))) <{{(3 : Fin 6)}}
            (evalScanRight (encUnary []) (.w010 :: eatPairsWs k ws))) :=
        ⟨3, by omega,
          by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight, encUnary]⟩
      have h_rest := scan_encUnary_nil_exact L' (1 * d) (.w010 :: eatPairsWs k ws) hev'
      simp only [scanOut, h_not0, ↓reduceIte]
      exact step_star_plus_trans h_eat (step_plus_trans h_cross h_rest)

private def nextStack752 : List ℕ → List ℕ
  | [] => turnDOut [] []
  | d :: L' => scanOut L' (1 * d + 1) []

/-- Exact Weight Growth Theorem for this machine on odd-head stacks `(2 * j + 1) :: L'`:
 `weightS (nextStack752 ((2 * j + 1) :: L')) = weightS ((2 * j + 1) :: L') + 4`. -/
private theorem weightS_nextStack752_odd_head (j : ℕ) (L' : List ℕ) :
    weightS (nextStack752 ((2 * j + 1) :: L')) = weightS ((2 * j + 1) :: L') + 4 := by
  let k := 1 * (2 * j + 1) + 1
  have hk : k = 2 * j + 2 := by omega
  have hk0 : k % 2 = 0 := by omega
  have hlen := length_eatPairsWs k []
  have hb : turnHeadBonus (eatPairsWs k []) = 0 := by
    have hle := turnHeadBonus_eatPairsWs k []
    have h0 : turnHeadBonus [] = 0 := rfl
    omega
  change weightS (scanOut L' k []) = (2 * j + 1 + 1) + weightS L' + 4
  cases L' with
  | nil =>
    change weightS (turnDOut [] (eatPairsWs k [])) = _
    rw [weightS_turnDOut, hb]
    simp only [hk0, weightS_nil, List.length_nil] at hlen ⊢
    omega
  | cons d2 L'' =>
    change weightS (if k % 2 = 0 then turnDOut (d2 :: L'') (eatPairsWs k []) else scanOut L'' (1 *
      d2) (.w010 :: eatPairsWs k [])) = _
    simp only [hk0, ↓reduceIte]
    rw [weightS_turnDOut, hb]
    simp only [hk0, List.length_nil] at hlen ⊢
    omega

/-- Weight Growth Bounds Theorem for this machine: every macro-step from `evalStackCfg1 .mode0 L []`
 with `weightS L % 2 = 0` increases `weightS` by `+4` (or `+5` if a turnaround occurs on `d =
    0`). -/
private theorem weightS_nextStack752 (L : List ℕ) (hev : weightS L % 2 = 0) :
    weightS L + 4 ≤ weightS (nextStack752 L) ∧ weightS (nextStack752 L) ≤ weightS L + 5 := by
  cases L with
  | nil =>
    simp [nextStack752, weightS_turnDOut, turnHeadBonus]
  | cons d L' =>
    have hev' : (weightS L' + (1 * d + 1)) % 2 = 0 := by
      simp only [weightS_cons] at hev
      omega
    have hw := weightS_scanOut L' (1 * d + 1) [] hev'
    simp only [nextStack752, List.length_nil, weightS_cons] at hw ⊢
    omega

private theorem step_mode0_exact (L : List ℕ) (hev : weightS L % 2 = 0) :
    (evalStackCfg1 .mode0 L []) [target_tm]⊢⁺
    (evalStackCfg1 .mode0 (nextStack752 L) []) := by
  cases L with
  | nil =>
    have h₁ : step target_tm (evalStackCfg1 .mode0 [] []) =
        some (((0 : Fin 2) >> encUnary []) <{{(3 : Fin 6)}} (evalScanRight (encUnary []) [])) := by
      simp [step, target_tm, Tape.move, Tape.write, evalStackCfg1, evalScanRight, encUnary]
    exact step_plus_trans (step_one h₁) (turn_D_on_zero_nil_exact [] [])
  | cons d L' =>
    have hev' : (weightS L' + (1 * d + 1)) % 2 = 0 := by
      simp only [weightS_cons] at hev
      omega
    have h₁ : step target_tm (evalStackCfg1 .mode0 (d :: L') []) =
        some ((((0 : Fin 2) >> encUnary L') <+
          (([1] : List (Fin 2)) ^ (1 * d + 1))) <{{(3 : Fin 6)}}
          (evalScanRight (encUnary []) [])) := by
      simp [step, target_tm, Tape.move, Tape.write, evalStackCfg1, evalScanRight, encUnary]
    exact step_plus_trans (step_one h₁) (scan_encUnary_nil_exact L' (1 * d + 1) [] hev')

/-- Even-weight non-halting shield predicate for this machine: `evalStackCfg1 .mode0 L []` with
`weightS
  L % 2 = 0`. -/
private def EraInv752 (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ L : List ℕ, weightS L % 2 = 0 ∧ cfg = evalStackCfg1 .mode0 L []

private theorem init_reaches_eraInv752 :
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ EraInv752 cfg₀ :=
  ⟨evalStackCfg1 .mode0 [1] [], init_reaches_stack752, [1], rfl, rfl⟩

private theorem eraInv752_nonhalting_step (cfg : Cfg (Fin 2) (Fin 6)) (h : EraInv752 cfg) :
    ∃ L' : List ℕ, (cfg [target_tm]⊢⁺ evalStackCfg1 .mode0 L' []) ∧ weightS L' ≥ 4 := by
  rcases h with ⟨L, hev, rfl⟩
  have hw := weightS_nextStack752 L hev
  exact ⟨nextStack752 L, step_mode0_exact L hev, by omega⟩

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
 and lies inside the non-halting parity shield `EraInv752`. -/
private theorem weightS_hubCfg_even (c a z : ℕ) (h : (a + z + c) % 2 = 1) :
    weightS (hubCfg c a z) % 2 = 0 := by
  rw [weightS_hubCfg]
  omega

private theorem eatPairsWs_two_mul :
    ∀ (m : ℕ) (ws : List ScanWord752),
      eatPairsWs (2 * m) ws = List.replicate m ScanWord752.w10 ++ ws
  | 0, ws => rfl
  | m + 1, ws => by
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, eatPairsWs, eatPairsWs_two_mul m (.w10 :: ws),
      List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem eatPairsWs_two_mul_add_one :
    ∀ (m : ℕ) (ws : List ScanWord752),
      eatPairsWs (2 * m + 1) ws = List.replicate m ScanWord752.w10 ++ ws
  | 0, ws => rfl
  | m + 1, ws => by
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, eatPairsWs, eatPairsWs_two_mul_add_one m (.w10 :: ws),
      List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem drainScanOut_replicate_w10_cons :
    ∀ (m : ℕ) (d : ℕ) (L : List ℕ) (c : ℕ),
      drainScanOut (List.replicate m ScanWord752.w10) (d :: L) c =
        (c + m + 2) :: (d + m + 1) :: L
  | 0, d, L, c => by simp [drainScanOut, bumpL]
  | m + 1, d, L, c => by
    rw [List.replicate_succ, drainScanOut]
    dsimp [bumpL]
    rw [drainScanOut_replicate_w10_cons m (d + 1) L (c + 1)]
    have h1 : c + 1 + m + 2 = c + (m + 1) + 2 := by omega
    have h2 : d + 1 + m + 1 = d + (m + 1) + 1 := by omega
    rw [h1, h2]

private theorem drainScanOut_replicate_append :
    ∀ (m : ℕ) (ws : List ScanWord752) (d : ℕ) (L : List ℕ) (c : ℕ),
      drainScanOut (List.replicate m ScanWord752.w10 ++ ws) (d :: L) c =
        drainScanOut ws ((d + m) :: L) (c + m)
  | 0, ws, d, L, c => by simp
  | m + 1, ws, d, L, c => by
    rw [List.replicate_succ, List.cons_append, drainScanOut]
    dsimp [bumpL]
    rw [drainScanOut_replicate_append m ws (d + 1) L (c + 1)]
    have h1 : d + 1 + m = d + (m + 1) := by omega
    have h2 : c + 1 + m = c + (m + 1) := by omega
    rw [h1, h2]

private theorem scanOut_cons_even_succ (d : ℕ) (L : List ℕ) (m : ℕ) (ws : List ScanWord752) :
    scanOut (d :: L) (2 * (m + 1)) ws =
      drainScanOut (List.replicate m ScanWord752.w10 ++ ws) (bumpL L) (d + 2) := by
  have hmod : (2 * (m + 1)) % 2 = 0 := by omega
  have heat : eatPairsWs (2 * (m + 1)) ws = .w10 :: (List.replicate m ScanWord752.w10 ++ ws) := by
    rw [eatPairsWs_two_mul (m + 1) ws, List.replicate_succ, List.cons_append]
  have hd : 1 * d + 1 + 1 = d + 2 := by omega
  simp only [scanOut, hmod, ↓reduceIte, heat, turnDOut, turnDc0, turnDL0, hd]

private theorem scanOut_cons_odd (d : ℕ) (L : List ℕ) (m : ℕ) (ws : List ScanWord752) :
    scanOut (d :: L) (2 * m + 1) ws =
      scanOut L d (.w010 :: (List.replicate m ScanWord752.w10 ++ ws)) := by
  have hmod : ¬((2 * m + 1) % 2 = 0) := by omega
  have hd : 1 * d = d := Nat.one_mul d
  simp only [scanOut, hmod, ↓reduceIte, eatPairsWs_two_mul_add_one, hd]

/-- 1-step symbolic rule for `[2M + 1, d]`. -/
private theorem step752_odd2 (M d : ℕ) :
    nextStack752 [2 * M + 1, d] = [d + M + 4, M + 1] := by
  have hk : 1 * (2 * M + 1) + 1 = 2 * (M + 1) := by omega
  change scanOut [d] (1 * (2 * M + 1) + 1) [] = _
  rw [hk, scanOut_cons_even_succ d [] M [], List.append_nil]
  dsimp [bumpL]
  rw [drainScanOut_replicate_w10_cons M 0 [] (d + 2)]
  have h1 : d + 2 + M + 2 = d + M + 4 := by omega
  have h2 : 0 + M + 1 = M + 1 := by omega
  rw [h1, h2]

/-- 1-step symbolic rule for `(2M + 1) :: d :: e :: L`. -/
private theorem step752_odd_cons (M d e : ℕ) (L : List ℕ) :
    nextStack752 ((2 * M + 1) :: d :: e :: L) = (d + M + 4) :: (e + M + 2) :: L := by
  have hk : 1 * (2 * M + 1) + 1 = 2 * (M + 1) := by omega
  change scanOut (d :: e :: L) (1 * (2 * M + 1) + 1) [] = _
  rw [hk, scanOut_cons_even_succ d (e :: L) M [], List.append_nil]
  dsimp [bumpL]
  rw [drainScanOut_replicate_w10_cons M (e + 1) L (d + 2)]
  have h1 : d + 2 + M + 2 = d + M + 4 := by omega
  have h2 : e + 1 + M + 1 = e + M + 2 := by omega
  rw [h1, h2]

/-- 1-step symbolic rule for `[2M, 2(N + 1)]`. -/
private theorem step752_even_even2 (M N : ℕ) :
    nextStack752 [2 * M, 2 * (N + 1)] = [M + 2, N + M + 3, N] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * (N + 1)] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * (N + 1)) [] M [], List.append_nil]
  have heat : eatPairsWs (2 * (N + 1)) (.w010 :: List.replicate M ScanWord752.w10) =
      .w10 :: (List.replicate N ScanWord752.w10 ++ (.w010 :: List.replicate M ScanWord752.w10)) :=
        by
    rw [eatPairsWs_two_mul (N + 1), List.replicate_succ, List.cons_append]
  change turnDOut [] (eatPairsWs (2 * (N + 1)) (.w010 :: List.replicate M ScanWord752.w10)) = _
  rw [heat]
  dsimp only [turnDOut, turnDc0, turnDL0]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord752.w10) 0 [] 1]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M (1 + N + 1) [0 + N] 0]
  have h1 : 0 + M + 2 = M + 2 := by omega
  have h2 : 1 + N + 1 + M + 1 = N + M + 3 := by omega
  have h3 : 0 + N = N := by omega
  rw [h1, h2, h3]

/-- 1-step symbolic rule for `[2M, 2(N + 1), e]`. -/
private theorem step752_even_even3 (M N e : ℕ) :
    nextStack752 [2 * M, 2 * (N + 1), e] = [M + 2, e + N + M + 4, N] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * (N + 1), e] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * (N + 1)) [e] M [], List.append_nil,
    scanOut_cons_even_succ e [] N (.w010 :: List.replicate M ScanWord752.w10)]
  dsimp [bumpL]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord752.w10) 0 [] (e + 2)]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M (e + 2 + N + 1) [0 + N] 0]
  have h1 : 0 + M + 2 = M + 2 := by omega
  have h2 : e + 2 + N + 1 + M + 1 = e + N + M + 4 := by omega
  have h3 : 0 + N = N := by omega
  rw [h1, h2, h3]

/-- 1-step symbolic rule for `[2M, 2(N + 1), e, f]`. -/
private theorem step752_even_even4 (M N e f : ℕ) :
    nextStack752 [2 * M, 2 * (N + 1), e, f] = [M + 2, e + N + M + 4, f + N + 1] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * (N + 1), e, f] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * (N + 1)) [e, f] M [], List.append_nil,
    scanOut_cons_even_succ e [f] N (.w010 :: List.replicate M ScanWord752.w10)]
  dsimp [bumpL]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord752.w10) (f + 1) [] (e +
    2)]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M (e + 2 + N + 1) [f + 1 + N] 0]
  have h1 : 0 + M + 2 = M + 2 := by omega
  have h2 : e + 2 + N + 1 + M + 1 = e + N + M + 4 := by omega
  have h3 : f + 1 + N = f + N + 1 := by omega
  rw [h1, h2, h3]

/-- 1-step symbolic rule for `[2M, 2N + 1, 2(K + 1)]`. -/
private theorem step752_even_odd_even3 (M N K : ℕ) :
    nextStack752 [2 * M, 2 * N + 1, 2 * (K + 1)] = [M + 2, N + M + 2, K + N + 2, K] := by
  have hk : 1 * (2 * M) + 1 = 2 * M + 1 := by omega
  change scanOut [2 * N + 1, 2 * (K + 1)] (1 * (2 * M) + 1) [] = _
  rw [hk, scanOut_cons_odd (2 * N + 1) [2 * (K + 1)] M [], List.append_nil,
    scanOut_cons_odd (2 * (K + 1)) [] N (.w010 :: List.replicate M ScanWord752.w10)]
  have heat : eatPairsWs (2 * (K + 1))
      (.w010 :: (List.replicate N ScanWord752.w10 ++ (.w010 :: List.replicate M ScanWord752.w10))) =
      .w10 :: (List.replicate K ScanWord752.w10 ++
        (.w010 :: (List.replicate N ScanWord752.w10 ++ (.w010 :: List.replicate M
          ScanWord752.w10)))) := by
    rw [eatPairsWs_two_mul (K + 1), List.replicate_succ, List.cons_append]
  change turnDOut [] (eatPairsWs (2 * (K + 1))
    (.w010 :: (List.replicate N ScanWord752.w10 ++ (.w010 :: List.replicate M ScanWord752.w10)))) =
      _
  rw [heat]
  dsimp only [turnDOut, turnDc0, turnDL0]
  rw [drainScanOut_replicate_append K
    (.w010 :: (List.replicate N ScanWord752.w10 ++ (.w010 :: List.replicate M ScanWord752.w10))) 0
      [] 1]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_append N (.w010 :: List.replicate M ScanWord752.w10) (1 + K + 1) [0 +
    K] 0]
  dsimp only [drainScanOut]
  rw [drainScanOut_replicate_w10_cons M (0 + N + 1) [1 + K + 1 + N, 0 + K] 0]
  have h1 : 0 + M + 2 = M + 2 := by omega
  have h2 : 0 + N + 1 + M + 1 = N + M + 2 := by omega
  have h3 : 1 + K + 1 + N = K + N + 2 := by omega
  have h4 : 0 + K = K := by omega
  rw [h1, h2, h3, h4]

private theorem step752_odd2_of_eq (d0 d1 M r0 r1 : ℕ)
    (h0 : d0 = 2 * M + 1) (hr0 : r0 = d1 + M + 4) (hr1 : r1 = M + 1) :
    nextStack752 [d0, d1] = [r0, r1] := by
  rw [h0, hr0, hr1]; exact step752_odd2 M d1

private theorem step752_odd3_of_eq (d0 d1 d2 M r0 r1 : ℕ)
    (h0 : d0 = 2 * M + 1) (hr0 : r0 = d1 + M + 4) (hr1 : r1 = d2 + M + 2) :
    nextStack752 [d0, d1, d2] = [r0, r1] := by
  rw [h0, hr0, hr1]; exact step752_odd_cons M d1 d2 []

private theorem step752_odd4_of_eq (d0 d1 d2 d3 M r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M + 1) (hr0 : r0 = d1 + M + 4) (hr1 : r1 = d2 + M + 2) (hr2 : r2 = d3) :
    nextStack752 [d0, d1, d2, d3] = [r0, r1, r2] := by
  rw [h0, hr0, hr1, hr2]; exact step752_odd_cons M d1 d2 [d3]

private theorem step752_ee2_of_eq (d0 d1 M N r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * (N + 1))
    (hr0 : r0 = M + 2) (hr1 : r1 = N + M + 3) (hr2 : r2 = N) :
    nextStack752 [d0, d1] = [r0, r1, r2] := by
  rw [h0, h1, hr0, hr1, hr2]; exact step752_even_even2 M N

private theorem step752_ee3_of_eq (d0 d1 d2 M N r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * (N + 1))
    (hr0 : r0 = M + 2) (hr1 : r1 = d2 + N + M + 4) (hr2 : r2 = N) :
    nextStack752 [d0, d1, d2] = [r0, r1, r2] := by
  rw [h0, h1, hr0, hr1, hr2]; exact step752_even_even3 M N d2

private theorem step752_ee4_of_eq (d0 d1 d2 d3 M N r0 r1 r2 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * (N + 1))
    (hr0 : r0 = M + 2) (hr1 : r1 = d2 + N + M + 4) (hr2 : r2 = d3 + N + 1) :
    nextStack752 [d0, d1, d2, d3] = [r0, r1, r2] := by
  rw [h0, h1, hr0, hr1, hr2]; exact step752_even_even4 M N d2 d3

private theorem step752_eoe3_of_eq (d0 d1 d2 M N K r0 r1 r2 r3 : ℕ)
    (h0 : d0 = 2 * M) (h1 : d1 = 2 * N + 1) (h2 : d2 = 2 * (K + 1))
    (hr0 : r0 = M + 2) (hr1 : r1 = N + M + 2) (hr2 : r2 = K + N + 2) (hr3 : r3 = K) :
    nextStack752 [d0, d1, d2] = [r0, r1, r2, r3] := by
  rw [h0, h1, h2, hr0, hr1, hr2, hr3]; exact step752_even_odd_even3 M N K

private theorem iter_nextStack752_one {L₁ L₂ : List ℕ} (h : nextStack752 L₁ = L₂) :
    nextStack752^[1] L₁ = L₂ := h

private theorem iter_nextStack752_step {n : ℕ} {L₁ L₂ L₃ : List ℕ}
    (h₁ : nextStack752 L₁ = L₂) (h₂ : nextStack752^[n] L₂ = L₃) :
    nextStack752^[n + 1] L₁ = L₃ := by
  rw [Function.iterate_succ_apply, h₁, h₂]

private theorem step_mode0_iter_exact :
    ∀ (n : ℕ) (L : List ℕ),
      (∀ j < n, weightS (nextStack752^[j] L) % 2 = 0) →
      (evalStackCfg1 .mode0 L []) [target_tm]⊢*
      (evalStackCfg1 .mode0 (nextStack752^[n] L) [])
  | 0, L, _ => ⟨0, rfl⟩
  | n + 1, L, hpar => by
    have h0 : weightS L % 2 = 0 := hpar 0 (by omega)
    have hstep := step_mode0_exact L h0
    have hpar' : ∀ j < n, weightS (nextStack752^[j] (nextStack752 L)) % 2 = 0 := by
      intro j hj
      have hj' := hpar (j + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using hj'
    have hrest := step_mode0_iter_exact n (nextStack752 L) hpar'
    rw [Function.iterate_succ_apply]
    rcases step_plus_star_trans hstep hrest with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- Halving Hub Transition (`c = 6` for this machine):
 `H_6(2m, z) ->^1 H_4(m, z + m + 2)`. -/
private theorem hub752_c6_halve (m z : ℕ) :
    nextStack752^[1] (hubCfg 6 (2 * m) z) =
      hubCfg 4 m (z + m + 2) := by
  dsimp only [hubCfg]
  exact step752_ee3_of_eq _ _ _ (2 * m + 2) (z + m + 2) _ _ _ (by omega) (by omega) (by omega) (by
    omega) (by omega)

/-- Halving Hub Transition (`c = 4` for this machine):
 `H_4(2m, z) ->^1 H_5(m, z + m + 1)`. -/
private theorem hub752_c4_halve (m z : ℕ) :
    nextStack752^[1] (hubCfg 4 (2 * m) z) =
      hubCfg 5 m (z + m + 1) := by
  dsimp only [hubCfg]
  exact step752_ee3_of_eq _ _ _ (2 * m + 2) (z + m + 1) _ _ _ (by omega) (by omega) (by omega) (by
    omega) (by omega)

/-- Halving Hub Transition (`c = 8` for this machine):
 `H_8(2m, z) ->^1 H_3(m, z + m + 3)`. -/
private theorem hub752_c8_halve (m z : ℕ) :
    nextStack752^[1] (hubCfg 8 (2 * m) z) =
      hubCfg 3 m (z + m + 3) := by
  dsimp only [hubCfg]
  exact step752_ee3_of_eq _ _ _ (2 * m + 2) (z + m + 3) _ _ _ (by omega) (by omega) (by omega) (by
    omega) (by omega)

/-- Quartering Hub Transition (`c = 4q + 1` for this machine):
 `H_{4q + 1}(4m, 2k + 2) ->^2 H_{q + 6}(m, 2k + 3m + q + 3)`. -/
private theorem hub752_mod4_quarter (q m k : ℕ) :
    nextStack752^[2] (hubCfg (4 * q + 1) (4 * m) (2 * k + 2)) =
      hubCfg (q + 6) m (2 * k + 3 * m + q + 3) := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (4 * m + 2) (2 * k + 2 * m + 2 * q + 2)
    (k) (4 * m + 4) (2 * k + 6 * m + 2 * q + 6) (3 * k + 2 * m + 2 * q + 4) (k) (by omega) (by
      omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_ee4_of_eq _ _ _ _ (2 * m + 2) (k + 3 * m + q + 2) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Quartering Hub Transition (`c = 5` for this machine):
 `H_5(4m, 2k + 2) ->^2 H_7(m, (2k + 2) + 3m + 2)`. -/
private theorem hub752_c5_quarter (m k : ℕ) :
    nextStack752^[2] (hubCfg 5 (4 * m) (2 * k + 2)) =
      hubCfg 7 m (2 * k + 3 * m + 4) := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (4 * m + 2) (2 * k + 2 * m + 4) (k) (4 *
    m + 4) (2 * k + 6 * m + 8) (3 * k + 2 * m + 6) (k) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_ee4_of_eq _ _ _ _ (2 * m + 2) (k + 3 * m + 3) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Odd-`a` Hub Exit to Trunk `T_3` (`c = 4` for this machine):
 `H_4(2m + 1, 2k + 2) ->^3 [2(2k + 2m + 9) + 3, 2k + 2m + 9]`. -/
private theorem hub752_c4_odd_exit (m k : ℕ) :
    nextStack752^[3] (hubCfg 4 (2 * m + 1) (2 * k + 2)) =
      [2 * (2 * k + 2 * m + 9) + 3, 2 * k + 2 * m + 9] := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (2 * m + 3) (2 * k + m + 4) (k) (2 * m +
    5) (2 * k + 3 * m + 9) (3 * k + m + 6) (k) (by omega) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd4_of_eq _ _ _ _ (m + 2) (2 * k + 4 * m + 15) (3 * k + 2
    * m + 10) (k) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_odd3_of_eq _ _ _ (k + 2 * m + 7) _ _ (by omega) (by
    omega) (by omega))

/-- Odd-`a` Hub Re-Entry (`c = 4 -> c = 6` in 8 steps for this machine):
 `H_4(2m + 1, 2k + 2) ->^8 H_6(k + m + 7, k + m + 6)`. -/
private theorem hub752_c4_odd_to_c6 (m k : ℕ) :
    nextStack752^[8] (hubCfg 4 (2 * m + 1) (2 * k + 2)) =
      hubCfg 6 (k + m + 7) (k + m + 6) := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (2 * m + 3) (2 * k + m + 4) (k) (2 * m +
    5) (2 * k + 3 * m + 9) (3 * k + m + 6) (k) (by omega) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd4_of_eq _ _ _ _ (m + 2) (2 * k + 4 * m + 15) (3 * k + 2
    * m + 10) (k) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (k + 2 * m + 7) (4 * k + 4 * m + 21) (2 *
    k + 2 * m + 9) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (2 * k + 2 * m + 10) (4 * k + 4 * m + 23)
    (2 * k + 2 * m + 11) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (2 * k + 2 * m + 11) (4 * k + 4 * m + 26)
    (2 * k + 2 * m + 12) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (2 * k + 2 * m + 13) (k + m + 5) (2 * k + 2
    * m + 15) (3 * k + 3 * m + 21) (k + m + 5) (by omega) (by omega) (by omega) (by omega) (by
      omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (k + m + 7) (4 * k + 4 * m + 32) (2 * k +
    2 * m + 14) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_ee2_of_eq _ _ (2 * k + 2 * m + 16) (k + m + 6) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Odd-`a` Hub Exit to Trunk `T_3` (`c = 5` for this machine):
 `H_5(2m + 1, z) ->^2 [2(z + 2m + 6) + 3, z + 2m + 6]`. -/
private theorem hub752_c5_odd_exit (m z : ℕ) :
    nextStack752^[2] (hubCfg 5 (2 * m + 1) z) =
      [2 * (z + 2 * m + 6) + 3, z + 2 * m + 6] := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (2 * m + 3) (z + m + 2) (2 * m + 5) (2 * z
    + 3 * m + 9) (z + m + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_odd3_of_eq _ _ _ (m + 2) _ _ (by omega) (by omega) (by
    omega))

/-- Odd-`a` Hub Re-Entry (`c = 5 -> c = 6` in 7 steps for this machine):
 `H_5(2m + 1, 2k + 1) ->^7 H_6(k + m + 6, k + m + 5)`. -/
private theorem hub752_c5_odd_to_c6 (m k : ℕ) :
    nextStack752^[7] (hubCfg 5 (2 * m + 1) (2 * k + 1)) =
      hubCfg 6 (k + m + 6) (k + m + 5) := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (2 * m + 3) (2 * k + m + 3) (2 * m + 5) (4
    * k + 3 * m + 11) (2 * k + m + 3) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (m + 2) (4 * k + 4 * m + 17) (2 * k + 2 *
    m + 7) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (2 * k + 2 * m + 8) (4 * k + 4 * m + 19) (2
    * k + 2 * m + 9) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (2 * k + 2 * m + 9) (4 * k + 4 * m + 22) (2
    * k + 2 * m + 10) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (2 * k + 2 * m + 11) (k + m + 4) (2 * k + 2
    * m + 13) (3 * k + 3 * m + 18) (k + m + 4) (by omega) (by omega) (by omega) (by omega) (by
      omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (k + m + 6) (4 * k + 4 * m + 28) (2 * k +
    2 * m + 12) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_ee2_of_eq _ _ (2 * k + 2 * m + 14) (k + m + 5) _ _ _ (by
    omega) (by omega) (by omega) (by omega) (by omega))

/-- Canonical Trunk-to-Hub Entry (`trunk_to_hub` for this machine):
 `A(k) = [24k + 3, 12k + 1] ->^5 H_4(3k + 1, 9k + 4)`. -/
private theorem trunk752_to_hub (k : ℕ) :
    nextStack752^[5] [24 * k + 3, 12 * k + 1] =
      hubCfg 4 (3 * k + 1) (9 * k + 4) := by
  dsimp only [hubCfg]
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (12 * k + 1) (24 * k + 6) (12 * k + 2) (by
    omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (12 * k + 3) (6 * k) (12 * k + 5) (18 * k +
    6) (6 * k) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (6 * k + 2) (24 * k + 12) (12 * k + 4) (by
    omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (12 * k + 6) (6 * k + 1) (12 * k + 8) (18 *
    k + 10) (6 * k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_ee3_of_eq _ _ _ (6 * k + 4) (9 * k + 4) _ _ _ (by omega) (by
    omega) (by omega) (by omega) (by omega))

/-- Period-9 Full Era Closure on Even `k = 2m` (`A(2k) ->^9 A(2k + 1)` for this machine). -/
private theorem era752_even (k : ℕ) :
    nextStack752^[9] [24 * (2 * k) + 3, 12 * (2 * k) + 1] =
      [24 * (2 * k + 1) + 3, 12 * (2 * k + 1) + 1] := by
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (24 * k + 1) (48 * k + 6) (24 * k + 2) (by
    omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (24 * k + 3) (12 * k) (24 * k + 5) (36 * k +
    6) (12 * k) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (12 * k + 2) (48 * k + 12) (24 * k + 4)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (24 * k + 6) (12 * k + 1) (24 * k + 8) (36 *
    k + 10) (12 * k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (12 * k + 4) (18 * k + 4) (12 * k + 6) (42
    * k + 13) (18 * k + 4) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (6 * k + 3) (21 * k + 6) (9 * k + 1) (6 *
    k + 5) (27 * k + 11) (30 * k + 9) (9 * k + 1) (by omega) (by omega) (by omega) (by omega) (by
      omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd4_of_eq _ _ _ _ (3 * k + 2) (30 * k + 17) (33 * k + 13)
    (9 * k + 1) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (15 * k + 8) (48 * k + 25) (24 * k + 11)
    (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_odd2_of_eq _ _ (24 * k + 12) _ _ (by omega) (by omega) (by
    omega))

/-- Period-9 Full Era Closure on `k ≡ 3 (mod 4)` (`A(4k + 3) ->^9 A(4k + 4)` for this machine). -/
private theorem era752_mod4_3 (k : ℕ) :
    nextStack752^[9] [24 * (4 * k + 3) + 3, 12 * (4 * k + 3) + 1] =
      [24 * (4 * k + 4) + 3, 12 * (4 * k + 4) + 1] := by
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (48 * k + 37) (96 * k + 78) (48 * k + 38)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (48 * k + 39) (24 * k + 18) (48 * k + 41)
    (72 * k + 60) (24 * k + 18) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (24 * k + 20) (96 * k + 84) (48 * k + 40)
    (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (48 * k + 42) (24 * k + 19) (48 * k + 44)
    (72 * k + 64) (24 * k + 19) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (24 * k + 22) (36 * k + 31) (24 * k + 24)
    (84 * k + 76) (36 * k + 31) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (12 * k + 12) (42 * k + 37) (12 * k + 14)
    (90 * k + 84) (42 * k + 37) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (6 * k + 7) (45 * k + 41) (6 * k + 9) (93
    * k + 89) (45 * k + 41) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (3 * k + 4) (96 * k + 97) (48 * k + 47)
    (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_odd2_of_eq _ _ (48 * k + 48) _ _ (by omega) (by omega) (by
    omega))

/-- Period-18 Double-Era Closure on `k ≡ 13 (mod 16)` (`A(16k + 13) ->^18 A(16k + 15)` for this
    machine). -/
private theorem era752_mod16_13 (k : ℕ) :
    nextStack752^[18] [24 * (16 * k + 13) + 3, 12 * (16 * k + 13) + 1] =
      [24 * (16 * k + 15) + 3, 12 * (16 * k + 15) + 1] := by
  refine iter_nextStack752_step (step752_odd2_of_eq _ _ (192 * k + 157) (384 * k + 318) (192 * k +
    158) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (192 * k + 159) (96 * k + 78) (192 * k +
    161) (288 * k + 240) (96 * k + 78) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (96 * k + 80) (384 * k + 324) (192 * k +
    160) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (192 * k + 162) (96 * k + 79) (192 * k +
    164) (288 * k + 244) (96 * k + 79) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (96 * k + 82) (144 * k + 121) (96 * k +
    84) (336 * k + 286) (144 * k + 121) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (48 * k + 42) (168 * k + 142) (48 * k +
    44) (360 * k + 309) (168 * k + 142) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (24 * k + 22) (180 * k + 154) (84 * k +
    70) (24 * k + 24) (204 * k + 178) (264 * k + 226) (84 * k + 70) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee4_of_eq _ _ _ _ (12 * k + 12) (102 * k + 88) (12 * k +
    14) (378 * k + 330) (186 * k + 159) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (6 * k + 7) (189 * k + 164) (6 * k + 9)
    (381 * k + 334) (189 * k + 164) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (3 * k + 4) (384 * k + 342) (192 * k +
    170) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (192 * k + 171) (96 * k + 84) (192 * k +
    173) (288 * k + 258) (96 * k + 84) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (96 * k + 86) (384 * k + 348) (192 * k +
    172) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee2_of_eq _ _ (192 * k + 174) (96 * k + 85) (192 * k +
    176) (288 * k + 262) (96 * k + 85) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_ee3_of_eq _ _ _ (96 * k + 88) (144 * k + 130) (96 * k +
    90) (336 * k + 307) (144 * k + 130) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_eoe3_of_eq _ _ _ (48 * k + 45) (168 * k + 153) (72 * k +
    64) (48 * k + 47) (216 * k + 200) (240 * k + 219) (72 * k + 64) (by omega) (by omega) (by
      omega) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd4_of_eq _ _ _ _ (24 * k + 23) (240 * k + 227) (264 * k
    + 244) (72 * k + 64) (by omega) (by omega) (by omega) (by omega)) ?_
  refine iter_nextStack752_step (step752_odd3_of_eq _ _ _ (120 * k + 113) (384 * k + 361) (192 * k
    + 179) (by omega) (by omega) (by omega)) ?_
  exact iter_nextStack752_one (step752_odd2_of_eq _ _ (192 * k + 180) _ _ (by omega) (by omega) (by
    omega))

-- ============================================================================
-- Section 8B: Odd-Weight Parity Escape & Canonical Hub Halting Counterexamples
-- ============================================================================

/-- Any leftward scan in state `D` with odd remainder `k % 2 = 1` across a tail `L` of all-odd
 digits (`∀ d ∈ L,
   d % 2 = 1`) crosses every separator without turning around and halts at `L = []`. -/
private theorem scan_odd_tail_halts (R : List ℕ) :
    ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752),
      k % 2 = 1 → (∀ d ∈ L, d % 2 = 1) →
      ∃ cfg', (((((0 : Fin 2) >> encUnary L) <+ (([1] : List (Fin 2)) ^ k)) <{{(3 : Fin 6)}}
        (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧
        (step target_tm cfg').isNone
  | [], k, ws, hk, _ => by
    rcases eat_pairs_D ((0 : Fin 2) >> encUnary []) R k ws with ⟨ws', h_eat⟩
    rw [hk] at h_eat
    let cfg_halt : Cfg (Fin 2) (Fin 6) :=
      ⟨some 5,
        ⟨(0 : Fin 2), default, (1 : Fin 2) >> ((0 : Fin 2) >> evalScanRight (encUnary R) ws')⟩⟩
    have h_halt :
        ((((0 : Fin 2) >> encUnary []) <+ (([1] : List (Fin 2)) ^ 1)) <{{(3 : Fin 6)}}
          (evalScanRight (encUnary R) ws')) [target_tm]⊢⁺
        cfg_halt :=
      ⟨2, by omega, by simp [multiStep, step, target_tm, Tape.move, Tape.write, encUnary, cfg_halt]⟩
    exact ⟨cfg_halt, step_star_plus_trans h_eat h_halt, by simp [step, target_tm, cfg_halt]⟩
  | d :: L', k, ws, hk, hL => by
    rcases eat_pairs_D ((0 : Fin 2) >> encUnary (d :: L')) R k ws with ⟨ws', h_eat⟩
    rw [hk] at h_eat
    have h_cross :
        ((((0 : Fin 2) >> encUnary (d :: L')) <+ (([1] : List (Fin 2)) ^ 1)) <{{(3 : Fin 6)}}
          (evalScanRight (encUnary R) ws')) [target_tm]⊢⁺
        ((((0 : Fin 2) >> encUnary L') <+ (([1] : List (Fin 2)) ^ (1 * d))) <{{(3 : Fin 6)}}
          (evalScanRight (encUnary R) (.w010 :: ws'))) :=
      ⟨3, by omega,
        by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalScanRight, encUnary]⟩
    have hd : (1 * d) % 2 = 1 := by
      have hd0 := hL d (List.Mem.head _)
      omega
    have hL' : ∀ x ∈ L', x % 2 = 1 := fun x hx => hL x (List.Mem.tail _ hx)
    rcases scan_odd_tail_halts R L' (1 * d) (.w010 :: ws') hd hL' with ⟨cfg', h_rest, h_halt⟩
    exact ⟨cfg', step_star_plus_trans h_eat (step_plus_trans h_cross h_rest), h_halt⟩

/-- Any configuration `evalStackCfg1 .mode0 (d :: L') R` with even head `d % 2 = 0` and all-odd tail
 `∀ x ∈ L', x % 2 = 1` halts in a single scan pass (`⊢⁺`). -/
private theorem step_mode0_even_head_odd_tail_halts (d : ℕ) (L' R : List ℕ)
    (hd : d % 2 = 0) (hL' : ∀ x ∈ L', x % 2 = 1) :
    ∃ cfg', ((evalStackCfg1 .mode0 (d :: L') R) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have h₁ : step target_tm (evalStackCfg1 .mode0 (d :: L') R) =
      some ((((0 : Fin 2) >> encUnary L') <+ (([1] : List (Fin 2)) ^ (1 * d + 1))) <{{(3 : Fin 6)}}
        (evalScanRight (encUnary R) [])) := by
    simp [step, target_tm, Tape.move, Tape.write, evalStackCfg1, evalScanRight, encUnary]
  have hk : (1 * d + 1) % 2 = 1 := by omega
  rcases scan_odd_tail_halts R L' (1 * d + 1) [] hk hL' with ⟨cfg', h₂, h_halt⟩
  exact ⟨cfg', step_plus_trans (step_one h₁) h₂, h_halt⟩

/-- Concrete 2-round halting counterexample inside `EraInv752`:
 `L = [2, 0]` has even weight `weightS [2, 0] = 4 ≡ 0 (mod 2)` (`EraInv752`), steps in 1 round
 to `[4, 3]` with odd weight `9` (`turnHeadBonus = 1`), and halts on Round 2. -/
private theorem eraInv752_counterexample_2_0_halts :
    EraInv752 (evalStackCfg1 .mode0 [2, 0] []) ∧
    nextStack752 [2, 0] = [4, 3] ∧
    ∃ cfg', ((evalStackCfg1 .mode0 [2, 0] []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨[2, 0], rfl, rfl⟩, rfl, ?_⟩
  have h1 : (evalStackCfg1 .mode0 [2, 0] []) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [4, 3] []) :=
    step_mode0_exact [2, 0] rfl
  have hL' : ∀ x ∈ ([3] : List ℕ), x % 2 = 1 := by
    intro x hx; rcases List.mem_singleton.mp hx with rfl; rfl
  rcases step_mode0_even_head_odd_tail_halts 4 [3] [] rfl hL' with ⟨cfg', h2, hhalt⟩
  exact ⟨cfg', step_plus_trans h1 h2, hhalt⟩

/-- Concrete 2-round halting counterexample inside the canonical even-weight 3-element Hub `H_c(a,
  z)`:
 `hubCfg 1 0 0 = H_1(0, 0) = [4, 1, 0]` has `a + z + c = 1` odd (`weightS = 8` even, satisfying
 `EraInv752`), steps in 1 round to `[4, 5, 1]` (where crossing into the trailing `0` flips `weightS`
 to `13` odd), and halts on Round 2. -/
private theorem hub752_c1_0_0_halts :
    EraInv752 (evalStackCfg1 .mode0 (hubCfg 1 0 0) []) ∧
    nextStack752 (hubCfg 1 0 0) = [4, 5, 1] ∧
    ∃ cfg', ((evalStackCfg1 .mode0 (hubCfg 1 0 0) []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨hubCfg 1 0 0, weightS_hubCfg_even 1 0 0 rfl, rfl⟩, rfl, ?_⟩
  have h1 : (evalStackCfg1 .mode0 (hubCfg 1 0 0) []) [target_tm]⊢⁺
      (evalStackCfg1 .mode0 [4, 5, 1] []) :=
    step_mode0_exact (hubCfg 1 0 0) rfl
  have hL' : ∀ x ∈ ([5, 1] : List ℕ), x % 2 = 1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · rcases List.mem_singleton.mp hx' with rfl; rfl
  rcases step_mode0_even_head_odd_tail_halts 4 [5, 1] [] rfl hL' with ⟨cfg', h2, hhalt⟩
  exact ⟨cfg', step_plus_trans h1 h2, hhalt⟩

/-- Concrete 2-round halting counterexample inside `H_5(a, z)`:
 `hubCfg 5 0 0 = H_5(0, 0) = [4, 5, 0]` has `a + z + c = 5` odd (`weightS = 12` even, satisfying
 `EraInv752`), steps in 1 round to `[4, 7, 3]` (odd weight `17`), and halts on Round 2. -/
private theorem hub752_c5_0_0_halts :
    EraInv752 (evalStackCfg1 .mode0 (hubCfg 5 0 0) []) ∧
    nextStack752 (hubCfg 5 0 0) = [4, 7, 3] ∧
    ∃ cfg', ((evalStackCfg1 .mode0 (hubCfg 5 0 0) []) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨⟨hubCfg 5 0 0, weightS_hubCfg_even 5 0 0 rfl, rfl⟩, rfl, ?_⟩
  have h1 : (evalStackCfg1 .mode0 (hubCfg 5 0 0) []) [target_tm]⊢⁺
      (evalStackCfg1 .mode0 [4, 7, 3] []) :=
    step_mode0_exact (hubCfg 5 0 0) rfl
  have hL' : ∀ x ∈ ([7, 3] : List ℕ), x % 2 = 1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · rcases List.mem_singleton.mp hx' with rfl; rfl
  rcases step_mode0_even_head_odd_tail_halts 4 [7, 3] [] rfl hL' with ⟨cfg', h2, hhalt⟩
  exact ⟨cfg', step_plus_trans h1 h2, hhalt⟩

private theorem init_reaches_stack_system :
    ∃ (m_g : StackMode) (L_g R_g : List ℕ),
      ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧
      3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a) := by
  refine ⟨.mode0, [5, 6, 0], [], ?_, by decide, ⟨5, by simp, by decide⟩⟩
  have h1 : (evalStackCfg1 .mode0 [1] []) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [3, 1] []) :=
    step_mode0_exact [1] rfl
  have h2 : (evalStackCfg1 .mode0 [3, 1] []) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [6, 2] []) :=
    step_mode0_exact [3, 1] rfl
  have h3 : (evalStackCfg1 .mode0 [6, 2] []) [target_tm]⊢⁺ (evalStackCfg1 .mode0 [5, 6, 0] []) :=
    step_mode0_exact [6, 2] rfl
  exact init_reaches_stack752.trans (h1.trans (h2.trans h3))

private theorem rule_modeD_zero (L R : List ℕ) :
    (evalStackCfg1 .modeD (0 :: L) R) [target_tm]⊢⁺ (evalStackCfg1 .mode4 L R) :=
  ⟨1, by omega,
    by simp [multiStep, step, target_tm, Tape.move, Tape.write, evalStackCfg1, encUnary]⟩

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
  Or.inl
    ⟨.modeD, .mode4, 0, id, id, fun _ => Nat.le_refl _, fun z L R => rule_modeD_zero (z :: L) R⟩

private theorem stack_system_closed (cfg : Cfg (Fin 2) (Fin 6)) (h_in : IsInStackSystem1 cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧
      (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone) := by
  rcases h_in with ⟨m, L, R, rfl⟩
  exact step_stack752 m L R

private theorem audit_modes_bounded :
    ∃ modes : List StackMode, modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes :=
  ⟨[.mode0, .modeD, .mode4], by decide, fun m => by cases m <;> simp⟩

private theorem audit_valid_stack_modes : IsValidStackModes encUnary encUnary evalStackCfg1 := by
  intro m
  cases m with
  | mode0 => exact ⟨2, .id [], .id [], by decide, by decide, Or.inl (fun _ _ => rfl)⟩
  | modeD => exact ⟨3, .id [], .id [1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mode4 => exact ⟨4, .id [0], .id [0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

private theorem audit_block_encoding :
    ∃ strideL offsetL sepL strideR offsetR sepR : ℕ,
      strideL > 0 ∧ offsetL > 0 ∧ sepL > 0 ∧
      strideR > 0 ∧ offsetR > 0 ∧ sepR > 0 ∧
      (∀ a L,
        encUnary (a :: L) = (encUnary L <+ (([0] : List (Fin 2)) ^ sepL)) <+
          (([1] : List (Fin 2)) ^ (strideL * a + offsetL))) ∧
      (∀ d R,
        encUnary (d :: R) = (([1] : List (Fin 2)) ^ (strideR * d + offsetR)) +>
          ((([0] : List (Fin 2)) ^ sepR) +> encUnary R)) :=
  ⟨1, 1, 1, 1, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega,
    (fun _ _ => rfl), (fun _ _ => rfl)⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
  Stack.HasStackReduction.of_oneDigit target_tm StackMode encUnary encUnary evalStackCfg1
    IsInStackSystem1 ⟨
    rfl, rfl, (fun _ _ => by simp [encUnary]), (fun _ _ => by simp [encUnary]),
    ⟨nonSurjWitness, rfl, encUnary_ne_witness⟩, ⟨nonSurjWitness, rfl, encUnary_ne_witness⟩,
    audit_block_encoding, audit_modes_bounded, audit_valid_stack_modes,
    fun _ => Iff.rfl, fun m L R => ⟨m, L, R, rfl⟩,
    init_reaches_stack_system, stack_transfer, stack_system_closed⟩

end BusyBeaver.M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD
