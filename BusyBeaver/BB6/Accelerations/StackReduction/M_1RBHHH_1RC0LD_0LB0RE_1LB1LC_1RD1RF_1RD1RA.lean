/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge

/-!
# Busy Beaver Holdout `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`

Formal `HasStackReduction` proof for `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`,
a 6-mode (`B0`, `C0`, `D0`, `BL`, `CL`, `CR`) symmetric `(2, 2)`-separator pair-stack
(`dSym = 1, sSym = 0`) with bounded `CR` lookahead.
-/

@[expose] public section

open Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
private inductive StackMode where
  | B0
  | C0
  | D0
  | BL
  | CL
  | CR

private def encLeft : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (a, b) :: L =>
      (encLeft L <+ (([0] : List (Fin 2)) ^ (1 + b % 2))) <+
        (([1] : List (Fin 2)) ^ (1 * a + 1))

private def encRight : List (ℕ × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (d, b) :: R =>
      (([1] : List (Fin 2)) ^ (1 * d + 1)) +>
        ((([0] : List (Fin 2)) ^ (1 + b % 2)) +> encRight R)

private def evalStackCfg : StackMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .B0, L, R => ⟨some 1, ⟨0, applyView (.id []) (encLeft L), applyView (.id []) (encRight R)⟩⟩
  | .C0, L, R => ⟨some 2, ⟨0, applyView (.id []) (encLeft L), applyView (.id []) (encRight R)⟩⟩
  | .D0, L, R => ⟨some 3, ⟨0, applyView (.id []) (encLeft L), applyView (.id []) (encRight R)⟩⟩
  | .BL, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id []) (encRight R))
  | .CL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .CR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))

private def IsInStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop := ∃ m L R, cfg = evalStackCfg m L R

private def pushOrBump : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (a, b) :: S => (a + 1, b) :: S

private def ClosesCfg (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)

private def SweepD0 (L M : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 3, ⟨0, encLeft L, (0 : Fin 2) >> encRight M⟩⟩

private def IsExcursionExit (W : ListBlank (Fin 2)) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (step target_tm cfg).isNone ∨
  ∃ M : List (ℕ × ℕ), M ≠ [] ∧
    (cfg = (W <{{2}} encRight M) ∨
     cfg = (W <{{1}} ((0 : Fin 2) >> encRight M)) ∨
     cfg = (W <{{3}} ((0 : Fin 2) >> encRight M)) ∨
     cfg = (W <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight M)) ∨
     cfg = (W <{{1}} encRight M))
private def oddSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: S => b % 2 + oddSum S

private def wtStack : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, _) :: S => (2 * d + 1) + wtStack S

private def onesPrefix : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, U => U
  | m + 1, U => (1 : Fin 2) >> onesPrefix m U

private def pairs10 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, U => U
  | r + 1, U => (1 : Fin 2) >> (0 : Fin 2) >> pairs10 r U

private def StopperSeq (o : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∃ k M', oddSum M' ≤ o ∧ L = List.replicate k (0, 0) ++ ((0, 1) :: M')) ∨
  (∃ k d b M', b % 2 + oddSum M' + 1 ≤ o ∧ L = List.replicate (k + 1) (0, 0) ++ ((d + 1, b) :: M'))

private def ExcursionStopper (W : ListBlank (Fin 2)) (o : ℕ) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  (step target_tm cfg).isNone ∨
  (∃ b M', b % 2 + oddSum M' ≤ o ∧ cfg = (W <{{2}} encRight ((0, b) :: M'))) ∨
  (∃ b M', b % 2 + oddSum M' + 1 ≤ o ∧ cfg = (W <{{1}} ((0 : Fin 2) >> encRight ((0, b) :: M')))) ∨
  (∃ L, StopperSeq o L ∧ cfg = (W <{{3}} ((0 : Fin 2) >> encRight L))) ∨
  (∃ b M', b % 2 + oddSum M' ≤ o ∧
    cfg = (W <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, b) :: M')))) ∨
  (∃ o', o' + 1 ≤ o ∧ ∃ L, StopperSeq o' L ∧ cfg = (W <{{1}} encRight L))

private def ExcursionBounded (W : ListBlank (Fin 2)) (o : ℕ) (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ ExcursionStopper W o cfg'

private theorem left_zero_sweep_closes (L M : List (ℕ × ℕ)) (hM : M ≠ []) : ClosesCfg (SweepD0 L M)
  :=
by
  have multiStep_trans_local : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ},
      multiStep target_tm c₁ m = some c₂ → multiStep target_tm c₂ n = some c₃ →
      multiStep target_tm c₁ (m + n) = some c₃ := by
    intro c₁ c₂ c₃ m n h₁ h₂
    simp only [multiStep] at h₁ h₂ ⊢
    rw [Nat.add_comm, Function.iterate_add_apply, h₁]
    exact h₂
  have step_closes : ∀ {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → ClosesCfg c₂ → ClosesCfg c₁ := by
    intro c₁ c₂ h₁ ⟨c₃, ⟨k, hk, h₂⟩, hmem⟩
    exact ⟨c₃, ⟨1 + k, by omega, multiStep_trans_local h₁ h₂⟩, hmem⟩
  have step_in_sys : ∀ (m : StackMode) (L₀ R₀ : List (ℕ × ℕ)) {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → c₂ = evalStackCfg m L₀ R₀ → ClosesCfg c₁ := by
    intro m L₀ R₀ c₁ c₂ h₁ heq
    rw [heq] at h₁
    exact ⟨evalStackCfg m L₀ R₀, ⟨1, Nat.zero_lt_one, h₁⟩, Or.inl ⟨m, L₀, R₀, rfl⟩⟩
  have encLeft_eq : ∀ S : List (ℕ × ℕ), encLeft S = encRight S := by
    intro S
    induction S with
    | nil => rfl
    | cons p S ih => simp only [encLeft, encRight, ih]
  induction L generalizing M with
  | nil =>
    refine step_in_sys .B0 [] ((0, 0) :: M) ?_ rfl
    simp only [SweepD0, encLeft, step, target_tm, Option.map, Tape.write, Tape.move]
    rfl
  | cons p L' ih =>
    rcases p with ⟨a, b⟩
    cases a with
    | zero =>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have henc : encLeft ((0, b) :: L') = (1 : Fin 2) >> (0 : Fin 2) >> encLeft L' := by
          rw [encLeft_eq, encLeft_eq L']
          simp only [encRight, hb]
          rfl
        have hs1 : step target_tm (SweepD0 ((0, b) :: L') M) =
            some ⟨some 1, ⟨1, (0 : Fin 2) >> encLeft L', encRight ((0, 0) :: M)⟩⟩ := by
          simp only [SweepD0, henc, step, target_tm, Option.map, Tape.write, Tape.move,
            ListBlank.head_cons, ListBlank.tail_cons]
          rfl
        have hs2 : step target_tm ⟨some 1, ⟨1, (0 : Fin 2) >> encLeft L', encRight ((0, 0) :: M)⟩⟩ =
            some (SweepD0 L' ((0, 0) :: M)) := by
          simp only [SweepD0, step, target_tm, Option.map, Tape.write, Tape.move,
            ListBlank.head_cons, ListBlank.tail_cons]
        exact step_closes hs1 (step_closes hs2 (ih ((0, 0) :: M) (List.cons_ne_nil _ _)))
      · refine step_in_sys .BL ((0, b) :: L') ((0, 0) :: M) ?_ rfl
        simp only [SweepD0, step, target_tm, Option.map, Tape.write, Tape.move]
        rfl
    | succ a' =>
      refine step_in_sys .BL ((a' + 1, b) :: L') ((0, 0) :: M) ?_ rfl
      simp only [SweepD0, step, target_tm, Option.map, Tape.write, Tape.move]
      rfl

private theorem right_excursion_returns (W : ListBlank (Fin 2)) (R : List (ℕ × ℕ)) :
    ∃ cfg', ((W {{(4 : Fin 6)}}> encRight R) [target_tm]⊢⁺ cfg') ∧ IsExcursionExit W cfg' :=
by
  have default_head_local : (default : ListBlank (Fin 2)).head = 0 := rfl
  have default_tail_local : (default : ListBlank (Fin 2)).tail = default := rfl
  have zero_cons_default_local : ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
    have h := ListBlank.cons_head_tail (default : ListBlank (Fin 2))
    rwa [default_head_local, default_tail_local] at h
  have encRight_succ : ∀ (a b : ℕ) (S : List (ℕ × ℕ)),
      encRight ((a + 1, b) :: S) = (1 : Fin 2) >> encRight ((a, b) :: S) := by
    intro a b S
    simp only [encRight, Nat.one_mul]
    rfl
  have encRight_zero_even : ∀ (b : ℕ), b % 2 = 0 → ∀ (S : List (ℕ × ℕ)),
      encRight ((0, b) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> encRight S := by
    intro b hb S
    simp only [encRight, hb]
    rfl
  have encRight_zero_odd : ∀ (b : ℕ), b % 2 = 1 → ∀ (S : List (ℕ × ℕ)),
      encRight ((0, b) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight S := by
    intro b hb S
    simp only [encRight, hb]
    rfl
  have encRight_00 : ∀ (S : List (ℕ × ℕ)),
      encRight ((0, 0) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> encRight S := fun _ => rfl
  have encRight_01 : ∀ (S : List (ℕ × ℕ)),
      encRight ((0,
        1) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight S := fun _ => rfl
  have encRight_head : ∀ (d b : ℕ) (R : List (ℕ × ℕ)), (encRight ((d, b) :: R)).head = 1 := by
    intro d b R
    simp only [encRight, Nat.one_mul]
    exact ListBlank.head_cons 1 _
  have encRight_cons_decomp : ∀ (d b : ℕ) (R : List (ℕ × ℕ)),
      encRight ((d, b) :: R) = (1 : Fin 2) >> (encRight ((d, b) :: R)).tail := by
    intro d b R
    have h := (ListBlank.cons_head_tail (encRight ((d, b) :: R))).symm
    rwa [encRight_head d b R] at h
  have encRight_ne_nil_decomp : ∀ {M : List (ℕ × ℕ)}, M ≠ [] →
      encRight M = (1 : Fin 2) >> (encRight M).tail := by
    intro M hM
    cases M with
    | nil => contradiction
    | cons p M' => exact encRight_cons_decomp p.1 p.2 M'
  have encRight_zero_decomp : ∀ (b : ℕ) (M' : List (ℕ × ℕ)),
      ∃ T : ListBlank (Fin 2),
        encRight ((0, b) :: M') = (1 : Fin 2) >> (0 : Fin 2) >> T ∧
        encRight ((1, b) :: M') = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> T := by
    intro b M'
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · exact ⟨encRight M', encRight_zero_even b hb M',
        by rw [encRight_succ 0 b M', encRight_zero_even b hb M']⟩
    · exact ⟨(0 : Fin 2) >> encRight M', encRight_zero_odd b hb M',
        by rw [encRight_succ 0 b M', encRight_zero_odd b hb M']⟩
  have one_cons_encRight : ∀ (S : List (ℕ × ℕ)),
      (1 : Fin 2) >> encRight S = encRight (pushOrBump S) := by
    intro S
    cases S with
    | nil =>
      change (1 : Fin 2) >> (default : ListBlank (Fin 2)) =
        (1 : Fin 2) >> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))
      rw [zero_cons_default_local]
    | cons p S' => exact (encRight_succ p.1 p.2 S').symm
  have encRight_00_nil : encRight [(0, 0)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
    rw [encRight_00 [], encRight, zero_cons_default_local]
  have encRight_01_nil : encRight [(0, 1)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
    rw [encRight_01 [], encRight, zero_cons_default_local, zero_cons_default_local]
  have encRight_0_any_nil : ∀ (b : ℕ),
    encRight [(0, b)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
    intro b
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [encRight_zero_even b hb [], encRight, zero_cons_default_local]
    · rw [encRight_zero_odd b hb [], encRight, zero_cons_default_local, zero_cons_default_local]
  have encRight_append_00_eq_01 : ∀ (pfx : List (ℕ × ℕ)),
      encRight (pfx ++ [(0, 0)]) = encRight (pfx ++ [(0, 1)]) := by
    intro pfx
    induction pfx with
    | nil => simp only [List.nil_append, encRight_00_nil, encRight_01_nil]
    | cons p pfx' ih => simp only [List.cons_append, encRight, ih]
  have cfg_goL_zero : ∀ (q : Fin 6) (l r : ListBlank (Fin 2)),
      (((0 : Fin 2) >> l) <{{q}} r) = ⟨some q, ⟨0, l, r⟩⟩ := by
    intro q l r
    simp only [ListBlank.head_cons, ListBlank.tail_cons]
  have oddSum_pushOrBump : ∀ (S : List (ℕ × ℕ)), oddSum (pushOrBump S) = oddSum S := by
    intro S
    cases S with
    | nil => rfl
    | cons p S' => rfl
  have oddSum_replicate_00 : ∀ (k : ℕ) (S : List (ℕ × ℕ)),
      oddSum (List.replicate k (0, 0) ++ S) = oddSum S := by
    intro k S
    induction k with
    | zero => rfl
    | succ k' ih =>
      simp only [List.replicate_succ, List.cons_append, oddSum, Nat.zero_mod, Nat.zero_add, ih]
  have replicate_append_cons_same : ∀ (r : ℕ) (x : ℕ × ℕ) (N : List (ℕ × ℕ)),
      List.replicate r x ++ (x :: N) = List.replicate (r + 1) x ++ N := by
    intro r x N
    induction r with
    | zero => rfl
    | succ r' ih => simp only [List.replicate_succ, List.cons_append, ih]
  have replicate_append_cons_ne_nil : ∀ (k : ℕ) (p : ℕ × ℕ) (M' : List (ℕ × ℕ)),
      List.replicate k (0, 0) ++ (p :: M') ≠ [] := by
    intro k p M'
    cases k with
    | zero => exact List.cons_ne_nil _ _
    | succ k' => exact List.cons_ne_nil _ _
  have stopperSeq_mono : ∀ {o₁ o₂ : ℕ} {L : List (ℕ × ℕ)},
      o₁ ≤ o₂ → StopperSeq o₁ L → StopperSeq o₂ L := by
    rintro o₁ o₂ L hle (⟨k, M', ho, rfl⟩ | ⟨k, d, b, M', ho, rfl⟩)
    · exact Or.inl ⟨k, M', by omega, rfl⟩
    · exact Or.inr ⟨k, d, b, M', by omega, rfl⟩
  have stopperSeq_cons_00 : ∀ {o : ℕ} {L : List (ℕ × ℕ)},
      StopperSeq o L → StopperSeq o ((0, 0) :: L) := by
    rintro o L (⟨k, M', ho, rfl⟩ | ⟨k, d, b, M', ho, rfl⟩)
    · exact Or.inl ⟨k + 1, M', ho, by simp only [List.replicate_succ, List.cons_append]⟩
    · exact Or.inr ⟨k + 1, d, b, M', ho, by simp only [List.replicate_succ, List.cons_append]⟩
  have stopperSeq_prepend_zeros : ∀ (r : ℕ) {o : ℕ} {L : List (ℕ × ℕ)},
      StopperSeq o L → StopperSeq o (List.replicate r (0, 0) ++ L) := by
    intro r
    induction r with
    | zero => intro o L h; simpa only [List.replicate_zero, List.nil_append] using h
    | succ r' ih =>
      intro o L h
      simp only [List.replicate_succ, List.cons_append]
      exact stopperSeq_cons_00 (ih h)
  have stopperSeq_ne_nil : ∀ {o : ℕ} {L : List (ℕ × ℕ)}, StopperSeq o L → L ≠ [] := by
    rintro o L (⟨k, M', _, rfl⟩ | ⟨k, d, b, M', _, rfl⟩)
    · exact replicate_append_cons_ne_nil k (0, 1) M'
    · exact replicate_append_cons_ne_nil (k + 1) (d + 1, b) M'
  have excursionStopper_mono : ∀ {U : ListBlank (Fin 2)} {o₁ o₂ : ℕ} {cfg : Cfg (Fin 2) (Fin 6)},
      o₁ ≤ o₂ → ExcursionStopper U o₁ cfg → ExcursionStopper U o₂ cfg := by
    rintro U o₁ o₂ cfg hle
      (hh | ⟨b, M', ho, hcfg⟩ | ⟨b, M', ho, hcfg⟩ | ⟨L, hL, hcfg⟩ |
       ⟨b, M', ho, hcfg⟩ | ⟨o', ho', L, hL, hcfg⟩)
    · exact Or.inl hh
    · exact Or.inr (Or.inl ⟨b, M', by omega, hcfg⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, M', by omega, hcfg⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L, stopperSeq_mono hle hL, hcfg⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, M', by omega, hcfg⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o', by omega, L, hL, hcfg⟩))))
  have excursionBounded_mono : ∀ {U : ListBlank (Fin 2)} {o₁ o₂ : ℕ} {cfg : Cfg (Fin 2) (Fin 6)},
      o₁ ≤ o₂ → ExcursionBounded U o₁ cfg → ExcursionBounded U o₂ cfg := by
    rintro U o₁ o₂ cfg hle ⟨cfg', hrp, hstop⟩
    exact ⟨cfg', hrp, excursionStopper_mono hle hstop⟩
  have excursionStopper_to_exit : ∀ {U : ListBlank (Fin 2)} {o : ℕ} {cfg : Cfg (Fin 2) (Fin 6)},
      ExcursionStopper U o cfg → IsExcursionExit U cfg := by
    rintro U o cfg
      (hh | ⟨b, M', _, hcfg⟩ | ⟨b, M', _, hcfg⟩ | ⟨L, hL, hcfg⟩ |
       ⟨b, M', _, hcfg⟩ | ⟨_, _, L, hL, hcfg⟩)
    · exact Or.inl hh
    · exact Or.inr ⟨(0, b) :: M', List.cons_ne_nil _ _, Or.inl hcfg⟩
    · exact Or.inr ⟨(0, b) :: M', List.cons_ne_nil _ _, Or.inr (Or.inl hcfg)⟩
    · exact Or.inr ⟨L, stopperSeq_ne_nil hL, Or.inr (Or.inr (Or.inl hcfg))⟩
    · exact Or.inr ⟨(0, b) :: M', List.cons_ne_nil _ _, Or.inr (Or.inr (Or.inr (Or.inl hcfg)))⟩
    · exact Or.inr ⟨L, stopperSeq_ne_nil hL, Or.inr (Or.inr (Or.inr (Or.inr hcfg)))⟩
  have multiStep_trans_local : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ},
      multiStep target_tm c₁ m = some c₂ → multiStep target_tm c₂ n = some c₃ →
      multiStep target_tm c₁ (m + n) = some c₃ := by
    intro c₁ c₂ c₃ m n h₁ h₂
    simp only [multiStep] at h₁ h₂ ⊢
    rw [Nat.add_comm, Function.iterate_add_apply, h₁]
    exact h₂
  have ms1 : ∀ {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → multiStep target_tm c₁ 1 = some c₂ := id
  have ms_step : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ},
      step target_tm c₁ = some c₂ → multiStep target_tm c₂ n = some c₃ →
      multiStep target_tm c₁ (1 + n) = some c₃ := fun h₁ h₂ => multiStep_trans_local (ms1 h₁) h₂
  have reachesPlus_trans : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)},
      (c₁ [target_tm]⊢⁺ c₂) → (c₂ [target_tm]⊢⁺ c₃) → (c₁ [target_tm]⊢⁺ c₃) := by
    rintro c₁ c₂ c₃ ⟨m, hm, h₁⟩ ⟨n, hn, h₂⟩
    exact ⟨m + n, by omega, multiStep_trans_local h₁ h₂⟩
  have step_goR_cons : ∀ {q q' : Fin 6} {s w a : Fin 2},
      target_tm q s = some (some q', Stmt.write w .right) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, a >> r⟩⟩ = some ⟨some q', ⟨a, w >> l, r⟩⟩ := by
    intro q q' s w a htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move, ListBlank.head_cons,
      ListBlank.tail_cons]
  have step_goR_any : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .right) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, r⟩⟩ = some ((w >> l) {{q'}}> r) := by
    intro q q' s w htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move]
  have step_goR_def : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .right) →
      ∀ (l : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, default⟩⟩ = some ⟨some q', ⟨0, w >> l, default⟩⟩ := by
    intro q q' s w htm l
    simp only [step, htm, Option.map, Tape.write, Tape.move, default_head_local, default_tail_local]
  have step_goL_cons : ∀ {q q' : Fin 6} {s w a : Fin 2},
      target_tm q s = some (some q', Stmt.write w .left) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, a >> l, r⟩⟩ = some ⟨some q', ⟨a, l, w >> r⟩⟩ := by
    intro q q' s w a htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move, ListBlank.head_cons,
      ListBlank.tail_cons]
  have step_goL_any : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .left) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, r⟩⟩ = some (l <{{q'}} (w >> r)) := by
    intro q q' s w htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move]
  have rp_step : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → (c₂ [target_tm]⊢⁺ c₃) → (c₁ [target_tm]⊢⁺ c₃) := by
    rintro c₁ c₂ c₃ h₁ ⟨n, hn, h₂⟩
    exact ⟨1 + n, by omega, ms_step h₁ h₂⟩
  have rp_eq : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → c₂ = c₃ → (c₁ [target_tm]⊢⁺ c₃) := by
    intro c₁ c₂ c₃ h₁ heq
    rw [heq] at h₁
    exact ⟨1, Nat.zero_lt_one, h₁⟩
  have rp_ms : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m : ℕ},
      multiStep target_tm c₁ m = some c₂ → (c₂ [target_tm]⊢⁺ c₃) → (c₁ [target_tm]⊢⁺ c₃) := by
    rintro c₁ c₂ c₃ m h₁ ⟨n, hn, h₂⟩
    exact ⟨m + n, by omega, multiStep_trans_local h₁ h₂⟩
  have eb_rp : ∀ {U : ListBlank (Fin 2)} {o : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      (c₁ [target_tm]⊢⁺ c₂) → ExcursionBounded U o c₂ → ExcursionBounded U o c₁ := by
    rintro U o c₁ c₂ h₁ ⟨cfg', h₂, hstop⟩
    exact ⟨cfg', reachesPlus_trans h₁ h₂, hstop⟩
  have sweep_F_zeros : ∀ (k r : ℕ) (U : ListBlank (Fin 2)) (S : List (ℕ × ℕ)),
      multiStep target_tm
        ⟨some 5, ⟨0, pairs10 r U, encRight (List.replicate k (0, 0) ++ S)⟩⟩ (4 * k) =
      some ⟨some 5, ⟨0, pairs10 (r + k) U, encRight S⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro r U S
      simp only [Nat.mul_zero, Nat.add_zero, List.replicate_zero, List.nil_append, multiStep,
        Function.iterate_zero_apply]
    | succ k' ih =>
      intro r U S
      simp only [List.replicate_succ, List.cons_append, encRight_00]
      have s1 :=
        @step_goR_cons 5 3 0 1 1 rfl (pairs10 r U) ((0 : Fin 2) >> encRight (List.replicate k' (0,
          0) ++ S))
      have s2 :=
        @step_goL_cons 3 2 1 1 1 rfl (pairs10 r U) ((0 : Fin 2) >> encRight (List.replicate k' (0,
          0) ++ S))
      have s3 :=
        @step_goR_cons 2 4 1 0 1 rfl (pairs10 r U) ((0 : Fin 2) >> encRight (List.replicate k' (0,
          0) ++ S))
      have s4 :=
        @step_goR_cons 4 5 1 1 0 rfl ((0 : Fin 2) >> pairs10 r U) (encRight (List.replicate k' (0,
          0) ++ S))
      have h4 : multiStep target_tm
          ⟨some 5,
            ⟨0, pairs10 r U,
              (1 : Fin 2) >> (0 : Fin 2) >> encRight (List.replicate k' (0, 0) ++ S)⟩⟩ 4 =
          some ⟨some 5, ⟨0, pairs10 (r + 1) U, encRight (List.replicate k' (0, 0) ++ S)⟩⟩ :=
        ms_step s1 (ms_step s2 (ms_step s3 (ms1 s4)))
      have h_tot := multiStep_trans_local h4 (ih (r + 1) U S)
      have h_arith1 : 4 + 4 * k' = 4 * (k' + 1) := by omega
      have h_arith2 : r + 1 + k' = r + (k' + 1) := by omega
      rwa [h_arith1, h_arith2] at h_tot
  have sweep_B_pairs10 : ∀ (r : ℕ) (V : ListBlank (Fin 2)) (N : List (ℕ × ℕ)),
      multiStep target_tm ((pairs10 r V) <{{1}} encRight N) (2 * r) =
      some (V <{{1}} encRight (List.replicate r (0, 0) ++ N)) := by
    intro r
    induction r with
    | zero =>
      intro V N
      simp only [Nat.mul_zero, pairs10, List.replicate_zero, List.nil_append, multiStep,
        Function.iterate_zero_apply]
    | succ r' ih =>
      intro V N
      simp only [pairs10, ListBlank.head_cons, ListBlank.tail_cons]
      have s1 := @step_goL_cons 1 3 1 0 0 rfl (pairs10 r' V) (encRight N)
      have s2 := @step_goL_any 3 1 0 1 rfl (pairs10 r' V) ((0 : Fin 2) >> encRight N)
      have h2 := ms_step s1 (ms1 s2)
      have h_tot := multiStep_trans_local h2 (ih V ((0, 0) :: N))
      have h_arith : (1 + 1) + 2 * r' = 2 * (r' + 1) := by omega
      rw [h_arith, replicate_append_cons_same] at h_tot
      exact h_tot
  have sweep_D0_pairs10 : ∀ (r : ℕ) (U : ListBlank (Fin 2)) (N : List (ℕ × ℕ)),
      multiStep target_tm ⟨some 3, ⟨0, pairs10 r U, (0 : Fin 2) >> encRight N⟩⟩ (2 * r) =
      some ⟨some 3, ⟨0, U, (0 : Fin 2) >> encRight (List.replicate r (0, 0) ++ N)⟩⟩ := by
    intro r
    induction r with
    | zero =>
      intro U N
      simp only [Nat.mul_zero, pairs10, List.replicate_zero, List.nil_append, multiStep,
        Function.iterate_zero_apply]
    | succ r' ih =>
      intro U N
      simp only [pairs10]
      have s1 :=
        @step_goL_cons 3 1 0 1 1 rfl ((0 : Fin 2) >> pairs10 r' U) ((0 : Fin 2) >> encRight N)
      have s2 := @step_goL_cons 1 3 1 0 0 rfl (pairs10 r' U) (encRight ((0, 0) :: N))
      have h2 := ms_step s1 (ms1 s2)
      have h_tot := multiStep_trans_local h2 (ih U ((0, 0) :: N))
      have h_arith : (1 + 1) + 2 * r' = 2 * (r' + 1) := by omega
      rw [h_arith, replicate_append_cons_same] at h_tot
      exact h_tot
  have finish_B_Ub : ∀ (r : ℕ) (Ub : ListBlank (Fin 2)) (N : List (ℕ × ℕ)),
      (((pairs10 r ((1 : Fin 2) >> Ub)) <{{1}} encRight N) [target_tm]⊢⁺
        (Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate r (0, 0) ++ N)))) := by
    intro r Ub N
    refine rp_ms (sweep_B_pairs10 r ((1 : Fin 2) >> Ub) N) ?_
    simp only [ListBlank.head_cons, ListBlank.tail_cons]
    exact rp_eq (step_goL_any rfl _ _) rfl
  have finish_D0_Ub : ∀ (r : ℕ) (Ub : ListBlank (Fin 2)) (N : List (ℕ × ℕ)),
      (⟨some 3, ⟨0, pairs10 r ((1 : Fin 2) >> Ub), (0 : Fin 2) >> encRight N⟩⟩ [target_tm]⊢⁺
        (Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate (r + 1) (0, 0) ++ N)))) := by
    intro r Ub N
    refine rp_ms (sweep_D0_pairs10 r ((1 : Fin 2) >> Ub) N) ?_
    refine rp_step (step_goL_cons rfl _ _) ?_
    exact rp_eq (step_goL_any rfl _ _)
      (by simp only [List.replicate_succ, List.cons_append, encRight_00])
  have drain_C0 : ∀ (m : ℕ) (U_w : ListBlank (Fin 2)) (o b : ℕ) (M' : List (ℕ × ℕ)),
      b % 2 + oddSum M' + 1 ≤ o →
      ExcursionBounded U_w o ⟨some 2, ⟨0, onesPrefix m U_w, encRight ((0, b) :: M')⟩⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U_w o b M' ho
      cases m with
      | zero =>
        simp only [onesPrefix]
        exact ⟨U_w <{{1}} ((0 : Fin 2) >> encRight ((0, b) :: M')),
          rp_eq (step_goL_any rfl _ _) rfl,
          Or.inr (Or.inr (Or.inl ⟨b, M', ho, rfl⟩))⟩
      | succ m1 =>
        cases m1 with
        | zero =>
          simp only [onesPrefix]
          refine ⟨U_w <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, b) :: M')), ?_,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, M', by omega, rfl⟩))))⟩
          exact rp_step (step_goL_cons rfl _ _) (rp_eq (step_goL_any rfl _ _) rfl)
        | succ m2 =>
          cases m2 with
          | zero =>
            simp only [onesPrefix]
            refine ⟨U_w <{{2}} encRight ((0, 1) :: (0, b) :: M'), ?_,
              Or.inr (Or.inl ⟨1, (0, b) :: M', by simp only [oddSum]; omega, rfl⟩)⟩
            exact rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goL_any rfl _ _) rfl
          | succ m' =>
            rcases encRight_zero_decomp b M' with ⟨T, h0b, h1b⟩
            have h9 : (⟨some 2, ⟨0, onesPrefix (m' + 3) U_w, encRight ((0, b) :: M')⟩⟩ [target_tm]⊢⁺
                ⟨some 2, ⟨0, onesPrefix m' U_w, encRight ((0, 0) :: (1, b) :: M')⟩⟩) := by
              simp only [onesPrefix, h0b]
              exact rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_eq (step_goL_cons rfl _ _) (by rw [encRight_00, h1b])
            exact eb_rp h9 (ih m' (by omega) U_w o 0 ((1, b) :: M') (by simp only [oddSum]; omega))
  have drain_Form1 : ∀ (m : ℕ) (U_w : ListBlank (Fin 2)) (o b : ℕ) (M' : List (ℕ × ℕ)),
      b % 2 + oddSum M' + 1 ≤ o →
      ExcursionBounded U_w o (((0 : Fin 2) >> onesPrefix m U_w) <{{1}} ((0 : Fin 2) >> encRight ((0,
        b) :: M'))) := by
    intro m U_w o b M' ho
    have h1 : ((((0 : Fin 2) >> onesPrefix m U_w) <{{1}} ((0 : Fin 2) >> encRight ((0,
      b) :: M'))) [target_tm]⊢⁺
        ⟨some 2, ⟨0, onesPrefix (m + 1) U_w, encRight ((0, b) :: M')⟩⟩) := by
      simp only [ListBlank.head_cons, ListBlank.tail_cons, onesPrefix]
      exact rp_eq (step_goR_cons rfl _ _) rfl
    exact eb_rp h1 (drain_C0 (m + 1) U_w o b M' ho)
  have drain_Form2_d1 : ∀ (m : ℕ) (U_w : ListBlank (Fin 2)) (o k : ℕ) (M' : List (ℕ × ℕ)),
      oddSum M' + 1 ≤ o →
      ExcursionBounded U_w o
        (((0 : Fin 2) >> onesPrefix m U_w) <{{3}} ((0 : Fin 2) >> encRight (List.replicate k (0,
          0) ++ ((0, 1) :: M')))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U_w o k M' ho
      cases m with
      | zero =>
        simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons]
        refine ⟨U_w <{{1}} encRight (List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M')),
          rp_eq (step_goL_any rfl _ _)
            (by simp only [List.replicate_succ, List.cons_append, encRight_00]), ?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨oddSum M', ho, List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M'),
            Or.inl ⟨k + 1, M', le_rfl, rfl⟩, rfl⟩))))
      | succ m1 =>
        cases m1 with
        | zero =>
          simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons]
          refine
            ⟨U_w <{{3}} ((0 : Fin 2) >> encRight (List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M'))),
              ?_, ?_⟩
          · exact rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goL_any rfl _ _)
                (by simp only [List.replicate_succ, List.cons_append, encRight_00])
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M'),
                Or.inl ⟨k + 1, M', by omega, rfl⟩, rfl⟩)))
        | succ m2 =>
          cases m2 with
          | zero =>
            simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons]
            refine
              ⟨U_w <{{2}} encRight ((0, 0) :: List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M')),
                ?_, ?_⟩
            · exact rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_eq (step_goL_any rfl _ _)
                  (by simp only [List.replicate_succ, List.cons_append, encRight_00])
            · refine Or.inr (Or.inl ⟨0, List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M'), ?_, rfl⟩)
              rw [oddSum_replicate_00]
              simp only [oddSum]
              omega
          | succ m' =>
            let U := onesPrefix m' U_w
            let U₀ := (1 : Fin 2) >> (0 : Fin 2) >> U
            let Z := pairs10 k U₀
            have h_step : ((((0 : Fin 2) >> onesPrefix (m' + 3) U_w) <{{3}}
                ((0 : Fin 2) >> encRight (List.replicate k (0, 0) ++ ((0, 1) :: M')))) [target_tm]⊢⁺
                (((0 : Fin 2) >> U) <{{3}}
                  ((0 : Fin 2) >> encRight (List.replicate k (0,
                    0) ++ ((0, 1) :: (0, 0) :: pushOrBump M'))))) := by
              rw [cfg_goL_zero]
              simp only [onesPrefix]
              refine rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) ?_
              have h_swF : multiStep target_tm
                  ⟨some 5,
                    ⟨0, pairs10 0 U₀, encRight (List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M'))⟩⟩
                  (4 * (k + 1)) =
                  some ⟨some 5, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> Z, encRight ((0, 1) :: M')⟩⟩ := by
                have h := sweep_F_zeros (k + 1) 0 U₀ ((0, 1) :: M')
                have ha : 0 + (k + 1) = k + 1 := Nat.zero_add _
                rw [ha] at h
                exact h
              change (⟨some 5, ⟨0, pairs10 0 U₀,
                encRight (List.replicate (k + 1) (0, 0) ++ ((0, 1) :: M'))⟩⟩ [target_tm]⊢⁺ _)
              refine rp_ms h_swF ?_
              rw [encRight_01]
              refine rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_any rfl _ _) ?_
              rw [one_cons_encRight, ← encRight_00, ← encRight_01]
              exact finish_B_Ub k ((0 : Fin 2) >> U) ((0, 1) :: (0, 0) :: pushOrBump M')
            exact eb_rp h_step (ih m' (by omega) U_w o k ((0, 0) :: pushOrBump M')
              (by simp only [oddSum, oddSum_pushOrBump]; omega))
  have drain_Form3 : ∀ (m : ℕ) (U_w : ListBlank (Fin 2)) (o b : ℕ) (M' : List (ℕ × ℕ)),
      b % 2 + oddSum M' + 1 ≤ o →
      ExcursionBounded U_w o (((0 : Fin 2) >> onesPrefix m U_w) <{{3}} ((0 : Fin 2) >> (0 : Fin 2)
        >> encRight ((0, b) :: M'))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U_w o b M' ho
      cases m with
      | zero =>
        simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons]
        exact ⟨U_w <{{1}} encRight ((0, 1) :: (0, b) :: M'),
          rp_eq (step_goL_any rfl _ _) rfl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨b % 2 + oddSum M', ho, (0, 1) :: (0, b) :: M',
              Or.inl ⟨0, (0, b) :: M', by simp only [oddSum]; omega, rfl⟩, rfl⟩))))⟩
      | succ m1 =>
        cases m1 with
        | zero =>
          simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons]
          refine ⟨U_w <{{3}} ((0 : Fin 2) >> encRight ((0, 1) :: (0, b) :: M')), ?_, ?_⟩
          · exact rp_step (step_goL_cons rfl _ _) (rp_eq (step_goL_any rfl _ _) rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨(0, 1) :: (0, b) :: M', Or.inl
                ⟨0, (0, b) :: M', by simp only [oddSum]; omega, rfl⟩, rfl⟩)))
        | succ m2 =>
          cases m2 with
          | zero =>
            simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons]
            refine ⟨U_w <{{2}} encRight ((0, 0) :: (0, 1) :: (0, b) :: M'), ?_, ?_⟩
            · exact rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_eq (step_goL_any rfl _ _) rfl
            · exact Or.inr (Or.inl ⟨0, (0, 1) :: (0, b) :: M', by simp only [oddSum]; omega, rfl⟩)
          | succ m' =>
            rcases encRight_zero_decomp b M' with ⟨T, h0b, h1b⟩
            have h15 : ((((0 : Fin 2) >> onesPrefix (m' + 3) U_w) <{{3}}
                ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, b) :: M'))) [target_tm]⊢⁺
                (((0 : Fin 2) >> onesPrefix m' U_w) <{{3}}
                  ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, 0) :: (1, b) :: M')))) := by
              simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons, h0b]
              exact rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_eq (step_goL_any rfl _ _) (by
                  simp only [ListBlank.head_cons, ListBlank.tail_cons, encRight_00, h1b])
            exact eb_rp h15 (ih m' (by omega) U_w o 0 ((1, b) :: M') (by simp only [oddSum]; omega))
  have b0_shuttle_reduces : ∀ (k k_ones : ℕ) (U_w : ListBlank (Fin 2)) (o_in : ℕ) (N : List (ℕ ×
    ℕ)),
      oddSum N ≤ o_in →
      let c₀ : Cfg (Fin 2) (Fin 6) :=
        ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight (List.replicate k (0, 0) ++ ((0, 1) :: N))⟩⟩
      (ExcursionBounded U_w (o_in + 1) c₀) ∨
      (∃ m' b M', b % 2 + oddSum M' ≤ o_in ∧
        (c₀ [target_tm]⊢⁺ ⟨some 2, ⟨0, onesPrefix (m' + 2) U_w, encRight ((0, b) :: M')⟩⟩)) ∨
      (∃ m', c₀ [target_tm]⊢⁺
        (((0 : Fin 2) >> onesPrefix m' U_w) <{{3}} ((0 : Fin 2) >> encRight [(0, 1), (0, 0),
          (0, 0)]))) ∨
      (∃ m' d₀ b₀ N', b₀ % 2 + oddSum N' ≤ o_in ∧
        (c₀ [target_tm]⊢⁺
          ((pairs10 1 ((1 : Fin 2) >> (0 : Fin 2) >> onesPrefix m' U_w)) {{(2 : Fin 6)}}>
            encRight ((d₀ + 2, b₀) :: N')))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro k_ones U_w o_in N hN
      dsimp only
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, encRight_01]
        cases k_ones with
        | zero =>
          simp only [onesPrefix]
          left
          have h7 : (⟨some 1,
            ⟨0, U_w, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight N⟩⟩ [target_tm]⊢⁺
              (U_w <{{3}} ((0 : Fin 2) >> encRight ((0, 0) :: pushOrBump N)))) := by
            exact rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, one_cons_encRight])
          cases N with
          | nil =>
            refine ⟨U_w <{{3}} ((0 : Fin 2) >> encRight [(0, 0), (0, 1)]), ?_, ?_⟩
            · have heq : encRight ((0, 0) :: pushOrBump []) = encRight [(0, 0), (0, 1)] :=
                encRight_append_00_eq_01 [(0, 0)]
              rwa [heq] at h7
            · exact Or.inr (Or.inr (Or.inr (Or.inl
                ⟨[(0, 0), (0, 1)], Or.inl ⟨1, [], Nat.zero_le _, rfl⟩, rfl⟩)))
          | cons p N' =>
            rcases p with ⟨d₀, b₀⟩
            refine
              ⟨U_w <{{3}} ((0 : Fin 2) >> encRight ((0, 0) :: pushOrBump ((d₀, b₀) :: N'))), h7, ?_⟩
            refine Or.inr (Or.inr (Or.inr (Or.inl
              ⟨[(0, 0), (d₀ + 1, b₀)] ++ N', Or.inr ⟨0, d₀, b₀, N', ?_, rfl⟩, rfl⟩)))
            simp only [oddSum] at hN
            omega
        | succ k1 =>
          cases k1 with
          | zero =>
            simp only [onesPrefix]
            left
            refine ⟨U_w <{{2}} encRight ((0, 0) :: (0, 0) :: pushOrBump N), ?_, ?_⟩
            · exact rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, encRight_00, one_cons_encRight])
            · refine Or.inr (Or.inl ⟨0, (0, 0) :: pushOrBump N, ?_, rfl⟩)
              simp only [oddSum, oddSum_pushOrBump]
              omega
          | succ m' =>
            simp only [onesPrefix]
            let U₀ := onesPrefix m' U_w
            have h14 : (⟨some 1, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> U₀,
                (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight N⟩⟩ [target_tm]⊢⁺
                ⟨some 5, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> U₀,
                  encRight (pushOrBump N)⟩⟩) := by
              exact rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_eq (step_goR_cons rfl _ _) (by rw [← one_cons_encRight])
            cases N with
            | nil =>
              right; right; left
              refine ⟨m', reachesPlus_trans h14 ?_⟩
              change (⟨some 5, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> U₀,
                encRight [(0, 0)]⟩⟩ [target_tm]⊢⁺ _)
              rw [encRight_00_nil]
              refine rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_def rfl _) <|
                rp_step (step_goR_def rfl _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) <|
                rp_step (step_goL_cons rfl _ _) ?_
              exact rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, encRight_00_nil])
            | cons p N' =>
              rcases p with ⟨d₀, b₀⟩
              right; right; right
              refine ⟨m', d₀, b₀, N', by simp only [oddSum] at hN; omega, reachesPlus_trans h14 ?_⟩
              change (⟨some 5, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> U₀,
                encRight ((d₀ + 1, b₀) :: N')⟩⟩ [target_tm]⊢⁺ _)
              rw [encRight_succ]
              exact rp_step (step_goR_cons rfl _ _) <|
                rp_eq (step_goL_cons rfl _ _) (by
                  simp only [U₀, pairs10, encRight_succ, ListBlank.head_cons, ListBlank.tail_cons])
      | succ k1 =>
        cases k1 with
        | zero =>
          right; left
          refine ⟨k_ones, 0, pushOrBump N, by rw [oddSum_pushOrBump]; omega, ?_⟩
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
            encRight_00, encRight_01]
          exact rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_eq (step_goR_cons rfl _ _) (by simp only [onesPrefix, one_cons_encRight])
        | succ k₀ =>
          let U' := onesPrefix k_ones U_w
          let V := (0 : Fin 2) >> (1 : Fin 2) >> U'
          have h_step : (⟨some 1, ⟨0, U',
              encRight (List.replicate (k₀ + 2) (0, 0) ++ ((0, 1) :: N))⟩⟩ [target_tm]⊢⁺
              ⟨some 1, ⟨0, onesPrefix (k_ones + 1) U_w,
                encRight (List.replicate k₀ (0, 0) ++ ((0, 1) :: (0, 0) :: pushOrBump N))⟩⟩) := by
            simp only [List.replicate_succ, List.cons_append, encRight_00]
            refine rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) ?_
            have h_swF : multiStep target_tm
                ⟨some 5, ⟨0, pairs10 1 V, encRight (List.replicate k₀ (0, 0) ++ ((0, 1) :: N))⟩⟩
                (4 * k₀) =
                some
                  ⟨some 5,
                    ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> pairs10 k₀ V, encRight ((0, 1) :: N)⟩⟩ := by
              have h := sweep_F_zeros k₀ 1 V ((0, 1) :: N)
              have ha : 1 + k₀ = k₀ + 1 := by omega
              rw [ha] at h
              exact h
            change (⟨some 5, ⟨0, pairs10 1 V,
              encRight (List.replicate k₀ (0, 0) ++ ((0, 1) :: N))⟩⟩ [target_tm]⊢⁺ _)
            refine rp_ms h_swF ?_
            rw [encRight_01]
            refine rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) ?_
            have s11 := @step_goL_any 3 1 0 1 rfl (pairs10 k₀ V)
              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight
                N)
            have heq_r : (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight N =
                encRight ((0, 1) :: (0, 0) :: pushOrBump N) := by
              rw [one_cons_encRight, ← encRight_00, ← encRight_01]
            rw [heq_r] at s11
            have h_swB := sweep_B_pairs10 k₀ V ((0, 1) :: (0, 0) :: pushOrBump N)
            dsimp only [V, U'] at h_swB
            rw [cfg_goL_zero] at h_swB
            exact ⟨1 + 2 * k₀, by omega, ms_step s11 h_swB⟩
          rcases ih k₀ (by omega) (k_ones + 1) U_w o_in ((0, 0) :: pushOrBump N)
              (by simp only [oddSum, oddSum_pushOrBump]; omega) with
            h_eb | ⟨m', b, M', hb, hrp⟩ | ⟨m', hrp⟩ | ⟨m', d₀, b₀, N', hb, hrp⟩
          · exact Or.inl (eb_rp h_step h_eb)
          · exact Or.inr (Or.inl ⟨m', b, M', hb, reachesPlus_trans h_step hrp⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨m', reachesPlus_trans h_step hrp⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨m', d₀, b₀, N', hb, reachesPlus_trans h_step hrp⟩))
  have pairs10_cr_reduces : ∀ (n : ℕ) (M' : List (ℕ × ℕ)), M'.length = n →
      ∀ (Ub : ListBlank (Fin 2)) (r d b : ℕ),
      let c₀ : Cfg (Fin 2) (Fin 6) :=
        (pairs10 (r + 1) ((1 : Fin 2) >> Ub)) {{(2 : Fin 6)}}> encRight ((d + 1, b) :: M')
      (∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) ∨
      (∃ k_out M'_out, oddSum M'_out ≤ b % 2 + oddSum M' ∧
        (c₀ [target_tm]⊢⁺
          (Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate k_out (0,
            0) ++ ((0, 1) :: M'_out)))))) ∨
      (∃ r' M_rem, M_rem ≠ [] ∧ 1 + oddSum M_rem ≤ b % 2 + oddSum M' ∧
        (c₀ [target_tm]⊢⁺
          (((0 : Fin 2) >> pairs10 (r' + 1) ((1 : Fin 2) >> Ub)) {{(4 : Fin 6)}}>
            encRight ((1, 1) :: M_rem)))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro M' hlen Ub r d b
      dsimp only
      let U₁ := (1 : Fin 2) >> Ub
      let P := pairs10 r U₁
      cases d with
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · cases M' with
          | nil =>
            right; left
            refine ⟨r, [(0, 0), (0, 0)], by simp only [oddSum]; omega, ?_⟩
            simp only [pairs10, encRight_succ 0 b [], encRight_0_any_nil b,
              ListBlank.head_cons, ListBlank.tail_cons]
            refine rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_any rfl _ _) ?_
            rw [← encRight_00_nil, ← encRight_00, ← encRight_01]
            exact finish_B_Ub r Ub [(0, 1), (0, 0), (0, 0)]
          | cons p M'' =>
            rcases p with ⟨d', b'⟩
            have h4 : (((pairs10 (r + 1) U₁) {{(2 : Fin 6)}}> encRight ((1, b) :: (d', b') :: M''))
                [target_tm]⊢⁺
                ((pairs10 (r + 2) U₁) {{(2 : Fin 6)}}> encRight ((d' + 1, b') :: M''))) := by
              simp only [pairs10, encRight_succ 0 b ((d', b') :: M''),
                encRight_zero_even b hb ((d', b') :: M''), ListBlank.head_cons, ListBlank.tail_cons]
              rw [encRight_cons_decomp d' b' M'']
              exact rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_step (step_goR_cons rfl _ _) <|
                rp_eq (step_goL_cons rfl _ _) (by
                  simp only [encRight_succ d' b' M'', ← encRight_cons_decomp d' b' M'',
                    ListBlank.head_cons, ListBlank.tail_cons])
            have hlen_lt : M''.length < n := by
              rw [← hlen]
              exact Nat.lt_succ_self M''.length
            rcases ih M''.length hlen_lt M'' rfl Ub (r + 1) d' b' with
              ⟨cfg', hrp, hhalt⟩ | ⟨k_out, M'_out, ho_out, hrp⟩ | ⟨r', M_rem, hne, ho_rem, hrp⟩
            · exact Or.inl ⟨cfg', reachesPlus_trans h4 hrp, hhalt⟩
            · exact Or.inr (Or.inl ⟨k_out, M'_out,
                by simp only [oddSum, hb] at ho_out ⊢; omega, reachesPlus_trans h4 hrp⟩)
            · exact Or.inr (Or.inr ⟨r', M_rem, hne,
                by simp only [oddSum, hb] at ho_rem ⊢; omega, reachesPlus_trans h4 hrp⟩)
        · right; left
          refine ⟨r, (0, 0) :: pushOrBump M',
            by simp only [oddSum, oddSum_pushOrBump]; omega, ?_⟩
          simp only [pairs10, encRight_succ 0 b M', encRight_zero_odd b hb M',
            ListBlank.head_cons, ListBlank.tail_cons]
          refine rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_any rfl _ _) ?_
          rw [one_cons_encRight, ← encRight_00, ← encRight_01]
          exact finish_B_Ub r Ub ((0, 1) :: (0, 0) :: pushOrBump M')
      | succ d1 =>
        cases d1 with
        | zero =>
          cases M' with
          | nil =>
            right; left
            refine ⟨r + 1, [(0, 0), (0, 0)], by simp only [oddSum]; omega, ?_⟩
            simp only [pairs10, encRight_succ 1 b [], encRight_succ 0 b [], encRight_0_any_nil b,
              ListBlank.head_cons, ListBlank.tail_cons]
            refine rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) ?_
            simp only [zero_cons_default_local]
            refine rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_any rfl _ _) ?_
            rw [← encRight_00_nil, ← encRight_00, ← encRight_01, ← encRight_00]
            have h_fin := finish_B_Ub r Ub [(0, 0), (0, 1), (0, 0), (0, 0)]
            simpa only [replicate_append_cons_same] using h_fin
          | cons p M'' =>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · rcases p with ⟨d', b'⟩
              have h4 : (((pairs10 (r + 1) U₁) {{(2 : Fin 6)}}> encRight ((2, b) :: (d',
                b') :: M''))
                  [target_tm]⊢⁺
                  ⟨some 1,
                    ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                      (0 : Fin 2) >> P,
                    (encRight ((d', b') :: M'')).tail⟩⟩) := by
                simp only [pairs10, encRight_succ 1 b ((d', b') :: M''),
                  encRight_succ 0 b ((d', b') :: M''), encRight_zero_even b hb ((d', b') :: M''),
                  ListBlank.head_cons, ListBlank.tail_cons]
                rw [encRight_cons_decomp d' b' M'']
                exact rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_eq (step_goR_cons rfl _ _) (by simp only [ListBlank.tail_cons, P])
              cases d' with
              | succ d'' =>
                have h6 : (⟨some 1,
                  ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0
                    : Fin 2) >> P,
                    (encRight ((d'' + 1, b') :: M'')).tail⟩⟩ [target_tm]⊢⁺
                    ((pairs10 (r + 3) U₁) {{(2 : Fin 6)}}> encRight ((d'' + 1, b') :: M''))) := by
                  rw [encRight_succ d'' b' M'', ListBlank.tail_cons,
                    encRight_cons_decomp d'' b' M'']
                  exact rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_eq (step_goL_cons rfl _ _) (by
                      simp only [pairs10, ← encRight_cons_decomp d'' b' M'',
                        ListBlank.head_cons, P])
                have h10 := reachesPlus_trans h4 h6
                have hlen_lt : M''.length < n := by
                  rw [← hlen]
                  exact Nat.lt_succ_self M''.length
                rcases ih M''.length hlen_lt M'' rfl Ub (r + 2) d'' b' with
                  ⟨cfg', hrp, hhalt⟩ | ⟨k_out, M'_out, ho_out, hrp⟩ | ⟨r', M_rem, hne, ho_rem, hrp⟩
                · exact Or.inl ⟨cfg', reachesPlus_trans h10 hrp, hhalt⟩
                · exact Or.inr (Or.inl ⟨k_out, M'_out,
                    by simp only [oddSum, hb] at ho_out ⊢; omega, reachesPlus_trans h10 hrp⟩)
                · exact Or.inr (Or.inr ⟨r', M_rem, hne,
                    by simp only [oddSum, hb] at ho_rem ⊢; omega, reachesPlus_trans h10 hrp⟩)
              | zero =>
                rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb'
                · right; left
                  refine ⟨r + 1, (0, 0) :: pushOrBump M'',
                    by simp only [oddSum, oddSum_pushOrBump, hb, hb']; omega,
                    reachesPlus_trans h4 ?_⟩
                  rw [encRight_zero_even b' hb' M'', ListBlank.tail_cons]
                  refine rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) ?_
                  rw [one_cons_encRight, ← encRight_00, ← encRight_01]
                  exact finish_D0_Ub r Ub ((0, 1) :: (0, 0) :: pushOrBump M'')
                · right; left
                  refine ⟨r + 1, (0, 0) :: (0, 0) :: M'',
                    by simp only [oddSum, hb, hb']; omega,
                    reachesPlus_trans h4 ?_⟩
                  rw [encRight_zero_odd b' hb' M'', ListBlank.tail_cons]
                  refine rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) ?_
                  rw [← encRight_00, ← encRight_00, ← encRight_01]
                  exact finish_D0_Ub r Ub ((0, 1) :: (0, 0) :: (0, 0) :: M'')
            · right; right
              refine ⟨r, p :: M'', List.cons_ne_nil _ _,
                by simp only [oddSum, hb]; omega, ?_⟩
              simp only [pairs10, encRight_succ 1 b (p :: M''), encRight_succ 0 b (p :: M''),
                encRight_zero_odd b hb (p :: M''), ListBlank.head_cons, ListBlank.tail_cons]
              exact rp_eq (step_goR_any rfl _ _) (by
                simp only [encRight_succ 0 1 (p :: M''), encRight_01,
                  ListBlank.head_cons, ListBlank.tail_cons])
        | succ d₂ =>
          left
          simp only [pairs10, encRight_succ (d₂ + 2) b M', encRight_succ (d₂ + 1) b M',
            encRight_succ d₂ b M', ListBlank.head_cons, ListBlank.tail_cons]
          rw [encRight_cons_decomp d₂ b M']
          let cfg_halt : Cfg (Fin 2) (Fin 6) :=
            ⟨some 0,
              ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> P,
              (encRight ((d₂, b) :: M')).tail⟩⟩
          refine ⟨cfg_halt, ?_, rfl⟩
          exact rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goR_cons rfl _ _) <|
            rp_eq (step_goR_cons rfl _ _) rfl
  have unwind_v_one_step : ∀ (Ub : ListBlank (Fin 2)) (r o : ℕ) (cfg₁ : Cfg (Fin 2) (Fin 6)),
      let V := (0 : Fin 2) >> pairs10 r ((1 : Fin 2) >> Ub)
      ExcursionStopper V o cfg₁ →
      ExcursionStopper Ub o cfg₁ ∨
      ExcursionBounded Ub o cfg₁ ∨
      (∃ o', o' + 1 ≤ o ∧ ∃ L, StopperSeq o' L ∧ cfg₁ = (V <{{1}} encRight L)) := by
    intro Ub r o cfg₁ V hstop
    rcases hstop with hh | ⟨b, M', ho, rfl⟩ | ⟨b, M', ho, rfl⟩ | ⟨L, hL, rfl⟩ |
      ⟨b, M', ho, rfl⟩ | ⟨o', ho', L, hL, hcfg⟩
    · exact Or.inl (Or.inl hh)
    · right; left
      simp only [V, ListBlank.head_cons, ListBlank.tail_cons]
      cases r with
      | zero =>
        simp only [pairs10]
        refine ⟨Ub <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, b) :: M')), ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, M', ho, rfl⟩))))⟩
        exact rp_step (step_goL_cons rfl _ _) (rp_eq (step_goL_any rfl _ _) rfl)
      | succ r₀ =>
        simp only [pairs10]
        refine
          ⟨Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate r₀ (0,
            0) ++ ((0, 1) :: (0, b) :: M'))),
          ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨r₀, (0, b) :: M', ho, rfl⟩, rfl⟩)))⟩
        refine rp_step (step_goL_cons rfl _ _) <|
          rp_step (step_goL_cons rfl _ _) <|
          rp_step (step_goL_any rfl _ _) ?_
        rw [← encRight_01]
        exact finish_B_Ub r₀ Ub ((0, 1) :: (0, b) :: M')
    · right; left
      simp only [V, ListBlank.head_cons, ListBlank.tail_cons]
      cases r with
      | zero =>
        simp only [pairs10]
        refine ⟨Ub <{{2}} encRight ((0, 1) :: (0, b) :: M'), ?_,
          Or.inr (Or.inl ⟨1, (0, b) :: M', by simp only [oddSum]; omega, rfl⟩)⟩
        exact rp_step (step_goR_cons rfl _ _) <|
          rp_step (step_goL_cons rfl _ _) <|
          rp_step (step_goL_cons rfl _ _) <|
          rp_eq (step_goL_any rfl _ _) rfl
      | succ r₁ =>
        cases r₁ with
        | zero =>
          simp only [pairs10]
          refine ⟨Ub <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, 1) :: (0, b) :: M')), ?_,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨1, (0, b) :: M', by simp only [oddSum]; omega, rfl⟩))))⟩
          exact rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_eq (step_goL_any rfl _ _) rfl
        | succ r₀ =>
          simp only [pairs10]
          refine
            ⟨Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate r₀ (0,
              0) ++ ((0, 1) :: (0, 1) :: (0, b) :: M'))),
            ?_, Or.inr (Or.inr (Or.inr (Or.inl
              ⟨_, Or.inl ⟨r₀, (0, 1) :: (0, b) :: M', by simp only [oddSum]; omega, rfl⟩, rfl⟩)))⟩
          refine rp_step (step_goR_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_any rfl _ _) ?_
          rw [← encRight_01, ← encRight_01]
          exact finish_B_Ub r₀ Ub ((0, 1) :: (0, 1) :: (0, b) :: M')
    · right; left
      simp only [V, ListBlank.head_cons, ListBlank.tail_cons]
      exact ⟨Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate (r + 1) (0, 0) ++ L)),
        finish_D0_Ub r Ub L,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨_, stopperSeq_prepend_zeros (r + 1) hL, rfl⟩)))⟩
    · right; left
      simp only [V, ListBlank.head_cons, ListBlank.tail_cons]
      refine
        ⟨Ub <{{3}} ((0 : Fin 2) >> encRight (List.replicate r (0, 0) ++ ((0, 1) :: (0, b) :: M'))),
        ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨r, (0, b) :: M', ho, rfl⟩, rfl⟩)))⟩
      refine rp_step (step_goL_any rfl _ _) ?_
      rw [← encRight_01]
      exact finish_B_Ub r Ub ((0, 1) :: (0, b) :: M')
    · exact Or.inr (Or.inr ⟨o', ho', L, hL, hcfg⟩)
  have bridge_Form2_d2 : ∀ (m' : ℕ) (U_w : ListBlank (Fin 2)) (S : List (ℕ × ℕ)), S ≠ [] →
      ((((0 : Fin 2) >> onesPrefix (m' + 3) U_w) <{{3}} ((0 : Fin 2) >> encRight ((0, 0) :: S)))
        [target_tm]⊢⁺
        (((0 : Fin 2) >> pairs10 2 ((1 : Fin 2) >> ((0 : Fin 2) >> onesPrefix m' U_w)))
          {{(4 : Fin 6)}}> encRight S)) := by
    intro m' U_w S hS
    simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons, encRight_00]
    rw [encRight_ne_nil_decomp hS]
    exact rp_step (step_goL_cons rfl _ _) <|
      rp_step (step_goL_cons rfl _ _) <|
      rp_step (step_goL_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goL_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goL_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goL_cons rfl _ _) <|
      rp_eq (step_goR_any rfl _ _) (by
        simp only [pairs10, ← encRight_ne_nil_decomp hS])
  have bridge_Shuttle_d2 : ∀ (U' : ListBlank (Fin 2)) (S : List (ℕ × ℕ)), S ≠ [] →
      (⟨some 1, ⟨0, U', encRight ((0, 0) :: S)⟩⟩ [target_tm]⊢⁺
        (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> U') {{(4 : Fin 6)}}> encRight S)) := by
    intro U' S hS
    rw [encRight_00, encRight_ne_nil_decomp hS]
    exact rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goR_cons rfl _ _) <|
      rp_step (step_goL_cons rfl _ _) <|
      rp_eq (step_goR_any rfl _ _) (by rw [← encRight_ne_nil_decomp hS])
  have top_excursion_dispatch : ∀ (U_w : ListBlank (Fin 2)) (S : List (ℕ × ℕ)),
      let c₀ := U_w {{(4 : Fin 6)}}> encRight S
      ExcursionBounded U_w (oddSum S) c₀ ∨
      (∃ r R_sub, oddSum R_sub = oddSum S ∧ wtStack R_sub + 1 ≤ wtStack S ∧
        (c₀ [target_tm]⊢⁺ (((0 : Fin 2) >> pairs10 r ((1 : Fin 2) >> U_w)) {{(4 : Fin 6)}}>
          encRight R_sub))) ∨
      (∃ k_ones R_sub, oddSum R_sub + 1 ≤ oddSum S ∧
        (c₀ [target_tm]⊢⁺ (((0 : Fin 2) >> onesPrefix k_ones U_w) {{(4 : Fin 6)}}> encRight
          R_sub))) ∨
      (∃ R_sub, oddSum R_sub + 1 ≤ oddSum S ∧
        (c₀ [target_tm]⊢⁺ (((0 : Fin 2) >> (0 : Fin 2) >> onesPrefix 4 U_w) {{(4 : Fin 6)}}>
          encRight R_sub))) ∨
      (∃ R_sub, oddSum R_sub + 1 ≤ oddSum S ∧
        (c₀ [target_tm]⊢⁺ (((0 : Fin 2) >> pairs10 0 ((1 : Fin 2) >> U_w)) {{(4 : Fin 6)}}>
          encRight R_sub))) := by
    intro U_w S
    dsimp only
    cases S with
    | nil =>
      left
      simp only [encRight, default_head_local, default_tail_local]
      refine ⟨U_w <{{3}} ((0 : Fin 2) >> encRight [(0, 1)]), ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨[(0, 1)], Or.inl ⟨0, [], le_rfl, rfl⟩, rfl⟩)))⟩
      exact rp_step (step_goR_def rfl _) <|
        rp_step (step_goL_cons rfl _ _) <|
        rp_eq (step_goL_any rfl _ _) (by rw [encRight_01_nil])
    | cons p R' =>
      rcases p with ⟨d, b⟩
      cases d with
      | zero =>
        cases R' with
        | nil =>
          left
          simp only [encRight_0_any_nil b, ListBlank.head_cons, ListBlank.tail_cons]
          refine ⟨U_w <{{2}} encRight [(0, 0), (0, 0)], ?_,
            Or.inr (Or.inl ⟨0, [(0, 0)], by simp only [oddSum]; omega, rfl⟩)⟩
          exact rp_step (step_goR_def rfl _) <|
            rp_step (step_goR_def rfl _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_step (step_goL_cons rfl _ _) <|
            rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, encRight_00_nil])
        | cons p' R'' =>
          rcases p' with ⟨d', b'⟩
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb
          · right; left
            refine ⟨0, (d', b') :: R'', by simp only [oddSum, hb]; omega,
              by simp only [wtStack]; omega, ?_⟩
            simp only [encRight_zero_even b hb ((d', b') :: R''),
              ListBlank.head_cons, ListBlank.tail_cons]
            rw [encRight_cons_decomp d' b' R'']
            exact rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goR_any rfl _ _) (by
                simp only [pairs10, ← encRight_cons_decomp d' b' R''])
          · left
            simp only [encRight_zero_odd b hb ((d', b') :: R''),
              ListBlank.head_cons, ListBlank.tail_cons]
            refine ⟨U_w <{{2}} encRight ((0, 0) :: pushOrBump ((d', b') :: R'')), ?_,
              Or.inr (Or.inl ⟨0, pushOrBump ((d', b') :: R''),
                by simp only [oddSum, oddSum_pushOrBump, hb]; omega, rfl⟩)⟩
            exact rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, one_cons_encRight])
      | succ d1 =>
        cases d1 with
        | zero =>
          cases R' with
          | nil =>
            left
            simp only [encRight_succ 0 b [], encRight_0_any_nil b,
              ListBlank.head_cons, ListBlank.tail_cons]
            refine ⟨U_w <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight [(0, 0), (0, 0)]), ?_,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨0, [(0, 0)], by simp only [oddSum]; omega, rfl⟩))))⟩
            refine rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goR_cons rfl _ _) ?_
            simp only [zero_cons_default_local]
            exact rp_step (step_goR_def rfl _) <|
              rp_step (step_goR_def rfl _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, encRight_00_nil])
          | cons p' R'' =>
            rcases p' with ⟨d', b'⟩
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · have h3 : ((U_w {{(4 : Fin 6)}}> encRight ((1, b) :: (d', b') :: R'')) [target_tm]⊢⁺
                  ⟨some 1, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> U_w,
                    (encRight ((d', b') :: R'')).tail⟩⟩) := by
                simp only [encRight_succ 0 b ((d', b') :: R''),
                  encRight_zero_even b hb ((d', b') :: R''), ListBlank.head_cons,
                    ListBlank.tail_cons]
                rw [encRight_cons_decomp d' b' R'']
                exact rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_eq (step_goR_cons rfl _ _) (by simp only [ListBlank.tail_cons])
              cases d' with
              | succ d'' =>
                right; left
                refine ⟨1, (d'', b') :: R'', by simp only [oddSum, hb]; omega,
                  by simp only [wtStack]; omega, reachesPlus_trans h3 ?_⟩
                rw [encRight_succ d'' b' R'', ListBlank.tail_cons, encRight_cons_decomp d'' b' R'']
                exact rp_step (step_goL_cons rfl _ _) <|
                  rp_step (step_goL_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goL_cons rfl _ _) <|
                  rp_eq (step_goR_any rfl _ _) (by
                    simp only [pairs10, ← encRight_cons_decomp d'' b' R''])
              | zero =>
                left
                rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb'
                · refine
                    ⟨U_w <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, 0) :: pushOrBump R'')),
                    reachesPlus_trans h3 ?_,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, pushOrBump R'',
                      by simp only [oddSum, oddSum_pushOrBump, hb, hb']; omega, rfl⟩))))⟩
                  rw [encRight_zero_even b' hb' R'', ListBlank.tail_cons]
                  exact rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, one_cons_encRight])
                · refine
                    ⟨U_w <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, 0) :: (0, 0) :: R'')),
                    reachesPlus_trans h3 ?_,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, (0, 0) :: R'',
                      by simp only [oddSum, hb, hb']; omega, rfl⟩))))⟩
                  rw [encRight_zero_odd b' hb' R'', ListBlank.tail_cons]
                  exact rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_eq (step_goL_any rfl _ _) (by rw [encRight_00, encRight_00])
            · have h4 : ((U_w {{(4 : Fin 6)}}> encRight ((1, b) :: (d', b') :: R'')) [target_tm]⊢⁺
                  ⟨some 2, ⟨1, onesPrefix 4 U_w, (encRight ((d', b') :: R'')).tail⟩⟩) := by
                simp only [encRight_succ 0 b ((d', b') :: R''),
                  encRight_zero_odd b hb ((d', b') :: R''), ListBlank.head_cons,
                    ListBlank.tail_cons]
                rw [encRight_cons_decomp d' b' R'']
                exact rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_step (step_goR_cons rfl _ _) <|
                  rp_eq (step_goR_cons rfl _ _) (by simp only [onesPrefix, ListBlank.tail_cons])
              cases d' with
              | succ d'' =>
                right; right; left
                refine ⟨4, (d'', b') :: R'', by simp only [oddSum, hb]; omega,
                  reachesPlus_trans h4 ?_⟩
                rw [encRight_succ d'' b' R'', ListBlank.tail_cons]
                exact rp_eq (step_goR_any rfl _ _) rfl
              | zero =>
                rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb'
                · cases R'' with
                  | nil =>
                    right; right; left
                    refine ⟨4, [], by simp only [oddSum, hb]; omega, reachesPlus_trans h4 ?_⟩
                    rw [encRight_zero_even b' hb' [], ListBlank.tail_cons]
                    exact rp_eq (step_goR_cons rfl _ _)
                      (by simp only [encRight, default_head_local, default_tail_local])
                  | cons p₃ R₃ =>
                    right; right; right; left
                    refine
                      ⟨p₃ :: R₃, by simp only [oddSum, hb, hb']; omega, reachesPlus_trans h4 ?_⟩
                    rw [encRight_zero_even b' hb' (p₃ :: R₃), ListBlank.tail_cons,
                      encRight_cons_decomp p₃.1 p₃.2 R₃]
                    exact rp_step (step_goR_cons rfl _ _) <|
                      rp_step (step_goR_cons rfl _ _) <|
                      rp_step (step_goL_cons rfl _ _) <|
                      rp_eq (step_goR_any rfl _ _) (by rw [← encRight_cons_decomp p₃.1 p₃.2 R₃])
                · right; right; right; right
                  refine ⟨(0, 0) :: (0, 0) :: pushOrBump R'',
                    by simp only [oddSum, oddSum_pushOrBump, hb, hb']; omega,
                    reachesPlus_trans h4 ?_⟩
                  rw [encRight_zero_odd b' hb' R'', ListBlank.tail_cons]
                  simp only [onesPrefix]
                  exact rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goR_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_step (step_goL_cons rfl _ _) <|
                    rp_eq (step_goR_any rfl _ _) (by
                      simp only [pairs10, encRight_00, one_cons_encRight])
        | succ d₂ =>
          left
          simp only [encRight_succ (d₂ + 1) b R', encRight_succ d₂ b R',
            ListBlank.head_cons, ListBlank.tail_cons]
          rw [encRight_cons_decomp d₂ b R']
          let cfg_halt : Cfg (Fin 2) (Fin 6) :=
            ⟨some 0, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> U_w, (encRight ((d₂, b) :: R')).tail⟩⟩
          refine ⟨cfg_halt, ?_, Or.inl rfl⟩
          exact rp_step (step_goR_cons rfl _ _) <|
            rp_eq (step_goR_cons rfl _ _) rfl
  have main_excursion : ∀ (o : ℕ) (U_w : ListBlank (Fin 2)) (S : List (ℕ × ℕ)),
      oddSum S = o → ExcursionBounded U_w o (U_w {{(4 : Fin 6)}}> encRight S) := by
    intro o
    induction o using Nat.strong_induction_on with
    | h o ih_o =>
      have unwind_v_gen : ∀ (o_bound : ℕ), o_bound ≤ o →
          (∀ (o' : ℕ), o' < o_bound → ∀ (k_ones : ℕ) (U_w : ListBlank (Fin 2)) (L : List (ℕ × ℕ)),
            StopperSeq o' L →
            ExcursionBounded U_w (o' + 1) ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight L⟩⟩) →
          ∀ (r : ℕ) (Ub : ListBlank (Fin 2)) (o_cur o_target : ℕ) (c₀ : Cfg (Fin 2) (Fin 6)),
          o_cur ≤ o_bound → o_cur ≤ o_target →
          ExcursionBounded ((0 : Fin 2) >> pairs10 r ((1 : Fin 2) >> Ub)) o_cur c₀ →
          ExcursionBounded Ub o_target c₀ := by
        intro o_bound _ h_sh r
        induction r with
        | zero =>
          intro Ub o_cur o_target c₀ h_le_b h_le_t ⟨cfg₁, hrp₁, hstop₁⟩
          rcases unwind_v_one_step Ub 0 o_cur cfg₁ hstop₁ with
            h_st | h_eb | ⟨o', ho', L, hL, rfl⟩
          · exact ⟨cfg₁, hrp₁, excursionStopper_mono h_le_t h_st⟩
          · exact eb_rp hrp₁ (excursionBounded_mono h_le_t h_eb)
          · simp only [pairs10, ListBlank.head_cons, ListBlank.tail_cons] at hrp₁
            exact eb_rp hrp₁ (excursionBounded_mono (by omega) (h_sh o' (by omega) 1 Ub L hL))
        | succ r₀ ih_r =>
          intro Ub o_cur o_target c₀ h_le_b h_le_t ⟨cfg₁, hrp₁, hstop₁⟩
          rcases unwind_v_one_step Ub (r₀ + 1) o_cur cfg₁ hstop₁ with
            h_st | h_eb | ⟨o', ho', L, hL, rfl⟩
          · exact ⟨cfg₁, hrp₁, excursionStopper_mono h_le_t h_st⟩
          · exact eb_rp hrp₁ (excursionBounded_mono h_le_t h_eb)
          · let V₀ := (0 : Fin 2) >> pairs10 r₀ ((1 : Fin 2) >> Ub)
            rw [cfg_goL_zero] at hrp₁
            have h_sh := h_sh o' (by omega) 1 V₀ L hL
            dsimp only [onesPrefix, V₀] at h_sh
            have h_v₀ : ExcursionBounded V₀ o_cur c₀ :=
              eb_rp hrp₁ (excursionBounded_mono (by omega) h_sh)
            exact ih_r Ub o_cur o_target c₀ h_le_b h_le_t h_v₀
      have unwind_ub_gen : ∀ (o_bound : ℕ), o_bound ≤ o →
          (∀ (o' : ℕ), o' < o_bound → ∀ (k_ones : ℕ) (U_w : ListBlank (Fin 2)) (L : List (ℕ × ℕ)),
            StopperSeq o' L →
            ExcursionBounded U_w (o' + 1) ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight L⟩⟩) →
          ∀ (k_ones : ℕ) (U_w : ListBlank (Fin 2)) (o_cur o_target : ℕ) (c₀ : Cfg (Fin 2) (Fin 6)),
          o_cur ≤ o_bound → o_cur + 1 ≤ o_target →
          ExcursionBounded ((0 : Fin 2) >> onesPrefix k_ones U_w) o_cur c₀ →
          ExcursionBounded U_w o_target c₀ := by
        intro o_bound ho_b h_sh k_ones
        induction k_ones using Nat.strong_induction_on with
        | h k_ones ih_k =>
          intro U_w o_cur o_target c₀ h_le_b h_le_t ⟨cfg₁, hrp₁, hstop₁⟩
          rcases hstop₁ with hh | ⟨b, M', ho, rfl⟩ | ⟨b, M', ho, rfl⟩ | ⟨L, hL, rfl⟩ |
            ⟨b, M', ho, rfl⟩ | ⟨o', ho', L, hL, rfl⟩
          · exact ⟨cfg₁, hrp₁, Or.inl hh⟩
          · simp only [ListBlank.head_cons, ListBlank.tail_cons] at hrp₁
            exact eb_rp hrp₁ (drain_C0 k_ones U_w o_target b M' (by omega))
          · exact eb_rp hrp₁ (drain_Form1 k_ones U_w o_target b M' (by omega))
          · rcases hL with ⟨k, M', ho, rfl⟩ | ⟨k, d, b, M', ho, rfl⟩
            · exact eb_rp hrp₁ (drain_Form2_d1 k_ones U_w o_target k M' (by omega))
            · cases k_ones with
              | zero =>
                simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons] at hrp₁ ⊢
                refine eb_rp hrp₁
                  ⟨U_w <{{1}} encRight ((0, 0) :: List.replicate (k + 1) (0,
                    0) ++ ((d + 1, b) :: M')),
                  rp_eq (step_goL_any rfl _ _) (by simp only [List.cons_append, encRight_00]), ?_⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨o_cur, h_le_t, _, stopperSeq_cons_00 (Or.inr ⟨k, d, b, M', ho, rfl⟩), rfl⟩))))
              | succ k1 =>
                cases k1 with
                | zero =>
                  simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons] at hrp₁ ⊢
                  refine eb_rp hrp₁
                    ⟨U_w <{{3}} ((0 : Fin 2) >> encRight ((0, 0) :: List.replicate (k + 1) (0,
                      0) ++ ((d + 1, b) :: M'))),
                    ?_, Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨_, stopperSeq_mono
                        (by omega) (stopperSeq_cons_00 (Or.inr ⟨k, d, b, M', ho, rfl⟩)), rfl⟩)))⟩
                  exact rp_step (step_goL_cons rfl _ _) <|
                    rp_eq (step_goL_any rfl _ _) (by simp only [List.cons_append, encRight_00])
                | succ k2 =>
                  cases k2 with
                  | zero =>
                    simp only [onesPrefix, ListBlank.head_cons, ListBlank.tail_cons] at hrp₁ ⊢
                    refine eb_rp hrp₁
                      ⟨U_w <{{2}} encRight ((0, 0) :: (0, 0) :: List.replicate (k + 1) (0,
                        0) ++ ((d + 1, b) :: M')),
                      ?_, Or.inr (Or.inl
                        ⟨0, (0, 0) :: List.replicate (k + 1) (0, 0) ++ ((d + 1, b) :: M'),
                        by simp only [List.cons_append, oddSum, oddSum_replicate_00]; omega, rfl⟩)⟩
                    exact rp_step (step_goL_cons rfl _ _) <|
                      rp_step (step_goL_cons rfl _ _) <|
                      rp_eq (step_goL_any rfl _ _) (by simp only [List.cons_append, encRight_00])
                  | succ m' =>
                    let S := List.replicate k (0, 0) ++ ((d + 1, b) :: M')
                    have hS_ne : S ≠ [] := replicate_append_cons_ne_nil k (d + 1, b) M'
                    have h16 := bridge_Form2_d2 m' U_w S hS_ne
                    simp only [S, List.replicate_succ, List.cons_append] at hrp₁ h16
                    let o_S := oddSum (List.replicate k (0, 0) ++ ((d + 1, b) :: M'))
                    have ho_S : o_S + 1 ≤ o_cur := by
                      simp only [o_S, oddSum_replicate_00, oddSum]
                      omega
                    let Ub_m := (0 : Fin 2) >> onesPrefix m' U_w
                    have h_rec := ih_o o_S (by omega)
                      ((0 : Fin 2) >> pairs10 2 ((1 : Fin 2) >> Ub_m))
                      (List.replicate k (0, 0) ++ ((d + 1, b) :: M')) rfl
                    have h_ubm := unwind_v_gen o_bound ho_b h_sh 2 Ub_m o_S o_S c₀
                      (by omega) le_rfl (eb_rp (reachesPlus_trans hrp₁ h16) h_rec)
                    exact ih_k m' (by omega) U_w o_S o_target c₀ (by omega) (by omega) h_ubm
          · exact eb_rp hrp₁ (drain_Form3 k_ones U_w o_target b M' (by omega))
          · simp only [ListBlank.head_cons, ListBlank.tail_cons] at hrp₁
            exact eb_rp hrp₁ (excursionBounded_mono (by omega) (h_sh o' (by omega) k_ones U_w L hL))
      have unwind_pdbl_gen : ∀ (o_bound : ℕ), o_bound ≤ o →
          (∀ (o' : ℕ), o' < o_bound → ∀ (k_ones : ℕ) (U_w : ListBlank (Fin 2)) (L : List (ℕ × ℕ)),
            StopperSeq o' L →
            ExcursionBounded U_w (o' + 1) ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight L⟩⟩) →
          ∀ (k_ones : ℕ) (U_w : ListBlank (Fin 2)) (o_S o_target : ℕ) (c₀ : Cfg (Fin 2) (Fin 6)),
          o_S < o_bound → o_S + 1 ≤ o_target →
          ExcursionBounded ((0 : Fin 2) >> (0 : Fin 2) >> onesPrefix k_ones U_w) o_S c₀ →
          ExcursionBounded U_w o_target c₀ := by
        intro o_bound ho_b h_sh k_ones U_w o_S o_target c₀ ho_S_lt h_le_t ⟨cfg₁, hrp₁, hstop₁⟩
        let Ub_k := (0 : Fin 2) >> onesPrefix k_ones U_w
        rcases hstop₁ with hh | ⟨b', M'', ho', rfl⟩ | ⟨b', M'', ho', rfl⟩ |
          ⟨L_r, hL_r, rfl⟩ | ⟨b', M'', ho', rfl⟩ | ⟨o'', ho'', L_r, hL_r, rfl⟩
        · exact ⟨cfg₁, hrp₁, Or.inl hh⟩
        · have s1 : (((0 : Fin 2) >> Ub_k) <{{2}} encRight ((0, b') :: M'')) [target_tm]⊢⁺
              (Ub_k <{{1}} ((0 : Fin 2) >> encRight ((0, b') :: M''))) := by
            simp only [ListBlank.head_cons, ListBlank.tail_cons]
            exact rp_eq (step_goL_any rfl _ _) rfl
          exact eb_rp (reachesPlus_trans hrp₁ s1)
            (drain_Form1 k_ones U_w o_target b' M'' (by omega))
        · have s3 : (((0 : Fin 2) >> Ub_k) <{{1}} ((0 : Fin 2) >> encRight ((0, b') :: M'')))
              [target_tm]⊢⁺
              (Ub_k <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0, b') :: M''))) := by
            rw [cfg_goL_zero]
            exact rp_step (step_goR_cons rfl _ _) <|
              rp_step (step_goL_cons rfl _ _) <|
              rp_eq (step_goL_any rfl _ _) rfl
          exact eb_rp (reachesPlus_trans hrp₁ s3)
            (drain_Form3 k_ones U_w o_target b' M'' (by omega))
        · have s1 : (((0 : Fin 2) >> Ub_k) <{{3}} ((0 : Fin 2) >> encRight L_r)) [target_tm]⊢⁺
              ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight ((0, 0) :: L_r)⟩⟩ := by
            simp only [Ub_k, ListBlank.head_cons, ListBlank.tail_cons]
            exact rp_eq (step_goL_any rfl _ _)
              (by simp only [encRight_00, ListBlank.head_cons, ListBlank.tail_cons])
          have h_sh0 := h_sh o_S ho_S_lt k_ones U_w ((0, 0) :: L_r) (stopperSeq_cons_00 hL_r)
          exact eb_rp (reachesPlus_trans hrp₁ s1) (excursionBounded_mono (by omega) h_sh0)
        · have s1 : (((0 : Fin 2) >> Ub_k) <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> encRight ((0,
            b') :: M'')))
              [target_tm]⊢⁺
              ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight ((0, 1) :: (0, b') :: M'')⟩⟩ := by
            simp only [Ub_k, ListBlank.head_cons, ListBlank.tail_cons]
            exact rp_eq (step_goL_any rfl _ _)
              (by simp only [encRight_01, ListBlank.head_cons, ListBlank.tail_cons])
          have h_sh0 := h_sh o_S ho_S_lt k_ones U_w ((0, 1) :: (0, b') :: M'')
            (Or.inl ⟨0, (0, b') :: M'', by simp only [oddSum]; omega, rfl⟩)
          exact eb_rp (reachesPlus_trans hrp₁ s1) (excursionBounded_mono (by omega) h_sh0)
        · rw [cfg_goL_zero] at hrp₁
          have h_sh0 := h_sh o'' (by omega) 0 Ub_k L_r hL_r
          dsimp only [onesPrefix, Ub_k] at h_sh0
          have h_ubk : ExcursionBounded Ub_k o_S c₀ :=
            eb_rp hrp₁ (excursionBounded_mono (by omega) h_sh0)
          exact unwind_ub_gen o_bound ho_b h_sh k_ones U_w o_S o_target c₀ (by omega) h_le_t h_ubk
      have close_shuttle_lt : ∀ (o₁ : ℕ), o₁ < o →
          ∀ (k_ones : ℕ) (U_w : ListBlank (Fin 2)) (L : List (ℕ × ℕ)),
          StopperSeq o₁ L →
          ExcursionBounded U_w (o₁ + 1) ⟨some 1, ⟨0, onesPrefix k_ones U_w, encRight L⟩⟩ := by
        intro o₁
        induction o₁ using Nat.strong_induction_on with
        | h o₁ ih_o₁ =>
          intro ho₁_lt k_ones U_w L hL
          have h_sh_prev : ∀ (o' : ℕ), o' < o₁ →
              ∀ (k_o : ℕ) (U₀ : ListBlank (Fin 2)) (L₀ : List (ℕ × ℕ)),
              StopperSeq o' L₀ →
              ExcursionBounded U₀ (o' + 1) ⟨some 1, ⟨0, onesPrefix k_o U₀, encRight L₀⟩⟩ :=
            fun o' ho' => ih_o₁ o' ho' (by omega)
          rcases hL with ⟨k, N, hN, rfl⟩ | ⟨k, d, b, M', ho_d2, rfl⟩
          · rcases b0_shuttle_reduces k k_ones U_w o₁ N hN with
              h_eb | ⟨m', b', M'', hb', hrp⟩ | ⟨m', hrp⟩ | ⟨m', d₀, b₀, N', hb₀, hrp⟩
            · exact h_eb
            · exact eb_rp hrp (drain_C0 (m' + 2) U_w (o₁ + 1) b' M'' (by omega))
            · exact eb_rp hrp (drain_Form2_d1 m' U_w (o₁ + 1) 0 [(0, 0), (0, 0)]
                (by simp only [oddSum]; omega))
            · let Ub_m := (0 : Fin 2) >> onesPrefix m' U_w
              have h_p10 : ExcursionBounded Ub_m o₁
                  ((pairs10 1 ((1 : Fin 2) >> Ub_m)) {{(2 : Fin 6)}}> encRight ((d₀ + 2,
                    b₀) :: N')) := by
                rcases pairs10_cr_reduces N'.length N' rfl Ub_m 0 (d₀ + 1) b₀ with
                  ⟨cfg', hrp_p, hhalt⟩ | ⟨k_out, M'_out, ho_out, hrp_p⟩ |
                    ⟨r', M_rem, _, ho_rem, hrp_p⟩
                · exact ⟨cfg', hrp_p, Or.inl hhalt⟩
                · exact ⟨_, hrp_p, Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨_, Or.inl ⟨k_out, M'_out, by omega, rfl⟩, rfl⟩)))⟩
                · let o_sub := oddSum ((1, 1) :: M_rem)
                  have ho_sub : o_sub ≤ o₁ := by simp only [o_sub, oddSum]; omega
                  have h_rec := ih_o o_sub (by omega)
                    ((0 : Fin 2) >> pairs10 (r' + 1) ((1 : Fin 2) >> Ub_m)) ((1, 1) :: M_rem) rfl
                  exact unwind_v_gen o₁ (by omega) h_sh_prev (r' + 1) Ub_m o_sub o₁ _
                    ho_sub ho_sub (eb_rp hrp_p h_rec)
              exact unwind_ub_gen o₁ (by omega) h_sh_prev m' U_w o₁ (o₁ + 1) _
                le_rfl (by omega) (eb_rp hrp h_p10)
          · let S := List.replicate k (0, 0) ++ ((d + 1, b) :: M')
            have hS_ne : S ≠ [] := replicate_append_cons_ne_nil k (d + 1, b) M'
            have h5 := bridge_Shuttle_d2 (onesPrefix k_ones U_w) S hS_ne
            simp only [S, List.replicate_succ, List.cons_append] at h5 ⊢
            let o_S := oddSum (List.replicate k (0, 0) ++ ((d + 1, b) :: M'))
            have ho_S : o_S + 1 ≤ o₁ := by
              simp only [o_S, oddSum_replicate_00, oddSum]
              omega
            have h_rec := ih_o o_S (by omega)
              ((0 : Fin 2) >> (0 : Fin 2) >> onesPrefix (k_ones + 1) U_w)
              (List.replicate k (0, 0) ++ ((d + 1, b) :: M')) rfl
            exact unwind_pdbl_gen o₁ (by omega) h_sh_prev (k_ones + 1) U_w o_S (o₁ + 1) _
              (by omega) (by omega) (eb_rp h5 h_rec)
      have by_wt : ∀ (w : ℕ) (U_w : ListBlank (Fin 2)) (S : List (ℕ × ℕ)),
          oddSum S = o → wtStack S = w →
          ExcursionBounded U_w o (U_w {{(4 : Fin 6)}}> encRight S) := by
        intro w
        induction w using Nat.strong_induction_on with
        | h w ih_w =>
          intro U_w S ho_eq hw_eq
          rcases top_excursion_dispatch U_w S with
            h_eb | ⟨r, R_sub, ho_sub, hw_sub, hrp⟩ |
            ⟨k_ones, R_sub, ho_sub, hrp⟩ | ⟨R_sub, ho_sub, hrp⟩ | ⟨R_sub, ho_sub, hrp⟩
          · rwa [ho_eq] at h_eb
          · have h_rec := ih_w (wtStack R_sub) (by omega)
              ((0 : Fin 2) >> pairs10 r ((1 : Fin 2) >> U_w)) R_sub
              (by omega) rfl
            exact unwind_v_gen o le_rfl close_shuttle_lt r U_w o o _
              le_rfl le_rfl (eb_rp hrp h_rec)
          · let o_sub := oddSum R_sub
            have h_rec := ih_o o_sub (by omega)
              ((0 : Fin 2) >> onesPrefix k_ones U_w) R_sub rfl
            exact unwind_ub_gen o le_rfl close_shuttle_lt k_ones U_w o_sub o _
              (by omega) (by omega) (eb_rp hrp h_rec)
          · let o_sub := oddSum R_sub
            have h_rec := ih_o o_sub (by omega)
              ((0 : Fin 2) >> (0 : Fin 2) >> onesPrefix 4 U_w) R_sub rfl
            exact unwind_pdbl_gen o le_rfl close_shuttle_lt 4 U_w o_sub o _
              (by omega) (by omega) (eb_rp hrp h_rec)
          · let o_sub := oddSum R_sub
            have h_rec := ih_o o_sub (by omega)
              ((0 : Fin 2) >> pairs10 0 ((1 : Fin 2) >> U_w)) R_sub rfl
            exact unwind_v_gen o le_rfl close_shuttle_lt 0 U_w o_sub o _
              (by omega) (by omega) (eb_rp hrp h_rec)
      intro U_w S ho_eq
      exact by_wt (wtStack S) U_w S ho_eq rfl
  rcases main_excursion (oddSum R) W R rfl with ⟨cfg', hrp, hstop⟩
  exact ⟨cfg', hrp, excursionStopper_to_exit hstop⟩
theorem has_stack_reduction : HasStackReduction target :=
  target_eq_target_tm ▸
by
  have default_head_local : (default : ListBlank (Fin 2)).head = 0 := rfl
  have default_tail_local : (default : ListBlank (Fin 2)).tail = default := rfl
  have zero_cons_default_local : ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
    have h := ListBlank.cons_head_tail (default : ListBlank (Fin 2))
    rwa [default_head_local, default_tail_local] at h
  have encLeft_eq : ∀ S : List (ℕ × ℕ), encLeft S = encRight S := by
    intro S
    induction S with
    | nil => rfl
    | cons p S ih => simp only [encLeft, encRight, ih]
  have encRight_succ : ∀ (a b : ℕ) (S : List (ℕ × ℕ)),
      encRight ((a + 1, b) :: S) = (1 : Fin 2) >> encRight ((a, b) :: S) := by
    intro a b S
    simp only [encRight, Nat.one_mul]
    rfl
  have encLeft_succ : ∀ (a b : ℕ) (S : List (ℕ × ℕ)),
      encLeft ((a + 1, b) :: S) = (1 : Fin 2) >> encLeft ((a, b) :: S) := by
    intro a b S
    rw [encLeft_eq, encLeft_eq ((a, b) :: S)]
    exact encRight_succ a b S
  have encRight_zero_even : ∀ (b : ℕ), b % 2 = 0 → ∀ (S : List (ℕ × ℕ)),
      encRight ((0, b) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> encRight S := by
    intro b hb S
    simp only [encRight, hb]
    rfl
  have encRight_zero_odd : ∀ (b : ℕ), b % 2 = 1 → ∀ (S : List (ℕ × ℕ)),
      encRight ((0, b) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight S := by
    intro b hb S
    simp only [encRight, hb]
    rfl
  have encLeft_zero_even : ∀ (b : ℕ), b % 2 = 0 → ∀ (S : List (ℕ × ℕ)),
      encLeft ((0, b) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft S := by
    intro b hb S
    rw [encLeft_eq, encLeft_eq S]
    exact encRight_zero_even b hb S
  have encLeft_zero_odd : ∀ (b : ℕ), b % 2 = 1 → ∀ (S : List (ℕ × ℕ)),
      encLeft ((0, b) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft S := by
    intro b hb S
    rw [encLeft_eq, encLeft_eq S]
    exact encRight_zero_odd b hb S
  have encLeft_00 : ∀ (S : List (ℕ × ℕ)),
      encLeft ((0, 0) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> encLeft S :=
    encLeft_zero_even 0 rfl
  have encLeft_01 : ∀ (S : List (ℕ × ℕ)),
      encLeft ((0, 1) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft S :=
    encLeft_zero_odd 1 rfl
  have encRight_00 : ∀ (S : List (ℕ × ℕ)),
      encRight ((0, 0) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> encRight S :=
    fun _ => rfl
  have encRight_01 : ∀ (S : List (ℕ × ℕ)),
      encRight ((0, 1) :: S) = (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encRight S :=
    fun _ => rfl
  have encRight_head : ∀ (d b : ℕ) (R : List (ℕ × ℕ)), (encRight ((d, b) :: R)).head = 1 := by
    intro d b R
    simp only [encRight, Nat.one_mul]
    exact ListBlank.head_cons 1 _
  have encLeft_head : ∀ (a b : ℕ) (L : List (ℕ × ℕ)), (encLeft ((a, b) :: L)).head = 1 := by
    intro a b L
    rw [encLeft_eq]
    exact encRight_head a b L
  have encRight_cons_decomp : ∀ (d b : ℕ) (R : List (ℕ × ℕ)),
      encRight ((d, b) :: R) = (1 : Fin 2) >> (encRight ((d, b) :: R)).tail := by
    intro d b R
    have h := (ListBlank.cons_head_tail (encRight ((d, b) :: R))).symm
    rwa [encRight_head d b R] at h
  have encRight_ne_nil_decomp : ∀ {M : List (ℕ × ℕ)}, M ≠ [] →
      encRight M = (1 : Fin 2) >> (encRight M).tail := by
    intro M hM
    cases M with
    | nil => contradiction
    | cons p M' => exact encRight_cons_decomp p.1 p.2 M'
  have one_cons_encRight : ∀ (S : List (ℕ × ℕ)),
      (1 : Fin 2) >> encRight S = encRight (pushOrBump S) := by
    intro S
    cases S with
    | nil =>
      change (1 : Fin 2) >> (default : ListBlank (Fin 2)) =
        (1 : Fin 2) >> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))
      rw [zero_cons_default_local]
    | cons p S' =>
      exact (encRight_succ p.1 p.2 S').symm
  have one_cons_encLeft : ∀ (S : List (ℕ × ℕ)),
      (1 : Fin 2) >> encLeft S = encLeft (pushOrBump S) := by
    intro S
    rw [encLeft_eq, encLeft_eq (pushOrBump S)]
    exact one_cons_encRight S
  have encLeft_00_nil : encLeft [(0, 0)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
    rw [encLeft_00 [], encLeft, zero_cons_default_local]
  have encRight_0_odd_nil : ∀ (b : ℕ), b % 2 = 1 →
      encRight [(0, b)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
    intro b hb
    rw [encRight_zero_odd b hb [], encRight, zero_cons_default_local, zero_cons_default_local]
  have multiStep_trans_local : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ},
      multiStep target_tm c₁ m = some c₂ → multiStep target_tm c₂ n = some c₃ →
      multiStep target_tm c₁ (m + n) = some c₃ := by
    intro c₁ c₂ c₃ m n h₁ h₂
    simp only [multiStep] at h₁ h₂ ⊢
    rw [Nat.add_comm, Function.iterate_add_apply, h₁]
    exact h₂
  have step_goR_cons : ∀ {q q' : Fin 6} {s w a : Fin 2},
      target_tm q s = some (some q', Stmt.write w .right) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, a >> r⟩⟩ = some ⟨some q', ⟨a, w >> l, r⟩⟩ := by
    intro q q' s w a htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move, ListBlank.head_cons,
      ListBlank.tail_cons]
  have step_goR_any : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .right) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, r⟩⟩ = some ((w >> l) {{q'}}> r) := by
    intro q q' s w htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move]
  have step_goR_def : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .right) →
      ∀ (l : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, default⟩⟩ = some ⟨some q', ⟨0, w >> l, default⟩⟩ := by
    intro q q' s w htm l
    simp only [step, htm, Option.map, Tape.write, Tape.move, default_head_local, default_tail_local]
  have step_goL_cons : ∀ {q q' : Fin 6} {s w a : Fin 2},
      target_tm q s = some (some q', Stmt.write w .left) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, a >> l, r⟩⟩ = some ⟨some q', ⟨a, l, w >> r⟩⟩ := by
    intro q q' s w a htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move, ListBlank.head_cons,
      ListBlank.tail_cons]
  have step_goL_any : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .left) →
      ∀ (l r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, l, r⟩⟩ = some (l <{{q'}} (w >> r)) := by
    intro q q' s w htm l r
    simp only [step, htm, Option.map, Tape.write, Tape.move]
  have step_goL_def : ∀ {q q' : Fin 6} {s w : Fin 2},
      target_tm q s = some (some q', Stmt.write w .left) →
      ∀ (r : ListBlank (Fin 2)),
      step target_tm ⟨some q, ⟨s, default, r⟩⟩ = some ⟨some q', ⟨0, default, w >> r⟩⟩ := by
    intro q q' s w htm r
    simp only [step, htm, Option.map, Tape.write, Tape.move, default_head_local, default_tail_local]
  have chain : ∀ {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → ClosesCfg c₂ → ClosesCfg c₁ := by
    intro c₁ c₂ h₁ ⟨c₃, ⟨k, hk, h₂⟩, hmem⟩
    exact ⟨c₃, ⟨1 + k, by omega, multiStep_trans_local h₁ h₂⟩, hmem⟩
  have finish_sys : ∀ (m : StackMode) (L₀ R₀ : List (ℕ × ℕ)) {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → c₂ = evalStackCfg m L₀ R₀ → ClosesCfg c₁ := by
    intro m L₀ R₀ c₁ c₂ h₁ heq
    rw [heq] at h₁
    exact ⟨evalStackCfg m L₀ R₀, ⟨1, Nat.zero_lt_one, h₁⟩, Or.inl ⟨m, L₀, R₀, rfl⟩⟩
  have finish_halt : ∀ {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → (step target_tm c₂).isNone → ClosesCfg c₁ := by
    intro c₁ c₂ h₁ hh
    exact ⟨c₂, ⟨1, Nat.zero_lt_one, h₁⟩, Or.inr hh⟩
  have eq_eval_L_cons : ∀ {q : Fin 6} {a : Fin 2} {l l₂ r : ListBlank (Fin 2)},
      a >> l = l₂ → (⟨some q, ⟨a, l, r⟩⟩ : Cfg (Fin 2) (Fin 6)) = (l₂ <{{q}} r) := by
    intro q a l l₂ r h
    rw [← h]
    simp only [ListBlank.head_cons, ListBlank.tail_cons]
  have h_not_surj_R :
      ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ R : List (ℕ × ℕ), encRight R ≠ t := by
    let bad : ListBlank (Fin 2) :=
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        (default : ListBlank (Fin 2))
    refine ⟨bad, ListBlank.head_cons 1 _, ?_⟩
    intro R h
    cases R with
    | nil =>
      have h0 := congrArg ListBlank.head h
      simp only [encRight, bad, ListBlank.head_cons, default_head_local] at h0
      exact absurd h0 (by decide)
    | cons p R' =>
      rcases p with ⟨d, b⟩
      cases d with
      | succ d' =>
        rw [encRight_succ d' b R', encRight_cons_decomp d' b R'] at h
        have h1 := congrArg (fun x => x.tail.head) h
        simp only [bad, ListBlank.tail_cons, ListBlank.head_cons] at h1
        exact absurd h1 (by decide)
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · rw [encRight_zero_even b hb R'] at h
          cases R' with
          | nil =>
            have h4 := congrArg (fun x => x.tail.tail.tail.tail.head) h
            simp only [encRight, bad, ListBlank.tail_cons, ListBlank.head_cons,
              default_tail_local, default_head_local] at h4
            exact absurd h4 (by decide)
          | cons q R'' =>
            rw [encRight_cons_decomp q.1 q.2 R''] at h
            have h2 := congrArg (fun x => x.tail.tail.head) h
            simp only [bad, ListBlank.tail_cons, ListBlank.head_cons] at h2
            exact absurd h2 (by decide)
        · rw [encRight_zero_odd b hb R'] at h
          cases R' with
          | nil =>
            have h4 := congrArg (fun x => x.tail.tail.tail.tail.head) h
            simp only [encRight, bad, ListBlank.tail_cons, ListBlank.head_cons,
              default_tail_local, default_head_local] at h4
            exact absurd h4 (by decide)
          | cons q R'' =>
            rw [encRight_cons_decomp q.1 q.2 R''] at h
            have h3 := congrArg (fun x => x.tail.tail.tail.head) h
            simp only [bad, ListBlank.tail_cons, ListBlank.head_cons] at h3
            exact absurd h3 (by decide)
  have h_not_surj_L :
      ∃ t : ListBlank (Fin 2), t.head = 1 ∧ ∀ L : List (ℕ × ℕ), encLeft L ≠ t := by
    rcases h_not_surj_R with ⟨t, ht_head, ht_ne⟩
    exact ⟨t, ht_head, fun L h => ht_ne L (by rwa [← encLeft_eq L])⟩
  have h_close_B0 : ∀ L R, ClosesCfg (evalStackCfg .B0 L R) := by
    intro L R
    refine finish_sys .CR (pushOrBump L) R (step_goR_any rfl _ _) ?_
    simp only [evalStackCfg, applyView, ListBlank.append, one_cons_encLeft]
  have h_close_D0 : ∀ L R, ClosesCfg (evalStackCfg .D0 L R) := by
    intro L R
    refine finish_sys .BL L (pushOrBump R) (step_goL_any rfl _ _) ?_
    simp only [evalStackCfg, applyView, ListBlank.append, one_cons_encRight]
  have h_close_C0 : ∀ L R, ClosesCfg (evalStackCfg .C0 L R) := by
    intro L R
    cases L with
    | nil =>
      cases R with
      | nil =>
        refine finish_sys .B0 [] [] (step_goL_def rfl _) ?_
        simp only [evalStackCfg, applyView, ListBlank.append, encLeft, encRight,
          zero_cons_default_local]
      | cons pr R' =>
        exact chain (step_goL_def rfl _) <|
          finish_sys .C0 [(0, 0)] (pr :: R') (step_goR_cons rfl _ _) (by
            simp only [evalStackCfg, applyView, ListBlank.append, encLeft_00_nil])
    | cons pl L' =>
      rcases pl with ⟨a, b⟩
      cases R with
      | nil =>
        refine finish_sys .BL ((a, b) :: L') [] (step_goL_any rfl _ _) ?_
        simp only [evalStackCfg, applyView, ListBlank.append, encRight, zero_cons_default_local]
      | cons pr R' =>
        cases a with
        | zero =>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb
          · simp only [evalStackCfg, applyView, ListBlank.append, encLeft_zero_even b hb L']
            exact chain (step_goL_cons rfl _ _) <|
              chain (step_goL_cons rfl _ _) <|
              finish_sys .BL L' ((0, 1) :: pr :: R') (step_goL_any rfl _ _) rfl
          · simp only [evalStackCfg, applyView, ListBlank.append, encLeft_zero_odd b hb L']
            exact chain (step_goL_cons rfl _ _) <|
              chain (step_goL_cons rfl _ _) <|
              finish_sys .B0 L' ((0, 1) :: pr :: R') (step_goL_cons rfl _ _) rfl
        | succ a1 =>
          cases a1 with
          | zero =>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · simp only [evalStackCfg, applyView, ListBlank.append,
                encLeft_succ 0 b L', encLeft_zero_even b hb L']
              exact chain (step_goL_cons rfl _ _) <|
                chain (step_goL_cons rfl _ _) <|
                finish_sys .C0 L' ((0, 1) :: pr :: R') (step_goL_cons rfl _ _) rfl
            · simp only [evalStackCfg, applyView, ListBlank.append,
                encLeft_succ 0 b L', encLeft_zero_odd b hb L']
              exact chain (step_goL_cons rfl _ _) <|
                chain (step_goL_cons rfl _ _) <|
                chain (step_goL_cons rfl _ _) <|
                chain (step_goL_cons rfl _ _) <|
                finish_sys .C0 (pushOrBump L') ((0, 1) :: pr :: R') (step_goR_cons rfl _ _) (by
                  simp only [evalStackCfg, applyView, ListBlank.append, one_cons_encLeft,
                    encRight_01])
          | succ a' =>
            simp only [evalStackCfg, applyView, ListBlank.append,
              encLeft_succ (a' + 1) b L', encLeft_succ a' b L']
            exact chain (step_goL_cons rfl _ _) <|
              chain (step_goL_cons rfl _ _) <|
              finish_sys .CL ((a', b) :: L') ((0, 1) :: pr :: R') (step_goL_any rfl _ _) rfl
  have h_close_BL : ∀ L R, ClosesCfg (evalStackCfg .BL L R) := by
    intro L R
    cases L with
    | nil =>
      simp only [evalStackCfg, applyView, ListBlank.append, encLeft, default_head_local,
        default_tail_local]
      refine finish_sys .CR [(0, 0)] R (step_goR_any rfl _ _) ?_
      simp only [evalStackCfg, applyView, ListBlank.append, encLeft_00_nil]
    | cons pl L' =>
      rcases pl with ⟨a, b⟩
      cases a with
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · simp only [evalStackCfg, applyView, ListBlank.append, encLeft_zero_even b hb L',
            ListBlank.head_cons, ListBlank.tail_cons]
          cases R with
          | nil =>
            refine finish_sys .D0 L' [] (step_goL_cons rfl _ _) ?_
            simp only [evalStackCfg, applyView, ListBlank.append, encRight, zero_cons_default_local]
          | cons pr R' =>
            exact chain (step_goL_cons rfl _ _)
              (left_zero_sweep_closes L' (pr :: R') (List.cons_ne_nil _ _))
        · simp only [evalStackCfg, applyView, ListBlank.append, encLeft_zero_odd b hb L',
            ListBlank.head_cons, ListBlank.tail_cons]
          exact chain (step_goL_cons rfl _ _) <|
            finish_sys .B0 L' ((0, 0) :: R) (step_goL_cons rfl _ _) rfl
      | succ a1 =>
        cases a1 with
        | zero =>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb
          · simp only [evalStackCfg, applyView, ListBlank.append,
              encLeft_succ 0 b L', encLeft_zero_even b hb L',
              ListBlank.head_cons, ListBlank.tail_cons]
            exact chain (step_goL_cons rfl _ _) <|
              finish_sys .C0 L' ((0, 0) :: R) (step_goL_cons rfl _ _) rfl
          · simp only [evalStackCfg, applyView, ListBlank.append,
              encLeft_succ 0 b L', encLeft_zero_odd b hb L',
              ListBlank.head_cons, ListBlank.tail_cons]
            exact chain (step_goL_cons rfl _ _) <|
              chain (step_goL_cons rfl _ _) <|
              chain (step_goL_cons rfl _ _) <|
              finish_sys .C0 (pushOrBump L') ((0, 0) :: R) (step_goR_cons rfl _ _) (by
                simp only [evalStackCfg, applyView, ListBlank.append, one_cons_encLeft,
                  encRight_00])
        | succ a' =>
          simp only [evalStackCfg, applyView, ListBlank.append,
            encLeft_succ (a' + 1) b L', encLeft_succ a' b L',
            ListBlank.head_cons, ListBlank.tail_cons]
          exact chain (step_goL_cons rfl _ _) <|
            finish_sys .CL ((a', b) :: L') ((0, 0) :: R) (step_goL_any rfl _ _) rfl
  have h_close_CR : ∀ L R, ClosesCfg (evalStackCfg .CR L R) := by
    intro L R
    cases R with
    | nil =>
      cases L with
      | nil =>
        simp only [evalStackCfg, applyView, ListBlank.append, encLeft, encRight,
          default_head_local, default_tail_local]
        exact finish_sys .B0 [] [] (step_goL_def rfl _) (by
          simp only [evalStackCfg, applyView, ListBlank.append, encLeft, encRight,
            zero_cons_default_local])
      | cons pl L' =>
        simp only [evalStackCfg, applyView, ListBlank.append, encRight,
          default_head_local, default_tail_local]
        exact finish_sys .BL (pl :: L') [] (step_goL_any rfl _ _) (by
          simp only [evalStackCfg, applyView, ListBlank.append, encRight, zero_cons_default_local])
    | cons pr R' =>
      rcases pr with ⟨d, b⟩
      cases d with
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · simp only [evalStackCfg, applyView, ListBlank.append, encRight_zero_even b hb R',
            ListBlank.head_cons, ListBlank.tail_cons]
          cases R' with
          | nil =>
            exact chain (step_goR_cons rfl _ _) <|
              finish_sys .D0 ((0, 0) :: L) [] (step_goR_def rfl _) (by
                simp only [evalStackCfg, applyView, ListBlank.append, encLeft_00, encRight])
          | cons pr2 R'' =>
            rw [encRight_cons_decomp pr2.1 pr2.2 R'']
            exact chain (step_goR_cons rfl _ _) <|
              chain (step_goR_cons rfl _ _) <|
              finish_sys .CL ((0, 0) :: L) (pr2 :: R'') (step_goL_any rfl _ _) (by
                simp only [evalStackCfg, applyView, ListBlank.append,
                  ← encRight_cons_decomp pr2.1 pr2.2 R'', encLeft_00])
        · simp only [evalStackCfg, applyView, ListBlank.append, encRight_zero_odd b hb R',
            ListBlank.head_cons, ListBlank.tail_cons]
          exact chain (step_goR_cons rfl _ _) <|
            finish_sys .D0 ((0, 0) :: L) R' (step_goR_cons rfl _ _) (by
              simp only [evalStackCfg, applyView, ListBlank.append, encLeft_00])
      | succ d1 =>
        cases d1 with
        | zero =>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb
          · simp only [evalStackCfg, applyView, ListBlank.append,
              encRight_succ 0 b R', encRight_zero_even b hb R',
              ListBlank.head_cons, ListBlank.tail_cons]
            cases R' with
            | nil =>
              exact chain (step_goR_cons rfl _ _) <|
                chain (step_goR_cons rfl _ _) <|
                finish_sys .D0 ((1, 0) :: L) [] (step_goR_def rfl _) (by
                  simp only [evalStackCfg, applyView, ListBlank.append,
                    encLeft_succ 0 0 L, encLeft_00, encRight])
            | cons pr2 R'' =>
              rw [encRight_cons_decomp pr2.1 pr2.2 R'']
              exact chain (step_goR_cons rfl _ _) <|
                chain (step_goR_cons rfl _ _) <|
                chain (step_goR_cons rfl _ _) <|
                finish_sys .CL ((1, 0) :: L) (pr2 :: R'') (step_goL_any rfl _ _) (by
                  simp only [evalStackCfg, applyView, ListBlank.append,
                    ← encRight_cons_decomp pr2.1 pr2.2 R'',
                    encLeft_succ 0 0 L, encLeft_00])
          · simp only [evalStackCfg, applyView, ListBlank.append,
              encRight_succ 0 b R', encRight_zero_odd b hb R',
              ListBlank.head_cons, ListBlank.tail_cons]
            exact chain (step_goR_cons rfl _ _) <|
              chain (step_goR_cons rfl _ _) <|
              finish_sys .D0 ((1, 0) :: L) R' (step_goR_cons rfl _ _) (by
                simp only [evalStackCfg, applyView, ListBlank.append,
                  encLeft_succ 0 0 L, encLeft_00])
        | succ d2 =>
          cases d2 with
          | zero =>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · simp only [evalStackCfg, applyView, ListBlank.append,
                encRight_succ 1 b R', encRight_succ 0 b R', encRight_zero_even b hb R',
                ListBlank.head_cons, ListBlank.tail_cons]
              cases R' with
              | nil =>
                exact chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  finish_sys .B0 ((2, 0) :: L) [] (step_goR_def rfl _) (by
                    simp only [evalStackCfg, applyView, ListBlank.append,
                      encLeft_succ 1 0 L, encLeft_succ 0 0 L, encLeft_00, encRight])
              | cons pr2 R'' =>
                rcases pr2 with ⟨d', b'⟩
                cases d' with
                | succ d'' =>
                  rw [encRight_succ d'' b' R'']
                  exact chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    finish_sys .BL ((3, 0) :: L) ((d'', b') :: R'') (step_goR_cons rfl _ _) (by
                      simp only [evalStackCfg, applyView, ListBlank.append]
                      exact eq_eval_L_cons (by
                        rw [encLeft_succ 2 0 L, encLeft_succ 1 0 L, encLeft_succ 0 0 L,
                          encLeft_00]))
                | zero =>
                  rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb'
                  · rw [encRight_zero_even b' hb' R'']
                    exact chain (step_goR_cons rfl _ _) <|
                      chain (step_goR_cons rfl _ _) <|
                      chain (step_goR_cons rfl _ _) <|
                      chain (step_goR_cons rfl _ _) <|
                      chain (step_goL_cons rfl _ _) <|
                      finish_sys .CL ((1, 0) :: L) ((0, 1) :: R'') (step_goL_any rfl _ _) (by
                        simp only [evalStackCfg, applyView, ListBlank.append,
                          encLeft_succ 0 0 L, encLeft_00, encRight_01])
                  · cases R'' with
                    | nil =>
                      rw [encRight_0_odd_nil b' hb']
                      exact chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        finish_sys .BL ((3, 0) :: L) [] (step_goR_cons rfl _ _) (by
                          simp only [evalStackCfg, applyView, ListBlank.append, encRight]
                          exact eq_eval_L_cons (by
                            rw [encLeft_succ 2 0 L, encLeft_succ 1 0 L, encLeft_succ 0 0 L,
                              encLeft_00]))
                    | cons pr3 R''' =>
                      rw [encRight_zero_odd b' hb' (pr3 :: R''')]
                      exact chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goL_cons rfl _ _) <|
                        chain (step_goL_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        finish_sys .BL ((1, 0) :: (0, 0) :: L) ((0, 0) :: pr3 :: R''')
                          (step_goL_any rfl _ _) (by
                            simp only [evalStackCfg, applyView, ListBlank.append,
                              encLeft_succ 0 0 ((0, 0) :: L), encLeft_00, encRight_00])
            · simp only [evalStackCfg, applyView, ListBlank.append,
                encRight_succ 1 b R', encRight_succ 0 b R', encRight_zero_odd b hb R',
                ListBlank.head_cons, ListBlank.tail_cons]
              exact chain (step_goR_cons rfl _ _) <|
                chain (step_goR_cons rfl _ _) <|
                chain (step_goR_cons rfl _ _) <|
                finish_sys .B0 ((2, 0) :: L) R' (step_goR_cons rfl _ _) (by
                  simp only [evalStackCfg, applyView, ListBlank.append,
                    encLeft_succ 1 0 L, encLeft_succ 0 0 L, encLeft_00])
          | succ d3 =>
            simp only [evalStackCfg, applyView, ListBlank.append,
              encRight_succ (d3 + 2) b R', encRight_succ (d3 + 1) b R',
              encRight_succ d3 b R', ListBlank.head_cons, ListBlank.tail_cons]
            rw [encRight_cons_decomp d3 b R']
            exact chain (step_goR_cons rfl _ _) <|
              chain (step_goR_cons rfl _ _) <|
              finish_halt (step_goR_cons rfl _ _) rfl
  have h_close_CL : ∀ L R, ClosesCfg (evalStackCfg .CL L R) := by
    intro L R
    cases L with
    | nil =>
      exact h_close_C0 [] R
    | cons pl L' =>
      rcases pl with ⟨a, c⟩
      cases a with
      | succ a' =>
        cases R with
        | nil =>
          simp only [evalStackCfg, applyView, ListBlank.append, encLeft_succ a' c L',
            encRight, ListBlank.head_cons, ListBlank.tail_cons]
          exact chain (step_goR_def rfl _) <|
            finish_sys .D0 ((0, 0) :: (a', c) :: L') [] (step_goR_def rfl _) (by
              simp only [evalStackCfg, applyView, ListBlank.append, encLeft_00, encRight])
        | cons pr R' =>
          rcases pr with ⟨d₀, b₀⟩
          have heq : evalStackCfg .CL ((a' + 1, c) :: L') ((d₀, b₀) :: R') =
              evalStackCfg .CR ((a', c) :: L') ((d₀ + 1, b₀) :: R') := by
            simp only [evalStackCfg, applyView, ListBlank.append,
              encLeft_succ a' c L', encRight_succ d₀ b₀ R',
              ListBlank.head_cons, ListBlank.tail_cons]
          rw [heq]
          exact h_close_CR ((a', c) :: L') ((d₀ + 1, b₀) :: R')
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc
        · simp only [evalStackCfg, applyView, ListBlank.append, encLeft_zero_even c hc L',
            ListBlank.head_cons, ListBlank.tail_cons]
          cases R with
          | nil =>
            exact chain (step_goR_def rfl _) <|
              finish_sys .D0 ((0, 1) :: L') [] (step_goR_def rfl _) (by
                simp only [evalStackCfg, applyView, ListBlank.append, encLeft_01, encRight])
          | cons pr R' =>
            rcases pr with ⟨d₀, b₀⟩
            cases d₀ with
            | zero =>
              rcases Nat.mod_two_eq_zero_or_one b₀ with hb₀ | hb₀
              · rw [encRight_zero_even b₀ hb₀ R']
                cases R' with
                | nil =>
                  exact chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    finish_sys .D0 ((1, 1) :: L') [] (step_goR_def rfl _) (by
                      simp only [evalStackCfg, applyView, ListBlank.append,
                        encLeft_succ 0 1 L', encLeft_01, encRight])
                | cons pr2 R'' =>
                  rw [encRight_cons_decomp pr2.1 pr2.2 R'']
                  exact chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    finish_sys .CL ((1, 1) :: L') (pr2 :: R'') (step_goL_any rfl _ _) (by
                      simp only [evalStackCfg, applyView, ListBlank.append,
                        ← encRight_cons_decomp pr2.1 pr2.2 R'',
                        encLeft_succ 0 1 L', encLeft_01])
              · rw [encRight_zero_odd b₀ hb₀ R']
                exact chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  finish_sys .D0 ((1, 1) :: L') R' (step_goR_cons rfl _ _) (by
                    simp only [evalStackCfg, applyView, ListBlank.append,
                      encLeft_succ 0 1 L', encLeft_01])
            | succ d1 =>
              cases d1 with
              | zero =>
                rcases Nat.mod_two_eq_zero_or_one b₀ with hb₀ | hb₀
                · rw [encRight_succ 0 b₀ R', encRight_zero_even b₀ hb₀ R']
                  cases R' with
                  | nil =>
                    exact chain (step_goR_cons rfl _ _) <|
                      chain (step_goR_cons rfl _ _) <|
                      chain (step_goR_cons rfl _ _) <|
                      finish_sys .B0 ((2, 1) :: L') [] (step_goR_def rfl _) (by
                        simp only [evalStackCfg, applyView, ListBlank.append,
                          encLeft_succ 1 1 L', encLeft_succ 0 1 L', encLeft_01, encRight])
                  | cons pr2 R'' =>
                    rcases pr2 with ⟨d', b'⟩
                    cases d' with
                    | succ d'' =>
                      rw [encRight_succ d'' b' R'']
                      exact chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        chain (step_goR_cons rfl _ _) <|
                        finish_sys .BL ((3, 1) :: L') ((d'', b') :: R'') (step_goR_cons rfl _ _) (by
                          simp only [evalStackCfg, applyView, ListBlank.append]
                          exact eq_eval_L_cons (by
                            rw [encLeft_succ 2 1 L', encLeft_succ 1 1 L',
                              encLeft_succ 0 1 L', encLeft_01]))
                    | zero =>
                      rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb'
                      · rw [encRight_zero_even b' hb' R'']
                        exact chain (step_goR_cons rfl _ _) <|
                          chain (step_goR_cons rfl _ _) <|
                          chain (step_goR_cons rfl _ _) <|
                          chain (step_goR_cons rfl _ _) <|
                          chain (step_goL_cons rfl _ _) <|
                          finish_sys .CL ((1, 1) :: L') ((0, 1) :: R'') (step_goL_any rfl _ _) (by
                            simp only [evalStackCfg, applyView, ListBlank.append,
                              encLeft_succ 0 1 L', encLeft_01, encRight_01])
                      · cases R'' with
                        | nil =>
                          rw [encRight_0_odd_nil b' hb']
                          exact chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            finish_sys .BL ((3, 1) :: L') [] (step_goR_cons rfl _ _) (by
                              simp only [evalStackCfg, applyView, ListBlank.append, encRight]
                              exact eq_eval_L_cons (by
                                rw [encLeft_succ 2 1 L', encLeft_succ 1 1 L',
                                  encLeft_succ 0 1 L', encLeft_01]))
                        | cons pr3 R''' =>
                          rw [encRight_zero_odd b' hb' (pr3 :: R''')]
                          exact chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            chain (step_goL_cons rfl _ _) <|
                            chain (step_goL_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            chain (step_goR_cons rfl _ _) <|
                            finish_sys .BL ((1, 0) :: (0, 1) :: L') ((0, 0) :: pr3 :: R''')
                              (step_goL_any rfl _ _) (by
                                simp only [evalStackCfg, applyView, ListBlank.append,
                                  encLeft_succ 0 0 ((0, 1) :: L'), encLeft_00, encLeft_01,
                                  encRight_00])
                · rw [encRight_succ 0 b₀ R', encRight_zero_odd b₀ hb₀ R']
                  exact chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    chain (step_goR_cons rfl _ _) <|
                    finish_sys .B0 ((2, 1) :: L') R' (step_goR_cons rfl _ _) (by
                      simp only [evalStackCfg, applyView, ListBlank.append,
                        encLeft_succ 1 1 L', encLeft_succ 0 1 L', encLeft_01])
              | succ d2 =>
                rw [encRight_succ (d2 + 1) b₀ R', encRight_succ d2 b₀ R',
                  encRight_cons_decomp d2 b₀ R']
                exact chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  finish_halt (step_goR_cons rfl _ _) rfl
        · let W : ListBlank (Fin 2) := (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encLeft L'
          have hs1 : step target_tm (evalStackCfg .CL ((0, c) :: L') R) =
              some (W {{(4 : Fin 6)}}> encRight R) := by
            simp only [evalStackCfg, applyView, ListBlank.append, encLeft_zero_odd c hc L',
              ListBlank.head_cons, ListBlank.tail_cons, W]
            exact step_goR_any rfl _ _
          rcases right_excursion_returns W R with ⟨cfg₁, ⟨n₁, hn₁, hstep₁⟩, hexit⟩
          have hreach₁ : multiStep target_tm (evalStackCfg .CL ((0, c) :: L') R) (1 + n₁) =
              some cfg₁ := multiStep_trans_local hs1 hstep₁
          rcases hexit with hhalt | ⟨M, hM, hforms⟩
          · exact ⟨cfg₁, ⟨1 + n₁, by omega, hreach₁⟩, Or.inr hhalt⟩
          · have h_after : ClosesCfg cfg₁ := by
              rcases hforms with rfl | rfl | rfl | rfl | rfl
              · simp only [W, ListBlank.head_cons, ListBlank.tail_cons]
                exact chain (step_goL_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  chain (step_goL_cons rfl _ _) <|
                  chain (step_goL_cons rfl _ _) <|
                  finish_sys .BL L' ((0, 1) :: M) (step_goL_any rfl _ _) rfl
              · simp only [W, ListBlank.head_cons, ListBlank.tail_cons]
                exact finish_sys .C0 ((0, 1) :: L') M (step_goR_cons rfl _ _) (by
                  simp only [evalStackCfg, applyView, ListBlank.append, encLeft_01])
              · simp only [W, ListBlank.head_cons, ListBlank.tail_cons]
                rw [encRight_ne_nil_decomp hM]
                exact chain (step_goL_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  finish_sys .CL ((0, 0) :: (0, 0) :: L') M (step_goL_any rfl _ _) (by
                    simp only [evalStackCfg, applyView, ListBlank.append,
                      ← encRight_ne_nil_decomp hM, encLeft_00])
              · simp only [W, ListBlank.head_cons, ListBlank.tail_cons]
                exact chain (step_goL_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  chain (step_goR_cons rfl _ _) <|
                  finish_sys .D0 ((0, 0) :: (0, 0) :: L') M (step_goR_cons rfl _ _) (by
                    simp only [evalStackCfg, applyView, ListBlank.append, encLeft_00])
              · simp only [W, ListBlank.head_cons, ListBlank.tail_cons]
                exact finish_sys .CR ((0, 1) :: L') M (step_goR_any rfl _ _) (by
                  simp only [evalStackCfg, applyView, ListBlank.append, encLeft_01])
            rcases h_after with ⟨cfg₂, ⟨n₂, hn₂, hstep₂⟩, hmem₂⟩
            exact ⟨cfg₂, ⟨(1 + n₁) + n₂, by omega, multiStep_trans_local hreach₁ hstep₂⟩, hmem₂⟩
  have ms1 : ∀ {c₁ c₂ : Cfg (Fin 2) (Fin 6)},
      step target_tm c₁ = some c₂ → multiStep target_tm c₁ 1 = some c₂ := id
  have ms_step : ∀ {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ},
      step target_tm c₁ = some c₂ → multiStep target_tm c₂ n = some c₃ →
      multiStep target_tm c₁ (1 + n) = some c₃ := fun h₁ h₂ => multiStep_trans_local (ms1 h₁) h₂
  refine ⟨StackMode, 1, 0, encLeft, encRight, evalStackCfg, IsInStackSystem,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, encLeft_head, encRight_head, h_not_surj_L, h_not_surj_R,
    ⟨1, 1, 1, 2, 1, 1, 1, 2, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide,
      fun a b L => rfl, fun d b R => rfl⟩,
    ⟨[.B0, .C0, .D0, .BL, .CL, .CR], by decide, fun m => by cases m <;> simp⟩,
    ?_,
    fun _ => Iff.rfl,
    fun m L R => ⟨m, L, R, rfl⟩,
    ?_,
    ?_,
    ?_⟩
  · intro m
    cases m
    · exact ⟨1, .id [], .id [], by decide, by decide, Or.inl fun _ _ => rfl⟩
    · exact ⟨2, .id [], .id [], by decide, by decide, Or.inl fun _ _ => rfl⟩
    · exact ⟨3, .id [], .id [], by decide, by decide, Or.inl fun _ _ => rfl⟩
    · exact ⟨1, .id [], .id [], by decide, by decide, Or.inr (Or.inl fun _ _ => rfl)⟩
    · exact ⟨2, .id [], .id [], by decide, by decide, Or.inr (Or.inl fun _ _ => rfl)⟩
    · exact ⟨2, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ => rfl)⟩
  · refine ⟨.BL, [(0, 0), (0, 0)], [(1, 0)], ⟨14, by decide, ?_⟩, by decide,
      ⟨(1, 0), by simp, by decide⟩⟩
    let d0 : ListBlank (Fin 2) := default
    have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ⟨some 0, ⟨0, d0, d0⟩⟩ := rfl
    have h_tgt : evalStackCfg .BL [(0, 0), (0, 0)] [(1, 0)] =
        ⟨some 1, ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> d0, (1 : Fin 2) >> (1 : Fin 2) >> d0⟩⟩ := by
      rw [evalStackCfg, applyView, applyView, ListBlank.append, ListBlank.append,
        encLeft_00, encLeft_00_nil, encRight_succ 0 0 [], encRight_00 [], encRight,
        zero_cons_default_local, ListBlank.head_cons, ListBlank.tail_cons]
    rw [h_init, h_tgt]
    have s1 := @step_goR_def 0 1 0 1 rfl d0
    have s2 := @step_goR_def 1 2 0 1 rfl ((1 : Fin 2) >> d0)
    have s3 : step target_tm ⟨some 2, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> d0, d0⟩⟩ =
        some ⟨some 1, ⟨1, (1 : Fin 2) >> d0, d0⟩⟩ := by
      have h := @step_goL_cons 2 1 0 0 1 rfl ((1 : Fin 2) >> d0) d0
      simpa only [d0, zero_cons_default_local] using h
    have s4 : step target_tm ⟨some 1, ⟨1, (1 : Fin 2) >> d0, d0⟩⟩ =
        some ⟨some 3, ⟨1, d0, d0⟩⟩ := by
      have h := @step_goL_cons 1 3 1 0 1 rfl d0 d0
      simpa only [d0, zero_cons_default_local] using h
    have s5 := @step_goL_def 3 2 1 1 rfl d0
    have s6 := @step_goL_def 2 1 0 0 rfl ((1 : Fin 2) >> d0)
    have s7 := @step_goR_cons 1 2 0 1 0 rfl d0 ((1 : Fin 2) >> d0)
    have s8 := @step_goL_cons 2 1 0 0 1 rfl d0 ((1 : Fin 2) >> d0)
    have s9 := @step_goL_def 1 3 1 0 rfl ((0 : Fin 2) >> (1 : Fin 2) >> d0)
    have s10 := @step_goL_def 3 1 0 1 rfl ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> d0)
    have s11 := @step_goR_cons 1 2 0 1 1 rfl d0 ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> d0)
    have s12 := @step_goR_cons 2 4 1 0 0 rfl ((1 : Fin 2) >> d0) ((0 : Fin 2) >> (1 : Fin 2) >> d0)
    have s13 := @step_goR_cons 4 3 0 1 0 rfl ((0 : Fin 2) >> (1 : Fin 2) >> d0) ((1 : Fin 2) >> d0)
    have s14 := @step_goL_cons 3 1 0 1 1 rfl ((0 : Fin 2) >> (1 : Fin 2) >> d0) ((1 : Fin 2) >> d0)
    exact ms_step s1 (ms_step s2 (ms_step s3 (ms_step s4 (ms_step s5 (ms_step s6 (ms_step s7
      (ms_step s8 (ms_step s9 (ms_step s10 (ms_step s11 (ms_step s12 (ms_step s13 (ms1
        s14)))))))))))))
  · refine Or.inl ⟨.BL, .B0, (0, 1), id, ((0, 0) :: ·), fun s => Nat.le_succ s.length, ?_⟩
    intro z L R
    refine ⟨2, by decide, ?_⟩
    simp only [evalStackCfg, applyView, ListBlank.append, id_eq,
      encLeft_01, encRight_00, ListBlank.head_cons, ListBlank.tail_cons]
    have t1 := @step_goL_cons 1 3 1 0 0 rfl ((0 : Fin 2) >> encLeft (z :: L)) (encRight R)
    have t2 := @step_goL_cons 3 1 0 1 0 rfl (encLeft (z :: L)) ((0 : Fin 2) >> encRight R)
    exact ms_step t1 (ms1 t2)
  · rintro cfg ⟨m, L, R, rfl⟩
    cases m
    · exact h_close_B0 L R
    · exact h_close_C0 L R
    · exact h_close_D0 L R
    · exact h_close_BL L R
    · exact h_close_CL L R
    · exact h_close_CR L R

end BusyBeaver.M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA
