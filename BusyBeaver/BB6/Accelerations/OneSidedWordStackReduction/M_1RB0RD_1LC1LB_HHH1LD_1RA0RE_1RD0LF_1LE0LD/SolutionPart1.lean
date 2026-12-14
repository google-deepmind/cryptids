/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.SolutionPart0

/-!
# Shard 1 (`SolutionPart1`) — Right-Facing Sweeps (`mDR0`, `mDR1`, `mER`) & Raw-Step Primitives
for `797:#794 / 608:#605` (`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`).

Owned by `w4-m794-sweep-a`. Complete 6-mode `SolutionPart1`:
- Exports right-facing raw TM step primitives, move-direction lemmas, and inductive sweeps
  (`sweep_mDR_01`, `sweep_mER_01` + `_dir`).
- Exports `StepProgress794` with unconditional `GSFinalStepDir` on ALL branches so root
  `evalOneSidedDfa_of_multiStep` gives DFA preservation in 1 line.
- Exports `step_tm_mDR0`, `step_tm_mDR1`, `step_tm_mER` proving `validCanonL`, `validCanonR`,
  `headOkL`, `headOkR`, `StepProgress794`, and `multiStep`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD

-- ============================================================================
-- Section 5: Raw TM Multi-Step Lemmas, Inductive Sweeps, & `GSFinalStepDir`
-- ============================================================================

lemma ms_zero (c : Cfg (Fin 2) (Fin 6)) : multiStep tm794 c 0 = some c := rfl

lemma ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h₁ : multiStep tm794 c₁ m = some c₂)
    (h₂ : multiStep tm794 c₂ n = some c₃) :
    multiStep tm794 c₁ (m + n) = some c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  cases hm : (Option.bind · (step tm794))^[m] (some c₁) with
  | none => rw [hm] at h₁; cases h₁
  | some cx => rw [hm] at h₁; injection h₁ with hcx; subst hcx; exact h₂

lemma raw_step_AR_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{0}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{1}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_AR_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{0}}> ((1 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{3}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_BR_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{1}}> ((0 : Fin 2) >> r)) 1 = some (l <{{2}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_BR_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{1}}> ((1 : Fin 2) >> r)) 1 = some (l <{{1}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_DR_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{3}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{0}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_DR_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{3}}> ((1 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{4}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_ER_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{4}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{3}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
lemma raw_step_ER_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{4}}> ((1 : Fin 2) >> r)) 1 = some (l <{{5}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]


-- Exact `gsStepMoveDir` helpers (explicitly check the final step's move direction!)
lemma dir_AR_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{0}}> ((1 : Fin 2) >> r)) = some Dir.right := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
lemma dir_BR_0 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{1}}> ((0 : Fin 2) >> r)) = some Dir.left := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
lemma dir_BR_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{1}}> ((1 : Fin 2) >> r)) = some Dir.left := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
lemma dir_DR_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{3}}> ((1 : Fin 2) >> r)) = some Dir.right := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
lemma dir_ER_0 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{4}}> ((0 : Fin 2) >> r)) = some Dir.right := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
lemma dir_ER_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{4}}> ((1 : Fin 2) >> r)) = some Dir.left := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]

-- 4 inductive sweeps (WITH `GSFinalStepDir` bundled directly for `validAcc_of_multiStep`!)
lemma sweep_mDR_01 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep tm794 (l {{3}}> ((([0, 1] : List (Fin 2)) ^ n) +> r)) (2 * n) =
        some (((([0, 1] : List (Fin 2)) ^ n) +> l) {{3}}> r) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ k ih =>
      intro l r
      have h1 : multiStep tm794 (l {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> r))) 2 =
          some (((0 : Fin 2) >> (1 : Fin 2) >> l) {{3}}> ((([0, 1] : List (Fin 2)) ^ k) +> r)) :=
        ms_add (raw_step_DR_0 _ _) (raw_step_AR_1 _ _)
      have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> l) r
      have h := ms_add h1 h2
      have hpow : (([0, 1] : List (Fin 2)) ^ (k + 1)) +> l =
          (([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> l) := by
        rw [list_pow_add ([0, 1] : List (Fin 2)) k 1, list_pow_one, append_assoc_lb]; rfl
      rw [hpow, show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_succ_left, append_assoc_lb]
      exact h

lemma sweep_mDR_01_dir (n : ℕ) (l r : ListBlank (Fin 2)) :
    GSFinalStepDir tm794 (l {{3}}> ((([0, 1] : List (Fin 2)) ^ (n + 1)) +> r)) (2 * (n + 1)) Dir.right := by
  have h1 := sweep_mDR_01 n l ((0 : Fin 2) >> (1 : Fin 2) >> r)
  have hpow : (([0, 1] : List (Fin 2)) ^ (n + 1)) +> r =
      (([0, 1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> (1 : Fin 2) >> r) := by
    rw [list_pow_add ([0, 1] : List (Fin 2)) n 1, list_pow_one, append_assoc_lb]; rfl
  rw [← hpow] at h1
  have h2 := ms_add h1 (raw_step_DR_0 ((([0, 1] : List (Fin 2)) ^ n) +> l) ((1 : Fin 2) >> r))
  exact ⟨((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ n) +> l) {{0}}> ((1 : Fin 2) >> r),
    by simpa only [show 2 * n + 1 = 2 * (n + 1) - 1 by omega] using h2,
    dir_AR_1 _ _⟩

lemma sweep_mER_01 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep tm794 (l {{4}}> ((([0, 1] : List (Fin 2)) ^ n) +> r)) (2 * n) =
        some (((([0, 1] : List (Fin 2)) ^ n) +> l) {{4}}> r) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ k ih =>
      intro l r
      have h1 : multiStep tm794 (l {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> r))) 2 =
          some (((0 : Fin 2) >> (1 : Fin 2) >> l) {{4}}> ((([0, 1] : List (Fin 2)) ^ k) +> r)) :=
        ms_add (raw_step_ER_0 _ _) (raw_step_DR_1 _ _)
      have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> l) r
      have h := ms_add h1 h2
      have hpow : (([0, 1] : List (Fin 2)) ^ (k + 1)) +> l =
          (([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> l) := by
        rw [list_pow_add ([0, 1] : List (Fin 2)) k 1, list_pow_one, append_assoc_lb]; rfl
      rw [hpow, show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_succ_left, append_assoc_lb]
      exact h

lemma sweep_mER_01_dir (n : ℕ) (l r : ListBlank (Fin 2)) :
    GSFinalStepDir tm794 (l {{4}}> ((([0, 1] : List (Fin 2)) ^ (n + 1)) +> r)) (2 * (n + 1)) Dir.right := by
  have h1 := sweep_mER_01 n l ((0 : Fin 2) >> (1 : Fin 2) >> r)
  have hpow : (([0, 1] : List (Fin 2)) ^ (n + 1)) +> r =
      (([0, 1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> (1 : Fin 2) >> r) := by
    rw [list_pow_add ([0, 1] : List (Fin 2)) n 1, list_pow_one, append_assoc_lb]; rfl
  rw [← hpow] at h1
  have h2 := ms_add h1 (raw_step_ER_0 ((([0, 1] : List (Fin 2)) ^ n) +> l) ((1 : Fin 2) >> r))
  exact ⟨((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ n) +> l) {{3}}> ((1 : Fin 2) >> r),
    by simpa only [show 2 * n + 1 = 2 * (n + 1) - 1 by omega] using h2,
    dir_DR_1 _ _⟩


private lemma hu_refl {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (X : List (Tok × ℕ)) :
    HalfUpdate spec X X 0 0 false :=
  Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private lemma hu_cons_push {Tok : Type*} {spec : GuardedStackSpec (Fin 2) Tok}
    {X X' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate spec X X' rd wr p) (r : Tok × ℕ) :
    HalfUpdate spec X (r :: X') rd (guardedFrameBitLen spec r + wr) p := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, r :: v, rest, h1, by simp [h2], hrd, by simp [bitLen_cons, hwr], hp⟩
  · exact Or.inr ⟨u, r :: v, t, d, d', rest, h1, by simp [h2], hst, hrd,
      by simp [bitLen_cons, hwr]; omega, hp⟩

private lemma hu_cons_pop {Tok : Type*} {spec : GuardedStackSpec (Fin 2) Tok}
    {X X' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate spec X X' rd wr p) (r : Tok × ℕ) :
    HalfUpdate spec (r :: X) X' (guardedFrameBitLen spec r + rd) wr p := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨r :: u, v, rest, by simp [h1], h2, by simp [bitLen_cons, hrd], hwr, hp⟩
  · exact Or.inr ⟨r :: u, v, t, d, d', rest, by simp [h1], h2, hst,
      by simp [bitLen_cons, hrd]; omega, hwr, hp⟩

private lemma hu_pop_top {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u : List (Tok × ℕ)) (rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) rest (guardedStackBitLen spec u) 0 false :=
  Or.inl ⟨u, [], rest, rfl, rfl, rfl, rfl, rfl⟩

private lemma hu_push_top {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (v : List (Tok × ℕ)) (rest : List (Tok × ℕ)) :
    HalfUpdate spec rest (v ++ rest) 0 (guardedStackBitLen spec v) false :=
  Or.inl ⟨[], v, rest, rfl, rfl, rfl, rfl, rfl⟩

private lemma hu_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push01L n L) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_refl specL L
  | succ n' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], [(.L01, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, frameLenL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              refine Or.inr ⟨[], [], .L01, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
              · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | L0 =>
              refine Or.inl ⟨[], [(.L01, n')], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenL_L01]
          | L1 =>
              refine Or.inl ⟨[], [(.L01, n')], (.L1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenL_L01]

private lemma hu_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push1nL n L) 0 n false := by
  cases n with
  | zero => exact hu_refl specL L
  | succ n' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], [(.L1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, frameLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨[], [], .L1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideL_L1, bodyLenL_L1, bitLen_nil]; try omega
              · simp [strideL_L1, bodyLenL_L1, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | L0 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenL_L1]
          | L01 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenL_L1]

private lemma hu_push0_1L (L : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL L (push0_1L L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (push0_1L L)) := by
  cases L with
  | nil => exact ⟨0, 0, false, hu_refl specL [], by omega, by omega, by simp⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨0, 1, false,
            Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, by simp⟩
          · simp [strideL_L0, bodyLenL_L0, bitLen_nil]; try omega
          · simp [strideL_L0, bodyLenL_L0, bitLen_nil]; try omega
          · have : ¬(d + 1 < d) := by omega
            simp [this]
      | L1 =>
          cases d with
          | zero =>
              have h := hu_cons_pop (hu_push01L 1 rest) (.L1, 0)
              rw [frameLenL_L1] at h
              exact ⟨1, 2, false, h, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.L01, 0)], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideL_L1, bodyLenL_L1, bitLen_nil]; try omega
              · simp [strideL_L1, bodyLenL_L1, bitLen_cons, bitLen_nil, frameLenL_L01]
              · intro _; simp [bitLen_push0_1L]
      | L01 =>
          cases d with
          | zero =>
              have h1 := hu_cons_push (hu_push1nL 1 rest) (.L0, 0)
              have h2 := hu_cons_pop h1 (.L01, 0)
              rw [frameLenL_L0, frameLenL_L01] at h2
              exact ⟨2, 3, false, h2, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.L0, 0), (.L1, 0)], .L01, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
              · simp [strideL_L01, bodyLenL_L01, bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]
              · intro _; simp [bitLen_push0_1L]


private lemma hu_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (push01R n R) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_refl specR R
  | succ n' =>
      cases R with
      | nil =>
          refine Or.inl ⟨[], [(.R01, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, frameLenR_R01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              refine Or.inr ⟨[], [], .R01, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
              · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | R0 =>
              refine Or.inl ⟨[], [(.R01, n')], (.R0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenR_R01]
          | R1 =>
              refine Or.inl ⟨[], [(.R01, n')], (.R1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenR_R01]

private lemma hu_push1nR (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (push1nR n R) 0 n false := by
  cases n with
  | zero => exact hu_refl specR R
  | succ n' =>
      cases R with
      | nil =>
          refine Or.inl ⟨[], [(.R1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, frameLenR_R1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              refine Or.inr ⟨[], [], .R1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideR_R1, bodyLenR_R1, bitLen_nil]; try omega
              · simp [strideR_R1, bodyLenR_R1, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | R0 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenR_R1]
          | R01 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, frameLenR_R1]

private lemma hu_push0_1R (R : List (TokR × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specR R (push0_1R R) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specR R < guardedStackBitLen specR (push0_1R R)) := by
  cases R with
  | nil => exact ⟨0, 0, false, hu_refl specR [], by omega, by omega, by simp⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨0, 1, false,
            Or.inr ⟨[], [], .R0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, by simp⟩
          · simp [strideR_R0, bodyLenR_R0, bitLen_nil]; try omega
          · simp [strideR_R0, bodyLenR_R0, bitLen_nil]; try omega
          · have : ¬(d + 1 < d) := by omega
            simp [this]
      | R1 =>
          cases d with
          | zero =>
              have h := hu_cons_pop (hu_push01R 1 rest) (.R1, 0)
              rw [frameLenR_R1] at h
              exact ⟨1, 2, false, h, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.R01, 0)], .R1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideR_R1, bodyLenR_R1, bitLen_nil]; try omega
              · simp [strideR_R1, bodyLenR_R1, bitLen_cons, bitLen_nil, frameLenR_R01]
              · intro _; simp [bitLen_push0_1R]
      | R01 =>
          cases d with
          | zero =>
              have h1 := hu_cons_push (hu_push1nR 1 rest) (.R0, 0)
              have h2 := hu_cons_pop h1 (.R01, 0)
              rw [frameLenR_R0, frameLenR_R01] at h2
              exact ⟨2, 3, false, h2, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.R0, 0), (.R1, 0)], .R01, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
              · simp [strideR_R01, bodyLenR_R01, bitLen_cons, bitLen_nil, frameLenR_R0, frameLenR_R1]
              · intro _; simp [bitLen_push0_1R]


-- Active-side `R0` shrink helper (requires `Rs = (.R1, d1) :: Rs2` from `validCanonR`)
private lemma hu_active_R0_shrink (delta d d1 : ℕ) (Rs2 : List (TokR × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specR ((.R0, d + delta) :: (.R1, d1) :: Rs2)
        (push1nR 1 (push0nR d ((.R1, d1) :: Rs2))) rd wr p ∧
      rd ≤ delta + 4 ∧ wr ≤ 3 := by
  match d with
  | 0 =>
      refine ⟨delta + 2, 1, false,
        Or.inr ⟨[(.R0, 0 + delta)], [], .R1, d1, d1 + 1, Rs2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp [bitLen_cons, bitLen_nil, frameLenR_R0, strideR_R1, bodyLenR_R1]
      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
      · have : ¬(d1 + 1 < d1) := by omega
        simp [this]
  | 1 =>
      cases d1 with
      | zero =>
          have h1 := hu_cons_push (hu_push01R 1 Rs2) (.R1, 0)
          have h2 := hu_cons_pop h1 (.R1, 0)
          have h3 := hu_cons_pop h2 (.R0, 1 + delta)
          rw [frameLenR_R0, frameLenR_R1] at h3
          have heq : push1nR 1 (push0nR 1 ((.R1, 0) :: Rs2)) = (.R1, 0) :: push01R 1 Rs2 := by
            cases Rs2 with
            | nil => rfl
            | cons r rest => rcases r with ⟨t, d0⟩; cases t <;> rfl
          refine ⟨(1 + delta + 2) + (0 + 1) + 0, 1 + 2, false, ?_, by omega, by omega⟩
          simpa [heq] using h3
      | succ d1' =>
          refine ⟨(1 + delta + 2) + 1, 3, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.R0, 1 + delta)], [(.R1, 0), (.R01, 0)], .R1, d1' + 1, d1', Rs2,
              rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, frameLenR_R0, strideR_R1, bodyLenR_R1]
          · simp [bitLen_cons, bitLen_nil, frameLenR_R1, frameLenR_R01, strideR_R1, bodyLenR_R1]
  | m + 2 =>
      refine ⟨delta + 2, 1, decide (m < m + 2 + delta ∧ 2 ≤ m + 2 + delta),
        Or.inr ⟨[], [(.R1, 0)], .R0, (m + 2) + delta, m, (.R1, d1) :: Rs2,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R0, bodyLenR_R0]; try omega
      · simp [bitLen_cons, bitLen_nil, frameLenR_R1, strideR_R0, bodyLenR_R0]; try omega


-- Active-side `push0_1R ((.R1, d1) :: Rs2)` from `(.R1, d1 + 1) :: Rs2`
private lemma hu_active_R1_push0_1 (d1 : ℕ) (Rs2 : List (TokR × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specR ((.R1, d1 + 1) :: Rs2)
        (push0_1R ((.R1, d1) :: Rs2)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 2 := by
  cases d1 with
  | zero =>
      have h := hu_cons_pop (hu_push01R 1 Rs2) (.R1, 1)
      rw [frameLenR_R1] at h
      exact ⟨2, 2, false, by simpa [push0_1R] using h, by omega, by omega⟩
  | succ d1' =>
      refine ⟨2, 2, decide (d1' < d1' + 2 ∧ 2 ≤ d1' + 2),
        Or.inr ⟨[], [(.R01, 0)], .R1, d1' + 2, d1', Rs2, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
      · simp [bitLen_cons, bitLen_nil, frameLenR_R01, strideR_R1, bodyLenR_R1]


-- Extra symmetric `HalfUpdate` helpers for `#794`!
private lemma hu_active_R1_push0_delta (delta d : ℕ) (Rs : List (TokR × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specR ((.R1, d + delta) :: Rs)
        (push0_1R ((.R1, d) :: Rs)) rd wr p ∧
      rd ≤ delta + 1 ∧ wr ≤ 2 := by
  cases d with
  | zero =>
      have h := hu_cons_pop (hu_push01R 1 Rs) (.R1, delta)
      rw [frameLenR_R1] at h
      exact ⟨delta + 1, 2, false, by simpa [push0_1R] using h, by omega, by omega⟩
  | succ d' =>
      refine ⟨delta + 1, 2, decide (d' < d' + 1 + delta ∧ 2 ≤ d' + 1 + delta),
        Or.inr ⟨[], [(.R01, 0)], .R1, d' + 1 + delta, d', Rs, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]; omega
      · simp [bitLen_cons, bitLen_nil, frameLenR_R01, strideR_R1, bodyLenR_R1]; omega


private lemma hu_push0_1L_push1nL_2 (L : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL L (push0_1L (push1nL 2 L)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 4 ∧ (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (push0_1L (push1nL 2 L))) := by
  cases L with
  | nil =>
      refine ⟨0, 3, false, Or.inl ⟨[], [(.L01, 0), (.L1, 0)], [], rfl, rfl, rfl, ?_, rfl⟩,
        by omega, by omega, fun h => by cases h⟩
      simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          refine ⟨0, 3, false,
            Or.inr ⟨[], [(.L01, 0)], .L1, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun h => by cases h⟩
          · simp [bitLen_nil, strideL_L1, bodyLenL_L1]; try omega
          · simp [bitLen_cons, bitLen_nil, frameLenL_L01, strideL_L1, bodyLenL_L1]; try omega
          · have : ¬(d + 1 < d) := by omega
            simp [this]
      | L0 =>
          refine ⟨0, 3, false,
            Or.inl ⟨[], [(.L01, 0), (.L1, 0)], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
            by omega, by omega, fun h => by cases h⟩
          simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1]
      | L01 =>
          refine ⟨0, 3, false,
            Or.inl ⟨[], [(.L01, 0), (.L1, 0)], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
            by omega, by omega, fun h => by cases h⟩
          simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1]

private lemma hu_push0nL_2_push1nL_2 (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push0nL 2 (push1nL 2 L)) 0 4 false := by
  cases L with
  | nil =>
      refine Or.inl ⟨[], [(.L0, 0), (.L1, 1)], [], rfl, rfl, rfl, ?_, rfl⟩
      simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          refine Or.inr ⟨[], [(.L0, 0)], .L1, d, d + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [bitLen_nil, strideL_L1, bodyLenL_L1]; try omega
          · simp [bitLen_cons, bitLen_nil, frameLenL_L0, strideL_L1, bodyLenL_L1]; try omega
          · have : ¬(d + 2 < d) := by omega
            simp [this]
      | L0 =>
          refine Or.inl ⟨[], [(.L0, 0), (.L1, 1)], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]
      | L01 =>
          refine Or.inl ⟨[], [(.L0, 0), (.L1, 1)], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]


private lemma validCanonR_dec_R1 {d : ℕ} {Rs : List (TokR × ℕ)} (h : validCanonR ((.R1, d + 1) :: Rs) = true) :
    validCanonR ((.R1, d) :: Rs) = true := by
  cases Rs with
  | nil => rfl
  | cons r rest => rcases r with ⟨t, d2⟩; cases t <;> (simp only [validCanonR] at h ⊢; exact h)


private lemma validCanonR_dec2_R1 {d : ℕ} {Rs : List (TokR × ℕ)} (h : validCanonR ((.R1, d + 2) :: Rs) = true) :
    validCanonR ((.R1, d) :: Rs) = true :=
  validCanonR_dec_R1 (validCanonR_dec_R1 h)


private lemma validCanonR_dec3_R1 {d : ℕ} {Rs : List (TokR × ℕ)} (h : validCanonR ((.R1, d + 3) :: Rs) = true) :
    validCanonR ((.R1, d) :: Rs) = true :=
  validCanonR_dec_R1 (validCanonR_dec2_R1 h)


private lemma bitLen_push0_1L_ne {L : List (TokL × ℕ)} (hne : L ≠ []) :
    guardedStackBitLen specL (push0_1L L) = guardedStackBitLen specL L + 1 := by
  rw [bitLen_push0_1L, if_neg hne]; omega

private lemma bitLen_push0_1R_ne {R : List (TokR × ℕ)} (hne : R ≠ []) :
    guardedStackBitLen specR (push0_1R R) = guardedStackBitLen specR R + 1 := by
  rw [bitLen_push0_1R, if_neg hne]; omega

private lemma bitLen_push0_1R_push1n2 (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push0_1L (push1nL 2 L)) = guardedStackBitLen specL L + 3 := by
  have hne : push1nL 2 L ≠ [] := by
    cases L with
    | nil => simp [push1nL]
    | cons r rest => rcases r with ⟨t, d⟩; cases t <;> simp [push1nL]
  rw [bitLen_push0_1L_ne hne, bitLen_push1nL]; omega

private lemma bitLen_push0nL_2_push1nL_2 (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push0nL 2 (push1nL 2 L)) = guardedStackBitLen specL L + 4 := by
  have hne : push1nL 2 L ≠ [] := by
    cases L with
    | nil => simp [push1nL]
    | cons r rest => rcases r with ⟨t, d⟩; cases t <;> simp [push1nL]
  rw [bitLen_push0nL, bitLen_push1nL]
  simp [hne]; omega



private lemma hu_push01L_push1nL_1 (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push01L (n + 1) (push1nL 1 L)) 0 (2 * (n + 1) + 1) false := by
  cases L with
  | nil =>
    refine Or.inl ⟨[], [(.L01, n), (.L1, 0)], [], rfl, rfl, rfl, ?_, rfl⟩
    simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1]
  | cons f Ls =>
    rcases f with ⟨t, d⟩
    cases t with
    | L01 =>
      refine Or.inl ⟨[], [(.L01, n), (.L1, 0)], (.L01, d) :: Ls, rfl, rfl, rfl, ?_, rfl⟩
      simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1]
    | L0 =>
      refine Or.inl ⟨[], [(.L01, n), (.L1, 0)], (.L0, d) :: Ls, rfl, rfl, rfl, ?_, rfl⟩
      simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1]
    | L1 =>
      refine Or.inr ⟨[], [(.L01, n)], .L1, d, d + 1, Ls, rfl, ?_, by decide, ?_, ?_, ?_⟩
      · simp [push1nL, push01L]
      · simp [bitLen_nil, strideL_L1, bodyLenL_L1]
      · simp [bitLen_cons, bitLen_nil, frameLenL_L01, strideL_L1, bodyLenL_L1]
      · have : ¬(d + 1 < d) := by omega
        simp [this]

lemma effCushionL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = match m with | .mDR1 => 1 | .mCL => 1 | _ => 0 := by
  cases m <;> cases L <;> rfl

lemma effCushionR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := by
  cases R <;> rfl

/-- Target step-progress bundle with unconditional `GSFinalStepDir` for `evalOneSidedDfa_of_multiStep`. -/
def StepProgress794 (s s' : GuardedStackState StackMode TokL TokR) (k : ℕ) : Prop :=
  UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
    (gsEffCushionLen specL (modePfxL s.mode) s.L)
    (gsEffCushionLen specR (modePfxR s.mode) s.R)
    (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
    (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
    s.L s'.L s.R s'.R k ∧
  GSFinalStepDir tm794 (evalStackCfg s) k (if modeIsRight s'.mode then Dir.right else Dir.left)

lemma jblu_same_R {s s' : GuardedStackState StackMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (huL : HalfUpdate specL s.L s'.L rdL wrL pL)
    (huR : HalfUpdate specR s.R s'.R rdR wrR false)
    (hgrowL : s'.L = [] ∨
      gsEffCushionLen specL (modePfxL s.mode) s.L + guardedStackBitLen specL s.L ≤
      gsEffCushionLen specL (modePfxL s'.mode) s'.L + guardedStackBitLen specL s'.L)
    (hstrictL : pL = true →
      gsEffCushionLen specL (modePfxL s.mode) s.L + guardedStackBitLen specL s.L <
      gsEffCushionLen specL (modePfxL s'.mode) s'.L + guardedStackBitLen specL s'.L)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k Dir.right) :
    StepProgress794 s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, false, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨_, h1, _⟩; cases h1
  · intro _; simp only [hm, ↓reduceIte]; exact ⟨hgrowL, trivial⟩
  · intro hp; exact Or.inl (hstrictL hp)
  · intro hp; cases hp
  · simpa [hm'] using hdir

lemma jblu_flip_RL {s s' : GuardedStackState StackMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (huL : HalfUpdate specL s.L s'.L rdL wrL pL)
    (huR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hstrictL : pL = true →
      gsEffCushionLen specL (modePfxL s.mode) s.L + guardedStackBitLen specL s.L <
      gsEffCushionLen specL (modePfxL s'.mode) s'.L + guardedStackBitLen specL s'.L)
    (hcons : pR = true →
      gsEffCushionLen specL (modePfxL s.mode) s.L + guardedStackBitLen specL s.L + guardedStackBitLen specR s.R ≤
      gsEffCushionLen specL (modePfxL s'.mode) s'.L + guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k Dir.left) :
    StepProgress794 s s' k := by
  have hcR : gsEffCushionLen specR (modePfxR s.mode) s.R = 0 := effCushionR_eq _ _
  have hcR' : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0 := effCushionR_eq _ _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨⟨hpL, hnot⟩, _⟩; exact hnot (hstrictL hpL)
  · intro heq; rw [hm, hm'] at heq; cases heq
  · intro hp; exact Or.inl (hstrictL hp)
  · intro hp
    rw [hcR, hcR']
    exact Or.inr ⟨hm, hm', by have := hcons hp; omega⟩
  · simpa [hm'] using hdir

private lemma mDR0_L_ne_nil_of_headOkL {L : List (TokL × ℕ)}
    (h : headOkL .mDR0 ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) :
    L ≠ [] := by
  cases L with
  | nil => simp [headOkL] at h
  | cons _ _ => exact List.cons_ne_nil _ _



theorem step_tm_mDR0 (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL L = true) (hvR : validCanonR R = true)
    (hHeadL : headOkL .mDR0 ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hs : stepStack ⟨.mDR0, L, R⟩ = some s') :
    validCanonL s'.L = true ∧ validCanonR s'.R = true ∧
      headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      ∃ k, StepProgress794 ⟨.mDR0, L, R⟩ s' k ∧
        multiStep tm794 (evalStackCfg ⟨.mDR0, L, R⟩) k = some (evalStackCfg s') := by
  have hLne : L ≠ [] := mDR0_L_ne_nil_of_headOkL hHeadL
  match R with
  | [] =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push1nL 1 L) = true := validCanonL_push1nL 1 hvL
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mDR0, L, []⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{1}}> default) := by
        simp only [evalStackCfg, encR_nil]
        have h1 := raw_step_DR_0 (encGuardedHalf specL L) default
        have h2 := raw_step_AR_0 ((1 : Fin 2) >> encGuardedHalf specL L) default
        rw [zero_cons_default_lb] at h1 h2
        exact ms_add h1 h2
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, []⟩) 3 Dir.left :=
        ⟨_, hms2, by have h := dir_BR_0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) default; rw [zero_cons_default_lb] at h; exact h⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, []⟩) 3 =
          some (evalStackCfg ⟨.mCL, push1nL 1 L, [(.R1, 0)]⟩) := by
        have h3 := raw_step_BR_0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) default
        rw [zero_cons_default_lb] at h3
        have h := ms_add hms2 h3
        simp only [evalStackCfg, encL_push1nL, encR_R1, encR_nil, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] at h ⊢
        exact h
      refine ⟨hvcL, rfl, rfl, rfl, 3, ?_, hms⟩
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 1 L) (hu_push_top specR [(.R1, 0)] [])
        (fun h => by cases h) (fun h => by cases h)
        (by omega) (by simp [bitLen_cons, bitLen_nil, frameLenR_R1]) hdir
  | (.R01, d) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push01L (d + 1) L) = true := validCanonL_push01L (d + 1) hvL
      have hvcR : validCanonR Rs = true := validCanonR_tail hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R01, d) :: Rs⟩) (2 * (d + 1)) =
          some (evalStackCfg ⟨.mDR0, push01L (d + 1) L, Rs⟩) := by
        simp only [evalStackCfg, encR_R01, encL_push01L]
        exact sweep_mDR_01 (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR Rs)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, (.R01, d) :: Rs⟩) (2 * (d + 1)) Dir.right := by
        simp only [evalStackCfg, encR_R01]
        exact sweep_mDR_01_dir d (encGuardedHalf specL L) (encGuardedHalf specR Rs)
      refine ⟨hvcL, hvcR, headOkL_mDR0_push01L d L, rfl, 2 * (d + 1), ?_, hms⟩
      exact jblu_same_R rfl rfl (by omega) (hu_push01L (d + 1) L)
        (hu_pop_top specR [(.R01, d)] Rs)
        (Or.inr (by simp only [effCushionL_eq]; rw [bitLen_push01L]; omega)) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R01]; try omega) (by omega) hdir
  | (.R1, 0) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L L) = true := validCanonL_push0_1L hvL
      have hvcR : validCanonR Rs = true := validCanonR_tail hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R1, 0) :: Rs⟩) 1 =
          some (evalStackCfg ⟨.mER, push0_1L L, Rs⟩) := by
        simp only [evalStackCfg, encR_R1, encL_push0_1L]
        exact raw_step_DR_1 (encGuardedHalf specL L) (encGuardedHalf specR Rs)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, (.R1, 0) :: Rs⟩) 1 Dir.right :=
        ⟨_, ms_zero _, by simp only [evalStackCfg, encR_R1]; exact dir_DR_1 _ _⟩
      refine ⟨hvcL, hvcR, rfl, rfl, 1, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L L
      exact jblu_same_R rfl rfl (by omega) huL (hu_pop_top specR [(.R1, 0)] Rs)
        (Or.inr (by simp only [effCushionL_eq, bitLen_push0_1L_ne hLne]; omega))
        (fun hp => by simp only [effCushionL_eq]; have := hstrictL hp; omega)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R1]; omega) (by omega) hdir
  | (.R1, 1) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L L) = true := validCanonL_push0_1L hvL
      have hvcR : validCanonR (push0_1R Rs) = true := validCanonR_push0_1R (validCanonR_tail hvR)
      have h1 : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R1, 1) :: Rs⟩) 1 =
          some (((0 : Fin 2) >> encGuardedHalf specL L) {{4}}> ((1 : Fin 2) >> encGuardedHalf specR Rs)) := by
        simp only [evalStackCfg, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact raw_step_DR_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, (.R1, 1) :: Rs⟩) 2 Dir.left :=
        ⟨_, h1, dir_ER_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R1, 1) :: Rs⟩) 2 =
          some (evalStackCfg ⟨.mFL, push0_1L L, push0_1R Rs⟩) := by
        have h := ms_add h1 (raw_step_ER_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push0_1R] using h
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push0_1R Rs, 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L L
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hstrictR⟩ := hu_push0_1R Rs
      have huR' := hu_cons_pop huR (.R1, 1)
      rw [frameLenR_R1] at huR'
      exact jblu_flip_RL rfl rfl (by omega) huL huR'
        (fun hp => by simp only [effCushionL_eq]; have := hstrictL hp; omega)
        (fun hp => by
          have hlt := hstrictR hp
          have hRne : Rs ≠ [] := by intro h0; subst h0; simp [push0_1R] at hlt
          simp only [effCushionL_eq, bitLen_push0_1L_ne hLne, bitLen_push0_1R_ne hRne, bitLen_cons, frameLenR_R1]
          omega)
        (by omega) (by omega) hdir
  | (.R1, d + 2) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L L) = true := validCanonL_push0_1L hvL
      have hvcR : validCanonR (push0_1R ((.R1, d) :: Rs)) = true :=
        validCanonR_push0_1R (validCanonR_dec2_R1 hvR)
      have h1 : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R1, d + 2) :: Rs⟩) 1 =
          some (((0 : Fin 2) >> encGuardedHalf specL L) {{4}}> ((1 : Fin 2) >> encGuardedHalf specR ((.R1, d) :: Rs))) := by
        simp only [evalStackCfg, encR_R1]
        have heq : (([1] : List (Fin 2)) ^ (d + 2 + 1)) +> encGuardedHalf specR Rs =
            (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs) := by
          rw [show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_add, append_assoc_lb]; rfl
        rw [heq]; exact raw_step_DR_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, (.R1, d + 2) :: Rs⟩) 2 Dir.left :=
        ⟨_, h1, dir_ER_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R1, d + 2) :: Rs⟩) 2 =
          some (evalStackCfg ⟨.mFL, push0_1L L, push0_1R ((.R1, d) :: Rs)⟩) := by
        have h := ms_add h1 (raw_step_ER_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push0_1R] using h
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push0_1R ((.R1, d) :: Rs), 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L L
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_delta 2 d Rs
      exact jblu_flip_RL rfl rfl (by omega) huL huR
        (fun hp => by simp only [effCushionL_eq]; have := hstrictL hp; omega)
        (fun _ => by
          simp only [effCushionL_eq, bitLen_push0_1L_ne hLne, bitLen_push0_1R_ne (List.cons_ne_nil _ _), bitLen_cons, frameLenR_R1]
          omega)
        (by omega) (by omega) hdir
  | (.R0, d + 1) :: Rs =>
      simp [stepStack] at hs; subst hs
      obtain ⟨d1, Rs2, rfl, _⟩ := validCanonR_of_R0_cons hvR
      have hvcL : validCanonL (push1nL 1 L) = true := validCanonL_push1nL 1 hvL
      have hvcR : validCanonR (push1nR 1 (push0nR d ((.R1, d1) :: Rs2))) = true :=
        validCanonR_push1nR 1 (validCanonR_push0nR d (validCanonR_tail hvR))
      have heqR : encGuardedHalf specR ((.R0, d + 1) :: (.R1, d1) :: Rs2) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (push0nR d ((.R1, d1) :: Rs2)) := by
        rw [encR_R0, encR_push0nR, show d + 1 + 2 = 3 + d by omega, list_pow_add, append_assoc_lb]; rfl
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R0, d + 1) :: (.R1, d1) :: Rs2⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{1}}>
            ((0 : Fin 2) >> encGuardedHalf specR (push0nR d ((.R1, d1) :: Rs2)))) := by
        simp only [evalStackCfg, heqR]
        exact ms_add (raw_step_DR_0 _ _) (raw_step_AR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, (.R0, d + 1) :: (.R1, d1) :: Rs2⟩) 3 Dir.left :=
        ⟨_, hms2, dir_BR_0 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R0, d + 1) :: (.R1, d1) :: Rs2⟩) 3 =
          some (evalStackCfg ⟨.mCL, push1nL 1 L, push1nR 1 (push0nR d ((.R1, d1) :: Rs2))⟩) := by
        have h := ms_add hms2 (raw_step_BR_0 _ _)
        simpa only [evalStackCfg, encL_push1nL, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 3, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 1 d d1 Rs2
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 1 L) huR
        (fun h => by cases h)
        (fun _ => by
          simp only [effCushionL_eq]
          rw [bitLen_push1nL, bitLen_push1nR, bitLen_push0nR]
          simp [bitLen_cons, frameLenR_R0]; omega)
        (by omega) (by omega) hdir
  | (.R0, 0) :: [] => simp [stepStack] at hs
  | (.R0, 0) :: (.R0, _) :: _ => simp [stepStack] at hs
  | (.R0, 0) :: (.R01, _) :: _ => simp [stepStack] at hs
  | (.R0, 0) :: (.R1, d1) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push1nL 2 L) = true := validCanonL_push1nL 2 hvL
      have hvcR : validCanonR ((.R1, d1) :: Rs2) = true := validCanonR_tail hvR
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R0, 0) :: (.R1, d1) :: Rs2⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{1}}>
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d1) +> encGuardedHalf specR Rs2))) := by
        simp only [evalStackCfg, encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (raw_step_DR_0 _ _) (raw_step_AR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR0, L, (.R0, 0) :: (.R1, d1) :: Rs2⟩) 3 Dir.left :=
        ⟨_, hms2, dir_BR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR0, L, (.R0, 0) :: (.R1, d1) :: Rs2⟩) 3 =
          some (evalStackCfg ⟨.mBL, push1nL 2 L, (.R1, d1) :: Rs2⟩) := by
        have h := ms_add hms2 (raw_step_BR_1 _ _)
        simpa only [evalStackCfg, encL_push1nL, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 3, ?_, hms⟩
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 2 L)
        (hu_pop_top specR [(.R0, 0)] ((.R1, d1) :: Rs2))
        (fun h => by cases h) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R0]) (by omega) hdir

private lemma push0_1L_push1nL_1 (L : List (TokL × ℕ)) : push0_1L (push1nL 1 L) = push01L 1 L := by
  cases L with
  | nil => rfl
  | cons f Ls => rcases f with ⟨t, d⟩; cases t <;> rfl

theorem step_tm_mDR1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL L = true) (hvR : validCanonR R = true)
    (hs : stepStack ⟨.mDR1, L, R⟩ = some s') :
    validCanonL s'.L = true ∧ validCanonR s'.R = true ∧
      headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      ∃ k, StepProgress794 ⟨.mDR1, L, R⟩ s' k ∧
        multiStep tm794 (evalStackCfg ⟨.mDR1, L, R⟩) k = some (evalStackCfg s') := by
  let l1 : ListBlank (Fin 2) := (1 : Fin 2) >> encGuardedHalf specL L
  match R with
  | [] =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push1nL 2 L) = true := validCanonL_push1nL 2 hvL
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mDR1, L, []⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> l1) {{1}}> default) := by
        simp only [evalStackCfg, encR_nil]
        have h1 := raw_step_DR_0 l1 default
        have h2 := raw_step_AR_0 ((1 : Fin 2) >> l1) default
        rw [zero_cons_default_lb] at h1 h2
        exact ms_add h1 h2
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, []⟩) 3 Dir.left :=
        ⟨_, hms2, by have h := dir_BR_0 ((1 : Fin 2) >> (1 : Fin 2) >> l1) default; rw [zero_cons_default_lb] at h; exact h⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, []⟩) 3 =
          some (evalStackCfg ⟨.mCL, push1nL 2 L, [(.R1, 0)]⟩) := by
        have h3 := raw_step_BR_0 ((1 : Fin 2) >> (1 : Fin 2) >> l1) default
        rw [zero_cons_default_lb] at h3
        have h := ms_add hms2 h3
        simp only [evalStackCfg, l1, encL_push1nL, encR_R1, encR_nil, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] at h ⊢
        exact h
      refine ⟨hvcL, rfl, rfl, rfl, 3, ?_, hms⟩
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 2 L) (hu_push_top specR [(.R1, 0)] [])
        (fun h => by cases h) (fun h => by cases h)
        (by omega) (by simp [bitLen_cons, bitLen_nil, frameLenR_R1]) hdir
  | (.R01, d) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push01L (d + 1) (push1nL 1 L)) = true :=
        validCanonL_push01L (d + 1) (validCanonL_push1nL 1 hvL)
      have hvcR : validCanonR Rs = true := validCanonR_tail hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R01, d) :: Rs⟩) (2 * (d + 1)) =
          some (evalStackCfg ⟨.mDR0, push01L (d + 1) (push1nL 1 L), Rs⟩) := by
        simp only [evalStackCfg, encR_R01, encL_push01L, encL_push1nL, list_pow_one, ListBlank.append]
        exact sweep_mDR_01 (d + 1) l1 (encGuardedHalf specR Rs)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, (.R01, d) :: Rs⟩) (2 * (d + 1)) Dir.right := by
        simp only [evalStackCfg, encR_R01]
        exact sweep_mDR_01_dir d l1 (encGuardedHalf specR Rs)
      refine ⟨hvcL, hvcR, headOkL_mDR0_push01L d (push1nL 1 L), rfl, 2 * (d + 1), ?_, hms⟩
      exact jblu_same_R rfl rfl (by omega) (hu_push01L_push1nL_1 d L)
        (hu_pop_top specR [(.R01, d)] Rs)
        (Or.inr (by simp only [effCushionL_eq]; rw [bitLen_push01L, bitLen_push1nL]; omega))
        (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R01]; try omega) (by omega) hdir
  | (.R1, 0) :: Rs =>
      simp [stepStack, push0_1L_push1nL_1] at hs; subst hs
      have hvcL : validCanonL (push01L 1 L) = true := validCanonL_push01L 1 hvL
      have hvcR : validCanonR Rs = true := validCanonR_tail hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R1, 0) :: Rs⟩) 1 =
          some (evalStackCfg ⟨.mER, push01L 1 L, Rs⟩) := by
        simp only [evalStackCfg, encR_R1, encL_push01L, list_pow_one, ListBlank.append]
        exact raw_step_DR_1 l1 (encGuardedHalf specR Rs)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, (.R1, 0) :: Rs⟩) 1 Dir.right :=
        ⟨_, ms_zero _, by simp only [evalStackCfg, encR_R1]; exact dir_DR_1 l1 _⟩
      refine ⟨hvcL, hvcR, rfl, rfl, 1, ?_, hms⟩
      exact jblu_same_R rfl rfl (by omega) (hu_push01L 1 L) (hu_pop_top specR [(.R1, 0)] Rs)
        (Or.inr (by simp only [effCushionL_eq]; rw [bitLen_push01L]; omega))
        (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R1]) (by omega) hdir
  | (.R1, 1) :: Rs =>
      simp [stepStack, push0_1L_push1nL_1] at hs; subst hs
      have hvcL : validCanonL (push01L 1 L) = true := validCanonL_push01L 1 hvL
      have hvcR : validCanonR (push0_1R Rs) = true := validCanonR_push0_1R (validCanonR_tail hvR)
      have h1 : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R1, 1) :: Rs⟩) 1 =
          some (((0 : Fin 2) >> l1) {{4}}> ((1 : Fin 2) >> encGuardedHalf specR Rs)) := by
        simp only [evalStackCfg, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact raw_step_DR_1 l1 _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, (.R1, 1) :: Rs⟩) 2 Dir.left :=
        ⟨_, h1, dir_ER_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R1, 1) :: Rs⟩) 2 =
          some (evalStackCfg ⟨.mFL, push01L 1 L, push0_1R Rs⟩) := by
        have h := ms_add h1 (raw_step_ER_1 _ _)
        simpa only [evalStackCfg, l1, encL_push01L, encR_push0_1R, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push0_1R Rs, 2, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hstrictR⟩ := hu_push0_1R Rs
      have huR' := hu_cons_pop huR (.R1, 1)
      rw [frameLenR_R1] at huR'
      exact jblu_flip_RL rfl rfl (by omega) (hu_push01L 1 L) huR'
        (fun h => by cases h)
        (fun hp => by
          have hlt := hstrictR hp
          have hRne : Rs ≠ [] := by intro h0; subst h0; simp [push0_1R] at hlt
          simp only [effCushionL_eq]
          rw [bitLen_push01L, bitLen_push0_1R_ne hRne, bitLen_cons, frameLenR_R1]; omega)
        (by omega) (by omega) hdir
  | (.R1, d + 2) :: Rs =>
      simp [stepStack, push0_1L_push1nL_1] at hs; subst hs
      have hvcL : validCanonL (push01L 1 L) = true := validCanonL_push01L 1 hvL
      have hvcR : validCanonR (push0_1R ((.R1, d) :: Rs)) = true :=
        validCanonR_push0_1R (validCanonR_dec2_R1 hvR)
      have h1 : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R1, d + 2) :: Rs⟩) 1 =
          some (((0 : Fin 2) >> l1) {{4}}> ((1 : Fin 2) >> encGuardedHalf specR ((.R1, d) :: Rs))) := by
        simp only [evalStackCfg, encR_R1]
        have heq : (([1] : List (Fin 2)) ^ (d + 2 + 1)) +> encGuardedHalf specR Rs =
            (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs) := by
          rw [show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_add, append_assoc_lb]; rfl
        rw [heq]; exact raw_step_DR_1 l1 _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, (.R1, d + 2) :: Rs⟩) 2 Dir.left :=
        ⟨_, h1, dir_ER_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R1, d + 2) :: Rs⟩) 2 =
          some (evalStackCfg ⟨.mFL, push01L 1 L, push0_1R ((.R1, d) :: Rs)⟩) := by
        have h := ms_add h1 (raw_step_ER_1 _ _)
        simpa only [evalStackCfg, l1, encL_push01L, encR_push0_1R, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push0_1R ((.R1, d) :: Rs), 2, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_delta 2 d Rs
      exact jblu_flip_RL rfl rfl (by omega) (hu_push01L 1 L) huR
        (fun h => by cases h)
        (fun _ => by
          simp only [effCushionL_eq]
          rw [bitLen_push01L, bitLen_push0_1R_ne (List.cons_ne_nil _ _)]
          simp only [bitLen_cons, frameLenR_R1]; omega)
        (by omega) (by omega) hdir
  | (.R0, d + 1) :: Rs =>
      simp [stepStack] at hs; subst hs
      obtain ⟨d1, Rs2, rfl, _⟩ := validCanonR_of_R0_cons hvR
      have hvcL : validCanonL (push1nL 2 L) = true := validCanonL_push1nL 2 hvL
      have hvcR : validCanonR (push1nR 1 (push0nR d ((.R1, d1) :: Rs2))) = true :=
        validCanonR_push1nR 1 (validCanonR_push0nR d (validCanonR_tail hvR))
      have heqR : encGuardedHalf specR ((.R0, d + 1) :: (.R1, d1) :: Rs2) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (push0nR d ((.R1, d1) :: Rs2)) := by
        rw [encR_R0, encR_push0nR, show d + 1 + 2 = 3 + d by omega, list_pow_add, append_assoc_lb]; rfl
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R0, d + 1) :: (.R1, d1) :: Rs2⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> l1) {{1}}>
            ((0 : Fin 2) >> encGuardedHalf specR (push0nR d ((.R1, d1) :: Rs2)))) := by
        simp only [evalStackCfg, heqR]
        exact ms_add (raw_step_DR_0 l1 _) (raw_step_AR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, (.R0, d + 1) :: (.R1, d1) :: Rs2⟩) 3 Dir.left :=
        ⟨_, hms2, dir_BR_0 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R0, d + 1) :: (.R1, d1) :: Rs2⟩) 3 =
          some (evalStackCfg ⟨.mCL, push1nL 2 L, push1nR 1 (push0nR d ((.R1, d1) :: Rs2))⟩) := by
        have h := ms_add hms2 (raw_step_BR_0 _ _)
        simpa only [evalStackCfg, l1, encL_push1nL, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 3, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 1 d d1 Rs2
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 2 L) huR
        (fun h => by cases h)
        (fun _ => by
          simp only [effCushionL_eq]
          rw [bitLen_push1nL, bitLen_push1nR, bitLen_push0nR]
          simp [bitLen_cons, frameLenR_R0]; omega)
        (by omega) (by omega) hdir
  | (.R0, 0) :: [] => simp [stepStack] at hs
  | (.R0, 0) :: (.R0, _) :: _ => simp [stepStack] at hs
  | (.R0, 0) :: (.R01, _) :: _ => simp [stepStack] at hs
  | (.R0, 0) :: (.R1, d1) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push1nL 3 L) = true := validCanonL_push1nL 3 hvL
      have hvcR : validCanonR ((.R1, d1) :: Rs2) = true := validCanonR_tail hvR
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R0, 0) :: (.R1, d1) :: Rs2⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> l1) {{1}}>
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d1) +> encGuardedHalf specR Rs2))) := by
        simp only [evalStackCfg, encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (raw_step_DR_0 l1 _) (raw_step_AR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mDR1, L, (.R0, 0) :: (.R1, d1) :: Rs2⟩) 3 Dir.left :=
        ⟨_, hms2, dir_BR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mDR1, L, (.R0, 0) :: (.R1, d1) :: Rs2⟩) 3 =
          some (evalStackCfg ⟨.mBL, push1nL 3 L, (.R1, d1) :: Rs2⟩) := by
        have h := ms_add hms2 (raw_step_BR_1 _ _)
        simpa only [evalStackCfg, l1, encL_push1nL, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 3, ?_, hms⟩
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 3 L)
        (hu_pop_top specR [(.R0, 0)] ((.R1, d1) :: Rs2))
        (fun h => by cases h) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R0]) (by omega) hdir

theorem step_tm_mER (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL L = true) (hvR : validCanonR R = true)
    (hs : stepStack ⟨.mER, L, R⟩ = some s') :
    validCanonL s'.L = true ∧ validCanonR s'.R = true ∧
      headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      ∃ k, StepProgress794 ⟨.mER, L, R⟩ s' k ∧
        multiStep tm794 (evalStackCfg ⟨.mER, L, R⟩) k = some (evalStackCfg s') := by
  match R with
  | [] =>
      simp [stepStack] at hs; subst hs
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, []⟩) 1 =
          some (evalStackCfg ⟨.mDR1, L, []⟩) := by
        simp only [evalStackCfg, encR_nil]
        have h := raw_step_ER_0 (encGuardedHalf specL L) default
        rw [zero_cons_default_lb] at h; exact h
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, []⟩) 1 Dir.right :=
        ⟨_, ms_zero _, by have h := dir_ER_0 (encGuardedHalf specL L) default; rw [zero_cons_default_lb] at h; simpa [evalStackCfg, encR_nil] using h⟩
      refine ⟨hvL, rfl, rfl, rfl, 1, ?_, hms⟩
      exact jblu_same_R rfl rfl (by omega) (hu_refl specL L) (hu_refl specR [])
        (Or.inr (by simp only [effCushionL_eq]; omega)) (fun h => by cases h) (by omega) (by omega) hdir
  | (.R01, d) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push01L (d + 1) L) = true := validCanonL_push01L (d + 1) hvL
      have hvcR : validCanonR Rs = true := validCanonR_tail hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R01, d) :: Rs⟩) (2 * (d + 1)) =
          some (evalStackCfg ⟨.mER, push01L (d + 1) L, Rs⟩) := by
        simp only [evalStackCfg, encR_R01, encL_push01L]
        exact sweep_mER_01 (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR Rs)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R01, d) :: Rs⟩) (2 * (d + 1)) Dir.right := by
        simp only [evalStackCfg, encR_R01]
        exact sweep_mER_01_dir d (encGuardedHalf specL L) (encGuardedHalf specR Rs)
      refine ⟨hvcL, hvcR, rfl, rfl, 2 * (d + 1), ?_, hms⟩
      exact jblu_same_R rfl rfl (by omega) (hu_push01L (d + 1) L)
        (hu_pop_top specR [(.R01, d)] Rs)
        (Or.inr (by simp only [effCushionL_eq]; rw [bitLen_push01L]; omega)) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R01]; try omega) (by omega) hdir
  | (.R1, 0) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcR : validCanonR (push0_1R Rs) = true := validCanonR_push0_1R (validCanonR_tail hvR)
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R1, 0) :: Rs⟩) 1 =
          some (evalStackCfg ⟨.mFL, L, push0_1R Rs⟩) := by
        simp only [evalStackCfg, encR_R1, encR_push0_1R]
        exact raw_step_ER_1 (encGuardedHalf specL L) (encGuardedHalf specR Rs)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R1, 0) :: Rs⟩) 1 Dir.left :=
        ⟨_, ms_zero _, by simp only [evalStackCfg, encR_R1]; exact dir_ER_1 _ _⟩
      refine ⟨hvL, hvcR, rfl, headOkR_mFL_push0_1R Rs, 1, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hstrictR⟩ := hu_push0_1R Rs
      have huR' := hu_cons_pop huR (.R1, 0)
      rw [frameLenR_R1] at huR'
      exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) huR'
        (fun h => by cases h)
        (fun hp => by
          have hlt := hstrictR hp
          have hRne : Rs ≠ [] := by intro h0; subst h0; simp [push0_1R] at hlt
          simp only [effCushionL_eq]
          rw [bitLen_push0_1R_ne hRne, bitLen_cons, frameLenR_R1]; omega)
        (by omega) (by omega) hdir
  | (.R1, d + 1) :: Rs =>
      simp [stepStack] at hs; subst hs
      have hvcR : validCanonR (push0_1R ((.R1, d) :: Rs)) = true :=
        validCanonR_push0_1R (validCanonR_dec_R1 hvR)
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R1, d + 1) :: Rs⟩) 1 =
          some (evalStackCfg ⟨.mFL, L, push0_1R ((.R1, d) :: Rs)⟩) := by
        simp only [evalStackCfg, encR_R1, list_pow_succ_left, append_assoc_lb, ListBlank.append, encR_push0_1R]
        exact raw_step_ER_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R1, d + 1) :: Rs⟩) 1 Dir.left :=
        ⟨_, ms_zero _, by simp only [evalStackCfg, encR_R1, list_pow_succ_left, append_assoc_lb, ListBlank.append]; exact dir_ER_1 _ _⟩
      refine ⟨hvL, hvcR, rfl, headOkR_mFL_push0_1R ((.R1, d) :: Rs), 1, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_1 d Rs
      exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) huR
        (fun h => by cases h)
        (fun _ => by simp only [effCushionL_eq]; rw [bitLen_push0_1R_ne (List.cons_ne_nil _ _)]; simp [bitLen_cons, frameLenR_R1]; omega)
        (by omega) (by omega) hdir
  | (.R0, d + 2) :: Rs =>
      simp [stepStack] at hs; subst hs
      obtain ⟨d1, Rs2, rfl, _⟩ := validCanonR_of_R0_cons hvR
      have hvcL : validCanonL (push1nL 2 L) = true := validCanonL_push1nL 2 hvL
      have hvcR : validCanonR (push1nR 1 (push0nR d ((.R1, d1) :: Rs2))) = true :=
        validCanonR_push1nR 1 (validCanonR_push0nR d (validCanonR_tail hvR))
      have heqR : encGuardedHalf specR ((.R0, d + 2) :: (.R1, d1) :: Rs2) =
          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (push0nR d ((.R1, d1) :: Rs2)) := by
        rw [encR_R0, encR_push0nR, show d + 2 + 2 = 4 + d by omega, list_pow_add, append_assoc_lb]; rfl
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, d + 2) :: (.R1, d1) :: Rs2⟩) 3 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{1}}>
            ((0 : Fin 2) >> encGuardedHalf specR (push0nR d ((.R1, d1) :: Rs2)))) := by
        simp only [evalStackCfg, heqR]
        exact ms_add (ms_add (raw_step_ER_0 _ _) (raw_step_DR_0 _ _)) (raw_step_AR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R0, d + 2) :: (.R1, d1) :: Rs2⟩) 4 Dir.left :=
        ⟨_, hms3, dir_BR_0 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, d + 2) :: (.R1, d1) :: Rs2⟩) 4 =
          some (evalStackCfg ⟨.mCL, push1nL 2 L, push1nR 1 (push0nR d ((.R1, d1) :: Rs2))⟩) := by
        have h := ms_add hms3 (raw_step_BR_0 _ _)
        simpa only [evalStackCfg, encL_push1nL, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 4, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 2 d d1 Rs2
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 2 L) huR
        (fun h => by cases h)
        (fun _ => by simp only [effCushionL_eq]; rw [bitLen_push1nL, bitLen_push1nR, bitLen_push0nR]; simp [bitLen_cons, frameLenR_R0]; omega)
        (by omega) (by omega) hdir
  | (.R0, 1) :: [] => simp [stepStack] at hs
  | (.R0, 1) :: (.R0, _) :: _ => simp [stepStack] at hs
  | (.R0, 1) :: (.R01, _) :: _ => simp [stepStack] at hs
  | (.R0, 1) :: (.R1, d1) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push1nL 3 L) = true := validCanonL_push1nL 3 hvL
      have hvcR : validCanonR ((.R1, d1) :: Rs2) = true := validCanonR_tail hvR
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 1) :: (.R1, d1) :: Rs2⟩) 3 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{1}}>
            ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d1) +> encGuardedHalf specR Rs2))) := by
        simp only [evalStackCfg, encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (ms_add (raw_step_ER_0 _ _) (raw_step_DR_0 _ _)) (raw_step_AR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R0, 1) :: (.R1, d1) :: Rs2⟩) 4 Dir.left :=
        ⟨_, hms3, dir_BR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 1) :: (.R1, d1) :: Rs2⟩) 4 =
          some (evalStackCfg ⟨.mBL, push1nL 3 L, (.R1, d1) :: Rs2⟩) := by
        have h := ms_add hms3 (raw_step_BR_1 _ _)
        simpa only [evalStackCfg, encL_push1nL, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 4, ?_, hms⟩
      exact jblu_flip_RL rfl rfl (by omega) (hu_push1nL 3 L)
        (hu_pop_top specR [(.R0, 1)] ((.R1, d1) :: Rs2))
        (fun h => by cases h) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R0]) (by omega) hdir
  | (.R0, 0) :: [] => simp [stepStack] at hs
  | (.R0, 0) :: (.R0, _) :: _ => simp [stepStack] at hs
  | (.R0, 0) :: (.R01, _) :: _ => simp [stepStack] at hs
  | (.R0, 0) :: (.R1, 0) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L (push1nL 2 L)) = true := validCanonL_push0_1L (validCanonL_push1nL 2 hvL)
      have hvcR : validCanonR Rs2 = true := validCanonR_tail (validCanonR_tail hvR)
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 0) :: Rs2⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{0}}>
            ((1 : Fin 2) >> encGuardedHalf specR Rs2)) := by
        simp only [evalStackCfg, encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (raw_step_ER_0 _ _) (raw_step_DR_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 0) :: Rs2⟩) 3 Dir.right :=
        ⟨_, hms2, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 0) :: Rs2⟩) 3 =
          some (evalStackCfg ⟨.mDR0, push0_1L (push1nL 2 L), Rs2⟩) := by
        have h := ms_add hms2 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encL_push1nL, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, headOkL_mDR0_push0_1L_push1nL2 L, rfl, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L_push1nL_2 L
      exact jblu_same_R rfl rfl (by omega) huL
        (hu_pop_top specR [(.R0, 0), (.R1, 0)] Rs2)
        (Or.inr (by simp only [effCushionL_eq]; rw [bitLen_push0_1R_push1n2]; omega))
        (fun hp => by simp only [effCushionL_eq]; have := hstrictL hp; omega)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R0, frameLenR_R1]; omega) (by omega) hdir
  | (.R0, 0) :: (.R1, 1) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0nL 2 (push1nL 2 L)) = true := validCanonL_push0nL 2 (validCanonL_push1nL 2 hvL)
      have hvcR : validCanonR Rs2 = true := validCanonR_tail (validCanonR_tail hvR)
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 1) :: Rs2⟩) 3 =
          some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{3}}>
            ((1 : Fin 2) >> encGuardedHalf specR Rs2)) := by
        simp only [evalStackCfg, encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (ms_add (raw_step_ER_0 _ _) (raw_step_DR_0 _ _)) (raw_step_AR_1 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 1) :: Rs2⟩) 4 Dir.right :=
        ⟨_, hms3, dir_DR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 1) :: Rs2⟩) 4 =
          some (evalStackCfg ⟨.mER, push0nL 2 (push1nL 2 L), Rs2⟩) := by
        have h := ms_add hms3 (raw_step_DR_1 _ _)
        simpa only [evalStackCfg, encL_push0nL, encL_push1nL, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 4, ?_, hms⟩
      exact jblu_same_R rfl rfl (by omega) (hu_push0nL_2_push1nL_2 L)
        (hu_pop_top specR [(.R0, 0), (.R1, 1)] Rs2)
        (Or.inr (by simp only [effCushionL_eq]; rw [bitLen_push0nL_2_push1nL_2]; omega)) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenR_R0, frameLenR_R1]) (by omega) hdir
  | (.R0, 0) :: (.R1, 2) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0nL 2 (push1nL 2 L)) = true := validCanonL_push0nL 2 (validCanonL_push1nL 2 hvL)
      have hvcR : validCanonR (push0_1R Rs2) = true := validCanonR_push0_1R (validCanonR_tail (validCanonR_tail hvR))
      have hms4 : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 2) :: Rs2⟩) 4 =
          some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{4}}>
            ((1 : Fin 2) >> encGuardedHalf specR Rs2)) := by
        simp only [evalStackCfg, encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (ms_add (ms_add (raw_step_ER_0 _ _) (raw_step_DR_0 _ _)) (raw_step_AR_1 _ _)) (raw_step_DR_1 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 2) :: Rs2⟩) 5 Dir.left :=
        ⟨_, hms4, dir_ER_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, 2) :: Rs2⟩) 5 =
          some (evalStackCfg ⟨.mFL, push0nL 2 (push1nL 2 L), push0_1R Rs2⟩) := by
        have h := ms_add hms4 (raw_step_ER_1 _ _)
        simpa only [evalStackCfg, encL_push0nL, encL_push1nL, encR_push0_1R, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push0_1R Rs2, 5, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hstrictR⟩ := hu_push0_1R Rs2
      have huR' := hu_cons_pop (hu_cons_pop huR (.R1, 2)) (.R0, 0)
      rw [frameLenR_R0, frameLenR_R1] at huR'
      exact jblu_flip_RL rfl rfl (by omega) (hu_push0nL_2_push1nL_2 L) huR'
        (fun h => by cases h)
        (fun hp => by
          have hlt := hstrictR hp
          have hRne : Rs2 ≠ [] := by intro h0; subst h0; simp [push0_1R] at hlt
          simp only [effCushionL_eq]
          rw [bitLen_push0nL_2_push1nL_2, bitLen_push0_1R_ne hRne]
          simp [bitLen_cons, frameLenR_R0, frameLenR_R1]; omega)
        (by omega) (by omega) hdir
  | (.R0, 0) :: (.R1, d1 + 3) :: Rs2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0nL 2 (push1nL 2 L)) = true := validCanonL_push0nL 2 (validCanonL_push1nL 2 hvL)
      have hvcR : validCanonR (push0_1R ((.R1, d1) :: Rs2)) = true :=
        validCanonR_push0_1R (validCanonR_dec3_R1 (validCanonR_tail hvR))
      have hms4 : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, d1 + 3) :: Rs2⟩) 4 =
          some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{4}}>
            ((1 : Fin 2) >> encGuardedHalf specR ((.R1, d1) :: Rs2))) := by
        simp only [evalStackCfg, encR_R0, encR_R1]
        have heq : (([1] : List (Fin 2)) ^ (d1 + 3 + 1)) +> encGuardedHalf specR Rs2 =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d1 + 1)) +> encGuardedHalf specR Rs2) := by
          rw [show d1 + 3 + 1 = 3 + (d1 + 1) by omega, list_pow_add, append_assoc_lb]; rfl
        rw [heq]
        simpa only [list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using
          ms_add (ms_add (ms_add (raw_step_ER_0 _ _) (raw_step_DR_0 _ _)) (raw_step_AR_1 _ _)) (raw_step_DR_1 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, d1 + 3) :: Rs2⟩) 5 Dir.left :=
        ⟨_, hms4, dir_ER_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mER, L, (.R0, 0) :: (.R1, d1 + 3) :: Rs2⟩) 5 =
          some (evalStackCfg ⟨.mFL, push0nL 2 (push1nL 2 L), push0_1R ((.R1, d1) :: Rs2)⟩) := by
        have h := ms_add hms4 (raw_step_ER_1 _ _)
        simpa only [evalStackCfg, encL_push0nL, encL_push1nL, encR_push0_1R, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push0_1R ((.R1, d1) :: Rs2), 5, ?_, hms⟩
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_delta 3 d1 Rs2
      have huR' := hu_cons_pop huR (.R0, 0)
      rw [frameLenR_R0] at huR'
      exact jblu_flip_RL rfl rfl (by omega) (hu_push0nL_2_push1nL_2 L) huR'
        (fun h => by cases h)
        (fun _ => by
          simp only [effCushionL_eq]
          rw [bitLen_push0nL_2_push1nL_2, bitLen_push0_1R_ne (List.cons_ne_nil _ _)]
          simp [bitLen_cons, frameLenR_R0, frameLenR_R1]; omega)
        (by omega) (by omega) hdir

end BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD
