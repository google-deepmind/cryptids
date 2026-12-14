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
# Shard 2 (`SolutionPart2`) — 6-Mode Left-Facing Sweeps (`mBL`, `mCL`, `mFL`) & Halting Soundness
for `797:#794 / 608:#605` (`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`).

Owned by `w4-m794-sweep-b`. Guard-independent core importing ONLY `SolutionPart0`
(strict `SolutionPart0` star contract):
- Left-facing TM multi-step + `UnifiedJBLU` + `GSFinalStepDir` + canonicality soundness:
  `step_tm_mBL`, `step_tm_mCL`, `step_tm_mFL`.
- Bounded exit-gate halting soundness (`≤ 64` raw steps): `one_sided_word_stack_halt_sound`
  (uses ONLY `validCanonL` and `validCanonR`, zero DFA dependence).

Once `SolutionPart0` locks `guardSpec`, attach `evalOneSidedValid guardSpec s' = true`
preservation and `IsTrulyNowhereDenseFamily` here.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD

-- ============================================================================
-- Section 1: Private Raw-Step Primitives & Left-Facing Inductive Sweeps
-- ============================================================================

private lemma ms_zero (c : Cfg (Fin 2) (Fin 6)) : multiStep tm794 c 0 = some c := rfl

private lemma ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h₁ : multiStep tm794 c₁ m = some c₂)
    (h₂ : multiStep tm794 c₂ n = some c₃) :
    multiStep tm794 c₁ (m + n) = some c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  cases hm : (Option.bind · (step tm794))^[m] (some c₁) with
  | none => rw [hm] at h₁; cases h₁
  | some cx => rw [hm] at h₁; injection h₁ with hcx; subst hcx; exact h₂

private lemma raw_step_AR_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{0}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{1}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_AR_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{0}}> ((1 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{3}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_BR_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{1}}> ((0 : Fin 2) >> r)) 1 = some (l <{{2}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_BR_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (l {{1}}> ((1 : Fin 2) >> r)) 1 = some (l <{{1}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_BL_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((0 : Fin 2) >> l) <{{1}} r) 1 = some (l <{{2}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_BL_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((1 : Fin 2) >> l) <{{1}} r) 1 = some (l <{{1}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_CL_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((1 : Fin 2) >> l) <{{2}} r) 1 = some (l <{{3}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_DL_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((0 : Fin 2) >> l) <{{3}} r) 1 = some (((1 : Fin 2) >> l) {{0}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_DL_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((1 : Fin 2) >> l) <{{3}} r) 1 = some (((0 : Fin 2) >> l) {{4}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_EL_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((0 : Fin 2) >> l) <{{4}} r) 1 = some (((1 : Fin 2) >> l) {{3}}> r) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_EL_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((1 : Fin 2) >> l) <{{4}} r) 1 = some (l <{{5}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_FL_0 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((0 : Fin 2) >> l) <{{5}} r) 1 = some (l <{{4}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
private lemma raw_step_FL_1 (l r : ListBlank (Fin 2)) :
    multiStep tm794 (((1 : Fin 2) >> l) <{{5}} r) 1 = some (l <{{3}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, tm794, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private lemma raw_halt_CL_0 (l r : ListBlank (Fin 2)) :
    (step tm794 (((0 : Fin 2) >> l) <{{2}} r)).isNone = true := by
  simp [step, tm794, ListBlank.head_cons]

private lemma dir_AR_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (l {{0}}> ((1 : Fin 2) >> r)) = some Dir.right := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
private lemma dir_DL_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (((1 : Fin 2) >> l) <{{3}} r) = some Dir.right := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
private lemma dir_EL_0 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (((0 : Fin 2) >> l) <{{4}} r) = some Dir.right := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
private lemma dir_BL_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (((1 : Fin 2) >> l) <{{1}} r) = some Dir.left := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]
private lemma dir_EL_1 (l r : ListBlank (Fin 2)) :
    gsStepMoveDir tm794 (((1 : Fin 2) >> l) <{{4}} r) = some Dir.left := by
  simp [gsStepMoveDir, tm794, ListBlank.head_cons]

lemma sweep_mBL_1_p2 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep tm794 (((([1] : List (Fin 2)) ^ n) +> l) <{{1}} r) n =
        some (l <{{1}} ((([1] : List (Fin 2)) ^ n) +> r)) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ k ih =>
      intro l r
      have h1 := raw_step_BL_1 ((([1] : List (Fin 2)) ^ k) +> l) r
      have h2 := ih l ((1 : Fin 2) >> r)
      have h := ms_add h1 h2
      have hpow : (([1] : List (Fin 2)) ^ (k + 1)) +> r =
          (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> r) := by
        rw [list_pow_add ([1] : List (Fin 2)) k 1, list_pow_one, append_assoc_lb]; rfl
      rw [hpow, list_pow_succ_left, append_assoc_lb, show k + 1 = 1 + k by omega]
      exact h

lemma sweep_mFL_01_p2 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep tm794 (((([0, 1] : List (Fin 2)) ^ n) +> l) <{{5}} r) (2 * n) =
        some (l <{{5}} ((([0, 1] : List (Fin 2)) ^ n) +> r)) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ k ih =>
      intro l r
      have h1 : multiStep tm794 (((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> l)) <{{5}} r) 2 =
          some (((([0, 1] : List (Fin 2)) ^ k) +> l) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) :=
        ms_add (raw_step_FL_0 _ _) (raw_step_EL_1 _ _)
      have h2 := ih l ((0 : Fin 2) >> (1 : Fin 2) >> r)
      have h := ms_add h1 h2
      have hpow : (([0, 1] : List (Fin 2)) ^ (k + 1)) +> r =
          (([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> r) := by
        rw [list_pow_add ([0, 1] : List (Fin 2)) k 1, list_pow_one, append_assoc_lb]; rfl
      rw [hpow, show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_succ_left, append_assoc_lb]
      exact h

-- ============================================================================

private lemma sweep_mBL_1_dir (d : ℕ) (l r : ListBlank (Fin 2)) :
    GSFinalStepDir tm794 (((([1] : List (Fin 2)) ^ (d + 1)) +> l) <{{1}} r) (d + 1) Dir.left := by
  have heq : (([1] : List (Fin 2)) ^ (d + 1)) +> l = (([1] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> l) := by
    rw [list_pow_add ([1] : List (Fin 2)) d 1, list_pow_one, append_assoc_lb]; rfl
  rw [heq]
  exact ⟨((1 : Fin 2) >> l) <{{1}} ((([1] : List (Fin 2)) ^ d) +> r),
    sweep_mBL_1_p2 d ((1 : Fin 2) >> l) r, dir_BL_1 l _⟩

private lemma sweep_mFL_01_dir (d : ℕ) (l r : ListBlank (Fin 2)) :
    GSFinalStepDir tm794 (((([0, 1] : List (Fin 2)) ^ (d + 1)) +> l) <{{5}} r) (2 * (d + 1)) Dir.left := by
  have heq : (([0, 1] : List (Fin 2)) ^ (d + 1)) +> l =
      (([0, 1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (1 : Fin 2) >> l) := by
    rw [list_pow_add ([0, 1] : List (Fin 2)) d 1, list_pow_one, append_assoc_lb]; rfl
  rw [heq]
  have hprev : multiStep tm794 (((([0, 1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (1 : Fin 2) >> l)) <{{5}} r)
      (2 * d + 1) = some (((1 : Fin 2) >> l) <{{4}} ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> r))) := by
    exact ms_add (sweep_mFL_01_p2 d ((0 : Fin 2) >> (1 : Fin 2) >> l) r) (raw_step_FL_0 _ _)
  refine ⟨((1 : Fin 2) >> l) <{{4}} ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> r)), ?_, dir_EL_1 l _⟩
  simpa only [show 2 * (d + 1) - 1 = 2 * d + 1 by omega] using hprev

-- Section 2: Private `HalfUpdate` & `UnifiedJBLU` Helpers for `mBL` / `mCL` / `mFL`
-- ============================================================================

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


private lemma hu_active_L0_mEL (d d1 : ℕ) (Ls2 : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL ((.L0, d) :: (.L1, d1) :: Ls2)
        (push1nL 1 (push0nL d ((.L1, d1) :: Ls2))) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 3 := by
  match d with
  | 0 =>
      refine ⟨2, 1, false,
        Or.inr ⟨[(.L0, 0)], [], .L1, d1, d1 + 1, Ls2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp [bitLen_cons, bitLen_nil, frameLenL_L0, strideL_L1, bodyLenL_L1]
      · simp [bitLen_nil, strideL_L1, bodyLenL_L1]
      · have : ¬(d1 + 1 < d1) := by omega
        simp [this]
  | 1 =>
      cases d1 with
      | zero =>
          have h1 := hu_cons_push (hu_push01L 1 Ls2) (.L1, 0)
          have h2 := hu_cons_pop h1 (.L1, 0)
          have h3 := hu_cons_pop h2 (.L0, 1)
          rw [frameLenL_L0, frameLenL_L1] at h3
          have heq : push1nL 1 (push0nL 1 ((.L1, 0) :: Ls2)) = (.L1, 0) :: push01L 1 Ls2 := by
            cases Ls2 with
            | nil => rfl
            | cons r rest => rcases r with ⟨t, d0⟩; cases t <;> rfl
          refine ⟨4, 3, false, ?_, by omega, by omega⟩
          simpa [heq] using h3
      | succ d1' =>
          refine ⟨4, 3, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.L0, 1)], [(.L1, 0), (.L01, 0)], .L1, d1' + 1, d1', Ls2,
              rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, frameLenL_L0, strideL_L1, bodyLenL_L1]
          · simp [bitLen_cons, bitLen_nil, frameLenL_L1, frameLenL_L01, strideL_L1, bodyLenL_L1]
  | m + 2 =>
      refine ⟨2, 1, decide (m < m + 2 ∧ 2 ≤ m + 2),
        Or.inr ⟨[], [(.L1, 0)], .L0, m + 2, m, (.L1, d1) :: Ls2,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideL_L0, bodyLenL_L0]
      · simp [bitLen_cons, bitLen_nil, frameLenL_L1, strideL_L0, bodyLenL_L0]

-- Active-side `push0_1R ((.R1, d1) :: Rs2)` from `(.R1, d1 + 1) :: Rs2`

private lemma hu_active_L1_push0_delta (delta d : ℕ) (Ls : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL ((.L1, d + delta) :: Ls)
        (push0_1L ((.L1, d) :: Ls)) rd wr p ∧
      rd ≤ delta + 1 ∧ wr ≤ 2 := by
  cases d with
  | zero =>
      have h := hu_cons_pop (hu_push01L 1 Ls) (.L1, delta)
      rw [frameLenL_L1] at h
      exact ⟨delta + 1, 2, false, by simpa [push0_1L] using h, by omega, by omega⟩
  | succ d' =>
      refine ⟨delta + 1, 2, decide (d' < d' + 1 + delta ∧ 2 ≤ d' + 1 + delta),
        Or.inr ⟨[], [(.L01, 0)], .L1, d' + 1 + delta, d', Ls, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideL_L1, bodyLenL_L1]; omega
      · simp [bitLen_cons, bitLen_nil, frameLenL_L01, strideL_L1, bodyLenL_L1]; omega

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


private lemma hu_active_L0_push01_inc (d2 d1 : ℕ) (Ls2 : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL ((.L0, d2) :: (.L1, d1) :: Ls2)
        (push01L 1 (push0nL (d2 + 1) ((.L1, d1) :: Ls2))) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 5 := by
  cases d2 with
  | zero =>
      cases d1 with
      | zero =>
          have h1 := hu_cons_pop (hu_push01L 2 Ls2) (.L1, 0)
          have h2 := hu_cons_pop h1 (.L0, 0)
          rw [frameLenL_L0, frameLenL_L1] at h2
          have heq : push01L 1 (push0nL 1 ((.L1, 0) :: Ls2)) = push01L 2 Ls2 := by
            cases Ls2 with
            | nil => rfl
            | cons r rest => rcases r with ⟨t, d0⟩; cases t <;> rfl
          exact ⟨3, 4, false, by simpa [heq] using h2, by omega, by omega⟩
      | succ d1' =>
          refine ⟨3, 4, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.L0, 0)], [(.L01, 1)], .L1, d1' + 1, d1', Ls2, rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, frameLenL_L0, strideL_L1, bodyLenL_L1]
          · simp [bitLen_cons, bitLen_nil, frameLenL_L01, strideL_L1, bodyLenL_L1]
  | succ m =>
      refine ⟨1, 2, decide (m < m + 1 ∧ 2 ≤ m + 1),
        Or.inr ⟨[], [(.L01, 0)], .L0, m + 1, m, (.L1, d1) :: Ls2, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideL_L0, bodyLenL_L0]; try omega
      · simp [bitLen_cons, bitLen_nil, frameLenL_L01, strideL_L0, bodyLenL_L0]; try omega

private lemma hu_R0_mFL_push1nR2 (dR dR1 : ℕ) (Rs2 : List (TokR × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specR ((.R0, dR) :: (.R1, dR1) :: Rs2)
        (push1nR 2 (push0nR (dR + 1) ((.R1, dR1) :: Rs2))) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 5 := by
  cases dR with
  | zero =>
      cases dR1 with
      | zero =>
          have h1 := hu_cons_push (hu_push01R 1 Rs2) (.R1, 1)
          have h2 := hu_cons_pop h1 (.R1, 0)
          have h3 := hu_cons_pop h2 (.R0, 0)
          rw [frameLenR_R0, frameLenR_R1] at h3
          have heq : push1nR 2 (push0nR 1 ((.R1, 0) :: Rs2)) = (.R1, 1) :: push01R 1 Rs2 := by
            cases Rs2 with
            | nil => rfl
            | cons r rest => rcases r with ⟨t, d0⟩; cases t <;> rfl
          refine ⟨(0 + 2) + ((0 + 1) + 0), 2 + 2, false, ?_, by omega, by omega⟩
          rw [heq]; simpa [frameLenR_R1] using h3
      | succ d1' =>
          refine ⟨3, 4, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.R0, 0)], [(.R1, 1), (.R01, 0)], .R1, d1' + 1, d1', Rs2, rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, frameLenR_R0, strideR_R1, bodyLenR_R1]
          · simp [bitLen_cons, bitLen_nil, frameLenR_R1, frameLenR_R01, strideR_R1, bodyLenR_R1]
  | succ m =>
      refine ⟨1, 2, decide (m < m + 1 ∧ 2 ≤ m + 1),
        Or.inr ⟨[], [(.R1, 1)], .R0, m + 1, m, (.R1, dR1) :: Rs2, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R0, bodyLenR_R0]; try omega
      · simp [bitLen_cons, bitLen_nil, frameLenR_R1, strideR_R0, bodyLenR_R0]; try omega

-- Unified `StrictCounterProgress` constructors (ZERO mode cushions!)

private lemma validCanonL_dec_L1 {d : ℕ} {Ls : List (TokL × ℕ)} (h : validCanonL ((.L1, d + 1) :: Ls) = true) :
    validCanonL ((.L1, d) :: Ls) = true := by
  cases Ls with
  | nil => rfl
  | cons r rest => rcases r with ⟨t, d2⟩; cases t <;> (simp only [validCanonL] at h ⊢; exact h)

private lemma validCanonL_dec_L01 {d : ℕ} {Ls : List (TokL × ℕ)} (h : validCanonL ((.L01, d + 1) :: Ls) = true) :
    validCanonL ((.L01, d) :: Ls) = true := by
  cases Ls with
  | nil => rfl
  | cons r rest => rcases r with ⟨t, d2⟩; cases t <;> (simp only [validCanonL] at h ⊢; exact h)

private lemma validCanonR_dec_R01 {d : ℕ} {Rs : List (TokR × ℕ)} (h : validCanonR ((.R01, d + 1) :: Rs) = true) :
    validCanonR ((.R01, d) :: Rs) = true := by
  cases Rs with
  | nil => rfl
  | cons r rest => rcases r with ⟨t, d2⟩; cases t <;> (simp only [validCanonR] at h ⊢; exact h)


private lemma validCanonL_dec2_L1 {d : ℕ} {Ls : List (TokL × ℕ)} (h : validCanonL ((.L1, d + 2) :: Ls) = true) :
    validCanonL ((.L1, d) :: Ls) = true :=
  validCanonL_dec_L1 (validCanonL_dec_L1 h)

private lemma validCanonL_dec2_L01 {d : ℕ} {Ls : List (TokL × ℕ)} (h : validCanonL ((.L01, d + 2) :: Ls) = true) :
    validCanonL ((.L01, d) :: Ls) = true :=
  validCanonL_dec_L01 (validCanonL_dec_L01 h)





private lemma hu_active_L01_push0_1_push1n2 (delta d : ℕ) (Ls : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL ((.L01, d + delta) :: Ls)
        (push0_1L (push1nL 2 ((.L01, d) :: Ls))) rd wr p ∧
      rd ≤ 2 * delta ∧ wr ≤ 3 := by
  refine ⟨2 * delta, 3, decide (d < d + delta ∧ 2 ≤ d + delta),
    Or.inr ⟨[], [(.L01, 0), (.L1, 0)], .L01, d + delta, d, Ls, rfl, rfl, by decide, ?_, ?_, rfl⟩,
    by omega, by omega⟩
  · simp [bitLen_nil, strideL_L01, bodyLenL_L01]; try omega
  · simp [bitLen_cons, bitLen_nil, frameLenL_L01, frameLenL_L1, strideL_L01, bodyLenL_L01]; try omega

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


/-- Target step-progress bundle required by `HasOneSidedWordStackReduction`
    (plus unconditional `GSFinalStepDir` on every branch for `multiStep_preserves_dirInv`). -/
def StepProgress794_B (s s' : GuardedStackState StackMode TokL TokR) (k : ℕ) : Prop :=
  UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
    (gsEffCushionLen specL (modePfxL s.mode) s.L)
    (gsEffCushionLen specR (modePfxR s.mode) s.R)
    (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
    (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
    s.L s'.L s.R s'.R k ∧
  GSFinalStepDir tm794 (evalStackCfg s) k (if modeIsRight s'.mode then Dir.right else Dir.left)

private lemma headOkR_mFL_push01R_p2 (d : ℕ) (R : List (TokR × ℕ)) :
    headOkR .mFL (((push01R (d + 1) R).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d0⟩; cases t <;> rfl

private lemma headOkL_mDR0_push01L1 (L : List (TokL × ℕ)) :
    headOkL .mDR0 (((push01L 1 L).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases L with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private lemma jblu_same_L {s s' : GuardedStackState StackMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (huL : HalfUpdate specL s.L s'.L rdL wrL false)
    (huR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hgrowR : s'.R = [] ∨ guardedStackBitLen specR s.R ≤ guardedStackBitLen specR s'.R)
    (hstrictR : pR = true → guardedStackBitLen specR s.R < guardedStackBitLen specR s'.R)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k Dir.left) :
    StepProgress794_B s s' k := by
  have hcR : gsEffCushionLen specR (modePfxR s.mode) s.R = 0 := by cases s.mode <;> exact gsEffCushionLen_nilR _
  have hcR' : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0 := by cases s'.mode <;> exact gsEffCushionLen_nilR _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨⟨h1, _⟩, _⟩; cases h1
  · intro _; simp only [hm, Bool.false_eq_true, ↓reduceIte, hcR, hcR', Nat.zero_add]; exact ⟨hgrowR, trivial⟩
  · intro hp; cases hp
  · intro hp; rw [hcR, hcR']; simp only [Nat.zero_add]; exact Or.inl (hstrictR hp)
  · simp only [hm', Bool.false_eq_true, ↓reduceIte]; exact hdir

private lemma jblu_flip_LR_lr {s s' : GuardedStackState StackMode TokL TokR}
    {cL cL' k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = true)
    (hcL : gsEffCushionLen specL (modePfxL s.mode) s.L = cL)
    (hcL' : gsEffCushionLen specL (modePfxL s'.mode) s'.L = cL')
    (hk : 1 ≤ k)
    (huL : HalfUpdate specL s.L s'.L rdL wrL pL)
    (huR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hcons : pL = true →
      cL + guardedStackBitLen specL s.L + guardedStackBitLen specR s.R ≤
        cL' + guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R)
    (hstrictR : pR = true → guardedStackBitLen specR s.R < guardedStackBitLen specR s'.R)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hdir : GSFinalStepDir tm794 (evalStackCfg s) k Dir.right) :
    StepProgress794_B s s' k := by
  have hcR : gsEffCushionLen specR (modePfxR s.mode) s.R = 0 := by cases s.mode <;> exact gsEffCushionLen_nilR _
  have hcR' : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0 := by cases s'.mode <;> exact gsEffCushionLen_nilR _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨_, ⟨hpR, hnot⟩⟩
    rw [hcR, hcR'] at hnot; simp only [Nat.zero_add] at hnot
    exact hnot (hstrictR hpR)
  · intro heq; rw [hm, hm'] at heq; cases heq
  · intro hp
    rw [hcL, hcR, hcL', hcR']; simp only [Nat.add_zero]
    exact Or.inr ⟨hm, hm', hcons hp⟩
  · intro hp; rw [hcR, hcR']; simp only [Nat.zero_add]; exact Or.inl (hstrictR hp)
  · simp only [hm', ↓reduceIte]; exact hdir

-- ============================================================================
-- Section 3: 6-Mode Left-Facing Step Soundness (`mBL`, `mCL`, `mFL`) & Halting
-- ============================================================================

theorem step_tm_mBL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL L = true) (hvR : validCanonR R = true)
    (hs : stepStack ⟨.mBL, L, R⟩ = some s') :
    validCanonL s'.L = true ∧ validCanonR s'.R = true ∧
      headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      ∃ k, StepProgress794_B ⟨.mBL, L, R⟩ s' k ∧
        multiStep tm794 (evalStackCfg ⟨.mBL, L, R⟩) k = some (evalStackCfg s') := by
  match L with
  | [] => simp [stepStack] at hs
  | (.L1, d) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL Ls = true := validCanonL_tail hvL
      have hvcR : validCanonR (push1nR (d + 1) R) = true := validCanonR_push1nR (d + 1) hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, (.L1, d) :: Ls, R⟩) (d + 1) =
          some (evalStackCfg ⟨.mBL, Ls, push1nR (d + 1) R⟩) := by
        simp only [evalStackCfg, encL_L1, encR_push1nR]
        exact sweep_mBL_1_p2 (d + 1) (encGuardedHalf specL Ls) (encGuardedHalf specR R)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, (.L1, d) :: Ls, R⟩) (d + 1) Dir.left := by
        simpa only [evalStackCfg, encL_L1] using sweep_mBL_1_dir d (encGuardedHalf specL Ls) (encGuardedHalf specR R)
      refine ⟨hvcL, hvcR, rfl, rfl, d + 1, ?_, hms⟩
      exact jblu_same_L rfl rfl (by omega) (hu_pop_top specL [(.L1, d)] Ls)
        (hu_push1nR (d + 1) R)
        (Or.inr (by dsimp only; rw [bitLen_push1nR]; omega)) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenL_L1]; try omega) (by omega) hdir
  | (.L0, _) :: _ => simp [stepStack] at hs
  | (.L01, 1) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L (push1nL 2 Ls)) = true :=
        validCanonL_push0_1L (validCanonL_push1nL 2 (validCanonL_tail hvL))
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 1) :: Ls, R⟩) 3 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL Ls) {{0}}>
            ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01, list_pow_succ_left, append_assoc_lb, ListBlank.append]
        exact ms_add (ms_add (raw_step_BL_0 _ _) (raw_step_CL_1 _ _)) (raw_step_DL_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, (.L01, 1) :: Ls, R⟩) 4 Dir.right :=
        ⟨_, hms3, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 1) :: Ls, R⟩) 4 =
          some (evalStackCfg ⟨.mDR0, push0_1L (push1nL 2 Ls), push1nR 1 R⟩) := by
        have h := ms_add hms3 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encL_push1nL, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, headOkL_mDR0_push0_1L_push1nL2 Ls, rfl, 4, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L_push1nL_2 Ls
      have huL' := hu_cons_pop huL (.L01, 1)
      rw [frameLenL_L01] at huL'
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL' (hu_push1nR 1 R)
        (fun _ => by dsimp only; rw [bitLen_push0_1R_push1n2, bitLen_push1nR]; simp [bitLen_cons, frameLenL_L01]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, d + 2) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L (push1nL 2 ((.L01, d) :: Ls))) = true :=
        validCanonL_push0_1L (validCanonL_push1nL 2 (validCanonL_dec2_L01 hvL))
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, d + 2) :: Ls, R⟩) 3 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L01, d) :: Ls)) {{0}}>
            ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01]
        have heq : (([0, 1] : List (Fin 2)) ^ (d + 2 + 1)) +> encGuardedHalf specL Ls =
            (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls) := by
          rw [show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_add, append_assoc_lb]; rfl
        rw [heq]
        exact ms_add (ms_add (raw_step_BL_0 _ _) (raw_step_CL_1 _ _)) (raw_step_DL_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, (.L01, d + 2) :: Ls, R⟩) 4 Dir.right :=
        ⟨_, hms3, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, d + 2) :: Ls, R⟩) 4 =
          some (evalStackCfg ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d) :: Ls)), push1nR 1 R⟩) := by
        have h := ms_add hms3 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encL_push1nL, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, headOkL_mDR0_push0_1L_push1nL2 ((.L01, d) :: Ls), rfl, 4, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L01_push0_1_push1n2 2 d Ls
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL (hu_push1nR 1 R)
        (fun _ => by dsimp only; rw [bitLen_push0_1R_push1n2, bitLen_push1nR]; simp [bitLen_cons, frameLenL_L01]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, 0) :: [] =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL [(.L01, 0)] = true := rfl
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mBL, [(.L01, 0)], R⟩) 3 =
          some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01, encL_nil]
        have h12 := ms_add (raw_step_BL_0 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specR R)) (raw_step_CL_1 default _)
        have h3 := raw_step_DL_0 default ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)
        rw [zero_cons_default_lb] at h3
        exact ms_add h12 h3
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, [(.L01, 0)], R⟩) 4 Dir.right :=
        ⟨_, hms3, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, [(.L01, 0)], R⟩) 4 =
          some (evalStackCfg ⟨.mDR0, [(.L01, 0)], push1nR 1 R⟩) := by
        have h := ms_add hms3 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_L01, encL_nil, encR_push1nR, Nat.zero_add, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 4, ?_, hms⟩
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega)
        (hu_refl specL [(.L01, 0)]) (hu_push1nR 1 R)
        (fun h => by cases h) (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, 0) :: (.L1, 0) :: Ls2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L Ls2) = true := validCanonL_push0_1L (validCanonL_tail (validCanonL_tail hvL))
      have hvcR : validCanonR (push1nR 2 R) = true := validCanonR_push1nR 2 hvR
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L1, 0) :: Ls2, R⟩) 2 =
          some (((1 : Fin 2) >> encGuardedHalf specL Ls2) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01, encL_L1]
        exact ms_add (raw_step_BL_0 _ _) (raw_step_CL_1 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L1, 0) :: Ls2, R⟩) 3 Dir.right :=
        ⟨_, hms2, dir_DL_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L1, 0) :: Ls2, R⟩) 3 =
          some (evalStackCfg ⟨.mER, push0_1L Ls2, push1nR 2 R⟩) := by
        have h := ms_add hms2 (raw_step_DL_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L Ls2
      have huL' := hu_cons_pop (hu_cons_pop huL (.L1, 0)) (.L01, 0)
      rw [frameLenL_L01, frameLenL_L1] at huL'
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL' (hu_push1nR 2 R)
        (fun hp => by
          have hlt := hstrictL hp
          have hne : Ls2 ≠ [] := by intro h0; subst h0; simp [push0_1L] at hlt
          rw [bitLen_push0_1L_ne hne, bitLen_push1nR]; simp [bitLen_cons, frameLenL_L01, frameLenL_L1]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, 0) :: (.L1, d2 + 1) :: Ls2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L ((.L1, d2) :: Ls2)) = true :=
        validCanonL_push0_1L (validCanonL_dec_L1 (validCanonL_tail hvL))
      have hvcR : validCanonR (push1nR 2 R) = true := validCanonR_push1nR 2 hvR
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L1, d2 + 1) :: Ls2, R⟩) 2 =
          some (((1 : Fin 2) >> encGuardedHalf specL ((.L1, d2) :: Ls2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01, encL_L1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
        exact ms_add (raw_step_BL_0 _ _) (raw_step_CL_1 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L1, d2 + 1) :: Ls2, R⟩) 3 Dir.right :=
        ⟨_, hms2, dir_DL_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L1, d2 + 1) :: Ls2, R⟩) 3 =
          some (evalStackCfg ⟨.mER, push0_1L ((.L1, d2) :: Ls2), push1nR 2 R⟩) := by
        have h := ms_add hms2 (raw_step_DL_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L1_push0_delta 1 d2 Ls2
      have huL' := hu_cons_pop huL (.L01, 0)
      rw [frameLenL_L01] at huL'
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL' (hu_push1nR 2 R)
        (fun _ => by dsimp only; rw [bitLen_push0_1L_ne (List.cons_ne_nil _ _), bitLen_push1nR]; simp [bitLen_cons, frameLenL_L01, frameLenL_L1]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, 0) :: (.L0, d2) :: Ls2 =>
      simp [stepStack] at hs; subst hs
      obtain ⟨d1, Ls3, rfl, _⟩ := validCanonL_of_L0_cons (validCanonL_tail hvL)
      have hvcL : validCanonL (push01L 1 (push0nL (d2 + 1) ((.L1, d1) :: Ls3))) = true :=
        validCanonL_push01L 1 (validCanonL_push0nL (d2 + 1) (validCanonL_tail (validCanonL_tail hvL)))
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have heqL : encGuardedHalf specL ((.L0, d2) :: (.L1, d1) :: Ls3) =
          (0 : Fin 2) >> encGuardedHalf specL (push0nL (d2 + 1) ((.L1, d1) :: Ls3)) := by
        rw [encL_L0, encL_push0nL, list_pow_succ_left, append_assoc_lb]; rfl
      have hms3 : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L0, d2) :: (.L1, d1) :: Ls3, R⟩) 3 =
          some (((1 : Fin 2) >> encGuardedHalf specL (push0nL (d2 + 1) ((.L1, d1) :: Ls3))) {{0}}>
            ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01, heqL]
        exact ms_add (ms_add (raw_step_BL_0 _ _) (raw_step_CL_1 _ _)) (raw_step_DL_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L0, d2) :: (.L1, d1) :: Ls3, R⟩) 4 Dir.right :=
        ⟨_, hms3, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mBL, (.L01, 0) :: (.L0, d2) :: (.L1, d1) :: Ls3, R⟩) 4 =
          some (evalStackCfg ⟨.mDR0, push01L 1 (push0nL (d2 + 1) ((.L1, d1) :: Ls3)), push1nR 1 R⟩) := by
        have h := ms_add hms3 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push01L, encR_push1nR, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, headOkL_mDR0_push01L1 _, rfl, 4, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L0_push01_inc d2 d1 Ls3
      have huL' := hu_cons_pop huL (.L01, 0)
      rw [frameLenL_L01] at huL'
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL' (hu_push1nR 1 R)
        (fun _ => by dsimp only; rw [bitLen_push01L, bitLen_push0nL, bitLen_push1nR]; simp [bitLen_cons, frameLenL_L01, frameLenL_L0]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, 0) :: (.L01, _) :: _ => simp [stepStack] at hs

theorem step_tm_mCL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL L = true) (hvR : validCanonR R = true)
    (hs : stepStack ⟨.mCL, L, R⟩ = some s') :
    validCanonL s'.L = true ∧ validCanonR s'.R = true ∧
      headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      ∃ k, StepProgress794_B ⟨.mCL, L, R⟩ s' k ∧
        multiStep tm794 (evalStackCfg ⟨.mCL, L, R⟩) k = some (evalStackCfg s') := by
  match L with
  | [] =>
      simp [stepStack] at hs; subst hs
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mCL, [], R⟩) 2 =
          some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_nil]
        have h2 := raw_step_DL_0 default ((1 : Fin 2) >> encGuardedHalf specR R)
        rw [zero_cons_default_lb] at h2
        exact ms_add (raw_step_CL_1 default _) h2
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mCL, [], R⟩) 3 Dir.right :=
        ⟨_, hms2, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mCL, [], R⟩) 3 =
          some (evalStackCfg ⟨.mDR0, [(.L01, 0)], R⟩) := by
        have h := ms_add hms2 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_L01, encL_nil, Nat.zero_add, list_pow_one, ListBlank.append] using h
      refine ⟨rfl, hvR, rfl, rfl, 3, ?_, hms⟩
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_oneL _) (gsEffCushionLen_nilL _) (by omega)
        (hu_push_top specL [(.L01, 0)] []) (hu_refl specR R)
        (fun h => by cases h) (fun h => by cases h) (by omega)
        (by simp [bitLen_cons, bitLen_nil, frameLenL_L01]) hdir
  | (.L1, 0) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L Ls) = true := validCanonL_push0_1L (validCanonL_tail hvL)
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have h1 : multiStep tm794 (evalStackCfg ⟨.mCL, (.L1, 0) :: Ls, R⟩) 1 =
          some (((1 : Fin 2) >> encGuardedHalf specL Ls) <{{3}} ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L1]
        exact raw_step_CL_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mCL, (.L1, 0) :: Ls, R⟩) 2 Dir.right :=
        ⟨_, h1, dir_DL_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mCL, (.L1, 0) :: Ls, R⟩) 2 =
          some (evalStackCfg ⟨.mER, push0_1L Ls, push1nR 1 R⟩) := by
        have h := ms_add h1 (raw_step_DL_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push1nR, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L Ls
      have huL' := hu_cons_pop huL (.L1, 0)
      rw [frameLenL_L1] at huL'
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_oneL _) (gsEffCushionLen_nilL _) (by omega) huL' (hu_push1nR 1 R)
        (fun hp => by
          have hlt := hstrictL hp
          have hne : Ls ≠ [] := by intro h0; subst h0; simp [push0_1L] at hlt
          rw [bitLen_push0_1L_ne hne, bitLen_push1nR]; simp [bitLen_cons, frameLenL_L1]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L1, d + 1) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L ((.L1, d) :: Ls)) = true :=
        validCanonL_push0_1L (validCanonL_dec_L1 hvL)
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have h1 : multiStep tm794 (evalStackCfg ⟨.mCL, (.L1, d + 1) :: Ls, R⟩) 1 =
          some (((1 : Fin 2) >> encGuardedHalf specL ((.L1, d) :: Ls)) <{{3}} ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L1, list_pow_succ_left, append_assoc_lb, ListBlank.append]
        exact raw_step_CL_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mCL, (.L1, d + 1) :: Ls, R⟩) 2 Dir.right :=
        ⟨_, h1, dir_DL_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mCL, (.L1, d + 1) :: Ls, R⟩) 2 =
          some (evalStackCfg ⟨.mER, push0_1L ((.L1, d) :: Ls), push1nR 1 R⟩) := by
        have h := ms_add h1 (raw_step_DL_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push1nR, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L1_push0_delta 1 d Ls
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_oneL _) (gsEffCushionLen_nilL _) (by omega) huL (hu_push1nR 1 R)
        (fun _ => by dsimp only; rw [bitLen_push0_1L_ne (List.cons_ne_nil _ _), bitLen_push1nR]; simp [bitLen_cons, frameLenL_L1]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L0, d2) :: Ls2 =>
      simp [stepStack] at hs; subst hs
      obtain ⟨d1, Ls3, rfl, _⟩ := validCanonL_of_L0_cons hvL
      have hvcL : validCanonL (push01L 1 (push0nL (d2 + 1) ((.L1, d1) :: Ls3))) = true :=
        validCanonL_push01L 1 (validCanonL_push0nL (d2 + 1) (validCanonL_tail hvL))
      have heqL : encGuardedHalf specL ((.L0, d2) :: (.L1, d1) :: Ls3) =
          (0 : Fin 2) >> encGuardedHalf specL (push0nL (d2 + 1) ((.L1, d1) :: Ls3)) := by
        rw [encL_L0, encL_push0nL, list_pow_succ_left, append_assoc_lb]; rfl
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mCL, (.L0, d2) :: (.L1, d1) :: Ls3, R⟩) 2 =
          some (((1 : Fin 2) >> encGuardedHalf specL (push0nL (d2 + 1) ((.L1, d1) :: Ls3))) {{0}}>
            ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, heqL]
        exact ms_add (raw_step_CL_1 _ _) (raw_step_DL_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mCL, (.L0, d2) :: (.L1, d1) :: Ls3, R⟩) 3 Dir.right :=
        ⟨_, hms2, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mCL, (.L0, d2) :: (.L1, d1) :: Ls3, R⟩) 3 =
          some (evalStackCfg ⟨.mDR0, push01L 1 (push0nL (d2 + 1) ((.L1, d1) :: Ls3)), R⟩) := by
        have h := ms_add hms2 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push01L, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvR, headOkL_mDR0_push01L1 _, rfl, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L0_push01_inc d2 d1 Ls3
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_oneL _) (gsEffCushionLen_nilL _) (by omega) huL (hu_refl specR R)
        (fun _ => by dsimp only; rw [bitLen_push01L, bitLen_push0nL]; simp [bitLen_cons, frameLenL_L0]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, 0) :: Ls2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L (push1nL 2 Ls2)) = true :=
        validCanonL_push0_1L (validCanonL_push1nL 2 (validCanonL_tail hvL))
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mCL, (.L01, 0) :: Ls2, R⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL Ls2) {{0}}>
            ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01]
        exact ms_add (raw_step_CL_1 _ _) (raw_step_DL_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mCL, (.L01, 0) :: Ls2, R⟩) 3 Dir.right :=
        ⟨_, hms2, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mCL, (.L01, 0) :: Ls2, R⟩) 3 =
          some (evalStackCfg ⟨.mDR0, push0_1L (push1nL 2 Ls2), R⟩) := by
        have h := ms_add hms2 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encL_push1nL, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvR, headOkL_mDR0_push0_1L_push1nL2 Ls2, rfl, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L_push1nL_2 Ls2
      have huL' := hu_cons_pop huL (.L01, 0)
      rw [frameLenL_L01] at huL'
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_oneL _) (gsEffCushionLen_nilL _) (by omega) huL' (hu_refl specR R)
        (fun _ => by dsimp only; rw [bitLen_push0_1R_push1n2]; simp [bitLen_cons, frameLenL_L01]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, d2 + 1) :: Ls2 =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L (push1nL 2 ((.L01, d2) :: Ls2))) = true :=
        validCanonL_push0_1L (validCanonL_push1nL 2 (validCanonL_dec_L01 hvL))
      have hms2 : multiStep tm794 (evalStackCfg ⟨.mCL, (.L01, d2 + 1) :: Ls2, R⟩) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L01, d2) :: Ls2)) {{0}}>
            ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L01, list_pow_succ_left, append_assoc_lb, ListBlank.append]
        exact ms_add (raw_step_CL_1 _ _) (raw_step_DL_0 _ _)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mCL, (.L01, d2 + 1) :: Ls2, R⟩) 3 Dir.right :=
        ⟨_, hms2, dir_AR_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mCL, (.L01, d2 + 1) :: Ls2, R⟩) 3 =
          some (evalStackCfg ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d2) :: Ls2)), R⟩) := by
        have h := ms_add hms2 (raw_step_AR_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encL_push1nL, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
      refine ⟨hvcL, hvR, headOkL_mDR0_push0_1L_push1nL2 ((.L01, d2) :: Ls2), rfl, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L01_push0_1_push1n2 1 d2 Ls2
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_oneL _) (gsEffCushionLen_nilL _) (by omega) huL (hu_refl specR R)
        (fun _ => by dsimp only; rw [bitLen_push0_1R_push1n2]; simp [bitLen_cons, frameLenL_L01]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir

private lemma encL_starts_zero_of_valid {Ls : List (TokL × ℕ)} (hv : validCanonL ((.L1, 0) :: Ls) = true) :
    ∃ l', encGuardedHalf specL Ls = (0 : Fin 2) >> l' := by
  cases Ls with
  | nil => exact ⟨default, zero_cons_default_lb.symm⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => simp [validCanonL] at hv
      | L0 => exact ⟨(([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL rest, by rw [encL_L0, list_pow_succ_left, append_assoc_lb]; rfl⟩
      | L01 => exact ⟨(1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specL rest), by rw [encL_L01, list_pow_succ_left, append_assoc_lb]; rfl⟩

private lemma raw_mFL_10_R0 (l' r' : ListBlank (Fin 2)) :
    multiStep tm794 (((1 : Fin 2) >> (0 : Fin 2) >> l') <{{5}} ((0 : Fin 2) >> r')) 5 =
      some (((1 : Fin 2) >> l') <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> r')) := by
  have h1 := raw_step_FL_1 ((0 : Fin 2) >> l') ((0 : Fin 2) >> r')
  have h2 := raw_step_DL_0 l' ((0 : Fin 2) >> (0 : Fin 2) >> r')
  have h3 := raw_step_AR_0 ((1 : Fin 2) >> l') ((0 : Fin 2) >> r')
  have h4 := raw_step_BR_0 ((1 : Fin 2) >> (1 : Fin 2) >> l') r'
  have h5 := raw_step_CL_1 ((1 : Fin 2) >> l') ((1 : Fin 2) >> r')
  exact ms_add (ms_add (ms_add (ms_add h1 h2) h3) h4) h5

private lemma hu_active_L0_push0n (d d1 : ℕ) (Ls2 : List (TokL × ℕ)) :
    ∃ rdL wrL pL,
      HalfUpdate specL ((.L0, d) :: (.L1, d1) :: Ls2)
        (push0nL d ((.L1, d1) :: Ls2)) rdL wrL pL ∧
      rdL ≤ 4 ∧ wrL ≤ 2 := by
  match d with
  | 0 =>
      refine ⟨2, 0, false, ?_, by omega, by omega⟩
      refine Or.inl ⟨[(.L0, 0)], [], (.L1, d1) :: Ls2, rfl, rfl, ?_, rfl, rfl⟩
      simp [bitLen_cons, bitLen_nil, frameLenL_L0]
  | 1 =>
      match d1 with
      | 0 =>
          match Ls2 with
          | [] =>
              refine ⟨4, 2, false, ?_, by omega, by omega⟩
              refine Or.inl ⟨[(.L0, 1), (.L1, 0)], [(.L01, 0)], [], rfl, rfl, ?_, ?_, rfl⟩
              · simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]
              · simp [bitLen_cons, bitLen_nil, frameLenL_L01]
          | (.L01, d3) :: Ls3 =>
              refine ⟨4, 2, false, ?_, by omega, by omega⟩
              refine Or.inr ⟨[(.L0, 1), (.L1, 0)], [], .L01, d3, d3 + 1, Ls3, rfl, ?_, by decide, ?_, ?_, ?_⟩
              · simp [push0nL, push0_1L, push01L]
              · simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1, strideL_L01, bodyLenL_L01]
              · simp [bitLen_nil, strideL_L01, bodyLenL_L01]
              · simp
          | (.L0, d3) :: Ls3 =>
              refine ⟨4, 2, false, ?_, by omega, by omega⟩
              refine Or.inl ⟨[(.L0, 1), (.L1, 0)], [(.L01, 0)], (.L0, d3) :: Ls3, rfl, rfl, ?_, ?_, rfl⟩
              · simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]
              · simp [bitLen_cons, bitLen_nil, frameLenL_L01]
          | (.L1, d3) :: Ls3 =>
              refine ⟨4, 2, false, ?_, by omega, by omega⟩
              refine Or.inl ⟨[(.L0, 1), (.L1, 0)], [(.L01, 0)], (.L1, d3) :: Ls3, rfl, rfl, ?_, ?_, rfl⟩
              · simp [bitLen_cons, bitLen_nil, frameLenL_L0, frameLenL_L1]
              · simp [bitLen_cons, bitLen_nil, frameLenL_L01]
      | d1' + 1 =>
          refine ⟨4, 2, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1), ?_, by omega, by omega⟩
          refine Or.inr ⟨[(.L0, 1)], [(.L01, 0)], .L1, d1' + 1, d1', Ls2, rfl, rfl, by decide, ?_, ?_, rfl⟩
          · simp [bitLen_cons, bitLen_nil, frameLenL_L0, strideL_L1, bodyLenL_L1]
          · simp [bitLen_cons, bitLen_nil, frameLenL_L01, strideL_L1, bodyLenL_L1]
  | m + 2 =>
      refine ⟨2, 0, decide (m < m + 2 ∧ 2 ≤ m + 2), ?_, by omega, by omega⟩
      refine Or.inr ⟨[], [], .L0, m + 2, m, (.L1, d1) :: Ls2, rfl, rfl, by decide, ?_, ?_, rfl⟩
      · simp [bitLen_nil, strideL_L0, bodyLenL_L0]
      · simp [bitLen_nil, strideL_L0, bodyLenL_L0]

theorem step_tm_mFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validCanonL L = true) (hvR : validCanonR R = true)
    (hRne : ∀ d Ls, L = (.L1, d + 1) :: Ls → R ≠ [])
    (hR_not_R1 : ∀ d Rs, R ≠ (.R1, d) :: Rs)
    (hs : stepStack ⟨.mFL, L, R⟩ = some s') :
    validCanonL s'.L = true ∧ validCanonR s'.R = true ∧
      headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      ∃ k, StepProgress794_B ⟨.mFL, L, R⟩ s' k ∧
        multiStep tm794 (evalStackCfg ⟨.mFL, L, R⟩) k = some (evalStackCfg s') := by
  match L with
  | [] =>
      simp [stepStack] at hs; subst hs
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have h1 : multiStep tm794 (evalStackCfg ⟨.mFL, [], R⟩) 1 =
          some (default <{{4}} ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_nil]
        have h := raw_step_FL_0 default (encGuardedHalf specR R)
        rw [zero_cons_default_lb] at h; exact h
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, [], R⟩) 2 Dir.right :=
        ⟨_, h1, by have h := dir_EL_0 default ((1 : Fin 2) >> encGuardedHalf specR R); rw [zero_cons_default_lb] at h; exact h⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mFL, [], R⟩) 2 =
          some (evalStackCfg ⟨.mDR1, [], push1nR 1 R⟩) := by
        have h2 := raw_step_EL_0 default ((1 : Fin 2) >> encGuardedHalf specR R)
        rw [zero_cons_default_lb] at h2
        have h := ms_add h1 h2
        simpa only [evalStackCfg, encL_nil, encR_push1nR, list_pow_one, ListBlank.append] using h
      refine ⟨rfl, hvcR, rfl, rfl, 2, ?_, hms⟩
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_oneL _) (by omega)
        (hu_refl specL []) (hu_push1nR 1 R)
        (fun h => by cases h) (fun h => by cases h) (by omega) (by omega) hdir
  | (.L01, d) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL Ls = true := validCanonL_tail hvL
      have hvcR : validCanonR (push01R (d + 1) R) = true := validCanonR_push01R (d + 1) hvR
      have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L01, d) :: Ls, R⟩) (2 * (d + 1)) =
          some (evalStackCfg ⟨.mFL, Ls, push01R (d + 1) R⟩) := by
        simp only [evalStackCfg, encL_L01, encR_push01R]
        exact sweep_mFL_01_p2 (d + 1) (encGuardedHalf specL Ls) (encGuardedHalf specR R)
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L01, d) :: Ls, R⟩) (2 * (d + 1)) Dir.left := by
        simpa only [evalStackCfg, encL_L01] using sweep_mFL_01_dir d (encGuardedHalf specL Ls) (encGuardedHalf specR R)
      refine ⟨hvcL, hvcR, rfl, headOkR_mFL_push01R_p2 d R, 2 * (d + 1), ?_, hms⟩
      exact jblu_same_L rfl rfl (by omega) (hu_pop_top specL [(.L01, d)] Ls)
        (hu_push01R (d + 1) R)
        (Or.inr (by dsimp only; rw [bitLen_push01R]; omega)) (fun h => by cases h)
        (by simp [bitLen_cons, bitLen_nil, frameLenL_L01]; try omega) (by omega) hdir
  | (.L0, d) :: Ls =>
      simp [stepStack] at hs; subst hs
      obtain ⟨d1, Ls2, rfl, _⟩ := validCanonL_of_L0_cons hvL
      have hvcL : validCanonL (push0nL d ((.L1, d1) :: Ls2)) = true :=
        validCanonL_push0nL d (validCanonL_tail hvL)
      have hvcR : validCanonR (push1nR 1 R) = true := validCanonR_push1nR 1 hvR
      have heqL : encGuardedHalf specL ((.L0, d) :: (.L1, d1) :: Ls2) =
          (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (push0nL d ((.L1, d1) :: Ls2)) := by
        rw [encL_L0, encL_push0nL, show d + 2 = 2 + d by omega, list_pow_add, append_assoc_lb]; rfl
      have h1 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L0, d) :: (.L1, d1) :: Ls2, R⟩) 1 =
          some (((0 : Fin 2) >> encGuardedHalf specL (push0nL d ((.L1, d1) :: Ls2))) <{{4}}
            ((1 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, heqL]; exact raw_step_FL_0 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L0, d) :: (.L1, d1) :: Ls2, R⟩) 2 Dir.right :=
        ⟨_, h1, dir_EL_0 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L0, d) :: (.L1, d1) :: Ls2, R⟩) 2 =
          some (evalStackCfg ⟨.mDR1, push0nL d ((.L1, d1) :: Ls2), push1nR 1 R⟩) := by
        have h := ms_add h1 (raw_step_EL_0 _ _)
        simpa only [evalStackCfg, encR_push1nR, list_pow_one, ListBlank.append] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L0_push0n d d1 Ls2
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_oneL _) (by omega) huL (hu_push1nR 1 R)
        (fun _ => by dsimp only; rw [bitLen_push0nL, bitLen_push1nR]; simp [bitLen_cons, frameLenL_L0]; omega)
        (fun h => by cases h) (by omega) (by omega) hdir
  | (.L1, 1) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L Ls) = true := validCanonL_push0_1L (validCanonL_tail hvL)
      have hvcR : validCanonR (push0_1R R) = true := validCanonR_push0_1R hvR
      have h1 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 1) :: Ls, R⟩) 1 =
          some (((1 : Fin 2) >> encGuardedHalf specL Ls) <{{3}} ((0 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L1, list_pow_succ_left, append_assoc_lb, ListBlank.append]
        exact raw_step_FL_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L1, 1) :: Ls, R⟩) 2 Dir.right :=
        ⟨_, h1, dir_DL_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 1) :: Ls, R⟩) 2 =
          some (evalStackCfg ⟨.mER, push0_1L Ls, push0_1R R⟩) := by
        have h := ms_add h1 (raw_step_DL_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push0_1R] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hstrictL⟩ := hu_push0_1L Ls
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hstrictR⟩ := hu_push0_1R R
      have huL' := hu_cons_pop huL (.L1, 1)
      rw [frameLenL_L1] at huL'
      have hRne : R ≠ [] := hRne _ _ rfl
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL' huR
        (fun hp => by
          have hlt := hstrictL hp
          have hLne : Ls ≠ [] := by intro h0; subst h0; simp [push0_1L] at hlt
          dsimp only; rw [bitLen_push0_1L_ne hLne, bitLen_push0_1R_ne hRne, bitLen_cons, frameLenL_L1]; omega)
        (fun hp => hstrictR hp) (by omega) (by omega) hdir
  | (.L1, d + 2) :: Ls =>
      simp [stepStack] at hs; subst hs
      have hvcL : validCanonL (push0_1L ((.L1, d) :: Ls)) = true :=
        validCanonL_push0_1L (validCanonL_dec2_L1 hvL)
      have hvcR : validCanonR (push0_1R R) = true := validCanonR_push0_1R hvR
      have h1 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, d + 2) :: Ls, R⟩) 1 =
          some (((1 : Fin 2) >> encGuardedHalf specL ((.L1, d) :: Ls)) <{{3}} ((0 : Fin 2) >> encGuardedHalf specR R)) := by
        simp only [evalStackCfg, encL_L1]
        have heq : (([1] : List (Fin 2)) ^ (d + 2 + 1)) +> encGuardedHalf specL Ls =
            (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls) := by
          rw [show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_add, append_assoc_lb]; rfl
        rw [heq]; exact raw_step_FL_1 _ _
      have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L1, d + 2) :: Ls, R⟩) 2 Dir.right :=
        ⟨_, h1, dir_DL_1 _ _⟩
      have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, d + 2) :: Ls, R⟩) 2 =
          some (evalStackCfg ⟨.mER, push0_1L ((.L1, d) :: Ls), push0_1R R⟩) := by
        have h := ms_add h1 (raw_step_DL_1 _ _)
        simpa only [evalStackCfg, encL_push0_1L, encR_push0_1R] using h
      refine ⟨hvcL, hvcR, rfl, rfl, 2, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L1_push0_delta 2 d Ls
      obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hstrictR⟩ := hu_push0_1R R
      have hRne : R ≠ [] := hRne _ _ rfl
      exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega) huL huR
        (fun _ => by
          dsimp only; rw [bitLen_push0_1L_ne (List.cons_ne_nil _ _), bitLen_push0_1R_ne hRne]
          simp [bitLen_cons, frameLenL_L1]; omega)
        (fun hp => hstrictR hp) (by omega) (by omega) hdir
  | (.L1, 0) :: Ls =>
      match R with
      | [] =>
          simp [stepStack] at hs; subst hs
          obtain ⟨l', hl'⟩ := encL_starts_zero_of_valid hvL
          have hvcL : validCanonL Ls = true := validCanonL_tail hvL
          have hvcR : validCanonR [(.R1, 1)] = true := rfl
          have hms5 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, []⟩) 5 =
              some (((1 : Fin 2) >> l') <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
            simp only [evalStackCfg, encL_L1, encR_nil, hl']
            have h := raw_mFL_10_R0 l' default
            rw [zero_cons_default_lb] at h; exact h
          have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, []⟩) 6 Dir.right :=
            ⟨_, hms5, dir_DL_1 _ _⟩
          have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, []⟩) 6 =
              some (evalStackCfg ⟨.mER, Ls, [(.R1, 1)]⟩) := by
            have h := ms_add hms5 (raw_step_DL_1 _ _)
            simpa only [evalStackCfg, hl', encR_R1, encR_nil, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
          refine ⟨hvcL, hvcR, rfl, rfl, 6, ?_, hms⟩
          exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega)
            (hu_pop_top specL [(.L1, 0)] Ls) (hu_push_top specR [(.R1, 1)] [])
            (fun h => by cases h) (fun h => by cases h)
            (by simp [bitLen_cons, bitLen_nil, frameLenL_L1])
            (by simp [bitLen_cons, bitLen_nil, frameLenR_R1]) hdir
      | (.R0, dR) :: Rs =>
          simp [stepStack] at hs; subst hs
          obtain ⟨l', hl'⟩ := encL_starts_zero_of_valid hvL
          obtain ⟨dR1, Rs2, rfl, _⟩ := validCanonR_of_R0_cons hvR
          have hvcL : validCanonL Ls = true := validCanonL_tail hvL
          have hvcR : validCanonR (push1nR 2 (push0nR (dR + 1) ((.R1, dR1) :: Rs2))) = true :=
            validCanonR_push1nR 2 (validCanonR_push0nR (dR + 1) (validCanonR_tail hvR))
          have heqR : encGuardedHalf specR ((.R0, dR) :: (.R1, dR1) :: Rs2) =
              (0 : Fin 2) >> encGuardedHalf specR (push0nR (dR + 1) ((.R1, dR1) :: Rs2)) := by
            rw [encR_R0, encR_push0nR, list_pow_succ_left, append_assoc_lb]; rfl
          have hms5 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R0, dR) :: (.R1, dR1) :: Rs2⟩) 5 =
              some (((1 : Fin 2) >> l') <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (push0nR (dR + 1) ((.R1, dR1) :: Rs2)))) := by
            simp only [evalStackCfg, encL_L1, hl', heqR]
            exact raw_mFL_10_R0 _ _
          have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R0, dR) :: (.R1, dR1) :: Rs2⟩) 6 Dir.right :=
            ⟨_, hms5, dir_DL_1 _ _⟩
          have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R0, dR) :: (.R1, dR1) :: Rs2⟩) 6 =
              some (evalStackCfg ⟨.mER, Ls, push1nR 2 (push0nR (dR + 1) ((.R1, dR1) :: Rs2))⟩) := by
            have h := ms_add hms5 (raw_step_DL_1 _ _)
            simpa only [evalStackCfg, hl', encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
          refine ⟨hvcL, hvcR, rfl, rfl, 6, ?_, hms⟩
          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_R0_mFL_push1nR2 dR dR1 Rs2
          exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega)
            (hu_pop_top specL [(.L1, 0)] Ls) huR
            (fun h => by cases h)
            (fun _ => by dsimp only; rw [bitLen_push1nR, bitLen_push0nR]; simp [bitLen_cons, frameLenR_R0]; omega)
            (by simp [bitLen_cons, bitLen_nil, frameLenL_L1]; try omega) (by omega) hdir
      | (.R01, 0) :: Rs =>
          simp [stepStack] at hs; subst hs
          obtain ⟨l', hl'⟩ := encL_starts_zero_of_valid hvL
          have hvcL : validCanonL Ls = true := validCanonL_tail hvL
          have hvcR : validCanonR (push1nR 3 Rs) = true := validCanonR_push1nR 3 (validCanonR_tail hvR)
          have hms5 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R01, 0) :: Rs⟩) 5 =
              some (((1 : Fin 2) >> l') <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR Rs)) := by
            simp only [evalStackCfg, encL_L1, encR_R01, hl']
            exact raw_mFL_10_R0 _ _
          have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R01, 0) :: Rs⟩) 6 Dir.right :=
            ⟨_, hms5, dir_DL_1 _ _⟩
          have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R01, 0) :: Rs⟩) 6 =
              some (evalStackCfg ⟨.mER, Ls, push1nR 3 Rs⟩) := by
            have h := ms_add hms5 (raw_step_DL_1 _ _)
            simpa only [evalStackCfg, hl', encR_push1nR, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
          refine ⟨hvcL, hvcR, rfl, rfl, 6, ?_, hms⟩
          have huR := hu_cons_pop (hu_push1nR 3 Rs) (.R01, 0)
          rw [frameLenR_R01] at huR
          exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega)
            (hu_pop_top specL [(.L1, 0)] Ls) huR
            (fun h => by cases h) (fun h => by cases h)
            (by simp [bitLen_cons, bitLen_nil, frameLenL_L1]) (by omega) hdir
      | (.R01, dR + 1) :: Rs =>
          simp [stepStack] at hs; subst hs
          obtain ⟨l', hl'⟩ := encL_starts_zero_of_valid hvL
          have hvcL : validCanonL Ls = true := validCanonL_tail hvL
          have hvcR : validCanonR ((.R1, 2) :: (.R01, dR) :: Rs) = true := by
            simp [validCanonR, validCanonR_dec_R01 hvR]
          have hms5 : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R01, dR + 1) :: Rs⟩) 5 =
              some (((1 : Fin 2) >> l') <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R01, dR) :: Rs))) := by
            simp only [evalStackCfg, encL_L1, encR_R01, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append, hl']
            exact raw_mFL_10_R0 _ _
          have hdir : GSFinalStepDir tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R01, dR + 1) :: Rs⟩) 6 Dir.right :=
            ⟨_, hms5, dir_DL_1 _ _⟩
          have hms : multiStep tm794 (evalStackCfg ⟨.mFL, (.L1, 0) :: Ls, (.R01, dR + 1) :: Rs⟩) 6 =
              some (evalStackCfg ⟨.mER, Ls, (.R1, 2) :: (.R01, dR) :: Rs⟩) := by
            have h := ms_add hms5 (raw_step_DL_1 _ _)
            simpa only [evalStackCfg, hl', encR_R1, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append] using h
          refine ⟨hvcL, hvcR, rfl, rfl, 6, ?_, hms⟩
          have huR : HalfUpdate specR ((.R01, dR + 1) :: Rs) ((.R1, 2) :: (.R01, dR) :: Rs)
              2 3 (decide (dR < dR + 1 ∧ 2 ≤ dR + 1)) := by
            refine Or.inr ⟨[], [(.R1, 2)], .R01, dR + 1, dR, Rs, rfl, rfl, by decide, ?_, ?_, rfl⟩
            · simp [bitLen_nil, strideR_R01, bodyLenR_R01]
            · simp [bitLen_cons, bitLen_nil, frameLenR_R1, strideR_R01, bodyLenR_R01]
          exact jblu_flip_LR_lr rfl rfl (gsEffCushionLen_nilL _) (gsEffCushionLen_nilL _) (by omega)
            (hu_pop_top specL [(.L1, 0)] Ls) huR
            (fun h => by cases h)
            (fun _ => by simp [bitLen_cons, frameLenR_R01, frameLenR_R1]; try omega)
            (by simp [bitLen_cons, bitLen_nil, frameLenL_L1]) (by omega) hdir
      | (.R1, dR) :: Rs => exact absurd rfl (hR_not_R1 dR Rs)

theorem one_sided_word_stack_halt_sound_core :
    ∀ s : GuardedStackState StackMode TokL TokR,
      validCanonL s.L = true → validCanonR s.R = true →
      (s.mode = .mFL → ∀ d Rs, s.R ≠ (.R1, d) :: Rs) →
      stepStack s = none →
      ∃ n_h cfg_h, n_h ≤ 64 ∧
        multiStep tm794 (evalStackCfg s) n_h = some cfg_h ∧
        (step tm794 cfg_h).isNone = true := by
  intro s hvL hvR hFL_noR1 hnone
  rcases s with ⟨m, L, R⟩
  cases m with
  | mDR0 =>
      match R with
      | [] => simp [stepStack] at hnone
      | (.R01, _) :: _ => simp [stepStack] at hnone
      | (.R1, 0) :: _ => simp [stepStack] at hnone
      | (.R1, 1) :: _ => simp [stepStack] at hnone
      | (.R1, _ + 2) :: _ => simp [stepStack] at hnone
      | (.R0, _ + 1) :: _ => simp [stepStack] at hnone
      | (.R0, 0) :: [] => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R01, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R1, _) :: _ => simp [stepStack] at hnone
  | mDR1 =>
      match R with
      | [] => simp [stepStack] at hnone
      | (.R01, _) :: _ => simp [stepStack] at hnone
      | (.R1, 0) :: _ => simp [stepStack] at hnone
      | (.R1, 1) :: _ => simp [stepStack] at hnone
      | (.R1, _ + 2) :: _ => simp [stepStack] at hnone
      | (.R0, _ + 1) :: _ => simp [stepStack] at hnone
      | (.R0, 0) :: [] => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R01, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R1, _) :: _ => simp [stepStack] at hnone
  | mER =>
      match R with
      | [] => simp [stepStack] at hnone
      | (.R01, _) :: _ => simp [stepStack] at hnone
      | (.R1, 0) :: _ => simp [stepStack] at hnone
      | (.R1, _ + 1) :: _ => simp [stepStack] at hnone
      | (.R0, _ + 2) :: _ => simp [stepStack] at hnone
      | (.R0, 1) :: [] => simp [validCanonR] at hvR
      | (.R0, 1) :: (.R0, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 1) :: (.R01, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 1) :: (.R1, _) :: _ => simp [stepStack] at hnone
      | (.R0, 0) :: [] => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R0, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R01, _) :: _ => simp [validCanonR] at hvR
      | (.R0, 0) :: (.R1, 0) :: _ => simp [stepStack] at hnone
      | (.R0, 0) :: (.R1, 1) :: _ => simp [stepStack] at hnone
      | (.R0, 0) :: (.R1, 2) :: _ => simp [stepStack] at hnone
      | (.R0, 0) :: (.R1, _ + 3) :: _ => simp [stepStack] at hnone
  | mBL =>
      match L with
      | [] =>
          refine ⟨1, default <{{2}} ((1 : Fin 2) >> encGuardedHalf specR R), by decide, ?_, ?_⟩
          · simp only [evalStackCfg, encL_nil]
            have h := raw_step_BL_0 default (encGuardedHalf specR R)
            rw [zero_cons_default_lb] at h; exact h
          · have h := raw_halt_CL_0 default ((1 : Fin 2) >> encGuardedHalf specR R)
            rw [zero_cons_default_lb] at h; exact h
      | (.L1, _) :: _ => simp [stepStack] at hnone
      | (.L01, 1) :: _ => simp [stepStack] at hnone
      | (.L01, _ + 2) :: _ => simp [stepStack] at hnone
      | (.L01, 0) :: [] => simp [stepStack] at hnone
      | (.L01, 0) :: (.L1, 0) :: _ => simp [stepStack] at hnone
      | (.L01, 0) :: (.L1, _ + 1) :: _ => simp [stepStack] at hnone
      | (.L01, 0) :: (.L0, _) :: _ => simp [stepStack] at hnone
      | (.L01, 0) :: (.L01, _) :: _ => simp [validCanonL] at hvL
      | (.L0, d) :: Ls =>
          refine ⟨1, _, by decide, ?_, raw_halt_CL_0 ((([0] : List (Fin 2)) ^ d) +> encGuardedHalf specL Ls) ((1 : Fin 2) >> encGuardedHalf specR R)⟩
          simp only [evalStackCfg, encL_L0, show d + 2 = 2 + d by omega, list_pow_add, append_assoc_lb]
          exact raw_step_BL_0 _ _
  | mCL =>
      match L with
      | [] => simp [stepStack] at hnone
      | (.L1, 0) :: _ => simp [stepStack] at hnone
      | (.L1, _ + 1) :: _ => simp [stepStack] at hnone
      | (.L0, _) :: _ => simp [stepStack] at hnone
      | (.L01, 0) :: _ => simp [stepStack] at hnone
      | (.L01, _ + 1) :: _ => simp [stepStack] at hnone
  | mFL =>
      match L with
      | [] => simp [stepStack] at hnone
      | (.L01, _) :: _ => simp [stepStack] at hnone
      | (.L0, _) :: _ => simp [stepStack] at hnone
      | (.L1, 1) :: _ => simp [stepStack] at hnone
      | (.L1, _ + 2) :: _ => simp [stepStack] at hnone
      | (.L1, 0) :: _ =>
          match R with
          | [] => simp [stepStack] at hnone
          | (.R0, _) :: _ => simp [stepStack] at hnone
          | (.R01, 0) :: _ => simp [stepStack] at hnone
          | (.R01, _ + 1) :: _ => simp [stepStack] at hnone
          | (.R1, dR) :: Rs => exact absurd rfl (hFL_noR1 rfl dR Rs)

end BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD
