/- 
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` — `has_transducer_reduction` (`HasTransducerReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Seven head modes of Holdout `#294` (`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`). -/
inductive TransducerMode where
  | mD
  | mD1
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Left half-tape word-stack alphabet (`kraftSum = 31 < 32`):
    `Z0 = [1]`, `Z1 = [0, 1]`, `Z2 = [0, 0, 1]`, `Z3 = [0, 0, 0, 1]`, `Z4 = [0, 0, 0, 0, 1]`. -/
inductive TokL where
  | Z0
  | Z1
  | Z2
  | Z3
  | Z4
deriving DecidableEq, Repr

/-- Right half-tape word-stack alphabet (`kraftSum = 9 < 32`):
    `L2 = [0, 1]`, `L5 = [0, 1, 1, 0, 1]`. -/
inductive TokR where
  | L2
  | L5
deriving DecidableEq, Repr

@[simp] def baseL : List (Fin 2) := []
@[simp] def baseR : List (Fin 2) := []

@[simp]
def wordL : TokL → List (Fin 2)
  | .Z0 => [1]
  | .Z1 => [0, 1]
  | .Z2 => [0, 0, 1]
  | .Z3 => [0, 0, 0, 1]
  | .Z4 => [0, 0, 0, 0, 1]

@[simp]
def wordR : TokR → List (Fin 2)
  | .L2 => [0, 1]
  | .L5 => [0, 1, 1, 0, 1]

@[simp]
def encLeft : List TokL → zB
  | [] => baseL +> default
  | t :: L => wordL t +> encLeft L

@[simp]
def encRight : List TokR → zB
  | [] => baseR +> default
  | t :: R => wordR t +> encRight R

theorem encLeft_non_surjective :
    ∃ t : zB, ∀ s : List TokL, encLeft s ≠ t := by
  refine ⟨(0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, fun s h => ?_⟩
  cases s with
  | nil =>
    have h1 : (encLeft []).tail.tail.tail.tail.tail.head =
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.tail.tail.tail.head :=
      congrArg (fun x => x.tail.tail.tail.tail.tail.head) h
    simp only [encLeft, baseL, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
    revert h1; decide
  | cons t tl =>
    cases t with
    | Z0 =>
      have h1 : (encLeft (.Z0 :: tl)).head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).head :=
        congrArg ListBlank.head h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z1 =>
      have h1 : (encLeft (.Z1 :: tl)).tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.head :=
        congrArg (fun x => x.tail.head) h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z2 =>
      have h1 : (encLeft (.Z2 :: tl)).tail.tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.head :=
        congrArg (fun x => x.tail.tail.head) h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z3 =>
      have h1 : (encLeft (.Z3 :: tl)).tail.tail.tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.tail.head :=
        congrArg (fun x => x.tail.tail.tail.head) h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z4 =>
      have h1 : (encLeft (.Z4 :: tl)).tail.tail.tail.tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.tail.tail.head :=
        congrArg (fun x => x.tail.tail.tail.tail.head) h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide

theorem encRight_non_surjective :
    ∃ t : zB, ∀ s : List TokR, encRight s ≠ t := by
  refine ⟨(1 : Fin 2) >> default, fun s h => ?_⟩
  cases s with
  | nil =>
    have h1 : (encRight []).head = ((1 : Fin 2) >> default).head := congrArg ListBlank.head h
    simp only [encRight, baseR, ListBlank.append, ListBlank.head_cons, default_head] at h1
    revert h1; decide
  | cons t tl =>
    cases t with
    | L2 =>
      have h1 : (encRight (.L2 :: tl)).head = ((1 : Fin 2) >> default).head :=
        congrArg ListBlank.head h
      simp only [encRight, wordR, ListBlank.append, ListBlank.head_cons, default_head] at h1
      revert h1; decide
    | L5 =>
      have h1 : (encRight (.L5 :: tl)).head = ((1 : Fin 2) >> default).head :=
        congrArg ListBlank.head h
      simp only [encRight, wordR, ListBlank.append, ListBlank.head_cons, default_head] at h1
      revert h1; decide

@[simp]
def evalTransducerCfg : TransducerMode → List TokL → List TokR → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0, 1]) (encRight R))
  | .mD1, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.id [1, 0, 1]) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0, 1, 0, 1]) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id [0, 0, 1, 0, 1]) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id [1, 0, 1, 1, 0, 1]) (encRight R))
  | .mAL, L, R => (applyView (.id [0]) (encLeft L)) {{4}}> (applyView (.id []) (encRight R))
  | .mCL, L, R => (applyView (.id [0, 0, 1]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))

def IsInTransducerSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalTransducerCfg m L R

theorem valid_transducer_modes : IsValidTransducerModes encLeft encRight evalTransducerCfg := by
  intro m
  cases m with
  | mD => exact ⟨2, .id [], .id [0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mD1 => exact ⟨3, .id [], .id [1, 0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mAR => exact ⟨4, .id [], .id [0, 1, 0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mCR => exact ⟨1, .id [], .id [0, 0, 1, 0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mBR => exact ⟨0, .id [], .id [1, 0, 1, 1, 0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mAL => exact ⟨4, .id [0], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | mCL => exact ⟨1, .id [0, 0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩

@[simp]
def stepMacro : TransducerMode → List TokL → List TokR → Option (TransducerMode × List TokL × List TokR)
  | .mD, [], R => some (.mD1, [], R)
  | .mD, .Z0 :: L, R => some (.mAL, L, .L2 :: R)
  | .mD, [.Z1], R => some (.mAL, [], .L2 :: .L2 :: R)
  | .mD, .Z1 :: .Z0 :: L, R => some (.mD1, .Z0 :: .Z0 :: L, R)
  | .mD, .Z1 :: .Z1 :: L, R => some (.mAL, .Z0 :: L, .L2 :: .L2 :: R)
  | .mD, .Z1 :: .Z2 :: L, R => some (.mAL, .Z1 :: L, .L2 :: .L2 :: R)
  | .mD, .Z1 :: .Z3 :: L, R => some (.mAL, .Z2 :: L, .L2 :: .L2 :: R)
  | .mD, .Z1 :: .Z4 :: L, R => some (.mAL, .Z3 :: L, .L2 :: .L2 :: R)
  | .mD, .Z2 :: L, R => some (.mAR, .Z0 :: L, R)
  | .mD, .Z3 :: L, R => some (.mAR, .Z1 :: L, R)
  | .mD, .Z4 :: L, R => some (.mAR, .Z2 :: L, R)
  | .mD1, [], R => some (.mAR, [], R)
  | .mD1, [.Z0], R => some (.mAL, [], .L2 :: .L2 :: R)
  | .mD1, .Z0 :: .Z0 :: _, _ => none
  | .mD1, .Z0 :: .Z1 :: L, R => some (.mAL, .Z0 :: L, .L2 :: .L2 :: R)
  | .mD1, .Z0 :: .Z2 :: L, R => some (.mAL, .Z1 :: L, .L2 :: .L2 :: R)
  | .mD1, .Z0 :: .Z3 :: L, R => some (.mAL, .Z2 :: L, .L2 :: .L2 :: R)
  | .mD1, .Z0 :: .Z4 :: L, R => some (.mAL, .Z3 :: L, .L2 :: .L2 :: R)
  | .mD1, .Z1 :: L, R => some (.mAR, .Z0 :: L, R)
  | .mD1, .Z2 :: L, R => some (.mAR, .Z1 :: L, R)
  | .mD1, .Z3 :: L, R => some (.mAR, .Z2 :: L, R)
  | .mD1, .Z4 :: L, R => some (.mAR, .Z3 :: L, R)
  | .mAR, [], R => some (.mAL, [.Z2], .L2 :: R)
  | .mAR, .Z0 :: L, R => some (.mCR, L, R)
  | .mAR, .Z1 :: L, R => some (.mD, L, .L2 :: .L2 :: R)
  | .mAR, .Z2 :: L, R => some (.mAL, .Z2 :: .Z0 :: L, .L2 :: R)
  | .mAR, .Z3 :: L, R => some (.mAL, .Z2 :: .Z1 :: L, .L2 :: R)
  | .mAR, .Z4 :: L, R => some (.mAL, .Z2 :: .Z2 :: L, .L2 :: R)
  | .mCR, [], R => some (.mAR, [], .L2 :: R)
  | .mCR, .Z0 :: L, R => some (.mBR, L, R)
  | .mCR, .Z1 :: L, R => some (.mAR, .Z0 :: L, .L2 :: R)
  | .mCR, .Z2 :: L, R => some (.mAR, .Z1 :: L, .L2 :: R)
  | .mCR, .Z3 :: L, R => some (.mAR, .Z2 :: L, .L2 :: R)
  | .mCR, .Z4 :: L, R => some (.mAR, .Z3 :: L, .L2 :: R)
  | .mBR, [], R => some (.mAR, [.Z2], R)
  | .mBR, .Z0 :: L, R => some (.mD, L, .L5 :: R)
  | .mBR, .Z1 :: L, R => some (.mAR, .Z2 :: .Z0 :: L, R)
  | .mBR, .Z2 :: L, R => some (.mAR, .Z2 :: .Z1 :: L, R)
  | .mBR, .Z3 :: L, R => some (.mAR, .Z2 :: .Z2 :: L, R)
  | .mBR, .Z4 :: L, R => some (.mAR, .Z2 :: .Z3 :: L, R)
  | .mAL, L, [] => some (.mD, L, [.L2])
  | .mAL, L, .L2 :: R => some (.mCL, L, R)
  | .mAL, L, .L5 :: R => some (.mAL, .Z4 :: L, R)
  | .mCL, L, [] => some (.mAL, .Z2 :: .Z0 :: L, [])
  | .mCL, L, .L2 :: R => some (.mAL, .Z3 :: L, R)
  | .mCL, L, .L5 :: R => some (.mAR, .Z3 :: L, R)

theorem stepMacro_none_iff (m : TransducerMode) (L : List TokL) (R : List TokR) :
    stepMacro m L R = none ↔
      (m = .mD1 ∧ ∃ t₂ L', t₂ ∈ ([.Z0] : List TokL) ∧ L = .Z0 :: t₂ :: L') := by
  cases m <;> cases L with
  | nil => cases R <;> (try cases ‹TokR›) <;> simp [stepMacro]
  | cons t₁ L₁ =>
    cases t₁ <;> cases L₁ with
    | nil => cases R <;> (try cases ‹TokR›) <;> simp [stepMacro]
    | cons t₂ L₂ =>
      cases t₂ <;> cases R <;> (try cases ‹TokR›) <;> simp [stepMacro]

theorem init_reaches_transducer_system :
    (init []) [target_tm]⊢⁺ evalTransducerCfg .mD [] [] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (R : List TokR) :
    (evalTransducerCfg .mD [] R) [target_tm]⊢⁺ evalTransducerCfg .mD1 [] R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_nil (R : List TokR) :
    (evalTransducerCfg .mD [.Z1] R) [target_tm]⊢⁺ evalTransducerCfg .mAL [] (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z1 :: .Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD1 (.Z0 :: .Z0 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z1 :: .Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z0 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z1 :: .Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z1 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z1 :: .Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z1 :: .Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z3 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z0 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z1 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_nil (R : List TokR) :
    (evalTransducerCfg .mD1 [] R) [target_tm]⊢⁺ evalTransducerCfg .mAR [] R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z0 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z1 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z3 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_singleton (R : List TokR) :
    (evalTransducerCfg .mD1 [.Z0] R) [target_tm]⊢⁺ evalTransducerCfg .mAL [] (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z0 :: .Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z0 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z0 :: .Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z1 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z0 :: .Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 (.Z0 :: .Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z3 :: L) (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (R : List TokR) :
    (evalTransducerCfg .mAR [] R) [target_tm]⊢⁺ evalTransducerCfg .mAL [.Z2] (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mCR L R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L2 :: .L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z0 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z1 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z2 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil (R : List TokR) :
    (evalTransducerCfg .mCR [] R) [target_tm]⊢⁺ evalTransducerCfg .mAR [] (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mBR L R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z0 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z1 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z3 :: L) (.L2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil (R : List TokR) :
    (evalTransducerCfg .mBR [] R) [target_tm]⊢⁺ evalTransducerCfg .mAR [.Z2] R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L5 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z0 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z1 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z2 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z3 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (L : List TokL) :
    (evalTransducerCfg .mAL L []) [target_tm]⊢⁺ evalTransducerCfg .mD L [.L2] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL L (.L2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mCL L R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L5 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL L (.L5 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z4 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil (L : List TokL) :
    (evalTransducerCfg .mCL L []) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z0 :: L) [] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCL L (.L2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z3 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L5 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCL L (.L5 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z3 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z0_halts (L' : List TokL) (R : List TokR) :
    ∃ cfg_h, ((evalTransducerCfg .mD1 ((.Z0 :: [.Z0]) ++ L') R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalTransducerCfg .mD1 ((.Z0 :: [.Z0]) ++ L') R) [target_tm]⊢⁺
      (((1 : Fin 2) >> encLeft L') <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRight R)) := by
    simp only [List.cons_append, List.nil_append, evalTransducerCfg, applyView, encLeft, encRight,
      baseL, baseR, wordL, wordR, ListBlank.append, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem transducer_step_sound (m : TransducerMode) (L : List TokL) (R : List TokR)
    (m' : TransducerMode) (L' : List TokL) (R' : List TokR)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalTransducerCfg m L R) [target_tm]⊢⁺ evalTransducerCfg m' L' R' := by
  cases m with
  | mD =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil R
    | cons lt ls =>
      cases lt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z0 ls R
      | Z1 =>
        cases ls with
        | nil => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_nil R
        | cons lt2 ls2 =>
          cases lt2 with
          | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z0 ls2 R
          | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z1 ls2 R
          | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z2 ls2 R
          | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z3 ls2 R
          | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z4 ls2 R
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z2 ls R
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z3 ls R
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z4 ls R
  | mD1 =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_nil R
    | cons lt ls =>
      cases lt with
      | Z0 =>
        cases ls with
        | nil => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_singleton R
        | cons lt2 ls2 =>
          cases lt2 with
          | Z0 => simp [stepMacro] at h
          | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z1 ls2 R
          | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z2 ls2 R
          | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z3 ls2 R
          | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z4 ls2 R
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z1 ls R
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z2 ls R
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z3 ls R
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z4 ls R
  | mAR =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil R
    | cons lt ls =>
      cases lt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z0 ls R
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z1 ls R
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z2 ls R
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z3 ls R
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z4 ls R
  | mCR =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil R
    | cons lt ls =>
      cases lt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z0 ls R
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z1 ls R
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z2 ls R
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z3 ls R
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z4 ls R
  | mBR =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil R
    | cons lt ls =>
      cases lt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z0 ls R
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z1 ls R
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z2 ls R
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z3 ls R
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z4 ls R
  | mAL =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil L
    | cons rt rs =>
      cases rt with
      | L2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_L2 L rs
      | L5 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_L5 L rs
  | mCL =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil L
    | cons rt rs =>
      cases rt with
      | L2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L2 L rs
      | L5 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L5 L rs

theorem replicate_append_cons {α : Type*} (k : ℕ) (x : α) (xs : List α) :
    List.replicate k x ++ (x :: xs) = List.replicate (k + 1) x ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem step_mD_Z3_to_mD (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L2 :: .L2 :: R) :=
  stepPlus_trans (step_mD_Z3 L R) (step_mAR_Z1 L R)

theorem step_mAL_L2_L2_to_mAL (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL L (.L2 :: .L2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z3 :: L) R :=
  stepPlus_trans (step_mAL_L2 L (.L2 :: R)) (step_mCL_L2 L R)

theorem sweep_left_to_right (n : ℕ) (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD (List.replicate (1 * (n + 1)) .Z3 ++ L) R) [target_tm]⊢⁺
      evalTransducerCfg .mD L (List.replicate (2 * (n + 1)) .L2 ++ R) := by
  induction n generalizing L R with
  | zero => exact step_mD_Z3_to_mD L R
  | succ n ih =>
    have h1 := step_mD_Z3_to_mD (List.replicate (1 * (n + 1)) .Z3 ++ L) R
    have h2 := ih L (.L2 :: .L2 :: R)
    rw [replicate_append_cons (2 * (n + 1)) .L2 (.L2 :: R),
        replicate_append_cons (2 * (n + 1) + 1) .L2 R] at h2
    exact stepPlus_trans h1 h2

theorem sweep_right_to_left (n : ℕ) (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL L (List.replicate (2 * (n + 1)) .L2 ++ R)) [target_tm]⊢⁺
      evalTransducerCfg .mAL (List.replicate (1 * (n + 1)) .Z3 ++ L) R := by
  induction n generalizing L R with
  | zero => exact step_mAL_L2_L2_to_mAL L R
  | succ n ih =>
    have h1 := step_mAL_L2_L2_to_mAL L (List.replicate (2 * (n + 1)) .L2 ++ R)
    have h2 := ih (.Z3 :: L) R
    rw [replicate_append_cons (1 * (n + 1)) .Z3 L] at h2
    exact stepPlus_trans h1 h2

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_transducer_reduction_tm : HasTransducerReduction target_tm := by
  exact ⟨TransducerMode, TokL, TokR, baseL, baseR, wordL, wordR,
    encLeft, encRight, evalTransducerCfg, stepMacro, IsInTransducerSystem,
    ⟨[.mD, .mD1, .mAR, .mCR, .mBR, .mAL, .mCL], by decide, by decide, fun m => by cases m <;> simp⟩,
    ⟨[.Z0, .Z1, .Z2, .Z3, .Z4], 5, by decide, by decide, by decide, by decide, by decide,
     fun t => by cases t <;> simp, fun t => by cases t <;> decide, by decide⟩,
    ⟨[.L2, .L5], 5, by decide, by decide, by decide, by decide, by decide,
     fun t => by cases t <;> simp, fun t => by cases t <;> decide, by decide⟩,
    by decide, by decide,
    Or.inr (fun t => by cases t <;> decide),
    ⟨.Z1, by decide, (1 : Fin 2), by decide, by decide⟩,
    ⟨.L2, by decide, (1 : Fin 2), by decide, by decide⟩,
    rfl,
    fun _ _ => rfl,
    rfl,
    fun _ _ => rfl,
    encLeft_non_surjective,
    encRight_non_surjective,
    valid_transducer_modes,
    fun _ => Iff.rfl,
    transducer_step_sound,
    .mD, [], [],
    by decide,
    init_reaches_transducer_system,
    ⟨512, _, _, _, by decide, by decide, rfl, by decide⟩,
    (fun m => match m with
      | .mD => ⟨0, _, _, by decide, rfl⟩
      | .mD1 => ⟨1, _, _, by decide, rfl⟩
      | .mAR => ⟨2, _, _, by decide, rfl⟩
      | .mAL => ⟨3, _, _, by decide, rfl⟩
      | .mCL => ⟨4, _, _, by decide, rfl⟩
      | .mCR => ⟨8, _, _, by decide, rfl⟩
      | .mBR => ⟨9, _, _, by decide, rfl⟩),
    (fun t => match t with
      | .Z2 => ⟨3, _, _, _, by decide, rfl, by decide⟩
      | .Z0 => ⟨5, _, _, _, by decide, rfl, by decide⟩
      | .Z1 => ⟨10, _, _, _, by decide, rfl, by decide⟩
      | .Z3 => ⟨13, _, _, _, by decide, rfl, by decide⟩
      | .Z4 => ⟨185, _, _, _, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .L2 => ⟨3, _, _, _, by decide, rfl, by decide⟩
      | .L5 => ⟨34, _, _, _, by decide, rfl, by decide⟩),
    Or.inl ⟨.mD1, .Z0, [.Z0], by decide, by decide,
      fun _ => rfl,
      stepMacro_none_iff,
      (fun t₂ ht₂ R => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₂
        subst ht₂
        exact step_mD1_Z0_Z0_halts [] R),
      (fun t₂ ht₂ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₂
        subst ht₂
        exact ⟨[], by decide, step_mD1_Z0_Z0_halts⟩)⟩,
    ⟨.mD, .mAL, .Z3, .Z3, .L2, .L2, 1, 2, 2, 1,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide,
     Or.inl (by decide),
     Or.inr (Or.inr (Or.inl (by decide))),
     ⟨26, _, _, by decide, rfl, rfl⟩,
     ⟨21, _, _, by decide, rfl, rfl⟩,
     sweep_left_to_right, sweep_right_to_left⟩⟩

end BusyBeaver.M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0REHHH
