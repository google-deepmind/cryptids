/- 
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` — `has_transducer_reduction` (`HasTransducerReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Seven head modes of Holdout `#137` (`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`). -/
inductive TransducerMode where
  | mD
  | mD1
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq, Repr

/-- Left half-tape word-stack alphabet (`kraftSum = 9 < 32`):
    `L2 = [0, 1]`, `L5 = [0, 1, 1, 0, 1]`. -/
inductive TokL where
  | L2
  | L5
deriving DecidableEq, Repr

/-- Right half-tape word-stack alphabet (`kraftSum = 31 < 32`):
    `Z0 = [1]`, `Z1 = [0, 1]`, `Z2 = [0, 0, 1]`, `Z3 = [0, 0, 0, 1]`, `Z4 = [0, 0, 0, 0, 1]`. -/
inductive TokR where
  | Z0
  | Z1
  | Z2
  | Z3
  | Z4
deriving DecidableEq, Repr

@[simp] def baseL : List (Fin 2) := []
@[simp] def baseR : List (Fin 2) := []

@[simp]
def wordL : TokL → List (Fin 2)
  | .L2 => [0, 1]
  | .L5 => [0, 1, 1, 0, 1]

@[simp]
def wordR : TokR → List (Fin 2)
  | .Z0 => [1]
  | .Z1 => [0, 1]
  | .Z2 => [0, 0, 1]
  | .Z3 => [0, 0, 0, 1]
  | .Z4 => [0, 0, 0, 0, 1]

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
  refine ⟨(1 : Fin 2) >> default, fun s h => ?_⟩
  cases s with
  | nil =>
    have h1 : (encLeft []).head = ((1 : Fin 2) >> default).head := congrArg ListBlank.head h
    simp only [encLeft, baseL, ListBlank.append, ListBlank.head_cons, default_head] at h1
    revert h1; decide
  | cons t tl =>
    cases t with
    | L2 =>
      have h1 : (encLeft (.L2 :: tl)).head = ((1 : Fin 2) >> default).head :=
        congrArg ListBlank.head h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.head_cons, default_head] at h1
      revert h1; decide
    | L5 =>
      have h1 : (encLeft (.L5 :: tl)).head = ((1 : Fin 2) >> default).head :=
        congrArg ListBlank.head h
      simp only [encLeft, wordL, ListBlank.append, ListBlank.head_cons, default_head] at h1
      revert h1; decide

theorem encRight_non_surjective :
    ∃ t : zB, ∀ s : List TokR, encRight s ≠ t := by
  refine ⟨(0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default, fun s h => ?_⟩
  cases s with
  | nil =>
    have h1 : (encRight []).tail.tail.tail.tail.tail.head =
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.tail.tail.tail.head :=
      congrArg (fun x => x.tail.tail.tail.tail.tail.head) h
    simp only [encRight, baseR, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
    revert h1; decide
  | cons t tl =>
    cases t with
    | Z0 =>
      have h1 : (encRight (.Z0 :: tl)).head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).head :=
        congrArg ListBlank.head h
      simp only [encRight, wordR, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z1 =>
      have h1 : (encRight (.Z1 :: tl)).tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.head :=
        congrArg (fun x => x.tail.head) h
      simp only [encRight, wordR, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z2 =>
      have h1 : (encRight (.Z2 :: tl)).tail.tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.head :=
        congrArg (fun x => x.tail.tail.head) h
      simp only [encRight, wordR, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z3 =>
      have h1 : (encRight (.Z3 :: tl)).tail.tail.tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.tail.head :=
        congrArg (fun x => x.tail.tail.tail.head) h
      simp only [encRight, wordR, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide
    | Z4 =>
      have h1 : (encRight (.Z4 :: tl)).tail.tail.tail.tail.head =
          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default).tail.tail.tail.tail.head :=
        congrArg (fun x => x.tail.tail.tail.tail.head) h
      simp only [encRight, wordR, ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at h1
      revert h1; decide

@[simp]
def evalTransducerCfg : TransducerMode → List TokL → List TokR → Cfg (Fin 2) (Fin 6)
  | .mD, L, R => (applyView (.id [0, 1]) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mD1, L, R => (applyView (.id [1, 0, 1]) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id [0, 1, 0, 1]) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id [0, 0, 1, 0, 1]) (encLeft L)) {{4}}> (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id [1, 0, 1, 1, 0, 1]) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0]) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0, 0, 1]) (encRight R))

def IsInTransducerSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m L R, cfg = evalTransducerCfg m L R

theorem valid_transducer_modes : IsValidTransducerModes encLeft encRight evalTransducerCfg := by
  intro m
  cases m with
  | mD => exact ⟨0, .id [0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | mD1 => exact ⟨1, .id [1, 0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | mAR => exact ⟨2, .id [0, 1, 0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | mCR => exact ⟨4, .id [0, 0, 1, 0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | mBR => exact ⟨3, .id [1, 0, 1, 1, 0, 1], .id [], by decide, by decide, Or.inr (Or.inr (fun _ _ => rfl))⟩
  | mAL => exact ⟨2, .id [], .id [0], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩
  | mCL => exact ⟨4, .id [], .id [0, 0, 1], by decide, by decide, Or.inr (Or.inl (fun _ _ => rfl))⟩

@[simp]
def stepMacro : TransducerMode → List TokL → List TokR → Option (TransducerMode × List TokL × List TokR)
  | .mD, L, [] => some (.mD1, L, [])
  | .mD, L, .Z0 :: R => some (.mAL, .L2 :: L, R)
  | .mD, L, [.Z1] => some (.mAL, L, [.Z2, .Z0])
  | .mD, L, .Z1 :: .Z0 :: R => some (.mD1, L, .Z0 :: .Z0 :: R)
  | .mD, L, .Z1 :: .Z1 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z0 :: R)
  | .mD, L, .Z1 :: .Z2 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z1 :: R)
  | .mD, L, .Z1 :: .Z3 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z2 :: R)
  | .mD, L, .Z1 :: .Z4 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z3 :: R)
  | .mD, L, .Z2 :: R => some (.mD1, L, .Z1 :: R)
  | .mD, L, .Z3 :: R => some (.mAR, L, .Z1 :: R)
  | .mD, L, .Z4 :: R => some (.mAR, L, .Z2 :: R)
  | .mD1, L, [] => some (.mAR, L, [])
  | .mD1, L, [.Z0] => some (.mAL, L, [.Z2, .Z0])
  | .mD1, _, .Z0 :: .Z0 :: _ => none
  | .mD1, L, .Z0 :: .Z1 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z0 :: R)
  | .mD1, L, .Z0 :: .Z2 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z1 :: R)
  | .mD1, L, .Z0 :: .Z3 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z2 :: R)
  | .mD1, L, .Z0 :: .Z4 :: R => some (.mAL, L, .Z2 :: .Z0 :: .Z3 :: R)
  | .mD1, L, .Z1 :: R => some (.mAR, L, .Z0 :: R)
  | .mD1, L, .Z2 :: R => some (.mAR, L, .Z1 :: R)
  | .mD1, L, .Z3 :: R => some (.mAR, L, .Z2 :: R)
  | .mD1, L, .Z4 :: R => some (.mAR, L, .Z3 :: R)
  | .mAR, L, [] => some (.mAL, .L2 :: L, [.Z2])
  | .mAR, L, .Z0 :: R => some (.mCR, L, R)
  | .mAR, L, .Z1 :: R => some (.mD, .L2 :: .L2 :: L, R)
  | .mAR, L, .Z2 :: R => some (.mAL, .L2 :: L, .Z2 :: .Z0 :: R)
  | .mAR, L, .Z3 :: R => some (.mAL, .L2 :: L, .Z2 :: .Z1 :: R)
  | .mAR, L, .Z4 :: R => some (.mAL, .L2 :: L, .Z2 :: .Z2 :: R)
  | .mCR, L, [] => some (.mAR, .L2 :: L, [])
  | .mCR, L, .Z0 :: R => some (.mBR, L, R)
  | .mCR, L, .Z1 :: R => some (.mAR, .L2 :: L, .Z0 :: R)
  | .mCR, L, .Z2 :: R => some (.mAR, .L2 :: L, .Z1 :: R)
  | .mCR, L, .Z3 :: R => some (.mAR, .L2 :: L, .Z2 :: R)
  | .mCR, L, .Z4 :: R => some (.mAR, .L2 :: L, .Z3 :: R)
  | .mBR, L, [] => some (.mAR, L, [.Z2])
  | .mBR, L, .Z0 :: R => some (.mD, .L5 :: L, R)
  | .mBR, L, .Z1 :: R => some (.mAR, L, .Z2 :: .Z0 :: R)
  | .mBR, L, .Z2 :: R => some (.mAR, L, .Z2 :: .Z1 :: R)
  | .mBR, L, .Z3 :: R => some (.mAR, L, .Z2 :: .Z2 :: R)
  | .mBR, L, .Z4 :: R => some (.mAR, L, .Z2 :: .Z3 :: R)
  | .mAL, [], R => some (.mD, [.L2], R)
  | .mAL, .L2 :: L, R => some (.mCL, L, R)
  | .mAL, .L5 :: L, R => some (.mAL, L, .Z4 :: R)
  | .mCL, [], R => some (.mAL, [], .Z2 :: .Z0 :: R)
  | .mCL, .L2 :: L, R => some (.mAL, L, .Z3 :: R)
  | .mCL, .L5 :: L, R => some (.mAR, L, .Z3 :: R)

theorem stepMacro_none_iff (m : TransducerMode) (L : List TokL) (R : List TokR) :
    stepMacro m L R = none ↔
      (m = .mD1 ∧ ∃ t₂ R', t₂ ∈ ([.Z0] : List TokR) ∧ R = .Z0 :: t₂ :: R') := by
  cases m <;> cases R with
  | nil => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
  | cons t₁ R₁ =>
    cases t₁ <;> cases R₁ with
    | nil => cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]
    | cons t₂ R₂ =>
      cases t₂ <;> cases L <;> (try cases ‹TokL›) <;> simp [stepMacro]

theorem init_reaches_transducer_system :
    (init []) [target_tm]⊢⁺ evalTransducerCfg .mAL [] [.Z2] := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem step_mD_nil (L : List TokL) :
    (evalTransducerCfg .mD L []) [target_tm]⊢⁺ evalTransducerCfg .mD1 L [] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_nil (L : List TokL) :
    (evalTransducerCfg .mD L [.Z1]) [target_tm]⊢⁺ evalTransducerCfg .mAL L [.Z2, .Z0] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z1 :: .Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD1 L (.Z0 :: .Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z1 :: .Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z1 :: .Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z1 :: .Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z1_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z1 :: .Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD1 L (.Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_nil (L : List TokL) :
    (evalTransducerCfg .mD1 L []) [target_tm]⊢⁺ evalTransducerCfg .mAR L [] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_singleton (L : List TokL) :
    (evalTransducerCfg .mD1 L [.Z0]) [target_tm]⊢⁺ evalTransducerCfg .mAL L [.Z2, .Z0] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z0 :: .Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z0 :: .Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z0 :: .Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD1 L (.Z0 :: .Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z0 :: .Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_nil (L : List TokL) :
    (evalTransducerCfg .mAR L []) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) [.Z2] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mCR L R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L2 :: .L2 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) (.Z2 :: .Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) (.Z2 :: .Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) (.Z2 :: .Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil (L : List TokL) :
    (evalTransducerCfg .mCR L []) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) [] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mBR L R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_nil (L : List TokL) :
    (evalTransducerCfg .mBR L []) [target_tm]⊢⁺ evalTransducerCfg .mAR L [.Z2] := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z0 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L5 :: L) R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z1 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z1 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z3 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z2 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mBR_Z4 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mBR L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (R : List TokR) :
    (evalTransducerCfg .mAL [] R) [target_tm]⊢⁺ evalTransducerCfg .mD [.L2] R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL (.L2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mCL L R := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_L5 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL (.L5 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z4 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil (R : List TokR) :
    (evalTransducerCfg .mCL [] R) [target_tm]⊢⁺ evalTransducerCfg .mAL [] (.Z2 :: .Z0 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L2 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCL (.L2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_L5 (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCL (.L5 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z3 :: R) := by
  simp only [evalTransducerCfg, applyView, encLeft, encRight, baseL, baseR, wordL, wordR,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]; execute

theorem step_mD1_Z0_Z0_halts (L : List TokL) (R' : List TokR) :
    ∃ cfg_h, ((evalTransducerCfg .mD1 L ((.Z0 :: [.Z0]) ++ R')) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalTransducerCfg .mD1 L ((.Z0 :: [.Z0]) ++ R')) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLeft L) {{5}}> ((1 : Fin 2) >> encRight R')) := by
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
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_nil L
    | cons rt rs =>
      cases rt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z0 L rs
      | Z1 =>
        cases rs with
        | nil => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_nil L
        | cons rt2 rs2 =>
          cases rt2 with
          | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z0 L rs2
          | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z1 L rs2
          | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z2 L rs2
          | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z3 L rs2
          | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z1_Z4 L rs2
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z2 L rs
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z3 L rs
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD_Z4 L rs
  | mD1 =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_nil L
    | cons rt rs =>
      cases rt with
      | Z0 =>
        cases rs with
        | nil => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_singleton L
        | cons rt2 rs2 =>
          cases rt2 with
          | Z0 => simp [stepMacro] at h
          | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z1 L rs2
          | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z2 L rs2
          | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z3 L rs2
          | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z0_Z4 L rs2
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z1 L rs
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z2 L rs
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z3 L rs
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mD1_Z4 L rs
  | mAR =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil L
    | cons rt rs =>
      cases rt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z0 L rs
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z1 L rs
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z2 L rs
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z3 L rs
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_Z4 L rs
  | mCR =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil L
    | cons rt rs =>
      cases rt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z0 L rs
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z1 L rs
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z2 L rs
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z3 L rs
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_Z4 L rs
  | mBR =>
    cases R with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_nil L
    | cons rt rs =>
      cases rt with
      | Z0 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z0 L rs
      | Z1 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z1 L rs
      | Z2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z2 L rs
      | Z3 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z3 L rs
      | Z4 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mBR_Z4 L rs
  | mAL =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil R
    | cons lt ls =>
      cases lt with
      | L2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_L2 ls R
      | L5 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_L5 ls R
  | mCL =>
    cases L with
    | nil =>
      simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil R
    | cons lt ls =>
      cases lt with
      | L2 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L2 ls R
      | L5 => simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_L5 ls R

theorem replicate_append_cons {α : Type*} (k : ℕ) (x : α) (xs : List α) :
    List.replicate k x ++ (x :: xs) = List.replicate (k + 1) x ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem step_mAL_L2_L2_to_mAL (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL (.L2 :: .L2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z3 :: R) :=
  stepPlus_trans (step_mAL_L2 (.L2 :: L) R) (step_mCL_L2 L R)

theorem step_mD_Z3_to_mD (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L2 :: .L2 :: L) R :=
  stepPlus_trans (step_mD_Z3 L R) (step_mAR_Z1 L R)

theorem sweep_left_to_right (n : ℕ) (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL (List.replicate (2 * (n + 1)) .L2 ++ L) R) [target_tm]⊢⁺
      evalTransducerCfg .mAL L (List.replicate (1 * (n + 1)) .Z3 ++ R) := by
  induction n generalizing L R with
  | zero => exact step_mAL_L2_L2_to_mAL L R
  | succ n ih =>
    have h1 := step_mAL_L2_L2_to_mAL (List.replicate (2 * (n + 1)) .L2 ++ L) R
    have h2 := ih L (.Z3 :: R)
    rw [replicate_append_cons (1 * (n + 1)) .Z3 R] at h2
    exact stepPlus_trans h1 h2

theorem sweep_right_to_left (n : ℕ) (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (List.replicate (1 * (n + 1)) .Z3 ++ R)) [target_tm]⊢⁺
      evalTransducerCfg .mD (List.replicate (2 * (n + 1)) .L2 ++ L) R := by
  induction n generalizing L R with
  | zero => exact step_mD_Z3_to_mD L R
  | succ n ih =>
    have h1 := step_mD_Z3_to_mD L (List.replicate (1 * (n + 1)) .Z3 ++ R)
    have h2 := ih (.L2 :: .L2 :: L) R
    rw [replicate_append_cons (2 * (n + 1)) .L2 (.L2 :: L),
        replicate_append_cons (2 * (n + 1) + 1) .L2 L] at h2
    exact stepPlus_trans h1 h2

/-!
### Base-5 `L5` / `Z4` Sweep and `Z0` Carry-Absorber Acceleration Lemmas
-/

theorem sweep_mAL_L5 (n : ℕ) (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAL (List.replicate (n + 1) .L5 ++ L) R) [target_tm]⊢⁺
      evalTransducerCfg .mAL L (List.replicate (n + 1) .Z4 ++ R) := by
  induction n generalizing L R with
  | zero => exact step_mAL_L5 L R
  | succ n ih =>
    have h1 := step_mAL_L5 (List.replicate (n + 1) .L5 ++ L) R
    have h2 := ih L (.Z4 :: R)
    rw [replicate_append_cons (n + 1) .Z4 R] at h2
    exact stepPlus_trans h1 h2

theorem step_mCR_Z0_Z0_to_mD (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mCR L (.Z0 :: .Z0 :: R)) [target_tm]⊢⁺
      evalTransducerCfg .mD (.L5 :: L) R :=
  stepPlus_trans (step_mCR_Z0 L (.Z0 :: R)) (step_mBR_Z0 L R)

theorem step_mAR_Z0_Z0_Z0_to_mD (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mAR L (.Z0 :: .Z0 :: .Z0 :: R)) [target_tm]⊢⁺
      evalTransducerCfg .mD (.L5 :: L) R :=
  stepPlus_trans (step_mAR_Z0 L (.Z0 :: .Z0 :: R)) (step_mCR_Z0_Z0_to_mD L R)

theorem step_mD_Z2_Z0_Z0_to_mD (L : List TokL) (R : List TokR) :
    (evalTransducerCfg .mD L (.Z2 :: .Z0 :: .Z0 :: R)) [target_tm]⊢⁺
      evalTransducerCfg .mD (.L5 :: L) R :=
  stepPlus_trans (step_mD_Z2 L (.Z0 :: .Z0 :: R))
    (stepPlus_trans (step_mD1_Z1 L (.Z0 :: .Z0 :: R)) (step_mAR_Z0_Z0_Z0_to_mD L R))

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_transducer_reduction_tm : HasTransducerReduction target_tm := by
  exact ⟨TransducerMode, TokL, TokR, baseL, baseR, wordL, wordR,
    encLeft, encRight, evalTransducerCfg, stepMacro, IsInTransducerSystem,
    ⟨[.mD, .mD1, .mAR, .mCR, .mBR, .mAL, .mCL], by decide, by decide, fun m => by cases m <;> simp⟩,
    ⟨[.L2, .L5], 5, by decide, by decide, by decide, by decide, by decide,
     fun t => by cases t <;> simp, fun t => by cases t <;> decide, by decide⟩,
    ⟨[.Z0, .Z1, .Z2, .Z3, .Z4], 5, by decide, by decide, by decide, by decide, by decide,
     fun t => by cases t <;> simp, fun t => by cases t <;> decide, by decide⟩,
    by decide, by decide,
    Or.inl (fun t => by cases t <;> decide),
    ⟨.L2, by decide, (1 : Fin 2), by decide, by decide⟩,
    ⟨.Z1, by decide, (1 : Fin 2), by decide, by decide⟩,
    rfl,
    fun _ _ => rfl,
    rfl,
    fun _ _ => rfl,
    encLeft_non_surjective,
    encRight_non_surjective,
    valid_transducer_modes,
    fun _ => Iff.rfl,
    transducer_step_sound,
    .mAL, [], [.Z2],
    by decide,
    init_reaches_transducer_system,
    ⟨512, _, _, _, by decide, by decide, rfl, by decide⟩,
    (fun m => match m with
      | .mD => ⟨1, _, _, by decide, rfl⟩
      | .mD1 => ⟨2, _, _, by decide, rfl⟩
      | .mAR => ⟨3, _, _, by decide, rfl⟩
      | .mAL => ⟨0, _, _, by decide, rfl⟩
      | .mCL => ⟨7, _, _, by decide, rfl⟩
      | .mCR => ⟨4, _, _, by decide, rfl⟩
      | .mBR => ⟨15, _, _, by decide, rfl⟩),
    (fun t => match t with
      | .L2 => ⟨1, _, _, _, by decide, rfl, by decide⟩
      | .L5 => ⟨61, _, _, _, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .Z2 => ⟨0, _, _, _, by decide, rfl, by decide⟩
      | .Z3 => ⟨8, _, _, _, by decide, rfl, by decide⟩
      | .Z1 => ⟨2, _, _, _, by decide, rfl, by decide⟩
      | .Z0 => ⟨3, _, _, _, by decide, rfl, by decide⟩
      | .Z4 => ⟨69, _, _, _, by decide, rfl, by decide⟩),
    Or.inr ⟨.mD1, .Z0, [.Z0], by decide, by decide,
      fun _ => rfl,
      stepMacro_none_iff,
      (fun t₂ ht₂ L => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₂
        subst ht₂
        exact step_mD1_Z0_Z0_halts L []),
      (fun t₂ ht₂ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₂
        subst ht₂
        exact ⟨[], by decide, step_mD1_Z0_Z0_halts⟩)⟩,
    ⟨.mAL, .mD, .L2, .L2, .Z3, .Z3, 2, 1, 1, 2,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide,
     Or.inl (by decide),
     Or.inr (Or.inr (Or.inl (by decide))),
     ⟨28, _, _, by decide, rfl, rfl⟩,
     ⟨33, _, _, by decide, rfl, rfl⟩,
     sweep_left_to_right, sweep_right_to_left⟩⟩

end BusyBeaver.M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LDHHH
