/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => none
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Four boundary-aligned head modes of Holdout `797#664` (`1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`). -/
inductive SegMode where
  | mEL
  | mAR
  | mBR
  | mFR
deriving DecidableEq, Repr

/-- Residue-threshold class for zero-run `z`: `0, 1, 2, ≥3 odd, ≥4 even`. -/
inductive ZClass where
  | z0 | z1 | z2 | z3o | z4e
deriving DecidableEq, Repr

/-- Threshold class for unary parameter `a`: `0, 1, ≥2`. -/
inductive AClass where
  | a0 | a1 | a2
deriving DecidableEq, Repr

/-- Head-element tag of left pair stack `L : List (ℕ × ℕ)`. -/
inductive LTag where
  | nil
  | el (z : ZClass) (a : AClass)
deriving DecidableEq, Repr

/-- Head-element tag of right pair stack `R : List (ℕ × ℕ)`. -/
inductive RTag where
  | nil | d0 | d1 | d2
deriving DecidableEq, Repr

/-- Unary one-run `1^(a+1) ++ [0]` used inside left-tape blocks. -/
@[simp]
def oRun : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: oRun a

/-- Left half-tape block `0^z ++ 1^(a+1) ++ [0]`. -/
@[simp]
def lBlock : ℕ × ℕ → List (Fin 2)
  | (0, a) => oRun a
  | (z + 1, a) => 0 :: lBlock (z, a)

/-- Unary zero-run `0^(r+1)` used inside right-tape blocks. -/
@[simp]
def zRun : ℕ → List (Fin 2)
  | 0 => [0]
  | r + 1 => 0 :: zRun r

/-- Right half-tape block `1^(d+1) ++ 0^(r+1)`. -/
@[simp]
def rWord : ℕ × ℕ → List (Fin 2)
  | (0, r) => 1 :: zRun r
  | (d + 1, r) => 1 :: rWord (d, r)

@[simp]
def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | p :: L => lBlock p +> encLeft L

@[simp]
def encRight : List (ℕ × ℕ) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

def zClass : ℕ → ZClass
  | 0 => .z0
  | 1 => .z1
  | 2 => .z2
  | 3 => .z3o
  | 4 => .z4e
  | z + 5 => zClass (z + 3)

@[simp] theorem zClass_zero : zClass 0 = .z0 := rfl
@[simp] theorem zClass_one : zClass 1 = .z1 := rfl
@[simp] theorem zClass_two : zClass 2 = .z2 := rfl

@[simp]
def zSucc : ZClass → ZClass
  | .z0 => .z1
  | .z1 => .z2
  | .z2 => .z3o
  | .z3o => .z4e
  | .z4e => .z3o

@[simp]
theorem zClass_succ : ∀ z : ℕ, zClass (z + 1) = zSucc (zClass z)
  | 0 | 1 | 2 | 3 | 4 => rfl
  | z + 5 => zClass_succ (z + 3)

def aClass : ℕ → AClass
  | 0 => .a0
  | 1 => .a1
  | _ + 2 => .a2

@[simp] theorem aClass_zero : aClass 0 = .a0 := rfl

@[simp]
def aSucc : AClass → AClass
  | .a0 => .a1
  | .a1 => .a2
  | .a2 => .a2

@[simp]
theorem aClass_succ : ∀ a : ℕ, aClass (a + 1) = aSucc (aClass a)
  | 0 | 1 | _ + 2 => rfl

@[simp]
def lTag : List (ℕ × ℕ) → LTag
  | [] => .nil
  | (z, a) :: _ => .el (zClass z) (aClass a)

@[simp]
def rTag : List (ℕ × ℕ) → RTag
  | [] => .nil
  | (0, _) :: _ => .d0
  | (1, _) :: _ => .d1
  | (_ + 2, _) :: _ => .d2

def isNonNilR : RTag → Bool
  | .nil => false
  | _ => true

def isD12 : RTag → Bool
  | .d1 | .d2 => true
  | _ => false

theorem isNonNilR_cons (p : ℕ × ℕ) (Rt : List (ℕ × ℕ)) :
    isNonNilR (rTag (p :: Rt)) = true := by
  rcases p with ⟨_ | _ | d, r⟩ <;> rfl

theorem isD12_succ (d r : ℕ) (Rt : List (ℕ × ℕ)) :
    isD12 (rTag ((d + 1, r) :: Rt)) = true := by
  cases d <;> rfl

def lOk_0_0 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_0_1 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_0_2 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_1_1 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_1_2 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_2_1 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_2_2 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_3_1 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_3_2 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_4_1 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lOk_4_2 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def lEdgeOk (zc : ZClass) (ac : AClass) (lt : LTag) : Bool :=
  match zc, ac with
  | .z0, .a0 => lOk_0_0 lt
  | .z0, .a1 => lOk_0_1 lt
  | .z0, .a2 => lOk_0_2 lt
  | .z1, .a1 => lOk_1_1 lt
  | .z1, .a2 => lOk_1_2 lt
  | .z2, .a1 => lOk_2_1 lt
  | .z2, .a2 => lOk_2_2 lt
  | .z3o, .a1 => lOk_3_1 lt
  | .z3o, .a2 => lOk_3_2 lt
  | .z4e, .a1 => lOk_4_1 lt
  | .z4e, .a2 => lOk_4_2 lt
  | _, _ => false

def mOk_EL_2 : LTag → Bool
  | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_EL_3 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_AR_0 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_AR_1 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_AR_2 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_AR_3 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_BR_0 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_BR_1 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_BR_2 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_BR_3 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_FR_0 : LTag → Bool
  | .el .z0 .a2 => true
  | _ => false

def mOk_FR_1 : LTag → Bool
  | .el .z0 .a1 | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_FR_2 : LTag → Bool
  | .el .z0 .a0 | .el .z0 .a1 | .el .z0 .a2 | .el .z1 .a1 | .el .z1 .a2 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_FR_3 : LTag → Bool
  | .el .z0 .a0 | .el .z0 .a1 | .el .z0 .a2 | .el .z1 .a1 | .el .z1 .a2 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def modeEL (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => false
  | .d0 => false
  | .d1 => mOk_EL_2 lt
  | .d2 => mOk_EL_3 lt

def modeAR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_AR_0 lt
  | .d0 => mOk_AR_1 lt
  | .d1 => mOk_AR_2 lt
  | .d2 => mOk_AR_3 lt

def modeBR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_BR_0 lt
  | .d0 => mOk_BR_1 lt
  | .d1 => mOk_BR_2 lt
  | .d2 => mOk_BR_3 lt

def modeFR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_FR_0 lt
  | .d0 => mOk_FR_1 lt
  | .d1 => mOk_FR_2 lt
  | .d2 => mOk_FR_3 lt

def modeOk (m : SegMode) (lt : LTag) (rt : RTag) : Bool :=
  match m with
  | .mEL => modeEL lt rt
  | .mAR => modeAR lt rt
  | .mBR => modeBR lt rt
  | .mFR => modeFR lt rt


@[simp]
def ValidL : List (ℕ × ℕ) → Prop
  | [] => True
  | (z, a) :: Lt => lEdgeOk (zClass z) (aClass a) (lTag Lt) = true ∧ ValidL Lt


@[simp]
def ValidR : List (ℕ × ℕ) → Prop
  | [] => True
  | [(d, r)] => d ≤ 3 ∧ r = 0
  | (d, r) :: p :: Rt => (d ≤ 3 ∨ r = 0) ∧ ValidR (p :: Rt)

theorem validR_tail (x : ℕ × ℕ) (Rt : List (ℕ × ℕ)) (h : ValidR (x :: Rt)) :
    ValidR Rt := by
  rcases Rt with _ | ⟨p, Rt2⟩
  · trivial
  · exact h.2

theorem validR_of_le {d' d r : ℕ} (Rt : List (ℕ × ℕ)) (hle : d' ≤ d)
    (h : ValidR ((d, r) :: Rt)) : ValidR ((d', r) :: Rt) := by
  rcases Rt with _ | ⟨p, Rt2⟩
  · exact ⟨Nat.le_trans hle h.1, h.2⟩
  · refine ⟨?_, h.2⟩
    rcases h.1 with hd | hr
    · exact Or.inl (Nat.le_trans hle hd)
    · exact Or.inr hr

theorem mBR_z0_nil_eq_zero (a : ℕ) (Lt : List (ℕ × ℕ))
    (hM : modeOk .mBR (lTag ((0, a) :: Lt)) (rTag []) = true) : a = 0 := by
  rcases a with _ | _ | a
  · rfl
  · cases hM
  · cases hM

theorem mFR_z1_d0_eq_one (a : ℕ) (Lt Rt : List (ℕ × ℕ)) (r : ℕ)
    (hM : modeOk .mFR (lTag ((1, a) :: Lt)) (rTag ((0, r) :: Rt)) = true) : a = 1 := by
  rcases a with _ | _ | a
  · cases hM
  · rfl
  · cases hM

/-- Prepends `k` leading `(0, 0)` collar blocks (`lBlock (0, 0) = [1, 0]`) onto `Lt`. -/
@[simp]
def prepend00L : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, Lt => Lt
  | k + 1, Lt => (0, 0) :: prepend00L k Lt

abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (s : SegState) : Prop :=
  modeOk s.1 (lTag (prepend00L s.2.1 s.2.2.1)) (rTag s.2.2.2) = true ∧
    ValidL (prepend00L s.2.1 s.2.2.1) ∧ ValidR s.2.2.2

/-- Two-region left half-tape: leading `[1, 0]^k` collar run `.reg` plus `lBlock` stack `.finWord`. -/
@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1, 0] s.2.1, .finWord (s.2.2.1.map lBlock)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lBlock (L : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (L.map lBlock)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lBlock p) (evalSegRegion (.finWord (rest.map lBlock))) default

theorem evalSegRegion_rWord (R : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

theorem pow10_encLeft :
    ∀ (k : ℕ) (Lt : List (ℕ × ℕ)),
      (([1, 0] : List (Fin 2)) ^ k) +> encLeft Lt = encLeft (prepend00L k Lt)
  | 0, Lt => by simp [Counter.pow_zero_list, prepend00L, listblank_append_nil]
  | k + 1, Lt => by
    rw [Counter.pow_succ_list, append_assoc_blank, pow10_encLeft k Lt]
    simp [prepend00L, encLeft, lBlock, oRun]

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (k : ℕ) (Lt R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsL (m, k, Lt, R)) = encLeft (prepend00L k Lt) := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_lBlock]
  exact pow10_encLeft k Lt

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (k : ℕ) (Lt R : List (ℕ × ℕ)) :
    evalSegmentedHalf (segsR (m, k, Lt, R)) = encRight R :=
  evalSegRegion_rWord R


-- Kernel-evaluated Boolean quantifiers over finite tag domains
def impB (a b : Bool) : Bool := (!a) || b

theorem of_impB {a b : Bool} (h : impB a b = true) (ha : a = true) : b = true := by
  cases a <;> cases b <;> simp_all [impB]

theorem of_andB {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

def allZ (f : ZClass → Bool) : Bool :=
  f .z0 && f .z1 && f .z2 && f .z3o && f .z4e

theorem of_allZ {f : ZClass → Bool} (h : allZ f = true) (z : ZClass) : f z = true := by
  cases z <;> simp_all [allZ]

def allA (f : AClass → Bool) : Bool :=
  f .a0 && f .a1 && f .a2

theorem of_allA {f : AClass → Bool} (h : allA f = true) (a : AClass) : f a = true := by
  cases a <;> simp_all [allA]

def allL (f : LTag → Bool) : Bool :=
  f .nil && allZ (fun z => allA (fun a => f (.el z a)))

theorem of_allL {f : LTag → Bool} (h : allL f = true) (lt : LTag) : f lt = true := by
  rcases lt with _ | ⟨z, a⟩
  · rcases of_andB h with ⟨h0, _⟩; exact h0
  · rcases of_andB h with ⟨_, h1⟩
    exact of_allA (of_allZ h1 z) a

def allR (f : RTag → Bool) : Bool :=
  f .nil && f .d0 && f .d1 && f .d2

theorem of_allR {f : RTag → Bool} (h : allR f = true) (rt : RTag) : f rt = true := by
  cases rt <;> simp_all [allR]

theorem ledge_no_zsucc_a0 (zc : ZClass) (lt : LTag) (h0 : lEdgeOk (zSucc zc) .a0 lt = true) :
    false = true := by
  have hc : (allZ (fun zc => allL (fun lt => impB (lEdgeOk (zSucc zc) .a0 lt) (false)))) = true := rfl
  exact of_impB (of_allL (of_allZ (hc) zc) lt) h0

theorem ledge_no_sub_a0 (zc : ZClass) (ac : AClass) (zc2 : ZClass) (h0 : lEdgeOk zc ac (.el zc2 .a0) = true) :
    false = true := by
  have hc : (allZ (fun zc => allA (fun ac => allZ (fun zc2 => impB (lEdgeOk zc ac (.el zc2 .a0)) (false))))) = true := rfl
  exact of_impB (of_allZ (of_allA (of_allZ (hc) zc) ac) zc2) h0

theorem ok_mEL_nil (rt : RTag) (h0 : modeOk .mEL .nil rt = true) :
    modeOk .mFR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 .nil = true := by
  have hc : (allR (fun rt => impB (modeOk .mEL .nil rt) ((modeOk .mFR (.el .z0 .a0) rt && lEdgeOk .z0 .a0 .nil)))) = true := rfl
  exact of_andB (of_impB (of_allR (hc) rt) h0)

theorem ok_mEL_0_0_nil (rt : RTag) (h0 : modeOk .mEL (.el .z0 .a0) rt = true) (h1 : lEdgeOk .z0 .a0 .nil = true) :
    modeOk .mFR .nil rt = true := by
  have hc : (allR (fun rt => impB (modeOk .mEL (.el .z0 .a0) rt) (impB (lEdgeOk .z0 .a0 .nil) (modeOk .mFR .nil rt)))) = true := rfl
  exact of_impB (of_impB (of_allR (hc) rt) h0) h1

theorem ok_mEL_0_0_cons (zc2 : ZClass) (ac2 : AClass) (lt2 : LTag) (rt : RTag) (h0 : modeOk .mEL (.el .z0 .a0) rt = true) (h1 : lEdgeOk .z0 .a0 (.el zc2 ac2) = true) (h2 : lEdgeOk zc2 ac2 lt2 = true) :
    modeOk .mFR (.el (zSucc (zSucc zc2)) ac2) rt = true ∧ lEdgeOk (zSucc (zSucc zc2)) ac2 lt2 = true := by
  have hc : (allZ (fun zc2 => allA (fun ac2 => allL (fun lt2 => allR (fun rt => impB (modeOk .mEL (.el .z0 .a0) rt) (impB (lEdgeOk .z0 .a0 (.el zc2 ac2)) (impB (lEdgeOk zc2 ac2 lt2) ((modeOk .mFR (.el (zSucc (zSucc zc2)) ac2) rt && lEdgeOk (zSucc (zSucc zc2)) ac2 lt2))))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc2) ac2) lt2) rt) h0) h1) h2)

theorem ok_mEL_0_succ (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mEL (.el .z0 (aSucc ac)) rt = true) (h1 : lEdgeOk .z0 (aSucc ac) lt = true) :
    modeOk .mFR (.el .z1 ac) rt = true ∧ lEdgeOk .z1 ac lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mEL (.el .z0 (aSucc ac)) rt) (impB (lEdgeOk .z0 (aSucc ac) lt) ((modeOk .mFR (.el .z1 ac) rt && lEdgeOk .z1 ac lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1)

theorem ok_mEL_1 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mEL (.el .z1 ac) rt = true) (h1 : lEdgeOk .z1 ac lt = true) :
    modeOk .mFR (.el .z0 (aSucc ac)) rt = true ∧ lEdgeOk .z0 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mEL (.el .z1 ac) rt) (impB (lEdgeOk .z1 ac lt) ((modeOk .mFR (.el .z0 (aSucc ac)) rt && lEdgeOk .z0 (aSucc ac) lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1)

theorem ok_mEL_zsucc2 (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mEL (.el (zSucc (zSucc zc)) ac) rt = true) (h1 : lEdgeOk (zSucc (zSucc zc)) ac lt = true) :
    modeOk .mFR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el zc ac) = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mEL (.el (zSucc (zSucc zc)) ac) rt) (impB (lEdgeOk (zSucc (zSucc zc)) ac lt) ((modeOk .mFR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el zc ac) && lEdgeOk zc ac lt))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mAR_nil_nil (h0 : modeOk .mAR .nil .nil = true) :
    modeOk .mBR (.el .z0 .a0) .nil = true ∧ lEdgeOk .z0 .a0 .nil = true := by
  have hc : (impB (modeOk .mAR .nil .nil) ((modeOk .mBR (.el .z0 .a0) .nil && lEdgeOk .z0 .a0 .nil))) = true := rfl
  exact of_andB (of_impB (hc) h0)

theorem ok_mAR_z0_nil (ac : AClass) (lt : LTag) (h0 : modeOk .mAR (.el .z0 ac) .nil = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mBR (.el .z0 (aSucc ac)) .nil = true ∧ lEdgeOk .z0 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => impB (modeOk .mAR (.el .z0 ac) .nil) (impB (lEdgeOk .z0 ac lt) ((modeOk .mBR (.el .z0 (aSucc ac)) .nil && lEdgeOk .z0 (aSucc ac) lt)))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (hc) ac) lt) h0) h1)

theorem ok_mAR_zsucc_nil (zc : ZClass) (ac : AClass) (lt : LTag) (h0 : modeOk .mAR (.el (zSucc zc) ac) .nil = true) (h1 : lEdgeOk (zSucc zc) ac lt = true) :
    modeOk .mBR (.el .z0 .a0) .nil = true ∧ lEdgeOk .z0 .a0 (.el zc ac) = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => impB (modeOk .mAR (.el (zSucc zc) ac) .nil) (impB (lEdgeOk (zSucc zc) ac lt) ((modeOk .mBR (.el .z0 .a0) .nil && (lEdgeOk .z0 .a0 (.el zc ac) && lEdgeOk zc ac lt)))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allL (of_allA (of_allZ (hc) zc) ac) lt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mAR_d0_r0_nil (rt : RTag) (h0 : modeOk .mAR .nil .d0 = true) :
    modeOk .mAR .nil rt = true := by
  have hc : (allR (fun rt => impB (modeOk .mAR .nil .d0) (modeOk .mAR .nil rt))) = true := rfl
  exact of_impB (of_allR (hc) rt) h0

theorem ok_mAR_d0_r0_cons (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mAR (.el zc ac) .d0 = true) (h1 : lEdgeOk zc ac lt = true) :
    modeOk .mAR (.el (zSucc (zSucc zc)) ac) rt = true ∧ lEdgeOk (zSucc (zSucc zc)) ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mAR (.el zc ac) .d0) (impB (lEdgeOk zc ac lt) ((modeOk .mAR (.el (zSucc (zSucc zc)) ac) rt && lEdgeOk (zSucc (zSucc zc)) ac lt)))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1)

theorem ok_mAR_d0_r1_nil (rt : RTag) (h0 : modeOk .mAR .nil .d0 = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 .nil = true := by
  have hc : (allR (fun rt => impB (modeOk .mAR .nil .d0) ((modeOk .mBR (.el .z0 .a0) rt && lEdgeOk .z0 .a0 .nil)))) = true := rfl
  exact of_andB (of_impB (of_allR (hc) rt) h0)

theorem ok_mAR_d0_r1_cons (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mAR (.el zc ac) .d0 = true) (h1 : lEdgeOk zc ac lt = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el (zSucc zc) ac) = true ∧ lEdgeOk (zSucc zc) ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mAR (.el zc ac) .d0) (impB (lEdgeOk zc ac lt) ((modeOk .mBR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el (zSucc zc) ac) && lEdgeOk (zSucc zc) ac lt))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mAR_d0_r3_nil (h0 : modeOk .mAR .nil .d0 = true) :
    modeOk .mEL .nil .d2 = true := by
  have hc : (impB (modeOk .mAR .nil .d0) (modeOk .mEL .nil .d2)) = true := rfl
  exact of_impB (hc) h0

theorem ok_mAR_d0_r3_cons (zc : ZClass) (ac : AClass) (lt : LTag) (h0 : modeOk .mAR (.el zc ac) .d0 = true) (h1 : lEdgeOk zc ac lt = true) :
    modeOk .mEL (.el (zSucc zc) ac) .d2 = true ∧ lEdgeOk (zSucc zc) ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => impB (modeOk .mAR (.el zc ac) .d0) (impB (lEdgeOk zc ac lt) ((modeOk .mEL (.el (zSucc zc) ac) .d2 && lEdgeOk (zSucc zc) ac lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (of_allZ (hc) zc) ac) lt) h0) h1)

theorem ok_mAR_d1_nil (h0 : modeOk .mAR .nil .d1 = true) :
    modeOk .mFR .nil .d0 = true := by
  have hc : (impB (modeOk .mAR .nil .d1) (modeOk .mFR .nil .d0)) = true := rfl
  exact of_impB (hc) h0

theorem ok_mAR_d1_cons (zc : ZClass) (ac : AClass) (lt : LTag) (h0 : modeOk .mAR (.el zc ac) .d1 = true) (h1 : lEdgeOk zc ac lt = true) :
    modeOk .mFR (.el (zSucc zc) ac) .d0 = true ∧ lEdgeOk (zSucc zc) ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => impB (modeOk .mAR (.el zc ac) .d1) (impB (lEdgeOk zc ac lt) ((modeOk .mFR (.el (zSucc zc) ac) .d0 && lEdgeOk (zSucc zc) ac lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (of_allZ (hc) zc) ac) lt) h0) h1)

theorem ok_mAR_d2_nil (rt : RTag) (h0 : modeOk .mAR .nil .d2 = true) (h1 : isD12 rt = true) :
    modeOk .mFR .nil rt = true := by
  have hc : (allR (fun rt => impB (modeOk .mAR .nil .d2) (impB (isD12 rt) (modeOk .mFR .nil rt)))) = true := rfl
  exact of_impB (of_impB (of_allR (hc) rt) h0) h1

theorem ok_mAR_d2_cons (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mAR (.el zc ac) .d2 = true) (h1 : lEdgeOk zc ac lt = true) (h2 : isD12 rt = true) :
    modeOk .mFR (.el (zSucc zc) ac) rt = true ∧ lEdgeOk (zSucc zc) ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mAR (.el zc ac) .d2) (impB (lEdgeOk zc ac lt) (impB (isD12 rt) ((modeOk .mFR (.el (zSucc zc) ac) rt && lEdgeOk (zSucc zc) ac lt))))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) h2)

theorem ok_mBR_nil_nil (h0 : modeOk .mBR .nil .nil = true) :
    modeOk .mEL .nil .d1 = true := by
  have hc : (impB (modeOk .mBR .nil .nil) (modeOk .mEL .nil .d1)) = true := rfl
  exact of_impB (hc) h0

theorem ok_mBR_z0_nil (ac : AClass) (lt : LTag) (h0 : modeOk .mBR (.el .z0 ac) .nil = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mEL lt .d2 = true := by
  have hc : (allA (fun ac => allL (fun lt => impB (modeOk .mBR (.el .z0 ac) .nil) (impB (lEdgeOk .z0 ac lt) (modeOk .mEL lt .d2))))) = true := rfl
  exact of_impB (of_impB (of_allL (of_allA (hc) ac) lt) h0) h1

theorem ok_mBR_zsucc_nil (zc : ZClass) (ac : AClass) (lt : LTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) .nil = true) (h1 : lEdgeOk (zSucc zc) ac lt = true) :
    modeOk .mEL (.el zc ac) .d1 = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => impB (modeOk .mBR (.el (zSucc zc) ac) .nil) (impB (lEdgeOk (zSucc zc) ac lt) ((modeOk .mEL (.el zc ac) .d1 && lEdgeOk zc ac lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (of_allZ (hc) zc) ac) lt) h0) h1)

theorem ok_mBR_d0_nil_r0 (rt : RTag) (h0 : modeOk .mBR .nil .d0 = true) :
    modeOk .mFR (.el .z0 .a1) rt = true ∧ lEdgeOk .z0 .a1 .nil = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR .nil .d0) ((modeOk .mFR (.el .z0 .a1) rt && lEdgeOk .z0 .a1 .nil)))) = true := rfl
  exact of_andB (of_impB (of_allR (hc) rt) h0)

theorem ok_mBR_d0_nil_r1 (rt : RTag) (h0 : modeOk .mBR .nil .d0 = true) :
    modeOk .mAR (.el .z1 .a1) rt = true ∧ lEdgeOk .z1 .a1 .nil = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR .nil .d0) ((modeOk .mAR (.el .z1 .a1) rt && lEdgeOk .z1 .a1 .nil)))) = true := rfl
  exact of_andB (of_impB (of_allR (hc) rt) h0)

theorem ok_mBR_d0_nil_r2 (rt : RTag) (h0 : modeOk .mBR .nil .d0 = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el .z0 .a1) = true ∧ lEdgeOk .z0 .a1 .nil = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR .nil .d0) ((modeOk .mBR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el .z0 .a1) && lEdgeOk .z0 .a1 .nil))))) = true := rfl
  rcases of_andB (of_impB (of_allR (hc) rt) h0) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBR_d0_nil_r4 (h0 : modeOk .mBR .nil .d0 = true) :
    modeOk .mEL (.el .z0 .a1) .d2 = true ∧ lEdgeOk .z0 .a1 .nil = true := by
  have hc : (impB (modeOk .mBR .nil .d0) ((modeOk .mEL (.el .z0 .a1) .d2 && lEdgeOk .z0 .a1 .nil))) = true := rfl
  exact of_andB (of_impB (hc) h0)

theorem ok_mBR_d0_z0_r0 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mFR (.el .z0 .a2) rt = true ∧ lEdgeOk .z0 .a2 lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mFR (.el .z0 .a2) rt && lEdgeOk .z0 .a2 lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1)

theorem ok_mBR_d0_z0_r1 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mAR (.el .z1 .a2) rt = true ∧ lEdgeOk .z1 .a2 lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mAR (.el .z1 .a2) rt && lEdgeOk .z1 .a2 lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1)

theorem ok_mBR_d0_z0_r2 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el .z0 .a2) = true ∧ lEdgeOk .z0 .a2 lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mBR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el .z0 .a2) && lEdgeOk .z0 .a2 lt)))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBR_d0_z0_r4 (ac : AClass) (lt : LTag) (h0 : modeOk .mBR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mEL (.el .z0 .a2) .d2 = true ∧ lEdgeOk .z0 .a2 lt = true := by
  have hc : (allA (fun ac => allL (fun lt => impB (modeOk .mBR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mEL (.el .z0 .a2) .d2 && lEdgeOk .z0 .a2 lt)))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (hc) ac) lt) h0) h1)

theorem ok_mBR_d0_zsucc_r0 (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) .d0 = true) (h1 : lEdgeOk (zSucc zc) ac lt = true) :
    modeOk .mFR (.el .z0 .a1) rt = true ∧ lEdgeOk .z0 .a1 (.el zc ac) = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el (zSucc zc) ac) .d0) (impB (lEdgeOk (zSucc zc) ac lt) ((modeOk .mFR (.el .z0 .a1) rt && (lEdgeOk .z0 .a1 (.el zc ac) && lEdgeOk zc ac lt))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBR_d0_zsucc_r1 (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) .d0 = true) (h1 : lEdgeOk (zSucc zc) ac lt = true) :
    modeOk .mAR (.el .z1 .a1) rt = true ∧ lEdgeOk .z1 .a1 (.el zc ac) = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el (zSucc zc) ac) .d0) (impB (lEdgeOk (zSucc zc) ac lt) ((modeOk .mAR (.el .z1 .a1) rt && (lEdgeOk .z1 .a1 (.el zc ac) && lEdgeOk zc ac lt))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBR_d0_zsucc_r2 (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) .d0 = true) (h1 : lEdgeOk (zSucc zc) ac lt = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el .z0 .a1) = true ∧ lEdgeOk .z0 .a1 (.el zc ac) = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el (zSucc zc) ac) .d0) (impB (lEdgeOk (zSucc zc) ac lt) ((modeOk .mBR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el .z0 .a1) && (lEdgeOk .z0 .a1 (.el zc ac) && lEdgeOk zc ac lt)))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; rcases of_andB hb with ⟨hb1, hc1⟩; exact ⟨ha, hb1, of_andB hc1⟩

theorem ok_mBR_d0_zsucc_r4 (zc : ZClass) (ac : AClass) (lt : LTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) .d0 = true) (h1 : lEdgeOk (zSucc zc) ac lt = true) :
    modeOk .mEL (.el .z0 .a1) .d2 = true ∧ lEdgeOk .z0 .a1 (.el zc ac) = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => impB (modeOk .mBR (.el (zSucc zc) ac) .d0) (impB (lEdgeOk (zSucc zc) ac lt) ((modeOk .mEL (.el .z0 .a1) .d2 && (lEdgeOk .z0 .a1 (.el zc ac) && lEdgeOk zc ac lt)))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allL (of_allA (of_allZ (hc) zc) ac) lt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem not_ok_mBR_d12_nil (rt : RTag) (h0 : modeOk .mBR .nil rt = true) (h1 : isD12 rt = true) :
    false = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR .nil rt) (impB (isD12 rt) (false)))) = true := rfl
  exact of_impB (of_impB (of_allR (hc) rt) h0) h1

theorem not_ok_mBR_d12_zsucc (zc : ZClass) (ac : AClass) (rt : RTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) rt = true) (h1 : isD12 rt = true) :
    false = true := by
  have hc : (allZ (fun zc => allA (fun ac => allR (fun rt => impB (modeOk .mBR (.el (zSucc zc) ac) rt) (impB (isD12 rt) (false)))))) = true := rfl
  exact of_impB (of_impB (of_allR (of_allA (of_allZ (hc) zc) ac) rt) h0) h1

theorem ok_mBR_d1_z0_r0 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 ac) .d1 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mAR (.el .z2 (aSucc ac)) rt = true ∧ lEdgeOk .z2 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el .z0 ac) .d1) (impB (lEdgeOk .z0 ac lt) ((modeOk .mAR (.el .z2 (aSucc ac)) rt && lEdgeOk .z2 (aSucc ac) lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1)

theorem ok_mBR_d1_z0_r1 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 ac) .d1 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el .z1 (aSucc ac)) = true ∧ lEdgeOk .z1 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el .z0 ac) .d1) (impB (lEdgeOk .z0 ac lt) ((modeOk .mBR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el .z1 (aSucc ac)) && lEdgeOk .z1 (aSucc ac) lt)))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBR_d1_z0_r3 (ac : AClass) (lt : LTag) (h0 : modeOk .mBR (.el .z0 ac) .d1 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mEL (.el .z1 (aSucc ac)) .d2 = true ∧ lEdgeOk .z1 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => impB (modeOk .mBR (.el .z0 ac) .d1) (impB (lEdgeOk .z0 ac lt) ((modeOk .mEL (.el .z1 (aSucc ac)) .d2 && lEdgeOk .z1 (aSucc ac) lt)))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (hc) ac) lt) h0) h1)

theorem ok_mBR_d2_z0 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 ac) .d2 = true) (h1 : lEdgeOk .z0 ac lt = true) (h2 : isNonNilR rt = true) :
    modeOk .mFR (.el .z1 (aSucc ac)) rt = true ∧ lEdgeOk .z1 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mBR (.el .z0 ac) .d2) (impB (lEdgeOk .z0 ac lt) (impB (isNonNilR rt) ((modeOk .mFR (.el .z1 (aSucc ac)) rt && lEdgeOk .z1 (aSucc ac) lt)))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1) h2)

theorem ok_mFR_nil_nil (h0 : modeOk .mFR .nil .nil = true) :
    modeOk .mAR .nil .nil = true := by
  have hc : (impB (modeOk .mFR .nil .nil) (modeOk .mAR .nil .nil)) = true := rfl
  exact of_impB (hc) h0

theorem ok_mFR_cons_nil (zc : ZClass) (ac : AClass) (lt : LTag) (h0 : modeOk .mFR (.el zc ac) .nil = true) (h1 : lEdgeOk zc ac lt = true) :
    modeOk .mAR (.el (zSucc zc) ac) .nil = true ∧ lEdgeOk (zSucc zc) ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => impB (modeOk .mFR (.el zc ac) .nil) (impB (lEdgeOk zc ac lt) ((modeOk .mAR (.el (zSucc zc) ac) .nil && lEdgeOk (zSucc zc) ac lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (of_allZ (hc) zc) ac) lt) h0) h1)

theorem ok_mFR_z0_d0_r0 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mFR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mAR (.el .z1 (aSucc ac)) rt = true ∧ lEdgeOk .z1 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mFR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mAR (.el .z1 (aSucc ac)) rt && lEdgeOk .z1 (aSucc ac) lt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1)

theorem ok_mFR_z0_d0_r1 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mFR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mBR (.el .z0 .a0) rt = true ∧ lEdgeOk .z0 .a0 (.el .z0 (aSucc ac)) = true ∧ lEdgeOk .z0 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mFR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mBR (.el .z0 .a0) rt && (lEdgeOk .z0 .a0 (.el .z0 (aSucc ac)) && lEdgeOk .z0 (aSucc ac) lt)))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mFR_z0_d0_r3 (ac : AClass) (lt : LTag) (h0 : modeOk .mFR (.el .z0 ac) .d0 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mEL (.el .z0 (aSucc ac)) .d2 = true ∧ lEdgeOk .z0 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => impB (modeOk .mFR (.el .z0 ac) .d0) (impB (lEdgeOk .z0 ac lt) ((modeOk .mEL (.el .z0 (aSucc ac)) .d2 && lEdgeOk .z0 (aSucc ac) lt)))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (hc) ac) lt) h0) h1)

theorem ok_mFR_z0_d1 (ac : AClass) (lt : LTag) (h0 : modeOk .mFR (.el .z0 ac) .d1 = true) (h1 : lEdgeOk .z0 ac lt = true) :
    modeOk .mFR (.el .z0 (aSucc ac)) .d0 = true ∧ lEdgeOk .z0 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => impB (modeOk .mFR (.el .z0 ac) .d1) (impB (lEdgeOk .z0 ac lt) ((modeOk .mFR (.el .z0 (aSucc ac)) .d0 && lEdgeOk .z0 (aSucc ac) lt)))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allL (of_allA (hc) ac) lt) h0) h1)

theorem ok_mFR_z0_d2 (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mFR (.el .z0 ac) .d2 = true) (h1 : lEdgeOk .z0 ac lt = true) (h2 : isD12 rt = true) :
    modeOk .mFR (.el .z0 (aSucc ac)) rt = true ∧ lEdgeOk .z0 (aSucc ac) lt = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mFR (.el .z0 ac) .d2) (impB (lEdgeOk .z0 ac lt) (impB (isD12 rt) ((modeOk .mFR (.el .z0 (aSucc ac)) rt && lEdgeOk .z0 (aSucc ac) lt)))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1) h2)

theorem ok_mFR_nil_cons (rt : RTag) (h0 : modeOk .mFR .nil rt = true) (h1 : isNonNilR rt = true) :
    modeOk .mEL .nil .d1 = true := by
  have hc : (allR (fun rt => impB (modeOk .mFR .nil rt) (impB (isNonNilR rt) (modeOk .mEL .nil .d1)))) = true := rfl
  exact of_impB (of_impB (of_allR (hc) rt) h0) h1

theorem ok_mFR_z1_cons (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mFR (.el .z1 ac) rt = true) (h1 : lEdgeOk .z1 ac lt = true) (h2 : isNonNilR rt = true) :
    modeOk .mEL lt .d2 = true := by
  have hc : (allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mFR (.el .z1 ac) rt) (impB (lEdgeOk .z1 ac lt) (impB (isNonNilR rt) (modeOk .mEL lt .d2))))))) = true := rfl
  exact of_impB (of_impB (of_impB (of_allR (of_allL (of_allA (hc) ac) lt) rt) h0) h1) h2

theorem ok_mFR_zsucc2_cons (zc : ZClass) (ac : AClass) (lt : LTag) (rt : RTag) (h0 : modeOk .mFR (.el (zSucc (zSucc zc)) ac) rt = true) (h1 : lEdgeOk (zSucc (zSucc zc)) ac lt = true) (h2 : isNonNilR rt = true) :
    modeOk .mEL (.el zc ac) .d1 = true ∧ lEdgeOk zc ac lt = true := by
  have hc : (allZ (fun zc => allA (fun ac => allL (fun lt => allR (fun rt => impB (modeOk .mFR (.el (zSucc (zSucc zc)) ac) rt) (impB (lEdgeOk (zSucc (zSucc zc)) ac lt) (impB (isNonNilR rt) ((modeOk .mEL (.el zc ac) .d1 && lEdgeOk zc ac lt))))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_impB (of_allR (of_allL (of_allA (of_allZ (hc) zc) ac) lt) rt) h0) h1) h2)


-- Nowhere-denseness of `segsL` via forbidden factor `[0, 1, 0]` under `ValidL`
theorem noFactor_010_zero_cons (t : zB) (ht : WordRunStack.NoFactor [0, 1, 0] t)
    (h01 : t.nth 0 = 0 ∨ t.nth 1 = 1) :
    WordRunStack.NoFactor [0, 1, 0] ((0 : Fin 2) >> t) ∧
      (((0 : Fin 2) >> t).nth 0 = 0 ∨ ((0 : Fin 2) >> t).nth 1 = 1) := by
  refine ⟨?_, Or.inl (WordRunStack.nth_cons_zero 0 t)⟩
  rcases h01 with h0 | h1
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) t ht 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h0]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) t ht 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h1]; decide)

theorem oRun_succ_nth_zero (a : ℕ) (t : zB) :
    (oRun a +> t).nth 0 = 1 := by
  cases a <;> simp only [oRun, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_010_oRun_succ (a : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 1, 0] t)
    (h01 : t.nth 0 = 0 ∨ t.nth 1 = 1) :
    WordRunStack.NoFactor [0, 1, 0] (oRun (a + 1) +> t) ∧
      ((oRun (a + 1) +> t).nth 0 = 0 ∨ (oRun (a + 1) +> t).nth 1 = 1) := by
  induction a with
  | zero =>
    simp only [oRun, ListBlank.append]
    have h0 := (noFactor_010_zero_cons t ht h01).1
    have h1 : WordRunStack.NoFactor [0, 1, 0] ((1 : Fin 2) >> (0 : Fin 2) >> t) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    refine ⟨WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide), Or.inr ?_⟩
    rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
  | succ a ih =>
    simp only [oRun, ListBlank.append]
    refine ⟨WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ ih.1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide), Or.inr ?_⟩
    rw [WordRunStack.nth_cons_succ]
    exact oRun_succ_nth_zero (a + 1) t

theorem noFactor_010_lBlock_succ (z a : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 1, 0] t)
    (h01 : t.nth 0 = 0 ∨ t.nth 1 = 1) :
    WordRunStack.NoFactor [0, 1, 0] (lBlock (z, a + 1) +> t) ∧
      ((lBlock (z, a + 1) +> t).nth 0 = 0 ∨ (lBlock (z, a + 1) +> t).nth 1 = 1) := by
  induction z with
  | zero => simpa only [lBlock] using noFactor_010_oRun_succ a t ht h01
  | succ z ih =>
    simp only [lBlock, ListBlank.append]
    exact noFactor_010_zero_cons _ ih.1 ih.2

theorem validL_tail_pos :
    ∀ L : List (ℕ × ℕ), ValidL L →
      (∀ zc ac, lEdgeOk zc ac (lTag L) = true →
        WordRunStack.NoFactor [0, 1, 0] (encLeft L) ∧
          ((encLeft L).nth 0 = 0 ∨ (encLeft L).nth 1 = 1))
  | [], _, _, _, _ =>
    ⟨WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide),
      Or.inl rfl⟩
  | (z, 0) :: _, _, zc, ac, hpar => by
    simp only [lTag, aClass_zero] at hpar
    cases ledge_no_sub_a0 zc ac (zClass z) hpar
  | (z, a + 1) :: Lt, ⟨hL1, hLt⟩, _, _, _ => by
    have ih := validL_tail_pos Lt hLt (zClass z) (aClass (a + 1)) hL1
    simpa only [encLeft] using noFactor_010_lBlock_succ z a (encLeft Lt) ih.1 ih.2

theorem noFactor_010_encLeft (L : List (ℕ × ℕ)) (hL : ValidL L) :
    WordRunStack.NoFactor [0, 1, 0] (encLeft L) := by
  rcases L with _ | ⟨⟨_ | z, _ | a⟩, Lt⟩
  · exact WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  · rcases hL with ⟨h1, hLt⟩
    have ih := validL_tail_pos Lt hLt .z0 .a0 h1
    simp only [encLeft, lBlock, oRun, ListBlank.append]
    have h0 := (noFactor_010_zero_cons (encLeft Lt) ih.1 ih.2).1
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  · rcases hL with ⟨h1, hLt⟩
    have ih := validL_tail_pos Lt hLt .z0 (aClass (a + 1)) h1
    exact (noFactor_010_lBlock_succ 0 a (encLeft Lt) ih.1 ih.2).1
  · rcases hL with ⟨h1, _⟩
    simp only [zClass_succ, aClass_zero] at h1
    cases ledge_no_zsucc_a0 (zClass z) (lTag Lt) h1
  · rcases hL with ⟨h1, hLt⟩
    have ih := validL_tail_pos Lt hLt (zClass (z + 1)) (aClass (a + 1)) h1
    exact (noFactor_010_lBlock_succ (z + 1) a (encLeft Lt) ih.1 ih.2).1


theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 1, 0]
    (fun ⟨_, k, Lt, _⟩ hV => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_010_encLeft (prepend00L k Lt) hV.2.1)

-- Nowhere-denseness of `segsR` via forbidden factor `[1, 1, 1, 1, 1, 0, 0]` under `ValidR`
theorem zRun_nth_zero (r : ℕ) (t : zB) :
    (zRun r +> t).nth 0 = 0 := by
  cases r <;> simp only [zRun, ListBlank.append, WordRunStack.nth_cons_zero]

theorem zRun_noFactor (r : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] t) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] (zRun r +> t) := by
  induction r with
  | zero =>
    simp only [zRun, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (0 : Fin 2) t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ r ih =>
    simp only [zRun, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (0 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem rWord_le3_noFactor (d r : ℕ) (t : zB) (hd : d ≤ 3)
    (ht : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] t) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] (rWord (d, r) +> t) := by
  have hu := zRun_noFactor r t ht
  have hu0 := zRun_nth_zero r t
  have hd0 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] ((1 : Fin 2) >> (zRun r +> t)) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (1 : Fin 2) _ hu 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, hu0]; decide)
  have hd1 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] ((1 : Fin 2) >> (1 : Fin 2) >> (zRun r +> t)) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (1 : Fin 2) _ hd0 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, hu0]; decide)
  have hd2 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0]
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (zRun r +> t)) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (1 : Fin 2) _ hd1 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, hu0]; decide)
  have hd3 : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0]
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (zRun r +> t)) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (1 : Fin 2) _ hd2 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
        WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, hu0]; decide)
  rcases d with _ | _ | _ | _ | d
  · simpa only [rWord, ListBlank.append] using hd0
  · simpa only [rWord, ListBlank.append] using hd1
  · simpa only [rWord, ListBlank.append] using hd2
  · simpa only [rWord, ListBlank.append] using hd3
  · omega

theorem rWord_nth_zero (p : ℕ × ℕ) (t : zB) :
    (rWord p +> t).nth 0 = 1 := by
  rcases p with ⟨_ | d, r⟩ <;> simp only [rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem rWord_add5_nth_five (d : ℕ) (t : zB) :
    (rWord (d + 5, 0) +> t).nth 5 = 1 := by
  simp only [Nat.add_succ, Nat.add_zero, rWord, ListBlank.append, WordRunStack.nth_cons_succ]
  exact rWord_nth_zero (d, 0) t

theorem rWord_add4_r0_noFactor (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] t) (ht0 : t.nth 0 = 1) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] (rWord (k + 4, 0) +> t) := by
  induction k with
  | zero =>
    have hd3 := rWord_le3_noFactor 3 0 t (by omega) ht
    have hnth6 : ((1 : Fin 2) >> (rWord (3, 0) +> t)).nth 6 = 1 := by
      simpa only [rWord, zRun, ListBlank.append, WordRunStack.nth_cons_succ] using ht0
    simpa only [Nat.zero_add, rWord, ListBlank.append] using
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (1 : Fin 2) _ hd3 6 (by decide)
        (by rw [hnth6]; decide)
  | succ k ih =>
    have hnth5 := rWord_add5_nth_five k t
    have hstep : ((1 : Fin 2) >> (rWord (k + 4, 0) +> t)) = (rWord (k + 5, 0) +> t) := by
      simp only [show k + 5 = (k + 4) + 1 by omega, rWord, ListBlank.append]
    rw [show k + 1 + 4 = k + 5 by omega, ← hstep]
    exact WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1, 1, 0, 0] (1 : Fin 2) _ ih 5 (by decide)
      (by rw [hstep, hnth5]; decide)

theorem rWord_r0_noFactor (d : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] t) (ht0 : t.nth 0 = 1) :
    WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] (rWord (d, 0) +> t) := by
  rcases d with _ | _ | _ | _ | d
  · exact rWord_le3_noFactor 0 0 t (by omega) ht
  · exact rWord_le3_noFactor 1 0 t (by omega) ht
  · exact rWord_le3_noFactor 2 0 t (by omega) ht
  · exact rWord_le3_noFactor 3 0 t (by omega) ht
  · exact rWord_add4_r0_noFactor d t ht ht0

theorem noFactor_1111100_encRight :
    ∀ R : List (ℕ × ℕ), ValidR R →
      WordRunStack.NoFactor [1, 1, 1, 1, 1, 0, 0] (encRight R)
  | [], _ =>
    WordRunStack.noFactor_default [1, 1, 1, 1, 1, 0, 0] 0 (by decide) (by decide)
  | [(d, r)], ⟨hd, hr⟩ => by
    subst hr
    exact rWord_le3_noFactor d 0 default hd
      (WordRunStack.noFactor_default [1, 1, 1, 1, 1, 0, 0] 0 (by decide) (by decide))
  | (d, r) :: p :: Rt, ⟨hdr, hRt⟩ => by
    have ih := noFactor_1111100_encRight (p :: Rt) hRt
    rcases hdr with hd | hr
    · exact rWord_le3_noFactor d r (encRight (p :: Rt)) hd ih
    · subst hr
      exact rWord_r0_noFactor d (encRight (p :: Rt)) ih (rWord_nth_zero p (encRight Rt))

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1, 1, 1, 1, 0, 0]
    (fun ⟨_, _, _, R⟩ hV => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1111100_encRight R hV.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mFR, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 (prepend00L s.2.1 s.2.2.1) s.2.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFR =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

@[simp]
def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, a) :: Lt => (0, a + 1) :: Lt
  | (z + 1, a) :: Lt => (0, 0) :: (z, a) :: Lt

@[simp]
def addZero1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, a) :: Lt => (z + 1, a) :: Lt

theorem one_cons_encLeft (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (push1L L) := by
  rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩ <;>
    simp [push1L, encLeft, lBlock, oRun, ListBlank.append, zero_cons_default]

theorem zero_cons_encLeft (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (addZero1L L) := by
  rcases L with _ | ⟨⟨z, a⟩, Lt⟩ <;>
    simp [addZero1L, encLeft, lBlock, ListBlank.append, zero_cons_default]

theorem reachPlus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

@[simp]
def s₀ : SegState := (.mBR, 1, [], [])

theorem valid_s₀ : ValidSeg s₀ := ⟨rfl, ⟨rfl, trivial⟩, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, prepend00L, evalSegCfg, applyView, encLeft, encRight, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

/-- Halting witness configuration `tl {{2}}> encRight (r1 :: Rt2)` (`C` reading leading `1`). -/
def cfgHalt (tl : zB) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  tl {{2}}> (encRight (r1 :: Rt2))

theorem step_cfgHalt_isNone (tl : zB) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (step target_tm (cfgHalt tl r1 Rt2)).isNone := by
  rcases r1 with ⟨_ | d, r⟩ <;>
    simp [cfgHalt, step, target_tm, encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons]


-- Recursive Helper: Leftward state-3 sweep across `oRun a`
theorem step_dl_oRun_0 (tl : zB) (d r : ℕ) (tr : zB) :
    ((oRun 0 +> tl) <{{3}} (rWord (d, r) +> tr)) [target_tm]⊢⁺
      (tl <{{4}} (rWord (d + 2, r) +> tr)) := by
  simp only [oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_dl_oRun_succ (a : ℕ) (tl : zB) (d r : ℕ) (tr : zB) :
    ((oRun (a + 1) +> tl) <{{3}} (rWord (d, r) +> tr)) [target_tm]⊢⁺
      ((oRun a +> tl) <{{3}} (rWord (d + 1, r) +> tr)) := by
  simp only [oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_dl_oRun (a : ℕ) (tl : zB) :
    ∀ (d r : ℕ) (tr : zB),
      ((oRun a +> tl) <{{3}} (rWord (d, r) +> tr)) [target_tm]⊢⁺
        (tl <{{4}} (rWord (d + a + 2, r) +> tr)) := by
  induction a with
  | zero =>
    intro d r tr
    simpa only [Nat.add_zero] using step_dl_oRun_0 tl d r tr
  | succ a ih =>
    intro d r tr
    have h1 := step_dl_oRun_succ a tl d r tr
    have h2 := ih (d + 1) r tr
    have heq : (d + 1) + a + 2 = d + (a + 1) + 2 := by omega
    rw [heq] at h2
    exact reachPlus_trans h1 h2

-- Mode mEL (<4) transitions
theorem step_mEL_nil (R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mFR [(0, 0)] R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mEL_0_0 (Lt R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((0, 0) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mFR (addZero1L (addZero1L Lt)) R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEL_0_succ (a : ℕ) (Lt R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((0, a + 1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mFR ((1, a) :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEL_1 (a : ℕ) (Lt R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((1, a) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mFR ((0, a + 1) :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mEL_zsucc2 (z a : ℕ) (Lt R : List (ℕ × ℕ)) :
    (evalSegCfg .mEL ((z + 2, a) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mFR ((0, 0) :: (z, a) :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mAR (0>) transitions
theorem step_mAR_nil (L : List (ℕ × ℕ)) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mBR (push1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_0_0 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mAR L ((0, 0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (addZero1L (addZero1L L)) Rt := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_0_1 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mAR L ((0, 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (push1L (addZero1L (addZero1L L))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_0_2_halt (L : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mAR L ((0, 2) :: r1 :: Rt2)) [target_tm]⊢⁺
      cfgHalt ([1, 1, 0, 0] +> encLeft L) r1 Rt2 := by
  simp only [evalSegCfg, applyView, cfgHalt, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mAR_0_r3 (r : ℕ) (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mAR L ((0, r + 3) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (addZero1L L) ((2, r) :: Rt) := by
  cases r <;>
    simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mAR_succ (d r : ℕ) (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mAR L ((d + 1, r) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mFR (addZero1L L) ((d, r) :: Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mBR (1>) transitions
theorem step_mBR_nil_nil :
    (evalSegCfg .mBR [] []) [target_tm]⊢⁺ evalSegCfg .mEL [] [(1, 0)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_zsucc_nil (z a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR ((z + 1, a) :: Lt) []) [target_tm]⊢⁺
      evalSegCfg .mEL ((z, a) :: Lt) [(1, 0)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_z0_nil (a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR ((0, a) :: Lt) []) [target_tm]⊢⁺
      evalSegCfg .mEL Lt [(a + 2, 0)] := by
  have h1 : (evalSegCfg .mBR ((0, a) :: Lt) []) [target_tm]⊢⁺
      ((oRun a +> encLeft Lt) <{{3}} (rWord (0, 0) +> (default : zB))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 0 default
  simpa only [Nat.zero_add, evalSegCfg, applyView, listblank_append_nil, encRight] using reachPlus_trans h1 h2

theorem step_mBR_0_0 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mFR (push1L (push1L L)) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_1 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (addZero1L (push1L (push1L L))) Rt := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← one_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_2 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 2) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (push1L (addZero1L (push1L (push1L L)))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_3_halt (L : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, 3) :: r1 :: Rt2)) [target_tm]⊢⁺
      cfgHalt ([1, 1, 0, 1, 1] +> encLeft L) r1 Rt2 := by
  simp only [evalSegCfg, applyView, cfgHalt, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_r4 (r : ℕ) (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((0, r + 4) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (push1L (push1L L)) ((2, r) :: Rt) := by
  cases r <;>
    simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mBR_1_0 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((1, 0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR (addZero1L (addZero1L (push1L L))) Rt := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← one_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_1_1 (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((1, 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (push1L (addZero1L (addZero1L (push1L L)))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_1_2_halt (L : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((1, 2) :: r1 :: Rt2)) [target_tm]⊢⁺
      cfgHalt ([1, 1, 0, 0, 1] +> encLeft L) r1 Rt2 := by
  simp only [evalSegCfg, applyView, cfgHalt, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_1_r3 (r : ℕ) (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((1, r + 3) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL (addZero1L (push1L L)) ((2, r) :: Rt) := by
  cases r <;>
    simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← one_cons_encLeft, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mBR_succ2 (d r : ℕ) (L Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mBR L ((d + 2, r) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mFR (addZero1L (push1L L)) ((d, r) :: Rt) := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, ← one_cons_encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mFR (5>) transitions
theorem step_mFR_nil_r (L : List (ℕ × ℕ)) :
    (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mAR (addZero1L L) [] := by
  simp only [evalSegCfg, applyView, ← zero_cons_encLeft, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mFR_z0_0_0 (a : ℕ) (Lt Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((0, a) :: Lt) ((0, 0) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mAR ((1, a + 1) :: Lt) Rt := by
  cases a <;>
    simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mFR_z0_0_1 (a : ℕ) (Lt Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((0, a) :: Lt) ((0, 1) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((0, 0) :: (0, a + 1) :: Lt) Rt := by
  cases a <;>
    simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mFR_z0_0_2_halt (a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((0, a) :: Lt) ((0, 2) :: r1 :: Rt2)) [target_tm]⊢⁺
      cfgHalt ([1, 1, 0, 1] +> (oRun a +> encLeft Lt)) r1 Rt2 := by
  cases a <;>
    simp only [evalSegCfg, applyView, cfgHalt, encLeft, lBlock, oRun, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mFR_z0_0_r3 (a r : ℕ) (Lt Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((0, a) :: Lt) ((0, r + 3) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL ((0, a + 1) :: Lt) ((2, r) :: Rt) := by
  cases a <;> cases r <;>
    simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, encRight, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mFR_z0_succ (a d r : ℕ) (Lt Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((0, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mFR ((0, a + 1) :: Lt) ((d, r) :: Rt) := by
  cases a <;>
    simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, encRight, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] <;>
    execute

theorem step_mFR_nil_0_0_nil :
    (evalSegCfg .mFR [] [(0, 0)]) [target_tm]⊢⁺ evalSegCfg .mEL [] [(1, 0)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mFR_nil_0_cons (r : ℕ) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mFR [] ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((1, r + 1) :: r1 :: Rt2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mFR_nil_succ (d r : ℕ) (Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR [] ((d + 1, r) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL [] ((1, 0) :: (d, r) :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mFR_z1_0_0_nil (a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((1, a) :: Lt) [(0, 0)]) [target_tm]⊢⁺
      evalSegCfg .mEL Lt [(a + 2, 0)] := by
  have h1 : (evalSegCfg .mFR ((1, a) :: Lt) [(0, 0)]) [target_tm]⊢⁺
      ((oRun a +> encLeft Lt) <{{3}} (rWord (0, 0) +> (default : zB))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 0 default
  simpa only [Nat.zero_add, evalSegCfg, applyView, listblank_append_nil, encRight] using reachPlus_trans h1 h2

theorem step_mFR_z1_0_cons (a r : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((1, a) :: Lt) ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL Lt ((a + 2, r + 1) :: r1 :: Rt2) := by
  have h1 : (evalSegCfg .mFR ((1, a) :: Lt) ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺
      ((oRun a +> encLeft Lt) <{{3}} (rWord (0, r + 1) +> encRight (r1 :: Rt2))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 (r + 1) (encRight (r1 :: Rt2))
  simpa only [Nat.zero_add, evalSegCfg, applyView, listblank_append_nil, encRight] using reachPlus_trans h1 h2

theorem step_mFR_z1_succ (a d r : ℕ) (Lt Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((1, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL Lt ((a + 2, 0) :: (d, r) :: Rt) := by
  have h1 : (evalSegCfg .mFR ((1, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺
      ((oRun a +> encLeft Lt) <{{3}} (rWord (0, 0) +> encRight ((d, r) :: Rt))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 0 (encRight ((d, r) :: Rt))
  simpa only [Nat.zero_add, evalSegCfg, applyView, listblank_append_nil, encRight] using reachPlus_trans h1 h2

theorem step_mFR_zsucc2_0_0_nil (z a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((z + 2, a) :: Lt) [(0, 0)]) [target_tm]⊢⁺
      evalSegCfg .mEL ((z, a) :: Lt) [(1, 0)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mFR_zsucc2_0_cons (z a r : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((z + 2, a) :: Lt) ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mEL ((z, a) :: Lt) ((1, r + 1) :: r1 :: Rt2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mFR_zsucc2_succ (z a d r : ℕ) (Lt Rt : List (ℕ × ℕ)) :
    (evalSegCfg .mFR ((z + 2, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mEL ((z, a) :: Lt) ((1, 0) :: (d, r) :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord, zRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute


-- Inductive rightward list-sweep across `(0, 0)` runs on `R` in mode `.mAR`
theorem step_mAR_sweep (R : List (ℕ × ℕ)) :
    ∀ (L : List (ℕ × ℕ)),
      modeOk .mAR (lTag L) (rTag R) = true → ValidL L → ValidR R →
      ∃ cfg', ((evalSegCfg .mAR L R) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R with
  | nil =>
    intro L hM hL _
    rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
    · have hok := ok_mAR_nil_nil hM
      exact ⟨evalCfg (.mBR, 1, [], []), step_mAR_nil [],
        Or.inl ⟨(.mBR, 1, [], []), ⟨hok.1, ⟨hok.2, trivial⟩, trivial⟩, rfl⟩⟩
    · rcases hL with ⟨hl1, hLt⟩
      have hok := ok_mAR_z0_nil (aClass a) (lTag Lt) hM hl1
      exact ⟨evalCfg (.mBR, 0, (0, a + 1) :: Lt, []), step_mAR_nil ((0, a) :: Lt),
        Or.inl ⟨(.mBR, 0, (0, a + 1) :: Lt, []),
          ⟨by simpa [lTag, aClass_succ] using hok.1,
           ⟨by simpa [aClass_succ] using hok.2, hLt⟩, trivial⟩, rfl⟩⟩
    · rcases hL with ⟨hl1, hLt⟩
      simp only [lTag, zClass_succ] at hM hl1
      have hok := ok_mAR_zsucc_nil (zClass z) (aClass a) (lTag Lt) hM hl1
      exact ⟨evalCfg (.mBR, 1, (z, a) :: Lt, []), step_mAR_nil ((z + 1, a) :: Lt),
        Or.inl ⟨(.mBR, 1, (z, a) :: Lt, []),
          ⟨hok.1, ⟨hok.2.1, hok.2.2, hLt⟩, trivial⟩, rfl⟩⟩
  | cons p Rt ih =>
    intro L hM hL hR
    rcases p with ⟨_ | _ | d, r⟩
    · have hRt := validR_tail (0, r) Rt hR
      rcases r with _ | _ | _ | r
      · rcases L with _ | ⟨⟨z, a⟩, Lt⟩
        · have hok := ok_mAR_d0_r0_nil (rTag Rt) hM
          rcases ih [] hok trivial hRt with ⟨cfg', h2, hpost⟩
          exact ⟨cfg', reachPlus_trans (step_mAR_0_0 [] Rt) h2, hpost⟩
        · rcases hL with ⟨hl1, hLt⟩
          have hok := ok_mAR_d0_r0_cons (zClass z) (aClass a) (lTag Lt) (rTag Rt) hM hl1
          have hM' : modeOk .mAR (lTag ((z + 2, a) :: Lt)) (rTag Rt) = true := by
            simpa [lTag, zClass_succ] using hok.1
          have hL' : ValidL ((z + 2, a) :: Lt) :=
            ⟨by simpa [zClass_succ] using hok.2, hLt⟩
          rcases ih ((z + 2, a) :: Lt) hM' hL' hRt with ⟨cfg', h2, hpost⟩
          exact ⟨cfg', reachPlus_trans (step_mAR_0_0 ((z, a) :: Lt) Rt) h2, hpost⟩
      · rcases L with _ | ⟨⟨z, a⟩, Lt⟩
        · have hok := ok_mAR_d0_r1_nil (rTag Rt) hM
          exact ⟨evalCfg (.mBR, 1, [], Rt), step_mAR_0_1 [] Rt,
            Or.inl ⟨(.mBR, 1, [], Rt), ⟨hok.1, ⟨hok.2, trivial⟩, hRt⟩, rfl⟩⟩
        · rcases hL with ⟨hl1, hLt⟩
          have hok := ok_mAR_d0_r1_cons (zClass z) (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mBR, 1, (z + 1, a) :: Lt, Rt), step_mAR_0_1 ((z, a) :: Lt) Rt,
            Or.inl ⟨(.mBR, 1, (z + 1, a) :: Lt, Rt),
              ⟨hok.1, ⟨by simpa [zClass_succ] using hok.2.1,
               by simpa [zClass_succ] using hok.2.2, hLt⟩, hRt⟩, rfl⟩⟩
      · rcases Rt with _ | ⟨r1, Rt2⟩
        · simp [ValidR] at hR
        · exact ⟨cfgHalt ([1, 1, 0, 0] +> encLeft L) r1 Rt2,
            step_mAR_0_2_halt L r1 Rt2, Or.inr (step_cfgHalt_isNone _ r1 Rt2)⟩
      · rcases Rt with _ | ⟨r1, Rt2⟩
        · simp [ValidR] at hR
        · rcases L with _ | ⟨⟨z, a⟩, Lt⟩
          · have hok := ok_mAR_d0_r3_nil hM
            exact ⟨evalCfg (.mEL, 0, [], (2, r) :: r1 :: Rt2), step_mAR_0_r3 r [] (r1 :: Rt2),
              Or.inl ⟨(.mEL, 0, [], (2, r) :: r1 :: Rt2),
                ⟨hok, trivial, Or.inl (by omega), hRt⟩, rfl⟩⟩
          · rcases hL with ⟨hl1, hLt⟩
            have hok := ok_mAR_d0_r3_cons (zClass z) (aClass a) (lTag Lt) hM hl1
            exact ⟨evalCfg (.mEL, 0, (z + 1, a) :: Lt, (2, r) :: r1 :: Rt2),
              step_mAR_0_r3 r ((z, a) :: Lt) (r1 :: Rt2),
              Or.inl ⟨(.mEL, 0, (z + 1, a) :: Lt, (2, r) :: r1 :: Rt2),
                ⟨by simpa [lTag, zClass_succ] using hok.1,
                 ⟨by simpa [zClass_succ] using hok.2, hLt⟩,
                 Or.inl (by omega), hRt⟩, rfl⟩⟩
    · have hR' := validR_of_le Rt (d' := 0) (by omega) hR
      rcases L with _ | ⟨⟨z, a⟩, Lt⟩
      · have hok := ok_mAR_d1_nil hM
        exact ⟨evalCfg (.mFR, 0, [], (0, r) :: Rt), step_mAR_succ 0 r [] Rt,
          Or.inl ⟨(.mFR, 0, [], (0, r) :: Rt), ⟨hok, trivial, hR'⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        have hok := ok_mAR_d1_cons (zClass z) (aClass a) (lTag Lt) hM hl1
        exact ⟨evalCfg (.mFR, 0, (z + 1, a) :: Lt, (0, r) :: Rt),
          step_mAR_succ 0 r ((z, a) :: Lt) Rt,
          Or.inl ⟨(.mFR, 0, (z + 1, a) :: Lt, (0, r) :: Rt),
            ⟨by simpa [lTag, zClass_succ] using hok.1,
             ⟨by simpa [zClass_succ] using hok.2, hLt⟩, hR'⟩, rfl⟩⟩
    · have hd12 := isD12_succ d r Rt
      have hR' := validR_of_le Rt (d' := d + 1) (by omega) hR
      rcases L with _ | ⟨⟨z, a⟩, Lt⟩
      · have hok := ok_mAR_d2_nil (rTag ((d + 1, r) :: Rt)) hM hd12
        exact ⟨evalCfg (.mFR, 0, [], (d + 1, r) :: Rt), step_mAR_succ (d + 1) r [] Rt,
          Or.inl ⟨(.mFR, 0, [], (d + 1, r) :: Rt), ⟨hok, trivial, hR'⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        have hok := ok_mAR_d2_cons (zClass z) (aClass a) (lTag Lt) (rTag ((d + 1, r) :: Rt)) hM hl1 hd12
        exact ⟨evalCfg (.mFR, 0, (z + 1, a) :: Lt, (d + 1, r) :: Rt),
          step_mAR_succ (d + 1) r ((z, a) :: Lt) Rt,
          Or.inl ⟨(.mFR, 0, (z + 1, a) :: Lt, (d + 1, r) :: Rt),
            ⟨by simpa [lTag, zClass_succ] using hok.1,
             ⟨by simpa [zClass_succ] using hok.2, hLt⟩, hR'⟩, rfl⟩⟩

-- Main macro-step closure theorem
theorem segmented_step_sound (m : SegMode) (k : ℕ) (Lt0 R : List (ℕ × ℕ))
    (hV : ValidSeg (m, k, Lt0, R)) :
    ∃ cfg', ((evalCfg (m, k, Lt0, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  dsimp only [ValidSeg] at hV
  rcases hV with ⟨hM, hL, hR⟩
  dsimp only [evalCfg]
  generalize hLdef : prepend00L k Lt0 = L at hM hL ⊢
  clear hLdef k Lt0
  cases m with
  | mEL =>
    rcases L with _ | ⟨⟨_ | _ | z, a⟩, Lt⟩
    · have hok := ok_mEL_nil (rTag R) hM
      exact ⟨evalCfg (.mFR, 1, [], R), step_mEL_nil R,
        Or.inl ⟨(.mFR, 1, [], R), ⟨hok.1, ⟨hok.2, trivial⟩, hR⟩, rfl⟩⟩
    · rcases hL with ⟨hl1, hLt⟩
      rcases a with _ | a
      · rcases Lt with _ | ⟨⟨z2, a2⟩, Lt2⟩
        · have hok := ok_mEL_0_0_nil (rTag R) hM hl1
          exact ⟨evalCfg (.mFR, 0, [], R), step_mEL_0_0 [] R,
            Or.inl ⟨(.mFR, 0, [], R), ⟨hok, trivial, hR⟩, rfl⟩⟩
        · rcases hLt with ⟨hl2, hLt2⟩
          have hok := ok_mEL_0_0_cons (zClass z2) (aClass a2) (lTag Lt2) (rTag R) hM hl1 hl2
          exact ⟨evalCfg (.mFR, 0, (z2 + 2, a2) :: Lt2, R), step_mEL_0_0 ((z2, a2) :: Lt2) R,
            Or.inl ⟨(.mFR, 0, (z2 + 2, a2) :: Lt2, R),
              ⟨by simpa [lTag, zClass_succ] using hok.1,
               ⟨by simpa [zClass_succ] using hok.2, hLt2⟩, hR⟩, rfl⟩⟩
      · simp only [lTag, zClass_zero, aClass_succ] at hM hl1
        have hok := ok_mEL_0_succ (aClass a) (lTag Lt) (rTag R) hM hl1
        exact ⟨evalCfg (.mFR, 0, (1, a) :: Lt, R), step_mEL_0_succ a Lt R,
          Or.inl ⟨(.mFR, 0, (1, a) :: Lt, R), ⟨hok.1, ⟨hok.2, hLt⟩, hR⟩, rfl⟩⟩
    · rcases hL with ⟨hl1, hLt⟩
      simp only [lTag, zClass_one] at hM hl1
      have hok := ok_mEL_1 (aClass a) (lTag Lt) (rTag R) hM hl1
      exact ⟨evalCfg (.mFR, 0, (0, a + 1) :: Lt, R), step_mEL_1 a Lt R,
        Or.inl ⟨(.mFR, 0, (0, a + 1) :: Lt, R),
          ⟨by simpa [lTag, zClass_zero, aClass_succ] using hok.1,
           ⟨by simpa [zClass_zero, aClass_succ] using hok.2, hLt⟩, hR⟩, rfl⟩⟩
    · rcases hL with ⟨hl1, hLt⟩
      simp only [lTag, zClass_succ] at hM hl1
      have hok := ok_mEL_zsucc2 (zClass z) (aClass a) (lTag Lt) (rTag R) hM hl1
      exact ⟨evalCfg (.mFR, 1, (z, a) :: Lt, R), step_mEL_zsucc2 z a Lt R,
        Or.inl ⟨(.mFR, 1, (z, a) :: Lt, R), ⟨hok.1, ⟨hok.2.1, hok.2.2, hLt⟩, hR⟩, rfl⟩⟩
  | mAR =>
    exact step_mAR_sweep R L hM hL hR
  | mBR =>
    rcases R with _ | ⟨⟨_ | _ | d, r⟩, Rt⟩
    · rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
      · have hok := ok_mBR_nil_nil hM
        exact ⟨evalCfg (.mEL, 0, [], [(1, 0)]), step_mBR_nil_nil,
          Or.inl ⟨(.mEL, 0, [], [(1, 0)]), ⟨hok, trivial, by omega, rfl⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        have ha0 := mBR_z0_nil_eq_zero a Lt hM
        have hok := ok_mBR_z0_nil (aClass a) (lTag Lt) hM hl1
        exact ⟨evalCfg (.mEL, 0, Lt, [(a + 2, 0)]), step_mBR_z0_nil a Lt,
          Or.inl ⟨(.mEL, 0, Lt, [(a + 2, 0)]), ⟨hok, hLt, by omega, rfl⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        simp only [lTag, zClass_succ] at hM hl1
        have hok := ok_mBR_zsucc_nil (zClass z) (aClass a) (lTag Lt) hM hl1
        exact ⟨evalCfg (.mEL, 0, (z, a) :: Lt, [(1, 0)]), step_mBR_zsucc_nil z a Lt,
          Or.inl ⟨(.mEL, 0, (z, a) :: Lt, [(1, 0)]), ⟨hok.1, ⟨hok.2, hLt⟩, by omega, rfl⟩, rfl⟩⟩
    · have hRt := validR_tail (0, r) Rt hR
      rcases r with _ | _ | _ | _ | r
      · rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
        · have hok := ok_mBR_d0_nil_r0 (rTag Rt) hM
          exact ⟨evalCfg (.mFR, 0, [(0, 1)], Rt), step_mBR_0_0 [] Rt,
            Or.inl ⟨(.mFR, 0, [(0, 1)], Rt), ⟨hok.1, ⟨hok.2, trivial⟩, hRt⟩, rfl⟩⟩
        · rcases hL with ⟨hl1, hLt⟩
          have hok := ok_mBR_d0_z0_r0 (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mFR, 0, (0, a + 2) :: Lt, Rt), step_mBR_0_0 ((0, a) :: Lt) Rt,
            Or.inl ⟨(.mFR, 0, (0, a + 2) :: Lt, Rt), ⟨hok.1, ⟨hok.2, hLt⟩, hRt⟩, rfl⟩⟩
        · rcases hL with ⟨hl1, hLt⟩
          simp only [lTag, zClass_succ] at hM hl1
          have hok := ok_mBR_d0_zsucc_r0 (zClass z) (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mFR, 0, (0, 1) :: (z, a) :: Lt, Rt), step_mBR_0_0 ((z + 1, a) :: Lt) Rt,
            Or.inl ⟨(.mFR, 0, (0, 1) :: (z, a) :: Lt, Rt), ⟨hok.1, ⟨hok.2.1, hok.2.2, hLt⟩, hRt⟩, rfl⟩⟩
      · rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
        · have hok := ok_mBR_d0_nil_r1 (rTag Rt) hM
          exact ⟨evalCfg (.mAR, 0, [(1, 1)], Rt), step_mBR_0_1 [] Rt,
            Or.inl ⟨(.mAR, 0, [(1, 1)], Rt), ⟨hok.1, ⟨hok.2, trivial⟩, hRt⟩, rfl⟩⟩
        · rcases hL with ⟨hl1, hLt⟩
          have hok := ok_mBR_d0_z0_r1 (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mAR, 0, (1, a + 2) :: Lt, Rt), step_mBR_0_1 ((0, a) :: Lt) Rt,
            Or.inl ⟨(.mAR, 0, (1, a + 2) :: Lt, Rt), ⟨hok.1, ⟨hok.2, hLt⟩, hRt⟩, rfl⟩⟩
        · rcases hL with ⟨hl1, hLt⟩
          simp only [lTag, zClass_succ] at hM hl1
          have hok := ok_mBR_d0_zsucc_r1 (zClass z) (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mAR, 0, (1, 1) :: (z, a) :: Lt, Rt), step_mBR_0_1 ((z + 1, a) :: Lt) Rt,
            Or.inl ⟨(.mAR, 0, (1, 1) :: (z, a) :: Lt, Rt), ⟨hok.1, ⟨hok.2.1, hok.2.2, hLt⟩, hRt⟩, rfl⟩⟩
      · rcases Rt with _ | ⟨r1, Rt2⟩
        · simp [ValidR] at hR
        · rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
          · have hok := ok_mBR_d0_nil_r2 (rTag (r1 :: Rt2)) hM
            exact ⟨evalCfg (.mBR, 1, [(0, 1)], r1 :: Rt2), step_mBR_0_2 [] (r1 :: Rt2),
              Or.inl ⟨(.mBR, 1, [(0, 1)], r1 :: Rt2),
                ⟨hok.1, ⟨hok.2.1, hok.2.2, trivial⟩, hRt⟩, rfl⟩⟩
          · rcases hL with ⟨hl1, hLt⟩
            have hok := ok_mBR_d0_z0_r2 (aClass a) (lTag Lt) (rTag (r1 :: Rt2)) hM hl1
            exact ⟨evalCfg (.mBR, 1, (0, a + 2) :: Lt, r1 :: Rt2),
              step_mBR_0_2 ((0, a) :: Lt) (r1 :: Rt2),
              Or.inl ⟨(.mBR, 1, (0, a + 2) :: Lt, r1 :: Rt2),
                ⟨hok.1, ⟨hok.2.1, hok.2.2, hLt⟩, hRt⟩, rfl⟩⟩
          · rcases hL with ⟨hl1, hLt⟩
            simp only [lTag, zClass_succ] at hM hl1
            have hok := ok_mBR_d0_zsucc_r2 (zClass z) (aClass a) (lTag Lt) (rTag (r1 :: Rt2)) hM hl1
            exact ⟨evalCfg (.mBR, 1, (0, 1) :: (z, a) :: Lt, r1 :: Rt2),
              step_mBR_0_2 ((z + 1, a) :: Lt) (r1 :: Rt2),
              Or.inl ⟨(.mBR, 1, (0, 1) :: (z, a) :: Lt, r1 :: Rt2),
                ⟨hok.1, ⟨hok.2.1, hok.2.2.1, hok.2.2.2, hLt⟩, hRt⟩, rfl⟩⟩
      · rcases Rt with _ | ⟨r1, Rt2⟩
        · simp [ValidR] at hR
        · exact ⟨cfgHalt ([1, 1, 0, 1, 1] +> encLeft L) r1 Rt2,
            step_mBR_0_3_halt L r1 Rt2, Or.inr (step_cfgHalt_isNone _ r1 Rt2)⟩
      · rcases Rt with _ | ⟨r1, Rt2⟩
        · simp [ValidR] at hR
        · rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
          · have hok := ok_mBR_d0_nil_r4 hM
            exact ⟨evalCfg (.mEL, 0, [(0, 1)], (2, r) :: r1 :: Rt2), step_mBR_0_r4 r [] (r1 :: Rt2),
              Or.inl ⟨(.mEL, 0, [(0, 1)], (2, r) :: r1 :: Rt2),
                ⟨hok.1, ⟨hok.2, trivial⟩, Or.inl (by omega), hRt⟩, rfl⟩⟩
          · rcases hL with ⟨hl1, hLt⟩
            have hok := ok_mBR_d0_z0_r4 (aClass a) (lTag Lt) hM hl1
            exact ⟨evalCfg (.mEL, 0, (0, a + 2) :: Lt, (2, r) :: r1 :: Rt2),
              step_mBR_0_r4 r ((0, a) :: Lt) (r1 :: Rt2),
              Or.inl ⟨(.mEL, 0, (0, a + 2) :: Lt, (2, r) :: r1 :: Rt2),
                ⟨hok.1, ⟨hok.2, hLt⟩, Or.inl (by omega), hRt⟩, rfl⟩⟩
          · rcases hL with ⟨hl1, hLt⟩
            simp only [lTag, zClass_succ] at hM hl1
            have hok := ok_mBR_d0_zsucc_r4 (zClass z) (aClass a) (lTag Lt) hM hl1
            exact ⟨evalCfg (.mEL, 0, (0, 1) :: (z, a) :: Lt, (2, r) :: r1 :: Rt2),
              step_mBR_0_r4 r ((z + 1, a) :: Lt) (r1 :: Rt2),
              Or.inl ⟨(.mEL, 0, (0, 1) :: (z, a) :: Lt, (2, r) :: r1 :: Rt2),
                ⟨hok.1, ⟨hok.2.1, hok.2.2, hLt⟩, Or.inl (by omega), hRt⟩, rfl⟩⟩
    · have hRt := validR_tail (1, r) Rt hR
      rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
      · cases not_ok_mBR_d12_nil .d1 hM rfl
      · rcases hL with ⟨hl1, hLt⟩
        rcases r with _ | _ | _ | r
        · have hok := ok_mBR_d1_z0_r0 (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mAR, 0, (2, a + 1) :: Lt, Rt), step_mBR_1_0 ((0, a) :: Lt) Rt,
            Or.inl ⟨(.mAR, 0, (2, a + 1) :: Lt, Rt),
              ⟨by simpa [lTag, zClass_two, aClass_succ] using hok.1,
               ⟨by simpa [zClass_two, aClass_succ] using hok.2, hLt⟩, hRt⟩, rfl⟩⟩
        · have hok := ok_mBR_d1_z0_r1 (aClass a) (lTag Lt) (rTag Rt) hM hl1
          exact ⟨evalCfg (.mBR, 1, (1, a + 1) :: Lt, Rt), step_mBR_1_1 ((0, a) :: Lt) Rt,
            Or.inl ⟨(.mBR, 1, (1, a + 1) :: Lt, Rt),
              ⟨hok.1, ⟨by simpa [aClass_succ] using hok.2.1,
               by simpa [aClass_succ] using hok.2.2, hLt⟩, hRt⟩, rfl⟩⟩
        · rcases Rt with _ | ⟨r1, Rt2⟩
          · simp [ValidR] at hR
          · exact ⟨cfgHalt ([1, 1, 0, 0, 1] +> encLeft ((0, a) :: Lt)) r1 Rt2,
              step_mBR_1_2_halt ((0, a) :: Lt) r1 Rt2, Or.inr (step_cfgHalt_isNone _ r1 Rt2)⟩
        · rcases Rt with _ | ⟨r1, Rt2⟩
          · simp [ValidR] at hR
          · have hok := ok_mBR_d1_z0_r3 (aClass a) (lTag Lt) hM hl1
            exact ⟨evalCfg (.mEL, 0, (1, a + 1) :: Lt, (2, r) :: r1 :: Rt2),
              step_mBR_1_r3 r ((0, a) :: Lt) (r1 :: Rt2),
              Or.inl ⟨(.mEL, 0, (1, a + 1) :: Lt, (2, r) :: r1 :: Rt2),
                ⟨by simpa [lTag, aClass_succ] using hok.1,
                 ⟨by simpa [aClass_succ] using hok.2, hLt⟩,
                 Or.inl (by omega), hRt⟩, rfl⟩⟩
      · simp only [lTag, zClass_succ] at hM
        cases not_ok_mBR_d12_zsucc (zClass z) (aClass a) .d1 hM rfl
    · rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
      · cases not_ok_mBR_d12_nil .d2 hM rfl
      · rcases hL with ⟨hl1, hLt⟩
        have hnn := isNonNilR_cons (d, r) Rt
        have hR' := validR_of_le Rt (d' := d) (by omega) hR
        have hok := ok_mBR_d2_z0 (aClass a) (lTag Lt) (rTag ((d, r) :: Rt)) hM hl1 hnn
        exact ⟨evalCfg (.mFR, 0, (1, a + 1) :: Lt, (d, r) :: Rt),
          step_mBR_succ2 d r ((0, a) :: Lt) Rt,
          Or.inl ⟨(.mFR, 0, (1, a + 1) :: Lt, (d, r) :: Rt),
            ⟨by simpa [lTag, aClass_succ] using hok.1,
             ⟨by simpa [aClass_succ] using hok.2, hLt⟩, hR'⟩, rfl⟩⟩
      · simp only [lTag, zClass_succ] at hM
        cases not_ok_mBR_d12_zsucc (zClass z) (aClass a) .d2 hM rfl
  | mFR =>
    rcases R with _ | ⟨⟨d, r⟩, Rt⟩
    · rcases L with _ | ⟨⟨z, a⟩, Lt⟩
      · have hok := ok_mFR_nil_nil hM
        exact ⟨evalCfg (.mAR, 0, [], []), step_mFR_nil_r [],
          Or.inl ⟨(.mAR, 0, [], []), ⟨hok, trivial, trivial⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        have hok := ok_mFR_cons_nil (zClass z) (aClass a) (lTag Lt) hM hl1
        exact ⟨evalCfg (.mAR, 0, (z + 1, a) :: Lt, []), step_mFR_nil_r ((z, a) :: Lt),
          Or.inl ⟨(.mAR, 0, (z + 1, a) :: Lt, []),
            ⟨by simpa [lTag, zClass_succ] using hok.1,
             ⟨by simpa [zClass_succ] using hok.2, hLt⟩, trivial⟩, rfl⟩⟩
    · have hnn := isNonNilR_cons (d, r) Rt
      rcases L with _ | ⟨⟨_ | _ | z, a⟩, Lt⟩
      · have hok := ok_mFR_nil_cons (rTag ((d, r) :: Rt)) hM hnn
        rcases d with _ | d
        · rcases Rt with _ | ⟨r1, Rt2⟩
          · have hr0 : r = 0 := hR.2
            subst hr0
            exact ⟨evalCfg (.mEL, 0, [], [(1, 0)]), step_mFR_nil_0_0_nil,
              Or.inl ⟨(.mEL, 0, [], [(1, 0)]), ⟨hok, trivial, by omega, rfl⟩, rfl⟩⟩
          · have hRt := validR_tail (0, r) (r1 :: Rt2) hR
            exact ⟨evalCfg (.mEL, 0, [], (1, r + 1) :: r1 :: Rt2),
              step_mFR_nil_0_cons r r1 Rt2,
              Or.inl ⟨(.mEL, 0, [], (1, r + 1) :: r1 :: Rt2),
                ⟨hok, trivial, Or.inl (by omega), hRt⟩, rfl⟩⟩
        · have hR' := validR_of_le Rt (d' := d) (by omega) hR
          exact ⟨evalCfg (.mEL, 0, [], (1, 0) :: (d, r) :: Rt),
            step_mFR_nil_succ d r Rt,
            Or.inl ⟨(.mEL, 0, [], (1, 0) :: (d, r) :: Rt),
              ⟨hok, trivial, Or.inl (by omega), hR'⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        rcases d with _ | _ | d
        · have hRt := validR_tail (0, r) Rt hR
          rcases r with _ | _ | _ | r
          · have hok := ok_mFR_z0_d0_r0 (aClass a) (lTag Lt) (rTag Rt) hM hl1
            exact ⟨evalCfg (.mAR, 0, (1, a + 1) :: Lt, Rt), step_mFR_z0_0_0 a Lt Rt,
              Or.inl ⟨(.mAR, 0, (1, a + 1) :: Lt, Rt),
                ⟨by simpa [lTag, aClass_succ] using hok.1,
                 ⟨by simpa [aClass_succ] using hok.2, hLt⟩, hRt⟩, rfl⟩⟩
          · have hok := ok_mFR_z0_d0_r1 (aClass a) (lTag Lt) (rTag Rt) hM hl1
            exact ⟨evalCfg (.mBR, 1, (0, a + 1) :: Lt, Rt), step_mFR_z0_0_1 a Lt Rt,
              Or.inl ⟨(.mBR, 1, (0, a + 1) :: Lt, Rt),
                ⟨hok.1, ⟨by simpa [aClass_succ] using hok.2.1,
                 by simpa [aClass_succ] using hok.2.2, hLt⟩, hRt⟩, rfl⟩⟩
          · rcases Rt with _ | ⟨r1, Rt2⟩
            · simp [ValidR] at hR
            · exact ⟨cfgHalt ([1, 1, 0, 1] +> (oRun a +> encLeft Lt)) r1 Rt2,
                step_mFR_z0_0_2_halt a Lt r1 Rt2, Or.inr (step_cfgHalt_isNone _ r1 Rt2)⟩
          · rcases Rt with _ | ⟨r1, Rt2⟩
            · simp [ValidR] at hR
            · have hok := ok_mFR_z0_d0_r3 (aClass a) (lTag Lt) hM hl1
              exact ⟨evalCfg (.mEL, 0, (0, a + 1) :: Lt, (2, r) :: r1 :: Rt2),
                step_mFR_z0_0_r3 a r Lt (r1 :: Rt2),
                Or.inl ⟨(.mEL, 0, (0, a + 1) :: Lt, (2, r) :: r1 :: Rt2),
                  ⟨by simpa [lTag, aClass_succ] using hok.1,
                   ⟨by simpa [aClass_succ] using hok.2, hLt⟩,
                   Or.inl (by omega), hRt⟩, rfl⟩⟩
        · have hR' := validR_of_le Rt (d' := 0) (by omega) hR
          have hok := ok_mFR_z0_d1 (aClass a) (lTag Lt) hM hl1
          exact ⟨evalCfg (.mFR, 0, (0, a + 1) :: Lt, (0, r) :: Rt), step_mFR_z0_succ a 0 r Lt Rt,
            Or.inl ⟨(.mFR, 0, (0, a + 1) :: Lt, (0, r) :: Rt),
              ⟨by simpa [lTag, aClass_succ] using hok.1,
               ⟨by simpa [aClass_succ] using hok.2, hLt⟩, hR'⟩, rfl⟩⟩
        · have hd12 := isD12_succ d r Rt
          have hR' := validR_of_le Rt (d' := d + 1) (by omega) hR
          have hok := ok_mFR_z0_d2 (aClass a) (lTag Lt) (rTag ((d + 1, r) :: Rt)) hM hl1 hd12
          exact ⟨evalCfg (.mFR, 0, (0, a + 1) :: Lt, (d + 1, r) :: Rt),
            step_mFR_z0_succ a (d + 1) r Lt Rt,
            Or.inl ⟨(.mFR, 0, (0, a + 1) :: Lt, (d + 1, r) :: Rt),
              ⟨by simpa [lTag, aClass_succ] using hok.1,
               ⟨by simpa [aClass_succ] using hok.2, hLt⟩, hR'⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        have hok := ok_mFR_z1_cons (aClass a) (lTag Lt) (rTag ((d, r) :: Rt)) hM hl1 hnn
        rcases d with _ | d
        · have ha1 := mFR_z1_d0_eq_one a Lt Rt r hM
          rcases Rt with _ | ⟨r1, Rt2⟩
          · have hr0 : r = 0 := hR.2
            subst hr0
            exact ⟨evalCfg (.mEL, 0, Lt, [(a + 2, 0)]), step_mFR_z1_0_0_nil a Lt,
              Or.inl ⟨(.mEL, 0, Lt, [(a + 2, 0)]), ⟨hok, hLt, by omega, rfl⟩, rfl⟩⟩
          · have hRt := validR_tail (0, r) (r1 :: Rt2) hR
            exact ⟨evalCfg (.mEL, 0, Lt, (a + 2, r + 1) :: r1 :: Rt2),
              step_mFR_z1_0_cons a r Lt r1 Rt2,
              Or.inl ⟨(.mEL, 0, Lt, (a + 2, r + 1) :: r1 :: Rt2),
                ⟨hok, hLt, Or.inl (by omega), hRt⟩, rfl⟩⟩
        · have hR' := validR_of_le Rt (d' := d) (by omega) hR
          exact ⟨evalCfg (.mEL, 0, Lt, (a + 2, 0) :: (d, r) :: Rt),
            step_mFR_z1_succ a d r Lt Rt,
            Or.inl ⟨(.mEL, 0, Lt, (a + 2, 0) :: (d, r) :: Rt),
              ⟨hok, hLt, Or.inr rfl, hR'⟩, rfl⟩⟩
      · rcases hL with ⟨hl1, hLt⟩
        simp only [lTag, zClass_succ] at hM hl1
        have hok := ok_mFR_zsucc2_cons (zClass z) (aClass a) (lTag Lt) (rTag ((d, r) :: Rt)) hM hl1 hnn
        rcases d with _ | d
        · rcases Rt with _ | ⟨r1, Rt2⟩
          · have hr0 : r = 0 := hR.2
            subst hr0
            exact ⟨evalCfg (.mEL, 0, (z, a) :: Lt, [(1, 0)]), step_mFR_zsucc2_0_0_nil z a Lt,
              Or.inl ⟨(.mEL, 0, (z, a) :: Lt, [(1, 0)]), ⟨hok.1, ⟨hok.2, hLt⟩, by omega, rfl⟩, rfl⟩⟩
          · have hRt := validR_tail (0, r) (r1 :: Rt2) hR
            exact ⟨evalCfg (.mEL, 0, (z, a) :: Lt, (1, r + 1) :: r1 :: Rt2),
              step_mFR_zsucc2_0_cons z a r Lt r1 Rt2,
              Or.inl ⟨(.mEL, 0, (z, a) :: Lt, (1, r + 1) :: r1 :: Rt2),
                ⟨hok.1, ⟨hok.2, hLt⟩, Or.inl (by omega), hRt⟩, rfl⟩⟩
        · have hR' := validR_of_le Rt (d' := d) (by omega) hR
          exact ⟨evalCfg (.mEL, 0, (z, a) :: Lt, (1, 0) :: (d, r) :: Rt),
            step_mFR_zsucc2_succ z a d r Lt Rt,
            Or.inl ⟨(.mEL, 0, (z, a) :: Lt, (1, 0) :: (d, r) :: Rt),
              ⟨hok.1, ⟨hok.2, hLt⟩, Or.inl (by omega), hR'⟩, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hV : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2.1 s.2.2.2 hV

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mEL, .mAR, .mBR, .mFR], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB
