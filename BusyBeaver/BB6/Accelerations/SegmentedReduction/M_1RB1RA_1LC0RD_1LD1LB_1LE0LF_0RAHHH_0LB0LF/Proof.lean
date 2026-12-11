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
# Busy Beaver Machine `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))

/-- Four boundary-aligned head modes of Active Holdout `797:`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`. -/
inductive SegMode where
  | mBR
  | mCL
  | mDL
  | mBL
deriving DecidableEq, Repr

/-- Residue-threshold class for zero-run `z`: `0, 1, 2, ≥3 odd, ≥4 even`. -/
inductive ZClass where
  | z0 | z1 | z2 | z3o | z4e
deriving DecidableEq, Repr

/-- Residue-threshold class for unary parameter `n`: `0, 1, ≥2 even, ≥3 odd`. -/
inductive PClass where
  | p0 | p1 | p2e | p3o
deriving DecidableEq, Repr

/-- Head-element tag of left pair stack `L : List (ℕ × ℕ)`. -/
inductive LTag where
  | nil
  | el (z : ZClass) (a : PClass)
deriving DecidableEq, Repr

/-- Head-element tag of right pair stack `R : List (ℕ × Bool)`. -/
inductive RTag where
  | nil
  | el (d : PClass) (b : Bool)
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

/-- Right half-tape nowhere-dense word `1^(d+1) ++ (if b then [0, 0] else [0])`, forbidding `[0, 0, 0, 1]`. -/
@[simp]
def rWord : ℕ × Bool → List (Fin 2)
  | (0, false) => [1, 0]
  | (0, true) => [1, 0, 0]
  | (d + 1, b) => 1 :: rWord (d, b)

/-- Tail of `rWord (d, b)` after peeling its leading `1`. -/
@[simp]
def rTail : ℕ × Bool → List (Fin 2)
  | (0, false) => [0]
  | (0, true) => [0, 0]
  | (d + 1, b) => 1 :: rTail (d, b)

theorem rWord_eq_cons_rTail (d : ℕ) (b : Bool) :
    rWord (d, b) = 1 :: rTail (d, b) := by
  induction d with
  | zero => cases b <;> simp only [rWord, rTail]
  | succ d ih => simp only [rWord, rTail, ih]

@[simp]
def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | p :: L => lBlock p +> encLeft L

@[simp]
def encRight : List (ℕ × Bool) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

@[simp]
def zClass : ℕ → ZClass
  | 0 => .z0
  | 1 => .z1
  | 2 => .z2
  | 3 => .z3o
  | 4 => .z4e
  | z + 5 => zClass (z + 3)

@[simp]
def zSucc : ZClass → ZClass
  | .z0 => .z1
  | .z1 => .z2
  | .z2 => .z3o
  | .z3o => .z4e
  | .z4e => .z3o

theorem zClass_succ : ∀ z : ℕ, zClass (z + 1) = zSucc (zClass z)
  | 0 | 1 | 2 | 3 | 4 => rfl
  | z + 5 => zClass_succ (z + 3)

@[simp]
def pClass : ℕ → PClass
  | 0 => .p0
  | 1 => .p1
  | 2 => .p2e
  | 3 => .p3o
  | n + 4 => pClass (n + 2)

@[simp]
def pSucc : PClass → PClass
  | .p0 => .p1
  | .p1 => .p2e
  | .p2e => .p3o
  | .p3o => .p2e

theorem pClass_succ : ∀ n : ℕ, pClass (n + 1) = pSucc (pClass n)
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => pClass_succ (n + 2)

@[simp]
def zAddP1 (zc : ZClass) : PClass → ZClass
  | .p0 => zSucc zc
  | .p1 => zSucc (zSucc zc)
  | .p2e => zSucc (zSucc (zSucc zc))
  | .p3o => zSucc (zSucc (zSucc (zSucc zc)))

theorem zClass_add_succ1 (z : ℕ) : ∀ d : ℕ, zClass (z + (d + 1)) = zAddP1 (zClass z) (pClass d)
  | 0 => by simp only [Nat.add_zero, pClass, zAddP1, zClass_succ]
  | 1 => by change zClass ((z + 1) + 1) = _; simp only [pClass, zAddP1, zClass_succ]
  | 2 => by change zClass (((z + 1) + 1) + 1) = _; simp only [pClass, zAddP1, zClass_succ]
  | 3 => by change zClass ((((z + 1) + 1) + 1) + 1) = _; simp only [pClass, zAddP1, zClass_succ]
  | d + 4 => by
    change zClass ((z + d) + 5) = zAddP1 (zClass z) (pClass (d + 2))
    rw [zClass]
    exact zClass_add_succ1 z (d + 2)

theorem half_split : ∀ a : ℕ, (∃ k, a = 2 * k) ∨ (∃ k, a = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | 1 => Or.inr ⟨0, rfl⟩
  | a + 2 =>
    match half_split a with
    | Or.inl ⟨k, hk⟩ => Or.inl ⟨k + 1, by omega⟩
    | Or.inr ⟨k, hk⟩ => Or.inr ⟨k + 1, by omega⟩

theorem pClass_two_mul : ∀ k : ℕ, pClass (2 * k) = .p0 ∨ pClass (2 * k) = .p2e
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl
  | k + 2 => pClass_two_mul (k + 1)

@[simp]
def lTag : List (ℕ × ℕ) → LTag
  | [] => .nil
  | (z, a) :: _ => .el (zClass z) (pClass a)

@[simp]
def rTag : List (ℕ × Bool) → RTag
  | [] => .nil
  | (d, b) :: _ => .el (pClass d) b

def rOk_0_false : RTag → Bool
  | .nil | .el .p0 false | .el .p0 true | .el .p1 false | .el .p1 true | .el .p2e false | .el .p3o false => true
  | _ => false

def rOk_0_true : RTag → Bool
  | .el .p0 false | .el .p0 true | .el .p1 false | .el .p1 true | .el .p2e false | .el .p3o false => true
  | _ => false

def rOk_1_false : RTag → Bool
  | .nil | .el .p0 false | .el .p0 true | .el .p1 false | .el .p1 true | .el .p2e false | .el .p3o false => true
  | _ => false

def rOk_1_true : RTag → Bool
  | .el .p0 false | .el .p0 true | .el .p1 false | .el .p1 true | .el .p2e false | .el .p3o false => true
  | _ => false

def rOk_2_false : RTag → Bool
  | .nil | .el .p1 false | .el .p1 true | .el .p2e false | .el .p3o false => true
  | _ => false

def rOk_3_false : RTag → Bool
  | .nil | .el .p1 false | .el .p1 true | .el .p2e false | .el .p3o false => true
  | _ => false

def rEdgeOk (dc : PClass) (b : Bool) (rt : RTag) : Bool :=
  match dc, b with
  | .p0, false => rOk_0_false rt
  | .p0, true => rOk_0_true rt
  | .p1, false => rOk_1_false rt
  | .p1, true => rOk_1_true rt
  | .p2e, false => rOk_2_false rt
  | .p2e, true => false
  | .p3o, false => rOk_3_false rt
  | .p3o, true => false


def mOk_BR_4 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o | .el .z1 .p1 | .el .z1 .p3o | .el .z3o .p1 | .el .z3o .p3o => true
  | _ => false

def mOk_CL_0 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p2e => true
  | _ => false

def mOk_CL_1 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p2e => true
  | _ => false

def mOk_CL_2 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p2e => true
  | _ => false

def mOk_CL_3 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o => true
  | _ => false

def mOk_CL_4 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p2e => true
  | _ => false

def mOk_CL_5 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o => true
  | _ => false

def mOk_CL_7 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o => true
  | _ => false

def mOk_DL_0 : LTag → Bool
  | .el .z0 .p0 | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_DL_1 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_DL_2 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_DL_3 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_DL_4 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_DL_5 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_DL_7 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o => true
  | _ => false

def mOk_BL_0 : LTag → Bool
  | .el .z2 .p1 | .el .z2 .p3o | .el .z3o .p1 | .el .z3o .p3o | .el .z4e .p1 | .el .z4e .p3o => true
  | _ => false

def mOk_BL_1 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o | .el .z2 .p0 | .el .z2 .p1 | .el .z2 .p2e | .el .z2 .p3o | .el .z3o .p1 | .el .z3o .p3o => true
  | _ => false

def mOk_BL_2 : LTag → Bool
  | .el .z0 .p1 | .el .z0 .p3o | .el .z2 .p1 | .el .z2 .p3o | .el .z3o .p1 | .el .z3o .p3o => true
  | _ => false

def mOk_BL_3 : LTag → Bool
  | .nil | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o | .el .z2 .p0 | .el .z2 .p1 | .el .z2 .p2e | .el .z2 .p3o | .el .z3o .p0 | .el .z3o .p1 | .el .z3o .p2e | .el .z3o .p3o | .el .z4e .p0 | .el .z4e .p1 | .el .z4e .p2e | .el .z4e .p3o => true
  | _ => false

def mOk_BL_4 : LTag → Bool
  | .nil | .el .z2 .p0 | .el .z2 .p1 | .el .z2 .p2e | .el .z2 .p3o | .el .z3o .p0 | .el .z3o .p1 | .el .z3o .p2e | .el .z3o .p3o | .el .z4e .p0 | .el .z4e .p1 | .el .z4e .p2e | .el .z4e .p3o => true
  | _ => false

def mOk_BL_5 : LTag → Bool
  | .nil | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o | .el .z2 .p0 | .el .z2 .p1 | .el .z2 .p2e | .el .z2 .p3o | .el .z3o .p0 | .el .z3o .p1 | .el .z3o .p2e | .el .z3o .p3o | .el .z4e .p0 | .el .z4e .p1 | .el .z4e .p2e | .el .z4e .p3o => true
  | _ => false

def mOk_BL_7 : LTag → Bool
  | .nil | .el .z0 .p1 | .el .z0 .p2e | .el .z0 .p3o | .el .z2 .p0 | .el .z2 .p1 | .el .z2 .p2e | .el .z2 .p3o | .el .z3o .p0 | .el .z3o .p1 | .el .z3o .p2e | .el .z3o .p3o | .el .z4e .p0 | .el .z4e .p1 | .el .z4e .p2e | .el .z4e .p3o => true
  | _ => false

def modeBR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => false
  | .el .p0 false => false
  | .el .p0 true => false
  | .el .p1 false => true
  | .el .p1 true => mOk_BR_4 lt
  | .el .p2e false => true
  | .el .p2e true => false
  | .el .p3o false => true
  | .el .p3o true => false

def modeCL (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_CL_0 lt
  | .el .p0 false => mOk_CL_1 lt
  | .el .p0 true => mOk_CL_2 lt
  | .el .p1 false => mOk_CL_3 lt
  | .el .p1 true => mOk_CL_4 lt
  | .el .p2e false => mOk_CL_5 lt
  | .el .p2e true => false
  | .el .p3o false => mOk_CL_7 lt
  | .el .p3o true => false

def modeDL (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_DL_0 lt
  | .el .p0 false => mOk_DL_1 lt
  | .el .p0 true => mOk_DL_2 lt
  | .el .p1 false => mOk_DL_3 lt
  | .el .p1 true => mOk_DL_4 lt
  | .el .p2e false => mOk_DL_5 lt
  | .el .p2e true => false
  | .el .p3o false => mOk_DL_7 lt
  | .el .p3o true => false

def modeBL (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_BL_0 lt
  | .el .p0 false => mOk_BL_1 lt
  | .el .p0 true => mOk_BL_2 lt
  | .el .p1 false => mOk_BL_3 lt
  | .el .p1 true => mOk_BL_4 lt
  | .el .p2e false => mOk_BL_5 lt
  | .el .p2e true => false
  | .el .p3o false => mOk_BL_7 lt
  | .el .p3o true => false

def modeOk (m : SegMode) (lt : LTag) (rt : RTag) : Bool :=
  match m with
  | .mBR => modeBR lt rt
  | .mCL => modeCL lt rt
  | .mDL => modeDL lt rt
  | .mBL => modeBL lt rt


@[simp]
def ValidR : List (ℕ × Bool) → Prop
  | [] => True
  | (d, b) :: Rt => rEdgeOk (pClass d) b (rTag Rt) = true ∧ ValidR Rt

abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × Bool)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def TailOkL : List (ℕ × ℕ) → Prop
  | [] => True
  | (z, a) :: Lt => (a = 0 → z ≤ 1) ∧ TailOkL Lt

@[simp]
def headBound : SegMode → ℕ
  | .mBR => 2
  | _ => 4

@[simp]
def ValidL (m : SegMode) : List (ℕ × ℕ) → Prop
  | [] => True
  | (z, a) :: Lt => (a = 0 → z ≤ headBound m) ∧ TailOkL Lt

@[simp]
def ValidSeg (s : SegState) : Prop :=
  modeOk s.1 (lTag s.2.1) (rTag s.2.2) = true ∧ ValidR s.2.2 ∧ ValidL s.1 s.2.1

@[simp]
def topOnesR : List (ℕ × Bool) → ℕ
  | [] => 0
  | (d, _) :: _ => d + 1

@[simp]
def restWordsR : List (ℕ × Bool) → List (List (Fin 2))
  | [] => []
  | (_, b) :: Rt => rTail (0, b) :: Rt.map rWord

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] (topOnesR s.2.2), .finWord (restWordsR s.2.2)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lBlock)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem pow_one_append_rTail : ∀ (d : ℕ) (b : Bool),
    (([1] : List (Fin 2)) ^ (d + 1)) ++ rTail (0, b) = rWord (d, b)
  | 0, false => by simp [HPow.hPow, List.replicate, List.flatten]
  | 0, true => by simp [HPow.hPow, List.replicate, List.flatten]
  | d + 1, b => by
    have ih := pow_one_append_rTail d b
    simp only [HPow.hPow, List.replicate, List.flatten, List.append_eq, List.cons_append, List.nil_append] at ih ⊢
    simpa only [rWord] using congrArg ((1 : Fin 2) :: ·) ih

theorem evalSegRegion_lBlock (L : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (L.map lBlock)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lBlock p) (evalSegRegion (.finWord (rest.map lBlock))) default

theorem evalSegRegion_rWord (R : List (ℕ × Bool)) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord p) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    evalSegmentedHalf (segsL (m, L, R)) = encRight R := by
  cases R with
  | nil => simp [segsL, topOnesR, restWordsR, evalSegmentedHalf, evalSegRegion, encRight, listblank_append_nil]
  | cons p Rt =>
    rcases p with ⟨d, b⟩
    simp only [segsL, topOnesR, restWordsR, evalSegmentedHalf, evalSegRegion]
    rw [append_assoc_blank (rTail (0, b)) (evalSegRegion (.finWord (Rt.map rWord))) default,
        evalSegRegion_rWord Rt,
        ← append_assoc_blank (([1] : List (Fin 2)) ^ (d + 1)) (rTail (0, b)) (encRight Rt),
        pow_one_append_rTail d b, encRight]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    evalSegmentedHalf (segsR (m, L, R)) = encLeft L :=
  evalSegRegion_lBlock L

theorem encRight_nth_zero (p : ℕ × Bool) (R : List (ℕ × Bool)) :
    (encRight (p :: R)).nth 0 = 1 := by
  rcases p with ⟨_ | d, _ | _⟩ <;>
    simp only [encRight, rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_0001_rWord_nil (d : ℕ) (b : Bool) :
    WordRunStack.NoFactor [0, 0, 0, 1] (rWord (d, b) +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  induction d with
  | zero =>
    cases b <;> (
      simp only [rWord, ListBlank.append, zero_cons_default]
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) default hd 0
        (by decide) (by rw [WordRunStack.nth_cons_zero]; decide))
  | succ d ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_rWord_cons (d : ℕ) (b : Bool) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (rWord (d, b) +> t) := by
  induction d with
  | zero =>
    cases b with
    | false =>
      simp only [rWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    | true =>
      simp only [rWord, ListBlank.append]
      have h0 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
          (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
      have h00 : WordRunStack.NoFactor [0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> t) :=
        WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (0 : Fin 2) _ h0 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, ht0]; decide)
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ h00 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ d ih =>
    simp only [rWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0001_encRight :
    ∀ R : List (ℕ × Bool), WordRunStack.NoFactor [0, 0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | [(d, b)] => noFactor_0001_rWord_nil d b
  | (d, b) :: p :: R =>
    noFactor_0001_rWord_cons d b (encRight (p :: R)) (encRight_nth_zero p R)
      (noFactor_0001_encRight (p :: R))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_0001_encRight R)

abbrev Safe7 (t : zB) : Prop :=
  t.nth 0 = 1 ∨ t.nth 1 = 1 ∨ t.nth 2 = 1 ∨ t.nth 3 = 1 ∨ t.nth 4 = 0 ∨ t.nth 5 = 1

theorem noFactor_w7_zero_of_safe7 (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] t) (hs : Safe7 t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] ((0 : Fin 2) >> t) := by
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 0 t ht 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h0]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 0 t ht 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h1]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 0 t ht 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h2]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 0 t ht 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h3]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 0 t ht 5 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h4]; decide)
  · exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 0 t ht 6 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h5]; decide)

theorem noFactor_w7_one_cons (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] ((1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1, 0] 1 t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_w7_oRun_succ (a : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] t) (hs : Safe7 t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] (oRun (a + 1) +> t) ∧
      (oRun (a + 1) +> t).nth 0 = 1 ∧ (oRun (a + 1) +> t).nth 1 = 1 := by
  induction a with
  | zero =>
    simp only [oRun, ListBlank.append]
    have h0 := noFactor_w7_zero_of_safe7 t ht hs
    have h1 := noFactor_w7_one_cons _ h0
    refine ⟨noFactor_w7_one_cons _ h1, WordRunStack.nth_cons_zero 1 _, ?_⟩
    rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
  | succ a ih =>
    simp only [oRun, ListBlank.append]
    refine ⟨noFactor_w7_one_cons _ ih.1, WordRunStack.nth_cons_zero 1 _, ?_⟩
    rw [WordRunStack.nth_cons_succ]
    exact ih.2.1

theorem noFactor_w7_lBlock_five_zeros (k : ℕ) (a : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] t) (hs : Safe7 t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] (lBlock (k + 5, a + 1) +> t) ∧
      (lBlock (k + 5, a + 1) +> t).nth 0 = 0 ∧
      (lBlock (k + 5, a + 1) +> t).nth 1 = 0 ∧
      (lBlock (k + 5, a + 1) +> t).nth 2 = 0 ∧
      (lBlock (k + 5, a + 1) +> t).nth 3 = 0 ∧
      (lBlock (k + 5, a + 1) +> t).nth 4 = 0 := by
  induction k with
  | zero =>
    rcases noFactor_w7_oRun_succ a t ht hs with ⟨hu, hu0, hu1⟩
    simp only [Nat.zero_add, lBlock, ListBlank.append]
    have hz1 := noFactor_w7_zero_of_safe7 _ hu (Or.inl hu0)
    have hz2 := noFactor_w7_zero_of_safe7 _ hz1 (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ]; exact hu0)))
    have hz3 := noFactor_w7_zero_of_safe7 _ hz2 (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0))))
    have hz4 := noFactor_w7_zero_of_safe7 _ hz3 (Or.inr (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0)))))
    have hz5 := noFactor_w7_zero_of_safe7 _ hz4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]
      exact hu1))))))
    refine ⟨hz5, WordRunStack.nth_cons_zero 0 _, ?_, ?_, ?_, ?_⟩
    · rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
    · rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
    · rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
    · rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]
  | succ k ih =>
    rcases ih with ⟨hv, hv0, hv1, hv2, hv3, hv4⟩
    have hstep : lBlock (k + 1 + 5, a + 1) = 0 :: lBlock (k + 5, a + 1) := by
      rw [show k + 1 + 5 = (k + 5) + 1 by omega]; simp only [lBlock]
    rw [hstep]
    simp only [ListBlank.append]
    refine ⟨noFactor_w7_zero_of_safe7 _ hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv4))))),
      WordRunStack.nth_cons_zero 0 _, ?_, ?_, ?_, ?_⟩
    · rw [WordRunStack.nth_cons_succ]; exact hv0
    · rw [WordRunStack.nth_cons_succ]; exact hv1
    · rw [WordRunStack.nth_cons_succ]; exact hv2
    · rw [WordRunStack.nth_cons_succ]; exact hv3

theorem noFactor_w7_lBlock_succ (z a : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] t) (hs : Safe7 t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] (lBlock (z, a + 1) +> t) ∧
      Safe7 (lBlock (z, a + 1) +> t) := by
  rcases noFactor_w7_oRun_succ a t ht hs with ⟨hu, hu0, hu1⟩
  rcases z with _ | _ | _ | _ | _ | k
  · simpa only [lBlock] using And.intro hu (Or.inl hu0)
  · simp only [lBlock, ListBlank.append]
    exact ⟨noFactor_w7_zero_of_safe7 _ hu (Or.inl hu0),
      Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ]; exact hu0))⟩
  · simp only [lBlock, ListBlank.append]
    have hz1 := noFactor_w7_zero_of_safe7 _ hu (Or.inl hu0)
    have hs1 : Safe7 ((0 : Fin 2) >> (oRun (a + 1) +> t)) :=
      Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ]; exact hu0))
    exact ⟨noFactor_w7_zero_of_safe7 _ hz1 hs1,
      Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0)))⟩
  · simp only [lBlock, ListBlank.append]
    have hz1 := noFactor_w7_zero_of_safe7 _ hu (Or.inl hu0)
    have hz2 := noFactor_w7_zero_of_safe7 _ hz1 (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ]; exact hu0)))
    exact ⟨noFactor_w7_zero_of_safe7 _ hz2 (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0)))),
      Or.inr (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0))))⟩
  · simp only [lBlock, ListBlank.append]
    have hz1 := noFactor_w7_zero_of_safe7 _ hu (Or.inl hu0)
    have hz2 := noFactor_w7_zero_of_safe7 _ hz1 (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ]; exact hu0)))
    have hz3 := noFactor_w7_zero_of_safe7 _ hz2 (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0))))
    exact ⟨noFactor_w7_zero_of_safe7 _ hz3 (Or.inr (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]; exact hu0))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ]
        exact hu1)))))⟩
  · rcases noFactor_w7_lBlock_five_zeros k a t ht hs with ⟨hv, _, _, _, _, hv4⟩
    exact ⟨hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv4))))⟩

theorem noFactor_w7_tail :
    ∀ Lt : List (ℕ × ℕ), TailOkL Lt →
      WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] (encLeft Lt) ∧ Safe7 (encLeft Lt)
  | [], _ =>
    ⟨WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1, 0] 5 (by decide) (by decide),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | (z, 0) :: Lt, ⟨hz, hLt⟩ => by
    rcases noFactor_w7_tail Lt hLt with ⟨ht, hs⟩
    have h0 := noFactor_w7_zero_of_safe7 (encLeft Lt) ht hs
    have hu0 := noFactor_w7_one_cons _ h0
    rcases z with _ | _ | z
    · simpa only [encLeft, lBlock, oRun, ListBlank.append] using
        And.intro hu0 (Or.inl (WordRunStack.nth_cons_zero 1 _))
    · simp only [encLeft, lBlock, oRun, ListBlank.append]
      exact ⟨noFactor_w7_zero_of_safe7 _ hu0 (Or.inl (WordRunStack.nth_cons_zero 1 _)),
        Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]))⟩
    · omega
  | (z, a + 1) :: Lt, ⟨_, hLt⟩ => by
    rcases noFactor_w7_tail Lt hLt with ⟨ht, hs⟩
    simpa only [encLeft] using noFactor_w7_lBlock_succ z a (encLeft Lt) ht hs

theorem noFactor_w7_encLeft (m : SegMode) (L : List (ℕ × ℕ)) (hL : ValidL m L) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1, 0] (encLeft L) := by
  rcases L with _ | ⟨⟨z, _ | a⟩, Lt⟩
  · exact WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1, 0] 5 (by decide) (by decide)
  · rcases hL with ⟨hz, hLt⟩
    have hz4 : z ≤ 4 := by
      have hb : headBound m ≤ 4 := by cases m <;> decide
      exact Nat.le_trans (hz rfl) hb
    rcases noFactor_w7_tail Lt hLt with ⟨ht, hs⟩
    have hu0 := noFactor_w7_one_cons _ (noFactor_w7_zero_of_safe7 (encLeft Lt) ht hs)
    rcases z with _ | _ | _ | _ | _ | z
    · simpa only [encLeft, lBlock, oRun, ListBlank.append] using hu0
    · simp only [encLeft, lBlock, oRun, ListBlank.append]
      exact noFactor_w7_zero_of_safe7 _ hu0 (Or.inl (WordRunStack.nth_cons_zero 1 _))
    · simp only [encLeft, lBlock, oRun, ListBlank.append]
      have hz1 := noFactor_w7_zero_of_safe7 _ hu0 (Or.inl (WordRunStack.nth_cons_zero 1 _))
      exact noFactor_w7_zero_of_safe7 _ hz1 (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])))
    · simp only [encLeft, lBlock, oRun, ListBlank.append]
      have hz1 := noFactor_w7_zero_of_safe7 _ hu0 (Or.inl (WordRunStack.nth_cons_zero 1 _))
      have hz2 := noFactor_w7_zero_of_safe7 _ hz1 (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])))
      exact noFactor_w7_zero_of_safe7 _ hz2 (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]))))
    · simp only [encLeft, lBlock, oRun, ListBlank.append]
      have hz1 := noFactor_w7_zero_of_safe7 _ hu0 (Or.inl (WordRunStack.nth_cons_zero 1 _))
      have hz2 := noFactor_w7_zero_of_safe7 _ hz1 (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])))
      have hz3 := noFactor_w7_zero_of_safe7 _ hz2 (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]))))
      exact noFactor_w7_zero_of_safe7 _ hz3 (Or.inr (Or.inr (Or.inr (Or.inl (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero])))))
    · omega
  · rcases hL with ⟨_, hLt⟩
    rcases noFactor_w7_tail Lt hLt with ⟨ht, hs⟩
    exact (noFactor_w7_lBlock_succ z a (encLeft Lt) ht hs).1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 0, 1, 0]
    (fun ⟨m, L, _⟩ hV => by rw [evalSegmentedHalf_segsR]; exact noFactor_w7_encLeft m L hV.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id []) (encLeft L))
  | .mCL, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mDL, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))
  | .mBL, L, R => (applyView (.id []) (encRight R)) <{{1}} (applyView (.id []) (encLeft L))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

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
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

@[simp]
def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, a) :: Lt => (0, a + 1) :: Lt
  | (z + 1, a) :: Lt => (0, 0) :: (z, a) :: Lt

@[simp]
def addZero1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, a) :: Lt => (z + 1, a) :: Lt

@[simp]
def addZeroL : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | k, (z, a) :: Lt => (z + k, a) :: Lt

@[simp]
def peel1L : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, Lt => addZero1L Lt
  | a + 1, Lt => (0, a) :: Lt

def push1Tag : LTag → LTag
  | .nil => .el .z0 .p0
  | .el .z0 a => .el .z0 (pSucc a)
  | .el _ _ => .el .z0 .p0

theorem lTag_push1L (L : List (ℕ × ℕ)) :
    lTag (push1L L) = push1Tag (lTag L) := by
  rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
  · rfl
  · simp only [push1L, lTag, zClass, pClass_succ, push1Tag]
  · simp only [push1L, lTag, zClass, pClass, zClass_succ]
    cases zClass z <;> rfl

theorem one_cons_encLeft (L : List (ℕ × ℕ)) :
    (1 : Fin 2) >> encLeft L = encLeft (push1L L) := by
  rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩ <;>
    simp [push1L, encLeft, lBlock, oRun, ListBlank.append, zero_cons_default]

theorem zero_cons_encLeft (L : List (ℕ × ℕ)) :
    (0 : Fin 2) >> encLeft L = encLeft (addZero1L L) := by
  rcases L with _ | ⟨⟨z, a⟩, Lt⟩ <;>
    simp [addZero1L, encLeft, lBlock, ListBlank.append, zero_cons_default]

theorem addZeroL_addZero1L (k : ℕ) (L : List (ℕ × ℕ)) :
    addZeroL k (addZero1L L) = addZeroL (k + 1) L := by
  rcases L with _ | ⟨⟨z, a⟩, Lt⟩
  · rfl
  · simp only [addZero1L, addZeroL]; congr 2; omega

theorem oRun_append_encLeft (a : ℕ) (Lt : List (ℕ × ℕ)) :
    oRun a +> encLeft Lt = (1 : Fin 2) >> encLeft (peel1L a Lt) := by
  cases a with
  | zero => simp [oRun, peel1L, ListBlank.append, zero_cons_encLeft]
  | succ a => simp [oRun, peel1L, encLeft, lBlock, ListBlank.append]

theorem reachPlus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

@[simp]
def s₀ : SegState := (.mCL, [(0, 0)], [(0, false)])

theorem valid_s₀ : ValidSeg s₀ := ⟨rfl, ⟨rfl, trivial⟩, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, trivial⟩⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, evalSegCfg, applyView, encLeft, encRight, lBlock, oRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

-- Recursive Helper 1: Leftward state-3 sweep across `oRun a`
theorem step_dl_oRun_0 (tl : zB) (d : ℕ) (b : Bool) (tr : zB) :
    ((rWord (d, b) +> tr) {{0}}> (oRun 0 +> tl)) [target_tm]⊢⁺
      ((rWord (d + 2, b) +> tr) {{1}}> tl) := by
  simp only [oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_dl_oRun_succ (a : ℕ) (tl : zB) (d : ℕ) (b : Bool) (tr : zB) :
    ((rWord (d, b) +> tr) {{0}}> (oRun (a + 1) +> tl)) [target_tm]⊢⁺
      ((rWord (d + 1, b) +> tr) {{0}}> (oRun a +> tl)) := by
  simp only [oRun, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_dl_oRun (a : ℕ) (tl : zB) :
    ∀ (d : ℕ) (b : Bool) (tr : zB),
      ((rWord (d, b) +> tr) {{0}}> (oRun a +> tl)) [target_tm]⊢⁺
        ((rWord (d + a + 2, b) +> tr) {{1}}> tl) := by
  induction a with
  | zero =>
    intro d b tr
    simpa only [Nat.add_zero] using step_dl_oRun_0 tl d b tr
  | succ a ih =>
    intro d b tr
    have h1 := step_dl_oRun_succ a tl d b tr
    have h2 := ih (d + 1) b tr
    have heq : (d + 1) + a + 2 = d + (a + 1) + 2 := by omega
    rw [heq] at h2
    exact reachPlus_trans h1 h2

-- Recursive Helper 2: Rightward state-5 sweep across `rTail (d, b)`
@[simp]
def frTailAfter (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : SegState :=
  match b with
  | false => (.mBL, addZeroL (d + 1) L, Rt)
  | true => (.mCL, push1L (addZeroL (d + 1) L), Rt)

theorem step_fr_rTail_0_false (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    ((rTail (0, false) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺
      evalSegCfg .mBL (addZero1L L) Rt := by
  simp only [rTail, evalSegCfg, applyView, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_fr_rTail_0_true (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    ((rTail (0, true) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺
      evalSegCfg .mCL (push1L (addZero1L L)) Rt := by
  simp only [rTail, evalSegCfg, applyView, ← one_cons_encLeft, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_fr_rTail_succ (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    ((rTail (d + 1, b) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺
      ((rTail (d, b) +> encRight Rt) <{{5}} (encLeft (addZero1L L))) := by
  simp only [rTail, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_fr_rTail (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) :
    ∀ L : List (ℕ × ℕ),
      ((rTail (d, b) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺
        evalCfg (frTailAfter d b L Rt) := by
  induction d with
  | zero =>
    intro L
    have hz : addZeroL 1 L = addZero1L L := by
      rcases L with _ | ⟨⟨z, a⟩, Lt⟩ <;> rfl
    cases b with
    | false => simpa only [frTailAfter, evalCfg, hz] using step_fr_rTail_0_false L Rt
    | true => simpa only [frTailAfter, evalCfg, hz] using step_fr_rTail_0_true L Rt
  | succ d ih =>
    intro L
    have h1 := step_fr_rTail_succ d b L Rt
    have h2 := ih (addZero1L L)
    have hz : addZeroL (d + 1) (addZero1L L) = addZeroL (d + 2) L := addZeroL_addZero1L (d + 1) L
    cases b <;> (
      simp only [frTailAfter, evalCfg, hz] at h2 ⊢
      exact reachPlus_trans h1 h2)

-- Mode mCL (0>) transitions
theorem step_mCL_nil (L : List (ℕ × ℕ)) :
    (evalSegCfg .mCL L []) [target_tm]⊢⁺ evalSegCfg .mDL (push1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCL_0_false (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mCL L ((0, false) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (push1L (push1L L)) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mCL_0_true (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mCL L ((0, true) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL (push1L (push1L (push1L L))) Rt := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mCL_succ (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mCL L ((d + 1, b) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBL (push1L L) ((d, b) :: Rt) := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mDL (1>) transitions
theorem step_mDL_0_nil (a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mDL ((0, a) :: Lt) []) [target_tm]⊢⁺
      evalSegCfg .mBR Lt [(a + 2, false)] := by
  have h1 : (evalSegCfg .mDL ((0, a) :: Lt) []) [target_tm]⊢⁺
      ((rWord (0, false) +> default) {{0}}> (oRun a +> encLeft Lt)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 false default
  rw [Nat.zero_add] at h2
  exact reachPlus_trans h1 h2

theorem step_mDL_cons (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mDL L ((d, b) :: Rt)) [target_tm]⊢⁺
      evalCfg (frTailAfter d b (addZero1L L) Rt) := by
  have h1 : (evalSegCfg .mDL L ((d, b) :: Rt)) [target_tm]⊢⁺
      ((rTail (d, b) +> encRight Rt) <{{5}} (encLeft (addZero1L L))) := by
    simp only [evalSegCfg, applyView, encRight, rWord_eq_cons_rTail, ← zero_cons_encLeft,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  exact reachPlus_trans h1 (step_fr_rTail d b Rt (addZero1L L))

-- Mode mBR (<4) transitions
theorem step_mBR_nil (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mCL [(0, 0)] R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_zsucc (z a : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR ((z + 1, a) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mCL (push1L ((z, a) :: Lt)) R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, ← one_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_0_nil (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR [(0, 0)] R) [target_tm]⊢⁺
      evalSegCfg .mBR [] ((1, false) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, oRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBR_0_0_zsucc (z2 a2 : ℕ) (Lt2 : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR ((0, 0) :: (z2 + 1, a2) :: Lt2) R) [target_tm]⊢⁺
      evalSegCfg .mBR ((z2, a2) :: Lt2) ((1, false) :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, oRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_0_0 (a2 : ℕ) (Lt2 : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR ((0, 0) :: (0, a2) :: Lt2) R) [target_tm]⊢⁺
      evalSegCfg .mBR Lt2 ((a2 + 2, false) :: R) := by
  have h1 : (evalSegCfg .mBR ((0, 0) :: (0, a2) :: Lt2) R) [target_tm]⊢⁺
      ((rWord (0, false) +> encRight R) {{0}}> (oRun a2 +> encLeft Lt2)) := by
    simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  have h2 := step_dl_oRun a2 (encLeft Lt2) 0 false (encRight R)
  rw [Nat.zero_add] at h2
  exact reachPlus_trans h1 h2

theorem step_mBR_0_1 (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR ((0, 1) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL (addZeroL 3 Lt) R := by
  have hz : addZero1L (addZero1L (addZero1L Lt)) = addZeroL 3 Lt := by
    rcases Lt with _ | ⟨⟨z, a⟩, Ltt⟩ <;> rfl
  rw [← hz]
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBR_0_succ2 (a : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) :
    (evalSegCfg .mBR ((0, a + 2) :: Lt) R) [target_tm]⊢⁺
      evalSegCfg .mBL ((2, a) :: Lt) R := by
  simp only [evalSegCfg, applyView, encLeft, lBlock, oRun,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mBL (4>) non-halting transitions
theorem step_mBL_nil (L : List (ℕ × ℕ)) :
    (evalSegCfg .mBL L []) [target_tm]⊢⁺ evalSegCfg .mCL (push1L L) [] := by
  simp only [evalSegCfg, applyView, ← one_cons_encLeft, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBL_z0_0_false (a : ℕ) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((0, a) :: Lt) ((0, false) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCL (push1L (addZero1L (addZero1L (peel1L a Lt)))) Rt := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, oRun_append_encLeft, rWord,
    ← one_cons_encLeft, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_z0_0_true (a : ℕ) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((0, a) :: Lt) ((0, true) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDL (push1L (push1L (addZero1L (addZero1L (peel1L a Lt))))) Rt := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, oRun_append_encLeft, rWord,
    ← one_cons_encLeft, ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_z0_succ (a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((0, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBL (addZero1L (addZero1L (peel1L a Lt))) ((d, b) :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, oRun_append_encLeft, rWord,
    ← zero_cons_encLeft,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_nil_0_false_nil :
    (evalSegCfg .mBL [] [(0, false)]) [target_tm]⊢⁺
      evalSegCfg .mBR [] [(1, false)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBL_z1_0_false_nil (a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mBL ((1, a) :: Lt) [(0, false)]) [target_tm]⊢⁺
      evalSegCfg .mBR Lt [(a + 2, false)] := by
  have h1 : (evalSegCfg .mBL ((1, a) :: Lt) [(0, false)]) [target_tm]⊢⁺
      ((rWord (0, false) +> default) {{0}}> (oRun a +> encLeft Lt)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 false default
  rw [Nat.zero_add] at h2
  exact reachPlus_trans h1 h2

theorem step_mBL_zsucc2_0_false_nil (z a : ℕ) (Lt : List (ℕ × ℕ)) :
    (evalSegCfg .mBL ((z + 2, a) :: Lt) [(0, false)]) [target_tm]⊢⁺
      evalSegCfg .mBR ((z, a) :: Lt) [(1, false)] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBL_nil_0_false_cons (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (evalSegCfg .mBL [] ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mBR [] ((1, true) :: r1 :: Rt2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBL_z1_0_false_cons (a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((1, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mBR Lt ((a + 2, true) :: r1 :: Rt2) := by
  have h1 : (evalSegCfg .mBL ((1, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺
      ((rWord (0, true) +> encRight (r1 :: Rt2)) {{0}}> (oRun a +> encLeft Lt)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 true (encRight (r1 :: Rt2))
  rw [Nat.zero_add] at h2
  exact reachPlus_trans h1 h2

theorem step_mBL_zsucc2_0_false_cons (z a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((z + 2, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mBR ((z, a) :: Lt) ((1, true) :: r1 :: Rt2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mBL_nil_succ (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mBL [] ((d + 1, b) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR [] ((1, false) :: (d, b) :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mBL_z1_succ (a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((1, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR Lt ((a + 2, false) :: (d, b) :: Rt) := by
  have h1 : (evalSegCfg .mBL ((1, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺
      ((rWord (0, false) +> encRight ((d, b) :: Rt)) {{0}}> (oRun a +> encLeft Lt)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  have h2 := step_dl_oRun a (encLeft Lt) 0 false (encRight ((d, b) :: Rt))
  rw [Nat.zero_add] at h2
  exact reachPlus_trans h1 h2

theorem step_mBL_zsucc2_succ (z a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((z + 2, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR ((z, a) :: Lt) ((1, false) :: (d, b) :: Rt) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Halting exits on mBL with R = (0, true) :: r1 :: Rt2
@[simp]
def cfgHalt (tl : zB) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : Cfg (Fin 2) (Fin 6) :=
  (encRight (r1 :: Rt2) <{{4}} tl)

theorem step_cfgHalt_isNone (tl : zB) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (step target_tm (cfgHalt tl r1 Rt2)).isNone := by
  rcases r1 with ⟨_ | d, _ | _⟩ <;>
    simp [cfgHalt, encRight, rWord, ListBlank.append, Turing.ListBlank.head_cons, step, target_tm]

theorem step_mBL_nil_0_true_halt (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (evalSegCfg .mBL [] ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺
      cfgHalt ([1, 1, 1, 0, 0, 1] +> default) r1 Rt2 := by
  simp only [evalSegCfg, cfgHalt, applyView, encLeft, encRight, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute; execute

theorem step_mBL_zsucc3_0_true_halt (z a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (evalSegCfg .mBL ((z + 3, a) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺
      cfgHalt ([1, 1, 1, 0, 0, 1] +> (lBlock (z, a) +> encLeft Lt)) r1 Rt2 := by
  simp only [evalSegCfg, cfgHalt, applyView, encLeft, encRight, lBlock, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute; execute

@[simp]
def rep10 : ℕ → zB → zB
  | 0, tr => tr
  | n + 1, tr => (1 : Fin 2) >> ((0 : Fin 2) >> rep10 n tr)

theorem step_el_pair11 (tl tr : zB) :
    (([1, 1, 0] +> tr) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> tl)) [target_tm]⊢⁺
      (([1, 1, 0] +> ((1 : Fin 2) >> (0 : Fin 2) >> tr)) {{1}}> tl) := by
  simp only [ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute; execute

theorem step_el_zero_to_ar (tl tr : zB) :
    (([1, 1, 0] +> tr) {{1}}> ((0 : Fin 2) >> tl)) [target_tm]⊢⁺
      (tr <{{2}} ([1, 0, 0, 1] +> tl)) := by
  simp only [ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_el_odd_to_ar (k : ℕ) (tl : zB) :
    ∀ tr : zB,
      (([1, 1, 0] +> tr) {{1}}> (oRun (2 * k + 1) +> tl)) [target_tm]⊢⁺
        (rep10 (k + 1) tr <{{2}} ([1, 0, 0, 1] +> tl)) := by
  induction k with
  | zero =>
    intro tr
    have h1 := step_el_pair11 ((0 : Fin 2) >> tl) tr
    have h2 := step_el_zero_to_ar tl ((1 : Fin 2) >> (0 : Fin 2) >> tr)
    simpa only [oRun, rep10, ListBlank.append] using reachPlus_trans h1 h2
  | succ k ih =>
    intro tr
    have ho : oRun (2 * (k + 1) + 1) +> tl = (1 : Fin 2) >> (1 : Fin 2) >> (oRun (2 * k + 1) +> tl) := by
      change oRun (2 * k + 3) +> tl = _
      simp only [oRun, ListBlank.append]
    rw [ho]
    have h1 := step_el_pair11 (oRun (2 * k + 1) +> tl) tr
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> tr)
    have hr : ∀ m (t : zB), rep10 m ((1 : Fin 2) >> (0 : Fin 2) >> t) =
        (1 : Fin 2) >> (0 : Fin 2) >> rep10 m t := by
      intro m t
      induction m with
      | zero => rfl
      | succ m ihm => simp only [rep10, ihm]
    rw [hr (k + 1) tr] at h2
    simpa only [rep10] using reachPlus_trans h1 h2

theorem step_ar_rep10_0 (tl : zB) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    (([0, 0] +> encRight (r1 :: Rt2)) <{{2}} tl) [target_tm]⊢⁺
      cfgHalt ((1 : Fin 2) >> (1 : Fin 2) >> tl) r1 Rt2 := by
  simp only [cfgHalt, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_ar_rep10_succ (tl tr : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> tr) <{{2}} tl) [target_tm]⊢⁺
      (tr <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> tl)) := by
  simp only [ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_ar_rep10_halt (n : ℕ) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    ∀ tl : zB, ∃ tl' : zB,
      (rep10 n ([0, 0] +> encRight (r1 :: Rt2)) <{{2}} tl) [target_tm]⊢⁺
        cfgHalt tl' r1 Rt2 := by
  induction n with
  | zero =>
    intro tl
    exact ⟨(1 : Fin 2) >> (1 : Fin 2) >> tl, step_ar_rep10_0 tl r1 Rt2⟩
  | succ n ih =>
    intro tl
    have h1 := step_ar_rep10_succ tl (rep10 n ([0, 0] +> encRight (r1 :: Rt2)))
    rcases ih ((1 : Fin 2) >> (1 : Fin 2) >> tl) with ⟨tl', h2⟩
    exact ⟨tl', reachPlus_trans h1 h2⟩

theorem step_mBL_z2_odd_halt (k : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) :
    ∃ tl' : zB,
      (evalSegCfg .mBL ((2, 2 * k + 1) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺
        cfgHalt tl' r1 Rt2 := by
  have h1 : (evalSegCfg .mBL ((2, 2 * k + 1) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺
      (([1, 1, 0] +> ([0, 0] +> encRight (r1 :: Rt2))) {{1}}> (oRun (2 * k + 1) +> encLeft Lt)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lBlock, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    execute
  have h2 := step_el_odd_to_ar k (encLeft Lt) ([0, 0] +> encRight (r1 :: Rt2))
  rcases step_ar_rep10_halt (k + 1) r1 Rt2 ([1, 0, 0, 1] +> encLeft Lt) with ⟨tl', h3⟩
  exact ⟨tl', reachPlus_trans (reachPlus_trans h1 h2) h3⟩

-- Boolean universal quantifiers over finite tag types (kernel `rfl` checking)
def impB (a b : Bool) : Bool := (!a) || b

def allZ (p : ZClass → Bool) : Bool :=
  ((((p .z0 && p .z1) && p .z2) && p .z3o) && p .z4e)

def allP (p : PClass → Bool) : Bool :=
  (((p .p0 && p .p1) && p .p2e) && p .p3o)

def allB (p : Bool → Bool) : Bool :=
  p false && p true

def allL (p : LTag → Bool) : Bool :=
  p .nil && allZ (fun z => allP (fun a => p (.el z a)))

def allR (p : RTag → Bool) : Bool :=
  p .nil && allP (fun d => allB (fun b => p (.el d b)))

theorem of_andB {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  (cases a <;> cases b <;> cases h); exact ⟨rfl, rfl⟩

theorem of_impB {a b : Bool} (h : impB a b = true) (ha : a = true) : b = true := by
  rw [impB, ha] at h
  exact h

theorem of_allZ {p : ZClass → Bool} (h : allZ p = true) (z : ZClass) : p z = true := by
  rcases of_andB h with ⟨h, h4⟩
  rcases of_andB h with ⟨h, h3⟩
  rcases of_andB h with ⟨h, h2⟩
  rcases of_andB h with ⟨h0, h1⟩
  cases z <;> assumption

theorem of_allP {p : PClass → Bool} (h : allP p = true) (c : PClass) : p c = true := by
  rcases of_andB h with ⟨h, h3⟩
  rcases of_andB h with ⟨h, h2⟩
  rcases of_andB h with ⟨h0, h1⟩
  cases c <;> assumption

theorem of_allB {p : Bool → Bool} (h : allB p = true) (b : Bool) : p b = true := by
  rcases of_andB h with ⟨h0, h1⟩
  cases b <;> assumption

theorem of_allL {p : LTag → Bool} (h : allL p = true) (lt : LTag) : p lt = true := by
  rcases of_andB h with ⟨hnil, hel⟩
  rcases lt with _ | ⟨z, a⟩
  · exact hnil
  · exact of_allP (of_allZ hel z) a

theorem of_allR {p : RTag → Bool} (h : allR p = true) (rt : RTag) : p rt = true := by
  rcases of_andB h with ⟨hnil, hel⟩
  rcases rt with _ | ⟨d, b⟩
  · exact hnil
  · exact of_allB (of_allP hel d) b

theorem ok_mCL_nil (lt : LTag) (h0 : modeOk .mCL lt .nil = true) :
    modeOk .mDL (push1Tag lt) .nil = true := by
  have hc : (allL (fun lt => impB (modeOk .mCL lt .nil) (modeOk .mDL (push1Tag lt) .nil))) = true := rfl
  exact of_impB (of_allL (hc) lt) h0

theorem ok_mCL_0_false (lt : LTag) (rt : RTag) (h0 : modeOk .mCL lt (.el .p0 false) = true) (h1 : rEdgeOk .p0 false rt = true) :
    modeOk .mCL (push1Tag (push1Tag lt)) rt = true := by
  have hc : (allL (fun lt => allR (fun rt => impB (modeOk .mCL lt (.el .p0 false)) (impB (rEdgeOk .p0 false rt) (modeOk .mCL (push1Tag (push1Tag lt)) rt))))) = true := rfl
  exact of_impB (of_impB (of_allR (of_allL (hc) lt) rt) h0) h1

theorem ok_mCL_0_true (lt : LTag) (rt : RTag) (h0 : modeOk .mCL lt (.el .p0 true) = true) (h1 : rEdgeOk .p0 true rt = true) :
    modeOk .mDL (push1Tag (push1Tag (push1Tag lt))) rt = true := by
  have hc : (allL (fun lt => allR (fun rt => impB (modeOk .mCL lt (.el .p0 true)) (impB (rEdgeOk .p0 true rt) (modeOk .mDL (push1Tag (push1Tag (push1Tag lt))) rt))))) = true := rfl
  exact of_impB (of_impB (of_allR (of_allL (hc) lt) rt) h0) h1

theorem ok_mCL_succ (lt : LTag) (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mCL lt (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBL (push1Tag lt) (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allL (fun lt => allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mCL lt (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBL (push1Tag lt) (.el dc b) && rEdgeOk dc b rt)))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (of_allL (hc) lt) dc) b) rt) h0) h1)

theorem ok_mDL_0_nil (ac : PClass) (lt : LTag) (h0 : modeOk .mDL (.el .z0 ac) .nil = true) :
    modeOk .mBR lt (.el (pSucc (pSucc ac)) false) = true ∧ rEdgeOk (pSucc (pSucc ac)) false .nil = true := by
  have hc : (allP (fun ac => allL (fun lt => impB (modeOk .mDL (.el .z0 ac) .nil) ((modeOk .mBR lt (.el (pSucc (pSucc ac)) false) && rEdgeOk (pSucc (pSucc ac)) false .nil))))) = true := rfl
  exact of_andB (of_impB (of_allL (of_allP (hc) ac) lt) h0)

theorem ok_mDL_cons_cons (zc : ZClass) (ac : PClass) (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mDL (.el zc ac) (.el dc b) = true) (h1 : rEdgeOk dc b rt = true) :
    (if b then modeOk .mCL (.el .z0 .p0) rt else modeOk .mBL (.el (zSucc (zAddP1 zc dc)) ac) rt) = true := by
  have hc : (allZ (fun zc => allP (fun ac => allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mDL (.el zc ac) (.el dc b)) (impB (rEdgeOk dc b rt) ((if b then modeOk .mCL (.el .z0 .p0) rt else modeOk .mBL (.el (zSucc (zAddP1 zc dc)) ac) rt))))))))) = true := rfl
  exact of_impB (of_impB (of_allR (of_allB (of_allP (of_allP (of_allZ (hc) zc) ac) dc) b) rt) h0) h1

theorem ok_mBR_nil (rt : RTag) (h0 : modeOk .mBR .nil rt = true) :
    modeOk .mCL (.el .z0 .p0) rt = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR .nil rt) (modeOk .mCL (.el .z0 .p0) rt))) = true := rfl
  exact of_impB (of_allR (hc) rt) h0

theorem ok_mBR_zsucc (zc : ZClass) (ac : PClass) (rt : RTag) (h0 : modeOk .mBR (.el (zSucc zc) ac) rt = true) :
    modeOk .mCL (push1Tag (.el zc ac)) rt = true := by
  have hc : (allZ (fun zc => allP (fun ac => allR (fun rt => impB (modeOk .mBR (.el (zSucc zc) ac) rt) (modeOk .mCL (push1Tag (.el zc ac)) rt))))) = true := rfl
  exact of_impB (of_allR (of_allP (of_allZ (hc) zc) ac) rt) h0

theorem ok_mBR_0_0_nil (rt : RTag) (h0 : modeOk .mBR (.el .z0 .p0) rt = true) :
    modeOk .mBR .nil (.el .p1 false) = true ∧ rEdgeOk .p1 false rt = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR (.el .z0 .p0) rt) ((modeOk .mBR .nil (.el .p1 false) && rEdgeOk .p1 false rt)))) = true := rfl
  exact of_andB (of_impB (of_allR (hc) rt) h0)

theorem ok_mBR_0_0_zsucc (zc2 : ZClass) (ac2 : PClass) (rt : RTag) (h0 : modeOk .mBR (.el .z0 .p0) rt = true) :
    modeOk .mBR (.el zc2 ac2) (.el .p1 false) = true ∧ rEdgeOk .p1 false rt = true := by
  have hc : (allZ (fun zc2 => allP (fun ac2 => allR (fun rt => impB (modeOk .mBR (.el .z0 .p0) rt) ((modeOk .mBR (.el zc2 ac2) (.el .p1 false) && rEdgeOk .p1 false rt)))))) = true := rfl
  exact of_andB (of_impB (of_allR (of_allP (of_allZ (hc) zc2) ac2) rt) h0)

theorem ok_mBR_0_0_0 (ac2 : PClass) (lt2 : LTag) (rt : RTag) (h0 : modeOk .mBR (.el .z0 .p0) rt = true) :
    modeOk .mBR lt2 (.el (pSucc (pSucc ac2)) false) = true ∧ rEdgeOk (pSucc (pSucc ac2)) false rt = true := by
  have hc : (allP (fun ac2 => allL (fun lt2 => allR (fun rt => impB (modeOk .mBR (.el .z0 .p0) rt) ((modeOk .mBR lt2 (.el (pSucc (pSucc ac2)) false) && rEdgeOk (pSucc (pSucc ac2)) false rt)))))) = true := rfl
  exact of_andB (of_impB (of_allR (of_allL (of_allP (hc) ac2) lt2) rt) h0)

theorem ok_mBR_0_1_nil (rt : RTag) (h0 : modeOk .mBR (.el .z0 .p1) rt = true) :
    modeOk .mBL .nil rt = true := by
  have hc : (allR (fun rt => impB (modeOk .mBR (.el .z0 .p1) rt) (modeOk .mBL .nil rt))) = true := rfl
  exact of_impB (of_allR (hc) rt) h0

theorem ok_mBR_0_1_cons (zc2 : ZClass) (ac2 : PClass) (rt : RTag) (h0 : modeOk .mBR (.el .z0 .p1) rt = true) :
    modeOk .mBL (.el (zSucc (zSucc (zSucc zc2))) ac2) rt = true := by
  have hc : (allZ (fun zc2 => allP (fun ac2 => allR (fun rt => impB (modeOk .mBR (.el .z0 .p1) rt) (modeOk .mBL (.el (zSucc (zSucc (zSucc zc2))) ac2) rt))))) = true := rfl
  exact of_impB (of_allR (of_allP (of_allZ (hc) zc2) ac2) rt) h0

theorem ok_mBR_0_succ2 (ac : PClass) (rt : RTag) (h0 : modeOk .mBR (.el .z0 (pSucc (pSucc ac))) rt = true) :
    modeOk .mBL (.el .z2 ac) rt = true := by
  have hc : (allP (fun ac => allR (fun rt => impB (modeOk .mBR (.el .z0 (pSucc (pSucc ac))) rt) (modeOk .mBL (.el .z2 ac) rt)))) = true := rfl
  exact of_impB (of_allR (of_allP (hc) ac) rt) h0

theorem ok_mBL_nil (lt : LTag) (h0 : modeOk .mBL lt .nil = true) :
    modeOk .mCL (push1Tag lt) .nil = true := by
  have hc : (allL (fun lt => impB (modeOk .mBL lt .nil) (modeOk .mCL (push1Tag lt) .nil))) = true := rfl
  exact of_impB (of_allL (hc) lt) h0

theorem ok_mBL_z0_0_false_asucc (ac : PClass) (rt : RTag) (h0 : modeOk .mBL (.el .z0 (pSucc ac)) (.el .p0 false) = true) (h1 : rEdgeOk .p0 false rt = true) :
    modeOk .mCL (.el .z0 .p0) rt = true := by
  have hc : (allP (fun ac => allR (fun rt => impB (modeOk .mBL (.el .z0 (pSucc ac)) (.el .p0 false)) (impB (rEdgeOk .p0 false rt) (modeOk .mCL (.el .z0 .p0) rt))))) = true := rfl
  exact of_impB (of_impB (of_allR (of_allP (hc) ac) rt) h0) h1

theorem ok_mBL_z0_0_true_asucc (ac : PClass) (rt : RTag) (h0 : modeOk .mBL (.el .z0 (pSucc ac)) (.el .p0 true) = true) (h1 : rEdgeOk .p0 true rt = true) :
    modeOk .mDL (.el .z0 .p1) rt = true := by
  have hc : (allP (fun ac => allR (fun rt => impB (modeOk .mBL (.el .z0 (pSucc ac)) (.el .p0 true)) (impB (rEdgeOk .p0 true rt) (modeOk .mDL (.el .z0 .p1) rt))))) = true := rfl
  exact of_impB (of_impB (of_allR (of_allP (hc) ac) rt) h0) h1

theorem ok_mBL_z0_succ_a0_nil (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mBL (.el .z0 .p0) (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBL .nil (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mBL (.el .z0 .p0) (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBL .nil (.el dc b) && rEdgeOk dc b rt))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (hc) dc) b) rt) h0) h1)

theorem ok_mBL_z0_succ_a0_cons (zc2 : ZClass) (ac2 : PClass) (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mBL (.el .z0 .p0) (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBL (.el (zSucc (zSucc (zSucc zc2))) ac2) (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allZ (fun zc2 => allP (fun ac2 => allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mBL (.el .z0 .p0) (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBL (.el (zSucc (zSucc (zSucc zc2))) ac2) (.el dc b) && rEdgeOk dc b rt))))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (of_allP (of_allZ (hc) zc2) ac2) dc) b) rt) h0) h1)

theorem ok_mBL_z0_succ_asucc (ac : PClass) (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mBL (.el .z0 (pSucc ac)) (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBL (.el .z2 ac) (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allP (fun ac => allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mBL (.el .z0 (pSucc ac)) (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBL (.el .z2 ac) (.el dc b) && rEdgeOk dc b rt)))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (of_allP (hc) ac) dc) b) rt) h0) h1)

theorem ok_mBL_nil_0_false_cons (dc2 : PClass) (b2 : Bool) (h0 : modeOk .mBL .nil (.el .p0 false) = true) (h1 : rEdgeOk .p0 false (.el dc2 b2) = true) :
    modeOk .mBR .nil (.el .p1 true) = true ∧ rEdgeOk .p1 true (.el dc2 b2) = true := by
  have hc : (allP (fun dc2 => allB (fun b2 => impB (modeOk .mBL .nil (.el .p0 false)) (impB (rEdgeOk .p0 false (.el dc2 b2)) ((modeOk .mBR .nil (.el .p1 true) && rEdgeOk .p1 true (.el dc2 b2))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allB (of_allP (hc) dc2) b2) h0) h1)

theorem ok_mBL_z1_0_false_nil (ac : PClass) (lt : LTag) (h0 : modeOk .mBL (.el .z1 ac) (.el .p0 false) = true) :
    modeOk .mBR lt (.el (pSucc (pSucc ac)) false) = true ∧ rEdgeOk (pSucc (pSucc ac)) false .nil = true := by
  have hc : (allP (fun ac => allL (fun lt => impB (modeOk .mBL (.el .z1 ac) (.el .p0 false)) ((modeOk .mBR lt (.el (pSucc (pSucc ac)) false) && rEdgeOk (pSucc (pSucc ac)) false .nil))))) = true := rfl
  exact of_andB (of_impB (of_allL (of_allP (hc) ac) lt) h0)

theorem ok_mBL_z1_0_false_cons (ac : PClass) (lt : LTag) (dc2 : PClass) (b2 : Bool) (h0 : modeOk .mBL (.el .z1 ac) (.el .p0 false) = true) (h1 : rEdgeOk .p0 false (.el dc2 b2) = true) :
    modeOk .mBR lt (.el (pSucc (pSucc ac)) true) = true ∧ rEdgeOk (pSucc (pSucc ac)) true (.el dc2 b2) = true := by
  have hc : (allP (fun ac => allL (fun lt => allP (fun dc2 => allB (fun b2 => impB (modeOk .mBL (.el .z1 ac) (.el .p0 false)) (impB (rEdgeOk .p0 false (.el dc2 b2)) ((modeOk .mBR lt (.el (pSucc (pSucc ac)) true) && rEdgeOk (pSucc (pSucc ac)) true (.el dc2 b2))))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allB (of_allP (of_allL (of_allP (hc) ac) lt) dc2) b2) h0) h1)

theorem ok_mBL_zsucc2_0_false_nil (zc : ZClass) (ac : PClass) (h0 : modeOk .mBL (.el (zSucc (zSucc zc)) ac) (.el .p0 false) = true) :
    modeOk .mBR (.el zc ac) (.el .p1 false) = true ∧ rEdgeOk .p1 false .nil = true := by
  have hc : (allZ (fun zc => allP (fun ac => impB (modeOk .mBL (.el (zSucc (zSucc zc)) ac) (.el .p0 false)) ((modeOk .mBR (.el zc ac) (.el .p1 false) && rEdgeOk .p1 false .nil))))) = true := rfl
  exact of_andB (of_impB (of_allP (of_allZ (hc) zc) ac) h0)

theorem ok_mBL_zsucc2_0_false_cons (zc : ZClass) (ac : PClass) (dc2 : PClass) (b2 : Bool) (h0 : modeOk .mBL (.el (zSucc (zSucc zc)) ac) (.el .p0 false) = true) (h1 : rEdgeOk .p0 false (.el dc2 b2) = true) :
    modeOk .mBR (.el zc ac) (.el .p1 true) = true ∧ rEdgeOk .p1 true (.el dc2 b2) = true := by
  have hc : (allZ (fun zc => allP (fun ac => allP (fun dc2 => allB (fun b2 => impB (modeOk .mBL (.el (zSucc (zSucc zc)) ac) (.el .p0 false)) (impB (rEdgeOk .p0 false (.el dc2 b2)) ((modeOk .mBR (.el zc ac) (.el .p1 true) && rEdgeOk .p1 true (.el dc2 b2))))))))) = true := rfl
  exact of_andB (of_impB (of_impB (of_allB (of_allP (of_allP (of_allZ (hc) zc) ac) dc2) b2) h0) h1)

theorem ok_mBL_nil_succ (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mBL .nil (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBR .nil (.el .p1 false) = true ∧ rEdgeOk .p1 false (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mBL .nil (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBR .nil (.el .p1 false) && (rEdgeOk .p1 false (.el dc b) && rEdgeOk dc b rt)))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (hc) dc) b) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBL_z1_succ (ac : PClass) (lt : LTag) (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mBL (.el .z1 ac) (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBR lt (.el (pSucc (pSucc ac)) false) = true ∧ rEdgeOk (pSucc (pSucc ac)) false (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allP (fun ac => allL (fun lt => allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mBL (.el .z1 ac) (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBR lt (.el (pSucc (pSucc ac)) false) && (rEdgeOk (pSucc (pSucc ac)) false (.el dc b) && rEdgeOk dc b rt)))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (of_allL (of_allP (hc) ac) lt) dc) b) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩

theorem ok_mBL_zsucc2_succ (zc : ZClass) (ac : PClass) (dc : PClass) (b : Bool) (rt : RTag) (h0 : modeOk .mBL (.el (zSucc (zSucc zc)) ac) (.el (pSucc dc) b) = true) (h1 : rEdgeOk (pSucc dc) b rt = true) :
    modeOk .mBR (.el zc ac) (.el .p1 false) = true ∧ rEdgeOk .p1 false (.el dc b) = true ∧ rEdgeOk dc b rt = true := by
  have hc : (allZ (fun zc => allP (fun ac => allP (fun dc => allB (fun b => allR (fun rt => impB (modeOk .mBL (.el (zSucc (zSucc zc)) ac) (.el (pSucc dc) b)) (impB (rEdgeOk (pSucc dc) b rt) ((modeOk .mBR (.el zc ac) (.el .p1 false) && (rEdgeOk .p1 false (.el dc b) && rEdgeOk dc b rt)))))))))) = true := rfl
  rcases of_andB (of_impB (of_impB (of_allR (of_allB (of_allP (of_allP (of_allZ (hc) zc) ac) dc) b) rt) h0) h1) with ⟨ha, hb⟩; exact ⟨ha, of_andB hb⟩


theorem not_ok_mBL_z1_0_true (ac : PClass) :
    modeOk .mBL (.el .z1 ac) (.el .p0 true) = false := by
  cases ac <;> rfl

theorem not_ok_mCL_nil (rt : RTag) (h0 : modeOk .mCL .nil rt = true) : False := by
  have hc : allR (fun rt => impB (modeOk .mCL .nil rt) false) = true := rfl
  cases of_impB (of_allR hc rt) h0

theorem not_ok_mCL_zsucc (zc : ZClass) (ac : PClass) (rt : RTag)
    (h0 : modeOk .mCL (.el (zSucc zc) ac) rt = true) : False := by
  have hc : allZ (fun zc => allP (fun ac => allR (fun rt => impB (modeOk .mCL (.el (zSucc zc) ac) rt) false))) = true := rfl
  cases of_impB (of_allR (of_allP (of_allZ hc zc) ac) rt) h0

theorem not_ok_mDL_nil_all (rt : RTag) (h0 : modeOk .mDL .nil rt = true) : False := by
  have hc : allR (fun rt => impB (modeOk .mDL .nil rt) false) = true := rfl
  cases of_impB (of_allR hc rt) h0

theorem not_ok_mDL_zsucc_all (zc : ZClass) (ac : PClass) (rt : RTag)
    (h0 : modeOk .mDL (.el (zSucc zc) ac) rt = true) : False := by
  have hc : allZ (fun zc => allP (fun ac => allR (fun rt => impB (modeOk .mDL (.el (zSucc zc) ac) rt) false))) = true := rfl
  cases of_impB (of_allR (of_allP (of_allZ hc zc) ac) rt) h0

theorem not_ok_mDL_cons_a0 (dc : PClass) (b : Bool)
    (h0 : modeOk .mDL (.el .z0 .p0) (.el dc b) = true) : False := by
  have hc : allP (fun dc => allB (fun b => impB (modeOk .mDL (.el .z0 .p0) (.el dc b)) false)) = true := rfl
  cases of_impB (of_allB (of_allP hc dc) b) h0

theorem not_ok_mBL_nil_a0 (zc : ZClass) (h0 : modeOk .mBL (.el zc .p0) .nil = true) : False := by
  have hc : allZ (fun zc => impB (modeOk .mBL (.el zc .p0) .nil) false) = true := rfl
  cases of_impB (of_allZ hc zc) h0

theorem not_ok_mBL_z0_0_a0 (b : Bool) (h0 : modeOk .mBL (.el .z0 .p0) (.el .p0 b) = true) : False := by
  cases b <;> cases h0

theorem validL_of_tailOkL (m : SegMode) (Lt : List (ℕ × ℕ)) (hLt : TailOkL Lt) :
    ValidL m Lt := by
  rcases Lt with _ | ⟨⟨z, a⟩, Lt2⟩
  · trivial
  · refine ⟨fun ha => ?_, hLt.2⟩
    have hz1 := hLt.1 ha
    cases m <;> dsimp [headBound] <;> omega

theorem validL_push1L_z0 (m : SegMode) (L : List (ℕ × ℕ)) (rt : RTag)
    (hM : modeOk .mCL (lTag L) rt = true) (hL : ValidL .mCL L) :
    ValidL m (push1L L) ∧
      ValidL m (push1L (push1L L)) ∧
      ValidL m (push1L (push1L (push1L L))) := by
  rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
  · cases not_ok_mCL_nil rt hM
  · rcases hL with ⟨_, hLt⟩
    simp only [push1L, ValidL]
    exact ⟨⟨by omega, hLt⟩, ⟨by omega, hLt⟩, ⟨by omega, hLt⟩⟩
  · simp only [lTag, zClass_succ] at hM
    cases not_ok_mCL_zsucc (zClass z) (pClass a) rt hM

-- Inductive List.rec sweep across `(0, false)` prefix of `R` in mode `mCL`
@[simp]
def sweepCL : List (ℕ × Bool) → List (ℕ × ℕ) → SegState
  | [], L => (.mDL, push1L L, [])
  | (0, false) :: Rt, L => sweepCL Rt (push1L (push1L L))
  | (0, true) :: Rt, L => (.mDL, push1L (push1L (push1L L)), Rt)
  | (d + 1, b) :: Rt, L => (.mBL, push1L L, (d, b) :: Rt)

theorem sweepCL_sound (R : List (ℕ × Bool)) :
    ∀ L : List (ℕ × ℕ), (evalSegCfg .mCL L R) [target_tm]⊢⁺ evalCfg (sweepCL R L) := by
  induction R with
  | nil =>
    intro L
    exact step_mCL_nil L
  | cons p Rt ih =>
    intro L
    rcases p with ⟨_ | d, _ | _⟩
    · exact reachPlus_trans (step_mCL_0_false L Rt) (ih (push1L (push1L L)))
    · exact step_mCL_0_true L Rt
    · exact step_mCL_succ d false L Rt
    · exact step_mCL_succ d true L Rt

theorem sweepCL_valid (R : List (ℕ × Bool)) :
    ∀ L : List (ℕ × ℕ), ValidSeg (.mCL, L, R) → ValidSeg (sweepCL R L) := by
  induction R with
  | nil =>
    intro L ⟨hM, _, hL⟩
    have hv := (validL_push1L_z0 .mDL L .nil hM hL).1
    dsimp only [ValidSeg, sweepCL] at *
    exact ⟨by rw [lTag_push1L]; exact ok_mCL_nil (lTag L) hM, trivial, hv⟩
  | cons p Rt ih =>
    intro L ⟨hM, ⟨hr1, hRt⟩, hL⟩
    rcases p with ⟨_ | d, _ | _⟩
    · have hv := (validL_push1L_z0 .mCL L (.el .p0 false) hM hL).2.1
      dsimp only [ValidSeg, sweepCL] at *
      apply ih (push1L (push1L L))
      exact ⟨by rw [lTag_push1L, lTag_push1L]; exact ok_mCL_0_false (lTag L) (rTag Rt) hM hr1, hRt, hv⟩
    · have hv := (validL_push1L_z0 .mDL L (.el .p0 true) hM hL).2.2
      dsimp only [ValidSeg, sweepCL] at *
      exact ⟨by rw [lTag_push1L, lTag_push1L, lTag_push1L]; exact ok_mCL_0_true (lTag L) (rTag Rt) hM hr1, hRt, hv⟩
    · have hv := (validL_push1L_z0 .mBL L (rTag ((d + 1, false) :: Rt)) hM hL).1
      dsimp only [ValidSeg, sweepCL] at *
      simp only [rTag, pClass_succ] at hM hr1
      have hok := ok_mCL_succ (lTag L) (pClass d) false (rTag Rt) hM hr1
      exact ⟨by rw [lTag_push1L]; exact hok.1, ⟨hok.2, hRt⟩, hv⟩
    · have hv := (validL_push1L_z0 .mBL L (rTag ((d + 1, true) :: Rt)) hM hL).1
      dsimp only [ValidSeg, sweepCL] at *
      simp only [rTag, pClass_succ] at hM hr1
      have hok := ok_mCL_succ (lTag L) (pClass d) true (rTag Rt) hM hr1
      exact ⟨by rw [lTag_push1L]; exact hok.1, ⟨hok.2, hRt⟩, hv⟩

theorem segmented_step_sound (m : SegMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool))
    (hV : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCL =>
    exact ⟨evalCfg (sweepCL R L), sweepCL_sound R L,
      Or.inl ⟨sweepCL R L, sweepCL_valid R L hV, rfl⟩⟩
  | mDL =>
    rcases hV with ⟨hM, hR, hL⟩
    rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
    · cases not_ok_mDL_nil_all (rTag R) hM
    · rcases hL with ⟨_, hLt⟩
      rcases R with _ | ⟨⟨d, b⟩, Rt⟩
      · simp only [lTag, zClass] at hM
        have hok := ok_mDL_0_nil (pClass a) (lTag Lt) hM
        exact ⟨evalCfg (.mBR, Lt, [(a + 2, false)]), step_mDL_0_nil a Lt,
          Or.inl ⟨(.mBR, Lt, [(a + 2, false)]),
            ⟨by simpa [pClass_succ] using hok.1,
             ⟨by simpa [pClass_succ] using hok.2, trivial⟩,
             validL_of_tailOkL .mBR Lt hLt⟩, rfl⟩⟩
      · rcases hR with ⟨hr1, hRt⟩
        rcases a with _ | a
        · cases not_ok_mDL_cons_a0 (pClass d) b hM
        · refine ⟨evalCfg (frTailAfter d b (addZero1L ((0, a + 1) :: Lt)) Rt),
            step_mDL_cons d b ((0, a + 1) :: Lt) Rt,
            Or.inl ⟨frTailAfter d b (addZero1L ((0, a + 1) :: Lt)) Rt, ?_, rfl⟩⟩
          have hok := ok_mDL_cons_cons .z0 (pClass (a + 1)) (pClass d) b (rTag Rt) hM hr1
          cases b
          · refine ⟨?_, hRt, ⟨by omega, hLt⟩⟩
            simp only [frTailAfter, addZero1L, addZeroL] at hok ⊢
            have hzc : zClass ((0 + 1) + (d + 1)) = zSucc (zAddP1 .z0 (pClass d)) := by
              have h1 : (0 + 1) + (d + 1) = (0 + (d + 1)) + 1 := by omega
              rw [h1, zClass_succ, zClass_add_succ1]; rfl
            simpa [lTag, hzc] using hok
          · refine ⟨?_, hRt, ?_⟩
            · have hpush : lTag (push1L ((0 + 1 + (d + 1), a + 1) :: Lt)) = .el .z0 .p0 := by
                have h1 : 0 + 1 + (d + 1) = (d + 1) + 1 := by omega
                rw [h1]; rfl
              simpa [frTailAfter, addZero1L, addZeroL, hpush] using hok
            · have h1 : 0 + 1 + (d + 1) = (d + 1) + 1 := by omega
              simp only [frTailAfter, addZero1L, addZeroL, h1, push1L, ValidL, TailOkL, headBound]
              exact ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, ⟨by omega, hLt⟩⟩
    · simp only [lTag, zClass_succ] at hM
      cases not_ok_mDL_zsucc_all (zClass z) (pClass a) (rTag R) hM
  | mBR =>
    rcases hV with ⟨hM, hR, hL⟩
    rcases L with _ | ⟨⟨_ | z, a⟩, Lt⟩
    · exact ⟨evalCfg (.mCL, [(0, 0)], R), step_mBR_nil R,
        Or.inl ⟨(.mCL, [(0, 0)], R), ⟨ok_mBR_nil (rTag R) hM, hR, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, trivial⟩⟩, rfl⟩⟩
    · rcases hL with ⟨_, hLt⟩
      rcases a with _ | _ | a
      · rcases Lt with _ | ⟨⟨_ | z2, a2⟩, Lt2⟩
        · have hok := ok_mBR_0_0_nil (rTag R) hM
          exact ⟨evalCfg (.mBR, [], (1, false) :: R), step_mBR_0_0_nil R,
            Or.inl ⟨(.mBR, [], (1, false) :: R), ⟨hok.1, ⟨hok.2, hR⟩, trivial⟩, rfl⟩⟩
        · have hok := ok_mBR_0_0_0 (pClass a2) (lTag Lt2) (rTag R) hM
          exact ⟨evalCfg (.mBR, Lt2, (a2 + 2, false) :: R), step_mBR_0_0_0 a2 Lt2 R,
            Or.inl ⟨(.mBR, Lt2, (a2 + 2, false) :: R),
              ⟨by simpa [pClass_succ] using hok.1,
               ⟨by simpa [pClass_succ] using hok.2, hR⟩,
               validL_of_tailOkL .mBR Lt2 hLt.2⟩, rfl⟩⟩
        · rcases hLt with ⟨hz2, hLt2⟩
          have hok := ok_mBR_0_0_zsucc (zClass z2) (pClass a2) (rTag R) hM
          exact ⟨evalCfg (.mBR, (z2, a2) :: Lt2, (1, false) :: R), step_mBR_0_0_zsucc z2 a2 Lt2 R,
            Or.inl ⟨(.mBR, (z2, a2) :: Lt2, (1, false) :: R),
              ⟨hok.1, ⟨hok.2, hR⟩, ⟨fun ha2 => by have := hz2 ha2; dsimp [headBound]; omega, hLt2⟩⟩, rfl⟩⟩
      · refine ⟨evalCfg (.mBL, addZeroL 3 Lt, R), step_mBR_0_1 Lt R,
          Or.inl ⟨(.mBL, addZeroL 3 Lt, R), ⟨?_, hR, ?_⟩, rfl⟩⟩
        · rcases Lt with _ | ⟨⟨z2, a2⟩, Lt2⟩
          · exact ok_mBR_0_1_nil (rTag R) hM
          · simpa [addZeroL, lTag, zClass_succ] using ok_mBR_0_1_cons (zClass z2) (pClass a2) (rTag R) hM
        · rcases Lt with _ | ⟨⟨z2, a2⟩, Lt2⟩
          · trivial
          · exact ⟨fun ha2 => by have := hLt.1 ha2; dsimp [headBound]; omega, hLt.2⟩
      · simp only [lTag, zClass, pClass_succ] at hM
        exact ⟨evalCfg (.mBL, (2, a) :: Lt, R), step_mBR_0_succ2 a Lt R,
          Or.inl ⟨(.mBL, (2, a) :: Lt, R),
            ⟨ok_mBR_0_succ2 (pClass a) (rTag R) hM, hR, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩, rfl⟩⟩
    · rcases hL with ⟨hz, hLt⟩
      simp only [lTag, zClass_succ] at hM
      have hok := ok_mBR_zsucc (zClass z) (pClass a) (rTag R) hM
      refine ⟨evalCfg (.mCL, push1L ((z, a) :: Lt), R), step_mBR_zsucc z a Lt R,
        Or.inl ⟨(.mCL, push1L ((z, a) :: Lt), R),
          ⟨by rw [lTag_push1L]; exact hok, hR, ?_⟩, rfl⟩⟩
      rcases z with _ | z'
      · exact ⟨by simp [push1L], hLt⟩
      · exact ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, ⟨fun ha => by have := hz ha; dsimp [headBound] at this; omega, hLt⟩⟩
  | mBL =>
    rcases hV with ⟨hM, hR, hL⟩
    rcases R with _ | ⟨⟨d, b⟩, Rt⟩
    · refine ⟨evalCfg (.mCL, push1L L, []), step_mBL_nil L,
        Or.inl ⟨(.mCL, push1L L, []),
          ⟨by rw [lTag_push1L]; exact ok_mBL_nil (lTag L) hM, trivial, ?_⟩, rfl⟩⟩
      rcases L with _ | ⟨⟨_ | z, _ | a⟩, Lt⟩
      · exact ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, trivial⟩
      · cases not_ok_mBL_nil_a0 .z0 hM
      · exact ⟨by simp [push1L], hL.2⟩
      · cases not_ok_mBL_nil_a0 (zClass (z + 1)) hM
      · exact ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, ⟨by omega, hL.2⟩⟩
    · rcases hR with ⟨hr1, hRt⟩
      rcases L with _ | ⟨⟨z, a⟩, Lt⟩
      · rcases d with _ | d
        · cases b with
          | false =>
            rcases Rt with _ | ⟨⟨d2, b2⟩, Rt2⟩
            · exact ⟨evalCfg (.mBR, [], [(1, false)]), step_mBL_nil_0_false_nil,
                Or.inl ⟨(.mBR, [], [(1, false)]), ⟨rfl, ⟨rfl, trivial⟩, trivial⟩, rfl⟩⟩
            · have hok := ok_mBL_nil_0_false_cons (pClass d2) b2 hM hr1
              exact ⟨evalCfg (.mBR, [], (1, true) :: (d2, b2) :: Rt2),
                step_mBL_nil_0_false_cons (d2, b2) Rt2,
                Or.inl ⟨(.mBR, [], (1, true) :: (d2, b2) :: Rt2), ⟨hok.1, ⟨hok.2, hRt⟩, trivial⟩, rfl⟩⟩
          | true =>
            rcases Rt with _ | ⟨r1, Rt2⟩
            · cases hr1
            · exact ⟨cfgHalt ([1, 1, 1, 0, 0, 1] +> default) r1 Rt2,
                step_mBL_nil_0_true_halt r1 Rt2, Or.inr (step_cfgHalt_isNone _ r1 Rt2)⟩
        · simp only [rTag, pClass_succ] at hM hr1
          have hok := ok_mBL_nil_succ (pClass d) b (rTag Rt) hM hr1
          exact ⟨evalCfg (.mBR, [], (1, false) :: (d, b) :: Rt), step_mBL_nil_succ d b Rt,
            Or.inl ⟨(.mBR, [], (1, false) :: (d, b) :: Rt), ⟨hok.1, ⟨hok.2.1, hok.2.2, hRt⟩, trivial⟩, rfl⟩⟩
      · rcases hL with ⟨hz, hLt⟩
        rcases z with _ | _ | _ | z
        · -- z = 0
          rcases d with _ | d
          · cases b with
            | false =>
              rcases a with _ | a
              · cases not_ok_mBL_z0_0_a0 false hM
              · simp only [lTag, zClass, pClass_succ] at hM
                exact ⟨evalCfg (.mCL, push1L (addZero1L (addZero1L (peel1L (a + 1) Lt))), Rt),
                  step_mBL_z0_0_false (a + 1) Lt Rt,
                  Or.inl ⟨(.mCL, push1L (addZero1L (addZero1L (peel1L (a + 1) Lt))), Rt),
                    ⟨ok_mBL_z0_0_false_asucc (pClass a) (rTag Rt) hM hr1, hRt,
                     ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩⟩, rfl⟩⟩
            | true =>
              rcases a with _ | a
              · cases not_ok_mBL_z0_0_a0 true hM
              · simp only [lTag, zClass, pClass_succ] at hM
                exact ⟨evalCfg (.mDL, push1L (push1L (addZero1L (addZero1L (peel1L (a + 1) Lt)))), Rt),
                  step_mBL_z0_0_true (a + 1) Lt Rt,
                  Or.inl ⟨(.mDL, push1L (push1L (addZero1L (addZero1L (peel1L (a + 1) Lt)))), Rt),
                    ⟨ok_mBL_z0_0_true_asucc (pClass a) (rTag Rt) hM hr1, hRt,
                     ⟨by simp [peel1L, addZero1L, push1L], ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩⟩, rfl⟩⟩
          · simp only [rTag, pClass_succ] at hM hr1
            refine ⟨evalCfg (.mBL, addZero1L (addZero1L (peel1L a Lt)), (d, b) :: Rt),
              step_mBL_z0_succ a d b Lt Rt,
              Or.inl ⟨(.mBL, addZero1L (addZero1L (peel1L a Lt)), (d, b) :: Rt), ?_, rfl⟩⟩
            rcases a with _ | a
            · rcases Lt with _ | ⟨⟨z2, a2⟩, Lt2⟩
              · have hok := ok_mBL_z0_succ_a0_nil (pClass d) b (rTag Rt) hM hr1
                exact ⟨hok.1, ⟨hok.2, hRt⟩, trivial⟩
              · have hok := ok_mBL_z0_succ_a0_cons (zClass z2) (pClass a2) (pClass d) b (rTag Rt) hM hr1
                exact ⟨by simpa [peel1L, addZero1L, lTag, zClass_succ] using hok.1,
                  ⟨hok.2, hRt⟩,
                  ⟨fun ha2 => by have := hLt.1 ha2; dsimp [headBound]; omega, hLt.2⟩⟩
            · simp only [lTag, zClass, pClass_succ] at hM
              have hok := ok_mBL_z0_succ_asucc (pClass a) (pClass d) b (rTag Rt) hM hr1
              exact ⟨hok.1, ⟨hok.2, hRt⟩, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩
        · -- z = 1
          rcases d with _ | d
          · cases b with
            | false =>
              rcases Rt with _ | ⟨⟨d2, b2⟩, Rt2⟩
              · have hok := ok_mBL_z1_0_false_nil (pClass a) (lTag Lt) hM
                exact ⟨evalCfg (.mBR, Lt, [(a + 2, false)]), step_mBL_z1_0_false_nil a Lt,
                  Or.inl ⟨(.mBR, Lt, [(a + 2, false)]),
                    ⟨by simpa [pClass_succ] using hok.1,
                     ⟨by simpa [pClass_succ] using hok.2, trivial⟩,
                     validL_of_tailOkL .mBR Lt hLt⟩, rfl⟩⟩
              · have hok := ok_mBL_z1_0_false_cons (pClass a) (lTag Lt) (pClass d2) b2 hM hr1
                exact ⟨evalCfg (.mBR, Lt, (a + 2, true) :: (d2, b2) :: Rt2),
                  step_mBL_z1_0_false_cons a Lt (d2, b2) Rt2,
                  Or.inl ⟨(.mBR, Lt, (a + 2, true) :: (d2, b2) :: Rt2),
                    ⟨by simpa [pClass_succ] using hok.1,
                     ⟨by simpa [pClass_succ] using hok.2, hRt⟩,
                     validL_of_tailOkL .mBR Lt hLt⟩, rfl⟩⟩
            | true =>
              simp only [lTag, zClass, rTag, pClass] at hM
              rw [not_ok_mBL_z1_0_true (pClass a)] at hM
              cases hM
          · simp only [rTag, pClass_succ] at hM hr1
            have hok := ok_mBL_z1_succ (pClass a) (lTag Lt) (pClass d) b (rTag Rt) hM hr1
            exact ⟨evalCfg (.mBR, Lt, (a + 2, false) :: (d, b) :: Rt), step_mBL_z1_succ a d b Lt Rt,
              Or.inl ⟨(.mBR, Lt, (a + 2, false) :: (d, b) :: Rt),
                ⟨by simpa [pClass_succ] using hok.1,
                 ⟨by simpa [pClass_succ] using hok.2.1, hok.2.2, hRt⟩,
                 validL_of_tailOkL .mBR Lt hLt⟩, rfl⟩⟩
        · -- z = 2
          rcases d with _ | d
          · cases b with
            | false =>
              rcases Rt with _ | ⟨⟨d2, b2⟩, Rt2⟩
              · have hok := ok_mBL_zsucc2_0_false_nil .z0 (pClass a) hM
                exact ⟨evalCfg (.mBR, (0, a) :: Lt, [(1, false)]), step_mBL_zsucc2_0_false_nil 0 a Lt,
                  Or.inl ⟨(.mBR, (0, a) :: Lt, [(1, false)]),
                    ⟨hok.1, ⟨hok.2, trivial⟩, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩, rfl⟩⟩
              · have hok := ok_mBL_zsucc2_0_false_cons .z0 (pClass a) (pClass d2) b2 hM hr1
                exact ⟨evalCfg (.mBR, (0, a) :: Lt, (1, true) :: (d2, b2) :: Rt2),
                  step_mBL_zsucc2_0_false_cons 0 a Lt (d2, b2) Rt2,
                  Or.inl ⟨(.mBR, (0, a) :: Lt, (1, true) :: (d2, b2) :: Rt2),
                    ⟨hok.1, ⟨hok.2, hRt⟩, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩, rfl⟩⟩
            | true =>
              rcases Rt with _ | ⟨r1, Rt2⟩
              · cases hr1
              · rcases half_split a with ⟨k, rfl⟩ | ⟨k, rfl⟩
                · simp only [lTag, zClass, rTag, pClass] at hM
                  rcases pClass_two_mul k with hp | hp <;> rw [hp] at hM <;> cases hM
                · rcases step_mBL_z2_odd_halt k Lt r1 Rt2 with ⟨tl', hstep⟩
                  exact ⟨cfgHalt tl' r1 Rt2, hstep, Or.inr (step_cfgHalt_isNone tl' r1 Rt2)⟩
          · simp only [rTag, pClass_succ] at hM hr1
            have hok := ok_mBL_zsucc2_succ .z0 (pClass a) (pClass d) b (rTag Rt) hM hr1
            exact ⟨evalCfg (.mBR, (0, a) :: Lt, (1, false) :: (d, b) :: Rt),
              step_mBL_zsucc2_succ 0 a d b Lt Rt,
              Or.inl ⟨(.mBR, (0, a) :: Lt, (1, false) :: (d, b) :: Rt),
                ⟨hok.1, ⟨hok.2.1, hok.2.2, hRt⟩, ⟨fun _ => by (try dsimp [ValidL, TailOkL, headBound]); omega, hLt⟩⟩, rfl⟩⟩
        · -- z + 3
          have hz_el : a = 0 → z + 1 ≤ headBound .mBR := fun ha => by
            have := hz ha; dsimp [headBound] at this ⊢; omega
          rcases d with _ | d
          · cases b with
            | false =>
              simp only [lTag, zClass_succ] at hM
              rcases Rt with _ | ⟨⟨d2, b2⟩, Rt2⟩
              · have hok := ok_mBL_zsucc2_0_false_nil (zSucc (zClass z)) (pClass a) hM
                exact ⟨evalCfg (.mBR, (z + 1, a) :: Lt, [(1, false)]),
                  step_mBL_zsucc2_0_false_nil (z + 1) a Lt,
                  Or.inl ⟨(.mBR, (z + 1, a) :: Lt, [(1, false)]),
                    ⟨by simpa [zClass_succ] using hok.1, ⟨hok.2, trivial⟩, ⟨hz_el, hLt⟩⟩, rfl⟩⟩
              · have hok := ok_mBL_zsucc2_0_false_cons (zSucc (zClass z)) (pClass a) (pClass d2) b2 hM hr1
                exact ⟨evalCfg (.mBR, (z + 1, a) :: Lt, (1, true) :: (d2, b2) :: Rt2),
                  step_mBL_zsucc2_0_false_cons (z + 1) a Lt (d2, b2) Rt2,
                  Or.inl ⟨(.mBR, (z + 1, a) :: Lt, (1, true) :: (d2, b2) :: Rt2),
                    ⟨by simpa [zClass_succ] using hok.1, ⟨hok.2, hRt⟩, ⟨hz_el, hLt⟩⟩, rfl⟩⟩
            | true =>
              rcases Rt with _ | ⟨r1, Rt2⟩
              · cases hr1
              · exact ⟨cfgHalt ([1, 1, 1, 0, 0, 1] +> (lBlock (z, a) +> encLeft Lt)) r1 Rt2,
                  step_mBL_zsucc3_0_true_halt z a Lt r1 Rt2,
                  Or.inr (step_cfgHalt_isNone _ r1 Rt2)⟩
          · simp only [lTag, zClass_succ, rTag, pClass_succ] at hM hr1
            have hok := ok_mBL_zsucc2_succ (zSucc (zClass z)) (pClass a) (pClass d) b (rTag Rt) hM hr1
            exact ⟨evalCfg (.mBR, (z + 1, a) :: Lt, (1, false) :: (d, b) :: Rt),
              step_mBL_zsucc2_succ (z + 1) a d b Lt Rt,
              Or.inl ⟨(.mBR, (z + 1, a) :: Lt, (1, false) :: (d, b) :: Rt),
                ⟨by simpa [zClass_succ] using hok.1, ⟨hok.2.1, hok.2.2, hRt⟩, ⟨hz_el, hLt⟩⟩, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hV : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hV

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
    ⟨[.mBR, .mCL, .mDL, .mBL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF
