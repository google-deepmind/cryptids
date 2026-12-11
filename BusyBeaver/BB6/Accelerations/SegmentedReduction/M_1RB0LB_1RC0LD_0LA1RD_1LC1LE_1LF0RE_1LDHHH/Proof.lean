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
# Busy Beaver Machine `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter
open BusyBeaver

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Three boundary head modes of `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`. -/
inductive SegMode where
  | mEL
  | mAL
  | mBL0
deriving DecidableEq, Repr

/-- Prepends `n` ones onto a `ListBlank (Fin 2)` half-tape. -/
def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

/-- Prepends `n` zeros onto a `ListBlank (Fin 2)` half-tape. -/
def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

/-- Non-empty run of `a + 1` ones as a finite list. -/
def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | a + 1 => 1 :: onesWord a

/-- Curried helper for `blockWord`: `0^(z+1) ++ 1^(a+1)`. -/
def blockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord a
  | z + 1, a => 0 :: blockAux z a

/-- Stack codeword `(z, a) ↦ 0^(z+1) ++ 1^(a+1)`. -/
def blockWord (p : ℕ × ℕ) : List (Fin 2) :=
  blockAux p.1 p.2

/-- Direct right-folded block stack encoding. -/
def encBlocks : List (ℕ × ℕ) → zB
  | [] => default
  | (z, a) :: bs => prependZeros (z + 1) ((1 : Fin 2) >> prependOnes a (encBlocks bs))

abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Tail of `Ls`: every block `(z, a)` has `1 ≤ a`. -/
def ValidLsTail : List (ℕ × ℕ) → Prop
  | [] => True
  | (_, a) :: rest => 1 ≤ a ∧ ValidLsTail rest

/-- Left stack invariant: head block satisfies `z ≤ 1 ∨ 1 ≤ a`, and every tail block has `1 ≤ a`. -/
def ValidLs : List (ℕ × ℕ) → Prop
  | [] => True
  | (z, a) :: rest => (z ≤ 1 ∨ 1 ≤ a) ∧ ValidLsTail rest

/-- Right stack invariant: every block has `a ≠ 1`, and whenever `a = 0`, any following block has `2 ≤ z`. -/
def ValidRs : List (ℕ × ℕ) → Prop
  | [] => True
  | [(_, a)] => a ≠ 1
  | (_, a) :: (z2, a2) :: rest => a ≠ 1 ∧ (a = 0 → 2 ≤ z2) ∧ ValidRs ((z2, a2) :: rest)

/-- Head-zero-ones guard in `.mEL`. -/
def GuardELa0 (l1 r1 : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (z0, 0) :: _ => z0 = 0 ∧ (l1 = 0 ∨ (l1 = 3 ∧ r1 = 2))
  | (_, _ + 1) :: _ => True

/-- Coupling guard in `.mEL` on `r1 = 1` and `(l1 = 2, r1 = 4)`. -/
def GuardELRs (l1 r1 : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (0, _) :: _ => r1 ≠ 1 ∧ ¬(l1 = 2 ∧ r1 = 4)
  | (_ + 1, _) :: _ => True

/-- Head-zero-ones guard in `.mAL`. -/
def GuardALa0 (l1 : ℕ) (Rs : List (ℕ × ℕ)) : List (ℕ × ℕ) → Prop
  | [] => True
  | (z0, 0) :: _ =>
    (l1 = 2 ∧ z0 = 0) ∨
    (l1 = 0 ∧ z0 = 0) ∨
    (l1 = 0 ∧ z0 = 1 ∧ ∃ Rs2, Rs = (0, 2) :: Rs2)
  | (_, _ + 1) :: _ => True

/-- Closed structural validity invariant on `SegState`. -/
def ValidSeg : SegState → Prop
  | (.mEL, l1, Ls, r1, Rs) =>
    ValidLs Ls ∧ ValidRs Rs ∧ 1 ≤ r1 ∧
    (l1 = 0 → r1 = 1) ∧ (l1 = 1 → r1 ≤ 4) ∧ (l1 = 2 → r1 ≤ 4) ∧
    GuardELa0 l1 r1 Ls ∧ GuardELRs l1 r1 Rs
  | (.mAL, l1, Ls, r1, Rs) =>
    ValidLs Ls ∧ ValidRs Rs ∧ r1 = 0 ∧ GuardALa0 l1 Rs Ls
  | (.mBL0, l1, Ls, r1, Rs) =>
    l1 = 0 ∧ Ls = [] ∧ r1 = 0 ∧ ValidRs Rs

/-- Two-region left half-tape: leading `[1]` run `.reg` plus `(z, a)` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map blockWord)]

/-- Two-region right half-tape: leading `[1]` run `.reg` plus `(z, a)` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.2.2.1, .finWord (s.2.2.2.2.map blockWord)]

theorem prependOnes_cons_right (k : ℕ) (t : zB) :
    prependOnes k ((1 : Fin 2) >> t) = (1 : Fin 2) >> prependOnes k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependOnes, ih]

theorem prependZeros_cons_right (k : ℕ) (t : zB) :
    prependZeros k ((0 : Fin 2) >> t) = (0 : Fin 2) >> prependZeros k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependZeros, ih]

theorem prependZeros_default (k : ℕ) :
    prependZeros k (default : zB) = default := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prependZeros, ih, zero_cons_default]

theorem prependZeros_add (m n : ℕ) (t : zB) :
    prependZeros m (prependZeros n t) = prependZeros (m + n) t := by
  induction m with
  | zero => simp [prependZeros]
  | succ m ih =>
    simp only [prependZeros, Nat.succ_add]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem ones_pow_append (n : ℕ) (t : zB) :
    (([1] : List (Fin 2)) ^ n) +> t = prependOnes n t := by
  induction n generalizing t with
  | zero => simp [prependOnes]
  | succ k ih =>
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc,
      ListBlank.append_cons, ListBlank.append_nil, ih t]
    rfl

theorem onesWord_append (a : ℕ) (t : zB) :
    onesWord a +> t = (1 : Fin 2) >> prependOnes a t := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [onesWord, ListBlank.append_cons]
    change (1 : Fin 2) >> (onesWord a +> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> prependOnes a t
    rw [ih]

theorem blockAux_append (z a : ℕ) (t : zB) :
    blockAux z a +> t = prependZeros (z + 1) ((1 : Fin 2) >> prependOnes a t) := by
  induction z with
  | zero =>
    simp only [blockAux, prependZeros, ListBlank.append_cons]
    change (0 : Fin 2) >> (onesWord a +> t) =
      (0 : Fin 2) >> (1 : Fin 2) >> prependOnes a t
    rw [onesWord_append]
  | succ z ih =>
    simp only [blockAux, ListBlank.append_cons]
    exact congrArg ((0 : Fin 2) >> ·) ih

theorem blockWord_append (p : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    blockWord p +> encBlocks bs = encBlocks (p :: bs) := by
  rcases p with ⟨z, a⟩
  exact blockAux_append z a (encBlocks bs)

theorem evalSegmentedHalf_blockWord :
    ∀ bs : List (ℕ × ℕ), evalSegmentedHalf [.finWord (bs.map blockWord)] = encBlocks bs
  | [] => by simp [encBlocks, evalSegmentedHalf, evalSegRegion]
  | p :: rest => by
    have ih := evalSegmentedHalf_blockWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc]
    simp only [evalSegmentedHalf] at ih
    rw [ih, blockWord_append]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = prependOnes s.2.1 (encBlocks s.2.2.1) := by
  rcases s with ⟨_, l1, Ls, _, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ l1) +> evalSegmentedHalf [.finWord (Ls.map blockWord)] = _
  rw [evalSegmentedHalf_blockWord, ones_pow_append]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = prependOnes s.2.2.2.1 (encBlocks s.2.2.2.2) := by
  rcases s with ⟨_, _, _, r1, Rs⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  change (([1] : List (Fin 2)) ^ r1) +> evalSegmentedHalf [.finWord (Rs.map blockWord)] = _
  rw [evalSegmentedHalf_blockWord, ones_pow_append]

theorem encBlocks_nth_zero : ∀ bs : List (ℕ × ℕ), (encBlocks bs).nth 0 = (0 : Fin 2)
  | [] => WordRunStack.nth_default 0
  | (z, a) :: rest => by
    simp only [encBlocks, prependZeros]
    exact WordRunStack.nth_cons_zero 0 _

theorem noFactor_0110_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 1, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 1, 0] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 0] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0110_prependZeros_10 (z : ℕ) (u : zB)
    (hu0 : u.nth 0 = (0 : Fin 2))
    (hu : WordRunStack.NoFactor [0, 1, 1, 0] ((1 : Fin 2) >> u)) :
    WordRunStack.NoFactor [0, 1, 1, 0] (prependZeros (z + 1) ((1 : Fin 2) >> u)) := by
  induction z with
  | zero =>
    simp only [prependZeros]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 0] 0 _ hu 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, hu0]; decide)
  | succ z' ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 0] 0 _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_0110_prependZeros_111 (z : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [0, 1, 1, 0] ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u)) :
    WordRunStack.NoFactor [0, 1, 1, 0]
      (prependZeros (z + 1) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u)) := by
  induction z with
  | zero =>
    simp only [prependZeros]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 0] 0 _ hu 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)
  | succ z' ih =>
    simp only [prependZeros] at ih ⊢
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 1, 0] 0 _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)

theorem validRs_head_tail {z a : ℕ} {rest : List (ℕ × ℕ)} (h : ValidRs ((z, a) :: rest)) :
    a ≠ 1 ∧ ValidRs rest := by
  rcases rest with _ | ⟨⟨z2, a2⟩, rest2⟩
  · exact ⟨h, trivial⟩
  · exact ⟨h.1, h.2.2⟩

theorem noFactor_0110_encBlocks :
    ∀ Rs : List (ℕ × ℕ), ValidRs Rs → WordRunStack.NoFactor [0, 1, 1, 0] (encBlocks Rs)
  | [], _ => WordRunStack.noFactor_default [0, 1, 1, 0] 1 (by decide) (by decide)
  | (z, a) :: rest, hv => by
    rcases validRs_head_tail hv with ⟨ha, hrest⟩
    have ih := noFactor_0110_encBlocks rest hrest
    rcases a with _ | _ | a2
    · have h1 := noFactor_0110_prependOnes 1 (encBlocks rest) ih
      simp only [encBlocks, prependOnes] at h1 ⊢
      exact noFactor_0110_prependZeros_10 z (encBlocks rest) (encBlocks_nth_zero rest) h1
    · exact absurd rfl ha
    · have h111 := noFactor_0110_prependOnes (a2 + 3) (encBlocks rest) ih
      simp only [encBlocks, prependOnes] at h111 ⊢
      exact noFactor_0110_prependZeros_111 z (prependOnes a2 (encBlocks rest)) h111

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1, 1, 0]
    (fun s hv => by
      rcases s with ⟨m, l1, Ls, r1, Rs⟩
      have hRs : ValidRs Rs := by
        cases m with
        | mEL => exact hv.2.1
        | mAL => exact hv.2.1
        | mBL0 => exact hv.2.2.2
      rw [evalSegmentedHalf_segsR]
      exact noFactor_0110_prependOnes r1 _ (noFactor_0110_encBlocks Rs hRs))

theorem noFactor_00010_prependOnes (k : ℕ) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1, 0] t) :
    WordRunStack.NoFactor [0, 0, 0, 1, 0] (prependOnes k t) := by
  induction k with
  | zero => exact ht
  | succ _ ih =>
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 1 _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_00010_prependZeros_11 (z : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [0, 0, 0, 1, 0] ((1 : Fin 2) >> (1 : Fin 2) >> u)) :
    WordRunStack.NoFactor [0, 0, 0, 1, 0]
      (prependZeros (z + 1) ((1 : Fin 2) >> (1 : Fin 2) >> u)) := by
  induction z with
  | zero =>
    simp only [prependZeros]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ hu 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | succ z1 ih1 =>
    cases z1 with
    | zero =>
      simp only [prependZeros] at ih1 ⊢
      exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ ih1 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    | succ z2 =>
      cases z2 with
      | zero =>
        simp only [prependZeros] at ih1 ⊢
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ ih1 4 (by decide)
          (by
            rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
              WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
            decide)
      | succ z3 =>
        simp only [prependZeros] at ih1 ⊢
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ ih1 3 (by decide)
          (by
            rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
              WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
            decide)

theorem validLs_of_tail : ∀ Ls : List (ℕ × ℕ), ValidLsTail Ls → ValidLs Ls
  | [], _ => trivial
  | (_, _) :: _, ⟨ha, hrest⟩ => ⟨Or.inr ha, hrest⟩

theorem noFactor_00010_encBlocks :
    ∀ Ls : List (ℕ × ℕ), ValidLs Ls → WordRunStack.NoFactor [0, 0, 0, 1, 0] (encBlocks Ls)
  | [], _ => WordRunStack.noFactor_default [0, 0, 0, 1, 0] 3 (by decide) (by decide)
  | (z, a) :: rest, ⟨hza, htail⟩ => by
    have ih := noFactor_00010_encBlocks rest (validLs_of_tail rest htail)
    rcases a with _ | a1
    · have hz1 : z ≤ 1 := by rcases hza with hz | ha; exact hz; omega
      have h1 := noFactor_00010_prependOnes 1 (encBlocks rest) ih
      simp only [encBlocks, prependOnes] at h1 ⊢
      rcases z with _ | _ | z2
      · simp only [prependZeros]
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ h1 1 (by decide)
          (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      · simp only [prependZeros]
        have h01 : WordRunStack.NoFactor [0, 0, 0, 1, 0] ((0 : Fin 2) >> (1 : Fin 2) >> encBlocks rest) :=
          WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ h1 1 (by decide)
            (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
        exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 1, 0] 0 _ h01 2 (by decide)
          (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
      · omega
    · have h11 := noFactor_00010_prependOnes (a1 + 2) (encBlocks rest) ih
      simp only [encBlocks, prependOnes] at h11 ⊢
      exact noFactor_00010_prependZeros_11 z (prependOnes a1 (encBlocks rest)) h11

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 1, 0]
    (fun s hv => by
      rcases s with ⟨m, l1, Ls, r1, Rs⟩
      have hLs : ValidLs Ls := by
        cases m with
        | mEL => exact hv.1
        | mAL => exact hv.1
        | mBL0 =>
          rcases hv with ⟨_, rfl, _, _⟩
          trivial
      rw [evalSegmentedHalf_segsL]
      exact noFactor_00010_prependOnes l1 _ (noFactor_00010_encBlocks Ls hLs))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encBlocks s.2.2.1)
  let Rb := prependOnes s.2.2.2.1 (encBlocks s.2.2.2.2)
  match s.1 with
  | .mEL => Lb <{{(4 : Fin 6)}} Rb
  | .mAL => Lb <{{(0 : Fin 6)}} Rb
  | .mBL0 => Lb <{{(1 : Fin 6)}} ((0 : Fin 2) >> Rb)

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mBL0 =>
    refine ⟨1, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, l1, Ls, r1, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

def s₀ : SegState := (.mEL, 2, [], 3, [])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨trivial, trivial, by decide, by decide, by decide, by decide, trivial, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, prependOnes, encBlocks]
  execute

/-- Sweeps state `E` right across `k + 1` ones on `R`, pushing `k + 1` zeros onto `L`. -/
theorem step_ER_ones (k : ℕ) (L_acc R_tail : zB) :
    (L_acc {{(4 : Fin 6)}}> prependOnes (k + 1) R_tail) [target_tm]⊢⁺
      (prependZeros (k + 1) L_acc {{(4 : Fin 6)}}> R_tail) := by
  induction k generalizing L_acc with
  | zero =>
    dsimp only [prependOnes, prependZeros]
    execute
  | succ k ih =>
    have h1 : (L_acc {{(4 : Fin 6)}}> ((1 : Fin 2) >> prependOnes (k + 1) R_tail)) [target_tm]⊢⁺
        (((0 : Fin 2) >> L_acc) {{(4 : Fin 6)}}> prependOnes (k + 1) R_tail) := by
      execute
    have h2 := ih ((0 : Fin 2) >> L_acc)
    rw [prependZeros_cons_right] at h2
    exact stepPlus_trans h1 h2

/-- Enters `ER` from `EL` (`1 >> Lb'`) and sweeps `k + 1` ones on `R`. -/
theorem step_EL_to_ER (k : ℕ) (Lb' R_tail : zB) :
    (((1 : Fin 2) >> Lb') <{{(4 : Fin 6)}} prependOnes (k + 1) R_tail) [target_tm]⊢⁺
      (prependZeros (k + 2) Lb' {{(4 : Fin 6)}}> R_tail) := by
  have h1 : (((1 : Fin 2) >> Lb') <{{(4 : Fin 6)}} prependOnes (k + 1) R_tail) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb') {{(4 : Fin 6)}}> prependOnes (k + 1) R_tail) := by
    execute
  have h2 := step_ER_ones k ((0 : Fin 2) >> Lb') R_tail
  rw [prependZeros_cons_right] at h2
  exact stepPlus_trans h1 h2

/-- Pumps `zl + 1` zeros from `L` onto `R` from `.mAL` with `l1 = 1`. -/
theorem step_AL_pump_zeros (zl : ℕ) (L_tail R_sub : zB) :
    (((1 : Fin 2) >> prependZeros (zl + 1) L_tail) <{{(0 : Fin 6)}} ((0 : Fin 2) >> R_sub)) [target_tm]⊢⁺
      (((1 : Fin 2) >> L_tail) <{{(0 : Fin 6)}} prependZeros (zl + 2) R_sub) := by
  induction zl generalizing R_sub with
  | zero =>
    dsimp only [prependZeros]
    execute
  | succ zl ih =>
    have h1 :
        (((1 : Fin 2) >> (0 : Fin 2) >> prependZeros (zl + 1) L_tail) <{{(0 : Fin 6)}}
          ((0 : Fin 2) >> R_sub)) [target_tm]⊢⁺
        (((1 : Fin 2) >> prependZeros (zl + 1) L_tail) <{{(0 : Fin 6)}}
          ((0 : Fin 2) >> (0 : Fin 2) >> R_sub)) := by
      execute
    have h2 := ih ((0 : Fin 2) >> R_sub)
    rw [prependZeros_cons_right] at h2
    exact stepPlus_trans h1 h2

/-- Prepends `k` copies of `(2, 0)` onto a right block stack. -/
def rep20 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | k + 1, acc => (2, 0) :: rep20 k acc

theorem rep20_snoc (k : ℕ) (acc : List (ℕ × ℕ)) :
    rep20 k ((2, 0) :: acc) = (2, 0) :: rep20 k acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep20]
    exact congrArg ((2, 0) :: ·) ih

/-- Splits a left block stack into its maximal prefix of `(1, 1)` blocks and remainder. -/
def split11 : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | (0, a) :: xs => ([], (0, a) :: xs)
  | (1, 0) :: xs => ([], (1, 0) :: xs)
  | (1, 1) :: xs =>
    let sr := split11 xs
    ((1, 1) :: sr.1, sr.2)
  | (1, a + 2) :: xs => ([], (1, a + 2) :: xs)
  | (z + 2, a) :: xs => ([], (z + 2, a) :: xs)

theorem split11_spec :
    ∀ L : List (ℕ × ℕ), L = (split11 L).1 ++ (split11 L).2 ∧ (∀ x ∈ (split11 L).1, x = (1, 1))
  | [] => ⟨rfl, by intro _ h; cases h⟩
  | (z, a) :: xs => by
    cases z with
    | zero =>
      exact ⟨rfl, by intro _ h; cases h⟩
    | succ z1 =>
      cases z1 with
      | zero =>
        cases a with
        | zero =>
          exact ⟨rfl, by intro _ h; cases h⟩
        | succ a1 =>
          cases a1 with
          | zero =>
            rcases split11_spec xs with ⟨heq, hall⟩
            refine ⟨?_, ?_⟩
            · dsimp only [split11, List.cons_append]
              exact congrArg ((1, 1) :: ·) heq
            · intro y hy
              dsimp only [split11] at hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy'
              · rfl
              · exact hall y hy'
          | succ _ =>
            exact ⟨rfl, by intro _ h; cases h⟩
      | succ _ =>
        exact ⟨rfl, by intro _ h; cases h⟩

theorem step_AL_11_one (L_rest : List (ℕ × ℕ)) (zr ar : ℕ) (Rs2 : List (ℕ × ℕ)) :
    (evalCfg (.mAL, 2, (1, 1) :: L_rest, 0, (zr, ar) :: Rs2)) [target_tm]⊢⁺
      evalCfg (.mAL, 2, L_rest, 0, (0, 0) :: (zr + 2, ar) :: Rs2) := by
  dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
  execute

/-- Full-list `A<` reachability across an arbitrary prefix `(1, 1) :: ps` of `(1, 1)` blocks. -/
theorem step_AL_11_sweep (ps : List (ℕ × ℕ)) (rem : List (ℕ × ℕ)) (zr ar : ℕ) (Rs2 : List (ℕ × ℕ))
    (hps : ∀ x ∈ ps, x = (1, 1)) :
    (evalCfg (.mAL, 2, (1, 1) :: (ps ++ rem), 0, (zr, ar) :: Rs2)) [target_tm]⊢⁺
      evalCfg (.mAL, 2, rem, 0, (0, 0) :: rep20 ps.length ((zr + 2, ar) :: Rs2)) := by
  induction ps generalizing zr ar Rs2 with
  | nil =>
    simpa [rep20] using step_AL_11_one rem zr ar Rs2
  | cons x ps' ih =>
    have hx : x = (1, 1) := hps x (by simp)
    subst hx
    have hps' : ∀ y ∈ ps', y = (1, 1) := fun y hy => hps y (by simp [hy])
    have h1 := step_AL_11_one ((1, 1) :: (ps' ++ rem)) zr ar Rs2
    have h2 := ih 0 0 ((zr + 2, ar) :: Rs2) hps'
    rw [show 0 + 2 = 2 from rfl, rep20_snoc] at h2
    exact stepPlus_trans h1 h2

/-- Right stack update when `C0 -> 0LA` follows `E0, F0, D0` on `encBlocks Rs`. -/
def pushRC0 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 2)]
  | (0, ar) :: Rs2 => (0, ar + 3) :: Rs2
  | (zr + 1, ar) :: Rs2 => (0, 2) :: (zr, ar) :: Rs2

/-- Right `(r1, Rs)` update when `r1 = 1` in `.mEL` with `l1 ≥ 2`. -/
def stepR1 : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (3, [])
  | (0, ar) :: Rs2 => (ar + 4, Rs2)
  | (zr + 1, ar) :: Rs2 => (3, (zr, ar) :: Rs2)

/-- Macro-transition from `.mEL`. -/
def stepEL : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → Option SegState
  | _, _, 0, _ => none
  | 0, [], r1, Rs => some (.mAL, 0, [], 0, (0, r1 + 2) :: Rs)
  | 0, (0, _) :: _, _, _ => none
  | 0, (1, a) :: rest, r1, Rs => some (.mEL, a, rest, r1 + 3, Rs)
  | 0, (2, a) :: rest, r1, Rs => some (.mEL, a + 1, rest, r1 + 3, Rs)
  | 0, (3, a) :: rest, r1, Rs => some (.mAL, a + 1, rest, 0, (0, r1 + 2) :: Rs)
  | 0, (z + 4, a) :: rest, r1, Rs => some (.mAL, 0, (z, a) :: rest, 0, (0, r1 + 2) :: Rs)
  | 1, [], 1, Rs => some (.mAL, 0, [], 0, pushRC0 Rs)
  | 1, (0, a) :: rest, 1, Rs => some (.mAL, a + 1, rest, 0, pushRC0 Rs)
  | 1, (z + 1, a) :: rest, 1, Rs => some (.mAL, 0, (z, a) :: rest, 0, pushRC0 Rs)
  | 1, Ls, 2, Rs => some (.mAL, 0, Ls, 0, pushRC0 Rs)
  | 1, [], _ + 3, Rs => some (.mAL, 0, [], 0, pushRC0 Rs)
  | 1, (z, a) :: rest, r3 + 3, Rs => some (.mAL, 0, (z + r3 + 1, a) :: rest, 0, pushRC0 Rs)
  | l2 + 2, Ls, 1, Rs =>
    let outR := stepR1 Rs
    some (.mEL, l2 + 1, Ls, outR.1, outR.2)
  | l2 + 2, Ls, 2, Rs => some (.mAL, l2 + 1, Ls, 0, pushRC0 Rs)
  | l2 + 2, Ls, r3 + 3, Rs => some (.mAL, 0, (r3, l2) :: Ls, 0, pushRC0 Rs)

/-- Helper computing `(nl1_base, nLs)` after consuming one leading `0` of `encBlocks Ls`. -/
def popZeroL : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | (0, al) :: rest => (al + 1, rest)
  | (zl + 1, al) :: rest => (0, (zl, al) :: rest)

/-- Right stack with `(0, 0)` pushed onto `encBlocks Rs` after increasing `zr` by `2`. -/
def pushR00 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (zr, ar) :: Rs2 => (0, 0) :: (zr + 2, ar) :: Rs2

/-- Macro-transition from `.mAL`. -/
def stepAL : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Option SegState
  | l3 + 3, Ls, [] => some (.mEL, l3, Ls, 1, [])
  | l3 + 3, Ls, (zr, ar) :: Rs2 => some (.mEL, l3, Ls, 1, (zr + 2, ar) :: Rs2)
  | 1, [], Rs => some (.mBL0, 0, [], 0, Rs)
  | 1, (_, al) :: rest, [] => some (.mAL, al + 2, rest, 0, [])
  | 1, (zl, al) :: rest, (zr, ar) :: Rs2 =>
    some (.mAL, al + 2, rest, 0, (zr + zl + 1, ar) :: Rs2)
  | 2, [], Rs => some (.mAL, 0, [], 0, pushR00 Rs)
  | 2, (0, al) :: rest, [] => some (.mEL, al + 1, rest, 1, [])
  | 2, (0, al) :: rest, (zr, ar) :: Rs2 =>
    some (.mEL, al + 1, rest, 1, (zr + 2, ar) :: Rs2)
  | 2, (1, 1) :: Lt, (zr, ar) :: Rs2 =>
    let sr := split11 Lt
    some (.mAL, 2, sr.2, 0, (0, 0) :: rep20 sr.1.length ((zr + 2, ar) :: Rs2))
  | 2, (1, al) :: rest, Rs => some (.mAL, al + 1, rest, 0, pushR00 Rs)
  | 2, (zl + 2, al) :: rest, Rs => some (.mAL, 0, (zl, al) :: rest, 0, pushR00 Rs)
  | 0, Ls, [] =>
    let p := popZeroL Ls
    some (.mAL, p.1 + 2, p.2, 0, [])
  | 0, Ls, (zr + 1, ar) :: Rs2 =>
    let p := popZeroL Ls
    some (.mAL, p.1 + 2, p.2, 0, (zr, ar) :: Rs2)
  | 0, _, (0, 1) :: _ => none
  | 0, Ls, (0, ar2 + 2) :: Rs2 =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, ar2 + 2, Rs2)
  | 0, Ls, [(0, 0)] =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, 1, [])
  | 0, Ls, (0, 0) :: (0, ar2) :: Rs3 =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, ar2 + 2, Rs3)
  | 0, Ls, (0, 0) :: (zr2 + 1, ar2) :: Rs3 =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, 1, (zr2, ar2) :: Rs3)

/-- Macro-transition from `.mBL0`. -/
def stepBL0 : List (ℕ × ℕ) → Option SegState
  | [] => some (.mBL0, 0, [], 0, [])
  | (zr, ar) :: Rs2 => some (.mBL0, 0, [], 0, (zr + 1, ar) :: Rs2)

theorem validRs_cons (z a : ℕ) (Rs : List (ℕ × ℕ))
    (ha : a ≠ 1) (hz2 : ∀ z2 a2 rest, Rs = (z2, a2) :: rest → a = 0 → 2 ≤ z2)
    (hRs : ValidRs Rs) : ValidRs ((z, a) :: Rs) := by
  rcases Rs with _ | ⟨⟨z2, a2⟩, rest⟩
  · exact ha
  · exact ⟨ha, hz2 z2 a2 rest rfl, hRs⟩

theorem validRs_pushRC0_any (Rs : List (ℕ × ℕ)) (hRs : ValidRs Rs) : ValidRs (pushRC0 Rs) := by
  rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
  · simp [pushRC0, ValidRs]
  · rcases validRs_head_tail hRs with ⟨_, hRs2⟩
    exact validRs_cons 0 (ar + 3) Rs2 (by omega) (fun _ _ _ _ h0 => by omega) hRs2
  · rcases validRs_head_tail hRs with ⟨har, hRs2⟩
    have h1 : ValidRs ((zr, ar) :: Rs2) := by
      rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
      · exact har
      · exact ⟨har, hRs.2.1, hRs2⟩
    exact validRs_cons 0 2 ((zr, ar) :: Rs2) (by decide) (fun _ _ _ _ h0 => by omega) h1

theorem validRs_pushR00 (Rs : List (ℕ × ℕ)) (hRs : ValidRs Rs) : ValidRs (pushR00 Rs) := by
  rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
  · simp [pushR00, ValidRs]
  · rcases validRs_head_tail hRs with ⟨har, hRs2⟩
    have h1 : ValidRs ((zr + 2, ar) :: Rs2) := by
      rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
      · exact har
      · exact ⟨har, hRs.2.1, hRs2⟩
    exact validRs_cons 0 0 ((zr + 2, ar) :: Rs2) (by decide)
      (fun z2 a2 rest heq _ => by injection heq with hhd _; injection hhd with hz _; omega) h1

theorem validRs_rep20 (k : ℕ) (zr ar : ℕ) (Rs2 : List (ℕ × ℕ)) (hRs : ValidRs ((zr, ar) :: Rs2)) :
    ValidRs ((0, 0) :: rep20 k ((zr + 2, ar) :: Rs2)) := by
  have hbase : ValidRs ((zr + 2, ar) :: Rs2) := by
    rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
    · exact hRs
    · exact ⟨hRs.1, hRs.2.1, hRs.2.2⟩
  have hrep : ∀ n : ℕ, ValidRs (rep20 n ((zr + 2, ar) :: Rs2)) ∧
      ∃ z_top a_top tail, rep20 n ((zr + 2, ar) :: Rs2) = (z_top + 2, a_top) :: tail := by
    intro n
    induction n with
    | zero => exact ⟨hbase, zr, ar, Rs2, rfl⟩
    | succ n ih =>
      rcases ih with ⟨hv_n, zt, at_, tl, heq⟩
      refine ⟨?_, 0, 0, rep20 n ((zr + 2, ar) :: Rs2), rfl⟩
      simp only [rep20]
      rw [heq] at hv_n ⊢
      exact ⟨by decide, fun _ => by omega, hv_n⟩
  rcases hrep k with ⟨hv_k, zt, at_, tl, heq⟩
  rw [heq] at hv_k ⊢
  exact ⟨by decide, fun _ => by omega, hv_k⟩

theorem guardALa0_of_validLsTail (l1 : ℕ) (Rs Ls : List (ℕ × ℕ)) (ht : ValidLsTail Ls) :
    GuardALa0 l1 Rs Ls := by
  rcases Ls with _ | ⟨⟨z0, _ | a0⟩, rest⟩
  · trivial
  · exact absurd ht.1 (by decide)
  · trivial

theorem guardELa0_of_validLsTail (l1 r1 : ℕ) (Ls : List (ℕ × ℕ)) (ht : ValidLsTail Ls) :
    GuardELa0 l1 r1 Ls := by
  rcases Ls with _ | ⟨⟨z0, _ | a0⟩, rest⟩
  · trivial
  · exact absurd ht.1 (by decide)
  · trivial

theorem validLsTail_of_validLs_a0_false (Ls : List (ℕ × ℕ)) (hLs : ValidLs Ls)
    (hno : ∀ z0 rest, Ls = (z0, 0) :: rest → False) : ValidLsTail Ls := by
  rcases Ls with _ | ⟨⟨z0, _ | a0⟩, rest⟩
  · trivial
  · exact False.elim (hno z0 rest rfl)
  · exact ⟨by omega, hLs.2⟩

theorem validLsTail_append_right :
    ∀ ps rem : List (ℕ × ℕ), ValidLsTail (ps ++ rem) → ValidLsTail rem
  | [], rem, h => h
  | _ :: ps, rem, ⟨_, h⟩ => validLsTail_append_right ps rem h

theorem guardELRs_of_r1_ge2_ne4 (l1 r1 : ℕ) (Rs : List (ℕ × ℕ)) (hr2 : 2 ≤ r1) (h24 : ¬(l1 = 2 ∧ r1 = 4)) :
    GuardELRs l1 r1 Rs := by
  rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
  · trivial
  · exact ⟨by omega, h24⟩
  · trivial

theorem step_ER_C0_finish (L_rem : zB) (Rs : List (ℕ × ℕ)) :
    (prependZeros 3 L_rem {{(4 : Fin 6)}}> encBlocks Rs) [target_tm]⊢⁺
      (L_rem <{{(0 : Fin 6)}} encBlocks (pushRC0 Rs)) := by
  rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
  · dsimp only [prependZeros, encBlocks, pushRC0, prependOnes]
    execute
  · dsimp only [prependZeros, encBlocks, pushRC0, prependOnes]
    execute
  · dsimp only [prependZeros, encBlocks, pushRC0, prependOnes]
    execute

theorem step_EL_r1_eq_1_finish (l2 : ℕ) (Ls Rs : List (ℕ × ℕ)) :
    (prependZeros 2 ((1 : Fin 2) >> prependOnes l2 (encBlocks Ls)) {{(4 : Fin 6)}}> encBlocks Rs) [target_tm]⊢⁺
      evalCfg (.mEL, l2 + 1, Ls, (stepR1 Rs).1, (stepR1 Rs).2) := by
  rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
  · dsimp only [prependZeros, evalCfg, stepR1, encBlocks, prependOnes]
    execute
  · dsimp only [prependZeros, evalCfg, stepR1, encBlocks, prependOnes]
    execute
  · dsimp only [prependZeros, evalCfg, stepR1, encBlocks, prependOnes]
    execute

theorem step_EL_sound (l1 : ℕ) (Ls : List (ℕ × ℕ)) (r1 : ℕ) (Rs : List (ℕ × ℕ)) (s' : SegState)
    (hv : ValidSeg (.mEL, l1, Ls, r1, Rs)) (h : stepEL l1 Ls r1 Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL, l1, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hLs, hRs, hr1, hl0, hl1, hl2, hga0, hgRs⟩
  rcases r1 with _ | r1'
  · omega
  · rcases l1 with _ | _ | l2
    · -- l1 = 0
      have hr_eq1 : r1' = 0 := by have := hl0 rfl; omega
      subst hr_eq1
      rcases Ls with _ | ⟨⟨_ | _ | _ | _ | z4, a⟩, rest⟩
      · -- Ls = []
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have hRs' : ValidRs ((0, 3) :: Rs) :=
          validRs_cons 0 3 Rs (by decide) (fun _ _ _ _ h0 => by omega) hRs
        refine ⟨⟨trivial, hRs', rfl, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
      · -- Ls = (0, a) :: rest -> stepEL = none
        simp [stepEL] at h
      · -- Ls = (1, a) :: rest
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have ha1 : 1 ≤ a := by
          rcases a with _ | a0
          · dsimp only [GuardELa0] at hga0
            rcases hga0 with ⟨hbad, _⟩
            omega
          · omega
        have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
        have hga0' : GuardELa0 a 4 rest := guardELa0_of_validLsTail a 4 rest hLs.2
        have hgRs' : GuardELRs a 4 Rs := by
          rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
          · trivial
          · dsimp only [GuardELRs] at hgRs; exact absurd rfl hgRs.1
          · trivial
        refine ⟨⟨hLs', hRs, by omega, by omega, by omega, by omega, hga0', hgRs'⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
      · -- Ls = (2, a) :: rest
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have ha1 : 1 ≤ a := by rcases hLs.1 with hz | ha; omega; exact ha
        have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
        have hga0' : GuardELa0 (a + 1) 4 rest := guardELa0_of_validLsTail (a + 1) 4 rest hLs.2
        have hgRs' : GuardELRs (a + 1) 4 Rs := by
          rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
          · trivial
          · dsimp only [GuardELRs] at hgRs; exact absurd rfl hgRs.1
          · trivial
        refine ⟨⟨hLs', hRs, by omega, by omega, by omega, by omega, hga0', hgRs'⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
      · -- Ls = (3, a) :: rest
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
        have hRs' : ValidRs ((0, 3) :: Rs) :=
          validRs_cons 0 3 Rs (by decide) (fun _ _ _ _ h0 => by omega) hRs
        refine ⟨⟨hLs', hRs', rfl, guardALa0_of_validLsTail (a + 1) ((0, 3) :: Rs) rest hLs.2⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
      · -- Ls = (z4 + 4, a) :: rest
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have ha1 : 1 ≤ a := by rcases hLs.1 with hz | ha; omega; exact ha
        have hLs' : ValidLs ((z4, a) :: rest) := ⟨Or.inr ha1, hLs.2⟩
        have hRs' : ValidRs ((0, 3) :: Rs) :=
          validRs_cons 0 3 Rs (by decide) (fun _ _ _ _ h0 => by omega) hRs
        have hga' : GuardALa0 0 ((0, 3) :: Rs) ((z4, a) :: rest) :=
          guardALa0_of_validLsTail 0 ((0, 3) :: Rs) ((z4, a) :: rest) ⟨ha1, hLs.2⟩
        refine ⟨⟨hLs', hRs', rfl, hga'⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
    · -- l1 = 1
      have hLs_tail : ValidLsTail Ls :=
        validLsTail_of_validLs_a0_false Ls hLs (fun z0 rest heq => by
          rw [heq] at hga0
          dsimp only [GuardELa0] at hga0
          rcases hga0 with ⟨_, hbad | ⟨hbad, _⟩⟩ <;> omega)
      have hRs_out : ValidRs (pushRC0 Rs) := validRs_pushRC0_any Rs hRs
      rcases r1' with _ | _ | r3
      · -- r1 = 1
        rcases Ls with _ | ⟨⟨_ | z1, a⟩, rest⟩
        · simp only [stepEL, Option.some.injEq] at h
          subst h
          refine ⟨⟨trivial, hRs_out, rfl, trivial⟩, ?_⟩
          have h1 := step_EL_to_ER 0 (default : zB) (encBlocks Rs)
          have h2 : (prependZeros 2 (default : zB) {{(4 : Fin 6)}}> encBlocks Rs) =
              (prependZeros 3 (default : zB) {{(4 : Fin 6)}}> encBlocks Rs) := by
            rw [prependZeros_default, prependZeros_default]
          rw [h2] at h1
          exact stepPlus_trans h1 (step_ER_C0_finish default Rs)
        · simp only [stepEL, Option.some.injEq] at h
          subst h
          have hLs' : ValidLs rest := validLs_of_tail rest hLs_tail.2
          refine ⟨⟨hLs', hRs_out, rfl, guardALa0_of_validLsTail (a + 1) (pushRC0 Rs) rest hLs_tail.2⟩, ?_⟩
          have h1 := step_EL_to_ER 0 (encBlocks ((0, a) :: rest)) (encBlocks Rs)
          have h2 : prependZeros 2 (encBlocks ((0, a) :: rest)) =
              prependZeros 3 (prependOnes (a + 1) (encBlocks rest)) := rfl
          rw [h2] at h1
          exact stepPlus_trans h1 (step_ER_C0_finish (prependOnes (a + 1) (encBlocks rest)) Rs)
        · simp only [stepEL, Option.some.injEq] at h
          subst h
          have ha1 : 1 ≤ a := hLs_tail.1
          have hLs' : ValidLs ((z1, a) :: rest) := ⟨Or.inr ha1, hLs_tail.2⟩
          refine ⟨⟨hLs', hRs_out, rfl,
            guardALa0_of_validLsTail 0 (pushRC0 Rs) ((z1, a) :: rest) ⟨ha1, hLs_tail.2⟩⟩, ?_⟩
          have h1 := step_EL_to_ER 0 (encBlocks ((z1 + 1, a) :: rest)) (encBlocks Rs)
          have h2 : prependZeros 2 (encBlocks ((z1 + 1, a) :: rest)) =
              prependZeros 3 (encBlocks ((z1, a) :: rest)) := rfl
          rw [h2] at h1
          exact stepPlus_trans h1 (step_ER_C0_finish (encBlocks ((z1, a) :: rest)) Rs)
      · -- r1 = 2
        simp only [stepEL, Option.some.injEq] at h
        subst h
        refine ⟨⟨hLs, hRs_out, rfl, guardALa0_of_validLsTail 0 (pushRC0 Rs) Ls hLs_tail⟩, ?_⟩
        have h1 := step_EL_to_ER 1 (encBlocks Ls) (encBlocks Rs)
        exact stepPlus_trans h1 (step_ER_C0_finish (encBlocks Ls) Rs)
      · -- r1 = r3 + 3
        rcases Ls with _ | ⟨⟨z, a⟩, rest⟩
        · simp only [stepEL, Option.some.injEq] at h
          subst h
          refine ⟨⟨trivial, hRs_out, rfl, trivial⟩, ?_⟩
          have h1 := step_EL_to_ER (r3 + 2) (default : zB) (encBlocks Rs)
          have h2 : prependZeros (r3 + 4) (default : zB) = prependZeros 3 (default : zB) := by
            rw [prependZeros_default, prependZeros_default]
          rw [h2] at h1
          exact stepPlus_trans h1 (step_ER_C0_finish default Rs)
        · simp only [stepEL, Option.some.injEq] at h
          subst h
          have ha1 : 1 ≤ a := hLs_tail.1
          have hLs' : ValidLs ((z + r3 + 1, a) :: rest) := ⟨Or.inr ha1, hLs_tail.2⟩
          refine ⟨⟨hLs', hRs_out, rfl,
            guardALa0_of_validLsTail 0 (pushRC0 Rs) ((z + r3 + 1, a) :: rest) ⟨ha1, hLs_tail.2⟩⟩, ?_⟩
          have h1 := step_EL_to_ER (r3 + 2) (encBlocks ((z, a) :: rest)) (encBlocks Rs)
          have h2 : prependZeros (r3 + 4) (encBlocks ((z, a) :: rest)) =
              prependZeros 3 (encBlocks ((z + r3 + 1, a) :: rest)) := by
            simp only [encBlocks]
            rw [show r3 + 4 = 3 + (r3 + 1) by omega, ← prependZeros_add 3 (r3 + 1),
              prependZeros_add (r3 + 1) (z + 1), show r3 + 1 + (z + 1) = z + r3 + 1 + 1 by omega]
          rw [h2] at h1
          exact stepPlus_trans h1 (step_ER_C0_finish (encBlocks ((z + r3 + 1, a) :: rest)) Rs)
    · -- l1 = l2 + 2
      rcases r1' with _ | _ | r3
      · -- r1 = 1
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have hno0 : ∀ ar Rs2, Rs = (0, ar) :: Rs2 → False := by
          intro ar Rs2 heq
          rw [heq] at hgRs
          exact hgRs.1 rfl
        have h_out : ValidSeg (.mEL, l2 + 1, Ls, (stepR1 Rs).1, (stepR1 Rs).2) := by
          have hga0_no : ∀ z0 rest, Ls = (z0, 0) :: rest → False := by
            intro z0 rest heq
            rw [heq] at hga0
            dsimp only [GuardELa0] at hga0
            rcases hga0 with ⟨_, hbad | ⟨_, hbad⟩⟩ <;> omega
          have hLs_tail : ValidLsTail Ls := validLsTail_of_validLs_a0_false Ls hLs hga0_no
          rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
          · dsimp only [stepR1]
            refine ⟨hLs, trivial, by decide, by omega, by omega, by omega,
              guardELa0_of_validLsTail (l2 + 1) 3 Ls hLs_tail, trivial⟩
          · exact False.elim (hno0 ar Rs2 rfl)
          · dsimp only [stepR1]
            rcases validRs_head_tail hRs with ⟨har, hRs2⟩
            have hRs' : ValidRs ((zr, ar) :: Rs2) := by
              rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
              · exact har
              · exact ⟨har, hRs.2.1, hRs2⟩
            have hgRs' : GuardELRs (l2 + 1) 3 ((zr, ar) :: Rs2) :=
              guardELRs_of_r1_ge2_ne4 (l2 + 1) 3 ((zr, ar) :: Rs2) (by decide) (by omega)
            refine ⟨hLs, hRs', by decide, by omega, by omega, by omega,
              guardELa0_of_validLsTail (l2 + 1) 3 Ls hLs_tail, hgRs'⟩
        refine ⟨h_out, ?_⟩
        have h1 := step_EL_to_ER 0 ((1 : Fin 2) >> prependOnes l2 (encBlocks Ls)) (encBlocks Rs)
        exact stepPlus_trans h1 (step_EL_r1_eq_1_finish l2 Ls Rs)
      · -- r1 = 2
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have hRs_out : ValidRs (pushRC0 Rs) := validRs_pushRC0_any Rs hRs
        have hga' : GuardALa0 (l2 + 1) (pushRC0 Rs) Ls := by
          rcases Ls with _ | ⟨⟨z0, _ | a0⟩, rest⟩
          · trivial
          · dsimp only [GuardELa0] at hga0
            rcases hga0 with ⟨rfl, hbad | ⟨hl1_eq, _⟩⟩
            · omega
            · have hl2_1 : l2 = 1 := by omega
              subst hl2_1
              exact Or.inl ⟨rfl, rfl⟩
          · trivial
        refine ⟨⟨hLs, hRs_out, rfl, hga'⟩, ?_⟩
        have h1 := step_EL_to_ER 1 ((1 : Fin 2) >> prependOnes l2 (encBlocks Ls)) (encBlocks Rs)
        exact stepPlus_trans h1 (step_ER_C0_finish ((1 : Fin 2) >> prependOnes l2 (encBlocks Ls)) Rs)
      · -- r1 = r3 + 3
        simp only [stepEL, Option.some.injEq] at h
        subst h
        have hga0_no : ∀ z0 rest, Ls = (z0, 0) :: rest → False := by
          intro z0 rest heq
          rw [heq] at hga0
          dsimp only [GuardELa0] at hga0
          rcases hga0 with ⟨_, hbad | ⟨_, hbad⟩⟩ <;> omega
        have hLs_tail : ValidLsTail Ls := validLsTail_of_validLs_a0_false Ls hLs hga0_no
        have hRs_out : ValidRs (pushRC0 Rs) := validRs_pushRC0_any Rs hRs
        have hLs' : ValidLs ((r3, l2) :: Ls) := by
          rcases l2 with _ | l3
          · have hr4 : r3 + 3 ≤ 4 := hl2 rfl
            exact ⟨Or.inl (by omega), hLs_tail⟩
          · exact ⟨Or.inr (by omega), hLs_tail⟩
        have hga' : GuardALa0 0 (pushRC0 Rs) ((r3, l2) :: Ls) := by
          rcases l2 with _ | l3
          · have hr4 : r3 + 3 ≤ 4 := hl2 rfl
            rcases r3 with _ | _ | r5
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
              rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
              · exact ⟨[], rfl⟩
              · dsimp only [GuardELRs] at hgRs
                exact False.elim (hgRs.2 ⟨rfl, rfl⟩)
              · exact ⟨(zr, ar) :: Rs2, rfl⟩
            · omega
          · trivial
        refine ⟨⟨hLs', hRs_out, rfl, hga'⟩, ?_⟩
        have h1 := step_EL_to_ER (r3 + 2) ((1 : Fin 2) >> prependOnes l2 (encBlocks Ls)) (encBlocks Rs)
        have h2 : prependZeros (r3 + 4) ((1 : Fin 2) >> prependOnes l2 (encBlocks Ls)) =
            prependZeros 3 (encBlocks ((r3, l2) :: Ls)) := by
          simp only [encBlocks]
          rw [show r3 + 4 = 3 + (r3 + 1) by omega, ← prependZeros_add 3 (r3 + 1)]
        rw [h2] at h1
        exact stepPlus_trans h1 (step_ER_C0_finish (encBlocks ((r3, l2) :: Ls)) Rs)

theorem step_EL_halts (l1 : ℕ) (Ls : List (ℕ × ℕ)) (r1 : ℕ) (Rs : List (ℕ × ℕ))
    (hv : ValidSeg (.mEL, l1, Ls, r1, Rs)) (h : stepEL l1 Ls r1 Rs = none) :
    ∃ cfg', ((evalCfg (.mEL, l1, Ls, r1, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, _, hr1, _, _, _, _, _⟩
  rcases r1 with _ | r1'
  · omega
  · rcases l1 with _ | _ | l2
    · rcases Ls with _ | ⟨⟨_ | _ | _ | _ | z4, a⟩, rest⟩
      · simp [stepEL] at h
      · refine ⟨((1 : Fin 2) >> prependOnes a (encBlocks rest)) <{{(5 : Fin 6)}}
            ((1 : Fin 2) >> prependOnes (r1' + 1) (encBlocks Rs)), ?_,
            by simp only [step, Turing.ListBlank.head_cons]; rfl⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
      · simp [stepEL] at h
      · simp [stepEL] at h
      · simp [stepEL] at h
      · simp [stepEL] at h
    · rcases r1' with _ | _ | r3
      · rcases Ls with _ | ⟨⟨_ | z1, a⟩, rest⟩ <;> simp [stepEL] at h
      · simp [stepEL] at h
      · cases Ls <;> simp [stepEL] at h
    · rcases r1' with _ | _ | r3 <;> simp [stepEL] at h

theorem popZeroL_valid (Ls : List (ℕ × ℕ)) (Rs : List (ℕ × ℕ))
    (hLs : ValidLs Ls) (hga : GuardALa0 0 Rs Ls) :
    ValidLs (popZeroL Ls).2 ∧
    ((∀ z0 rest, (popZeroL Ls).2 = (z0, 0) :: rest →
      z0 = 0 ∧ (popZeroL Ls).1 = 0 ∧ ∃ Rs2, Rs = (0, 2) :: Rs2)) := by
  rcases Ls with _ | ⟨⟨_ | zl, al⟩, rest⟩
  · refine ⟨trivial, ?_⟩
    intro _ _ hbad; cases hbad
  · refine ⟨validLs_of_tail rest hLs.2, ?_⟩
    intro z0 rest' heq
    dsimp only [popZeroL] at heq
    rw [heq] at hLs
    exact absurd hLs.2.1 (by decide)
  · rcases al with _ | al1
    · dsimp only [GuardALa0] at hga
      rcases hga with ⟨hbad, _⟩ | ⟨_, hbad⟩ | ⟨_, hzl, Rs2, hRs_eq⟩
      · omega
      · cases hbad
      · have hzl0 : zl = 0 := by omega
        subst hzl0
        refine ⟨⟨Or.inl (by decide), hLs.2⟩, ?_⟩
        intro z0 rest' heq
        dsimp only [popZeroL] at heq
        injection heq with hhd _
        injection hhd with hz0 _
        exact ⟨hz0.symm, rfl, Rs2, hRs_eq⟩
    · refine ⟨⟨Or.inr (by omega), hLs.2⟩, ?_⟩
      intro z0 rest' heq
      dsimp only [popZeroL] at heq
      injection heq with hhd _
      injection hhd with _ hbad
      omega

theorem step_AL_0_L_eq (Ls : List (ℕ × ℕ)) :
    encBlocks Ls = (0 : Fin 2) >> prependOnes (popZeroL Ls).1 (encBlocks (popZeroL Ls).2) := by
  rcases Ls with _ | ⟨⟨_ | zl, al⟩, rest⟩
  · simp [encBlocks, popZeroL, prependOnes, zero_cons_default]
  · rfl
  · rfl

theorem step_AL_sound (l1 : ℕ) (Ls Rs : List (ℕ × ℕ)) (s' : SegState)
    (hv : ValidSeg (.mAL, l1, Ls, 0, Rs)) (h : stepAL l1 Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mAL, l1, Ls, 0, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨hLs, hRs, _, hga⟩
  rcases l1 with _ | _ | _ | l3
  · -- l1 = 0
    rcases popZeroL_valid Ls Rs hLs hga with ⟨hLs_p, hp_a0⟩
    have hL_eq := step_AL_0_L_eq Ls
    rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
    · -- Rs = []
      simp only [stepAL, Option.some.injEq] at h
      subst h
      have hga' : GuardALa0 ((popZeroL Ls).1 + 2) [] (popZeroL Ls).2 := by
        rcases h_p2 : (popZeroL Ls).2 with _ | ⟨⟨z0, _ | a0⟩, rest⟩
        · trivial
        · rcases hp_a0 z0 rest h_p2 with ⟨_, _, _, hbad⟩
          cases hbad
        · trivial
      refine ⟨⟨hLs_p, trivial, rfl, hga'⟩, ?_⟩
      dsimp only [evalCfg, prependOnes]
      rw [hL_eq]
      dsimp only [encBlocks]
      execute
    · -- Rs = (0, ar) :: Rs2
      rcases ar with _ | _ | ar2
      · -- ar = 0
        rcases Rs2 with _ | ⟨⟨_ | zr2, ar2⟩, Rs3⟩
        · -- Rs = [(0, 0)]
          simp only [stepAL, Option.some.injEq] at h
          subst h
          have hga0' : GuardELa0 ((popZeroL Ls).1 + 3) 1 (popZeroL Ls).2 := by
            rcases h_p2 : (popZeroL Ls).2 with _ | ⟨⟨z0, _ | a0⟩, rest⟩
            · trivial
            · rcases hp_a0 z0 rest h_p2 with ⟨_, _, _, hbad⟩
              injection hbad with hhd _
              cases hhd
            · trivial
          refine ⟨⟨hLs_p, trivial, by decide, by omega, by omega, by omega, hga0', trivial⟩, ?_⟩
          dsimp only [evalCfg, prependOnes]
          rw [hL_eq]
          dsimp only [encBlocks, prependZeros, prependOnes]
          execute
        · -- Rs = (0, 0) :: (0, ar2) :: Rs3 -> impossible since ValidRs requires 2 ≤ z2!
          have hz2 : 2 ≤ 0 := hRs.2.1 rfl
          omega
        · -- Rs = (0, 0) :: (zr2 + 1, ar2) :: Rs3
          simp only [stepAL, Option.some.injEq] at h
          subst h
          have hz2 : 2 ≤ zr2 + 1 := hRs.2.1 rfl
          have hzr2_pos : 1 ≤ zr2 := by omega
          rcases validRs_head_tail hRs.2.2 with ⟨har2, hRs3⟩
          have hRs' : ValidRs ((zr2, ar2) :: Rs3) := by
            rcases Rs3 with _ | ⟨⟨z4, a4⟩, rest4⟩
            · exact har2
            · exact ⟨har2, hRs.2.2.2.1, hRs3⟩
          have hgRs' : GuardELRs ((popZeroL Ls).1 + 3) 1 ((zr2, ar2) :: Rs3) := by
            rcases zr2 with _ | _
            · omega
            · trivial
          have hga0' : GuardELa0 ((popZeroL Ls).1 + 3) 1 (popZeroL Ls).2 := by
            rcases h_p2 : (popZeroL Ls).2 with _ | ⟨⟨z0, _ | a0⟩, rest⟩
            · trivial
            · rcases hp_a0 z0 rest h_p2 with ⟨_, _, _, hbad⟩
              injection hbad with hhd _
              cases hhd
            · trivial
          refine ⟨⟨hLs_p, hRs', by decide, by omega, by omega, by omega, hga0', hgRs'⟩, ?_⟩
          dsimp only [evalCfg, prependOnes]
          rw [hL_eq]
          dsimp only [encBlocks, prependZeros, prependOnes]
          execute
      · -- ar = 1 -> stepAL = none
        simp [stepAL] at h
      · -- Rs = (0, ar2 + 2) :: Rs2
        simp only [stepAL, Option.some.injEq] at h
        subst h
        rcases validRs_head_tail hRs with ⟨_, hRs2⟩
        have hga0' : GuardELa0 ((popZeroL Ls).1 + 3) (ar2 + 2) (popZeroL Ls).2 := by
          rcases h_p2 : (popZeroL Ls).2 with _ | ⟨⟨z0, _ | a0⟩, rest⟩
          · trivial
          · rcases hp_a0 z0 rest h_p2 with ⟨rfl, hp1, Rs2', hRs_eq⟩
            injection hRs_eq with hhd _
            injection hhd with _ har_eq
            have har2_0 : ar2 = 0 := by omega
            subst har2_0
            rw [hp1]
            exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
          · trivial
        have hgRs' : GuardELRs ((popZeroL Ls).1 + 3) (ar2 + 2) Rs2 :=
          guardELRs_of_r1_ge2_ne4 ((popZeroL Ls).1 + 3) (ar2 + 2) Rs2 (by omega) (by omega)
        refine ⟨⟨hLs_p, hRs2, by omega, by omega, by omega, by omega, hga0', hgRs'⟩, ?_⟩
        dsimp only [evalCfg, prependOnes]
        rw [hL_eq]
        dsimp only [encBlocks, prependZeros, prependOnes]
        execute
    · -- Rs = (zr + 1, ar) :: Rs2
      simp only [stepAL, Option.some.injEq] at h
      subst h
      rcases validRs_head_tail hRs with ⟨har, hRs2⟩
      have hRs' : ValidRs ((zr, ar) :: Rs2) := by
        rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
        · exact har
        · exact ⟨har, hRs.2.1, hRs2⟩
      have hga' : GuardALa0 ((popZeroL Ls).1 + 2) ((zr, ar) :: Rs2) (popZeroL Ls).2 := by
        rcases h_p2 : (popZeroL Ls).2 with _ | ⟨⟨z0, _ | a0⟩, rest⟩
        · trivial
        · rcases hp_a0 z0 rest h_p2 with ⟨_, _, _, hbad⟩
          injection hbad with hhd _
          cases hhd
        · trivial
      refine ⟨⟨hLs_p, hRs', rfl, hga'⟩, ?_⟩
      dsimp only [evalCfg, prependOnes]
      rw [hL_eq]
      dsimp only [encBlocks, prependZeros, prependOnes]
      execute
  · -- l1 = 1
    rcases Ls with _ | ⟨⟨zl, al⟩, rest⟩
    · simp only [stepAL, Option.some.injEq] at h
      subst h
      refine ⟨⟨rfl, rfl, rfl, hRs⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encBlocks]
      execute
    · have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
      rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
      · simp only [stepAL, Option.some.injEq] at h
        subst h
        refine ⟨⟨hLs', trivial, rfl, guardALa0_of_validLsTail (al + 2) [] rest hLs.2⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks]
        have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
        have hp := step_AL_pump_zeros zl ((1 : Fin 2) >> prependOnes al (encBlocks rest)) default
        rw [← h0, prependZeros_default] at hp
        exact hp
      · simp only [stepAL, Option.some.injEq] at h
        subst h
        rcases validRs_head_tail hRs with ⟨har, hRs2⟩
        have hRs' : ValidRs ((zr + zl + 1, ar) :: Rs2) := by
          rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
          · exact har
          · exact ⟨har, hRs.2.1, hRs2⟩
        refine ⟨⟨hLs', hRs', rfl,
          guardALa0_of_validLsTail (al + 2) ((zr + zl + 1, ar) :: Rs2) rest hLs.2⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks]
        have hp := step_AL_pump_zeros zl ((1 : Fin 2) >> prependOnes al (encBlocks rest))
          (prependZeros zr ((1 : Fin 2) >> prependOnes ar (encBlocks Rs2)))
        have heqR : prependZeros (zl + 2) (prependZeros zr ((1 : Fin 2) >> prependOnes ar (encBlocks Rs2))) =
            prependZeros (zr + zl + 2) ((1 : Fin 2) >> prependOnes ar (encBlocks Rs2)) := by
          rw [prependZeros_add, show zl + 2 + zr = zr + zl + 2 by omega]
        rw [heqR] at hp
        simpa only [prependZeros] using hp
  · -- l1 = 2
    rcases Ls with _ | ⟨⟨_ | _ | zl2, al⟩, rest⟩
    · -- Ls = []
      simp only [stepAL, Option.some.injEq] at h
      subst h
      refine ⟨⟨trivial, validRs_pushR00 Rs hRs, rfl, trivial⟩, ?_⟩
      rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
      · dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
        execute
      · dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
        execute
    · -- Ls = (0, al) :: rest
      have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
      rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
      · simp only [stepAL, Option.some.injEq] at h
        subst h
        refine ⟨⟨hLs', trivial, by decide, by omega, by omega, by omega,
          guardELa0_of_validLsTail (al + 1) 1 rest hLs.2, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
      · simp only [stepAL, Option.some.injEq] at h
        subst h
        rcases validRs_head_tail hRs with ⟨har, hRs2⟩
        have hRs' : ValidRs ((zr + 2, ar) :: Rs2) := by
          rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
          · exact har
          · exact ⟨har, hRs.2.1, hRs2⟩
        refine ⟨⟨hLs', hRs', by decide, by omega, by omega, by omega,
          guardELa0_of_validLsTail (al + 1) 1 rest hLs.2, trivial⟩, ?_⟩
        dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
        execute
    · -- Ls = (1, al) :: rest
      rcases al with _ | _ | al2
      · -- al = 0 -> impossible in mAL with l1 = 2!
        dsimp only [GuardALa0] at hga
        rcases hga with ⟨_, hbad⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> omega
      · -- al = 1: Ls = (1, 1) :: rest!
        rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
        · simp only [stepAL, Option.some.injEq] at h
          subst h
          have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
          refine ⟨⟨hLs', validRs_pushR00 [] trivial, rfl,
            guardALa0_of_validLsTail 2 (pushR00 []) rest hLs.2⟩, ?_⟩
          dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
          execute
        · simp only [stepAL, Option.some.injEq] at h
          subst h
          rcases split11_spec rest with ⟨heq, hps⟩
          have hrem_tail : ValidLsTail (split11 rest).2 := by
            have ht := hLs.2
            rw [heq] at ht
            exact validLsTail_append_right (split11 rest).1 (split11 rest).2 ht
          have hLs' : ValidLs (split11 rest).2 := validLs_of_tail (split11 rest).2 hrem_tail
          have hRs' : ValidRs ((0, 0) :: rep20 (split11 rest).1.length ((zr + 2, ar) :: Rs2)) :=
            validRs_rep20 (split11 rest).1.length zr ar Rs2 hRs
          refine ⟨⟨hLs', hRs', rfl,
            guardALa0_of_validLsTail 2 _ (split11 rest).2 hrem_tail⟩, ?_⟩
          have hsweep := step_AL_11_sweep (split11 rest).1 (split11 rest).2 zr ar Rs2 hps
          rw [← heq] at hsweep
          exact hsweep
      · -- al = al2 + 2
        simp only [stepAL, Option.some.injEq] at h
        subst h
        have hLs' : ValidLs rest := validLs_of_tail rest hLs.2
        refine ⟨⟨hLs', validRs_pushR00 Rs hRs, rfl,
          guardALa0_of_validLsTail (al2 + 3) (pushR00 Rs) rest hLs.2⟩, ?_⟩
        rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
        · dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
          execute
        · dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
          execute
    · -- Ls = (zl2 + 2, al) :: rest
      simp only [stepAL, Option.some.injEq] at h
      subst h
      have hal1 : 1 ≤ al := by rcases hLs.1 with hz | ha; omega; exact ha
      have hLs' : ValidLs ((zl2, al) :: rest) := ⟨Or.inr hal1, hLs.2⟩
      refine ⟨⟨hLs', validRs_pushR00 Rs hRs, rfl,
        guardALa0_of_validLsTail 0 (pushR00 Rs) ((zl2, al) :: rest) ⟨hal1, hLs.2⟩⟩, ?_⟩
      rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
      · dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
        execute
      · dsimp only [evalCfg, pushR00, prependOnes, encBlocks, prependZeros]
        execute
  · -- l1 = l3 + 3
    have hga0_no : ∀ z0 rest, Ls = (z0, 0) :: rest → False := by
      intro z0 rest heq
      rw [heq] at hga
      dsimp only [GuardALa0] at hga
      rcases hga with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> omega
    have hLs_tail : ValidLsTail Ls := validLsTail_of_validLs_a0_false Ls hLs hga0_no
    rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
    · simp only [stepAL, Option.some.injEq] at h
      subst h
      refine ⟨⟨hLs, trivial, by decide, by omega, by omega, by omega,
        guardELa0_of_validLsTail l3 1 Ls hLs_tail, trivial⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encBlocks]
      execute
    · simp only [stepAL, Option.some.injEq] at h
      subst h
      rcases validRs_head_tail hRs with ⟨har, hRs2⟩
      have hRs' : ValidRs ((zr + 2, ar) :: Rs2) := by
        rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
        · exact har
        · exact ⟨har, hRs.2.1, hRs2⟩
      refine ⟨⟨hLs, hRs', by decide, by omega, by omega, by omega,
        guardELa0_of_validLsTail l3 1 Ls hLs_tail, trivial⟩, ?_⟩
      dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
      execute

theorem step_AL_halts (l1 : ℕ) (Ls Rs : List (ℕ × ℕ))
    (hv : ValidSeg (.mAL, l1, Ls, 0, Rs)) (h : stepAL l1 Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mAL, l1, Ls, 0, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  rcases hv with ⟨_, hRs, _, _⟩
  rcases l1 with _ | _ | _ | l3
  · rcases Rs with _ | ⟨⟨_ | zr, ar⟩, Rs2⟩
    · simp [stepAL] at h
    · rcases ar with _ | _ | ar2
      · rcases Rs2 with _ | ⟨⟨_ | zr2, ar2⟩, Rs3⟩ <;> simp [stepAL] at h
      · rcases validRs_head_tail hRs with ⟨har, _⟩
        exact absurd rfl har
      · simp [stepAL] at h
    · simp [stepAL] at h
  · cases Ls with
    | nil => simp [stepAL] at h
    | cons p rest => cases Rs <;> simp [stepAL] at h
  · rcases Ls with _ | ⟨⟨_ | _ | zl2, al⟩, rest⟩
    · simp [stepAL] at h
    · cases Rs <;> simp [stepAL] at h
    · rcases al with _ | _ | al2
      · simp [stepAL] at h
      · cases Rs <;> simp [stepAL] at h
      · simp [stepAL] at h
    · simp [stepAL] at h
  · cases Rs <;> simp [stepAL] at h

theorem step_BL0_sound (Rs : List (ℕ × ℕ)) (s' : SegState)
    (hv : ValidSeg (.mBL0, 0, [], 0, Rs)) (h : stepBL0 Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mBL0, 0, [], 0, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  rcases hv with ⟨_, _, _, hRs⟩
  rcases Rs with _ | ⟨⟨zr, ar⟩, Rs2⟩
  · simp only [stepBL0, Option.some.injEq] at h
    subst h
    refine ⟨⟨rfl, rfl, rfl, trivial⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encBlocks]
    execute
  · simp only [stepBL0, Option.some.injEq] at h
    subst h
    rcases validRs_head_tail hRs with ⟨har, hRs2⟩
    have hRs' : ValidRs ((zr + 1, ar) :: Rs2) := by
      rcases Rs2 with _ | ⟨⟨z3, a3⟩, rest3⟩
      · exact har
      · exact ⟨har, hRs.2.1, hRs2⟩
    refine ⟨⟨rfl, rfl, rfl, hRs'⟩, ?_⟩
    dsimp only [evalCfg, prependOnes, encBlocks, prependZeros]
    execute

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mEL => stepEL s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  | .mAL => stepAL s.2.1 s.2.2.1 s.2.2.2.2
  | .mBL0 => stepBL0 s.2.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, l1, Ls, r1, Rs⟩
  cases m with
  | mEL => exact step_EL_sound l1 Ls r1 Rs s' hv h
  | mAL =>
    have hr0 : r1 = 0 := hv.2.2.1
    subst hr0
    exact step_AL_sound l1 Ls Rs s' hv h
  | mBL0 =>
    rcases hv with ⟨rfl, rfl, rfl, hRs⟩
    exact step_BL0_sound Rs s' ⟨rfl, rfl, rfl, hRs⟩ h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, l1, Ls, r1, Rs⟩
    cases m with
    | mEL =>
      rcases step_EL_halts l1 Ls r1 Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mAL =>
      have hr0 : r1 = 0 := hv.2.2.1
      subst hr0
      rcases step_AL_halts l1 Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩
    | mBL0 =>
      cases Rs <;> simp [stepMacro, stepBL0] at hsm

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
    ⟨[.mEL, .mAL, .mBL0], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH
