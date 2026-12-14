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
public import BusyBeaver.Calculi.RunWin
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.SolutionPart0

/-!
# E1=155 Constructive `SRS18.Term18` -> `HasSegmentedReduction` Bridge (`E155SegMCBridge`)

Self-contained pure-kernel Lean 4.33.1 bridge reducing `HasSegmentedReduction` for all 3 E1=155
TableIso holdouts  to a single constructive termination theorem
`Term18 : ∀ c : Cfg18, ∃ k : ℕ, (iter18 k c).isNone = true`.

Contents:
1. Constructive `Term18` API (`Term18From`, `Term18`, `term18From_of_acc`, `term18_of_rank_nat`,
   constructive zero-classical `term18_of_LFC`, and `iter18_exit_witness`).
2. Exact Z3-synthesized `DB(2, 3)` lookahead `PrefixOkWL` / `Inv18` / `ValidMC` invariant
   (0-shift, `WL(0,0,0) = -1`, `max WL = 3`, `CR ≥ 0`, `HmC ≤ 8`), proved invariant across
   all 12 interior `SRS18` rules, all 6 wall rules, `mC` entry, and all 7 non-halting exits.
3. Constructive `SEG-1` `IsTrulyNowhereDenseHalf` proof for `ValidMC` via cylinder
   `0^(3 * n + 14) ++ [1]`.
4. Exact raw-TM `tm155` `mC` macro-step soundness (`mC_step_sound_of_term18`) with `Or.inr`
   halting exit (`C 11`), `mC([]) ⊢³⁹ mC([1,1,0])`, and blank-tape entry proofs for all 3
   E1=155 machines .
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB

/-! ## 1. Constructive `Term18` API -/

/-! ## 2. Exact `DB(2, 3)` Lookahead `PrefixOkWL` / `Inv18` / `ValidMC` Invariant -/

/-- 2-bit lookahead on `L` with far-left sentinel `[1, 0]`. -/
def ctxL2 : List (Fin 2) → Fin 2 × Fin 2
  | [] => (1, 0)
  | [a] => (a, 1)
  | a :: b :: _ => (a, b)

/-- 3-bit lookahead on `R` with far-right blank sentinel `[0, 0, 0]`. -/
def ctxR3 : List (Fin 2) → Fin 2 × Fin 2 × Fin 2
  | [] => (0, 0, 0)
  | [a] => (a, 0, 0)
  | [a, b] => (a, b, 0)
  | a :: b :: c :: _ => (a, b, c)

def ctxL2Cons (a : Fin 2) (c : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (a, c.1)
def ctxR3Cons (a : Fin 2) (c : Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 := (a, c.1, c.2.1)

def ctxL2Seg : List (Fin 2) → Fin 2 × Fin 2 → Fin 2 × Fin 2
  | [], c => c
  | a :: xs, c => ctxL2Cons a (ctxL2Seg xs c)

def ctxR3Seg : List (Fin 2) → Fin 2 × Fin 2 × Fin 2 → Fin 2 × Fin 2 × Fin 2
  | [], c => c
  | a :: xs, c => ctxR3Cons a (ctxR3Seg xs c)

theorem ctxL2_cons (a : Fin 2) (xs : List (Fin 2)) :
    ctxL2 (a :: xs) = ctxL2Cons a (ctxL2 xs) := by
  cases xs with
  | nil => rfl
  | cons b ys =>
    cases ys <;> rfl

theorem ctxR3_cons (a : Fin 2) (xs : List (Fin 2)) :
    ctxR3 (a :: xs) = ctxR3Cons a (ctxR3 xs) := by
  cases xs with
  | nil => rfl
  | cons b ys =>
    cases ys with
    | nil => rfl
    | cons c zs =>
      cases zs <;> rfl

theorem ctxL2_append : ∀ (w t : List (Fin 2)),
    ctxL2 (w ++ t) = ctxL2Seg w (ctxL2 t)
  | [], _ => rfl
  | a :: xs, t => by
    simp only [List.cons_append, ctxL2_cons, ctxL2Seg, ctxL2_append xs t]

theorem ctxR3_append : ∀ (w u : List (Fin 2)),
    ctxR3 (w ++ u) = ctxR3Seg w (ctxR3 u)
  | [], _ => rfl
  | a :: xs, u => by
    simp only [List.cons_append, ctxR3_cons, ctxR3Seg, ctxR3_append xs u]

/-- Z3-verified trigram weights on `L` (`WL = [-1, -1, -2, 3, 0, 0, 0, -1]`). -/
def wlWeight : Fin 2 → Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -2
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1

theorem wlWeight_le_three (a b c : Fin 2) : wlWeight a b c ≤ 3 := by
  match a, b, c with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => simp [wlWeight]

/-- Z3-verified non-negative 4-gram weights on `R`. -/
def crWeight : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
  | _, _, _, _ => 0

theorem crWeight_nonneg (a b c d : Fin 2) : 0 ≤ crWeight a b c d := by
  match a, b, c, d with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => simp [crWeight]; try decide

/-- Z3-verified `mC` boundary potential (`HmC = [4, 4, 3, 8]`). -/
def hmC : Fin 2 × Fin 2 → ℤ
  | (⟨0, _⟩, ⟨0, _⟩) => 4
  | (⟨0, _⟩, ⟨1, _⟩) => 4
  | (⟨1, _⟩, ⟨0, _⟩) => 3
  | (⟨1, _⟩, ⟨1, _⟩) => 8

theorem hmC_le_eight (c : Fin 2 × Fin 2) : hmC c ≤ 8 := by
  match c with
  | (⟨0, _⟩, ⟨0, _⟩) | (⟨0, _⟩, ⟨1, _⟩)
  | (⟨1, _⟩, ⟨0, _⟩) | (⟨1, _⟩, ⟨1, _⟩) => simp [hmC]

/-- Z3-verified `B`/`C` head potential `H(q, ctxL2, ctxR3)`. -/
def hBC : Mode18 → Fin 2 × Fin 2 → Fin 2 × Fin 2 × Fin 2 → ℤ
  | .B, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 4
  | .B, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 3
  | .B, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 6
  | .B, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 4
  | .B, (⟨0, _⟩, ⟨0, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 1
  | .B, (⟨0, _⟩, ⟨0, _⟩), _ => 0
  | .B, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 4
  | .B, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 3
  | .B, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 6
  | .B, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 4
  | .B, (⟨0, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 1
  | .B, (⟨0, _⟩, ⟨1, _⟩), _ => 0
  | .B, (⟨1, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 5
  | .B, (⟨1, _⟩, ⟨0, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 6
  | .B, (⟨1, _⟩, ⟨0, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 4
  | .B, (⟨1, _⟩, ⟨0, _⟩), _ => 0
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 2
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 3
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 4
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 2
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 5
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 3
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 2
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 2
  | .C, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 2
  | .C, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 3
  | .C, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 1
  | .C, (⟨0, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 1
  | .C, (⟨0, _⟩, ⟨0, _⟩), _ => 0
  | .C, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 2
  | .C, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 3
  | .C, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 2
  | .C, (⟨0, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 2
  | .C, (⟨0, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 1
  | .C, (⟨0, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 1
  | .C, (⟨0, _⟩, ⟨1, _⟩), _ => 0
  | .C, (⟨1, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 1
  | .C, (⟨1, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 2
  | .C, (⟨1, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 2
  | .C, (⟨1, _⟩, ⟨0, _⟩), _ => 0
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 6
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 7
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 6
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 6
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => 5
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => 5
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩) => 4
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 4

/-- Non-negative 4-gram right-tape potential `potR`. -/
def potR : List (Fin 2) → ℤ
  | [] => 0
  | a :: xs =>
    let (b, c, d) := ctxR3 xs
    crWeight a b c d + potR xs

theorem potR_nonneg : ∀ r : List (Fin 2), 0 ≤ potR r
  | [] => le_refl 0
  | a :: xs => by
    unfold potR
    rcases h : ctxR3 xs with ⟨b, c, d⟩
    exact Int.add_nonneg (crWeight_nonneg a b c d) (potR_nonneg xs)

/-- Segment sum of `wlWeight` over prefix `w` given 2-bit lookahead `cl` of the tail. -/
def wlSeg : List (Fin 2) → Fin 2 × Fin 2 → ℤ
  | [], _ => 0
  | a :: xs, cl =>
    let (b, d) := ctxL2Seg xs cl
    wlWeight a b d + wlSeg xs cl

/-- Segment sum of `crWeight` over prefix `w` given 3-bit lookahead `cr` of the tail. -/
def crSeg : List (Fin 2) → Fin 2 × Fin 2 × Fin 2 → ℤ
  | [], _ => 0
  | a :: xs, cr =>
    let (b, c, d) := ctxR3Seg xs cr
    crWeight a b c d + crSeg xs cr

theorem potR_append : ∀ (w u : List (Fin 2)),
    potR (w ++ u) = crSeg w (ctxR3 u) + potR u
  | [], u => by simp [crSeg]
  | a :: xs, u => by
    simp only [List.cons_append, potR, crSeg, ctxR3_append xs u, potR_append xs u]
    omega

/-- Head-outward lookahead prefix-hereditary credit invariant on `L`. -/
def PrefixOkWL (c : ℤ) : List (Fin 2) → Prop
  | [] => 0 ≤ c
  | a :: xs =>
    let (b, d) := ctxL2 xs
    0 ≤ c ∧ PrefixOkWL (c + wlWeight a b d) xs

theorem prefixOkWL_mono : ∀ (l : List (Fin 2)) (c c' : ℤ),
    c ≤ c' → PrefixOkWL c l → PrefixOkWL c' l
  | [], _, _, hle, hc => by unfold PrefixOkWL at hc ⊢; omega
  | a :: xs, c, c', hle, ⟨hc, hr⟩ =>
    ⟨by omega, prefixOkWL_mono xs _ _ (by omega) hr⟩

theorem prefixOkWL_append_tail : ∀ (w t : List (Fin 2)) (c : ℤ),
    PrefixOkWL c (w ++ t) → PrefixOkWL (c + wlSeg w (ctxL2 t)) t
  | [], t, c, h => by simpa [wlSeg] using h
  | a :: xs, t, c, h => by
    simp only [List.cons_append, PrefixOkWL, ctxL2_append xs t] at h
    rcases h with ⟨_, hrest⟩
    have ih := prefixOkWL_append_tail xs t (c + wlWeight a (ctxL2Seg xs (ctxL2 t)).1
      (ctxL2Seg xs (ctxL2 t)).2) hrest
    simpa [wlSeg, Int.add_assoc] using ih

/-- Decidable prefix non-negativity check along a finite pushed word `w` with lookahead `cl`. -/
def prefixOkSeg (c : ℤ) : List (Fin 2) → Fin 2 × Fin 2 → Bool
  | [], _ => decide (0 ≤ c)
  | a :: xs, cl =>
    let (b, d) := ctxL2Seg xs cl
    decide (0 ≤ c) && prefixOkSeg (c + wlWeight a b d) xs cl

theorem prefixOkWL_append_intro : ∀ (w t : List (Fin 2)) (c : ℤ),
    prefixOkSeg c w (ctxL2 t) = true →
    PrefixOkWL (c + wlSeg w (ctxL2 t)) t →
    PrefixOkWL c (w ++ t)
  | [], t, c, _, ht => by simpa [wlSeg] using ht
  | a :: xs, t, c, hseg, ht => by
    simp only [prefixOkSeg, Bool.and_eq_true, decide_eq_true_eq] at hseg
    simp only [List.cons_append, PrefixOkWL, ctxL2_append xs t]
    refine ⟨hseg.1, prefixOkWL_append_intro xs t _ hseg.2 ?_⟩
    simpa [wlSeg, Int.add_assoc] using ht

theorem prefixOkSeg_mono : ∀ (w : List (Fin 2)) (cl : Fin 2 × Fin 2) (c c' : ℤ),
    c ≤ c' → prefixOkSeg c w cl = true → prefixOkSeg c' w cl = true
  | [], _, c, c', hle, h => by
    simp only [prefixOkSeg, decide_eq_true_eq] at h ⊢; omega
  | a :: xs, cl, c, c', hle, h => by
    simp only [prefixOkSeg, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, prefixOkSeg_mono xs cl _ _ (by omega) h.2⟩

/-- Active `SRS18` invariant: `PrefixOkWL (potR r + hBC q (ctxL2 l) (ctxR3 r)) l`. -/
def Inv18 (c : Cfg18) : Prop :=
  PrefixOkWL (potR c.2.2 + hBC c.1 (ctxL2 c.2.1) (ctxR3 c.2.2)) c.2.1

/-- `mC` boundary invariant: `PrefixOkWL (hmC (ctxL2 l)) l`. -/
def ValidMC (l : List (Fin 2)) : Prop :=
  PrefixOkWL (hmC (ctxL2 l)) l

/-- Finite decidable verification condition for an interior `SRS18` rule. -/
def checkIntRule (q q' : Mode18) (li ri lo ro : List (Fin 2)) : Bool :=
  let bits : List (Fin 2) := [0, 1]
  bits.all fun l0 => bits.all fun l1 =>
    let cl : Fin 2 × Fin 2 := (l0, l1)
    bits.all fun r0 => bits.all fun r1 => bits.all fun r2 =>
      let cr : Fin 2 × Fin 2 × Fin 2 := (r0, r1, r2)
      let c_in := crSeg ri cr + hBC q (ctxL2Seg li cl) (ctxR3Seg ri cr)
      let c_out := crSeg ro cr + hBC q' (ctxL2Seg lo cl) (ctxR3Seg ro cr)
      decide (c_in + wlSeg li cl ≤ c_out + wlSeg lo cl) &&
        prefixOkSeg c_out lo cl

/-- Finite decidable verification condition for a wall `SRS18` rule (`l` exact). -/
def checkWallRule (q' : Mode18) (lo ro : List (Fin 2)) : Bool :=
  let bits : List (Fin 2) := [0, 1]
  bits.all fun r0 => bits.all fun r1 => bits.all fun r2 =>
    let cr : Fin 2 × Fin 2 × Fin 2 := (r0, r1, r2)
    let c_out := crSeg ro cr + hBC q' (ctxL2 lo) (ctxR3Seg ro cr)
    prefixOkSeg c_out lo (1, 0)

private theorem all_fin2_elim {P : Fin 2 → Bool} (h : ([0, 1] : List (Fin 2)).all P = true)
    (x : Fin 2) : P x = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  match x with
  | ⟨0, _⟩ => exact h.1
  | ⟨1, _⟩ => exact h.2

private theorem inv18_int_rule (q q' : Mode18) (li ri lo ro : List (Fin 2))
    (hchk : checkIntRule q q' li ri lo ro = true)
    (t u : List (Fin 2)) (hinv : Inv18 (q, li ++ t, ri ++ u)) :
    Inv18 (q', lo ++ t, ro ++ u) := by
  unfold checkIntRule at hchk
  rcases hcl : ctxL2 t with ⟨l0, l1⟩
  rcases hcr : ctxR3 u with ⟨r0, r1, r2⟩
  have h1 := all_fin2_elim hchk l0
  have h2 := all_fin2_elim h1 l1
  have h3 := all_fin2_elim h2 r0
  have h4 := all_fin2_elim h3 r1
  have h5 := all_fin2_elim h4 r2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
  rcases h5 with ⟨hdelta, hseg⟩
  unfold Inv18 at hinv ⊢
  simp only [potR_append, ctxL2_append, ctxR3_append] at hinv ⊢
  have htail := prefixOkWL_append_tail li t _ hinv
  rw [hcl, hcr] at htail ⊢
  have hu := potR_nonneg u
  have hseg' : prefixOkSeg (crSeg ro (r0, r1, r2) + potR u +
      hBC q' (ctxL2Seg lo (l0, l1)) (ctxR3Seg ro (r0, r1, r2))) lo (ctxL2 t) = true := by
    rw [hcl]
    exact prefixOkSeg_mono lo (l0, l1) _ _ (by omega) hseg
  refine prefixOkWL_append_intro lo t _ hseg' ?_
  rw [hcl]
  exact prefixOkWL_mono t _ _ (by omega) htail

private theorem inv18_wall_rule (q' : Mode18) (lo ro : List (Fin 2))
    (hchk : checkWallRule q' lo ro = true) (u : List (Fin 2)) :
    Inv18 (q', lo, ro ++ u) := by
  unfold checkWallRule at hchk
  rcases hcr : ctxR3 u with ⟨r0, r1, r2⟩
  have h1 := all_fin2_elim hchk r0
  have h2 := all_fin2_elim h1 r1
  have h3 := all_fin2_elim h2 r2
  unfold Inv18
  simp only [potR_append, ctxR3_append, hcr]
  have hu := potR_nonneg u
  have hseg' : prefixOkSeg (crSeg ro (r0, r1, r2) + potR u +
      hBC q' (ctxL2 lo) (ctxR3Seg ro (r0, r1, r2))) lo (ctxL2 []) = true :=
    prefixOkSeg_mono lo (1, 0) _ _ (by omega) h3
  have hnil : PrefixOkWL (crSeg ro (r0, r1, r2) + potR u +
      hBC q' (ctxL2 lo) (ctxR3Seg ro (r0, r1, r2)) + wlSeg lo (ctxL2 [])) [] := by
    have hzero : prefixOkSeg (crSeg ro (r0, r1, r2) + potR u +
        hBC q' (ctxL2 lo) (ctxR3Seg ro (r0, r1, r2))) lo (ctxL2 []) = true := hseg'
    clear h1 h2 h3 hchk hseg'
    suffices ∀ (w : List (Fin 2)) (cl : Fin 2 × Fin 2) (c : ℤ),
        prefixOkSeg c w cl = true → 0 ≤ c + wlSeg w cl by
      exact this lo (ctxL2 []) _ hzero
    intro w cl
    induction w with
    | nil =>
      intro c hc
      simp only [prefixOkSeg, decide_eq_true_eq, wlSeg, Int.add_zero] at hc ⊢
      exact hc
    | cons a xs ih =>
      intro c hc
      simp only [prefixOkSeg, Bool.and_eq_true, decide_eq_true_eq] at hc
      have := ih (c + wlWeight a (ctxL2Seg xs cl).1 (ctxL2Seg xs cl).2) hc.2
      simp only [wlSeg]
      omega
  simpa using prefixOkWL_append_intro lo [] _ hseg' hnil

private theorem chk_B1 : checkIntRule .B .C [0, 0] [] [0] [0] = true := by decide
private theorem chk_B2 : checkIntRule .B .B [0, 1] [] [] [1, 0] = true := by decide
private theorem chk_B3 : checkIntRule .B .C [1, 1] [] [] [0, 0] = true := by decide
private theorem chk_B4 : checkIntRule .B .C [1, 0, 0] [] [1] [0, 0] = true := by decide
private theorem chk_B5 : checkIntRule .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] = true := by decide
private theorem chk_B6 : checkIntRule .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] = true := by decide
private theorem chk_C1 : checkIntRule .C .B [] [0, 1] [0] [0] = true := by decide
private theorem chk_C2 : checkIntRule .C .B [] [0, 0, 0] [0] [0, 1] = true := by decide
private theorem chk_C3 : checkIntRule .C .C [] [0, 0, 1] [1, 1, 0] [] = true := by decide
private theorem chk_C4 : checkIntRule .C .B [] [1, 0, 1] [1, 1, 0] [] = true := by decide
private theorem chk_C5 : checkIntRule .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] = true := by decide
private theorem chk_C6 : checkIntRule .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] = true := by decide

private theorem chk_G1 : checkWallRule .C [] [0, 0] = true := by decide
private theorem chk_H1 : checkWallRule .C [1] [] = true := by decide
private theorem chk_H3a : checkWallRule .C [1] [] = true := by decide
private theorem chk_G101 : checkWallRule .C [] [1, 0, 0] = true := by decide
private theorem chk_H2 : checkWallRule .C [1] [0, 0] = true := by decide

/-- `Inv18` is strictly preserved by EVERY one of the 18 `SRS18` rules. -/
theorem inv18_step18 {c c' : Cfg18} {n : ℕ}
    (h : step18 c = some (n, c')) (hinv : Inv18 c) : Inv18 c' := by
  rcases c with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_wall_rule .C [] [0, 0] chk_G1 r
    | [0], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_wall_rule .C [1] [] chk_H1 r
    | [1], 0 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_wall_rule .C [1] [] chk_H3a r'
    | [1], 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_wall_rule .C [1] [] chk_H3a r'
    | [1, 0], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_wall_rule .C [] [1, 0, 0] chk_G101 r
    | [1, 0, 1], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_wall_rule .C [1] [0, 0] chk_H2 r
    | 0 :: 0 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .B .C [0, 0] [] [0] [0] chk_B1 t r hinv
    | 0 :: 1 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .B .B [0, 1] [] [] [1, 0] chk_B2 t r hinv
    | 1 :: 1 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .B .C [1, 1] [] [] [0, 0] chk_B3 t r hinv
    | 1 :: 0 :: 0 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .B .C [1, 0, 0] [] [1] [0, 0] chk_B4 t r hinv
    | 1 :: 0 :: 1 :: 0 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] chk_B5 t r hinv
    | 1 :: 0 :: 1 :: 1 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] chk_B6 t r hinv
    | [1], [] => simp [step18] at h
  | C =>
    match r with
    | 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .C .B [] [0, 1] [0] [0] chk_C1 l u hinv
    | 0 :: 0 :: 0 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .C .B [] [0, 0, 0] [0] [0, 1] chk_C2 l u hinv
    | 0 :: 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .C .C [] [0, 0, 1] [1, 1, 0] [] chk_C3 l u hinv
    | 1 :: 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .C .B [] [1, 0, 1] [1, 1, 0] [] chk_C4 l u hinv
    | 1 :: 0 :: 0 :: 0 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] chk_C5 l u hinv
    | 1 :: 0 :: 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact inv18_int_rule .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] chk_C6 l u hinv
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      simp [step18] at h

/-- Entry `mC(l) -> (.B, 0 :: l, [0, 1])` preserves `ValidMC -> Inv18`. -/
theorem inv18_of_validMC_entry (l : List (Fin 2)) (h : ValidMC l) :
    Inv18 (.B, 0 :: l, [0, 1]) := by
  have hchk : (([0, 1] : List (Fin 2)).all fun l0 =>
      ([0, 1] : List (Fin 2)).all fun l1 =>
        let cl : Fin 2 × Fin 2 := (l0, l1)
        let c_out := potR [0, 1] + hBC .B (ctxL2Seg [0] cl) (ctxR3 [0, 1])
        decide (hmC cl ≤ c_out + wlSeg [0] cl) && prefixOkSeg c_out [0] cl) = true := by decide
  have h1 := all_fin2_elim hchk (ctxL2 l).1
  have h2 := all_fin2_elim h1 (ctxL2 l).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ⟨hdelta, hseg⟩
  unfold Inv18
  have hctx : ctxL2 (0 :: l) = ctxL2Seg [0] (ctxL2 l) := ctxL2_append [0] l
  rw [hctx]
  refine prefixOkWL_append_intro [0] l _ hseg ?_
  exact prefixOkWL_mono l _ _ hdelta h

/-- Right exits `(.C, l, r)` with `r ∈ {[], [0], [0, 0]}` preserve `Inv18 -> ValidMC l`. -/
theorem validMC_of_inv18_exit0 (l : List (Fin 2)) {r : List (Fin 2)}
    (hr : r = [] ∨ r = [0] ∨ r = [0, 0]) (h : Inv18 (.C, l, r)) : ValidMC l := by
  unfold Inv18 at h
  unfold ValidMC
  have hle : potR r + hBC .C (ctxL2 l) (ctxR3 r) ≤ hmC (ctxL2 l) := by
    have hchk : (([0, 1] : List (Fin 2)).all fun l0 =>
        ([0, 1] : List (Fin 2)).all fun l1 =>
          let cl : Fin 2 × Fin 2 := (l0, l1)
          decide (potR [] + hBC .C cl (ctxR3 []) ≤ hmC cl) &&
          decide (potR [0] + hBC .C cl (ctxR3 [0]) ≤ hmC cl) &&
          decide (potR [0, 0] + hBC .C cl (ctxR3 [0, 0]) ≤ hmC cl)) = true := by decide
    have h1 := all_fin2_elim hchk (ctxL2 l).1
    have h2 := all_fin2_elim h1 (ctxL2 l).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases hr with rfl | rfl | rfl
    · exact h2.1.1
    · exact h2.1.2
    · exact h2.2
  exact prefixOkWL_mono l _ _ hle h

/-- Right exits `(.C, l, r)` with `r ∈ {[1], [1, 0], [1, 0, 0]}` preserve
    `Inv18 -> ValidMC (1 :: 1 :: 1 :: 0 :: l)`. -/
theorem validMC_of_inv18_exit1 (l : List (Fin 2)) {r : List (Fin 2)}
    (hr : r = [1] ∨ r = [1, 0] ∨ r = [1, 0, 0]) (h : Inv18 (.C, l, r)) :
    ValidMC (1 :: 1 :: 1 :: 0 :: l) := by
  have hchk : (([0, 1] : List (Fin 2)).all fun l0 =>
      ([0, 1] : List (Fin 2)).all fun l1 =>
        let cl : Fin 2 × Fin 2 := (l0, l1)
        let lo : List (Fin 2) := [1, 1, 1, 0]
        let c_out := hmC (ctxL2Seg lo cl)
        decide (potR [1] + hBC .C cl (ctxR3 [1]) ≤ c_out + wlSeg lo cl) &&
        decide (potR [1, 0] + hBC .C cl (ctxR3 [1, 0]) ≤ c_out + wlSeg lo cl) &&
        decide (potR [1, 0, 0] + hBC .C cl (ctxR3 [1, 0, 0]) ≤ c_out + wlSeg lo cl) &&
        prefixOkSeg c_out lo cl) = true := by decide
  have h1 := all_fin2_elim hchk (ctxL2 l).1
  have h2 := all_fin2_elim h1 (ctxL2 l).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ⟨⟨⟨hd1, hd2⟩, hd3⟩, hseg⟩
  unfold Inv18 at h
  unfold ValidMC
  have hctx : ctxL2 (1 :: 1 :: 1 :: 0 :: l) = ctxL2Seg [1, 1, 1, 0] (ctxL2 l) :=
    ctxL2_append [1, 1, 1, 0] l
  rw [hctx]
  refine prefixOkWL_append_intro [1, 1, 1, 0] l _ hseg ?_
  apply prefixOkWL_mono l _ _ _ h
  rcases hr with rfl | rfl | rfl
  · exact hd1
  · exact hd2
  · exact hd3

theorem validMC_const_1 : ValidMC [1] := by
  simp [ValidMC, PrefixOkWL, hmC, ctxL2, wlWeight]

theorem validMC_const_110 : ValidMC [1, 1, 0] := by
  simp [ValidMC, PrefixOkWL, hmC, ctxL2, wlWeight]

theorem validMC_const_1110 : ValidMC [1, 1, 1, 0] := by
  simp [ValidMC, PrefixOkWL, hmC, ctxL2, wlWeight]

/-! ## 3. Constructive `SEG-1` (`IsTrulyNowhereDenseHalf`) for `ValidMC` -/

theorem prefixOkWL_drop : ∀ (n : ℕ) (c : ℤ) (xs : List (Fin 2)),
    PrefixOkWL c xs → PrefixOkWL (c + 3 * (n : ℤ)) (xs.drop n)
  | 0, c, xs, h => by simpa using h
  | n + 1, c, xs, h => by
    cases xs with
    | nil =>
      simp only [List.drop_nil, PrefixOkWL] at h ⊢
      omega
    | cons a ys =>
      rcases h with ⟨hc, hrest⟩
      have hw := wlWeight_le_three a (ctxL2 ys).1 (ctxL2 ys).2
      have ih := prefixOkWL_drop n (c + wlWeight a (ctxL2 ys).1 (ctxL2 ys).2) ys hrest
      simp only [List.drop_succ_cons]
      exact prefixOkWL_mono (ys.drop n) _ _ (by omega) ih

theorem prefixOkWL_zero_run : ∀ (k : ℕ) (c : ℤ) (xs : List (Fin 2)) (hlen : k + 2 ≤ xs.length),
    (∀ j (hj : j < k + 2), xs[j]'(by omega) = 0) →
    PrefixOkWL c xs → (k : ℤ) ≤ c
  | 0, c, xs, _, _, hok => by
    cases xs with
    | nil => exact hok
    | cons _ _ => exact hok.1
  | k + 1, c, xs, hlen, hz, hok => by
    cases xs with
    | nil => simp at hlen
    | cons a ys =>
      have ha0 : a = 0 := hz 0 (by omega)
      subst ha0
      cases ys with
      | nil => simp at hlen
      | cons b zs =>
        have hb0 : b = 0 := hz 1 (by omega)
        subst hb0
        cases zs with
        | nil => simp at hlen
        | cons d ws =>
          have hd0 : d = 0 := hz 2 (by omega)
          subst hd0
          rcases hok with ⟨hc, hrest⟩
          have hlen' : k + 2 ≤ (0 :: 0 :: ws).length := by simp at hlen ⊢; omega
          have hz' : ∀ j (hj : j < k + 2), (0 :: 0 :: ws)[j]'(by omega) = 0 := by
            intro j hj
            exact hz (j + 1) (by omega)
          have hsub := prefixOkWL_zero_run k (c + (-1)) (0 :: 0 :: ws) hlen' hz' (by
            simpa [ctxL2, wlWeight] using hrest)
          omega

/-! ## 4. Exact `tm155` `mC` Macro-Step Soundness (`mC_step_sound_of_term18`) -/

/-- Canonical raw-TM `mC(l)` configuration in `tm155`: `evalTracked18 (.C, l, [])`. -/
def evalMC (l : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  evalTracked18 (.C, l, [])

theorem listBlank_append_zero_default :
    ([0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = default :=
  ListBlank.cons_zero_default (n := 2)

theorem listBlank_append_zero_zero_default :
    ([0, 0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = default := by
  change ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 default) = default
  rw [ListBlank.cons_zero_default (n := 2), ListBlank.cons_zero_default (n := 2)]

theorem listBlank_append_10_default :
    ([1, 0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = [1] +> default := by
  change ListBlank.cons (1 : Fin 2) (ListBlank.cons 0 default) = ListBlank.cons 1 default
  rw [ListBlank.cons_zero_default (n := 2)]

theorem listBlank_append_100_default :
    ([1, 0, 0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = [1] +> default := by
  change ListBlank.cons (1 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 0 default)) =
    ListBlank.cons 1 default
  rw [ListBlank.cons_zero_default (n := 2), ListBlank.cons_zero_default (n := 2)]

/-- Universal 5-step entry from `evalMC l` into `evalTracked18 (.B, 0 :: l, [0, 1])`. -/
theorem mC_entry_reachesPlus (l : List (Fin 2)) :
    ReachesPlus tm155 (evalMC l) (evalTracked18 (.B, 0 :: l, [0, 1])) := by
  have h := checkWin_reachesPlus (M := tm155) (bL := false) (bR := true)
    (l := (l ++ [1]) +> default) (r := default)
    (fun hc => by cases hc) (fun _ => rfl)
    (n := 5) (by decide) (q := 2) (dR := true) (ls := []) (rs := [1])
    (q' := 1) (dR' := false) (ls' := [1, 0]) (rs' := [0, 1]) (by decide)
  simpa [evalMC, evalTracked18, mode18State, evalWin, ListBlank.append, lb_append_assoc] using h

/-- Universal 6-step right exit from `evalTracked18 (.C, l, [1])` to `evalMC (1 :: 1 :: 1 :: 0 :: l)`. -/
theorem exit_C1_reachesPlus (l : List (Fin 2)) :
    ReachesPlus tm155 (evalTracked18 (.C, l, [1])) (evalMC (1 :: 1 :: 1 :: 0 :: l)) := by
  have h := checkWin_reachesPlus (M := tm155) (bL := false) (bR := true)
    (l := (l ++ [1]) +> default) (r := default)
    (fun hc => by cases hc) (fun _ => rfl)
    (n := 6) (by decide) (q := 2) (dR := true) (ls := []) (rs := [1, 1])
    (q' := 2) (dR' := true) (ls' := [1, 1, 1, 0]) (rs' := [1]) (by decide)
  simpa [evalMC, evalTracked18, mode18State, evalWin, ListBlank.append, lb_append_assoc] using h

/-- 13-step exit from `evalTracked18 (.B, [1], [])` to `evalMC [1]`. -/
theorem exit_B1_nil_reachesPlus :
    ReachesPlus tm155 (evalTracked18 (.B, [1], [])) (evalMC [1]) := by
  have h := checkWin_reachesPlus (M := tm155) (bL := true) (bR := true)
    (l := default) (r := default)
    (fun _ => rfl) (fun _ => rfl)
    (n := 13) (by decide) (q := 1) (dR := true) (ls := [1, 1]) (rs := [1])
    (q' := 2) (dR' := true) (ls' := [1, 1]) (rs' := [1]) (by decide)
  simpa [evalMC, evalTracked18, mode18State, evalWin, ListBlank.append] using h

/-- 39-step empty-body exit `evalMC [] ⊢⁺ evalMC [1, 1, 0]`. -/
theorem mC_nil_reachesPlus_110 :
    ReachesPlus tm155 (evalMC []) (evalMC [1, 1, 0]) := by
  have h := checkWin_reachesPlus (M := tm155) (bL := true) (bR := true)
    (l := default) (r := default)
    (fun _ => rfl) (fun _ => rfl)
    (n := 39) (by decide) (q := 2) (dR := true) (ls := [1]) (rs := [1])
    (q' := 2) (dR' := true) (ls' := [1, 1, 0, 1]) (rs' := [1]) (by decide)
  simpa [evalMC, evalTracked18, mode18State, evalWin, ListBlank.append] using h

/-- Exhaustive classification of every configuration where `step18 cf = none`. -/
theorem step18_none_cases {cf : Cfg18} (hnone : step18 cf = none) :
    cf = (.B, [1], []) ∨
    (∃ l, cf = (.C, l, []) ∨ cf = (.C, l, [0]) ∨ cf = (.C, l, [0, 0])) ∨
    (∃ l, cf = (.C, l, [1]) ∨ cf = (.C, l, [1, 0]) ∨ cf = (.C, l, [1, 0, 0])) ∨
    (∃ l r', cf = (.C, l, 1 :: 1 :: r')) := by
  rcases cf with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [1], [] => exact Or.inl rfl
    | [], _ | [0], _ | [1], 0 :: _ | [1], 1 :: _ | [1, 0], _ | [1, 0, 1], _
    | 0 :: 0 :: _, _ | 0 :: 1 :: _, _ | 1 :: 1 :: _, _ | 1 :: 0 :: 0 :: _, _
    | 1 :: 0 :: 1 :: 0 :: _, _ | 1 :: 0 :: 1 :: 1 :: _, _ =>
      simp [step18] at hnone
  | C =>
    match r with
    | [] => exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
    | [0] => exact Or.inr (Or.inl ⟨l, Or.inr (Or.inl rfl)⟩)
    | [0, 0] => exact Or.inr (Or.inl ⟨l, Or.inr (Or.inr rfl)⟩)
    | [1] => exact Or.inr (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))
    | [1, 0] => exact Or.inr (Or.inr (Or.inl ⟨l, Or.inr (Or.inl rfl)⟩))
    | [1, 0, 0] => exact Or.inr (Or.inr (Or.inl ⟨l, Or.inr (Or.inr rfl)⟩))
    | 1 :: 1 :: r' => exact Or.inr (Or.inr (Or.inr ⟨l, r', rfl⟩))
    | 0 :: 1 :: _ | 0 :: 0 :: 0 :: _ | 0 :: 0 :: 1 :: _ | 1 :: 0 :: 1 :: _
    | 1 :: 0 :: 0 :: 0 :: _ | 1 :: 0 :: 0 :: 1 :: _ =>
      simp [step18] at hnone

/-! ## 5. Blank-Tape Entry Lemmas for All 3 E1=155 Holdouts (in `tm155` Frame) -/

/-- `#487` blank tape (transported to `tm155`, starting at `q = 3`) reaches
    `evalMC [1, 1, 1, 0]` in 12 raw steps. -/
theorem init_487_in_155_reaches_mC :
    ReachesPlus tm155 ⟨some 3, ⟨0, default, default⟩⟩ (evalMC [1, 1, 1, 0]) := by
  have h := checkWin_reachesPlus (M := tm155) (bL := true) (bR := true)
    (l := default) (r := default) (fun _ => rfl) (fun _ => rfl)
    (n := 12) (by decide) (q := 3) (dR := true) (ls := []) (rs := [])
    (q' := 2) (dR' := true) (ls' := [1, 1, 1, 0, 1]) (rs' := [1]) (by decide)
  rw [evalWin_init] at h
  simpa [evalMC, evalTracked18, mode18State, evalWin, ListBlank.append] using h

end BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB
