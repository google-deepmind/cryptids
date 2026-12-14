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
# E1=155 Right-Tape `DB(2, 5)` `PrefixOkWR` Invariant (`E155PrefixOkWR`)

Pure-kernel Lean 4.33.1 (`-DautoImplicit=false`, zero warnings, zero `sorry`, zero `native_decide`,
zero `Classical.em`, axioms `propext`, `Quot.sound`, `Classical.choice` only).

Contents:
1. Exact `DB(2, 5)` lookahead right-tape prefix-hereditary credit invariant `PrefixOkWR` / `InvR`:
   - `clWeightR` (1 nonzero trigram `(0, 1, 1) -> 1`, non-negative `potLR`).
   - `wrWeight` (5 pattern arms in `{-1, 0, 1}`, with `wrWeight 1 (1, _, _, _, _) = -1` and
     `wrWeight a cr <= 1`).
   - `hR` (13 pattern arms in `{0, 1, 2}`, with `hR .B (1, 0) cr <= 1`).
2. Pure-kernel `decide` certification (`invR_step18`) that `InvR` is preserved across all 18
   `SRS18` rules (up to immediate `C 11` halting), plus unconditional `invR_of_mC_entry`.
3. Constructive `SEG-1` `IsTrulyNowhereDenseHalf` theorem (`isTrulyNowhereDenseHalf_of_prefixOkWR`)
   excluding open cylinder `1^(n + 3)` on any segmented half-tape whose valid states are either
   empty (`default`) or evaluate to `r +> default` satisfying `PrefixOkWR 1 r`.
4. Constructive `SEG-1` `IsTrulyNowhereDenseHalf` helper (`isTrulyNowhereDenseHalf_of_nil_or_validMC`)
   for half-tapes whose valid states are either empty (`default`) or `body ++ [1]` with `ValidMC`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB

/-! ## 1. `DB(2, 5)` Lookahead Contexts and Exact Integer Weights -/

abbrev CtxR5 := Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- 2-bit lookahead on `L` with far-left sentinel `[1, 0]`. -/
def ctxL2R : List (Fin 2) → Fin 2 × Fin 2
  | [] => (1, 0)
  | [a] => (a, 1)
  | a :: b :: _ => (a, b)

/-- 5-bit lookahead on `R` with far-right blank sentinel `[0, 0, 0, 0, 0]`. -/
def ctxR5 : List (Fin 2) → CtxR5
  | [] => (0, 0, 0, 0, 0)
  | [a] => (a, 0, 0, 0, 0)
  | [a, b] => (a, b, 0, 0, 0)
  | [a, b, c] => (a, b, c, 0, 0)
  | [a, b, c, d] => (a, b, c, d, 0)
  | a :: b :: c :: d :: e :: _ => (a, b, c, d, e)

def ctxL2RCons (a : Fin 2) (c : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (a, c.1)

def ctxR5Cons (a : Fin 2) (c : CtxR5) : CtxR5 := (a, c.1, c.2.1, c.2.2.1, c.2.2.2.1)

def ctxL2RSeg : List (Fin 2) → Fin 2 × Fin 2 → Fin 2 × Fin 2
  | [], c => c
  | a :: xs, c => ctxL2RCons a (ctxL2RSeg xs c)

def ctxR5Seg : List (Fin 2) → CtxR5 → CtxR5
  | [], c => c
  | a :: xs, c => ctxR5Cons a (ctxR5Seg xs c)

theorem ctxL2R_cons (a : Fin 2) (xs : List (Fin 2)) :
    ctxL2R (a :: xs) = ctxL2RCons a (ctxL2R xs) := by
  cases xs with
  | nil => rfl
  | cons b ys =>
    cases ys <;> rfl

theorem ctxR5_cons (a : Fin 2) (xs : List (Fin 2)) :
    ctxR5 (a :: xs) = ctxR5Cons a (ctxR5 xs) := by
  cases xs with
  | nil => rfl
  | cons b ys =>
    cases ys with
    | nil => rfl
    | cons c zs =>
      cases zs with
      | nil => rfl
      | cons d ws =>
        cases ws with
        | nil => rfl
        | cons e vs =>
          cases vs <;> rfl

theorem ctxL2R_append : ∀ (w t : List (Fin 2)),
    ctxL2R (w ++ t) = ctxL2RSeg w (ctxL2R t)
  | [], _ => rfl
  | a :: xs, t => by
    simp only [List.cons_append, ctxL2R_cons, ctxL2RSeg, ctxL2R_append xs t]

theorem ctxR5_append : ∀ (w u : List (Fin 2)),
    ctxR5 (w ++ u) = ctxR5Seg w (ctxR5 u)
  | [], _ => rfl
  | a :: xs, u => by
    simp only [List.cons_append, ctxR5_cons, ctxR5Seg, ctxR5_append xs u]

/-- Non-negative 3-gram weights on `L` (only `(0, 1, 1) -> 1`). -/
def clWeightR : Fin 2 → Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 1
  | _, _, _ => 0

theorem clWeightR_nonneg (a b c : Fin 2) : 0 ≤ clWeightR a b c := by
  match a, b, c with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => simp [clWeightR]; try decide

/-- Exact 6-gram weights on `R` in `{-1, 0, 1}` (`11**** -> -1`). -/
def wrWeight : Fin 2 → CtxR5 → ℤ
  | ⟨1, _⟩, (⟨1, _⟩, _, _, _, _) => -1
  | ⟨0, _⟩, (⟨1, _⟩, ⟨1, _⟩, _, _, _) => 1
  | ⟨0, _⟩, (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, _) => 1
  | ⟨1, _⟩, (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _) => 1
  | ⟨0, _⟩, (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 1
  | _, _ => 0

private theorem all_fin2R_elim {P : Fin 2 → Bool} (h : ([0, 1] : List (Fin 2)).all P = true)
    (x : Fin 2) : P x = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  match x with
  | ⟨0, _⟩ => exact h.1
  | ⟨1, _⟩ => exact h.2

theorem wrWeight_le_one (a : Fin 2) (cr : CtxR5) : wrWeight a cr ≤ 1 := by
  have hchk : (([0, 1] : List (Fin 2)).all fun x0 =>
      ([0, 1] : List (Fin 2)).all fun x1 =>
      ([0, 1] : List (Fin 2)).all fun x2 =>
      ([0, 1] : List (Fin 2)).all fun x3 =>
      ([0, 1] : List (Fin 2)).all fun x4 =>
      ([0, 1] : List (Fin 2)).all fun x5 =>
        decide (wrWeight x0 (x1, x2, x3, x4, x5) ≤ 1)) = true := by decide
  rcases cr with ⟨r0, r1, r2, r3, r4⟩
  have h0 := all_fin2R_elim hchk a
  have h1 := all_fin2R_elim h0 r0
  have h2 := all_fin2R_elim h1 r1
  have h3 := all_fin2R_elim h2 r2
  have h4 := all_fin2R_elim h3 r3
  have h5 := all_fin2R_elim h4 r4
  exact of_decide_eq_true h5

/-- Exact `B`/`C` head potential `hR(q, ctxL2R, ctxR5) ∈ {0, 1, 2}`. -/
def hR : Mode18 → Fin 2 × Fin 2 → CtxR5 → ℤ
  | .B, (⟨0, _⟩, _), (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => 1
  | .B, (⟨0, _⟩, _), (⟨0, _⟩, ⟨1, _⟩, _, _, _) => 1
  | .B, (⟨1, _⟩, ⟨0, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _) => 1
  | .B, (⟨1, _⟩, ⟨0, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _) => 1
  | .B, (⟨1, _⟩, ⟨0, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _) => 1
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _) => 1
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _) => 1
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _) => 1
  | .B, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _) => 1
  | .C, (⟨0, _⟩, _), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _) => 1
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _) => 2
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨0, _⟩, _, _, _, _) => 1
  | .C, (⟨1, _⟩, ⟨1, _⟩), (⟨1, _⟩, ⟨0, _⟩, _, _, _) => 1
  | _, _, _ => 0

theorem hR_B10_le_one (cr : CtxR5) : hR .B (1, 0) cr ≤ 1 := by
  have hchk : (([0, 1] : List (Fin 2)).all fun r0 =>
      ([0, 1] : List (Fin 2)).all fun r1 =>
      ([0, 1] : List (Fin 2)).all fun r2 =>
      ([0, 1] : List (Fin 2)).all fun r3 =>
      ([0, 1] : List (Fin 2)).all fun r4 =>
        decide (hR .B (1, 0) (r0, r1, r2, r3, r4) ≤ 1)) = true := by decide
  rcases cr with ⟨r0, r1, r2, r3, r4⟩
  have h0 := all_fin2R_elim hchk r0
  have h1 := all_fin2R_elim h0 r1
  have h2 := all_fin2R_elim h1 r2
  have h3 := all_fin2R_elim h2 r3
  have h4 := all_fin2R_elim h3 r4
  exact of_decide_eq_true h4

/-- Non-negative 3-gram left-tape potential `potLR`. -/
def potLR : List (Fin 2) → ℤ
  | [] => 0
  | a :: xs =>
    let (b, c) := ctxL2R xs
    clWeightR a b c + potLR xs

theorem potLR_nonneg : ∀ l : List (Fin 2), 0 ≤ potLR l
  | [] => le_refl 0
  | a :: xs => by
    unfold potLR
    rcases h : ctxL2R xs with ⟨b, c⟩
    exact Int.add_nonneg (clWeightR_nonneg a b c) (potLR_nonneg xs)

def clSegR : List (Fin 2) → Fin 2 × Fin 2 → ℤ
  | [], _ => 0
  | a :: xs, cl =>
    let (b, c) := ctxL2RSeg xs cl
    clWeightR a b c + clSegR xs cl

def wrSeg : List (Fin 2) → CtxR5 → ℤ
  | [], _ => 0
  | a :: xs, cr =>
    wrWeight a (ctxR5Seg xs cr) + wrSeg xs cr

theorem potLR_append : ∀ (w t : List (Fin 2)),
    potLR (w ++ t) = clSegR w (ctxL2R t) + potLR t
  | [], t => by simp [clSegR]
  | a :: xs, t => by
    simp only [List.cons_append, potLR, clSegR, ctxL2R_append xs t, potLR_append xs t]
    omega

/-! ## 2. Prefix-Hereditary Right-Tape Credit Invariant `PrefixOkWR` & `InvR` -/

/-- Head-outward 6-gram prefix-hereditary credit invariant on `R`. -/
def PrefixOkWR (c : ℤ) : List (Fin 2) → Prop
  | [] => 0 ≤ c
  | a :: xs =>
    0 ≤ c ∧ PrefixOkWR (c + wrWeight a (ctxR5 xs)) xs

theorem prefixOkWR_mono : ∀ (r : List (Fin 2)) (c c' : ℤ),
    c ≤ c' → PrefixOkWR c r → PrefixOkWR c' r
  | [], _, _, hle, hc => by unfold PrefixOkWR at hc ⊢; omega
  | a :: xs, c, c', hle, ⟨hc, hr⟩ =>
    ⟨by omega, prefixOkWR_mono xs _ _ (by omega) hr⟩

theorem prefixOkWR_append_tail : ∀ (w u : List (Fin 2)) (c : ℤ),
    PrefixOkWR c (w ++ u) → PrefixOkWR (c + wrSeg w (ctxR5 u)) u
  | [], u, c, h => by simpa [wrSeg] using h
  | a :: xs, u, c, h => by
    simp only [List.cons_append, PrefixOkWR, ctxR5_append xs u] at h
    rcases h with ⟨_, hrest⟩
    have ih := prefixOkWR_append_tail xs u (c + wrWeight a (ctxR5Seg xs (ctxR5 u))) hrest
    simpa [wrSeg, Int.add_assoc] using ih

/-- Decidable non-negativity check along every proper prefix of pushed right word `w`. -/
def prefixOkSegR (c : ℤ) : List (Fin 2) → CtxR5 → Bool
  | [], _ => true
  | a :: xs, cr =>
    decide (0 ≤ c) && prefixOkSegR (c + wrWeight a (ctxR5Seg xs cr)) xs cr

theorem prefixOkWR_append_intro : ∀ (w u : List (Fin 2)) (c : ℤ),
    prefixOkSegR c w (ctxR5 u) = true →
    PrefixOkWR (c + wrSeg w (ctxR5 u)) u →
    PrefixOkWR c (w ++ u)
  | [], u, c, _, ht => by simpa [wrSeg] using ht
  | a :: xs, u, c, hseg, ht => by
    simp only [prefixOkSegR, Bool.and_eq_true, decide_eq_true_eq] at hseg
    simp only [List.cons_append, PrefixOkWR, ctxR5_append xs u]
    refine ⟨hseg.1, prefixOkWR_append_intro xs u _ hseg.2 ?_⟩
    simpa [wrSeg, Int.add_assoc] using ht

theorem prefixOkSegR_mono : ∀ (w : List (Fin 2)) (cr : CtxR5) (c c' : ℤ),
    c ≤ c' → prefixOkSegR c w cr = true → prefixOkSegR c' w cr = true
  | [], _, _, _, _, _ => rfl
  | a :: xs, cr, c, c', hle, h => by
    simp only [prefixOkSegR, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, prefixOkSegR_mono xs cr _ _ (by omega) h.2⟩

/-- Immediate 2-step halting condition `(.C, l, 1 :: 1 :: r')`. -/
def IsC11Halt : Cfg18 → Prop
  | (.C, _, 1 :: 1 :: _) => True
  | _ => False

def isC11Ctx (q : Mode18) (cr : CtxR5) : Bool :=
  match q, cr with
  | .C, (⟨1, _⟩, ⟨1, _⟩, _, _, _) => true
  | _, _ => false

theorem isC11Halt_of_isC11Ctx {q : Mode18} {l r : List (Fin 2)}
    (h : isC11Ctx q (ctxR5 r) = true) : IsC11Halt (q, l, r) := by
  cases q with
  | B => simp [isC11Ctx] at h
  | C =>
    match r with
    | [] => simp [ctxR5, isC11Ctx] at h
    | [a] =>
      match a with
      | ⟨0, _⟩ | ⟨1, _⟩ => simp [ctxR5, isC11Ctx] at h
    | a :: b :: rest =>
      match a, b with
      | ⟨1, _⟩, ⟨1, _⟩ => trivial
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ =>
        cases rest with
        | nil => simp [ctxR5, isC11Ctx] at h
        | cons c cs =>
          cases cs with
          | nil => simp [ctxR5, isC11Ctx] at h
          | cons d ds =>
            cases ds with
            | nil => simp [ctxR5, isC11Ctx] at h
            | cons e es => simp [ctxR5, isC11Ctx] at h

/-- Active right-tape invariant across `SRS18`: `PrefixOkWR` unless already at `C 11` halt. -/
def InvR (c : Cfg18) : Prop :=
  IsC11Halt c ∨ PrefixOkWR (potLR c.2.1 + hR c.1 (ctxL2R c.2.1) (ctxR5 c.2.2)) c.2.2

/-- Finite decidable verification condition for an interior `SRS18` rule on `InvR`. -/
def checkIntRuleR (q q' : Mode18) (li ri lo ro : List (Fin 2)) : Bool :=
  let bits : List (Fin 2) := [0, 1]
  bits.all fun l0 => bits.all fun l1 =>
    let cl : Fin 2 × Fin 2 := (l0, l1)
    bits.all fun r0 => bits.all fun r1 => bits.all fun r2 => bits.all fun r3 => bits.all fun r4 =>
      let cr : CtxR5 := (r0, r1, r2, r3, r4)
      let cr_in := ctxR5Seg ri cr
      let cr_out := ctxR5Seg ro cr
      if isC11Ctx q cr_in || isC11Ctx q' cr_out then true
      else
        let c_in := clSegR li cl + hR q (ctxL2RSeg li cl) cr_in
        let c_out := clSegR lo cl + hR q' (ctxL2RSeg lo cl) cr_out
        decide (c_in + wrSeg ri cr ≤ c_out + wrSeg ro cr) &&
          prefixOkSegR c_out ro cr

/-- Finite decidable verification condition for a wall `SRS18` rule (`l` exact) on `InvR`. -/
def checkWallRuleR (q q' : Mode18) (li ri lo ro : List (Fin 2)) : Bool :=
  let bits : List (Fin 2) := [0, 1]
  let cl : Fin 2 × Fin 2 := (1, 0)
  bits.all fun r0 => bits.all fun r1 => bits.all fun r2 => bits.all fun r3 => bits.all fun r4 =>
    let cr : CtxR5 := (r0, r1, r2, r3, r4)
    let cr_in := ctxR5Seg ri cr
    let cr_out := ctxR5Seg ro cr
    if isC11Ctx q cr_in || isC11Ctx q' cr_out then true
    else
      let c_in := clSegR li cl + hR q (ctxL2RSeg li cl) cr_in
      let c_out := clSegR lo cl + hR q' (ctxL2RSeg lo cl) cr_out
      decide (c_in + wrSeg ri cr ≤ c_out + wrSeg ro cr) &&
        prefixOkSegR c_out ro cr

private theorem invR_int_rule (q q' : Mode18) (li ri lo ro : List (Fin 2))
    (hchk : checkIntRuleR q q' li ri lo ro = true)
    (t u : List (Fin 2))
    (hnotIn : isC11Ctx q (ctxR5 (ri ++ u)) = false)
    (hinv : PrefixOkWR (potLR (li ++ t) + hR q (ctxL2R (li ++ t)) (ctxR5 (ri ++ u))) (ri ++ u)) :
    InvR (q', lo ++ t, ro ++ u) := by
  cases hC11 : isC11Ctx q' (ctxR5 (ro ++ u)) with
  | true => exact Or.inl (isC11Halt_of_isC11Ctx hC11)
  | false =>
    right
    unfold checkIntRuleR at hchk
    rcases hcl : ctxL2R t with ⟨l0, l1⟩
    rcases hcr : ctxR5 u with ⟨r0, r1, r2, r3, r4⟩
    have h1 := all_fin2R_elim hchk l0
    have h2 := all_fin2R_elim h1 l1
    have h3 := all_fin2R_elim h2 r0
    have h4 := all_fin2R_elim h3 r1
    have h5 := all_fin2R_elim h4 r2
    have h6 := all_fin2R_elim h5 r3
    have h7 := all_fin2R_elim h6 r4
    have hnotIn' : isC11Ctx q (ctxR5Seg ri (r0, r1, r2, r3, r4)) = false := by
      simpa [ctxR5_append, hcr] using hnotIn
    have hC11' : isC11Ctx q' (ctxR5Seg ro (r0, r1, r2, r3, r4)) = false := by
      simpa [ctxR5_append, hcr] using hC11
    simp only [hnotIn', hC11', Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at h7
    rcases h7 with ⟨hdelta, hseg⟩
    simp only [potLR_append, ctxL2R_append, ctxR5_append] at hinv ⊢
    have htail := prefixOkWR_append_tail ri u _ hinv
    rw [hcl, hcr] at htail ⊢
    have ht := potLR_nonneg t
    have hseg' : prefixOkSegR (clSegR lo (l0, l1) + potLR t +
        hR q' (ctxL2RSeg lo (l0, l1)) (ctxR5Seg ro (r0, r1, r2, r3, r4))) ro (ctxR5 u) = true := by
      rw [hcr]
      exact prefixOkSegR_mono ro (r0, r1, r2, r3, r4) _ _ (by omega) hseg
    refine prefixOkWR_append_intro ro u _ hseg' ?_
    rw [hcr]
    exact prefixOkWR_mono u _ _ (by omega) htail

private theorem invR_wall_rule (q q' : Mode18) (li ri lo ro : List (Fin 2))
    (hchk : checkWallRuleR q q' li ri lo ro = true)
    (u : List (Fin 2))
    (hnotIn : isC11Ctx q (ctxR5 (ri ++ u)) = false)
    (hinv : PrefixOkWR (potLR li + hR q (ctxL2R li) (ctxR5 (ri ++ u))) (ri ++ u)) :
    InvR (q', lo, ro ++ u) := by
  cases hC11 : isC11Ctx q' (ctxR5 (ro ++ u)) with
  | true => exact Or.inl (isC11Halt_of_isC11Ctx hC11)
  | false =>
    right
    unfold checkWallRuleR at hchk
    rcases hcr : ctxR5 u with ⟨r0, r1, r2, r3, r4⟩
    have h3 := all_fin2R_elim hchk r0
    have h4 := all_fin2R_elim h3 r1
    have h5 := all_fin2R_elim h4 r2
    have h6 := all_fin2R_elim h5 r3
    have h7 := all_fin2R_elim h6 r4
    have hnotIn' : isC11Ctx q (ctxR5Seg ri (r0, r1, r2, r3, r4)) = false := by
      simpa [ctxR5_append, hcr] using hnotIn
    have hC11' : isC11Ctx q' (ctxR5Seg ro (r0, r1, r2, r3, r4)) = false := by
      simpa [ctxR5_append, hcr] using hC11
    simp only [hnotIn', hC11', Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at h7
    rcases h7 with ⟨hdelta, hseg⟩
    have hpot_li : potLR li = clSegR li (1, 0) := by
      have := potLR_append li []
      simpa [potLR, ctxL2R] using this
    have hpot_lo : potLR lo = clSegR lo (1, 0) := by
      have := potLR_append lo []
      simpa [potLR, ctxL2R] using this
    have hctx_li : ctxL2R li = ctxL2RSeg li (1, 0) := by
      have := ctxL2R_append li []
      simpa [ctxL2R] using this
    have hctx_lo : ctxL2R lo = ctxL2RSeg lo (1, 0) := by
      have := ctxL2R_append lo []
      simpa [ctxL2R] using this
    rw [hpot_li, hctx_li, ctxR5_append] at hinv
    rw [hpot_lo, hctx_lo, ctxR5_append]
    have htail := prefixOkWR_append_tail ri u _ hinv
    rw [hcr] at htail ⊢
    refine prefixOkWR_append_intro ro u _ (by rw [hcr]; exact hseg) ?_
    rw [hcr]
    exact prefixOkWR_mono u _ _ (by omega) htail

private theorem chkR_G1   : checkWallRuleR .B .C [] [] [] [0, 0] = true := by decide
private theorem chkR_H1   : checkWallRuleR .B .C [0] [] [1] [] = true := by decide
private theorem chkR_H3a  : checkWallRuleR .B .C [1] [0] [1] [] = true := by decide
private theorem chkR_H3b  : checkWallRuleR .B .C [1] [1] [1] [] = true := by decide
private theorem chkR_G101 : checkWallRuleR .B .C [1, 0] [] [] [1, 0, 0] = true := by decide
private theorem chkR_H2   : checkWallRuleR .B .C [1, 0, 1] [] [1] [0, 0] = true := by decide

private theorem chkR_B1 : checkIntRuleR .B .C [0, 0] [] [0] [0] = true := by decide
private theorem chkR_B2 : checkIntRuleR .B .B [0, 1] [] [] [1, 0] = true := by decide
private theorem chkR_B3 : checkIntRuleR .B .C [1, 1] [] [] [0, 0] = true := by decide
private theorem chkR_B4 : checkIntRuleR .B .C [1, 0, 0] [] [1] [0, 0] = true := by decide
private theorem chkR_B5 : checkIntRuleR .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] = true := by decide
private theorem chkR_B6 : checkIntRuleR .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] = true := by decide

private theorem chkR_C1 : checkIntRuleR .C .B [] [0, 1] [0] [0] = true := by decide
private theorem chkR_C2 : checkIntRuleR .C .B [] [0, 0, 0] [0] [0, 1] = true := by decide
private theorem chkR_C3 : checkIntRuleR .C .C [] [0, 0, 1] [1, 1, 0] [] = true := by decide
private theorem chkR_C4 : checkIntRuleR .C .B [] [1, 0, 1] [1, 1, 0] [] = true := by decide
private theorem chkR_C5 : checkIntRuleR .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] = true := by decide
private theorem chkR_C6 : checkIntRuleR .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] = true := by decide

/-- `InvR` is strictly preserved by EVERY one of the 18 `SRS18` rules. -/
theorem invR_step18 {c c' : Cfg18} {n : ℕ}
    (h : step18 c = some (n, c')) (hinv : InvR c) : InvR c' := by
  have hpref : PrefixOkWR (potLR c.2.1 + hR c.1 (ctxL2R c.2.1) (ctxR5 c.2.2)) c.2.2 := by
    rcases hinv with hc11 | hp
    · rcases c with ⟨q, l, r⟩
      cases q with
      | B => cases hc11
      | C =>
        match r with
        | 1 :: 1 :: _ => simp [step18] at h
        | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0]
        | 0 :: 1 :: _ | 0 :: 0 :: 0 :: _ | 0 :: 0 :: 1 :: _
        | 1 :: 0 :: 1 :: _ | 1 :: 0 :: 0 :: 0 :: _ | 1 :: 0 :: 0 :: 1 :: _ =>
          cases hc11
    · exact hp
  rcases c with ⟨q, l, r⟩
  cases q with
  | B =>
    match l, r with
    | [], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_wall_rule .B .C [] [] [] [0, 0] chkR_G1 r rfl hpref
    | [0], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_wall_rule .B .C [0] [] [1] [] chkR_H1 r rfl hpref
    | [1], 0 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_wall_rule .B .C [1] [0] [1] [] chkR_H3a r' rfl hpref
    | [1], 1 :: r' =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_wall_rule .B .C [1] [1] [1] [] chkR_H3b r' rfl hpref
    | [1, 0], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_wall_rule .B .C [1, 0] [] [] [1, 0, 0] chkR_G101 r rfl hpref
    | [1, 0, 1], r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_wall_rule .B .C [1, 0, 1] [] [1] [0, 0] chkR_H2 r rfl hpref
    | 0 :: 0 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_int_rule .B .C [0, 0] [] [0] [0] chkR_B1 t r rfl hpref
    | 0 :: 1 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_int_rule .B .B [0, 1] [] [] [1, 0] chkR_B2 t r rfl hpref
    | 1 :: 1 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_int_rule .B .C [1, 1] [] [] [0, 0] chkR_B3 t r rfl hpref
    | 1 :: 0 :: 0 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_int_rule .B .C [1, 0, 0] [] [1] [0, 0] chkR_B4 t r rfl hpref
    | 1 :: 0 :: 1 :: 0 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_int_rule .B .C [1, 0, 1, 0] [] [1] [1, 0, 0] chkR_B5 t r rfl hpref
    | 1 :: 0 :: 1 :: 1 :: t, r =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact invR_int_rule .B .B [1, 0, 1, 1] [] [] [0, 1, 0, 0] chkR_B6 t r rfl hpref
    | [1], [] => simp [step18] at h
  | C =>
    match r with
    | 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hnot : isC11Ctx .C (ctxR5 ([0, 1] ++ u)) = false := by
        rw [ctxR5_append]; rcases ctxR5 u with ⟨_, _, _, _, _⟩; rfl
      exact invR_int_rule .C .B [] [0, 1] [0] [0] chkR_C1 l u hnot hpref
    | 0 :: 0 :: 0 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hnot : isC11Ctx .C (ctxR5 ([0, 0, 0] ++ u)) = false := by
        rw [ctxR5_append]; rcases ctxR5 u with ⟨_, _, _, _, _⟩; rfl
      exact invR_int_rule .C .B [] [0, 0, 0] [0] [0, 1] chkR_C2 l u hnot hpref
    | 0 :: 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hnot : isC11Ctx .C (ctxR5 ([0, 0, 1] ++ u)) = false := by
        rw [ctxR5_append]; rcases ctxR5 u with ⟨_, _, _, _, _⟩; rfl
      exact invR_int_rule .C .C [] [0, 0, 1] [1, 1, 0] [] chkR_C3 l u hnot hpref
    | 1 :: 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hnot : isC11Ctx .C (ctxR5 ([1, 0, 1] ++ u)) = false := by
        rw [ctxR5_append]; rcases ctxR5 u with ⟨_, _, _, _, _⟩; rfl
      exact invR_int_rule .C .B [] [1, 0, 1] [1, 1, 0] [] chkR_C4 l u hnot hpref
    | 1 :: 0 :: 0 :: 0 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hnot : isC11Ctx .C (ctxR5 ([1, 0, 0, 0] ++ u)) = false := by
        rw [ctxR5_append]; rcases ctxR5 u with ⟨_, _, _, _, _⟩; rfl
      exact invR_int_rule .C .C [] [1, 0, 0, 0] [1, 1, 1, 0] [] chkR_C5 l u hnot hpref
    | 1 :: 0 :: 0 :: 1 :: u =>
      simp only [step18, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hnot : isC11Ctx .C (ctxR5 ([1, 0, 0, 1] ++ u)) = false := by
        rw [ctxR5_append]; rcases ctxR5 u with ⟨_, _, _, _, _⟩; rfl
      exact invR_int_rule .C .C [] [1, 0, 0, 1] [0, 1, 1, 0] [] chkR_C6 l u hnot hpref
    | [] | [0] | [1] | [0, 0] | [1, 0] | [1, 0, 0] | 1 :: 1 :: _ =>
      simp [step18] at h

/-- Unconditional `InvR` on `mC` entry `(.B, 0 :: l, [0, 1])`. -/
theorem invR_of_mC_entry (l : List (Fin 2)) : InvR (.B, 0 :: l, [0, 1]) := by
  right
  have hpot : 0 ≤ potLR (0 :: l) := potLR_nonneg (0 :: l)
  have hh : 0 ≤ hR .B (ctxL2R (0 :: l)) (ctxR5 [0, 1]) := by
    have hchk : (([0, 1] : List (Fin 2)).all fun l0 =>
        ([0, 1] : List (Fin 2)).all fun l1 =>
          decide (0 ≤ hR .B (l0, l1) (ctxR5 [0, 1]))) = true := by decide
    rcases hcl : ctxL2R (0 :: l) with ⟨l0, l1⟩
    exact of_decide_eq_true (all_fin2R_elim (all_fin2R_elim hchk l0) l1)
  have h0 : 0 ≤ potLR (0 :: l) + hR .B (ctxL2R (0 :: l)) (ctxR5 [0, 1]) := by omega
  simp only [ctxR5] at h0
  simp only [PrefixOkWR, ctxR5, wrWeight]
  exact ⟨h0, ⟨by omega, by omega⟩⟩

/-- At `mG1` (`l = []`), `InvR (.B, [], r)` yields `PrefixOkWR 1 r`. -/
theorem prefixOkWR_one_of_invR_G1 {r : List (Fin 2)} (h : InvR (.B, [], r)) :
    PrefixOkWR 1 r := by
  rcases h with hc11 | hp
  · cases hc11
  · have hh := hR_B10_le_one (ctxR5 r)
    exact prefixOkWR_mono r _ 1 (by simpa [potLR, ctxL2R] using hh) hp

/-- At `mG101` (`l = [1, 0]`), `InvR (.B, [1, 0], r)` yields `PrefixOkWR 1 r`. -/
theorem prefixOkWR_one_of_invR_G101 {r : List (Fin 2)} (h : InvR (.B, [1, 0], r)) :
    PrefixOkWR 1 r := by
  rcases h with hc11 | hp
  · cases hc11
  · have hh := hR_B10_le_one (ctxR5 r)
    have hp0 : potLR [1, 0] = 0 := by decide
    have hc0 : ctxL2R [1, 0] = (1, 0) := rfl
    rw [hp0, hc0, Int.zero_add] at hp
    exact prefixOkWR_mono r _ 1 hh hp

/-! ## 3. Constructive `SEG-1` (`IsTrulyNowhereDenseHalf`) for `PrefixOkWR 1` -/

theorem prefixOkWR_drop : ∀ (n : ℕ) (c : ℤ) (xs : List (Fin 2)),
    PrefixOkWR c xs → PrefixOkWR (c + (n : ℤ)) (xs.drop n)
  | 0, c, xs, h => by simpa using h
  | n + 1, c, xs, h => by
    cases xs with
    | nil =>
      simp only [List.drop_nil, PrefixOkWR] at h ⊢
      omega
    | cons a ys =>
      rcases h with ⟨_, hrest⟩
      have hw := wrWeight_le_one a (ctxR5 ys)
      have ih := prefixOkWR_drop n (c + wrWeight a (ctxR5 ys)) ys hrest
      simp only [List.drop_succ_cons]
      exact prefixOkWR_mono (ys.drop n) _ _ (by omega) ih

theorem prefixOkWR_one_run : ∀ (k : ℕ) (c : ℤ) (xs : List (Fin 2)) (hlen : k + 1 ≤ xs.length),
    (∀ j (hj : j < k + 1), xs[j]'(by omega) = 1) →
    PrefixOkWR c xs → (k : ℤ) ≤ c
  | 0, c, xs, _, _, hok => by
    cases xs with
    | nil => exact hok
    | cons _ _ => exact hok.1
  | k + 1, c, xs, hlen, ho, hok => by
    cases xs with
    | nil => simp at hlen
    | cons a ys =>
      have ha1 : a = 1 := ho 0 (by omega)
      subst ha1
      cases ys with
      | nil => simp at hlen
      | cons b zs =>
        have hb1 : b = 1 := ho 1 (by omega)
        subst hb1
        rcases hok with ⟨_, hrest⟩
        have hwr : wrWeight 1 (ctxR5 (1 :: zs)) = -1 := by
          rw [ctxR5_cons]
          rcases ctxR5 zs with ⟨_, _, _, _, _⟩
          rfl
        rw [hwr] at hrest
        have hlen' : k + 1 ≤ (1 :: zs).length := by simp at hlen ⊢; omega
        have ho' : ∀ j (hj : j < k + 1), (1 :: zs)[j]'(by omega) = 1 := by
          intro j hj
          exact ho (j + 1) (by omega)
        have hsub := prefixOkWR_one_run k (c + -1) (1 :: zs) hlen' ho' hrest
        omega

/-- Cylinder-exclusion nowhere-density (`int(cl(E)) = ∅`). -/
def IsTrulyNowhereDenseHalf {Γ S : Type*} [Inhabited Γ]
    (Valid : S → Prop) (segs : S → List (SegRegionKind Γ)) : Prop :=
  ∀ s, Valid s → ∀ n : ℕ, ∃ ext : List Γ,
    ext ≠ [] ∧
    ∀ s', Valid s' →
      ¬((∀ i, i < n → (evalSegmentedHalf (segs s')).nth i = (evalSegmentedHalf (segs s)).nth i) ∧
        (∀ j (hj : j < ext.length), (evalSegmentedHalf (segs s')).nth (n + j) = ext[j]))

theorem IsTrulyNowhereDenseHalf.toIsNowhereDenseHalf {Γ S : Type*} [Inhabited Γ]
    {Valid : S → Prop} {segs : S → List (SegRegionKind Γ)}
    (h : IsTrulyNowhereDenseHalf Valid segs) :
    IsNowhereDenseHalf Valid segs := by
  intro s hs n
  rcases h s hs n with ⟨ext, _, hforb⟩
  let pref : List Γ := List.ofFn (fun i : Fin n => (evalSegmentedHalf (segs s)).nth i.1)
  refine ⟨(pref ++ ext) +> (default : ListBlank Γ), ?_, ?_⟩
  · intro i hi
    have hlt : i < (pref ++ ext).length := by simp [pref, List.length_append]; omega
    rw [WordRunStack.nth_append_of_lt (pref ++ ext) default i hlt, List.getD_eq_getElem _ _ hlt]
    have hi' : i < pref.length := by simp [pref]; omega
    rw [List.getElem_append_left hi']
    simp [pref]
  · intro s' hs' h_eq
    apply hforb s' hs'
    refine ⟨?_, ?_⟩
    · intro i hi
      have hlt : i < (pref ++ ext).length := by simp [pref, List.length_append]; omega
      have h1 := congrArg (fun b : ListBlank Γ => b.nth i) h_eq
      rw [WordRunStack.nth_append_of_lt (pref ++ ext) default i hlt, List.getD_eq_getElem _ _ hlt] at h1
      have hi' : i < pref.length := by simp [pref]; omega
      rw [List.getElem_append_left hi'] at h1
      simpa [pref] using h1
    · intro j hj
      have hlt : n + j < (pref ++ ext).length := by simp [pref, List.length_append]; omega
      have h1 := congrArg (fun b : ListBlank Γ => b.nth (n + j)) h_eq
      rw [WordRunStack.nth_append_of_lt (pref ++ ext) default (n + j) hlt, List.getD_eq_getElem _ _ hlt] at h1
      have hge : pref.length ≤ n + j := by simp [pref]
      rw [List.getElem_append_right hge] at h1
      have hidx : n + j - pref.length = j := by simp [pref]
      simpa [hidx] using h1

/-- **Constructive `SEG-1` (`IsTrulyNowhereDenseHalf`) Theorem for Right Tape:**
    Any segmented half-tape whose valid states are either empty (`default`) or evaluate to
    `r +> default` with `PrefixOkWR 1 r` is strictly nowhere-dense via cylinder `1^(n + 3)`. -/

theorem isTrulyNowhereDenseHalf_of_prefixOkWR {S : Type*}
    (Valid : S → Prop) (segs : S → List (SegRegionKind (Fin 2)))
    (hcases : ∀ s, Valid s →
      segs s = [] ∨ ∃ r : List (Fin 2), evalSegmentedList (segs s) = r ∧ PrefixOkWR 1 r) :
    IsTrulyNowhereDenseHalf Valid segs := by
  intro _ _ n
  let M : ℕ := n + 3
  let ext : List (Fin 2) := List.replicate M (1 : Fin 2)
  refine ⟨ext, by simp [ext, M], ?_⟩
  intro s' hv' ⟨_, hmatch⟩
  rcases hcases s' hv' with hnil | ⟨r, hev_list, hok⟩
  · have h0 : (evalSegmentedHalf (segs s')).nth n = 0 := by
      rw [hnil]
      exact nth_append_default_of_ge [] n (Nat.zero_le n)
    have hm := hmatch 0 (by simp [ext, M])
    simp only [Nat.add_zero, ext, List.getElem_replicate] at hm
    rw [h0] at hm
    exact absurd hm (by decide)
  · have hev' : evalSegmentedHalf (segs s') = r +> default := by
      rw [evalSegmentedHalf_eq_append, hev_list]
    have h1_nth : (r +> (default : ListBlank (Fin 2))).nth (n + (n + 2)) = 1 := by
      rw [← hev']
      have hm := hmatch (n + 2) (by simp [ext, M])
      simpa [ext, List.getElem_replicate] using hm
    have hr_len : n + M ≤ r.length := by
      rcases Nat.lt_or_ge (n + (n + 2)) r.length with hlt | hge
      · dsimp only [M]; omega
      · have h0 := nth_append_default_of_ge r (n + (n + 2)) hge
        rw [h0] at h1_nth
        exact absurd h1_nth (by decide)
    have hdrop := prefixOkWR_drop n 1 r hok
    have hdrop_len : (n + 2) + 1 ≤ (r.drop n).length := by
      rw [List.length_drop]; dsimp only [M] at hr_len; omega
    have hle : ((n + 2 : ℕ) : ℤ) ≤ 1 + (n : ℤ) := by
      apply prefixOkWR_one_run (n + 2) (1 + (n : ℤ)) (r.drop n) hdrop_len _ hdrop
      intro j hj
      have hnj : n + j < r.length := by dsimp only [M] at hr_len; omega
      have hget_drop : (r.drop n)[j]'(by omega) = r[n + j]'hnj := List.getElem_drop
      rw [hget_drop]
      have hnth : (r +> (default : ListBlank (Fin 2))).nth (n + j) = r[n + j]'hnj := by
        rw [WordRunStack.nth_append_of_lt r default (n + j) hnj,
          List.getD_eq_getElem r default hnj]
      rw [← hnth, ← hev']
      have hm := hmatch j (by simp [ext, M]; omega)
      simpa [ext, List.getElem_replicate] using hm
    omega

end BusyBeaver.M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB
