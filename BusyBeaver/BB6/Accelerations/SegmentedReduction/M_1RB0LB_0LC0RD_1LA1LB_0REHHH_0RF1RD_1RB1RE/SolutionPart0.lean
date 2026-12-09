/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Shared Kernel-Verified Core for `E1=180` (`1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` & `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`)

Self-contained `SolutionPart0` implementing:
1. Exact 3-mode hub transducer `stepAtomic` (`Mode192`, `HState192`) and TM soundness on `tm192`.
2. Direct `List.rec` multi-step sweep lemma (`sweep_B0_10_list`) over maximal `(true :: false)*`
   prefixes (`splitTF`), replacing iterated `B0` scans inside `interior_terminates`.
3. 1-step `noDoubleOne r` and density invariant `D_ok` (`4 * pairs11 l + |l| + |r| ≤ 5 * phi1 + bonusD`).
4. Zero-bonus 2-layer lexicographic Lyapunov `(W + 2 - phi1, W * (W + 2) - M_mom)` paired with the
   live `List.rec` sweep `sweep_B0_10_list`, proving every interior configuration reaches the halting
   doorway (`D1`) or one of the 10 boundary exits, each collapsing in `1..3` atomic steps to
   `mkML r := ⟨.mD, false, [false, true], r⟩` or `mkMR l := ⟨.mB, false, l, []⟩`.
5. Constructive bilateral `Or.inl` `IsNowhereDenseHalf` for `bitsToSegs`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE

/-- Transition function of `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`. -/
def tm192 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 1 => none
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 1 Dir.right)

inductive Mode192 where
  | mB
  | mD
  | mE
  deriving DecidableEq, Repr

structure HState192 where
  mode : Mode192
  hd : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

def popB : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

def toBit : Bool → Fin 2
  | false => 0
  | true => 1

def pushBits : List Bool → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], t => t
  | b :: bs, t => ListBlank.cons (toBit b) (pushBits bs t)

def encodeBits (bs : List Bool) : ListBlank (Fin 2) :=
  pushBits bs default

private theorem head_encodeBits (l : List Bool) :
    (encodeBits l).head = toBit (popB l).1 := by
  cases l with
  | nil => rfl
  | cons b bs => exact ListBlank.head_cons (toBit b) (encodeBits bs)

private theorem tail_encodeBits (l : List Bool) :
    (encodeBits l).tail = encodeBits (popB l).2 := by
  cases l with
  | nil => rfl
  | cons b bs => exact ListBlank.tail_cons (toBit b) (encodeBits bs)

def modeToState : Mode192 → Fin 6
  | .mB => 1
  | .mD => 3
  | .mE => 4

def enc192 (s : HState192) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (modeToState s.mode), ⟨toBit s.hd, encodeBits s.l, encodeBits s.r⟩⟩

def stepAtomic (s : HState192) : Option (HState192 × ℕ) :=
  match s.mode with
  | .mB =>
    match s.hd with
    | false =>
      let (b1, l1) := popB s.l
      if b1 then
        let (c, l2) := popB l1
        some (⟨.mB, c, l2, true :: false :: s.r⟩, 2)
      else
        let (b2, l2) := popB l1
        if !b2 then
          some (⟨.mB, true, true :: l2, false :: s.r⟩, 3)
        else
          let (c, l3) := popB l2
          some (⟨.mB, c, l3, false :: true :: false :: s.r⟩, 3)
    | true =>
      let (c, r1) := popB s.r
      some (⟨.mD, c, false :: s.l, r1⟩, 1)
  | .mD =>
    match s.hd with
    | true => none
    | false =>
      let (c, r1) := popB s.r
      some (⟨.mE, c, false :: s.l, r1⟩, 1)
  | .mE =>
    match s.hd with
    | true =>
      let (c, r1) := popB s.r
      some (⟨.mD, c, true :: s.l, r1⟩, 1)
    | false =>
      let (b1, r1) := popB s.r
      let (c, r2) := popB r1
      if !b1 then
        some (⟨.mB, c, true :: false :: s.l, r2⟩, 2)
      else
        some (⟨.mE, c, true :: false :: s.l, r2⟩, 2)

private theorem tm192_step_move (q : Fin 6) (hd : Fin 2) (l r : ListBlank (Fin 2)) :
    step tm192 ⟨some q, ⟨hd, l, r⟩⟩ =
      (tm192 q hd).map fun ⟨q', a⟩ =>
        ⟨q', match a with | Stmt.write w d => (Tape.write w ⟨hd, l, r⟩).move d⟩ := rfl

private theorem step_ms {M : Machine (Fin 2) (Fin 6)} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step M c₁ = some c₂) (h2 : multiStep M c₂ n = some c₃) :
    multiStep M c₁ (n + 1) = some c₃ := by
  rw [multiStep_of_step h1, h2]

theorem stepAtomic_sound (s s' : HState192) (dt : ℕ)
    (h : stepAtomic s = some (s', dt)) :
    0 < dt ∧ multiStep tm192 (enc192 s) dt = some (enc192 s') := by
  rcases s with ⟨m, hd, l, r⟩
  cases m
  · cases hd
    · rcases hp1 : popB l with ⟨b1, l1⟩
      have hh1 : (encodeBits l).head = toBit b1 := by simpa [hp1] using head_encodeBits l
      have ht1 : (encodeBits l).tail = encodeBits l1 := by simpa [hp1] using tail_encodeBits l
      have s1 : step tm192 ⟨some 1, ⟨0, encodeBits l, encodeBits r⟩⟩ =
          some ⟨some 2, ⟨toBit b1, encodeBits l1, ListBlank.cons 0 (encodeBits r)⟩⟩ := by
        simp [tm192_step_move, tm192, Tape.write, Tape.move, hh1, ht1]
      cases b1
      · rcases hp2 : popB l1 with ⟨b2, l2⟩
        have hh2 : (encodeBits l1).head = toBit b2 := by simpa [hp2] using head_encodeBits l1
        have ht2 : (encodeBits l1).tail = encodeBits l2 := by simpa [hp2] using tail_encodeBits l1
        have s2 : step tm192 ⟨some 2, ⟨0, encodeBits l1, ListBlank.cons 0 (encodeBits r)⟩⟩ =
            some ⟨some 0, ⟨toBit b2, encodeBits l2,
              ListBlank.cons 1 (ListBlank.cons 0 (encodeBits r))⟩⟩ := by
          simp [tm192_step_move, tm192, Tape.write, Tape.move, hh2, ht2]
        cases b2
        · simp only [stepAtomic, hp1, hp2, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          have s3 : step tm192 ⟨some 0, ⟨0, encodeBits l2,
              ListBlank.cons 1 (ListBlank.cons 0 (encodeBits r))⟩⟩ =
              some ⟨some 1, ⟨1, ListBlank.cons 1 (encodeBits l2),
                ListBlank.cons 0 (encodeBits r)⟩⟩ := by
            simp [tm192_step_move, tm192, Tape.write, Tape.move,
              ListBlank.head_cons, ListBlank.tail_cons]
          exact step_ms s1 (step_ms s2 (step_ms s3 rfl))
        · rcases hp3 : popB l2 with ⟨c, l3⟩
          have hh3 : (encodeBits l2).head = toBit c := by simpa [hp3] using head_encodeBits l2
          have ht3 : (encodeBits l2).tail = encodeBits l3 := by simpa [hp3] using tail_encodeBits l2
          simp only [stepAtomic, hp1, hp2, hp3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by omega, ?_⟩
          have s3 : step tm192 ⟨some 0, ⟨1, encodeBits l2,
              ListBlank.cons 1 (ListBlank.cons 0 (encodeBits r))⟩⟩ =
              some ⟨some 1, ⟨toBit c, encodeBits l3,
                ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (encodeBits r)))⟩⟩ := by
            simp [tm192_step_move, tm192, Tape.write, Tape.move, hh3, ht3]
          exact step_ms s1 (step_ms s2 (step_ms s3 rfl))
      · rcases hp2 : popB l1 with ⟨c, l2⟩
        have hh2 : (encodeBits l1).head = toBit c := by simpa [hp2] using head_encodeBits l1
        have ht2 : (encodeBits l1).tail = encodeBits l2 := by simpa [hp2] using tail_encodeBits l1
        simp only [stepAtomic, hp1, hp2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 : step tm192 ⟨some 2, ⟨1, encodeBits l1, ListBlank.cons 0 (encodeBits r)⟩⟩ =
            some ⟨some 1, ⟨toBit c, encodeBits l2,
              ListBlank.cons 1 (ListBlank.cons 0 (encodeBits r))⟩⟩ := by
          simp [tm192_step_move, tm192, Tape.write, Tape.move, hh2, ht2]
        exact step_ms s1 (step_ms s2 rfl)
    · rcases hp1 : popB r with ⟨c, r1⟩
      have hh1 : (encodeBits r).head = toBit c := by simpa [hp1] using head_encodeBits r
      have ht1 : (encodeBits r).tail = encodeBits r1 := by simpa [hp1] using tail_encodeBits r
      simp only [stepAtomic, hp1, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have s1 : step tm192 ⟨some 1, ⟨1, encodeBits l, encodeBits r⟩⟩ =
          some ⟨some 3, ⟨toBit c, ListBlank.cons 0 (encodeBits l), encodeBits r1⟩⟩ := by
        simp [tm192_step_move, tm192, Tape.write, Tape.move, hh1, ht1]
      exact step_ms s1 rfl
  · cases hd
    · rcases hp1 : popB r with ⟨c, r1⟩
      have hh1 : (encodeBits r).head = toBit c := by simpa [hp1] using head_encodeBits r
      have ht1 : (encodeBits r).tail = encodeBits r1 := by simpa [hp1] using tail_encodeBits r
      simp only [stepAtomic, hp1, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have s1 : step tm192 ⟨some 3, ⟨0, encodeBits l, encodeBits r⟩⟩ =
          some ⟨some 4, ⟨toBit c, ListBlank.cons 0 (encodeBits l), encodeBits r1⟩⟩ := by
        simp [tm192_step_move, tm192, Tape.write, Tape.move, hh1, ht1]
      exact step_ms s1 rfl
    · simp [stepAtomic] at h
  · cases hd
    · rcases hp1 : popB r with ⟨b1, r1⟩
      have hh1 : (encodeBits r).head = toBit b1 := by simpa [hp1] using head_encodeBits r
      have ht1 : (encodeBits r).tail = encodeBits r1 := by simpa [hp1] using tail_encodeBits r
      rcases hp2 : popB r1 with ⟨c, r2⟩
      have hh2 : (encodeBits r1).head = toBit c := by simpa [hp2] using head_encodeBits r1
      have ht2 : (encodeBits r1).tail = encodeBits r2 := by simpa [hp2] using tail_encodeBits r1
      have s1 : step tm192 ⟨some 4, ⟨0, encodeBits l, encodeBits r⟩⟩ =
          some ⟨some 5, ⟨toBit b1, ListBlank.cons 0 (encodeBits l), encodeBits r1⟩⟩ := by
        simp [tm192_step_move, tm192, Tape.write, Tape.move, hh1, ht1]
      cases b1
      · simp only [stepAtomic, hp1, hp2, Bool.not_false, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 : step tm192 ⟨some 5, ⟨0, ListBlank.cons 0 (encodeBits l), encodeBits r1⟩⟩ =
            some ⟨some 1, ⟨toBit c, ListBlank.cons 1 (ListBlank.cons 0 (encodeBits l)),
              encodeBits r2⟩⟩ := by
          simp [tm192_step_move, tm192, Tape.write, Tape.move, hh2, ht2]
        exact step_ms s1 (step_ms s2 rfl)
      · simp only [stepAtomic, hp1, hp2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        have s2 : step tm192 ⟨some 5, ⟨1, ListBlank.cons 0 (encodeBits l), encodeBits r1⟩⟩ =
            some ⟨some 4, ⟨toBit c, ListBlank.cons 1 (ListBlank.cons 0 (encodeBits l)),
              encodeBits r2⟩⟩ := by
          simp [tm192_step_move, tm192, Tape.write, Tape.move, hh2, ht2]
        exact step_ms s1 (step_ms s2 rfl)
    · rcases hp1 : popB r with ⟨c, r1⟩
      have hh1 : (encodeBits r).head = toBit c := by simpa [hp1] using head_encodeBits r
      have ht1 : (encodeBits r).tail = encodeBits r1 := by simpa [hp1] using tail_encodeBits r
      simp only [stepAtomic, hp1, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      have s1 : step tm192 ⟨some 4, ⟨1, encodeBits l, encodeBits r⟩⟩ =
          some ⟨some 3, ⟨toBit c, ListBlank.cons 1 (encodeBits l), encodeBits r1⟩⟩ := by
        simp [tm192_step_move, tm192, Tape.write, Tape.move, hh1, ht1]
      exact step_ms s1 rfl

theorem stepAtomic_reachesPlus {s s' : HState192} {dt : ℕ}
    (h : stepAtomic s = some (s', dt)) :
    (enc192 s) [tm192]⊢⁺ enc192 s' := by
  have ⟨hpos, hm⟩ := stepAtomic_sound s s' dt h
  exact ⟨dt, hpos, hm⟩

theorem door_step_isNone (l r : List Bool) :
    (step tm192 (enc192 ⟨.mD, true, l, r⟩)).isNone = true := rfl

/-! ## Direct `List.rec` Multi-Step Sweep Lemma -/

def repTF : List Bool → List Bool
  | [] => []
  | _ :: xs => true :: false :: repTF xs

private theorem repTF_append_pair (ys r : List Bool) :
    repTF ys ++ (true :: false :: r) = true :: false :: (repTF ys ++ r) := by
  induction ys with
  | nil => rfl
  | cons _ ys ih => simp only [repTF, List.cons_append, ih]

def splitTF : List Bool → List Bool × List Bool
  | true :: false :: rest =>
    let p := splitTF rest
    (true :: p.1, p.2)
  | rest => ([], rest)

private theorem splitTF_eq : ∀ l : List Bool, repTF (splitTF l).1 ++ (splitTF l).2 = l
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: _ :: _ => rfl
  | true :: true :: _ => rfl
  | true :: false :: rest => by
    simp only [splitTF, repTF, List.cons_append, splitTF_eq rest]

def startsWithTF : List Bool → Bool
  | true :: false :: _ => true
  | _ => false

private theorem splitTF_head : ∀ l : List Bool, startsWithTF (splitTF l).2 = false
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: _ :: _ => rfl
  | true :: true :: _ => rfl
  | true :: false :: rest => splitTF_head rest

theorem sweep_B0_10_list (xs : List Bool) (l r : List Bool) :
    (enc192 ⟨.mB, false, repTF xs ++ l, r⟩) [tm192]⊢*
      enc192 ⟨.mB, false, l, repTF xs ++ r⟩ := by
  induction xs generalizing r with
  | nil => exact ReachesStar.refl _ _
  | cons _ xs ih =>
    have h1 : (enc192 ⟨.mB, false, true :: false :: (repTF xs ++ l), r⟩) [tm192]⊢⁺
        enc192 ⟨.mB, false, repTF xs ++ l, true :: false :: r⟩ :=
      stepAtomic_reachesPlus (dt := 2) rfl
    have h2 : (enc192 ⟨.mB, false, repTF xs ++ l, true :: false :: r⟩) [tm192]⊢*
        enc192 ⟨.mB, false, l, repTF xs ++ (true :: false :: r)⟩ :=
      ih (true :: false :: r)
    rw [repTF_append_pair xs r] at h2
    exact stepPlus_stepStar (stepPlus_stepStar_stepPlus h1 h2)

/-! ## Exact 1-Step `noDoubleOne` and Density Invariant `D_ok` -/

def hasTwoOnes : List Bool → Bool
  | [] => false
  | [_] => false
  | true :: true :: _ => true
  | _ :: b :: bs => hasTwoOnes (b :: bs)

def noDoubleOne (xs : List Bool) : Prop :=
  hasTwoOnes xs = false

private theorem noDoubleOne_cons_false {xs : List Bool} (h : noDoubleOne xs) :
    noDoubleOne (false :: xs) := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> exact h

private theorem noDoubleOne_cons_true_false {xs : List Bool} (h : noDoubleOne xs) :
    noDoubleOne (true :: false :: xs) :=
  noDoubleOne_cons_false h

private theorem noDoubleOne_tail {b : Bool} {xs : List Bool} (h : noDoubleOne (b :: xs)) :
    noDoubleOne xs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    cases b <;> cases c <;> simp [noDoubleOne, hasTwoOnes] at h ⊢ <;> exact h

theorem stepAtomic_preserves_noDoubleOne {s s' : HState192} {dt : ℕ}
    (h : stepAtomic s = some (s', dt)) (hr : noDoubleOne s.r) :
    noDoubleOne s'.r := by
  rcases s with ⟨m, hd, l, r⟩
  cases m
  · cases hd
    · rcases hp1 : popB l with ⟨b1, l1⟩
      cases b1
      · rcases hp2 : popB l1 with ⟨b2, l2⟩
        cases b2
        · simp only [stepAtomic, hp1, hp2, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact noDoubleOne_cons_false hr
        · rcases hp3 : popB l2 with ⟨c, l3⟩
          simp only [stepAtomic, hp1, hp2, hp3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact noDoubleOne_cons_false (noDoubleOne_cons_true_false hr)
      · rcases hp2 : popB l1 with ⟨c, l2⟩
        simp only [stepAtomic, hp1, hp2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact noDoubleOne_cons_true_false hr
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact hr
      | cons c r1 =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact noDoubleOne_tail hr
  · cases hd
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact hr
      | cons c r1 =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact noDoubleOne_tail hr
    · simp [stepAtomic] at h
  · cases hd
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact hr
      | cons b1 r1 =>
        cases r1 with
        | nil =>
          cases b1 <;> simp only [stepAtomic, popB, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl
        | cons c r2 =>
          cases b1 <;> simp only [stepAtomic, popB, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;>
            exact noDoubleOne_tail (noDoubleOne_tail hr)
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact hr
      | cons c r1 =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact noDoubleOne_tail hr

def ones : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

def pairs11 : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | true :: true :: bs => 1 + pairs11 (true :: bs)
  | _ :: b :: bs => pairs11 (b :: bs)

private theorem pairs11_nil : pairs11 [] = 0 := rfl

private theorem pairs11_cons_false (bs : List Bool) : pairs11 (false :: bs) = pairs11 bs := by
  cases bs with
  | nil => rfl
  | cons b bs' => cases b <;> rfl

private theorem pairs11_cons_true (bs : List Bool) :
    pairs11 (true :: bs) = (match bs with | true :: _ => 1 | _ => 0) + pairs11 bs := by
  cases bs with
  | nil => rfl
  | cons b bs' => cases b <;> simp [pairs11]

def c1 : Mode192 → Bool → ℕ
  | .mB, false => 0
  | .mB, true => 1
  | .mD, false => 1
  | .mD, true => 0
  | .mE, false => 1
  | .mE, true => 2

def phi1 (s : HState192) : ℕ :=
  ones s.l + ones s.r + c1 s.mode s.hd

def bonusD (s : HState192) : ℕ :=
  match s.mode, s.hd with
  | .mB, false =>
    match s.l with
    | true :: _ => 8
    | false :: true :: _ => 8
    | _ => 9
  | .mB, true =>
    match s.r with
    | true :: _ => 9
    | _ => 4
  | .mD, false =>
    match s.r with
    | [] => 5
    | _ => 4
  | .mE, false =>
    match s.r with
    | [] => 6
    | _ => 4
  | .mE, true =>
    match s.l with
    | true :: _ => 0
    | _ => 4
  | .mD, true => 0

def D_ok (s : HState192) : Prop :=
  4 * pairs11 s.l + s.l.length + s.r.length ≤ 5 * phi1 s + bonusD s

def isDoor (s : HState192) : Bool :=
  (s.mode == .mD) && s.hd

theorem stepAtomic_preserves_D {s s' : HState192} {dt : ℕ}
    (h : stepAtomic s = some (s', dt)) (hr : noDoubleOne s.r)
    (hnd : isDoor s' = false) (hd : D_ok s) :
    D_ok s' := by
  rcases s with ⟨m, hd0, l, r⟩
  cases m
  · cases hd0
    · cases l with
      | nil =>
        simp only [stepAtomic, popB, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold D_ok at hd ⊢
        cases r <;>
          simp only [phi1, c1, ones, pairs11, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
          omega
      | cons b1 l1 =>
        cases b1
        · cases l1 with
          | nil =>
            simp only [stepAtomic, popB, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            unfold D_ok at hd ⊢
            cases r <;>
              simp only [phi1, c1, ones, pairs11, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
              omega
          | cons b2 l2 =>
            cases b2
            · simp only [stepAtomic, popB, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              unfold D_ok at hd ⊢
              rcases l2 with _ | ⟨d, l3⟩
              · cases r <;>
                  simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                    bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
                  omega
              · cases d <;> cases r <;>
                  simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true,
                    bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
                  omega
            · cases l2 with
              | nil =>
                simp only [stepAtomic, popB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                unfold D_ok at hd ⊢
                simp only [phi1, c1, ones, pairs11, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                omega
              | cons c l3 =>
                simp only [stepAtomic, popB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                unfold D_ok at hd ⊢
                cases c <;>
                  (cases l3 with
                  | nil =>
                    simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                      bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                    omega
                  | cons d l4 =>
                    cases d
                    · rcases l4 with _ | ⟨e, l5⟩
                      · simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                          bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢; omega
                      · cases e <;>
                          simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true,
                            bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
                    · rcases l4 with _ | ⟨e, l5⟩
                      · simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                          bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢; omega
                      · cases e <;>
                          simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true,
                            bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega)
        · cases l1 with
          | nil =>
            simp only [stepAtomic, popB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            unfold D_ok at hd ⊢
            simp only [phi1, c1, ones, pairs11, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢
            omega
          | cons c l2 =>
            simp only [stepAtomic, popB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            unfold D_ok at hd ⊢
            cases c <;>
              (cases l2 with
              | nil =>
                simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                  bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                omega
              | cons d l3 =>
                cases d
                · rcases l3 with _ | ⟨e, l4⟩
                  · simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                      bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢; omega
                  · cases e <;>
                      simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true,
                        bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
                · rcases l3 with _ | ⟨e, l4⟩
                  · simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_false, pairs11_cons_true,
                      bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢; omega
                  · cases e <;>
                      simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true,
                        bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega)
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold D_ok at hd ⊢
        simp only [phi1, c1, ones, pairs11_cons_false, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        omega
      | cons c r1 =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        cases c
        · unfold D_ok at hd ⊢
          cases r1 <;>
            simp only [phi1, c1, ones, pairs11_cons_false, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
            omega
        · simp [isDoor] at hnd
  · cases hd0
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold D_ok at hd ⊢
        simp only [phi1, c1, ones, pairs11_cons_false, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        omega
      | cons c r1 =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold D_ok at hd ⊢
        cases c <;> cases r1 <;>
          simp only [phi1, c1, ones, pairs11_cons_false, bonusD, List.length, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
          omega
    · simp [stepAtomic] at h
  · cases hd0
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold D_ok at hd ⊢
        simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
          Bool.false_eq_true, ↓reduceIte] at hd ⊢
        omega
      | cons b1 r1 =>
        cases r1 with
        | nil =>
          cases b1 <;> simp only [stepAtomic, popB, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;>
            (unfold D_ok at hd ⊢;
             simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
               Bool.false_eq_true, ↓reduceIte] at hd ⊢; omega)
        | cons c r2 =>
          cases b1
          · simp only [stepAtomic, popB, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            unfold D_ok at hd ⊢
            cases c
            · cases r2 <;>
                simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                  Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
            · rcases r2 with _ | ⟨d, r3⟩
              · simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                  Bool.false_eq_true, ↓reduceIte] at hd ⊢; omega
              · cases d <;>
                  simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                    Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
          · cases c
            · simp only [stepAtomic, popB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              unfold D_ok at hd ⊢
              cases r2 <;>
                simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                  Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
            · exfalso
              simp [noDoubleOne, hasTwoOnes] at hr
    · cases r with
      | nil =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold D_ok at hd ⊢
        cases l with
        | nil =>
          simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_true, bonusD, List.length,
            ↓reduceIte] at hd ⊢
          omega
        | cons b lb =>
          cases b
          · simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
              Bool.false_eq_true, ↓reduceIte] at hd ⊢
            omega
          · rcases lb with _ | ⟨d, lb2⟩
            · simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_true, bonusD, List.length,
                ↓reduceIte] at hd ⊢; omega
            · cases d <;>
                simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                  Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
      | cons c r1 =>
        simp only [stepAtomic, popB, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        cases c
        · unfold D_ok at hd ⊢
          cases l with
          | nil =>
            cases r1 <;>
              simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_true, bonusD, List.length,
                Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
          | cons b lb =>
            cases b
            · cases r1 <;>
                simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                  Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
            · rcases lb with _ | ⟨d, lb2⟩
              · cases r1 <;>
                  simp only [phi1, c1, ones, pairs11_nil, pairs11_cons_true, bonusD, List.length,
                    Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
              · cases d <;> cases r1 <;>
                  simp only [phi1, c1, ones, pairs11_cons_false, pairs11_cons_true, bonusD, List.length,
                    Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega
        · simp [isDoor] at hnd

/-! ## Zero-Bonus 3-Layer Interior Lyapunov and 2-Mode Extremity Closure -/

def momL : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then bs.length else 0) + momL bs

def idxSumR : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs + idxSumR bs

def M_mom (s : HState192) : ℕ :=
  momL s.l + s.l.length * ones s.r + idxSumR s.r + c1 s.mode s.hd * s.l.length

private theorem ones_le_length : ∀ xs : List Bool, ones xs ≤ xs.length
  | [] => Nat.le_refl 0
  | false :: xs => by
    have ih := ones_le_length xs
    simp only [ones, Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons]
    omega
  | true :: xs => by
    have ih := ones_le_length xs
    simp only [ones, ↓reduceIte, List.length_cons]
    omega

private theorem momL_le : ∀ xs : List Bool, momL xs ≤ xs.length * ones xs
  | [] => Nat.le_refl 0
  | false :: xs => by
    have ih := momL_le xs
    simp only [momL, ones, Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons]
    nlinarith
  | true :: xs => by
    have ih := momL_le xs
    simp only [momL, ones, ↓reduceIte, List.length_cons]
    nlinarith

private theorem idxSumR_le : ∀ xs : List Bool, idxSumR xs ≤ xs.length * ones xs
  | [] => Nat.le_refl 0
  | false :: xs => by
    have ih := idxSumR_le xs
    simp only [idxSumR, ones, Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons]
    nlinarith
  | true :: xs => by
    have ih := idxSumR_le xs
    simp only [idxSumR, ones, ↓reduceIte, List.length_cons]
    nlinarith

private theorem phi1_le (s : HState192) : phi1 s ≤ s.l.length + s.r.length + 2 := by
  have hl := ones_le_length s.l
  have hr := ones_le_length s.r
  have hc : c1 s.mode s.hd ≤ 2 := by cases s.mode <;> cases s.hd <;> decide
  unfold phi1; omega

private theorem M_mom_le (s : HState192) :
    M_mom s ≤ (s.l.length + s.r.length) * (s.l.length + s.r.length + 2) := by
  have hml := momL_le s.l
  have hmr := idxSumR_le s.r
  have hp := phi1_le s
  unfold M_mom phi1 at *
  nlinarith

def isInterior (s : HState192) : Bool :=
  match s.mode, s.hd with
  | .mB, false =>
    match s.l with
    | true :: _ :: _ => true
    | false :: false :: _ => true
    | false :: true :: _ :: _ => true
    | _ => false
  | .mB, true => !s.r.isEmpty
  | .mD, false => !s.r.isEmpty
  | .mD, true => false
  | .mE, false =>
    match s.r with
    | _ :: _ :: _ => true
    | _ => false
  | .mE, true => !s.r.isEmpty

private theorem interior_step_lyap {s : HState192} (hint : isInterior s = true)
    (hnot_tf : s.mode = .mB → s.hd = false → s.l.head? ≠ some true) :
    ∃ s' dt, stepAtomic s = some (s', dt) ∧
      s'.l.length + s'.r.length = s.l.length + s.r.length ∧
      (isDoor s' = true ∨
        phi1 s < phi1 s' ∨
        (phi1 s' = phi1 s ∧ M_mom s < M_mom s')) := by
  rcases s with ⟨m, hd0, l, r⟩
  cases m
  · cases hd0
    · rcases l with _ | ⟨b1, _ | ⟨b2, l2⟩⟩
      · simp [isInterior] at hint
      · simp [isInterior] at hint
      · cases b1
        · cases b2
          · refine ⟨⟨.mB, true, true :: l2, false :: r⟩, 3, rfl, by simp; omega, Or.inr (Or.inl ?_)⟩
            simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
          · rcases l2 with _ | ⟨c, l3⟩
            · simp [isInterior] at hint
            · refine ⟨⟨.mB, c, l3, false :: true :: false :: r⟩, 3, rfl, by simp; omega, ?_⟩
              cases c
              · refine Or.inr (Or.inr ⟨?_, ?_⟩)
                · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
                    Bool.false_eq_true, ↓reduceIte]
                  nlinarith
              · refine Or.inr (Or.inr ⟨?_, ?_⟩)
                · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
                    Bool.false_eq_true, ↓reduceIte]
                  nlinarith
        · exact absurd rfl (hnot_tf rfl rfl)
    · rcases r with _ | ⟨c, r1⟩
      · simp [isInterior] at hint
      · refine ⟨⟨.mD, c, false :: l, r1⟩, 1, rfl, by simp; omega, ?_⟩
        cases c
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
              Bool.false_eq_true, ↓reduceIte]
            nlinarith
        · exact Or.inl rfl
  · cases hd0
    · rcases r with _ | ⟨c, r1⟩
      · simp [isInterior] at hint
      · refine ⟨⟨.mE, c, false :: l, r1⟩, 1, rfl, by simp; omega, ?_⟩
        cases c
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
              Bool.false_eq_true, ↓reduceIte]
            nlinarith
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
              Bool.false_eq_true, ↓reduceIte]
            nlinarith
    · simp [isInterior] at hint
  · cases hd0
    · rcases r with _ | ⟨b1, _ | ⟨c, r2⟩⟩
      · simp [isInterior] at hint
      · simp [isInterior] at hint
      · cases b1
        · refine ⟨⟨.mB, c, true :: false :: l, r2⟩, 2, rfl, by simp; omega, ?_⟩
          cases c
          · refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
                Bool.false_eq_true, ↓reduceIte]
              nlinarith
          · refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
                Bool.false_eq_true, ↓reduceIte]
              nlinarith
        · refine ⟨⟨.mE, c, true :: false :: l, r2⟩, 2, rfl, by simp; omega, ?_⟩
          cases c
          · refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
                Bool.false_eq_true, ↓reduceIte]
              nlinarith
          · refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
                Bool.false_eq_true, ↓reduceIte]
              nlinarith
    · rcases r with _ | ⟨c, r1⟩
      · simp [isInterior] at hint
      · refine ⟨⟨.mD, c, true :: l, r1⟩, 1, rfl, by simp; omega, ?_⟩
        cases c
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · simp only [phi1, c1, ones, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
              Bool.false_eq_true, ↓reduceIte]
            nlinarith
        · exact Or.inl rfl

def mkML (r : List Bool) : HState192 := ⟨.mD, false, [false, true], r⟩
def mkMR (l : List Bool) : HState192 := ⟨.mB, false, l, []⟩

def ValidExt (s : HState192) : Prop :=
  noDoubleOne s.r ∧ D_ok s ∧ ((∃ r, s = mkML r) ∨ (∃ l, s = mkMR l))

private theorem boundary_to_ext {s : HState192} (hnb : isInterior s = false)
    (hr : noDoubleOne s.r) (hd : D_ok s) :
    ∃ cfg', ((enc192 s) [tm192]⊢* cfg') ∧
      ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true) := by
  have step_star_2 : ∀ {a b c : HState192} {d1 d2 : ℕ},
      stepAtomic a = some (b, d1) → stepAtomic b = some (c, d2) →
      (enc192 a) [tm192]⊢* enc192 c := fun h1 h2 =>
    stepPlus_stepStar (stepPlus_trans (stepAtomic_reachesPlus h1) (stepAtomic_reachesPlus h2))
  have step_star_3 : ∀ {a b c d : HState192} {d1 d2 d3 : ℕ},
      stepAtomic a = some (b, d1) → stepAtomic b = some (c, d2) → stepAtomic c = some (d, d3) →
      (enc192 a) [tm192]⊢* enc192 d := fun h1 h2 h3 =>
    stepPlus_stepStar (stepPlus_trans (stepAtomic_reachesPlus h1)
      (stepPlus_trans (stepAtomic_reachesPlus h2) (stepAtomic_reachesPlus h3)))
  rcases s with ⟨m, hd0, l, r⟩
  cases m
  · cases hd0
    · rcases l with _ | ⟨b1, _ | ⟨b2, l2⟩⟩
      · -- B0 [] r -> 2 steps -> mkML r
        have h1 : stepAtomic ⟨.mB, false, [], r⟩ = some (⟨.mB, true, [true], false :: r⟩, 3) := rfl
        have h2 : stepAtomic ⟨.mB, true, [true], false :: r⟩ = some (mkML r, 1) := rfl
        have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
        have hd1 := stepAtomic_preserves_D h1 hr rfl hd
        have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
        have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
        exact ⟨enc192 (mkML r), step_star_2 h1 h2, Or.inl ⟨mkML r, ⟨hr2, hd2, Or.inl ⟨r, rfl⟩⟩, rfl⟩⟩
      · cases b1
        · -- B0 [false] r -> 2 steps -> mkML r
          have h1 : stepAtomic ⟨.mB, false, [false], r⟩ = some (⟨.mB, true, [true], false :: r⟩, 3) := rfl
          have h2 : stepAtomic ⟨.mB, true, [true], false :: r⟩ = some (mkML r, 1) := rfl
          have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
          have hd1 := stepAtomic_preserves_D h1 hr rfl hd
          have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
          have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
          exact ⟨enc192 (mkML r), step_star_2 h1 h2, Or.inl ⟨mkML r, ⟨hr2, hd2, Or.inl ⟨r, rfl⟩⟩, rfl⟩⟩
        · -- B0 [true] r -> 3 steps -> mkML (true :: false :: r)
          have h1 : stepAtomic ⟨.mB, false, [true], r⟩ = some (⟨.mB, false, [], true :: false :: r⟩, 2) := rfl
          have h2 : stepAtomic ⟨.mB, false, [], true :: false :: r⟩ = some (⟨.mB, true, [true], false :: true :: false :: r⟩, 3) := rfl
          have h3 : stepAtomic ⟨.mB, true, [true], false :: true :: false :: r⟩ = some (mkML (true :: false :: r), 1) := rfl
          have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
          have hd1 := stepAtomic_preserves_D h1 hr rfl hd
          have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
          have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
          have hr3 := stepAtomic_preserves_noDoubleOne h3 hr2
          have hd3 := stepAtomic_preserves_D h3 hr2 rfl hd2
          exact ⟨enc192 (mkML (true :: false :: r)), step_star_3 h1 h2 h3,
            Or.inl ⟨mkML (true :: false :: r), ⟨hr3, hd3, Or.inl ⟨true :: false :: r, rfl⟩⟩, rfl⟩⟩
      · cases b1
        · cases b2
          · simp [isInterior] at hnb
          · cases l2 with
            | nil =>
              have h1 : stepAtomic ⟨.mB, false, [false, true], r⟩ = some (⟨.mB, false, [], false :: true :: false :: r⟩, 3) := rfl
              have h2 : stepAtomic ⟨.mB, false, [], false :: true :: false :: r⟩ = some (⟨.mB, true, [true], false :: false :: true :: false :: r⟩, 3) := rfl
              have h3 : stepAtomic ⟨.mB, true, [true], false :: false :: true :: false :: r⟩ = some (mkML (false :: true :: false :: r), 1) := rfl
              have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
              have hd1 := stepAtomic_preserves_D h1 hr rfl hd
              have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
              have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
              have hr3 := stepAtomic_preserves_noDoubleOne h3 hr2
              have hd3 := stepAtomic_preserves_D h3 hr2 rfl hd2
              exact ⟨enc192 (mkML (false :: true :: false :: r)), step_star_3 h1 h2 h3,
                Or.inl ⟨mkML (false :: true :: false :: r), ⟨hr3, hd3, Or.inl ⟨false :: true :: false :: r, rfl⟩⟩, rfl⟩⟩
            | cons _ _ => simp [isInterior] at hnb
        · simp [isInterior] at hnb
    · cases r with
      | nil =>
        have h1 : stepAtomic ⟨.mB, true, l, []⟩ = some (⟨.mD, false, false :: l, []⟩, 1) := rfl
        have h2 : stepAtomic ⟨.mD, false, false :: l, []⟩ = some (⟨.mE, false, false :: false :: l, []⟩, 1) := rfl
        have h3 : stepAtomic ⟨.mE, false, false :: false :: l, []⟩ = some (mkMR (true :: false :: false :: false :: l), 2) := rfl
        have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
        have hd1 := stepAtomic_preserves_D h1 hr rfl hd
        have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
        have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
        have hr3 := stepAtomic_preserves_noDoubleOne h3 hr2
        have hd3 := stepAtomic_preserves_D h3 hr2 rfl hd2
        exact ⟨enc192 (mkMR (true :: false :: false :: false :: l)), step_star_3 h1 h2 h3,
          Or.inl ⟨mkMR (true :: false :: false :: false :: l), ⟨hr3, hd3, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
      | cons _ _ => simp [isInterior] at hnb
  · cases hd0
    · cases r with
      | nil =>
        have h1 : stepAtomic ⟨.mD, false, l, []⟩ = some (⟨.mE, false, false :: l, []⟩, 1) := rfl
        have h2 : stepAtomic ⟨.mE, false, false :: l, []⟩ = some (mkMR (true :: false :: false :: l), 2) := rfl
        have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
        have hd1 := stepAtomic_preserves_D h1 hr rfl hd
        have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
        have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
        exact ⟨enc192 (mkMR (true :: false :: false :: l)), step_star_2 h1 h2,
          Or.inl ⟨mkMR (true :: false :: false :: l), ⟨hr2, hd2, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
      | cons _ _ => simp [isInterior] at hnb
    · exact ⟨enc192 ⟨.mD, true, l, r⟩, ReachesStar.refl _ _, Or.inr (door_step_isNone l r)⟩
  · cases hd0
    · rcases r with _ | ⟨b1, _ | ⟨_, _⟩⟩
      · have h1 : stepAtomic ⟨.mE, false, l, []⟩ = some (mkMR (true :: false :: l), 2) := rfl
        have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
        have hd1 := stepAtomic_preserves_D h1 hr rfl hd
        exact ⟨enc192 (mkMR (true :: false :: l)), stepPlus_stepStar (stepAtomic_reachesPlus h1),
          Or.inl ⟨mkMR (true :: false :: l), ⟨hr1, hd1, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
      · cases b1
        · have h1 : stepAtomic ⟨.mE, false, l, [false]⟩ = some (mkMR (true :: false :: l), 2) := rfl
          have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
          have hd1 := stepAtomic_preserves_D h1 hr rfl hd
          exact ⟨enc192 (mkMR (true :: false :: l)), stepPlus_stepStar (stepAtomic_reachesPlus h1),
            Or.inl ⟨mkMR (true :: false :: l), ⟨hr1, hd1, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
        · have h1 : stepAtomic ⟨.mE, false, l, [true]⟩ = some (⟨.mE, false, true :: false :: l, []⟩, 2) := rfl
          have h2 : stepAtomic ⟨.mE, false, true :: false :: l, []⟩ = some (mkMR (true :: false :: true :: false :: l), 2) := rfl
          have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
          have hd1 := stepAtomic_preserves_D h1 hr rfl hd
          have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
          have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
          exact ⟨enc192 (mkMR (true :: false :: true :: false :: l)), step_star_2 h1 h2,
            Or.inl ⟨mkMR (true :: false :: true :: false :: l), ⟨hr2, hd2, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
      · simp [isInterior] at hnb
    · cases r with
      | nil =>
        have h1 : stepAtomic ⟨.mE, true, l, []⟩ = some (⟨.mD, false, true :: l, []⟩, 1) := rfl
        have h2 : stepAtomic ⟨.mD, false, true :: l, []⟩ = some (⟨.mE, false, false :: true :: l, []⟩, 1) := rfl
        have h3 : stepAtomic ⟨.mE, false, false :: true :: l, []⟩ = some (mkMR (true :: false :: false :: true :: l), 2) := rfl
        have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
        have hd1 := stepAtomic_preserves_D h1 hr rfl hd
        have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
        have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
        have hr3 := stepAtomic_preserves_noDoubleOne h3 hr2
        have hd3 := stepAtomic_preserves_D h3 hr2 rfl hd2
        exact ⟨enc192 (mkMR (true :: false :: false :: true :: l)), step_star_3 h1 h2 h3,
          Or.inl ⟨mkMR (true :: false :: false :: true :: l), ⟨hr3, hd3, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
      | cons _ _ => simp [isInterior] at hnb

private theorem sweep_B0_10_inv (xs l r : List Bool)
    (hr : noDoubleOne r) (hd : D_ok ⟨.mB, false, repTF xs ++ l, r⟩) :
    noDoubleOne (repTF xs ++ r) ∧
    D_ok ⟨.mB, false, l, repTF xs ++ r⟩ ∧
    l.length + (repTF xs ++ r).length = (repTF xs ++ l).length + r.length ∧
    phi1 ⟨.mB, false, l, repTF xs ++ r⟩ = phi1 ⟨.mB, false, repTF xs ++ l, r⟩ ∧
    M_mom ⟨.mB, false, l, repTF xs ++ r⟩ = M_mom ⟨.mB, false, repTF xs ++ l, r⟩ := by
  induction xs generalizing r with
  | nil => exact ⟨hr, hd, rfl, rfl, rfl⟩
  | cons _ xs ih =>
    have h1 : stepAtomic ⟨.mB, false, true :: false :: (repTF xs ++ l), r⟩ =
        some (⟨.mB, false, repTF xs ++ l, true :: false :: r⟩, 2) := rfl
    have hr1 : noDoubleOne (true :: false :: r) := noDoubleOne_cons_true_false hr
    have hd1 : D_ok ⟨.mB, false, repTF xs ++ l, true :: false :: r⟩ :=
      stepAtomic_preserves_D h1 hr rfl hd
    have ⟨hr2, hd2, hlen2, hphi2, hmom2⟩ := ih (true :: false :: r) hr1 hd1
    rw [repTF_append_pair xs r] at hr2 hd2 hlen2 hphi2 hmom2
    refine ⟨hr2, hd2, ?_, ?_, ?_⟩
    · simp only [repTF, List.cons_append, List.length_cons] at hlen2 ⊢; omega
    · simp only [repTF, List.cons_append, phi1, c1, ones, Bool.false_eq_true, ↓reduceIte] at hphi2 ⊢
      omega
    · have hmom1 : M_mom ⟨.mB, false, repTF xs ++ l, true :: false :: r⟩ =
          M_mom ⟨.mB, false, true :: false :: (repTF xs ++ l), r⟩ := by
        simp only [M_mom, momL, idxSumR, ones, c1, List.length_cons,
          Bool.false_eq_true, ↓reduceIte]
        ring
      exact hmom2.trans hmom1

private theorem interior_terminates (W : ℕ) :
    ∀ (k1 : ℕ), ∀ (k2 : ℕ), ∀ (s : HState192),
      s.l.length + s.r.length = W →
      W + 2 - phi1 s = k1 →
      W * (W + 2) - M_mom s = k2 →
      noDoubleOne s.r → D_ok s →
      ∃ cfg', ((enc192 s) [tm192]⊢* cfg') ∧
        ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true) := by
  intro k1
  induction k1 using Nat.strongRecOn with
  | ind k1 ih1 =>
    intro k2
    induction k2 using Nat.strongRecOn with
    | ind k2 ih2 =>
      intro s hW hk1 hk2 hr hd
      have step_lyap : ∀ (t : HState192),
          (t.mode = .mB → t.hd = false → t.l.head? ≠ some true) →
          t.l.length + t.r.length = W →
          W + 2 - phi1 t = k1 →
          W * (W + 2) - M_mom t = k2 →
          noDoubleOne t.r → D_ok t →
          ∃ cfg', ((enc192 t) [tm192]⊢* cfg') ∧
            ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true) := by
        intro t hnot1 hWt hkt1 hkt2 hrt hdt
        cases hint : isInterior t with
        | false => exact boundary_to_ext hint hrt hdt
        | true =>
          obtain ⟨s', dt, hst, hW', hdec⟩ := interior_step_lyap hint hnot1
          have hplus := stepAtomic_reachesPlus hst
          have hr' := stepAtomic_preserves_noDoubleOne hst hrt
          rcases hdec with hdoor | hphi | ⟨hpeq, hmom⟩
          · rcases s' with ⟨m', hd', l', r'⟩
            cases m' <;> cases hd' <;> simp [isDoor] at hdoor
            exact ⟨enc192 ⟨.mD, true, l', r'⟩, stepPlus_stepStar hplus,
              Or.inr (door_step_isNone l' r')⟩
          · cases hdoor' : isDoor s' with
            | true =>
              rcases s' with ⟨m', hd', l', r'⟩
              cases m' <;> cases hd' <;> simp [isDoor] at hdoor'
              exact ⟨enc192 ⟨.mD, true, l', r'⟩, stepPlus_stepStar hplus,
                Or.inr (door_step_isNone l' r')⟩
            | false =>
              have hd' := stepAtomic_preserves_D hst hrt hdoor' hdt
              have hp' := phi1_le s'
              have hlt1 : W + 2 - phi1 s' < k1 := by omega
              obtain ⟨cfg', hrest, hout⟩ :=
                ih1 (W + 2 - phi1 s') hlt1 (W * (W + 2) - M_mom s') s'
                  (hW'.trans hWt) rfl rfl hr' hd'
              exact ⟨cfg', stepPlus_stepStar (stepPlus_stepStar_stepPlus hplus hrest), hout⟩
          · cases hdoor' : isDoor s' with
            | true =>
              rcases s' with ⟨m', hd', l', r'⟩
              cases m' <;> cases hd' <;> simp [isDoor] at hdoor'
              exact ⟨enc192 ⟨.mD, true, l', r'⟩, stepPlus_stepStar hplus,
                Or.inr (door_step_isNone l' r')⟩
            | false =>
              have hd' := stepAtomic_preserves_D hst hrt hdoor' hdt
              have hm' := M_mom_le s'
              rw [hW'.trans hWt] at hm'
              have hlt2 : W * (W + 2) - M_mom s' < k2 := by omega
              obtain ⟨cfg', hrest, hout⟩ :=
                ih2 (W * (W + 2) - M_mom s') hlt2 s'
                  (hW'.trans hWt) (by omega) rfl hr' hd'
              exact ⟨cfg', stepPlus_stepStar (stepPlus_stepStar_stepPlus hplus hrest), hout⟩
      rcases s with ⟨m, hd0, l, r⟩
      cases m with
      | mB =>
        cases hd0 with
        | false =>
          have hsp := splitTF_eq l
          have hhd := splitTF_head l
          rw [← hsp] at hW hk1 hk2 hd ⊢
          have hsw := sweep_B0_10_list (splitTF l).1 (splitTF l).2 r
          have ⟨hr', hd', hW', hphi', hmom'⟩ :=
            sweep_B0_10_inv (splitTF l).1 (splitTF l).2 r hr hd
          rcases htl : (splitTF l).2 with _ | ⟨b1, l1⟩
          · rw [htl] at hsw hd'
            obtain ⟨cfg', hrest, hout⟩ :=
              boundary_to_ext (s := ⟨.mB, false, [], repTF (splitTF l).1 ++ r⟩) rfl hr' hd'
            exact ⟨cfg', stepStar_trans hsw hrest, hout⟩
          · cases b1 with
            | false =>
              rw [htl] at hsw hd' hW' hphi' hmom' hW hk1 hk2
              obtain ⟨cfg', hrest, hout⟩ :=
                step_lyap ⟨.mB, false, false :: l1, repTF (splitTF l).1 ++ r⟩
                  (fun _ _ => by simp)
                  (hW'.trans hW) (by simpa [hphi'] using hk1) (by simpa [hmom'] using hk2) hr' hd'
              exact ⟨cfg', stepStar_trans hsw hrest, hout⟩
            | true =>
              cases l1 with
              | nil =>
                rw [htl] at hsw hd'
                obtain ⟨cfg', hrest, hout⟩ :=
                  boundary_to_ext (s := ⟨.mB, false, [true], repTF (splitTF l).1 ++ r⟩) rfl hr' hd'
                exact ⟨cfg', stepStar_trans hsw hrest, hout⟩
              | cons b2 l2 =>
                cases b2 with
                | false =>
                  rw [htl] at hhd; simp [startsWithTF] at hhd
                | true =>
                  rw [htl] at hsw
                  have h1 : stepAtomic ⟨.mB, false, true :: true :: l2, repTF (splitTF l).1 ++ r⟩ =
                      some (⟨.mB, true, l2, true :: false :: (repTF (splitTF l).1 ++ r)⟩, 2) := rfl
                  have h2 : stepAtomic ⟨.mB, true, l2, true :: false :: (repTF (splitTF l).1 ++ r)⟩ =
                      some (⟨.mD, true, false :: l2, false :: (repTF (splitTF l).1 ++ r)⟩, 1) := rfl
                  exact ⟨enc192 ⟨.mD, true, false :: l2, false :: (repTF (splitTF l).1 ++ r)⟩,
                    stepStar_trans hsw (stepPlus_stepStar (stepPlus_trans (stepAtomic_reachesPlus h1)
                      (stepAtomic_reachesPlus h2))),
                    Or.inr (door_step_isNone (false :: l2) (false :: (repTF (splitTF l).1 ++ r)))⟩
        | true =>
          exact step_lyap ⟨.mB, true, l, r⟩ (fun _ h => by cases h) hW hk1 hk2 hr hd
      | mD =>
        exact step_lyap ⟨.mD, hd0, l, r⟩ (fun h => by cases h) hW hk1 hk2 hr hd
      | mE =>
        exact step_lyap ⟨.mE, hd0, l, r⟩ (fun h => by cases h) hW hk1 hk2 hr hd

theorem extremity_closed_tm192 (s : HState192) (hs : ValidExt s) :
    ∃ cfg', ((enc192 s) [tm192]⊢⁺ cfg') ∧
      ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true) := by
  rcases s with ⟨m, hd0, l, r⟩
  have ⟨hr, hd, hshape⟩ := hs
  cases m with
  | mD =>
    have ⟨hhd, hl⟩ : hd0 = false ∧ l = [false, true] := by
      rcases hshape with ⟨r', heq⟩ | ⟨l', heq⟩
      · cases heq; exact ⟨rfl, rfl⟩
      · cases heq
    subst hhd; subst hl
    cases r with
    | nil =>
      have h1 : stepAtomic (mkML []) = some (⟨.mE, false, [false, false, true], []⟩, 1) := rfl
      have h2 : stepAtomic ⟨.mE, false, [false, false, true], []⟩ = some (mkMR [true, false, false, false, true], 2) := rfl
      have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
      have hd1 := stepAtomic_preserves_D h1 hr rfl hd
      have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
      have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
      exact ⟨enc192 (mkMR [true, false, false, false, true]),
        stepPlus_trans (stepAtomic_reachesPlus h1) (stepAtomic_reachesPlus h2),
        Or.inl ⟨mkMR [true, false, false, false, true], ⟨hr2, hd2, Or.inr ⟨_, rfl⟩⟩, rfl⟩⟩
    | cons c r1 =>
      have h1 : stepAtomic (mkML (c :: r1)) = some (⟨.mE, c, [false, false, true], r1⟩, 1) := rfl
      have hplus := stepAtomic_reachesPlus h1
      have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
      have hd1 := stepAtomic_preserves_D h1 hr (by cases c <;> rfl) hd
      obtain ⟨cfg', hstar, hout⟩ :=
        interior_terminates (3 + r1.length) _ _ ⟨.mE, c, [false, false, true], r1⟩
          rfl rfl rfl hr1 hd1
      exact ⟨cfg', stepPlus_stepStar_stepPlus hplus hstar, hout⟩
  | mB =>
    have ⟨hhd, hrem⟩ : hd0 = false ∧ r = [] := by
      rcases hshape with ⟨r', heq⟩ | ⟨l', heq⟩
      · cases heq
      · cases heq; exact ⟨rfl, rfl⟩
    subst hhd; subst hrem
    rcases l with _ | ⟨b1, l1⟩
    · have h1 : stepAtomic (mkMR []) = some (⟨.mB, true, [true], [false]⟩, 3) := rfl
      have h2 : stepAtomic ⟨.mB, true, [true], [false]⟩ = some (mkML [], 1) := rfl
      have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
      have hd1 := stepAtomic_preserves_D h1 hr rfl hd
      have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
      have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
      exact ⟨enc192 (mkML []),
        stepPlus_trans (stepAtomic_reachesPlus h1) (stepAtomic_reachesPlus h2),
        Or.inl ⟨mkML [], ⟨hr2, hd2, Or.inl ⟨[], rfl⟩⟩, rfl⟩⟩
    · cases b1 with
      | true =>
        cases l1 with
        | nil =>
          have h1 : stepAtomic (mkMR [true]) = some (⟨.mB, false, [], [true, false]⟩, 2) := rfl
          have hplus := stepAtomic_reachesPlus h1
          have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
          have hd1 := stepAtomic_preserves_D h1 hr rfl hd
          obtain ⟨cfg', hstar, hout⟩ :=
            interior_terminates 2 _ _ ⟨.mB, false, [], [true, false]⟩ rfl rfl rfl hr1 hd1
          exact ⟨cfg', stepPlus_stepStar_stepPlus hplus hstar, hout⟩
        | cons b2 l2 =>
          cases b2 with
          | false =>
            have h1 : stepAtomic (mkMR (true :: false :: l2)) =
                some (⟨.mB, false, l2, [true, false]⟩, 2) := rfl
            have hplus := stepAtomic_reachesPlus h1
            have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
            have hd1 := stepAtomic_preserves_D h1 hr rfl hd
            have hsp := splitTF_eq l2
            rw [← hsp] at hplus hd1 ⊢
            have hsw := sweep_B0_10_list (splitTF l2).1 (splitTF l2).2 [true, false]
            have ⟨hr2, hd2, _, _, _⟩ :=
              sweep_B0_10_inv (splitTF l2).1 (splitTF l2).2 [true, false] hr1 hd1
            obtain ⟨cfg', hstar, hout⟩ :=
              interior_terminates ((splitTF l2).2.length + (repTF (splitTF l2).1 ++ [true, false]).length)
                _ _ ⟨.mB, false, (splitTF l2).2, repTF (splitTF l2).1 ++ [true, false]⟩
                rfl rfl rfl hr2 hd2
            exact ⟨cfg', stepPlus_stepStar_stepPlus hplus (stepStar_trans hsw hstar), hout⟩
          | true =>
            have h1 : stepAtomic (mkMR (true :: true :: l2)) =
                some (⟨.mB, true, l2, [true, false]⟩, 2) := rfl
            have h2 : stepAtomic ⟨.mB, true, l2, [true, false]⟩ =
                some (⟨.mD, true, false :: l2, [false]⟩, 1) := rfl
            exact ⟨enc192 ⟨.mD, true, false :: l2, [false]⟩,
              stepPlus_trans (stepAtomic_reachesPlus h1) (stepAtomic_reachesPlus h2),
              Or.inr (door_step_isNone (false :: l2) [false])⟩
      | false =>
        cases l1 with
        | nil =>
          have h1 : stepAtomic (mkMR [false]) = some (⟨.mB, true, [true], [false]⟩, 3) := rfl
          have h2 : stepAtomic ⟨.mB, true, [true], [false]⟩ = some (mkML [], 1) := rfl
          have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
          have hd1 := stepAtomic_preserves_D h1 hr rfl hd
          have hr2 := stepAtomic_preserves_noDoubleOne h2 hr1
          have hd2 := stepAtomic_preserves_D h2 hr1 rfl hd1
          exact ⟨enc192 (mkML []),
            stepPlus_trans (stepAtomic_reachesPlus h1) (stepAtomic_reachesPlus h2),
            Or.inl ⟨mkML [], ⟨hr2, hd2, Or.inl ⟨[], rfl⟩⟩, rfl⟩⟩
        | cons b2 l2 =>
          cases b2 with
          | false =>
            have h1 : stepAtomic (mkMR (false :: false :: l2)) =
                some (⟨.mB, true, true :: l2, [false]⟩, 3) := rfl
            have hplus := stepAtomic_reachesPlus h1
            have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
            have hd1 := stepAtomic_preserves_D h1 hr rfl hd
            obtain ⟨cfg', hstar, hout⟩ :=
              interior_terminates ((true :: l2).length + 1) _ _ ⟨.mB, true, true :: l2, [false]⟩
                rfl rfl rfl hr1 hd1
            exact ⟨cfg', stepPlus_stepStar_stepPlus hplus hstar, hout⟩
          | true =>
            cases l2 with
            | nil =>
              have h1 : stepAtomic (mkMR [false, true]) =
                  some (⟨.mB, false, [], [false, true, false]⟩, 3) := rfl
              have hplus := stepAtomic_reachesPlus h1
              have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
              have hd1 := stepAtomic_preserves_D h1 hr rfl hd
              obtain ⟨cfg', hstar, hout⟩ :=
                interior_terminates 3 _ _ ⟨.mB, false, [], [false, true, false]⟩
                  rfl rfl rfl hr1 hd1
              exact ⟨cfg', stepPlus_stepStar_stepPlus hplus hstar, hout⟩
            | cons c l3 =>
              have h1 : stepAtomic (mkMR (false :: true :: c :: l3)) =
                  some (⟨.mB, c, l3, [false, true, false]⟩, 3) := rfl
              have hplus := stepAtomic_reachesPlus h1
              have hr1 := stepAtomic_preserves_noDoubleOne h1 hr
              have hd1 := stepAtomic_preserves_D h1 hr (by cases c <;> rfl) hd
              obtain ⟨cfg', hstar, hout⟩ :=
                interior_terminates (l3.length + 3) _ _ ⟨.mB, c, l3, [false, true, false]⟩
                  rfl rfl rfl hr1 hd1
              exact ⟨cfg', stepPlus_stepStar_stepPlus hplus hstar, hout⟩
  | mE =>
    exfalso
    rcases hshape with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-! ## Segmented Half-Tape Representation & Constructive Bilateral `IsNowhereDenseHalf` -/

def bitsToSegs : List Bool → List (SegRegionKind (Fin 2))
  | [] => []
  | b :: bs => [.reg [toBit b] 1, .wordRun (bs.map fun x => ([toBit x], 1))]

theorem bitsToSegs_len_le_three (bs : List Bool) : (bitsToSegs bs).length ≤ 3 := by
  cases bs <;> simp [bitsToSegs]

private theorem list_pow_one (w : List (Fin 2)) : w ^ (1 : ℕ) = w := List.append_nil w

private theorem evalWordRun_bits (bs : List Bool) :
    evalSegRegion (.wordRun (bs.map fun x => ([toBit x], 1))) = bs.map toBit := by
  induction bs with
  | nil => simp [evalSegRegion]
  | cons b bs ih =>
    simp only [List.map_cons, evalSegRegion, list_pow_one, List.singleton_append, ih]

private theorem append_map_toBit (bs : List Bool) :
    (bs.map toBit) +> (default : ListBlank (Fin 2)) = encodeBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, ListBlank.append, encodeBits, pushBits] at ih ⊢
    rw [ih]

theorem evalSegmentedHalf_bitsToSegs (bs : List Bool) :
    evalSegmentedHalf (bitsToSegs bs) = encodeBits bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [bitsToSegs, evalSegmentedHalf, evalSegRegion, list_pow_one, evalWordRun_bits]
    rw [append_map_toBit bs]
    rfl

private def countOnes : List (Fin 2) → ℕ
  | [] => 0
  | x :: xs => (if x = 1 then 1 else 0) + countOnes xs

private theorem countOnes_append (xs ys : List (Fin 2)) :
    countOnes (xs ++ ys) = countOnes xs + countOnes ys := by
  induction xs with
  | nil => simp [countOnes]
  | cons x xs ih => simp [countOnes, ih]; omega

private theorem countOnes_le_length : ∀ xs : List (Fin 2), countOnes xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countOnes_le_length xs
    simp only [countOnes, List.length_cons]
    split <;> omega

private theorem countOnes_map_toBit : ∀ bs : List Bool, countOnes (bs.map toBit) = ones bs
  | [] => rfl
  | false :: bs => by
    simp [List.map_cons, toBit, countOnes, ones, countOnes_map_toBit bs]
  | true :: bs => by
    simp [List.map_cons, toBit, countOnes, ones, countOnes_map_toBit bs]

private theorem countOnes_replicate0 : ∀ n : ℕ, countOnes (List.replicate n (0 : Fin 2)) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate, countOnes, countOnes_replicate0 n]

private theorem countOnes_eq_of_append_default_eq :
    ∀ (xs ys : List (Fin 2)),
      xs +> (default : ListBlank (Fin 2)) = ys +> (default : ListBlank (Fin 2)) →
      countOnes xs = countOnes ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    have h0 : (0 : Fin 2) = y := by
      have := congrArg ListBlank.head h
      simpa [ListBlank.append, ListBlank.head_default, ListBlank.head_cons] using this
    have ht : (default : ListBlank (Fin 2)) = ys +> (default : ListBlank (Fin 2)) := by
      have := congrArg ListBlank.tail h
      simpa [ListBlank.append, ListBlank.tail_default, ListBlank.tail_cons] using this
    subst h0
    have ih := countOnes_eq_of_append_default_eq [] ys ht
    simp only [countOnes] at ih ⊢
    simp [ih]
  | x :: xs, [], h => by
    have h0 : x = (0 : Fin 2) := by
      have := congrArg ListBlank.head h
      simpa [ListBlank.append, ListBlank.head_default, ListBlank.head_cons] using this
    have ht : xs +> (default : ListBlank (Fin 2)) = (default : ListBlank (Fin 2)) := by
      have := congrArg ListBlank.tail h
      simpa [ListBlank.append, ListBlank.tail_default, ListBlank.tail_cons] using this
    subst h0
    have ih := countOnes_eq_of_append_default_eq xs [] ht
    simp only [countOnes] at ih ⊢
    simp [ih]
  | x :: xs, y :: ys, h => by
    have h0 : x = y := by
      have := congrArg ListBlank.head h
      simpa [ListBlank.append, ListBlank.head_cons] using this
    have ht : xs +> (default : ListBlank (Fin 2)) = ys +> (default : ListBlank (Fin 2)) := by
      have := congrArg ListBlank.tail h
      simpa [ListBlank.append, ListBlank.tail_cons] using this
    subst h0
    simp only [countOnes, countOnes_eq_of_append_default_eq xs ys ht]

private theorem nth_append_default_eq_zero_of_ge :
    ∀ (xs : List (Fin 2)) (i : ℕ), xs.length ≤ i →
      (xs +> (default : ListBlank (Fin 2))).nth i = 0
  | [], i, _ => WordRunStack.nth_default i
  | _ :: _, 0, h => by simp at h
  | _ :: xs, i + 1, h => by
    simp only [List.length_cons] at h
    rw [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons]
    exact nth_append_default_eq_zero_of_ge xs i (by omega)

private theorem nth_append_default_lt :
    ∀ (xs : List (Fin 2)) (i : ℕ) (hi : i < xs.length),
      (xs +> (default : ListBlank (Fin 2))).nth i = xs[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by
    rw [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]; rfl
  | _ :: xs, i + 1, hi => by
    rw [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons]
    exact nth_append_default_lt xs i (Nat.lt_of_succ_lt_succ hi)

theorem isNowhereDenseHalf_of_bits_density {S : Type} (Valid : S → Prop)
    (getBits : S → List Bool)
    (hbound : ∀ s, Valid s → (getBits s).length ≤ 5 * ones (getBits s) + 14) :
    IsNowhereDenseHalf Valid (fun s => bitsToSegs (getBits s)) := by
  intro s _ n
  let pref : List (Fin 2) := WordRunStack.takeBlank n (evalSegmentedHalf (bitsToSegs (getBits s)))
  let v : List (Fin 2) := List.replicate (5 * n + 20) (0 : Fin 2) ++ [1]
  let bad : ListBlank (Fin 2) := (pref ++ v) +> default
  refine ⟨bad, ?_, ?_⟩
  · intro i hi
    exact WordRunStack.nth_takeBlank_append_of_lt n _ v default i hi
  · intro s' hs' heq
    dsimp only at heq
    rw [evalSegmentedHalf_bitsToSegs, ← append_map_toBit] at heq
    have hplen : pref.length = n := WordRunStack.takeBlank_length n _
    have hvlen : v.length = 5 * n + 21 := by simp [v]
    have hidx_lt : n + (5 * n + 20) < (pref ++ v).length := by
      simp [List.length_append, hplen, hvlen]
    have hbad1 : bad.nth (n + (5 * n + 20)) = 1 := by
      dsimp only [bad]
      rw [nth_append_default_lt (pref ++ v) (n + (5 * n + 20)) hidx_lt]
      have hge : pref.length ≤ n + (5 * n + 20) := by omega
      rw [List.getElem_append_right hge]
      have hsub : n + (5 * n + 20) - pref.length = 5 * n + 20 := by omega
      simp [v, hsub]
    have hco_bad : countOnes (pref ++ v) ≤ n + 1 := by
      rw [countOnes_append]
      have hp : countOnes pref ≤ n := by
        have := countOnes_le_length pref; omega
      have hv : countOnes v = 1 := by
        simp [v, countOnes_append, countOnes_replicate0, countOnes]
      omega
    have hco_eq : ones (getBits s') = countOnes (pref ++ v) := by
      rw [← countOnes_map_toBit]
      exact countOnes_eq_of_append_default_eq _ _ heq
    have hlen_bound : (getBits s').length ≤ 5 * n + 19 := by
      have hb := hbound s' hs'
      omega
    have hge_len : ((getBits s').map toBit).length ≤ n + (5 * n + 20) := by
      simp only [List.length_map]; omega
    have hzero : (((getBits s').map toBit) +> (default : ListBlank (Fin 2))).nth (n + (5 * n + 20)) = 0 :=
      nth_append_default_eq_zero_of_ge _ _ hge_len
    rw [heq] at hzero
    rw [hbad1] at hzero
    exact absurd hzero (by decide)

theorem validExt_l_density {s : HState192} (hs : ValidExt s) :
    (match s with | ⟨.mB, false, l, []⟩ => l | _ => []).length ≤
      5 * ones (match s with | ⟨.mB, false, l, []⟩ => l | _ => []) + 14 := by
  rcases hs with ⟨_, hd, ⟨r, rfl⟩ | ⟨l, rfl⟩⟩
  · simp [mkML, ones]
  · unfold D_ok mkMR at hd
    have hbon : bonusD { mode := .mB, hd := false, l := l, r := [] } ≤ 9 := by
      rcases l with _ | ⟨b1, _ | ⟨b2, l2⟩⟩ <;> (try cases b1) <;> (try cases b2) <;> simp [bonusD]
    simp only [mkMR, phi1, c1, ones, List.length_nil] at hd ⊢
    omega

theorem validExt_r_density {s : HState192} (hs : ValidExt s) :
    (match s with | ⟨.mD, false, [false, true], r⟩ => r | _ => []).length ≤
      5 * ones (match s with | ⟨.mD, false, [false, true], r⟩ => r | _ => []) + 14 := by
  rcases hs with ⟨_, hd, ⟨r, rfl⟩ | ⟨l, rfl⟩⟩
  · unfold D_ok mkML at hd
    have hbon : bonusD { mode := .mD, hd := false, l := [false, true], r := r } ≤ 5 := by
      cases r <;> simp [bonusD]
    simp only [mkML, phi1, c1, ones, pairs11, List.length_cons, List.length_nil,
      Bool.false_eq_true, ↓reduceIte] at hd ⊢
    omega
  · simp [mkMR, ones]

/-! ## Blank-Tape Entry for `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` (12 raw steps) -/

def s0_192 : HState192 := mkMR [true, false, false, true, false, false, true]

theorem valid_s0_192 : ValidExt s0_192 :=
  ⟨rfl, by
    simp only [D_ok, s0_192, mkMR, phi1, c1, ones, pairs11, bonusD, List.length,
      Bool.false_eq_true, ↓reduceIte]
    omega,
   Or.inr ⟨[true, false, false, true, false, false, true], rfl⟩⟩

theorem entry_192_to_start :
    multiStep tm192 (init []) 1 = some (enc192 ⟨.mB, false, [true], []⟩) := by
  change step tm192 ⟨some 0, ⟨0, default, default⟩⟩ =
    some ⟨some 1, ⟨0, ListBlank.cons 1 default, default⟩⟩
  simp [tm192_step_move, tm192, Tape.write, Tape.move,
    BusyBeaver.default_head, BusyBeaver.default_tail]

theorem entry_192 :
    (init ([] : List (Fin 2))) [tm192]⊢⁺ enc192 s0_192 := by
  have h0 : (init ([] : List (Fin 2))) [tm192]⊢⁺ enc192 ⟨.mB, false, [true], []⟩ :=
    ⟨1, by omega, entry_192_to_start⟩
  have h1 : (enc192 ⟨.mB, false, [true], []⟩) [tm192]⊢⁺ enc192 ⟨.mB, false, [], [true, false]⟩ :=
    stepAtomic_reachesPlus (dt := 2) rfl
  have h2 : (enc192 ⟨.mB, false, [], [true, false]⟩) [tm192]⊢⁺ enc192 ⟨.mB, true, [true], [false, true, false]⟩ :=
    stepAtomic_reachesPlus (dt := 3) rfl
  have h3 : (enc192 ⟨.mB, true, [true], [false, true, false]⟩) [tm192]⊢⁺ enc192 ⟨.mD, false, [false, true], [true, false]⟩ :=
    stepAtomic_reachesPlus (dt := 1) rfl
  have h4 : (enc192 ⟨.mD, false, [false, true], [true, false]⟩) [tm192]⊢⁺ enc192 ⟨.mE, true, [false, false, true], [false]⟩ :=
    stepAtomic_reachesPlus (dt := 1) rfl
  have h5 : (enc192 ⟨.mE, true, [false, false, true], [false]⟩) [tm192]⊢⁺ enc192 ⟨.mD, false, [true, false, false, true], []⟩ :=
    stepAtomic_reachesPlus (dt := 1) rfl
  have h6 : (enc192 ⟨.mD, false, [true, false, false, true], []⟩) [tm192]⊢⁺ enc192 ⟨.mE, false, [false, true, false, false, true], []⟩ :=
    stepAtomic_reachesPlus (dt := 1) rfl
  have h7 : (enc192 ⟨.mE, false, [false, true, false, false, true], []⟩) [tm192]⊢⁺ enc192 s0_192 :=
    stepAtomic_reachesPlus (dt := 2) rfl
  exact stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6 h7))))))

end BusyBeaver.M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE
