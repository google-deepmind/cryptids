/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf157.Worlds

/-!
# The frame of the worlds

Each index `d` relates a world to the worlds that contain every code it quantifies at `d`.  The
quantifier axiom makes these relations symmetric and gives the truth lemma for quantified
codes.
-/

@[expose] public section

noncomputable section

namespace ConjectureMachines.Semantics.PA.Zf157

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

variable {M : Type} [PAStructure M] [PAModel M]

local notation "A" => PAM M
local notation "cI" => cIA (PAM M)
local notation "cQ" => cQA (PAM M)
local notation "cM" => cMA (PAM M)
local notation "cE" => cEA (PAM M)
local notation "cF" => cFA (PAM M)

open ConjectureMachines.Zf157.Arith (IA QA MA EA DA NA A16A RawRules)

local notation "I" => IA
local notation "Q" => QA
local notation "F" => (DA : PAM M)
local notation "N" => NA

variable {P : PAM M → Prop}

/-- The relation of the index `d`. -/
def acc (d : PAM M) (w v : World P) : Prop := ∀ p, w.has (Q d p) → v.has p

theorem World.a16 (r : RawRules P) (w : World P) {a d h : PAM M}
    (h1 : w.has (Q d (I (I (Q d h) a) a))) (h2 : ¬ w.has (Q d a)) : w.has h :=
  w.mp (w.mp (w.thm (r.a16 a d h)) h1) ((tN r w _).mpr h2)

theorem box_back (r : RawRules P) (d h : PAM M) (w : World P)
    (hn : ¬ w.has (Q d (N (Q d h)))) : w.has h := by
  refine World.a16 r w (a := N (Q d h)) ?_ hn
  refine w.thm (r.gen d (rawValid r fun z => ?_))
  rw [tI r, tI r, tN r]
  exact fun f g => f g g

theorem box_mono (r : RawRules P) (d : PAM M) {x y : PAM M} (e : P (I x y)) (w : World P)
    (hx : w.has (Q d x)) : w.has (Q d y) := by
  by_contra hy
  have h : w.has (N (Q d x)) := by
    refine World.a16 r w (a := y) (h := N (Q d x)) ?_ hy
    refine w.thm (r.gen d (rawValid r fun z => ?_))
    rw [tI r, tI r]
    intro f
    by_cases k : z.has (Q d (N (Q d x)))
    · exact f k
    · exact z.mp (z.thm e) (box_back r d x z k)
  exact (tN r w _).mp h hx

theorem box_mp (r : RawRules P) (d : PAM M) {x y : PAM M} (w : World P)
    (f : w.has (Q d (I x y))) (hx : w.has (Q d x)) : w.has (Q d y) := by
  by_contra hy
  have h : w.has (N (Q d x)) := by
    refine World.a16 r w (a := y) (h := N (Q d x)) ?_ hy
    refine box_mono r d (rawValid r fun z => ?_) w f
    rw [tI r, tI r, tI r, tI r]
    intro e g
    by_cases k : z.has (Q d (N (Q d x)))
    · exact g k
    · exact e (box_back r d x z k)
  exact (tN r w _).mp h hx

theorem acc_symm (r : RawRules P) {d : PAM M} {w v : World P} (h : acc d w v) : acc d v w :=
  fun p hp => box_back r d p w fun n => (tN r v _).mp (h _ n) hp

/-- Truth of a quantified code. -/
theorem tQ (r : RawRules P) (d p : PAM M) (w : World P) :
    w.has (Q d p) ↔ ∀ v, acc d w v → v.has p := by
  refine ⟨fun h v a => a p h, fun h => ?_⟩
  have k : Der P {n | w.has (Q d n)} p := by
    by_contra n
    obtain ⟨z, hz, b⟩ := falsify r n
    exact b (h z hz)
  clear h
  induction k with
  | thm h => exact w.thm (r.gen d h)
  | hyp h => exact h
  | mp _ _ f a => exact box_mp r d w f a

/-! ## Defined connectives -/

/-- Possibility at the index `d`. -/
def Dia (d p : PAM M) : PAM M := N (Q d (N p))

/-- Conjunction. -/
def And (p q : PAM M) : PAM M := N (I p (N q))

theorem tDia (r : RawRules P) (w : World P) (d p : PAM M) :
    w.has (Dia d p) ↔ ∃ v, acc d w v ∧ v.has p := by
  unfold Dia
  rw [tN r, tQ r]
  constructor
  · intro h
    by_contra k
    exact h fun v a => (tN r v p).mpr fun hp => k ⟨v, a, hp⟩
  · rintro ⟨v, a, hp⟩ h
    exact (tN r v p).mp (h v a) hp

theorem tAnd (r : RawRules P) (w : World P) (p q : PAM M) :
    w.has (And p q) ↔ w.has p ∧ w.has q := by
  unfold And
  rw [tN r, tI r, tN r]
  tauto

/-- Every code has an equivalent code above any bound. -/
theorem rich (r : RawRules P) (p n : PAM M) :
    ∃ z, n < z ∧ ∀ w : World P, w.has z ↔ w.has p := by
  refine ⟨I (I n n) p, lt_trans (lt_I_left n n) (lt_I_left _ _), fun w => ?_⟩
  rw [tI r, tI r]
  exact ⟨fun h => h id, fun h _ => h⟩

end ConjectureMachines.Semantics.PA.Zf157
