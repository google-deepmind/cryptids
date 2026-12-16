/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ErdosTernary14

/-!
# Native tape and reachability support for the 13-state Collatz machine

These are wrappers around this repository's `Cfg`, canonical `ListBlank`,
`StateTransition.Reaches`, and `ErdosTernary15.nSteps`. No alternative Turing
machine semantics or external proof framework is introduced.
-/

@[expose] public section

namespace ConjectureMachines.WeakCollatz13

open StateTransition
open ErdosTernary15 (nSteps nSteps_reaches nSteps_bind_eq reaches_imp_nSteps)

abbrev weakCollatz13 : Machine 13 2 := Machines.weakCollatz13
abbrev Strm := ListBlank (Fin 2)
abbrev blank : Strm := ErdosTernary15.B0
abbrev ones := ErdosTernary14.ones

scoped infixr:67 " ::: " => ListBlank.cons

theorem cons_blank : (0 : Fin 2) ::: blank = blank := ErdosTernary15.B0_cons_zero
theorem tl_blank : blank.tail = blank := rfl
theorem ones_zero (s : Strm) : ones 0 s = s := rfl
theorem ones_succ (n : Nat) (s : Strm) : ones (n + 1) s = 1 ::: ones n s := rfl
theorem ones_succ' (n : Nat) (s : Strm) : ones (n + 1) s = ones n (1 ::: s) :=
  ErdosTernary14.ones_succ' n s
theorem ones_add (a b : Nat) (s : Strm) : ones a (ones b s) = ones (a + b) s :=
  (ErdosTernary14.ones_add a b s).symm

/-- The right half includes the scanned cell. -/
def cfgR (q : Fin 13) (L R : Strm) : Cfg 13 2 := ⟨q, Tape.mk' L R⟩

/-- The left half includes the scanned cell. -/
def cfgL (q : Fin 13) (L R : Strm) : Cfg 13 2 := ⟨q, ErdosTernary15.Tape.mkL L R⟩

theorem cfgL_cons (q : Fin 13) (b : Fin 2) (L R : Strm) :
    cfgL q (b ::: L) R = cfgR q L (b ::: R) := by
  simp only [cfgL, cfgR, ErdosTernary15.Tape.mkL_cons, ErdosTernary15.Tape.mk'_cons]

theorem cfgL_blank (q : Fin 13) (R : Strm) :
    cfgL q blank R = cfgR q blank (0 ::: R) := by
  simp only [cfgL, cfgR, ErdosTernary15.Tape.mk'_cons]
  rfl

/-- Native zero-or-more-step reachability. -/
abbrev Rch := Reaches (step weakCollatz13)

/-- Native positive-step reachability, retaining a finite execution witness. -/
def Rch1 (a b : Cfg 13 2) : Prop :=
  ∃ k : Nat, nSteps weakCollatz13 (k + 1) a = some b

theorem Rch.tr {a b c : Cfg 13 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  h₁.trans h₂

theorem Rch.refl (c : Cfg 13 2) : Rch c c := Relation.ReflTransGen.refl

theorem Rch1.reach {a b : Cfg 13 2} (h : Rch1 a b) : Rch a b := by
  obtain ⟨k, hk⟩ := h
  exact nSteps_reaches hk

theorem Rch1.of_step {a b : Cfg 13 2} (h : step weakCollatz13 a = some b) : Rch1 a b :=
  ⟨0, ErdosTernary15.step_one h⟩

theorem Rch1.trans_reach {a b c : Cfg 13 2} (h₁ : Rch1 a b) (h₂ : Rch b c) :
    Rch1 a c := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨j, hj⟩ := reaches_imp_nSteps h₂
  refine ⟨k + j, ?_⟩
  simpa only [Nat.add_right_comm k 1 j] using nSteps_bind_eq hk hj

theorem Rch1.tr {a b c : Cfg 13 2} (h₁ : Rch1 a b) (h₂ : Rch1 b c) : Rch1 a c :=
  h₁.trans_reach h₂.reach

/-- Reach a native configuration whose transition is undefined. -/
def HaltAt (c : Cfg 13 2) : Prop :=
  ∃ d : Cfg 13 2, Rch c d ∧ step weakCollatz13 d = none

theorem HaltAt.back {a b : Cfg 13 2} (hab : Rch a b) (h : HaltAt b) : HaltAt a := by
  obtain ⟨d, hbd, hd⟩ := h
  exact ⟨d, hab.trans hbd, hd⟩

theorem HaltAt.halts {c : Cfg 13 2} (h : HaltAt c) :
    (eval (step weakCollatz13) c).Dom := by
  obtain ⟨d, hcd, hd⟩ := h
  exact Part.dom_iff_mem.mpr ⟨d, mem_eval'.mpr ⟨hcd, hd⟩⟩

/-- One right move in the inclusive-half-tape notation. -/
theorem stepR1 {q q' : Fin 13} {L R : Strm} {w : Fin 2}
    (h : weakCollatz13.transition q R.head = some (w, .right, q')) :
    Rch1 (cfgR q L R) (cfgR q' (w ::: L) R.tail) := by
  apply Rch1.of_step
  simp only [cfgR, step, Tape.mk', h, Option.map_some, Tape.write, Tape.move]

theorem sR {q q' : Fin 13} {L R : Strm} {b w : Fin 2}
    (h : weakCollatz13.transition q b = some (w, .right, q')) :
    Rch (cfgR q L (b ::: R)) (cfgR q' (w ::: L) R) := by
  have hr := stepR1 (L := L) (R := b ::: R) (by simpa only [ListBlank.head_cons] using h)
  simpa only [ListBlank.tail_cons] using hr.reach

theorem sL {q q' : Fin 13} {L R : Strm} {b w : Fin 2}
    (h : weakCollatz13.transition q b = some (w, .left, q')) :
    Rch (cfgR q L (b ::: R)) (cfgL q' L (w ::: R)) := by
  apply Rch1.reach
  apply Rch1.of_step
  simp only [cfgR, cfgL, ErdosTernary15.Tape.mk'_cons, step, h,
    Option.map_some, Tape.write, Tape.move, ErdosTernary15.Tape.mkL]

theorem scanR {q : Fin 13}
    (h : weakCollatz13.transition q 1 = some (1, .right, q))
    (n : Nat) (L R : Strm) :
    Rch (cfgR q L (ones n R)) (cfgR q (ones n L) R) := by
  induction n generalizing L with
  | zero => exact Rch.refl _
  | succ n ih =>
    rw [ones_succ]
    refine Rch.tr (sR h) ?_
    simpa only [ones_succ'] using ih (1 ::: L)

theorem scanL {q : Fin 13}
    (h : weakCollatz13.transition q 1 = some (1, .left, q))
    (n : Nat) (L R : Strm) :
    Rch (cfgL q (ones n L) R) (cfgL q L (ones n R)) := by
  induction n generalizing R with
  | zero => exact Rch.refl _
  | succ n ih =>
    rw [ones_succ, cfgL_cons]
    refine Rch.tr (sL h) ?_
    simpa only [ones_succ'] using ih (1 ::: R)

theorem blankR {q : Fin 13} {L : Strm} {X : Cfg 13 2}
    (h : Rch (cfgR q L (0 ::: blank)) X) : Rch (cfgR q L blank) X := by
  rw [cons_blank] at h
  exact h

end ConjectureMachines.WeakCollatz13
