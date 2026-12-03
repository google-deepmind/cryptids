/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.ZFHullTaut

/-!
# Hull infrastructure I: ND helpers, singletons, pairs (`Cryptids.Semantics.Zf173.ZFHullBase`)

All lemmas are stated "in general position" (explicit variable names + distinctness hypotheses)
for an arbitrary context `Γ`, and proved in the empty context then weakened.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- Hygiene side-condition discharger (substitution / binder / freeness computations). -/
scoped syntax "hyg" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

scoped macro_rules
  | `(tactic| hyg) => `(tactic| hyg [])
  | `(tactic| hyg [$xs,*]) => `(tactic| (simp (disch := omega) only [FOFormula.subst,
      FOFormula.hasBound, FOFormula.hasFree, FOFormula.usesVar, natEq, ite_eq_left, ite_eq_right,
        ↓reduceIte,
      Bool.or_false, Bool.false_or, Bool.or_self, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_self, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, true_and, and_self,
      implies_true, Bool.true_or, Bool.or_true, Bool.not_eq_true', Bool.false_eq_true, $xs,*]))

namespace H

variable {Γ : List FOFormula}

theorem mp {φ ψ : FOFormula} (h : ND ZFAx Γ (.imp φ ψ)) (a : ND ZFAx Γ φ) : ND ZFAx Γ ψ :=
  .impE h a

theorem mp2 {φ₁ φ₂ ψ : FOFormula} (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ ψ))) (a : ND ZFAx Γ φ₁)
    (b : ND ZFAx Γ φ₂) : ND ZFAx Γ ψ :=
  .impE (.impE h a) b

theorem mp3 {φ₁ φ₂ φ₃ ψ : FOFormula} (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ ψ))))
    (a : ND ZFAx Γ φ₁) (b : ND ZFAx Γ φ₂) (c : ND ZFAx Γ φ₃) : ND ZFAx Γ ψ :=
  .impE (.impE (.impE h a) b) c

theorem mp4 {φ₁ φ₂ φ₃ φ₄ ψ : FOFormula}
    (h : ND ZFAx Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ ψ)))))
    (a : ND ZFAx Γ φ₁) (b : ND ZFAx Γ φ₂) (c : ND ZFAx Γ φ₃) (d : ND ZFAx Γ φ₄) :
    ND ZFAx Γ ψ :=
  .impE (.impE (.impE (.impE h a) b) c) d

/-- `∀`-elimination with the substituted formula given explicitly. -/
theorem allE' {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (d : ND ZFAx Γ (.all x φ)) :
    ND ZFAx Γ ψ :=
  heq ▸ ND.allE hbx hby d

/-- `∃`-introduction with the substituted formula given explicitly. -/
theorem exI' {x y : Nat} {φ ψ : FOFormula} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (d : ND ZFAx Γ ψ) :
    ND ZFAx Γ (.ex x φ) :=
  ND.exI hbx hby (heq ▸ d)

/-- `∃`-elimination (witness variable kept, must be fresh for context and goal). -/
theorem exE {x : Nat} {φ θ : FOFormula} (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (hθ : θ.hasFree x = false) (dex : ND ZFAx Γ (.ex x φ)) (dbody : ND ZFAx (φ :: Γ) θ) :
    ND ZFAx Γ θ :=
  ND.exE_free hΓ hθ dex dbody

/-- `∀`-introduction (variable must not be free in the context). -/
theorem allI {x : Nat} {φ : FOFormula} (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (d : ND ZFAx Γ φ) : ND ZFAx Γ (.all x φ) :=
  ND.allI_free hΓ d

/-- Monotonicity of `∀` under a closed implication. -/
theorem allMono (x : Nat) {φ ψ : FOFormula} (h : ND ZFAx [] (.imp φ ψ))
    (d : ND ZFAx Γ (.all x φ)) : ND ZFAx Γ (.all x ψ) :=
  .impE (.impE .allDist (ND.weakenNil (.allI (fun _ hm => nomatch hm) h))) d

/-- Monotonicity of `∃` under a closed implication. -/
theorem exMono (x : Nat) {φ ψ : FOFormula} (h : ND ZFAx [] (.imp φ ψ))
    (d : ND ZFAx Γ (.ex x φ)) : ND ZFAx Γ (.ex x ψ) := by
  have hc : ND ZFAx [] (.imp (.not ψ) (.not φ)) :=
    .impI (.impI (ND.notE ND.hyp1 (.impE (ND.weaken1 (ND.weaken1 h)) ND.hyp0)))
  have h2 : ND ZFAx (FOFormula.all x (.not ψ) :: Γ) (.all x (.not φ)) := allMono x hc ND.hyp0
  exact ND.notI (ND.notE (ND.weaken1 d) h2)

/-- Closed-context version of an iff gives `∀`-congruence. -/
theorem allIff (x : Nat) {φ ψ : FOFormula} (h : ND ZFAx [] (.iff φ ψ)) :
    ND ZFAx Γ (.iff (.all x φ) (.all x ψ)) :=
  ND.iffI (.impI (allMono x (ND.iffEL h) ND.hyp0)) (.impI (allMono x (ND.iffER h) ND.hyp0))

theorem exIff (x : Nat) {φ ψ : FOFormula} (h : ND ZFAx [] (.iff φ ψ)) :
    ND ZFAx Γ (.iff (.ex x φ) (.ex x ψ)) :=
  ND.iffI (.impI (exMono x (ND.iffEL h) ND.hyp0)) (.impI (exMono x (ND.iffER h) ND.hyp0))

theorem ofNil {φ : FOFormula} (d : ND ZFAx [] φ) : ND ZFAx Γ φ := ND.weakenNil d

end H

/-! ## Set-theoretic macros (explicit binder parameters) -/

/-- `s = {x}` (binder `z`). -/
def fSing (s x z : Nat) : FOFormula := .all z (.iff (.mem z s) (.eq z x))

/-- `s = {x, y}` (binder `z`). -/
def fUPair (s x y z : Nat) : FOFormula := .all z (.iff (.mem z s) (.or (.eq z x) (.eq z y)))

/-- `e = ∅` (binder `z`). -/
def fEmpty (e z : Nat) : FOFormula := .all z (.not (.mem z e))

/-- Kuratowski pair `q = ⟨a, b⟩ = {{a}, {a, b}}` (binders `t, z`). -/
def fKP (q a b t z : Nat) : FOFormula :=
  .all t (.iff (.mem t q) (.or (fSing t a z) (fUPair t a b z)))

/-- `⟨a, b⟩ ∈ g` (binders `q, t, z`). -/
def fKPm (g a b q t z : Nat) : FOFormula := .ex q (.and (.mem q g) (fKP q a b t z))

namespace H

theorem singEx (kB : BasicSetsKit) (Γ : List FOFormula) (s x z : Nat) (h1 : s ≠ x) (h2 : s ≠
    z) (h3 : z ≠ x) :
    ND ZFAx Γ (.ex s (fSing s x z)) := by
  have hp := kB.pair [] s x x z h1 h1 h2 h3 h3
  refine ofNil (exMono s ?_ hp)
  exact .impI (allMono z (by taut) ND.hyp0)

end H

end ConjectureMachines.Semantics.Zf173
