/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.PA.Zf173.HullP.ZFHullTaut

/-!
# Hull infrastructure I: NDP helpers, singletons, pairs
(`Cryptids.Semantics.PA.Zf173.HullP.ZFHullBase`)

All lemmas are stated "in general position" (explicit variable names + distinctness hypotheses)
for an arbitrary context `Γ`, and proved in the empty context then weakened.
-/


@[expose] public section

namespace ConjectureMachines.Semantics.PA.Zf173.HullP

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-- Hygiene side-condition discharger (substitution / binder / freeness computations). -/
scoped syntax "hyg" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

scoped macro_rules
  | `(tactic| hyg) => `(tactic| hyg [])
  | `(tactic| hyg [$xs,*]) => `(tactic| (simp (disch := omega) only [FOFormulaP.not, FOFormulaP.or,
      FOFormulaP.and, FOFormulaP.iff, FOFormulaP.ex, FOFormulaP.subst,
      FOFormulaP.hasBound, FOFormulaP.hasFree, FOFormulaP.usesVar, natEq, ite_eq_left, ite_eq_right,
        ↓reduceIte,
      Bool.or_false, Bool.false_or, Bool.or_self, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_self, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, true_and, and_self,
      implies_true, Bool.true_or, Bool.or_true, Bool.not_eq_true', Bool.false_eq_true, $xs,*]))

namespace H

variable {Γ : List FOFormulaP}

def mp {φ ψ : FOFormulaP} (h : NDP ZFAxP Γ (.imp φ ψ)) (a : NDP ZFAxP Γ φ) : NDP ZFAxP Γ ψ :=
  .impE h a

def mp2 {φ₁ φ₂ ψ : FOFormulaP} (h : NDP ZFAxP Γ (.imp φ₁ (.imp φ₂ ψ))) (a : NDP ZFAxP Γ φ₁)
    (b : NDP ZFAxP Γ φ₂) : NDP ZFAxP Γ ψ :=
  .impE (.impE h a) b

def mp3 {φ₁ φ₂ φ₃ ψ : FOFormulaP} (h : NDP ZFAxP Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ ψ))))
    (a : NDP ZFAxP Γ φ₁) (b : NDP ZFAxP Γ φ₂) (c : NDP ZFAxP Γ φ₃) : NDP ZFAxP Γ ψ :=
  .impE (.impE (.impE h a) b) c

def mp4 {φ₁ φ₂ φ₃ φ₄ ψ : FOFormulaP}
    (h : NDP ZFAxP Γ (.imp φ₁ (.imp φ₂ (.imp φ₃ (.imp φ₄ ψ)))))
    (a : NDP ZFAxP Γ φ₁) (b : NDP ZFAxP Γ φ₂) (c : NDP ZFAxP Γ φ₃) (d : NDP ZFAxP Γ φ₄) :
    NDP ZFAxP Γ ψ :=
  .impE (.impE (.impE (.impE h a) b) c) d

/-- `∀`-elimination with the substituted formula given explicitly. -/
def allE' {x y : Nat} {φ ψ : FOFormulaP} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (d : NDP ZFAxP Γ (.all x φ)) :
    NDP ZFAxP Γ ψ :=
  heq ▸ NDP.allE hbx hby d

/-- `∃`-introduction with the substituted formula given explicitly. -/
def exI' {x y : Nat} {φ ψ : FOFormulaP} (hbx : φ.hasBound x = false)
    (hby : φ.hasBound y = false) (heq : φ.subst x y = ψ) (d : NDP ZFAxP Γ ψ) :
    NDP ZFAxP Γ (.ex x φ) :=
  NDP.exI hbx hby (heq ▸ d)

/-- `∃`-elimination (witness variable kept, must be fresh for context and goal). -/
def exE {x : Nat} {φ θ : FOFormulaP} (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (hθ : θ.hasFree x = false) (dex : NDP ZFAxP Γ (.ex x φ)) (dbody : NDP ZFAxP (φ :: Γ) θ) :
    NDP ZFAxP Γ θ :=
  NDP.exE_free hΓ hθ dex dbody

/-- `∀`-introduction (variable must not be free in the context). -/
def allI {x : Nat} {φ : FOFormulaP} (hΓ : ∀ ψ ∈ Γ, ψ.hasFree x = false)
    (d : NDP ZFAxP Γ φ) : NDP ZFAxP Γ (.all x φ) :=
  NDP.allI_free hΓ d

/-- Monotonicity of `∀` under a closed implication. -/
def allMono (x : Nat) {φ ψ : FOFormulaP} (h : NDP ZFAxP [] (.imp φ ψ))
    (d : NDP ZFAxP Γ (.all x φ)) : NDP ZFAxP Γ (.all x ψ) :=
  .impE (.allDist (NDP.weakenNil (.allI rfl h))) d

/-- Monotonicity of `∃` under a closed implication. -/
def exMono (x : Nat) {φ ψ : FOFormulaP} (h : NDP ZFAxP [] (.imp φ ψ))
    (d : NDP ZFAxP Γ (.ex x φ)) : NDP ZFAxP Γ (.ex x ψ) := by
  have hc : NDP ZFAxP [] (.imp (.not ψ) (.not φ)) :=
    .impI (.impI (NDP.notE NDP.hyp1 (.impE (NDP.weaken1 (NDP.weaken1 h)) NDP.hyp0)))
  have h2 : NDP ZFAxP (FOFormulaP.all x (.not ψ) :: Γ) (.all x (.not φ)) := allMono x hc NDP.hyp0
  exact NDP.notI (NDP.notE (NDP.weaken1 d) h2)

/-- Closed-context version of an iff gives `∀`-congruence. -/
def allIff (x : Nat) {φ ψ : FOFormulaP} (h : NDP ZFAxP [] (.iff φ ψ)) :
    NDP ZFAxP Γ (.iff (.all x φ) (.all x ψ)) :=
  NDP.iffI (.impI (allMono x (NDP.iffEL h) NDP.hyp0)) (.impI (allMono x (NDP.iffER h) NDP.hyp0))

def exIff (x : Nat) {φ ψ : FOFormulaP} (h : NDP ZFAxP [] (.iff φ ψ)) :
    NDP ZFAxP Γ (.iff (.ex x φ) (.ex x ψ)) :=
  NDP.iffI (.impI (exMono x (NDP.iffEL h) NDP.hyp0)) (.impI (exMono x (NDP.iffER h) NDP.hyp0))

def ofNil {φ : FOFormulaP} (d : NDP ZFAxP [] φ) : NDP ZFAxP Γ φ := NDP.weakenNil d

end H

/-! ## Set-theoretic macros (explicit binder parameters) -/

/-- `s = {x}` (binder `z`). -/
def fSing (s x z : Nat) : FOFormulaP := .all z (.iff (.mem z s) (.eq z x))

/-- `s = {x, y}` (binder `z`). -/
def fUPair (s x y z : Nat) : FOFormulaP := .all z (.iff (.mem z s) (.or (.eq z x) (.eq z y)))

/-- `e = ∅` (binder `z`). -/
def fEmpty (e z : Nat) : FOFormulaP := .all z (.not (.mem z e))

/-- Kuratowski pair `q = ⟨a, b⟩ = {{a}, {a, b}}` (binders `t, z`). -/
def fKP (q a b t z : Nat) : FOFormulaP :=
  .all t (.iff (.mem t q) (.or (fSing t a z) (fUPair t a b z)))

/-- `⟨a, b⟩ ∈ g` (binders `q, t, z`). -/
def fKPm (g a b q t z : Nat) : FOFormulaP := .ex q (.and (.mem q g) (fKP q a b t z))

namespace H

def singEx (kB : BasicSetsKitP) (Γ : List FOFormulaP) (s x z : Nat) (h1 : s ≠ x) (h2 : s ≠
    z) (h3 : z ≠ x) :
    NDP ZFAxP Γ (.ex s (fSing s x z)) := by
  have hp := kB.pair [] s x x z h1 h1 h2 h3 h3
  refine ofNil (exMono s ?_ hp)
  exact .impI (allMono z (by taut) NDP.hyp0)

end H

end ConjectureMachines.Semantics.PA.Zf173.HullP
