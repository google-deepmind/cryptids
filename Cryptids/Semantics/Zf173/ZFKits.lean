/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.NDToZF

/-!
# Direction-2 Interface Kit (`Cryptids.Semantics.Zf173.ZFKits`)

Shared macro definitions and `Prop`-valued statement interfaces for the
`CGB2Inconsistent → ZFInconsistent` direction:

* `ZFBasicSets1.lean`–`ZFBasicSets3.lean` prove `BasicSetsKit` (`ExtStmt`, `SepStmt`, `RepStmt`,
  ...)
* `ZFStages.lean` proves `StagesKit` (`WFShiftStmt`, `WFElemStmt`, `CollWFStmt`, ...)
* `ZFHull.lean` proves `HullWFStmt`
* `CGB2ToZFFinal.lean` proves `CGB2Inconsistent → ZFInconsistent` from the above.

## Variable regime (`K`-regime)
A macro taking a *binder base* `K` uses only bound variables in `[K, K + 4]`; all of its free
arguments must be `< K`. Therefore substituting one free variable `< K` by another variable `< K`
(or by any variable `≥ K + 5`) never captures.
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines
open ConjectureMachines.Zf173.Logic

/-! ## 1. `K`-Regime Set-Theoretic Macros -/

/-- `a ⊆ b` with binder `K`. -/
def fSub (K a b : Nat) : FOFormula := .all K (.imp (.mem K a) (.mem K b))

/-- `RegOn(h)`: every nonempty subset `A ⊆ h` has an `∈`-minimal element (binders `K..K+2`). -/
def fRegOn (K h : Nat) : FOFormula :=
  .all K (.imp (.and (fSub (K + 1) K h) (.ex (K + 1) (.mem (K + 1) K)))
    (.ex (K + 1) (.and (.mem (K + 1) K)
      (.all (K + 2) (.imp (.mem (K + 2) K) (.not (.mem (K + 2) (K + 1))))))))

/-- `IsHier(h) := RegOn(h) ∧ ∀ S ∈ h, ∀ x, (x ∈ S ↔ ∃ T, T ∈ h ∧ T ∈ S ∧ x ⊆ T)`
(binders `K..K+3`). Each `S ∈ h` is the cumulative stage `⋃_{T ∈ h ∩ S} 𝒫(T)`. -/
def fIsHier (K h : Nat) : FOFormula :=
  .and (fRegOn K h)
    (.all K (.imp (.mem K h) (.all (K + 1) (.iff (.mem (K + 1) K)
      (.ex (K + 2) (.and (.mem (K + 2) h) (.and (.mem (K + 2) K) (fSub (K + 3) (K + 1) (K +
        2)))))))))

/-- `WF(x) := ∃ H, IsHier(H) ∧ ∃ S, S ∈ H ∧ x ∈ S` (binders `K..K+4`, requires `x < K`). -/
def fWF (K x : Nat) : FOFormula :=
  .ex K (.and (fIsHier (K + 1) K) (.ex (K + 1) (.and (.mem (K + 1) K) (.mem x (K + 1)))))

/-! ## 2. `BasicSets` Statements (proved in `ZFBasicSets1`–`3`, Foundation-free `ND ZFAx`) -/

/-- Extensionality in general position. -/
def ExtStmt : Prop :=
  ∀ (Γ : List FOFormula) (a b z : Nat), z ≠ a → z ≠ b →
    ND ZFAx Γ (.imp (.all z (.iff (.mem z a) (.mem z b))) (.eq a b))

/-- Separation in general position: `∃ b, ∀ z, z ∈ b ↔ z ∈ a ∧ φ`. -/
def SepStmt : Prop :=
  ∀ (Γ : List FOFormula) (a b z : Nat) (φ : FOFormula),
    a ≠ b → a ≠ z → b ≠ z → φ.usesVar b = false → φ.hasBound z = false →
    ND ZFAx Γ (.ex b (.all z (.iff (.mem z b) (.and (.mem z a) φ))))

/-- Replacement (O'Rear form) in general position. -/
def RepStmt : Prop :=
  ∀ (Γ : List FOFormula) (a b x y z : Nat) (R : FOFormula),
    a ≠ b → a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → x ≠ y → x ≠ z → y ≠ z →
    R.usesVar b = false → R.usesVar y = false → R.hasBound x = false → R.hasBound z = false →
    ND ZFAx Γ (.imp
      (.all x (.ex y (.all z (.imp R (.eq z y)))))
      (.ex b (.all z (.iff (.mem z b) (.ex x (.and (.mem x a) R))))))

/-- Exact power set in general position: `∃ p, ∀ z, z ∈ p ↔ ∀ t, t ∈ z → t ∈ a`. -/
def PowStmt : Prop :=
  ∀ (Γ : List FOFormula) (a p z t : Nat),
    a ≠ p → a ≠ z → a ≠ t → p ≠ z → p ≠ t → z ≠ t →
    ND ZFAx Γ (.ex p (.all z (.iff (.mem z p) (.all t (.imp (.mem t z) (.mem t a))))))

/-- Exact union in general position: `∃ u, ∀ z, z ∈ u ↔ ∃ y, z ∈ y ∧ y ∈ a`. -/
def UnionStmt : Prop :=
  ∀ (Γ : List FOFormula) (a u z y : Nat),
    a ≠ u → a ≠ z → a ≠ y → u ≠ z → u ≠ y → z ≠ y →
    ND ZFAx Γ (.ex u (.all z (.iff (.mem z u) (.ex y (.and (.mem z y) (.mem y a))))))

/-- Empty set: `∃ e, ∀ z, ¬ z ∈ e`. -/
def EmptyStmt : Prop :=
  ∀ (Γ : List FOFormula) (e z : Nat), e ≠ z →
    ND ZFAx Γ (.ex e (.all z (.not (.mem z e))))

/-- Unordered pair: `∃ p, ∀ z, z ∈ p ↔ z = x ∨ z = y`. -/
def PairStmt : Prop :=
  ∀ (Γ : List FOFormula) (p x y z : Nat),
    p ≠ x → p ≠ y → p ≠ z → z ≠ x → z ≠ y →
    ND ZFAx Γ (.ex p (.all z (.iff (.mem z p) (.or (.eq z x) (.eq z y)))))

/-- Zermelo infinity in general position:
`∃ w, a ∈ w ∧ ∀ x, x ∈ w → ∃ s, s ∈ w ∧ ∀ z, z ∈ s ↔ z = x`. -/
def InfStmt : Prop :=
  ∀ (Γ : List FOFormula) (a w x s z : Nat),
    a ≠ w → a ≠ x → a ≠ s → a ≠ z → w ≠ x → w ≠ s → w ≠ z → x ≠ s → x ≠ z → s ≠ z →
    ND ZFAx Γ (.ex w (.and (.mem a w)
      (.all x (.imp (.mem x w) (.ex s (.and (.mem s w) (.all z (.iff (.mem z s) (.eq z x)))))))))

/-- Bundle of all `BasicSets` statements. -/
structure BasicSetsKit : Prop where
  ext : ExtStmt
  sep : SepStmt
  rep : RepStmt
  pow : PowStmt
  union : UnionStmt
  empty : EmptyStmt
  pair : PairStmt
  inf : InfStmt

/-! ## 3. `Stages` Statements (proved in `ZFStages.lean` from `BasicSetsKit`) -/

/-- Binder-base independence of `fWF`. -/
def WFShiftStmt : Prop :=
  ∀ (Γ : List FOFormula) (K K' x : Nat), x < K → x < K' →
    ND ZFAx Γ (.iff (fWF K x) (fWF K' x))

/-- Some well-founded set exists. -/
def WFNonemptyStmt : Prop :=
  ∀ (Γ : List FOFormula) (K x : Nat), x < K → ND ZFAx Γ (.ex x (fWF K x))

/-- Well-founded sets are not self-members. -/
def WFNotSelfStmt : Prop :=
  ∀ (Γ : List FOFormula) (K x : Nat), x < K → ND ZFAx Γ (.imp (fWF K x) (.not (.mem x x)))

/-- Elements of well-founded sets are well-founded. -/
def WFElemStmt : Prop :=
  ∀ (Γ : List FOFormula) (K x y : Nat), x < K → y < K → x ≠ y →
    ND ZFAx Γ (.imp (fWF K x) (.imp (.mem y x) (fWF K y)))

/-- Every set all of whose elements are well-founded is well-founded. -/
def WFSetStmt : Prop :=
  ∀ (Γ : List FOFormula) (K c u : Nat), c < K → u < K → c ≠ u →
    ND ZFAx Γ (.imp (.all u (.imp (.mem u c) (fWF K u))) (fWF K c))

/-- Collection relativized to `WF` (Scott's trick over cumulative stages): for every set `X`
and every formula `ψ(p, w)`, some well-founded `W` contains a `WF`-witness `w` of `ψ(p, w)` for
every `p ∈ X` that has one. -/
def CollWFStmt : Prop :=
  ∀ (Γ : List FOFormula) (K X W p w : Nat) (ψ : FOFormula),
    X < K → W < K → p < K → w < K → ψ.freshVar ≤ K →
    X ≠ W → X ≠ p → X ≠ w → W ≠ p → W ≠ w → p ≠ w →
    ψ.usesVar W = false → ψ.usesVar X = false → ψ.hasBound p = false → ψ.hasBound w = false →
    ND ZFAx Γ (.ex W (.and (fWF K W)
      (.all p (.imp (.mem p X)
        (.imp (.ex w (.and (fWF K w) ψ)) (.ex w (.and (.mem w W) ψ)))))))

/-- Canonical minimal witnesses: if `ψ(w)` has a well-founded witness, it has one lying in EVERY
stage (of every hierarchy) that contains some witness (the least witness-stage is unique). -/
def MinWitStmt : Prop :=
  ∀ (Γ : List FOFormula) (K w v H S : Nat) (ψ : FOFormula),
    w < K → v < K → H < K → S < K → ψ.freshVar ≤ K →
    w ≠ v → w ≠ H → w ≠ S → v ≠ H → v ≠ S → H ≠ S →
    ψ.usesVar v = false → ψ.usesVar H = false → ψ.usesVar S = false → ψ.hasBound w = false →
    ND ZFAx Γ (.imp (.ex w (.and (fWF K w) ψ))
      (.ex w (.and (fWF K w) (.and ψ
        (.all H (.imp (fIsHier K H) (.all S (.imp (.mem S H)
          (.imp (.ex v (.and (.mem v S) (ψ.subst w v))) (.mem w S))))))))))

/-- Bundle of all `Stages` statements. -/
structure StagesKit : Prop where
  shift : WFShiftStmt
  nonempty : WFNonemptyStmt
  notSelf : WFNotSelfStmt
  elem : WFElemStmt
  set : WFSetStmt
  coll : CollWFStmt
  minWit : MinWitStmt

/-! ## 4. `HullWFStmt` (proved in `ZFHull.lean` from `BasicSetsKit` + `StagesKit`) -/

/-- `ψ(u, p) := ψ[d := u][h := p]`. -/
def psi2 (ψ : FOFormula) (d h u p : Nat) : FOFormula := (ψ.subst d u).subst h p

/-- The `G_B2` hull, relativized to `WF`, for an arbitrary formula `ψ(d, h)` (`d ≠ h`):
`∃ C, WF(C) ∧ Clos(C) ∧ Seed(C)` where
* `Clos(C) := ∀ u, WF(u) → u ∈ C →
     (∃ p, WF(p) ∧ ψ(u, p)) ∧
     ∀ p, WF(p) → p ⊆ u → (∃ w, WF(w) ∧ ψ(w, p)) → ∃ w, WF(w) ∧ w ∈ C ∧ ψ(w, p)`
* `Seed(C) := (∃ w, WF(w) ∧ ψ(w, h)) → ∃ w, WF(w) ∧ w ∈ C ∧ ψ(w, h)`. -/
def hullClos (K : Nat) (ψ : FOFormula) (d h C u p w : Nat) : FOFormula :=
  .all u (.imp (fWF K u) (.imp (.mem u C)
    (.and (.ex p (.and (fWF K p) (psi2 ψ d h u p)))
      (.all p (.imp (fWF K p) (.imp (fSub K p u)
        (.imp (.ex w (.and (fWF K w) (psi2 ψ d h w p)))
          (.ex w (.and (fWF K w) (.and (.mem w C) (psi2 ψ d h w p)))))))))))

def hullSeed (K : Nat) (ψ : FOFormula) (d C w : Nat) : FOFormula :=
  .imp (.ex w (.and (fWF K w) (ψ.subst d w)))
    (.ex w (.and (fWF K w) (.and (.mem w C) (ψ.subst d w))))

def HullWFStmt : Prop :=
  ∀ (Γ : List FOFormula) (K : Nat) (ψ : FOFormula) (d h C u p w : Nat),
    ψ.freshVar ≤ K → d < K → h < K → C < K → u < K → p < K → w < K →
    d ≠ h → C ≠ d → C ≠ h → C ≠ u → C ≠ p → C ≠ w → u ≠ p → u ≠ w → p ≠ w →
    u ≠ d → u ≠ h → p ≠ d → p ≠ h → w ≠ d → w ≠ h →
    ψ.usesVar C = false → ψ.usesVar u = false → ψ.usesVar p = false → ψ.usesVar w = false →
    ψ.hasBound d = false → ψ.hasBound h = false →
    ND ZFAx Γ (fWF K h) →
    ND ZFAx Γ (.ex C (.and (fWF K C) (.and (hullClos K ψ d h C u p w) (hullSeed K ψ d C w))))

end ConjectureMachines.Semantics.Zf173
