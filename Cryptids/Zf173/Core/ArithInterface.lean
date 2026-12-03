/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Encoding
public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.MachineDef
public import Cryptids.Zf173.Core.VMCorrectness

/-!
# First-Order Arithmetic (`L_arith`, `PA`), Definability Combinators, and TM/RM Arithmetization

This module provides the shared foundation for nonstandard-model `Σ₁` internalization:
1. First-order Peano Arithmetic `L_arith = {0, S, +, *}` and `PA : L_arith.Theory`, plus
   definability combinators (`Definable1`, `Definable2`, `DefinableFun1`, `DefinableFun2`)
   and `PA`-induction / least-number principles for arbitrary definable predicates.
2. Internal arithmetic in any `A ⊨ PA` (standard `ℕ`, nonstandard `PA` models, or `ω^M`
   inside any `M ⊨ ZF`): `<, ≤`, Euclidean `div`/`mod`, Cantor `cPair`/`cUnpair`,
   Gödel's `β`-function + CRT `beta_extend`, and `pow2` via `β`-sequences.
3. First-order `Σ₁` Turing-machine and Register-machine halting predicates (`ArithStepA`,
   `ArithReachesA`, `sigma1Halts`, `ArithRMReaches`, `ArithRMHalts`).
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open FirstOrder FirstOrder.Language
open ZfcIndependentTm
open ZfcIndependentTm.VMCorrectness

/-! ## 1. First-Order Language of Arithmetic `L_arith = {0, S, +, *}` and `PA` -/

/-- Function symbols of first-order Peano arithmetic: `0`, `S`, `+`, `*`. -/
inductive ArithFunc : ℕ → Type
  | zero : ArithFunc 0
  | succ : ArithFunc 1
  | add : ArithFunc 2
  | mul : ArithFunc 2
  deriving DecidableEq

/-- First-order language of Peano arithmetic `L_arith = {0, S, +, *}` (with built-in `=`). -/
def L_arith : Language.{0, 0} where
  Functions := ArithFunc
  Relations _ := Empty

/-- Bound variable `i : Fin n` as an `L_arith`-term. -/
abbrev bvarA {α : Type*} {n : ℕ} (i : Fin n) : L_arith.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Constant `0` as an `L_arith`-term. -/
abbrev tZero {α : Type*} {n : ℕ} : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.zero Fin.elim0

/-- Successor `S t` as an `L_arith`-term. -/
abbrev tSucc {α : Type*} {n : ℕ} (t : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.succ ![t]

/-- Addition `t₁ + t₂` as an `L_arith`-term. -/
abbrev tAdd {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.add ![t₁, t₂]

/-- Multiplication `t₁ * t₂` as an `L_arith`-term. -/
abbrev tMul {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.Term (α ⊕ Fin n) :=
  Term.func ArithFunc.mul ![t₁, t₂]

/-- Standard numeral `S^k(0)` as an `L_arith`-term. -/
def numTerm {α : Type*} {n : ℕ} : ℕ → L_arith.Term (α ⊕ Fin n)
  | 0 => tZero
  | k + 1 => tSucc (numTerm k)

/-- Atomic equality formula `t₁ = t₂` in `L_arith`. -/
abbrev eqFA {α : Type*} {n : ℕ} (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) : L_arith.BoundedFormula α n :=
  t₁.bdEqual t₂

/-- Standard `L_arith`-structure on `ℕ`. -/
instance instArithNat : L_arith.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := Empty.elim r

section ArithOps

variable (A : Type) [L_arith.Structure A]

def zeroA : A := Structure.funMap (L := L_arith) ArithFunc.zero Fin.elim0
def succA (x : A) : A := Structure.funMap (L := L_arith) ArithFunc.succ ![x]
def addA (x y : A) : A := Structure.funMap (L := L_arith) ArithFunc.add ![x, y]
def mulA (x y : A) : A := Structure.funMap (L := L_arith) ArithFunc.mul ![x, y]

def ofNatA : ℕ → A
  | 0 => zeroA A
  | k + 1 => succA A (ofNatA k)

def leA (x y : A) : Prop := ∃ z : A, addA A x z = y
def ltA (x y : A) : Prop := ∃ z : A, addA A x (succA A z) = y

end ArithOps

@[simp] theorem zeroA_nat : zeroA ℕ = 0 := rfl
@[simp] theorem succA_nat (x : ℕ) : succA ℕ x = x + 1 := rfl
@[simp] theorem addA_nat (x y : ℕ) : addA ℕ x y = x + y := rfl
@[simp] theorem mulA_nat (x y : ℕ) : mulA ℕ x y = x * y := rfl
@[simp] theorem ofNatA_nat (k : ℕ) : ofNatA ℕ k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ofNatA, ih]

@[simp] theorem leA_nat (x y : ℕ) : leA ℕ x y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, hz⟩; simp at hz; omega
  · intro h; exact ⟨y - x, by simp; omega⟩

@[simp] theorem ltA_nat (x y : ℕ) : ltA ℕ x y ↔ x < y := by
  constructor
  · rintro ⟨z, hz⟩; simp at hz; omega
  · intro h; exact ⟨y - x - 1, by simp; omega⟩

@[simp] theorem realize_tZero {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (v : α → A) (xs : Fin n → A) :
    (tZero (α := α) (n := n)).realize (Sum.elim v xs) = zeroA A := by
  simp only [zeroA, Term.realize]
  congr 1; funext i; exact Fin.elim0 i

@[simp] theorem realize_tSucc {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tSucc t).realize (Sum.elim v xs) = succA A (t.realize (Sum.elim v xs)) := by
  simp only [succA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl

@[simp] theorem realize_tAdd {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tAdd t₁ t₂).realize (Sum.elim v xs) =
      addA A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [addA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem realize_tMul {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (t₁ t₂ : L_arith.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (tMul t₁ t₂).realize (Sum.elim v xs) =
      mulA A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [mulA, Term.realize]
  congr 1; funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp] theorem realize_numTerm {A : Type} [L_arith.Structure A] {α : Type*} {n : ℕ}
    (k : ℕ) (v : α → A) (xs : Fin n → A) :
    (numTerm (α := α) (n := n) k).realize (Sum.elim v xs) = ofNatA A k := by
  induction k with
  | zero => simp [numTerm, ofNatA]
  | succ k ih => simp [numTerm, ofNatA, ih]

private theorem snoc_last' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) :
    (Fin.snoc xs a : Fin (n + 1) → A) (Fin.last n) = a :=
  @Fin.snoc_last n (fun _ => A) a xs

private theorem snoc_castSucc' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (i : Fin n) :
    (Fin.snoc xs a : Fin (n + 1) → A) i.castSucc = xs i :=
  @Fin.snoc_castSucc n (fun _ => A) a xs i

private theorem snoc_apply' {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (i : Fin (n + 1)) :
    (Fin.snoc xs a : Fin (n + 1) → A) i = if h : i.val < n then xs ⟨i.val, h⟩ else a := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [j.isLt]

private theorem snoc_lt {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (k : ℕ)
    (hk : k < n) (hk1 : k < n + 1 := Nat.lt_succ_of_lt hk) :
    (Fin.snoc xs a : Fin (n + 1) → A) ⟨k, hk1⟩ = xs ⟨k, hk⟩ := by
  simp [snoc_apply', hk]

private theorem snoc_eq {A : Type*} {n : ℕ} (xs : Fin n → A) (a : A) (k : ℕ)
    (hk : k = n) (hk1 : k < n + 1 := hk ▸ Nat.lt_succ_self n) :
    (Fin.snoc xs a : Fin (n + 1) → A) ⟨k, hk1⟩ = a := by
  subst hk; exact snoc_last' xs a

/-- Reindex bound variables of a `BoundedFormula` along `f : Fin m → Fin n`. -/
def reindex {L : Language} {α : Type*} :
    {m n : ℕ} → (Fin m → Fin n) → L.BoundedFormula α m → L.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts => .rel R (fun i => (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ ψ => .imp (reindex f φ) (reindex f ψ)
  | _, n, f, .all φ => .all (reindex (Fin.lastCases (Fin.last n) fun i => (f i).castSucc) φ)

private theorem elim_comp_map {α M : Type*} {m n : ℕ}
    (f : Fin m → Fin n) (v : α → M) (xs : Fin n → M) :
    Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
  funext s; rcases s with _ | _ <;> rfl

theorem realize_reindex {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin n → M) :
    (reindex f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  induction φ generalizing n with
  | falsum => simp [reindex, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp [reindex, BoundedFormula.Realize, Term.realize_relabel, elim_comp_map]
  | rel R ts =>
    simp [reindex, BoundedFormula.Realize, Term.realize_relabel, elim_comp_map]
  | imp φ ψ ih1 ih2 => simp [reindex, ih1, ih2]
  | all φ ih =>
    simp only [reindex, BoundedFormula.realize_all]
    refine forall_congr' fun a => ?_
    rw [ih]
    have heq : Fin.snoc xs a ∘ Fin.lastCases (Fin.last n) (fun i => (f i).castSucc) =
        Fin.snoc (xs ∘ f) a := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [heq]

/-- Axiom `∀ x, S x ≠ 0`. -/
def axSuccNeZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tSucc (bvarA 0)) tZero).not

/-- Axiom `∀ x y, S x = S y → x = y`. -/
def axSuccInj : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (eqFA (tSucc (bvarA 0)) (tSucc (bvarA 1))).imp (eqFA (bvarA 0) (bvarA 1))

/-- Axiom `∀ x, x + 0 = x`. -/
def axAddZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tAdd (bvarA 0) tZero) (bvarA 0))

/-- Axiom `∀ x y, x + S y = S (x + y)`. -/
def axAddSucc : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    eqFA (tAdd (bvarA 0) (tSucc (bvarA 1))) (tSucc (tAdd (bvarA 0) (bvarA 1)))

/-- Axiom `∀ x, x * 0 = 0`. -/
def axMulZero : L_arith.Sentence :=
  BoundedFormula.all (eqFA (tMul (bvarA 0) tZero) tZero)

/-- Axiom `∀ x y, x * S y = x * y + x`. -/
def axMulSucc : L_arith.Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    eqFA (tMul (bvarA 0) (tSucc (bvarA 1))) (tAdd (tMul (bvarA 0) (bvarA 1)) (bvarA 0))

/-- Index map for replacing induction variable `n` with `n + 1` in `axInd`. -/
def indStepIdx (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.lastCases ⟨n + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩)

/-- Induction axiom for `φ(p₀, ..., p_{n-1}, x)`:
`∀ p̄, (∃ z, z = 0 ∧ φ(p̄, z)) → (∀ x, φ(p̄, x) → ∀ y, y = S x → φ(p̄, y)) → ∀ x, φ(p̄, x)`. -/
def axInd {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) : L_arith.Sentence :=
  BoundedFormula.alls <|
    (BoundedFormula.ex (eqFA (bvarA (Fin.last n)) tZero ⊓ φ)).imp <|
    (BoundedFormula.all <| φ.imp <| BoundedFormula.all <|
      (eqFA (bvarA (Fin.last (n + 1))) (tSucc (bvarA ⟨n, by omega⟩))).imp
        (reindex (indStepIdx n) φ)).imp <|
    BoundedFormula.all φ

/-- First-order Peano Arithmetic `PA` as an `L_arith.Theory`. -/
inductive IsPAAxiom : L_arith.Sentence → Prop
  | succNeZero : IsPAAxiom axSuccNeZero
  | succInj : IsPAAxiom axSuccInj
  | addZero : IsPAAxiom axAddZero
  | addSucc : IsPAAxiom axAddSucc
  | mulZero : IsPAAxiom axMulZero
  | mulSucc : IsPAAxiom axMulSucc
  | ind {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) : IsPAAxiom (axInd φ)

def PA : L_arith.Theory := { φ | IsPAAxiom φ }

private theorem realize_axInd_iff {A : Type} [L_arith.Structure A] {n : ℕ}
    (φ : L_arith.BoundedFormula Empty (n + 1)) :
    (A ⊨ axInd φ) ↔
      ∀ ps : Fin n → A,
        φ.Realize default (Fin.snoc ps (zeroA A)) →
        (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) →
        ∀ x : A, φ.Realize default (Fin.snoc ps x) := by
  rw [Sentence.Realize, axInd, BoundedFormula.realize_alls]
  refine forall_congr' fun ps => ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, realize_reindex, eqFA, BoundedFormula.realize_bdEqual, bvarA,
    Term.realize_var, Sum.elim_inr, realize_tZero, realize_tSucc]
  have hbase : (∃ z : A, ((Fin.snoc ps z : Fin (n + 1) → A) (Fin.last n) = zeroA A) ∧
    φ.Realize default (Fin.snoc ps z)) ↔
      φ.Realize default (Fin.snoc ps (zeroA A)) := by
    constructor
    · rintro ⟨z, hz, hφ⟩
      rw [snoc_last'] at hz
      rwa [← hz]
    · intro hφ
      exact ⟨zeroA A, by simp, hφ⟩
  have hstep : (∀ x : A, φ.Realize default (Fin.snoc ps x) → ∀ y : A,
      ((Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) (Fin.last (n + 1)) =
        succA A ((Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) ⟨n, by omega⟩)) →
      φ.Realize default (Fin.snoc (Fin.snoc ps x) y ∘ indStepIdx n)) ↔
      (∀ x : A, φ.Realize default (Fin.snoc ps x) → φ.Realize default (Fin.snoc ps (succA A x))) :=
        by
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    constructor
    · intro h
      have h' := h (succA A x) (by simp [snoc_apply'])
      have hcomp : Fin.snoc (Fin.snoc ps x) (succA A x) ∘ indStepIdx n = Fin.snoc ps (succA A x) :=
        by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
          rw [snoc_last', snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc]
          rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
      rwa [hcomp] at h'
    · intro h y hy
      rw [snoc_last'] at hy
      have hcast : (Fin.snoc (Fin.snoc ps x) y : Fin (n + 2) → A) ⟨n, by omega⟩ = x := by
        simp [snoc_apply']
      rw [hcast] at hy
      have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ indStepIdx n = Fin.snoc ps y := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_last]
          rw [snoc_last', snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, indStepIdx, Fin.lastCases_castSucc]
          rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
      rw [hcomp, hy]
      exact h
  rw [hbase, hstep]

theorem nat_models_PA : ℕ ⊨ PA := by
  rw [Theory.model_iff]
  intro φ hφ
  cases hφ with
  | succNeZero =>
    simp [Sentence.Realize, Formula.Realize, axSuccNeZero, Fin.snoc]
  | succInj =>
    simp [Sentence.Realize, Formula.Realize, axSuccInj, Fin.snoc]
  | addZero =>
    simp [Sentence.Realize, Formula.Realize, axAddZero, Fin.snoc]
  | addSucc =>
    simp [Sentence.Realize, Formula.Realize, axAddSucc, Fin.snoc, Nat.add_assoc]
  | mulZero =>
    simp [Sentence.Realize, Formula.Realize, axMulZero, Fin.snoc]
  | mulSucc =>
    simp [Sentence.Realize, Formula.Realize, axMulSucc, Fin.snoc, Nat.mul_succ]
  | ind ψ =>
    rw [realize_axInd_iff]
    intro ps h0 hs x
    induction x with
    | zero => exact h0
    | succ x ih => exact hs x ih

/-! ## 2. Basic `PA` Axioms & Definability Combinators -/

section PAAxioms

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_succ_ne_zero (x : A) : succA A x ≠ zeroA A := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.succNeZero
  simp only [Sentence.Realize, Formula.Realize, axSuccNeZero, BoundedFormula.realize_all,
    BoundedFormula.realize_not, eqFA, BoundedFormula.realize_bdEqual, realize_tSucc, realize_tZero,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x

theorem pa_succ_inj {x y : A} (hxy : succA A x = succA A y) : x = y := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.succInj
  simp only [Sentence.Realize, Formula.Realize, axSuccInj, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, eqFA, BoundedFormula.realize_bdEqual, realize_tSucc,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x y (by simpa [Fin.snoc] using hxy)

theorem pa_add_zero (x : A) : addA A x (zeroA A) = x := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.addZero
  simp only [Sentence.Realize, Formula.Realize, axAddZero, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tAdd, realize_tZero,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x

theorem pa_add_succ (x y : A) : addA A x (succA A y) = succA A (addA A x y) := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.addSucc
  simp only [Sentence.Realize, Formula.Realize, axAddSucc, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tAdd, realize_tSucc,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x y

theorem pa_mul_zero (x : A) : mulA A x (zeroA A) = zeroA A := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.mulZero
  simp only [Sentence.Realize, Formula.Realize, axMulZero, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tMul, realize_tZero,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x

theorem pa_mul_succ (x y : A) : mulA A x (succA A y) = addA A (mulA A x y) x := by
  have h := @Theory.realize_sentence_of_mem _ A _ PA hPA _ IsPAAxiom.mulSucc
  simp only [Sentence.Realize, Formula.Realize, axMulSucc, BoundedFormula.realize_all,
    eqFA, BoundedFormula.realize_bdEqual, realize_tMul, realize_tSucc, realize_tAdd,
    bvarA, Term.realize_var] at h
  simpa [Fin.snoc] using h x y

theorem pa_ind_raw {n : ℕ} (φ : L_arith.BoundedFormula Empty (n + 1)) (ps : Fin n → A)
    (h0 : φ.Realize default (Fin.snoc ps (zeroA A)))
    (hs : ∀ x : A, φ.Realize default (Fin.snoc ps x) →
      φ.Realize default (Fin.snoc ps (succA A x))) :
    ∀ x : A, φ.Realize default (Fin.snoc ps x) :=
  (realize_axInd_iff φ).mp (@Theory.realize_sentence_of_mem _ A _ PA hPA _ (IsPAAxiom.ind φ))
    ps h0 hs

end PAAxioms

/-- Unary predicate `P : A → Prop` definable by an `L_arith`-formula with parameters in `A`. -/
def Definable1 (A : Type) [L_arith.Structure A] (P : A → Prop) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L_arith.BoundedFormula Empty (k + 1)),
    ∀ x : A, P x ↔ φ.Realize default (Fin.snoc ps x)

/-- Binary predicate `R : A → A → Prop` definable by an `L_arith`-formula with parameters in `A`. -/
def Definable2 (A : Type) [L_arith.Structure A] (R : A → A → Prop) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L_arith.BoundedFormula Empty (k + 2)),
    ∀ x y : A, R x y ↔ φ.Realize default (Fin.snoc (Fin.snoc ps x) y)

/-- Unary function `f : A → A` whose graph is definable by an `L_arith`-formula with parameters in
`A`. -/
def DefinableFun1 (A : Type) [L_arith.Structure A] (f : A → A) : Prop :=
  Definable2 A (fun x y => f x = y)

/-- Binary function `g : A → A → A` whose graph is definable by an `L_arith`-formula with parameters
in `A`. -/
def DefinableFun2 (A : Type) [L_arith.Structure A] (g : A → A → A) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L_arith.BoundedFormula Empty (k + 3)),
    ∀ x y z : A, g x y = z ↔ φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z)

section VecHelpers

private def appendVec {A : Type} {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) :
    Fin (k₁ + k₂) → A :=
  fun i => if h : i.val < k₁ then ps₁ ⟨i.val, h⟩ else ps₂ ⟨i.val - k₁, by omega⟩

private theorem appendVec_left {A : Type} {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A)
    (i : ℕ) (hi : i < k₁) (hik : i < k₁ + k₂ := by omega) :
    appendVec ps₁ ps₂ ⟨i, hik⟩ = ps₁ ⟨i, hi⟩ :=
  dite_eq_left hi

private theorem appendVec_right {A : Type} {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A)
    (i : ℕ) (h1 : ¬ i < k₁) (hi2 : i - k₁ < k₂) (hik : i < k₁ + k₂ := by omega) :
    appendVec ps₁ ps₂ ⟨i, hik⟩ = ps₂ ⟨i - k₁, hi2⟩ :=
  dite_eq_right h1

private def shiftLeftIdx (k₁ k₂ m : ℕ) : Fin (k₁ + m) → Fin (k₁ + k₂ + m) :=
  fun i => if h : i.val < k₁ then ⟨i.val, by omega⟩ else ⟨i.val + k₂, by omega⟩

private def shiftRightIdx (k₁ k₂ m : ℕ) : Fin (k₂ + m) → Fin (k₁ + k₂ + m) :=
  fun i => ⟨k₁ + i.val, by omega⟩

private theorem snoc_appendVec_shiftLeft {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x : A) :
    Fin.snoc (appendVec ps₁ ps₂) x ∘ shiftLeftIdx k₁ k₂ 1 = Fin.snoc ps₁ x := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftLeftIdx]
  by_cases h1 : i < k₁
  · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_left _ _ _ h1]
  · rw [dite_eq_right h1, snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

private theorem snoc_appendVec_shiftRight {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x : A) :
    Fin.snoc (appendVec ps₁ ps₂) x ∘ shiftRightIdx k₁ k₂ 1 = Fin.snoc ps₂ x := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftRightIdx]
  by_cases h1 : i < k₂
  · rw [snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_right _ _ _ (by omega) (by omega)]
    exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
  · rw [snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

private theorem snoc2_appendVec_shiftLeft {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x y : A) :
    Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y ∘ shiftLeftIdx k₁ k₂ 2 =
      Fin.snoc (Fin.snoc ps₁ x) y := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftLeftIdx]
  by_cases h1 : i < k₁
  · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
      snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_left _ _ _ h1]
  · by_cases h2 : i = k₁
    · rw [dite_eq_right h1, snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
    · rw [dite_eq_right h1, snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

private theorem snoc2_appendVec_shiftRight {A : Type} {k₁ k₂ : ℕ}
    (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A) (x y : A) :
    Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y ∘ shiftRightIdx k₁ k₂ 2 =
      Fin.snoc (Fin.snoc ps₂ x) y := by
  funext ⟨i, hi⟩; dsimp only [Function.comp_apply, shiftRightIdx]
  by_cases h1 : i < k₂
  · rw [snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
      snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1, appendVec_right _ _ _ (by omega) (by omega)]
    exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
  · by_cases h2 : i = k₂
    · rw [snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
    · rw [snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]

end VecHelpers

section DefinableCombinators

variable {A : Type} [L_arith.Structure A]

theorem Definable1.const (P : Prop) : Definable1 A (fun _ => P) := by
  by_cases hP : P
  · exact ⟨0, Fin.elim0, (⊥ : L_arith.BoundedFormula Empty 1).not, fun _ => by simp [hP]⟩
  · exact ⟨0, Fin.elim0, ⊥, fun _ => by simp [hP]⟩

theorem Definable1.not {P : A → Prop} (hP : Definable1 A P) : Definable1 A (fun x => ¬ P x) := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  exact ⟨k, ps, φ.not, fun x => by simp [hφ x]⟩

theorem Definable1.and {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x ∧ Q x) := by
  rcases hP with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 1) φ₁ ⊓ reindex (shiftRightIdx k₁ k₂ 1) φ₂, fun x => ?_⟩
  simp only [BoundedFormula.realize_inf, realize_reindex, snoc_appendVec_shiftLeft,
    snoc_appendVec_shiftRight, hφ₁ x, hφ₂ x]

theorem Definable1.or {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x ∨ Q x) := by
  rcases hP with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 1) φ₁ ⊔ reindex (shiftRightIdx k₁ k₂ 1) φ₂, fun x => ?_⟩
  simp only [BoundedFormula.realize_sup, realize_reindex, snoc_appendVec_shiftLeft,
    snoc_appendVec_shiftRight, hφ₁ x, hφ₂ x]

theorem Definable1.imp {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x → Q x) := by
  rcases hP with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hQ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    (reindex (shiftLeftIdx k₁ k₂ 1) φ₁).imp (reindex (shiftRightIdx k₁ k₂ 1) φ₂), fun x => ?_⟩
  simp only [BoundedFormula.realize_imp, realize_reindex, snoc_appendVec_shiftLeft,
    snoc_appendVec_shiftRight, hφ₁ x, hφ₂ x]

theorem Definable1.iff {P Q : A → Prop} (hP : Definable1 A P) (hQ : Definable1 A Q) :
    Definable1 A (fun x => P x ↔ Q x) := by
  have heq : (fun x => P x ↔ Q x) = fun x => (P x → Q x) ∧ (Q x → P x) :=
    funext fun _ => propext iff_iff_implies_and_implies
  rw [heq]; exact (hP.imp hQ).and (hQ.imp hP)

theorem Definable1.ex {R : A → A → Prop} (hR : Definable2 A R) :
    Definable1 A (fun x => ∃ y : A, R x y) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  refine ⟨k, ps, BoundedFormula.ex φ, fun x => ?_⟩
  simp only [BoundedFormula.realize_ex]
  exact exists_congr fun y => hφ x y

theorem Definable1.all {R : A → A → Prop} (hR : Definable2 A R) :
    Definable1 A (fun x => ∀ y : A, R x y) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  refine ⟨k, ps, BoundedFormula.all φ, fun x => ?_⟩
  simp only [BoundedFormula.realize_all]
  exact forall_congr' fun y => hφ x y

theorem Definable2.const (R : Prop) : Definable2 A (fun _ _ => R) := by
  by_cases hR : R
  · exact ⟨0, Fin.elim0, (⊥ : L_arith.BoundedFormula Empty 2).not, fun _ _ => by simp [hR]⟩
  · exact ⟨0, Fin.elim0, ⊥, fun _ _ => by simp [hR]⟩

theorem Definable2.of_left {P : A → Prop} (hP : Definable1 A P) :
    Definable2 A (fun x _ => P x) := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 1) → Fin (k + 2) :=
    Fin.lastCases ⟨k, by omega⟩ (fun i => ⟨i.val, by omega⟩)
  refine ⟨k, ps, reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ idx = Fin.snoc ps x := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, Fin.lastCases_last]
      rw [snoc_last', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ rfl]
    · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc]
      rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
  rw [realize_reindex, hcomp, ← hφ x]

theorem Definable2.of_right {P : A → Prop} (hP : Definable1 A P) :
    Definable2 A (fun _ y => P y) := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 1) → Fin (k + 2) :=
    Fin.lastCases ⟨k + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩)
  refine ⟨k, ps, reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ idx = Fin.snoc ps y := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, Fin.lastCases_last]
      rw [snoc_last', snoc_eq _ _ _ rfl]
    · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc]
      rw [snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ j.isLt]
  rw [realize_reindex, hcomp, ← hφ y]

theorem Definable2.swap {R : A → A → Prop} (hR : Definable2 A R) :
    Definable2 A (fun x y => R y x) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 2) → Fin (k + 2) :=
    Fin.lastCases ⟨k, by omega⟩ (Fin.lastCases ⟨k + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩))
  refine ⟨k, ps, reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps x) y ∘ idx = Fin.snoc (Fin.snoc ps y) x := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, Fin.lastCases_last]
      rw [snoc_last', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ rfl]
    · refine Fin.lastCases ?_ (fun r => ?_) j
      · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [snoc_castSucc', snoc_last', snoc_eq _ _ _ rfl]
      · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc]
        rw [snoc_castSucc', snoc_castSucc', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ r.isLt]
  rw [realize_reindex, hcomp, ← hφ y x]

theorem Definable2.not {R : A → A → Prop} (hR : Definable2 A R) :
    Definable2 A (fun x y => ¬ R x y) := by
  rcases hR with ⟨k, ps, φ, hφ⟩
  exact ⟨k, ps, φ.not, fun x y => by simp [hφ x y]⟩

theorem Definable2.and {R₁ R₂ : A → A → Prop} (h1 : Definable2 A R₁) (h2 : Definable2 A R₂) :
    Definable2 A (fun x y => R₁ x y ∧ R₂ x y) := by
  rcases h1 with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases h2 with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 2) φ₁ ⊓ reindex (shiftRightIdx k₁ k₂ 2) φ₂, fun x y => ?_⟩
  simp only [BoundedFormula.realize_inf, realize_reindex, snoc2_appendVec_shiftLeft,
    snoc2_appendVec_shiftRight, hφ₁ x y, hφ₂ x y]

theorem Definable2.or {R₁ R₂ : A → A → Prop} (h1 : Definable2 A R₁) (h2 : Definable2 A R₂) :
    Definable2 A (fun x y => R₁ x y ∨ R₂ x y) := by
  rcases h1 with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases h2 with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    reindex (shiftLeftIdx k₁ k₂ 2) φ₁ ⊔ reindex (shiftRightIdx k₁ k₂ 2) φ₂, fun x y => ?_⟩
  simp only [BoundedFormula.realize_sup, realize_reindex, snoc2_appendVec_shiftLeft,
    snoc2_appendVec_shiftRight, hφ₁ x y, hφ₂ x y]

theorem Definable2.imp {R₁ R₂ : A → A → Prop} (h1 : Definable2 A R₁) (h2 : Definable2 A R₂) :
    Definable2 A (fun x y => R₁ x y → R₂ x y) := by
  rcases h1 with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases h2 with ⟨k₂, ps₂, φ₂, hφ₂⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    (reindex (shiftLeftIdx k₁ k₂ 2) φ₁).imp (reindex (shiftRightIdx k₁ k₂ 2) φ₂), fun x y => ?_⟩
  simp only [BoundedFormula.realize_imp, realize_reindex, snoc2_appendVec_shiftLeft,
    snoc2_appendVec_shiftRight, hφ₁ x y, hφ₂ x y]

theorem DefinableFun1.id : DefinableFun1 A (fun x => x) :=
  ⟨0, Fin.elim0, eqFA (bvarA 0) (bvarA 1), fun x y => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun1.const (c : A) : DefinableFun1 A (fun _ => c) :=
  ⟨1, ![c], eqFA (bvarA 0) (bvarA 2), fun x y => by simp⟩

theorem DefinableFun1.succ : DefinableFun1 A (succA A) :=
  ⟨0, Fin.elim0, eqFA (tSucc (bvarA 0)) (bvarA 1), fun x y => by simp [snoc_apply']⟩

theorem DefinableFun2.add : DefinableFun2 A (addA A) :=
  ⟨0, Fin.elim0, eqFA (tAdd (bvarA 0) (bvarA 1)) (bvarA 2), fun x y z => by
    simp only [eqFA, BoundedFormula.realize_bdEqual, bvarA, realize_tAdd, Term.realize_var,
      Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.mul : DefinableFun2 A (mulA A) :=
  ⟨0, Fin.elim0, eqFA (tMul (bvarA 0) (bvarA 1)) (bvarA 2), fun x y z => by
    simp only [eqFA, BoundedFormula.realize_bdEqual, bvarA, realize_tMul, Term.realize_var,
      Sum.elim_inr, snoc_apply']
    rfl⟩

theorem Definable1.eq_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => f x = g x) := by
  have heq : (fun x : A => f x = g x) = fun x => ∃ y : A, f x = y ∧ g x = y := by
    funext x; exact propext ⟨fun hxy => ⟨f x, rfl, hxy.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  rw [heq]; exact Definable1.ex (hf.and hg)

theorem Definable1.comp_fun {P : A → Prop} {f : A →
    A} (hP : Definable1 A P) (hf : DefinableFun1 A f) :
    Definable1 A (fun x => P (f x)) := by
  have heq : (fun x : A => P (f x)) = fun x => ∃ y : A, f x = y ∧ P y := by
    funext x; exact propext ⟨fun hp => ⟨f x, rfl, hp⟩, fun ⟨y, hy, hp⟩ => hy ▸ hp⟩
  rw [heq]; exact Definable1.ex (hf.and (Definable2.of_right hP))

theorem DefinableFun1.comp {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => f (g x)) := by
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  -- Vars: 0..k1+k2-1 = ps, k1+k2 = x, k1+k2+1 = y, k1+k2+2 = z
  let idxG : Fin (k₂ + 2) → Fin (k₁ + k₂ + 3) := fun i =>
    if h : i.val < k₂ then ⟨k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨k₁ + k₂, by omega⟩
    else ⟨k₁ + k₂ + 2, by omega⟩
  let idxF : Fin (k₁ + 2) → Fin (k₁ + k₂ + 3) := fun i =>
    if h : i.val < k₁ then ⟨i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨k₁ + k₂ + 2, by omega⟩
    else ⟨k₁ + k₂ + 1, by omega⟩
  refine ⟨k₁ + k₂, appendVec ps₁ ps₂,
    BoundedFormula.ex (reindex idxG φ₂ ⊓ reindex idxF φ₁), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have hcompG : ∀ z : A, Fin.snoc (Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y) z ∘ idxG =
      Fin.snoc (Fin.snoc ps₂ x) z := fun z => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxG]
    by_cases h1 : i < k₂
    · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1,
        appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2 : i = k₂
      · rw [dite_eq_right h1, dite_eq_left h2, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
      · rw [dite_eq_right h1, dite_eq_right h2, snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  have hcompF : ∀ z : A, Fin.snoc (Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y) z ∘ idxF =
      Fin.snoc (Fin.snoc ps₁ z) y := fun z => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxF]
    by_cases h1 : i < k₁
    · rw [dite_eq_left h1, snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1,
        appendVec_left _ _ _ h1]
    · by_cases h2 : i = k₁
      · rw [dite_eq_right h1, dite_eq_left h2, snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2]
      · rw [dite_eq_right h1, dite_eq_right h2, snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxy
    refine ⟨g x, (hφ₂ x (g x)).mp rfl |> fun hg' => ?_, (hφ₁ (g x) y).mp hxy |> fun hf' => ?_⟩
    · rwa [hcompG (g x)]
    · rwa [hcompF (g x)]
  · rintro ⟨z, hz1, hz2⟩
    rw [hcompG z] at hz1; rw [hcompF z] at hz2
    have hgx : g x = z := (hφ₂ x z).mpr hz1
    have hfy : f z = y := (hφ₁ z y).mpr hz2
    rw [hgx, hfy]

theorem DefinableFun1.app2 {g : A → A → A} {f₁ f₂ : A → A}
    (hg : DefinableFun2 A g) (hf₁ : DefinableFun1 A f₁) (hf₂ : DefinableFun1 A f₂) :
    DefinableFun1 A (fun x => g (f₁ x) (f₂ x)) := by
  rcases hg with ⟨kg, psg, φg, hφg⟩
  rcases hf₁ with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hf₂ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let ps : Fin (kg + (k₁ + k₂)) → A := appendVec psg (appendVec ps₁ ps₂)
  -- Vars: ps (0..K-1), x (K), y (K+1), z1 (K+2), z2 (K+3)
  let K := kg + (k₁ + k₂)
  let idx1 : Fin (k₁ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₁ then ⟨kg + i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₂ then ⟨kg + k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K, by omega⟩
    else ⟨K + 3, by omega⟩
  let idxG : Fin (kg + 3) → Fin (K + 4) := fun i =>
    if h : i.val < kg then ⟨i.val, by omega⟩
    else if h1 : i.val = kg then ⟨K + 2, by omega⟩
    else if h2 : i.val = kg + 1 then ⟨K + 3, by omega⟩
    else ⟨K + 1, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxG φg)), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ x) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have hG : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idxG =
      Fin.snoc (Fin.snoc (Fin.snoc psg z1) z2) y := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxG, ps]
    by_cases h1' : i < kg
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kg
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kg + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxy
    refine ⟨f₁ x, f₂ x, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x (f₁ x)).mp rfl
    · rw [h2]; exact (hφ₂ x (f₂ x)).mp rfl
    · rw [hG]; exact (hφg (f₁ x) (f₂ x) y).mp hxy
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzG⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hG] at hzG
    rw [(hφ₁ x z1).mpr hz1, (hφ₂ x z2).mpr hz2, (hφg z1 z2 y).mpr hzG]

theorem Definable1.fin_forall {n : ℕ} (P : Fin n → A → Prop)
    (hP : ∀ i : Fin n, Definable1 A (P i)) :
    Definable1 A (fun x => ∀ i : Fin n, P i x) := by
  induction n with
  | zero =>
    have heq : (fun x : A => ∀ i : Fin 0, P i x) = fun _ => True := by
      funext x; exact propext ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
    rw [heq]; exact Definable1.const True
  | succ n ih =>
    have heq : (fun x : A => ∀ i : Fin (n + 1), P i x) =
        fun x => (∀ i : Fin n, P i.castSucc x) ∧ P (Fin.last n) x := by
      funext x; exact propext ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last n)⟩,
        fun ⟨h1, h2⟩ => Fin.lastCases h2 h1⟩
    rw [heq]
    exact (ih (fun i => P i.castSucc) (fun i => hP i.castSucc)).and (hP (Fin.last n))

theorem Definable1.fin_exists {n : ℕ} (P : Fin n → A → Prop)
    (hP : ∀ i : Fin n, Definable1 A (P i)) :
    Definable1 A (fun x => ∃ i : Fin n, P i x) := by
  have heq : (fun x => ∃ i : Fin n, P i x) = fun x => ¬ ∀ i : Fin n, ¬ P i x := by
    funext x; simp
  rw [heq]
  exact (Definable1.fin_forall (fun i x => ¬ P i x) (fun i => (hP i).not)).not

theorem pa_induction {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {P : A → Prop}
    (hP : Definable1 A P)
    (h0 : P (zeroA A)) (hs : ∀ x : A, P x → P (succA A x)) : ∀ x : A, P x := by
  rcases hP with ⟨k, ps, φ, hφ⟩
  intro x
  rw [hφ x]
  exact pa_ind_raw hPA φ ps ((hφ (zeroA A)).mp h0)
    (fun y hy => (hφ (succA A y)).mp (hs y ((hφ y).mpr hy))) x

theorem Definable1.eq_const_left {c : A} {f : A → A} (hf : DefinableFun1 A f) :
    Definable1 A (fun x => c = f x) :=
  Definable1.eq_funs (DefinableFun1.const c) hf

theorem Definable1.eq_const_right {c : A} {f : A → A} (hf : DefinableFun1 A f) :
    Definable1 A (fun x => f x = c) :=
  Definable1.eq_funs hf (DefinableFun1.const c)

theorem Definable2.eq_left_right : Definable2 A (fun x y : A => x = y) :=
  ⟨0, Fin.elim0, eqFA (bvarA 0) (bvarA 1), fun x y => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem Definable2.of_eq_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable2 A (fun x y => f x = g y) := by
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := k₁ + k₂
  let idx1 : Fin (k₁ + 2) → Fin (K + 3) := fun i =>
    if h : i.val < k₁ then ⟨i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 3) := fun i =>
    if h : i.val < k₂ then ⟨k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K + 1, by omega⟩
    else ⟨K + 2, by omega⟩
  refine ⟨K, appendVec ps₁ ps₂, BoundedFormula.ex (reindex idx1 φ₁ ⊓ reindex idx2 φ₂),
    fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z : A, Fin.snoc (Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y) z ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z := fun z => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z : A, Fin.snoc (Fin.snoc (Fin.snoc (appendVec ps₁ ps₂) x) y) z ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ y) z := fun z => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxy
    refine ⟨f x, ?_, ?_⟩
    · rw [h1]; exact (hφ₁ x (f x)).mp rfl
    · rw [h2]; exact (hφ₂ y (f x)).mp hxy.symm
  · rintro ⟨z, hz1, hz2⟩
    rw [h1] at hz1; rw [h2] at hz2
    exact ((hφ₁ x z).mpr hz1).trans ((hφ₂ y z).mpr hz2).symm

theorem Definable2.le : Definable2 A (leA A) := by
  have h : ∀ x y : A, leA A x y ↔ ∃ z : A, addA A x z = y := fun _ _ => Iff.rfl
  exact ⟨0, Fin.elim0, BoundedFormula.ex (eqFA (tAdd (bvarA 0) (bvarA 2)) (bvarA 1)),
    fun x y => by simp [leA, BoundedFormula.realize_ex, eqFA, BoundedFormula.realize_bdEqual,
      realize_tAdd, bvarA, Term.realize_var, snoc_apply']⟩

theorem Definable2.lt : Definable2 A (ltA A) :=
  ⟨0, Fin.elim0, BoundedFormula.ex (eqFA (tAdd (bvarA 0) (tSucc (bvarA 2))) (bvarA 1)),
    fun x y => by simp [ltA, BoundedFormula.realize_ex, eqFA, BoundedFormula.realize_bdEqual,
      realize_tAdd, realize_tSucc, bvarA, Term.realize_var, snoc_apply']⟩

theorem Definable1.comp2 {R : A → A → Prop} {f g : A → A}
    (hR : Definable2 A R) (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => R (f x) (g x)) := by
  rcases hR with ⟨kr, psr, φr, hφr⟩
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kr + (k₁ + k₂)
  let ps : Fin K → A := appendVec psr (appendVec ps₁ ps₂)
  let idx1 : Fin (k₁ + 2) → Fin (K + 3) := fun i =>
    if h : i.val < k₁ then ⟨kr + i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 1, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 3) := fun i =>
    if h : i.val < k₂ then ⟨kr + k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idxR : Fin (kr + 2) → Fin (K + 3) := fun i =>
    if h : i.val < kr then ⟨i.val, by omega⟩
    else if h' : i.val = kr then ⟨K + 1, by omega⟩
    else ⟨K + 2, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxR φr)), fun x => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc ps x) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc ps x) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ x) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have hR' : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc ps x) z1) z2 ∘ idxR =
      Fin.snoc (Fin.snoc psr z1) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxR, ps]
    by_cases h1' : i < kr
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kr
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hrx
    refine ⟨f x, g x, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x (f x)).mp rfl
    · rw [h2]; exact (hφ₂ x (g x)).mp rfl
    · rw [hR']; exact (hφr (f x) (g x)).mp hrx
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzr⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hR'] at hzr
    rw [(hφ₁ x z1).mpr hz1, (hφ₂ x z2).mpr hz2]
    exact (hφr z1 z2).mpr hzr

theorem Definable2.comp2 {R : A → A → Prop} {f g : A → A}
    (hR : Definable2 A R) (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable2 A (fun x y => R (f x) (g y)) := by
  rcases hR with ⟨kr, psr, φr, hφr⟩
  rcases hf with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hg with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kr + (k₁ + k₂)
  let ps : Fin K → A := appendVec psr (appendVec ps₁ ps₂)
  let idx1 : Fin (k₁ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₁ then ⟨kr + i.val, by omega⟩
    else if h' : i.val = k₁ then ⟨K, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 2) → Fin (K + 4) := fun i =>
    if h : i.val < k₂ then ⟨kr + k₁ + i.val, by omega⟩
    else if h' : i.val = k₂ then ⟨K + 1, by omega⟩
    else ⟨K + 3, by omega⟩
  let idxR : Fin (kr + 2) → Fin (K + 4) := fun i =>
    if h : i.val < kr then ⟨i.val, by omega⟩
    else if h' : i.val = kr then ⟨K + 2, by omega⟩
    else ⟨K + 3, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxR φr)), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc ps₁ x) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc ps₂ y) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have hR' : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idxR =
      Fin.snoc (Fin.snoc psr z1) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxR, ps]
    by_cases h1' : i < kr
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kr
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hrx
    refine ⟨f x, g y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x (f x)).mp rfl
    · rw [h2]; exact (hφ₂ y (g y)).mp rfl
    · rw [hR']; exact (hφr (f x) (g y)).mp hrx
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzr⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hR'] at hzr
    rw [(hφ₁ x z1).mpr hz1, (hφ₂ y z2).mpr hz2]
    exact (hφr z1 z2).mpr hzr

theorem Definable1.le_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => leA A (f x) (g x)) :=
  Definable1.comp2 Definable2.le hf hg

theorem Definable1.lt_funs {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    Definable1 A (fun x => ltA A (f x) (g x)) :=
  Definable1.comp2 Definable2.lt hf hg

theorem DefinableFun1.add_left (c : A) : DefinableFun1 A (fun x => addA A c x) :=
  DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const c) DefinableFun1.id

theorem DefinableFun1.add_right (c : A) : DefinableFun1 A (fun x => addA A x c) :=
  DefinableFun1.app2 DefinableFun2.add DefinableFun1.id (DefinableFun1.const c)

theorem DefinableFun1.mul_left (c : A) : DefinableFun1 A (fun x => mulA A c x) :=
  DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const c) DefinableFun1.id

theorem DefinableFun1.mul_right (c : A) : DefinableFun1 A (fun x => mulA A x c) :=
  DefinableFun1.app2 DefinableFun2.mul DefinableFun1.id (DefinableFun1.const c)

theorem Definable2.of_fun2_eq {g : A → A → A} (hg : DefinableFun2 A g) (c : A) :
    Definable2 A (fun x y => g x y = c) := by
  rcases hg with ⟨k, ps, φ, hφ⟩
  -- Put `c` at parameter slot `k`, then x at `k+1`, y at `k+2`
  let ps' : Fin (k + 1) → A := Fin.snoc ps c
  let idx : Fin (k + 3) → Fin (k + 3) :=
    Fin.lastCases ⟨k, by omega⟩
      (Fin.lastCases ⟨k + 2, by omega⟩
        (Fin.lastCases ⟨k + 1, by omega⟩ (fun i => ⟨i.val, by omega⟩)))
  refine ⟨k + 1, ps', reindex idx φ, fun x y => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc ps' x) y ∘ idx = Fin.snoc (Fin.snoc (Fin.snoc ps x) y) c := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, idx, ps', Fin.lastCases_last]
      rw [snoc_last', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ rfl]
    · refine Fin.lastCases ?_ (fun j2 => ?_) j
      · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [snoc_castSucc', snoc_last', snoc_eq _ _ _ rfl]
      · refine Fin.lastCases ?_ (fun r => ?_) j2
        · simp only [Function.comp_apply, idx, Fin.lastCases_castSucc, Fin.lastCases_last]
          rw [snoc_castSucc', snoc_castSucc', snoc_last', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ rfl]
        · simp only [Function.comp_apply, idx, ps', Fin.lastCases_castSucc]
          rw [snoc_castSucc', snoc_castSucc', snoc_castSucc', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_lt _ _ _ r.isLt]
  rw [realize_reindex, hcomp, ← hφ x y c]

end DefinableCombinators

/-! ## 3. Elementary `PA` Algebra, Ordering, and Least-Number Principle -/

section PAAlgebra

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_zero_add (x : A) : addA A (zeroA A) x = x := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.add_left (zeroA A)) DefinableFun1.id)
    (pa_add_zero hPA (zeroA A)) ?_ x
  intro y hy
  rw [pa_add_succ hPA, hy]

theorem pa_succ_add (x y : A) : addA A (succA A x) y = succA A (addA A x y) := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.add_left (succA A x))
      (DefinableFun1.succ.comp (DefinableFun1.add_left x)))
    (by rw [pa_add_zero hPA, pa_add_zero hPA]) ?_ y
  intro z hz
  rw [pa_add_succ hPA, hz, pa_add_succ hPA]

theorem pa_add_comm (x y : A) : addA A x y = addA A y x := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.add_right y) (DefinableFun1.add_left y))
    (by rw [pa_zero_add hPA, pa_add_zero hPA]) ?_ x
  intro z hz
  rw [pa_succ_add hPA, hz, pa_add_succ hPA]

theorem pa_add_assoc (x y z : A) : addA A (addA A x y) z = addA A x (addA A y z) := by
  refine pa_induction hPA
    (Definable1.eq_funs
      (DefinableFun1.add_left (addA A x y))
      (DefinableFun1.comp (DefinableFun1.add_left x) (DefinableFun1.add_left y)))
    (by rw [pa_add_zero hPA, pa_add_zero hPA]) ?_ z
  intro w hw
  rw [pa_add_succ hPA, pa_add_succ hPA, pa_add_succ hPA, hw]

theorem pa_add_right_cancel {x y z : A} (h : addA A x z = addA A y z) : x = y := by
  have hmain : ∀ w : A, addA A x w = addA A y w → x = y := by
    refine pa_induction hPA
      ((Definable1.eq_funs (DefinableFun1.add_left x) (DefinableFun1.add_left y)).imp
        (Definable1.const (x = y)))
      (fun h0 => by rwa [pa_add_zero hPA, pa_add_zero hPA] at h0) ?_
    intro w ih hw
    rw [pa_add_succ hPA, pa_add_succ hPA] at hw
    exact ih (pa_succ_inj hPA hw)
  exact hmain z h

theorem pa_add_left_cancel {x y z : A} (h : addA A x y = addA A x z) : y = z := by
  rw [pa_add_comm hPA x y, pa_add_comm hPA x z] at h
  exact pa_add_right_cancel hPA h

theorem pa_add_eq_zero_iff {x y : A} : addA A x y = zeroA A ↔ x = zeroA A ∧ y = zeroA A := by
  constructor
  · have hcases : ∀ w : A, w = zeroA A ∨ ∃ u : A, w = succA A u := by
      refine pa_induction hPA
        ((Definable1.eq_const_right DefinableFun1.id).or
          (Definable1.ex
            (Definable2.comp2 Definable2.eq_left_right DefinableFun1.id DefinableFun1.succ)))
        (Or.inl rfl) (fun w _ => Or.inr ⟨w, rfl⟩)
    intro hsum
    rcases hcases y with rfl | ⟨u, rfl⟩
    · rw [pa_add_zero hPA] at hsum; exact ⟨hsum, rfl⟩
    · rw [pa_add_succ hPA] at hsum; exact False.elim (pa_succ_ne_zero hPA _ hsum)
  · rintro ⟨rfl, rfl⟩; exact pa_add_zero hPA (zeroA A)

theorem pa_cases (x : A) : x = zeroA A ∨ ∃ y : A, x = succA A y := by
  refine pa_induction hPA
    ((Definable1.eq_const_right DefinableFun1.id).or
      (Definable1.ex
        (Definable2.comp2 Definable2.eq_left_right DefinableFun1.id DefinableFun1.succ)))
    (Or.inl rfl) (fun y _ => Or.inr ⟨y, rfl⟩) x

theorem pa_zero_mul (x : A) : mulA A (zeroA A) x = zeroA A := by
  refine pa_induction hPA
    (Definable1.eq_const_right (DefinableFun1.mul_left (zeroA A)))
    (pa_mul_zero hPA (zeroA A)) ?_ x
  intro y hy
  rw [pa_mul_succ hPA, hy, pa_add_zero hPA]

theorem pa_succ_mul (x y : A) : mulA A (succA A x) y = addA A (mulA A x y) y := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.mul_left (succA A x))
      (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.mul_left x) DefinableFun1.id))
    (by rw [pa_mul_zero hPA, pa_mul_zero hPA, pa_add_zero hPA]) ?_ y
  intro z hz
  rw [pa_mul_succ hPA, pa_mul_succ hPA, hz, pa_add_succ hPA, pa_add_succ hPA,
    pa_add_assoc hPA, pa_add_assoc hPA, pa_add_comm hPA z x]

theorem pa_mul_comm (x y : A) : mulA A x y = mulA A y x := by
  refine pa_induction hPA
    (Definable1.eq_funs (DefinableFun1.mul_right y) (DefinableFun1.mul_left y))
    (by rw [pa_zero_mul hPA, pa_mul_zero hPA]) ?_ x
  intro z hz
  rw [pa_succ_mul hPA, hz, pa_mul_succ hPA]

theorem pa_mul_add (x y z : A) : mulA A x (addA A y z) = addA A (mulA A x y) (mulA A x z) := by
  refine pa_induction hPA
    (Definable1.eq_funs
      (DefinableFun1.comp (DefinableFun1.mul_left x) (DefinableFun1.add_left y))
      (DefinableFun1.comp (DefinableFun1.add_left (mulA A x y)) (DefinableFun1.mul_left x)))
    (by rw [pa_add_zero hPA, pa_mul_zero hPA, pa_add_zero hPA]) ?_ z
  intro w hw
  rw [pa_add_succ hPA, pa_mul_succ hPA, hw, pa_mul_succ hPA, pa_add_assoc hPA]

theorem pa_add_mul (x y z : A) : mulA A (addA A x y) z = addA A (mulA A x z) (mulA A y z) := by
  rw [pa_mul_comm hPA, pa_mul_add hPA, pa_mul_comm hPA x z, pa_mul_comm hPA y z]

theorem pa_mul_assoc (x y z : A) : mulA A (mulA A x y) z = mulA A x (mulA A y z) := by
  refine pa_induction hPA
    (Definable1.eq_funs
      (DefinableFun1.mul_left (mulA A x y))
      (DefinableFun1.comp (DefinableFun1.mul_left x) (DefinableFun1.mul_left y)))
    (by rw [pa_mul_zero hPA, pa_mul_zero hPA, pa_mul_zero hPA]) ?_ z
  intro w hw
  rw [pa_mul_succ hPA, pa_mul_succ hPA, pa_mul_add hPA, hw]

theorem pa_mul_eq_zero_iff {x y : A} : mulA A x y = zeroA A ↔ x = zeroA A ∨ y = zeroA A := by
  constructor
  · intro h
    rcases pa_cases hPA y with rfl | ⟨u, rfl⟩
    · exact Or.inr rfl
    · rw [pa_mul_succ hPA] at h
      exact Or.inl ((pa_add_eq_zero_iff hPA).mp h).2
  · rintro (rfl | rfl)
    · exact pa_zero_mul hPA y
    · exact pa_mul_zero hPA x

/-! ### Order Properties (`leA`, `ltA`), Strong Induction, and Least-Number Principle -/

theorem pa_le_refl (x : A) : leA A x x := ⟨zeroA A, pa_add_zero hPA x⟩
theorem pa_zero_le (x : A) : leA A (zeroA A) x := ⟨x, pa_zero_add hPA x⟩

theorem pa_le_trans {x y z : A} (h1 : leA A x y) (h2 : leA A y z) : leA A x z := by
  rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, (pa_add_assoc hPA x a b).symm⟩

theorem pa_le_antisymm {x y : A} (h1 : leA A x y) (h2 : leA A y x) : x = y := by
  rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, hb⟩
  rw [pa_add_assoc hPA] at hb
  have h0 : addA A x (addA A a b) = addA A x (zeroA A) := hb.trans (pa_add_zero hPA x).symm
  have hab := (pa_add_eq_zero_iff hPA).mp (pa_add_left_cancel hPA h0)
  rw [hab.1, pa_add_zero hPA]

theorem pa_lt_iff_le_and_ne {x y : A} : ltA A x y ↔ leA A x y ∧ x ≠ y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨succA A z, rfl⟩, fun h => ?_⟩
    have h0 : addA A x (succA A z) = addA A x (zeroA A) := h.symm.trans (pa_add_zero hPA x).symm
    exact pa_succ_ne_zero hPA z (pa_add_left_cancel hPA h0)
  · rintro ⟨⟨z, rfl⟩, hne⟩
    rcases pa_cases hPA z with rfl | ⟨u, rfl⟩
    · exact False.elim (hne (pa_add_zero hPA x).symm)
    · exact ⟨u, rfl⟩

theorem pa_lt_succ_iff_le {x y : A} : ltA A x (succA A y) ↔ leA A x y := by
  constructor
  · rintro ⟨z, hz⟩
    rw [pa_add_succ hPA] at hz
    exact ⟨z, pa_succ_inj hPA hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, pa_add_succ hPA x z⟩

theorem pa_le_succ_iff_le_or_eq {x y : A} : leA A x (succA A y) ↔ leA A x y ∨ x = succA A y := by
  constructor
  · rintro ⟨z, hz⟩
    rcases pa_cases hPA z with rfl | ⟨u, rfl⟩
    · rw [pa_add_zero hPA] at hz; exact Or.inr hz
    · rw [pa_add_succ hPA] at hz; exact Or.inl ⟨u, pa_succ_inj hPA hz⟩
  · rintro (⟨z, rfl⟩ | rfl)
    · exact ⟨succA A z, pa_add_succ hPA x z⟩
    · exact pa_le_refl hPA _

theorem pa_not_lt_zero (x : A) : ¬ ltA A x (zeroA A) := by
  rintro ⟨z, hz⟩
  rw [pa_add_succ hPA] at hz
  exact pa_succ_ne_zero hPA _ hz

theorem pa_lt_trans {x y z : A} (h1 : ltA A x y) (h2 : ltA A y z) : ltA A x z := by
  rw [pa_lt_iff_le_and_ne hPA] at h1 h2 ⊢
  refine ⟨pa_le_trans hPA h1.1 h2.1, fun heq => h1.2 ?_⟩
  subst heq
  exact pa_le_antisymm hPA h1.1 h2.1

theorem pa_lt_irrefl (x : A) : ¬ ltA A x x := fun h =>
  ((pa_lt_iff_le_and_ne hPA).mp h).2 rfl

theorem pa_le_total (x y : A) : leA A x y ∨ leA A y x := by
  refine pa_induction hPA
    ((Definable1.le_funs DefinableFun1.id (DefinableFun1.const y)).or
      (Definable1.le_funs (DefinableFun1.const y) DefinableFun1.id))
    (Or.inl (pa_zero_le hPA y)) ?_ x
  rintro z (⟨a, rfl⟩ | hle)
  · rcases pa_cases hPA a with rfl | ⟨u, rfl⟩
    · rw [pa_add_zero hPA]; exact Or.inr ⟨succA A (zeroA A), (pa_add_succ hPA z (zeroA A)).trans
        (by rw [pa_add_zero hPA])⟩
    · exact Or.inl ⟨u, by rw [pa_succ_add hPA, ← pa_add_succ hPA]⟩
  · exact Or.inr (pa_le_trans hPA hle ⟨succA A (zeroA A), by rw [pa_add_succ hPA, pa_add_zero hPA]⟩)

theorem pa_lt_trichotomy (x y : A) : ltA A x y ∨ x = y ∨ ltA A y x := by
  rcases pa_le_total hPA x y with h1 | h2
  · by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ((pa_lt_iff_le_and_ne hPA).mpr ⟨h1, heq⟩)
  · by_cases heq : y = x
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ((pa_lt_iff_le_and_ne hPA).mpr ⟨h2, heq⟩))

theorem pa_lt_add_right {x y : A} (z : A) (h : ltA A x y) : ltA A (addA A x z) (addA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨w, by rw [pa_add_assoc hPA, pa_add_comm hPA z (succA A w), ← pa_add_assoc hPA]⟩

theorem pa_le_add_right {x y : A} (z : A) (h : leA A x y) : leA A (addA A x z) (addA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨w, by rw [pa_add_assoc hPA, pa_add_comm hPA z w, ← pa_add_assoc hPA]⟩

theorem pa_le_mul_right {x y : A} (z : A) (h : leA A x y) : leA A (mulA A x z) (mulA A y z) := by
  rcases h with ⟨w, rfl⟩
  exact ⟨mulA A w z, (pa_add_mul hPA x w z).symm⟩

theorem pa_strong_induction {P : A → Prop} (hP : Definable1 A P)
    (hind : ∀ x : A, (∀ y : A, ltA A y x → P y) → P x) : ∀ x : A, P x := by
  let Q : A → Prop := fun b => ∀ y : A, ltA A y b → P y
  have hQ : Definable1 A Q :=
    Definable1.all ((Definable2.lt.swap).imp (Definable2.of_right hP))
  have hQall : ∀ b : A, Q b := by
    refine pa_induction hPA hQ (fun y hy => False.elim (pa_not_lt_zero hPA y hy)) ?_
    intro b hb y hy
    have hle : leA A y b := (pa_lt_succ_iff_le hPA).mp hy
    by_cases hyb : y = b
    · subst hyb; exact hind y hb
    · exact hb y ((pa_lt_iff_le_and_ne hPA).mpr ⟨hle, hyb⟩)
  intro x
  exact hind x (hQall x)

theorem pa_least_number {P : A → Prop} (hP : Definable1 A P) (hne : ∃ x : A, P x) :
    ∃ x : A, P x ∧ ∀ y : A, ltA A y x → ¬ P y := by
  by_contra hno
  push Not at hno
  have hnot : ∀ x : A, ¬ P x := by
    refine pa_strong_induction hPA hP.not fun x ih hx => ?_
    rcases hno x hx with ⟨y, hyx, hy⟩
    exact ih y hyx hy
  rcases hne with ⟨x, hx⟩
  exact hnot x hx

omit hPA in theorem pa_ofNat_zero : ofNatA A 0 = zeroA A := rfl
omit hPA in theorem pa_ofNat_succ (n : ℕ) : ofNatA A (n + 1) = succA A (ofNatA A n) := rfl

theorem pa_ofNat_add (m n : ℕ) : addA A (ofNatA A m) (ofNatA A n) = ofNatA A (m + n) := by
  induction n with
  | zero => exact pa_add_zero hPA (ofNatA A m)
  | succ n ih => rw [pa_ofNat_succ, pa_add_succ hPA, ih]; rfl

theorem pa_ofNat_mul (m n : ℕ) : mulA A (ofNatA A m) (ofNatA A n) = ofNatA A (m * n) := by
  induction n with
  | zero => exact pa_mul_zero hPA (ofNatA A m)
  | succ n ih =>
    rw [pa_ofNat_succ, pa_mul_succ hPA, ih, pa_ofNat_add hPA, Nat.mul_succ]

theorem pa_ofNat_inj {m n : ℕ} (h : ofNatA A m = ofNatA A n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => exact False.elim (pa_succ_ne_zero hPA _ h.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (pa_succ_ne_zero hPA _ h)
    | succ k => exact congrArg Nat.succ (ih (pa_succ_inj hPA h))

theorem pa_ofNat_lt_iff {m n : ℕ} : ltA A (ofNatA A m) (ofNatA A n) ↔ m < n := by
  constructor
  · intro h
    by_contra hge
    have hle : n ≤ m := Nat.le_of_not_lt hge
    rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    rw [← pa_ofNat_add hPA] at h
    rcases h with ⟨z, hz⟩
    rw [pa_add_assoc hPA] at hz
    have h0 : addA A (ofNatA A n) (addA A (ofNatA A d) (succA A z)) =
        addA A (ofNatA A n) (zeroA A) := hz.trans (pa_add_zero hPA _).symm
    have h1 := (pa_add_eq_zero_iff hPA).mp (pa_add_left_cancel hPA h0)
    exact pa_succ_ne_zero hPA z h1.2
  · intro hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    refine ⟨ofNatA A d, ?_⟩
    rw [← pa_ofNat_succ, pa_ofNat_add hPA]
    have heq : m + (d + 1) = n := by omega
    rw [heq]

theorem pa_lt_ofNat_cases {x : A} {n : ℕ} (h : ltA A x (ofNatA A n)) :
    ∃ k : ℕ, k < n ∧ x = ofNatA A k := by
  induction n with
  | zero => exact False.elim (pa_not_lt_zero hPA x h)
  | succ n ih =>
    rw [pa_ofNat_succ, pa_lt_succ_iff_le hPA] at h
    by_cases heq : x = ofNatA A n
    · exact ⟨n, Nat.lt_succ_self n, heq⟩
    · rcases ih ((pa_lt_iff_le_and_ne hPA).mpr ⟨h, heq⟩) with ⟨k, hk, rfl⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

end PAAlgebra

/-! ## 4. Euclidean Division, Cantor Pairing, Gödel's `β`-Function, and `pow2` in `A ⊨ PA` -/

section DivPairBetaPow2

/-- Relational specification of Euclidean division `a = b * q + r ∧ r < b` (with `q = 0, r = a` for
`b = 0`). -/
def divModSpec (A : Type) [L_arith.Structure A] (a b q r : A) : Prop :=
  (b = zeroA A ∧ q = zeroA A ∧ r = a) ∨
  (b ≠ zeroA A ∧ a = addA A (mulA A b q) r ∧ ltA A r b)

section DivModPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_one_le_of_ne_zero {x : A} (hx : x ≠ zeroA A) : leA A (ofNatA A 1) x := by
  rcases pa_cases hPA x with rfl | ⟨u, rfl⟩
  · exact False.elim (hx rfl)
  · exact ⟨u, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]⟩

private theorem pa_le_mul_of_ne_zero {x y : A} (hy : y ≠ zeroA A) : leA A x (mulA A y x) := by
  have h1 := pa_one_le_of_ne_zero hPA hy
  have h2 := pa_le_mul_right hPA x h1
  rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA] at h2
  exact h2

theorem pa_divMod_exists (a b : A) : ∃ q r : A, divModSpec A a b q r := by
  classical
  by_cases hb : b = zeroA A
  · exact ⟨zeroA A, a, Or.inl ⟨hb, rfl, rfl⟩⟩
  · let P : A → Prop := fun q => ltA A a (mulA A b (succA A q))
    have hP : Definable1 A P :=
      Definable1.lt_funs (DefinableFun1.const a)
        (DefinableFun1.comp (DefinableFun1.mul_left b) DefinableFun1.succ)
    have hex : ∃ q : A, P q := by
      refine ⟨a, ?_⟩
      have h1 : ltA A a (succA A a) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
      have h2 : leA A (succA A a) (mulA A b (succA A a)) := pa_le_mul_of_ne_zero hPA hb
      rcases (pa_lt_iff_le_and_ne hPA).mp h1 with ⟨hle, hne⟩
      have hle' := pa_le_trans hPA hle h2
      refine (pa_lt_iff_le_and_ne hPA).mpr ⟨hle', fun heq => hne ?_⟩
      rw [← heq] at h2; exact pa_le_antisymm hPA hle h2
    rcases pa_least_number hPA hP hex with ⟨q, hq, hmin⟩
    have hle : leA A (mulA A b q) a := by
      rcases pa_cases hPA q with rfl | ⟨q₀, rfl⟩
      · rw [pa_mul_zero hPA]; exact pa_zero_le hPA a
      · have hnot : ¬ ltA A a (mulA A b (succA A q₀)) :=
          hmin q₀ ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
        rcases pa_le_total hPA (mulA A b (succA A q₀)) a with hle' | hlt'
        · exact hle'
        · by_cases heq : a = mulA A b (succA A q₀)
          · exact heq ▸ pa_le_refl hPA _
          · exact False.elim (hnot ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt', heq⟩))
    rcases hle with ⟨r, hr⟩
    refine ⟨q, r, Or.inr ⟨hb, hr.symm, ?_⟩⟩
    dsimp only [P] at hq; rw [← hr, pa_mul_succ hPA] at hq
    rcases hq with ⟨w, hw⟩
    rw [pa_add_assoc hPA] at hw
    have hw' := pa_add_left_cancel hPA hw
    exact ⟨w, hw'⟩

private theorem pa_lt_of_lt_of_le {x y z : A} (hxy : ltA A x y) (hyz : leA A y z) : ltA A x z := by
  rcases hxy with ⟨d, hd⟩
  rcases hyz with ⟨e, he⟩
  refine ⟨addA A d e, ?_⟩
  rw [← he, ← hd, pa_add_assoc hPA, pa_succ_add hPA, pa_add_succ hPA]

theorem pa_divMod_uniq {a b q₁ r₁ q₂ r₂ : A}
    (h1 : divModSpec A a b q₁ r₁) (h2 : divModSpec A a b q₂ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hlt_contra : ∀ {x₁ y₁ x₂ y₂ : A},
      a = addA A (mulA A b x₁) y₁ → ltA A y₁ b →
      a = addA A (mulA A b x₂) y₂ → ltA A x₁ x₂ → False := by
    intro x₁ y₁ x₂ y₂ he1 hy1 he2 ⟨d, hd⟩
    have hle1 : leA A (succA A x₁) x₂ :=
      ⟨d, by rw [← hd, pa_add_succ hPA, ← pa_succ_add hPA]⟩
    have hmul : leA A (mulA A b (succA A x₁)) (mulA A b x₂) := by
      rw [pa_mul_comm hPA b (succA A x₁), pa_mul_comm hPA b x₂]
      exact pa_le_mul_right hPA b hle1
    have hlt1 : ltA A a (mulA A b (succA A x₁)) := by
      rcases hy1 with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [he1, pa_mul_succ hPA, pa_add_assoc hPA, hw]
    have hle2 : leA A (mulA A b x₂) a := ⟨y₂, he2.symm⟩
    have hself : ltA A a a :=
      pa_lt_of_lt_of_le hPA hlt1 (pa_le_trans hPA hmul hle2)
    exact pa_lt_irrefl hPA a hself
  rcases h1 with ⟨hb, rfl, rfl⟩ | ⟨hb, heq1, hr1⟩
  · rcases h2 with ⟨_, rfl, rfl⟩ | ⟨hb2, _⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hb2 hb)
  · rcases h2 with ⟨hb2, _⟩ | ⟨_, heq2, hr2⟩
    · exact False.elim (hb hb2)
    · have hq : q₁ = q₂ := by
        rcases pa_lt_trichotomy hPA q₁ q₂ with hlt | rfl | hgt
        · exact False.elim (hlt_contra heq1 hr1 heq2 hlt)
        · rfl
        · exact False.elim (hlt_contra heq2 hr2 heq1 hgt)
      subst hq
      have hr : addA A (mulA A b q₁) r₁ = addA A (mulA A b q₁) r₂ := heq1.symm.trans heq2
      exact ⟨rfl, pa_add_left_cancel hPA hr⟩

end DivModPA

section ClassicalOps

open Classical in
/-- Truncated Euclidean quotient in any `L_arith`-structure (`0` when `b = 0`). -/
noncomputable def divA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ q r : A, divModSpec A a b q r then Classical.choose h else zeroA A

open Classical in
/-- Truncated Euclidean remainder in any `L_arith`-structure (`a` when `b = 0`). -/
noncomputable def modA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ q r : A,
    divModSpec A a b q r then Classical.choose (Classical.choose_spec h) else zeroA A

open Classical in
/-- Truncated subtraction in any `L_arith`-structure (`a - b`, or `0` if `a < b`). -/
noncomputable def subA (A : Type) [L_arith.Structure A] (a b : A) : A :=
  if h : ∃ d : A, addA A b d = a then Classical.choose h else zeroA A

end ClassicalOps

/-- Divisibility relation `d ∣ x` in any `L_arith`-structure. -/
def dvdA (A : Type) [L_arith.Structure A] (d x : A) : Prop :=
  ∃ q : A, mulA A d q = x

/-- Coprimality `gcd(x, y) = 1` in any `L_arith`-structure. -/
def coprimeA (A : Type) [L_arith.Structure A] (x y : A) : Prop :=
  ∀ d : A, dvdA A d x → dvdA A d y → d = ofNatA A 1

section DivModOps

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_divModSpec_div_mod (a b : A) : divModSpec A a b (divA A a b) (modA A a b) := by
  have hex : ∃ q r : A, divModSpec A a b q r := pa_divMod_exists hPA a b
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  simpa only [divA, modA, dite_eq_left hex] using hspec

theorem pa_divMod_of_spec {a b q r : A} (h : divModSpec A a b q r) :
    divA A a b = q ∧ modA A a b = r :=
  pa_divMod_uniq hPA (pa_divModSpec_div_mod hPA a b) h

theorem pa_div_zero (a : A) : divA A a (zeroA A) = zeroA A :=
  (pa_divMod_of_spec hPA (Or.inl ⟨rfl, rfl, rfl⟩)).1

theorem pa_mod_zero (a : A) : modA A a (zeroA A) = a :=
  (pa_divMod_of_spec hPA (Or.inl ⟨rfl, rfl, rfl⟩)).2

theorem pa_div_add_mod (a b : A) (hb : b ≠ zeroA A) :
    a = addA A (mulA A b (divA A a b)) (modA A a b) := by
  rcases pa_divModSpec_div_mod hPA a b with ⟨hb0, _⟩ | ⟨_, heq, _⟩
  · exact False.elim (hb hb0)
  · exact heq

theorem pa_mod_lt (a b : A) (hb : b ≠ zeroA A) : ltA A (modA A a b) b := by
  rcases pa_divModSpec_div_mod hPA a b with ⟨hb0, _⟩ | ⟨_, _, hlt⟩
  · exact False.elim (hb hb0)
  · exact hlt

theorem pa_div_mul_cancel_left {q b : A} (hb : b ≠ zeroA A) :
    divA A (mulA A b q) b = q :=
  (pa_divMod_of_spec hPA (Or.inr ⟨hb, (pa_add_zero hPA _).symm,
    (by
      rcases pa_cases hPA b with rfl | ⟨b', rfl⟩
      · exact False.elim (hb rfl)
      · exact ⟨b', pa_zero_add hPA _⟩)⟩)).1

theorem pa_div_eq_of_eq_mul_add {a b q r : A} (hb : b ≠ zeroA A)
    (heq : a = addA A (mulA A b q) r) (hr : ltA A r b) :
    divA A a b = q ∧ modA A a b = r :=
  pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, hr⟩)

theorem pa_mod_le (a b : A) : leA A (modA A a b) a := by
  by_cases hb : b = zeroA A
  · subst hb; rw [pa_mod_zero hPA]; exact pa_le_refl hPA a
  · exact ⟨mulA A b (divA A a b), by rw [pa_add_comm hPA, ← pa_div_add_mod hPA a b hb]⟩

omit hPA in theorem pa_add_sub_of_le {a b : A} (h : leA A b a) : addA A b (subA A a b) = a := by
  have hex : ∃ d : A, addA A b d = a := h
  simpa only [subA, dite_eq_left hex] using Classical.choose_spec hex

theorem pa_sub_eq_of_add_eq {a b d : A} (h : addA A b d = a) : subA A a b = d := by
  have h1 := pa_add_sub_of_le ⟨d, h⟩
  exact pa_add_left_cancel hPA (h1.trans h.symm)

theorem pa_sub_add_cancel (a b : A) : subA A (addA A a b) a = b :=
  pa_sub_eq_of_add_eq hPA rfl

theorem pa_sub_lt_self {a b : A} (hba : leA A b a) (hb0 : ltA A (zeroA A) b) :
    ltA A (subA A a b) a := by
  rcases hb0 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have h1 : succA A u = b := by rw [← hu, pa_zero_add hPA]
  rw [h1, pa_add_comm hPA]
  exact pa_add_sub_of_le hba

theorem pa_dvd_refl (x : A) :
    dvdA A x x := ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA,
    pa_mul_zero hPA, pa_zero_add hPA]⟩

theorem pa_dvd_trans {x y z : A} (h1 : dvdA A x y) (h2 : dvdA A y z) : dvdA A x z := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨mulA A q1 q2, (pa_mul_assoc hPA x q1 q2).symm⟩

theorem pa_dvd_mul_left (d x y : A) (h : dvdA A d x) : dvdA A d (mulA A x y) := by
  rcases h with ⟨q, rfl⟩
  exact ⟨mulA A q y, (pa_mul_assoc hPA d q y).symm⟩

theorem pa_dvd_mul_right (d x y : A) (h : dvdA A d y) : dvdA A d (mulA A x y) := by
  rw [pa_mul_comm hPA]
  exact pa_dvd_mul_left hPA d y x h

theorem pa_dvd_add {d x y : A} (hx : dvdA A d x) (hy : dvdA A d y) : dvdA A d (addA A x y) := by
  rcases hx with ⟨q1, rfl⟩
  rcases hy with ⟨q2, rfl⟩
  exact ⟨addA A q1 q2, pa_mul_add hPA d q1 q2⟩

theorem pa_dvd_add_cancel {d x y : A} (hx : dvdA A d x) (hxy : dvdA A d (addA A x y)) :
    dvdA A d y := by
  by_cases hd : d = zeroA A
  · subst hd
    rcases hx with ⟨q1, hq1⟩; rw [pa_zero_mul hPA] at hq1
    rcases hxy with ⟨q2, hq2⟩; rw [pa_zero_mul hPA] at hq2
    rw [← hq1, pa_zero_add hPA] at hq2
    exact ⟨zeroA A, by rw [pa_zero_mul hPA, hq2]⟩
  · rcases hx with ⟨q1, rfl⟩
    rcases hxy with ⟨q2, hq2⟩
    have hle : leA A q1 q2 := by
      rcases pa_le_total hPA q1 q2 with h | h
      · exact h
      · rcases h with ⟨e, he⟩
        rw [← he, pa_mul_add hPA, pa_add_assoc hPA] at hq2
        have h0 := pa_add_left_cancel hPA (hq2.symm.trans (pa_add_zero hPA _).symm)
        have he0 := (pa_add_eq_zero_iff hPA).mp h0
        have heq0 : mulA A d e = zeroA A := he0.1
        rcases (pa_mul_eq_zero_iff hPA).mp heq0 with hdz | hez
        · exact False.elim (hd hdz)
        · subst hez; rw [pa_add_zero hPA] at he; rw [he]; exact pa_le_refl hPA _
    rcases hle with ⟨k, rfl⟩
    rw [pa_mul_add hPA] at hq2
    exact ⟨k, pa_add_left_cancel hPA hq2⟩

theorem pa_dvd_one_iff {d : A} : dvdA A d (ofNatA A 1) ↔ d = ofNatA A 1 := by
  constructor
  · rintro ⟨q, hq⟩
    rcases pa_cases hPA d with rfl | ⟨d0, rfl⟩
    · rw [pa_zero_mul hPA] at hq; exact False.elim (pa_succ_ne_zero hPA _ hq.symm)
    · rcases pa_cases hPA q with rfl | ⟨q0, rfl⟩
      · rw [pa_mul_zero hPA] at hq; exact False.elim (pa_succ_ne_zero hPA _ hq.symm)
      · rw [pa_mul_succ hPA, pa_add_succ hPA] at hq
        have h0 := pa_succ_inj hPA hq
        have h0' := (pa_add_eq_zero_iff hPA).mp h0
        rw [h0'.2]; rfl
  · rintro rfl; exact pa_dvd_refl hPA _

theorem pa_mod_eq_zero_iff_dvd {a b : A} (hb : b ≠ zeroA A) :
    modA A a b = zeroA A ↔ dvdA A b a := by
  constructor
  · intro h
    refine ⟨divA A a b, ?_⟩
    have h1 := pa_div_add_mod hPA a b hb
    rw [h, pa_add_zero hPA] at h1
    exact h1.symm
  · rintro ⟨q, rfl⟩
    refine (pa_divMod_of_spec hPA (Or.inr ⟨hb, (pa_add_zero hPA _).symm, ?_⟩)).2
    rcases pa_cases hPA b with rfl | ⟨b', rfl⟩
    · exact False.elim (hb rfl)
    · exact ⟨b', pa_zero_add hPA _⟩

theorem pa_mod_eq_of_lt {a b : A} (h : ltA A a b) : modA A a b = a := by
  have hb : b ≠ zeroA A := fun hb0 => pa_not_lt_zero hPA a (hb0 ▸ h)
  exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, by rw [pa_mul_zero hPA, pa_zero_add hPA], h⟩)).2

theorem pa_mod_add_mul_right (a k b : A) : modA A (addA A a (mulA A k b)) b = modA A a b := by
  by_cases hb : b = zeroA A
  · subst hb; simp [pa_mod_zero hPA, pa_mul_zero hPA, pa_add_zero hPA]
  · have hspec := pa_div_add_mod hPA a b hb
    have hlt := pa_mod_lt hPA a b hb
    refine (pa_divMod_of_spec hPA (q := addA A (divA A a b) k) (r := modA A a b) (Or.inr ⟨hb, ?_,
      hlt⟩)).2
    calc addA A a (mulA A k b)
        = addA A (addA A (mulA A b (divA A a b)) (modA A a b)) (mulA A b k) := by
            rw [← hspec, pa_mul_comm hPA k b]
      _ = addA A (addA A (mulA A b (divA A a b)) (mulA A b k)) (modA A a b) := by
            rw [pa_add_assoc hPA, pa_add_comm hPA (modA A a b), ← pa_add_assoc hPA]
      _ = addA A (mulA A b (addA A (divA A a b) k)) (modA A a b) := by
            rw [pa_mul_add hPA]

theorem pa_definableFun2_div : DefinableFun2 A (divA A) := by
  -- Vars: x (0 = a), y (1 = b), z (2 = q)
  let φZero : L_arith.BoundedFormula Empty 3 :=
    eqFA (bvarA 1) tZero ⊓ eqFA (bvarA 2) tZero
  let φPos : L_arith.BoundedFormula Empty 3 :=
    (eqFA (bvarA 1) tZero).not ⊓
      BoundedFormula.ex
        (eqFA (bvarA 0) (tAdd (tMul (bvarA 1) (bvarA 2)) (bvarA 3)) ⊓
          BoundedFormula.ex (eqFA (tAdd (bvarA 3) (tSucc (bvarA 4))) (bvarA 1)))
  refine ⟨0, Fin.elim0, φZero ⊔ φPos, fun a b q => ?_⟩
  simp only [φZero, φPos, eqFA, bvarA, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr,
    snoc_apply']
  constructor
  · intro hq
    subst hq
    rcases pa_divModSpec_div_mod hPA a b with ⟨hb, hq0, _⟩ | ⟨hb, heq, r, hr⟩
    · left; exact ⟨hb, hq0⟩
    · right; exact ⟨hb, modA A a b, heq, r, hr⟩
  · rintro (⟨hb, hq0⟩ | ⟨hb, r, heq, w, hw⟩)
    · exact (pa_divMod_of_spec hPA (Or.inl ⟨hb, hq0, rfl⟩)).1
    · exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, ⟨w, hw⟩⟩)).1

theorem pa_definableFun2_mod : DefinableFun2 A (modA A) := by
  -- Vars: x (0 = a), y (1 = b), z (2 = r)
  let φZero : L_arith.BoundedFormula Empty 3 :=
    eqFA (bvarA 1) tZero ⊓ eqFA (bvarA 2) (bvarA 0)
  let φPos : L_arith.BoundedFormula Empty 3 :=
    (eqFA (bvarA 1) tZero).not ⊓
      BoundedFormula.ex
        (eqFA (bvarA 0) (tAdd (tMul (bvarA 1) (bvarA 3)) (bvarA 2)) ⊓
          BoundedFormula.ex (eqFA (tAdd (bvarA 2) (tSucc (bvarA 4))) (bvarA 1)))
  refine ⟨0, Fin.elim0, φZero ⊔ φPos, fun a b r => ?_⟩
  simp only [φZero, φPos, eqFA, bvarA, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr,
    snoc_apply']
  constructor
  · intro hr
    subst hr
    rcases pa_divModSpec_div_mod hPA a b with ⟨hb, _, hr0⟩ | ⟨hb, heq, w, hw⟩
    · left; exact ⟨hb, hr0⟩
    · right; exact ⟨hb, divA A a b, heq, w, hw⟩
  · rintro (⟨hb, hr0⟩ | ⟨hb, q, heq, w, hw⟩)
    · exact (pa_divMod_of_spec hPA (Or.inl ⟨hb, rfl, hr0⟩)).2
    · exact (pa_divMod_of_spec hPA (Or.inr ⟨hb, heq, ⟨w, hw⟩⟩)).2

theorem pa_definableFun2_sub : DefinableFun2 A (subA A) := by
  -- Vars: 0 = a, 1 = b, 2 = d
  let φ : L_arith.BoundedFormula Empty 3 :=
    (eqFA (tAdd (bvarA 1) (bvarA 2)) (bvarA 0)) ⊔
    ((BoundedFormula.ex (eqFA (tAdd (bvarA 1) (bvarA 3)) (bvarA 0))).not ⊓ eqFA (bvarA 2) tZero)
  refine ⟨0, Fin.elim0, φ, fun a b d => ?_⟩
  simp only [φ, eqFA, bvarA, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_var, realize_tZero, realize_tAdd, Sum.elim_inr]
  have hv0 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d : Fin 3 → A) 0 = a := by
    dsimp [Fin.snoc]
  have hv1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d : Fin 3 → A) 1 = b := by
    dsimp [Fin.snoc]
  have hv2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d : Fin 3 → A) 2 = d := by
    dsimp [Fin.snoc]
  have hw0 : ∀ w : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d) w : Fin 4 → A) 0 = a :=
    fun _ => by dsimp [Fin.snoc]
  have hw1 : ∀ w : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d) w : Fin 4 → A) 1 = b :=
    fun _ => by dsimp [Fin.snoc]
  have hw3 : ∀ w : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) a) b) d) w : Fin 4 → A) 3 = w :=
    fun _ => by dsimp [Fin.snoc]
  simp only [hv0, hv1, hv2, hw0, hw1, hw3]
  constructor
  · intro hd
    subst hd
    by_cases hex : ∃ w : A, addA A b w = a
    · left; exact pa_add_sub_of_le hex
    · right; refine ⟨hex, ?_⟩; simp [subA, dite_eq_right hex]
  · rintro (heq | ⟨hno, hd0⟩)
    · exact pa_sub_eq_of_add_eq hPA heq
    · rw [subA, dite_eq_right hno, hd0]

omit hPA in theorem pa_definable2_dvd : Definable2 A (dvdA A) :=
  ⟨0, Fin.elim0, BoundedFormula.ex (eqFA (tMul (bvarA 0) (bvarA 2)) (bvarA 1)),
    fun d x => by
      simp only [dvdA, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        Term.realize_var, realize_tMul, Sum.elim_inr]
      have hv0 : ∀ q : A, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) d) x) q : Fin 3 →
        A) 0 = d := fun _ => by dsimp [Fin.snoc]
      have hv1 : ∀ q : A, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) d) x) q : Fin 3 →
        A) 1 = x := fun _ => by dsimp [Fin.snoc]
      have hv2 : ∀ q : A, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → A) d) x) q : Fin 3 →
        A) 2 = q := fun _ => by dsimp [Fin.snoc]
      simp only [hv0, hv1, hv2]⟩

end DivModOps

theorem divA_nat (a b : ℕ) : divA ℕ a b = a / b := by
  refine (pa_divMod_of_spec nat_models_PA (q := a / b) (r := a % b) ?_).1
  by_cases hb : b = 0
  · subst hb; left; simp [zeroA_nat]
  · right; refine ⟨hb, ?_, ?_⟩
    · simp only [addA_nat, mulA_nat]; exact (Nat.div_add_mod a b).symm
    · simp only [ltA_nat]; exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

theorem modA_nat (a b : ℕ) : modA ℕ a b = a % b := by
  refine (pa_divMod_of_spec nat_models_PA (q := a / b) (r := a % b) ?_).2
  by_cases hb : b = 0
  · subst hb; left; simp [zeroA_nat]
  · right; refine ⟨hb, ?_, ?_⟩
    · simp only [addA_nat, mulA_nat]; exact (Nat.div_add_mod a b).symm
    · simp only [ltA_nat]; exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

theorem subA_nat (a b : ℕ) : subA ℕ a b = a - b := by
  by_cases h : b ≤ a
  · exact pa_sub_eq_of_add_eq nat_models_PA (show addA ℕ b (a - b) = a from Nat.add_sub_of_le h)
  · have hno : ¬ ∃ d : ℕ, addA ℕ b d = a := fun ⟨d, hd⟩ => by
      rw [addA_nat] at hd; omega
    rw [subA, dite_eq_right hno, zeroA_nat]; omega

theorem dvdA_nat (d x : ℕ) : dvdA ℕ d x ↔ d ∣ x :=
  exists_congr fun _ => eq_comm

/-! ### Triangular Numbers and Cantor Pairing -/

section ClassicalCantor

/-- Triangular number `n * (n + 1) / 2` in any `L_arith`-structure. -/
noncomputable def triA (A : Type) [L_arith.Structure A] (n : A) : A :=
  divA A (mulA A n (succA A n)) (ofNatA A 2)

/-- Cantor pairing `cPairA A x y = tri (x + y) + x`. -/
noncomputable def cPairA (A : Type) [L_arith.Structure A] (x y : A) : A :=
  addA A (triA A (addA A x y)) x

open Classical in
/-- Cantor unpairing `(x, y)` in any `L_arith`-structure. -/
noncomputable def cUnpairA (A : Type) [L_arith.Structure A] (z : A) : A × A :=
  let s : A :=
    if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
        ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
    then Classical.choose h else zeroA A
  let x := subA A z (triA A s)
  (x, subA A s x)

noncomputable def cFstA (A : Type) [L_arith.Structure A] (z : A) : A := (cUnpairA A z).1
noncomputable def cSndA (A : Type) [L_arith.Structure A] (z : A) : A := (cUnpairA A z).2

end ClassicalCantor

section CantorPA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definableFun1_tri : DefinableFun1 A (triA A) :=
  DefinableFun1.app2 (pa_definableFun2_div hPA)
    (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.id DefinableFun1.succ)
    (DefinableFun1.const (ofNatA A 2))

theorem pa_definableFun2_cPair : DefinableFun2 A (cPairA A) := by
  -- Define `(x, y, z) ↦ z = tri (x + y) + x` via
  -- `∃ sum tr, x + y = sum ∧ φt sum tr ∧ z = tr + x`.
  -- Variables: `pst` (0..kt-1), `x` (kt), `y` (kt+1), `z` (kt+2), `sum` (kt+3), `tr` (kt+4).
  rcases pa_definableFun1_tri hPA with ⟨kt, pst, φt, hφt⟩
  let idxT2 : Fin (kt + 2) → Fin (kt + 5) := fun i =>
    if h : i.val < kt then ⟨i.val, by omega⟩
    else if h' : i.val = kt then ⟨kt + 3, by omega⟩
    else ⟨kt + 4, by omega⟩
  refine ⟨kt, pst, BoundedFormula.ex (BoundedFormula.ex
    (eqFA (tAdd (bvarA ⟨kt, by omega⟩) (bvarA ⟨kt + 1, by omega⟩)) (bvarA ⟨kt + 3, by omega⟩) ⊓
     reindex idxT2 φt ⊓
     eqFA (bvarA ⟨kt + 2, by omega⟩) (tAdd (bvarA ⟨kt + 4, by omega⟩) (bvarA ⟨kt, by omega⟩)))),
    fun x y z => ?_⟩
  simp only [eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    BoundedFormula.realize_bdEqual, Term.realize_var, realize_tAdd, Sum.elim_inr]
  have hcomp : ∀ s tr : A,
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr ∘ idxT2 =
        Fin.snoc (Fin.snoc pst s) tr := fun s tr => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxT2]
    by_cases h1' : i < kt
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = kt
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  have h0 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt, by omega⟩ = x :=
    fun s tr => by
      rw [snoc_lt (n := kt + 4) _ _ kt (by omega), snoc_lt (n := kt + 3) _ _ kt (by omega),
        snoc_lt (n := kt + 2) _ _ kt (by omega), snoc_lt (n := kt + 1) _ _ kt (by omega),
        snoc_eq (n := kt) _ _ kt rfl]
  have h1 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 1, by omega⟩ = y :=
    fun s tr => by
      rw [snoc_lt (n := kt + 4) _ _ (kt + 1) (by omega),
        snoc_lt (n := kt + 3) _ _ (kt + 1) (by omega),
        snoc_lt (n := kt + 2) _ _ (kt + 1) (by omega), snoc_eq (n := kt + 1) _ _ (kt + 1) rfl]
  have h2 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 2, by omega⟩ = z :=
    fun s tr => by
      rw [snoc_lt (n := kt + 4) _ _ (kt + 2) (by omega),
        snoc_lt (n := kt + 3) _ _ (kt + 2) (by omega),
        snoc_eq (n := kt + 2) _ _ (kt + 2) rfl]
  have h3 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 3, by omega⟩ = s :=
    fun s tr => by rw [snoc_lt (n := kt + 4) _ _ (kt + 3) (by omega),
      snoc_eq (n := kt + 3) _ _ (kt + 3) rfl]
  have h4 : ∀ s tr : A,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc pst x) y) z) s) tr : Fin (kt + 5) →
        A) ⟨kt + 4, by omega⟩ = tr :=
    fun s tr => by rw [snoc_eq (n := kt + 4) _ _ (kt + 4) rfl]
  simp only [h0, h1, h2, h3, h4]
  constructor
  · intro hc
    refine ⟨addA A x y, triA A (addA A x y), ⟨rfl, ?_⟩, ?_⟩
    · rw [hcomp]; exact (hφt _ _).mp rfl
    · exact hc.symm
  · rintro ⟨s, tr, ⟨hs_eq, ht_eq⟩, hz_eq⟩
    rw [hcomp] at ht_eq
    have hs' : addA A x y = s := hs_eq
    have htr' : triA A s = tr := (hφt s tr).mpr ht_eq
    have hz' : z = addA A tr x := hz_eq
    rw [hz', ← htr', ← hs']; rfl

theorem pa_even_mul_succ (n : A) : ∃ t : A, mulA A n (succA A n) = mulA A (ofNatA A 2) t := by
  refine pa_induction hPA (P := fun n => ∃ t : A, mulA A n (succA A n) = mulA A (ofNatA A 2) t)
    ?_ ?_ ?_ n
  · exact Definable1.ex
      ⟨0, Fin.elim0, eqFA (tMul (bvarA 0) (tSucc (bvarA 0))) (tMul (numTerm 2) (bvarA 1)),
        fun n t => by simp [eqFA, BoundedFormula.realize_bdEqual, bvarA, Term.realize_var,
          realize_tMul, realize_tSucc, realize_numTerm, snoc_apply']⟩
  · exact ⟨zeroA A, by rw [pa_zero_mul hPA, pa_mul_zero hPA]⟩
  · rintro m ⟨t, ht⟩
    refine ⟨addA A t (succA A m), ?_⟩
    have h2 : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    have h2m : mulA A (ofNatA A 2) (succA A m) = addA A (succA A m) (succA A m) := by
      rw [h2, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
    calc mulA A (succA A m) (succA A (succA A m))
        = addA A (mulA A (succA A m) (succA A m)) (succA A m) := pa_mul_succ hPA _ _
      _ = addA A (addA A (mulA A m (succA A m)) (succA A m)) (succA A m) := by
            rw [pa_succ_mul hPA]
      _ = addA A (mulA A m (succA A m)) (addA A (succA A m) (succA A m)) := by
            rw [pa_add_assoc hPA]
      _ = addA A (mulA A (ofNatA A 2) t) (mulA A (ofNatA A 2) (succA A m)) := by
            rw [ht, h2m]
      _ = mulA A (ofNatA A 2) (addA A t (succA A m)) := (pa_mul_add hPA _ _ _).symm

theorem pa_mul_two_tri (n : A) : mulA A (ofNatA A 2) (triA A n) = mulA A n (succA A n) := by
  rcases pa_even_mul_succ hPA n with ⟨t, ht⟩
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have hdiv : divA A (mulA A n (succA A n)) (ofNatA A 2) = t := by
    rw [ht]; exact pa_div_mul_cancel_left hPA h2ne
  rw [triA, hdiv, ht]

theorem pa_tri_zero : triA A (zeroA A) = zeroA A := by
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have h := pa_mul_two_tri hPA (zeroA A)
  rw [pa_zero_mul hPA] at h
  rcases (pa_mul_eq_zero_iff hPA).mp h with h2z | htz
  · exact False.elim (h2ne h2z)
  · exact htz

theorem pa_tri_succ (n : A) : triA A (succA A n) = addA A (triA A n) (succA A n) := by
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have h1 := pa_mul_two_tri hPA (succA A n)
  have h2 : mulA A (ofNatA A 2) (addA A (triA A n) (succA A n)) =
      mulA A (succA A n) (succA A (succA A n)) := by
    have h2def : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    rw [pa_mul_add hPA, pa_mul_two_tri hPA n]
    calc addA A (mulA A n (succA A n)) (mulA A (ofNatA A 2) (succA A n))
        = addA A (mulA A n (succA A n)) (addA A (succA A n) (succA A n)) := by
            rw [h2def, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
      _ = addA A (addA A (mulA A n (succA A n)) (succA A n)) (succA A n) := by
            rw [pa_add_assoc hPA]
      _ = addA A (mulA A (succA A n) (succA A n)) (succA A n) := by
            rw [← pa_succ_mul hPA]
      _ = mulA A (succA A n) (succA A (succA A n)) := (pa_mul_succ hPA _ _).symm
  have hmul := h1.trans h2.symm
  -- Cancel `ofNatA A 2` via `divA _ 2`:
  have hdiv := congrArg (fun x => divA A x (ofNatA A 2)) hmul
  simpa only [pa_div_mul_cancel_left hPA h2ne] using hdiv

theorem pa_lt_tri_succ (n : A) : ltA A n (triA A (succA A n)) := by
  refine ⟨triA A n, ?_⟩
  rw [pa_tri_succ hPA, pa_add_comm hPA (triA A n) (succA A n), pa_add_succ hPA, ← pa_succ_add hPA]

theorem pa_tri_mono {m n : A} (h : leA A m n) : leA A (triA A m) (triA A n) := by
  rcases h with ⟨d, rfl⟩
  have hP : ∀ k : A, leA A (triA A m) (triA A (addA A m k)) := by
    refine pa_induction hPA ?_ ?_ ?_
    · exact Definable1.comp2 Definable2.le (DefinableFun1.const (triA A m))
        (DefinableFun1.comp (pa_definableFun1_tri hPA) (DefinableFun1.add_left m))
    · rw [pa_add_zero hPA]; exact pa_le_refl hPA _
    · intro k ih
      rw [pa_add_succ hPA, pa_tri_succ hPA]
      exact pa_le_trans hPA ih ⟨succA A (addA A m k), rfl⟩
  exact hP d

theorem pa_cUnpair_cPair (x y : A) : cUnpairA A (cPairA A x y) = (x, y) := by
  classical
  let z := cPairA A x y
  let s₀ := addA A x y
  have hz_lt : ltA A z (triA A (succA A s₀)) := by
    rw [pa_tri_succ hPA]
    have hlt_xy : ltA A x (succA A s₀) := ⟨y, by rw [pa_add_succ hPA]⟩
    rcases hlt_xy with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    dsimp only [z, cPairA]
    rw [pa_add_assoc hPA, hw]
  have hP : Definable1 A (fun t => ltA A z (triA A (succA A t))) :=
    Definable1.comp2 Definable2.lt (DefinableFun1.const z)
      (DefinableFun1.comp (pa_definableFun1_tri hPA) DefinableFun1.succ)
  have hex : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u)) :=
    pa_least_number hPA hP ⟨s₀, hz_lt⟩
  let s : A := Classical.choose hex
  have hs_spec := Classical.choose_spec hex
  have hs_eq_s0 : s = s₀ := by
    rcases pa_lt_trichotomy hPA s s₀ with hlt | h_eq | hgt
    · -- `s < s₀` ⇒ `s + 1 ≤ s₀` ⇒ `triA (s+1) ≤ triA s₀ ≤ z`, contradicting `z < triA (s+1)`
      rcases hlt with ⟨d, hd⟩
      have hle1 : leA A (succA A s) s₀ := ⟨d, by rw [← hd, pa_add_succ hPA, ← pa_succ_add hPA]⟩
      have hle2 : leA A (triA A (succA A s)) (triA A s₀) := pa_tri_mono hPA hle1
      have hle3 : leA A (triA A s₀) z := ⟨x, rfl⟩
      have hself : ltA A z z := pa_lt_of_lt_of_le hPA hs_spec.1 (pa_le_trans hPA hle2 hle3)
      exact False.elim (pa_lt_irrefl hPA z hself)
    · exact h_eq
    · exact False.elim (hs_spec.2 s₀ hgt hz_lt)
  have hs_def : (if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
      then Classical.choose h else zeroA A) = s := dite_eq_left hex
  change (subA A z (triA A (if h : _ then Classical.choose h else zeroA A)),
        subA A (if h : _ then Classical.choose h else zeroA A)
          (subA A z (triA A (if h : _ then Classical.choose h else zeroA A)))) = (x, y)
  rw [hs_def, hs_eq_s0]
  have hx' : subA A z (triA A s₀) = x := pa_sub_add_cancel hPA (triA A s₀) x
  have hy' : subA A s₀ x = y := pa_sub_add_cancel hPA x y
  rw [hx', hy']

theorem pa_cPair_cUnpair (z : A) : cPairA A (cFstA A z) (cSndA A z) = z := by
  classical
  have hP : Definable1 A (fun t => ltA A z (triA A (succA A t))) :=
    Definable1.comp2 Definable2.lt (DefinableFun1.const z)
      (DefinableFun1.comp (pa_definableFun1_tri hPA) DefinableFun1.succ)
  have hex : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u)) :=
    pa_least_number hPA hP ⟨z, pa_lt_tri_succ hPA z⟩
  let s : A := Classical.choose hex
  have hs_spec := Classical.choose_spec hex
  have hs_def : (if h : ∃ t : A, ltA A z (triA A (succA A t)) ∧
      ∀ u : A, ltA A u t → ¬ ltA A z (triA A (succA A u))
      then Classical.choose h else zeroA A) = s := dite_eq_left hex
  have htri_le : leA A (triA A s) z := by
    rcases pa_cases hPA s with hs0 | ⟨s', hs'⟩
    · rw [hs0, pa_tri_zero hPA]; exact pa_zero_le hPA z
    · have hlt' : ltA A s' s := ⟨zeroA A, by rw [hs', pa_add_succ hPA, pa_add_zero hPA]⟩
      have hnot : ¬ ltA A z (triA A s) := by simpa only [← hs'] using hs_spec.2 s' hlt'
      rcases pa_le_total hPA (triA A s) z with hle | hlt
      · exact hle
      · by_cases heq : z = triA A s
        · exact heq ▸ pa_le_refl hPA _
        · exact False.elim (hnot ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, heq⟩))
  have hx_lt : ltA A (subA A z (triA A s)) (succA A s) := by
    have hlt1 : ltA A z (triA A (succA A s)) := hs_spec.1
    rw [pa_tri_succ hPA] at hlt1
    conv at hlt1 => lhs; rw [← pa_add_sub_of_le htri_le]
    rcases hlt1 with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [pa_add_assoc hPA] at hw
    exact pa_add_left_cancel hPA hw
  have hx_le : leA A (subA A z (triA A s)) s := (pa_lt_succ_iff_le hPA).mp hx_lt
  have hxy : addA A (subA A z (triA A s)) (subA A s (subA A z (triA A s))) = s :=
    pa_add_sub_of_le hx_le
  change cPairA A (subA A z (triA A _)) (subA A _ (subA A z (triA A _))) = z
  rw [hs_def]
  simp only [cPairA, hxy]
  exact pa_add_sub_of_le htri_le

theorem pa_cPair_inj {x₁ y₁ x₂ y₂ : A} (h : cPairA A x₁ y₁ = cPairA A x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg (cUnpairA A) h
  rw [pa_cUnpair_cPair hPA, pa_cUnpair_cPair hPA] at h1
  exact Prod.ext_iff.mp h1

theorem pa_definableFun1_cFst : DefinableFun1 A (cFstA A) := by
  rcases pa_definableFun2_cPair hPA with ⟨kp, psp, φp, hφp⟩
  -- `cFst z = x ↔ ∃ y, cPair x y = z`
  -- Vars: psp (0..kp-1), z (kp), x (kp+1), y (kp+2)
  let idxP : Fin (kp + 3) → Fin (kp + 3) := fun i =>
    if h : i.val < kp then ⟨i.val, by omega⟩
    else if h1 : i.val = kp then ⟨kp + 1, by omega⟩
    else if h2 : i.val = kp + 1 then ⟨kp + 2, by omega⟩
    else ⟨kp, by omega⟩
  refine ⟨kp, psp, BoundedFormula.ex (reindex idxP φp), fun z x => ?_⟩
  simp only [BoundedFormula.realize_ex, realize_reindex]
  have hcomp : ∀ y : A, Fin.snoc (Fin.snoc (Fin.snoc psp z) x) y ∘ idxP =
      Fin.snoc (Fin.snoc (Fin.snoc psp x) y) z := fun y => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxP]
    by_cases h1' : i < kp
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = kp
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kp + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hx
    refine ⟨cSndA A z, ?_⟩
    rw [hcomp]; exact (hφp x (cSndA A z) z).mp (by rw [← hx, pa_cPair_cUnpair hPA])
  · rintro ⟨y, hy⟩
    rw [hcomp] at hy
    have hp := (hφp x y z).mpr hy
    have hu := congrArg (cUnpairA A) hp
    rw [pa_cUnpair_cPair hPA] at hu
    exact (Prod.ext_iff.mp hu).1.symm

theorem pa_definableFun1_cSnd : DefinableFun1 A (cSndA A) := by
  rcases pa_definableFun2_cPair hPA with ⟨kp, psp, φp, hφp⟩
  -- `cSnd z = y ↔ ∃ x, cPair x y = z`
  -- Vars: psp (0..kp-1), z (kp), y (kp+1), x (kp+2)
  let idxP : Fin (kp + 3) → Fin (kp + 3) := fun i =>
    if h : i.val < kp then ⟨i.val, by omega⟩
    else if h1 : i.val = kp then ⟨kp + 2, by omega⟩
    else if h2 : i.val = kp + 1 then ⟨kp + 1, by omega⟩
    else ⟨kp, by omega⟩
  refine ⟨kp, psp, BoundedFormula.ex (reindex idxP φp), fun z y => ?_⟩
  simp only [BoundedFormula.realize_ex, realize_reindex]
  have hcomp : ∀ x : A, Fin.snoc (Fin.snoc (Fin.snoc psp z) y) x ∘ idxP =
      Fin.snoc (Fin.snoc (Fin.snoc psp x) y) z := fun x => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxP]
    by_cases h1' : i < kp
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = kp
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kp + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hy
    refine ⟨cFstA A z, ?_⟩
    rw [hcomp]; exact (hφp (cFstA A z) y z).mp (by rw [← hy, pa_cPair_cUnpair hPA])
  · rintro ⟨x, hx⟩
    rw [hcomp] at hx
    have hp := (hφp x y z).mpr hx
    have hu := congrArg (cUnpairA A) hp
    rw [pa_cUnpair_cPair hPA] at hu
    exact (Prod.ext_iff.mp hu).2.symm

theorem pa_cFst_le (z : A) : leA A (cFstA A z) z := by
  have hz : z = addA A (triA A (addA A (cFstA A z) (cSndA A z))) (cFstA A z) :=
    (pa_cPair_cUnpair hPA z).symm
  exact ⟨triA A (addA A (cFstA A z) (cSndA A z)), by rw [pa_add_comm hPA]; exact hz.symm⟩

theorem pa_cSnd_le (z : A) : leA A (cSndA A z) z := by
  by_cases hz0 : z = zeroA A
  · subst hz0
    have h0 : cPairA A (zeroA A) (zeroA A) = zeroA A := by
      simp [cPairA, pa_add_zero hPA, pa_tri_zero hPA]
    have hs0 := (congrArg (fun t => (cUnpairA A t).2) h0).symm
    rw [pa_cUnpair_cPair hPA] at hs0
    change cSndA A (zeroA A) = zeroA A at hs0
    rw [hs0]; exact pa_zero_le hPA _
  · have htri : leA A (cSndA A z) (cPairA A (cFstA A z) (cSndA A z)) := by
      have h1 : leA A (cSndA A z) (addA A (cFstA A z) (cSndA A z)) :=
        ⟨cFstA A z, pa_add_comm hPA _ _⟩
      rcases pa_cases hPA (addA A (cFstA A z) (cSndA A z)) with hxy0 | ⟨u, hu⟩
      · have he := (pa_add_eq_zero_iff hPA).mp hxy0
        have hc : cPairA A (cFstA A z) (cSndA A z) = zeroA A := by
          rw [cPairA, hxy0, pa_tri_zero hPA, he.1, pa_add_zero hPA]
        rw [pa_cPair_cUnpair hPA] at hc
        exact False.elim (hz0 hc)
      · have hle_tri : leA A (addA A (cFstA A z) (cSndA A z))
            (triA A (addA A (cFstA A z) (cSndA A z))) := by
          rw [hu]
          rcases pa_lt_tri_succ hPA u with ⟨w, hw⟩
          exact ⟨w, by rw [pa_succ_add hPA, ← pa_add_succ hPA, hw]⟩
        exact pa_le_trans hPA (pa_le_trans hPA h1 hle_tri) ⟨cFstA A z, rfl⟩
    simpa only [pa_cPair_cUnpair hPA] using htri

end CantorPA

section Definable2Combinators

variable {A : Type} [L_arith.Structure A]

theorem Definable1.equiv {P Q : A → Prop} (h : ∀ x, P x ↔ Q x) (hQ : Definable1 A Q) :
    Definable1 A P := by
  have heq : P = Q := funext fun x => propext (h x)
  rwa [heq]

theorem Definable2.equiv {R₁ R₂ : A → A → Prop} (h : ∀ x y, R₁ x y ↔ R₂ x y)
    (h2 : Definable2 A R₂) : Definable2 A R₁ := by
  have heq : R₁ = R₂ := funext fun x => funext fun y => propext (h x y)
  rwa [heq]

theorem DefinableFun2.fst : DefinableFun2 A (fun x _ => x) :=
  ⟨0, Fin.elim0, eqFA (bvarA 0) (bvarA 2), fun x y z => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.snd : DefinableFun2 A (fun _ y => y) :=
  ⟨0, Fin.elim0, eqFA (bvarA 1) (bvarA 2), fun x y z => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.const (c : A) : DefinableFun2 A (fun _ _ => c) :=
  ⟨1, ![c], eqFA (bvarA 0) (bvarA 3), fun x y z => by
    simp only [eqFA,
      BoundedFormula.realize_bdEqual, bvarA, Term.realize_var, Sum.elim_inr, snoc_apply']
    rfl⟩

theorem DefinableFun2.comp_left {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun2 A (fun x _ => f x) := by
  rcases hf with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 2) → Fin (k + 3) := fun i =>
    if h : i.val < k then ⟨i.val, by omega⟩
    else if h' : i.val = k then ⟨k, by omega⟩
    else ⟨k + 2, by omega⟩
  refine ⟨k, ps, reindex idx φ, fun x y z => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z ∘ idx = Fin.snoc (Fin.snoc ps x) z := by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx]
    by_cases h1' : i < k
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = k
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_eq _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  rw [realize_reindex, hcomp, ← hφ x z]

theorem DefinableFun2.comp_right {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun2 A (fun _ y => f y) := by
  rcases hf with ⟨k, ps, φ, hφ⟩
  let idx : Fin (k + 2) → Fin (k + 3) := fun i =>
    if h : i.val < k then ⟨i.val, by omega⟩
    else if h' : i.val = k then ⟨k + 1, by omega⟩
    else ⟨k + 2, by omega⟩
  refine ⟨k, ps, reindex idx φ, fun x y z => ?_⟩
  have hcomp : Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z ∘ idx = Fin.snoc (Fin.snoc ps y) z := by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx]
    by_cases h1' : i < k
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1']
    · by_cases h2' : i = k
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  rw [realize_reindex, hcomp, ← hφ y z]

theorem DefinableFun2.app2 {g : A → A → A} {f₁ f₂ : A → A → A}
    (hg : DefinableFun2 A g) (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    DefinableFun2 A (fun x y => g (f₁ x y) (f₂ x y)) := by
  rcases hg with ⟨kg, psg, φg, hφg⟩
  rcases hf₁ with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hf₂ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kg + (k₁ + k₂)
  let ps : Fin K → A := appendVec psg (appendVec ps₁ ps₂)
  -- Vars: ps (0..K-1), x (K), y (K+1), z (K+2), z1 (K+3), z2 (K+4)
  let idx1 : Fin (k₁ + 3) → Fin (K + 5) := fun i =>
    if h : i.val < k₁ then ⟨kg + i.val, by omega⟩
    else if h1 : i.val = k₁ then ⟨K, by omega⟩
    else if h2 : i.val = k₁ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 3, by omega⟩
  let idx2 : Fin (k₂ + 3) → Fin (K + 5) := fun i =>
    if h : i.val < k₂ then ⟨kg + k₁ + i.val, by omega⟩
    else if h1 : i.val = k₂ then ⟨K, by omega⟩
    else if h2 : i.val = k₂ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 4, by omega⟩
  let idxG : Fin (kg + 3) → Fin (K + 5) := fun i =>
    if h : i.val < kg then ⟨i.val, by omega⟩
    else if h1 : i.val = kg then ⟨K + 3, by omega⟩
    else if h2 : i.val = kg + 1 then ⟨K + 4, by omega⟩
    else ⟨K + 2, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxG φg)), fun x y z => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₁ x) y) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₁ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₂ x) y) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₂ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_eq _ _ _ (by omega),
            snoc_eq _ _ _ (by omega)]
  have hG : ∀ z1 z2 : A,
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z) z1) z2 ∘ idxG =
      Fin.snoc (Fin.snoc (Fin.snoc psg z1) z2) z := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxG, ps]
    by_cases h1' : i < kg
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kg
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = kg + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  constructor
  · intro hxyz
    refine ⟨f₁ x y, f₂ x y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x y (f₁ x y)).mp rfl
    · rw [h2]; exact (hφ₂ x y (f₂ x y)).mp rfl
    · rw [hG]; exact (hφg (f₁ x y) (f₂ x y) z).mp hxyz
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzG⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hG] at hzG
    rw [(hφ₁ x y z1).mpr hz1, (hφ₂ x y z2).mpr hz2, (hφg z1 z2 z).mpr hzG]

theorem Definable2.app2 {R : A → A → Prop} {f₁ f₂ : A → A → A}
    (hR : Definable2 A R) (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    Definable2 A (fun x y => R (f₁ x y) (f₂ x y)) := by
  rcases hR with ⟨kr, psr, φr, hφr⟩
  rcases hf₁ with ⟨k₁, ps₁, φ₁, hφ₁⟩
  rcases hf₂ with ⟨k₂, ps₂, φ₂, hφ₂⟩
  let K := kr + (k₁ + k₂)
  let ps : Fin K → A := appendVec psr (appendVec ps₁ ps₂)
  -- Vars: ps (0..K-1), x (K), y (K+1), z1 (K+2), z2 (K+3)
  let idx1 : Fin (k₁ + 3) → Fin (K + 4) := fun i =>
    if h : i.val < k₁ then ⟨kr + i.val, by omega⟩
    else if h1 : i.val = k₁ then ⟨K, by omega⟩
    else if h2 : i.val = k₁ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 2, by omega⟩
  let idx2 : Fin (k₂ + 3) → Fin (K + 4) := fun i =>
    if h : i.val < k₂ then ⟨kr + k₁ + i.val, by omega⟩
    else if h1 : i.val = k₂ then ⟨K, by omega⟩
    else if h2 : i.val = k₂ + 1 then ⟨K + 1, by omega⟩
    else ⟨K + 3, by omega⟩
  let idxR : Fin (kr + 2) → Fin (K + 4) := fun i =>
    if h : i.val < kr then ⟨i.val, by omega⟩
    else if h1 : i.val = kr then ⟨K + 2, by omega⟩
    else ⟨K + 3, by omega⟩
  refine ⟨K, ps, BoundedFormula.ex (BoundedFormula.ex
    (reindex idx1 φ₁ ⊓ reindex idx2 φ₂ ⊓ reindex idxR φr)), fun x y => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have h1 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx1 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₁ x) y) z1 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx1, ps]
    by_cases h1' : i < k₁
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_left _ _ _ (by omega)]
      exact congrArg ps₁ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₁
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₁ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_lt _ _ _ (by omega),
            snoc_eq _ _ _ (by omega), snoc_eq _ _ _ (by omega)]
  have h2 : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idx2 =
      Fin.snoc (Fin.snoc (Fin.snoc ps₂ x) y) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idx2, ps]
    by_cases h1' : i < k₂
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1',
        appendVec_right _ _ _ (by omega) (by omega), appendVec_right _ _ _ (by omega) (by omega)]
      exact congrArg ps₂ (Fin.ext (by dsimp only; omega))
    · by_cases h2' : i = k₂
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · by_cases h3' : i = k₂ + 1
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3', snoc_lt _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
            snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h3']
        · rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3', snoc_eq _ _ _ (by omega),
            snoc_eq _ _ _ (by omega)]
  have hR' : ∀ z1 z2 : A, Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) y) z1) z2 ∘ idxR =
      Fin.snoc (Fin.snoc psr z1) z2 := fun z1 z2 => by
    funext ⟨i, hi⟩; dsimp only [Function.comp_apply, idxR, ps]
    by_cases h1' : i < kr
    · rw [dite_eq_left h1', snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ (by omega),
        snoc_lt _ _ _ (by omega), snoc_lt _ _ _ h1', appendVec_left _ _ _ (by omega)]
    · by_cases h2' : i = kr
      · rw [dite_eq_right h1', dite_eq_left h2', snoc_lt _ _ _ (by omega), snoc_eq _ _ _ (by omega),
          snoc_lt _ _ _ (by omega), snoc_eq _ _ _ h2']
      · rw [dite_eq_right h1', dite_eq_right h2', snoc_eq _ _ _ (by omega),
          snoc_eq _ _ _ (by omega)]
  constructor
  · intro hrxy
    refine ⟨f₁ x y, f₂ x y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact (hφ₁ x y (f₁ x y)).mp rfl
    · rw [h2]; exact (hφ₂ x y (f₂ x y)).mp rfl
    · rw [hR']; exact (hφr (f₁ x y) (f₂ x y)).mp hrxy
  · rintro ⟨z1, z2, ⟨hz1, hz2⟩, hzr⟩
    rw [h1] at hz1; rw [h2] at hz2; rw [hR'] at hzr
    rw [(hφ₁ x y z1).mpr hz1, (hφ₂ x y z2).mpr hz2]
    exact (hφr z1 z2).mpr hzr

theorem Definable2.eq_fun2 {f₁ f₂ : A → A → A}
    (hf₁ : DefinableFun2 A f₁) (hf₂ : DefinableFun2 A f₂) :
    Definable2 A (fun x y => f₁ x y = f₂ x y) :=
  Definable2.app2 Definable2.eq_left_right hf₁ hf₂

theorem Definable2.comp_fun2 {P : A → Prop} {f : A → A → A}
    (hP : Definable1 A P) (hf : DefinableFun2 A f) :
    Definable2 A (fun x y => P (f x y)) :=
  Definable2.app2 (Definable2.of_left hP) hf hf

theorem Definable2.of_pair (hPA : A ⊨ PA) {R : A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cSndA A w))) :
    Definable2 A R := by
  refine Definable2.equiv (fun x y => ?_) (Definable2.comp_fun2 h (pa_definableFun2_cPair hPA))
  have hup := pa_cUnpair_cPair hPA x y
  have hf : cFstA A (cPairA A x y) = x := (Prod.ext_iff.mp hup).1
  have hs : cSndA A (cPairA A x y) = y := (Prod.ext_iff.mp hup).2
  rw [hf, hs]

theorem Definable1.ex_pair (hPA : A ⊨ PA) {R : A → A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cFstA A (cSndA A w)) (cSndA A (cSndA A w)))) :
    Definable1 A (fun x => ∃ y z : A, R x y z) := by
  have h2 : Definable2 A (fun x w => R x (cFstA A w) (cSndA A w)) :=
    Definable2.of_pair hPA h
  refine Definable1.equiv (fun x => ?_) (Definable1.ex h2)
  constructor
  · rintro ⟨y, z, hyz⟩
    refine ⟨cPairA A y z, ?_⟩
    have hup := pa_cUnpair_cPair hPA y z
    change R x (cUnpairA A (cPairA A y z)).1 (cUnpairA A (cPairA A y z)).2
    rw [hup]; exact hyz
  · rintro ⟨w, hw⟩
    exact ⟨cFstA A w, cSndA A w, hw⟩

theorem Definable1.all_pair (hPA : A ⊨ PA) {R : A → A → A → Prop}
    (h : Definable1 A (fun w => R (cFstA A w) (cFstA A (cSndA A w)) (cSndA A (cSndA A w)))) :
    Definable1 A (fun x => ∀ y z : A, R x y z) := by
  refine Definable1.equiv (fun x => ?_) (Definable1.ex_pair hPA
    (R := fun x y z => ¬ R x y z) h.not).not
  push Not; rfl

end Definable2Combinators

theorem triA_nat (n : ℕ) : triA ℕ n = n * (n + 1) / 2 := by
  simp [triA, divA_nat, mulA_nat, succA_nat, ofNatA_nat]

theorem cPairA_nat (x y : ℕ) : cPairA ℕ x y = x * 1 + (x + y) * (x + y + 1) / 2 := by
  simp [cPairA, triA_nat, addA_nat]; omega

theorem cPairA_nat_eq_cPair (x y : ℕ) : cPairA ℕ x y = (x + y) * (x + y + 1) / 2 + x := by
  simp [cPairA, triA_nat, addA_nat]

theorem cUnpairA_nat (z : ℕ) : cUnpairA ℕ z = (cFstA ℕ z, cSndA ℕ z) := rfl

/-! ### Gödel's `β`-Function and `pow2` in `A ⊨ PA` -/

/-- Gödel's `β`-function: `betaA A a b i := modA A a (succA A (mulA A (succA A i) b))`. -/
noncomputable def betaA (A : Type) [L_arith.Structure A] (a b i : A) : A :=
  modA A a (succA A (mulA A (succA A i) b))

/-- Specification of `p = 2 ^ n` via a `β`-sequence of doubling steps. -/
def pow2Spec (A : Type) [L_arith.Structure A] (n p : A) : Prop :=
  ∃ a b : A,
    betaA A a b (zeroA A) = ofNatA A 1 ∧
    (∀ i : A, ltA A i n →
      betaA A a b (succA A i) = mulA A (ofNatA A 2) (betaA A a b i)) ∧
    betaA A a b n = p

section ClassicalPow2

open Classical in
/-- Binary exponential `2^n` inside any `L_arith`-structure (defined via `β`-sequences). -/
noncomputable def pow2A (A : Type) [L_arith.Structure A] (n : A) : A :=
  if h : ∃ p : A, pow2Spec A n p then Classical.choose h else zeroA A

end ClassicalPow2

section BetaPow2PA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem pa_definableFun1_beta_left (a b : A) :
    DefinableFun1 A (fun i => betaA A a b i) :=
  DefinableFun1.app2 (g := modA A) (pa_definableFun2_mod hPA) (DefinableFun1.const a)
    (DefinableFun1.comp DefinableFun1.succ
      (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))

/-- Bezout's identity for coprime nonzero elements in `A ⊨ PA` (without subtraction). -/
theorem pa_bezout {u v : A} (hu : u ≠ zeroA A) (hv : v ≠ zeroA A) (hcop : coprimeA A u v) :
    ∃ s t : A, mulA A s u = addA A (mulA A t v) (ofNatA A 1) := by
  -- Predicate `d > 0 ∧ ∃ s t, s*u + d = t*v ∨ t*v + d = s*u`
  let P : A → Prop := fun d => ltA A (zeroA A) d ∧
    ∃ s t : A, addA A (mulA A s u) d = mulA A t v ∨ addA A (mulA A t v) d = mulA A s u
  have hP : Definable1 A P := by
    -- Vars: ps = ![u, v] (0 = u, 1 = v), 2 = d, 3 = s, 4 = t
    let φst : L_arith.BoundedFormula Empty 5 :=
      eqFA (tAdd (tMul (bvarA 3) (bvarA 0)) (bvarA 2)) (tMul (bvarA 4) (bvarA 1)) ⊔
      eqFA (tAdd (tMul (bvarA 4) (bvarA 1)) (bvarA 2)) (tMul (bvarA 3) (bvarA 0))
    let φd : L_arith.BoundedFormula Empty 3 :=
      BoundedFormula.ex (eqFA (tAdd tZero (tSucc (bvarA 3))) (bvarA 2)) ⊓
      BoundedFormula.ex (BoundedFormula.ex φst)
    refine ⟨2, ![u, v], φd, fun d => ?_⟩
    simp only [φd, φst, eqFA, bvarA, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_var,
      realize_tZero, realize_tSucc, realize_tAdd, realize_tMul, Sum.elim_inr, snoc_apply']
    rfl
  have hu_pos : ltA A (zeroA A) u := by
    rcases pa_cases hPA u with rfl | ⟨u', rfl⟩
    · exact False.elim (hu rfl)
    · exact ⟨u', pa_zero_add hPA _⟩
  have hPu : P u :=
    ⟨hu_pos, ofNatA A 1, zeroA A, Or.inr (by
      rw [pa_zero_mul hPA, pa_zero_add hPA, pa_ofNat_succ, pa_ofNat_zero,
        pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA])⟩
  have hv_pos : ltA A (zeroA A) v := by
    rcases pa_cases hPA v with rfl | ⟨v', rfl⟩
    · exact False.elim (hv rfl)
    · exact ⟨v', pa_zero_add hPA _⟩
  have hPv : P v :=
    ⟨hv_pos, zeroA A, ofNatA A 1, Or.inl (by
      rw [pa_zero_mul hPA, pa_zero_add hPA, pa_ofNat_succ, pa_ofNat_zero,
        pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA])⟩
  rcases pa_least_number hPA hP ⟨u, hPu⟩ with ⟨d, ⟨hd_pos, s, t, hst⟩, hmin⟩
  have hd0 : d ≠ zeroA A := fun hd0 => pa_not_lt_zero hPA (zeroA A) (hd0 ▸ hd_pos)
  have hd_dvd_left : ∀ {a b s' t' : A},
      (∀ r : A, ltA A r d → ¬ (ltA A (zeroA A) r ∧ ∃ x y : A,
        addA A (mulA A x a) r = mulA A y b ∨ addA A (mulA A y b) r = mulA A x a)) →
      leA A d a →
      (addA A (mulA A s' a) d = mulA A t' b ∨ addA A (mulA A t' b) d = mulA A s' a) →
      dvdA A d a := by
    intro a b s' t' hmin_ab hd_le_a hab
    let q := divA A a d
    let r := modA A a d
    have ha_eq : a = addA A (mulA A d q) r := pa_div_add_mod hPA a d hd0
    have hr_lt : ltA A r d := pa_mod_lt hPA a d hd0
    by_cases hr0 : r = zeroA A
    · refine ⟨q, ?_⟩; rw [ha_eq, hr0, pa_add_zero hPA]
    · have hr_pos : ltA A (zeroA A) r := by
        rcases pa_cases hPA r with hr0' | ⟨r', hr'⟩
        · exact False.elim (hr0 hr0')
        · exact ⟨r', by rw [pa_zero_add hPA, hr']⟩
      have hq0 : q ≠ zeroA A := by
        intro hqz
        rw [hqz, pa_mul_zero hPA, pa_zero_add hPA] at ha_eq
        rw [← ha_eq] at hr_lt
        exact pa_lt_irrefl hPA a (pa_lt_of_lt_of_le hPA hr_lt hd_le_a)
      rcases pa_cases hPA q with hqz | ⟨q', hqs⟩
      · exact False.elim (hq0 hqz)
      · refine False.elim (hmin_ab r hr_lt ⟨hr_pos, ?_⟩)
        rcases hab with heq | heq
        · -- `s'*a + d = t'*b` ⇒ `(q*t')*b + r = (q*s'+1)*a`
          refine ⟨succA A (mulA A q s'), mulA A q t', Or.inr ?_⟩
          calc addA A (mulA A (mulA A q t') b) r
              = addA A (mulA A q (mulA A t' b)) r := by rw [pa_mul_assoc hPA]
            _ = addA A (mulA A q (addA A (mulA A s' a) d)) r := by rw [← heq]
            _ = addA A (addA A (mulA A q (mulA A s' a)) (mulA A q d)) r := by rw [pa_mul_add hPA]
            _ = addA A (mulA A (mulA A q s') a) (addA A (mulA A d q) r) := by
                  rw [pa_add_assoc hPA, pa_mul_assoc hPA, pa_mul_comm hPA q d]
            _ = addA A (mulA A (mulA A q s') a) a := by rw [← ha_eq]
            _ = mulA A (succA A (mulA A q s')) a := (pa_succ_mul hPA _ _).symm
        · -- `t'*b + d = s'*a` ⇒ `s' ≠ 0`, write `q*s' = w + 1` ⇒ `w*a + r = (q*t')*b`
          have hs0 : s' ≠ zeroA A := by
            intro hsz
            rw [hsz, pa_zero_mul hPA] at heq
            have hde := (pa_add_eq_zero_iff hPA).mp heq
            exact hd0 hde.2
          rcases pa_cases hPA s' with hsz | ⟨s₀, hs₀⟩
          · exact False.elim (hs0 hsz)
          · have hqs_ne : mulA A q s' ≠ zeroA A := by
              intro h0
              rcases (pa_mul_eq_zero_iff hPA).mp h0 with hqz | hsz
              · exact hq0 hqz
              · exact hs0 hsz
            rcases pa_cases hPA (mulA A q s') with h0 | ⟨w, hw⟩
            · exact False.elim (hqs_ne h0)
            · refine ⟨w, mulA A q t', Or.inl ?_⟩
              have hmul_eq : mulA A q (addA A (mulA A t' b) d) = mulA A q (mulA A s' a) :=
                congrArg (mulA A q) heq
              rw [pa_mul_add hPA, ← pa_mul_assoc hPA, ← pa_mul_assoc hPA, hw,
                pa_succ_mul hPA] at hmul_eq
              -- `((q*t')*b) + q*d = w*a + a = w*a + (d*q + r)`
              have hmul_eq2 : addA A (mulA A (mulA A q t') b) (mulA A d q) =
                  addA A (addA A (mulA A w a) r) (mulA A d q) := by
                calc addA A (mulA A (mulA A q t') b) (mulA A d q)
                    = addA A (mulA A (mulA A q t') b) (mulA A q d) := by rw [pa_mul_comm hPA d q]
                  _ = addA A (mulA A w a) a := hmul_eq
                  _ = addA A (mulA A w a) (addA A (mulA A d q) r) := by rw [← ha_eq]
                  _ = addA A (addA A (mulA A w a) r) (mulA A d q) := by
                        rw [pa_add_assoc hPA, pa_add_comm hPA (mulA A d q) r, ← pa_add_assoc hPA]
              exact (pa_add_right_cancel hPA hmul_eq2).symm
  have hd_le_u : leA A d u := by
    rcases pa_le_total hPA d u with hle | hlt
    · exact hle
    · by_cases hdu : u = d
      · exact hdu ▸ pa_le_refl hPA _
      · exact False.elim (hmin u ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, hdu⟩) hPu)
  have hd_le_v : leA A d v := by
    rcases pa_le_total hPA d v with hle | hlt
    · exact hle
    · by_cases hdv : v = d
      · exact hdv ▸ pa_le_refl hPA _
      · exact False.elim (hmin v ((pa_lt_iff_le_and_ne hPA).mpr ⟨hlt, hdv⟩) hPv)
  have hdu : dvdA A d u := hd_dvd_left hmin hd_le_u hst
  have hdv : dvdA A d v := by
    refine hd_dvd_left (s' := t) (t' := s)
      (fun r hr ⟨hrp, x, y, hxy⟩ => hmin r hr ⟨hrp, y, x, hxy.symm⟩) hd_le_v ?_
    exact hst.symm
  have hd1 : d = ofNatA A 1 := hcop d hdu hdv
  rw [hd1] at hst
  rcases hst with heq | heq
  · -- `s*u + 1 = t*v` ⇒ produce `s₁*u = t₁*v + 1`
    rcases pa_cases hPA v with rfl | ⟨v', rfl⟩
    · exact False.elim (hv rfl)
    · rcases pa_cases hPA v' with h0 | ⟨v'', rfl⟩
      · -- `v = 1`
        rw [h0]
        rcases pa_cases hPA u with rfl | ⟨u', rfl⟩
        · exact False.elim (hu rfl)
        · refine ⟨ofNatA A 1, u', ?_⟩
          rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA,
            pa_mul_succ hPA, pa_mul_zero hPA, pa_zero_add hPA, pa_add_succ hPA, pa_add_zero hPA]
      · -- `v = succ (succ v'')` (`v' = succ v''`), and `t ≠ 0` since `t*v = s*u + 1`
        have ht0 : t ≠ zeroA A := by
          intro htz
          rw [htz, pa_zero_mul hPA] at heq
          exact pa_succ_ne_zero hPA (mulA A s u)
            (by
              rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA] at heq; exact heq)
        rcases pa_cases hPA t with htz | ⟨t', rfl⟩
        · exact False.elim (ht0 htz)
        · let v' := succA A v''
          have hv1 : mulA A v' (ofNatA A 1) = v' := by
            rw [pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA, pa_mul_zero hPA, pa_zero_add hPA]
          refine ⟨mulA A v' s, addA A (mulA A v' t') v'', ?_⟩
          have h1 : addA A (mulA A (mulA A v' s) u) (succA A v') =
              addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (ofNatA A 1))
                (succA A v') := by
            calc addA A (mulA A (mulA A v' s) u) (succA A v')
                = addA A (mulA A v' (mulA A s u)) (addA A v' (ofNatA A 1)) := by
                    rw [pa_mul_assoc hPA]
                    congr 1
                    rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]
              _ = addA A (addA A (mulA A v' (mulA A s u)) v') (ofNatA A 1) := by
                    rw [pa_add_assoc hPA]
              _ = addA A (mulA A v' (addA A (mulA A s u) (ofNatA A 1))) (ofNatA A 1) := by
                    rw [pa_mul_add hPA, hv1]
              _ = addA A (mulA A v' (mulA A (succA A t') (succA A v'))) (ofNatA A 1) := by
                    rw [heq]
              _ = addA A (mulA A (mulA A v' (succA A t')) (succA A v')) (ofNatA A 1) := by
                    rw [← pa_mul_assoc hPA]
              _ = addA A (mulA A (succA A (addA A (mulA A v' t') v'')) (succA A v')) (ofNatA A 1) :=
                by
                    have hmv : mulA A v' (succA A t') = succA A (addA A (mulA A v' t') v'') := by
                      rw [pa_mul_succ hPA, show v' = succA A v'' from rfl, pa_add_succ hPA]
                    rw [hmv]
              _ = addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (succA A v'))
                (ofNatA A 1) := by
                    rw [pa_succ_mul hPA]
              _ = addA A (addA A (mulA A (addA A (mulA A v' t') v'') (succA A v')) (ofNatA A 1))
                (succA A v') := by
                    rw [pa_add_assoc hPA, pa_add_comm hPA (succA A v') (ofNatA A 1),
                      ← pa_add_assoc hPA]
          exact pa_add_right_cancel hPA h1
  · exact ⟨s, t, heq.symm⟩

private theorem pa_dvd_lcm_le (n M : A) :
    ∃ B : A, ltA A M B ∧ ∀ d : A, ltA A (zeroA A) d → leA A d n → dvdA A d B := by
  have hP : Definable1 A (fun k => ∃ B : A, ltA A M B ∧
      ∀ d : A, ltA A (zeroA A) d → leA A d k → dvdA A d B) := by
    -- Vars: ps = ![M] (0 = M), 1 = k, 2 = B, 3 = d
    let φltM : L_arith.BoundedFormula Empty 3 :=
      BoundedFormula.ex (eqFA (tAdd (bvarA 0) (tSucc (bvarA 3))) (bvarA 2))
    let φposD : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tAdd tZero (tSucc (bvarA 4))) (bvarA 3))
    let φleDK : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tAdd (bvarA 3) (bvarA 4)) (bvarA 1))
    let φdvdDB : L_arith.BoundedFormula Empty 4 :=
      BoundedFormula.ex (eqFA (tMul (bvarA 3) (bvarA 4)) (bvarA 2))
    let φB : L_arith.BoundedFormula Empty 2 :=
      BoundedFormula.ex (φltM ⊓ BoundedFormula.all (φposD ⟹ φleDK ⟹ φdvdDB))
    refine ⟨1, ![M], φB, fun k => ?_⟩
    simp only [φB, φltM, φposD, φleDK, φdvdDB, eqFA, bvarA,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      Term.realize_var, realize_tZero, realize_tSucc, realize_tAdd, realize_tMul,
      Sum.elim_inr, snoc_apply']
    rfl
  refine pa_induction hPA hP ?_ ?_ n
  · refine ⟨succA A M, ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩, fun d hdpos hdle => ?_⟩
    have hd0 : d = zeroA A :=
      pa_le_antisymm hPA hdle (pa_zero_le hPA d)
    exact False.elim (pa_not_lt_zero hPA (zeroA A) (hd0 ▸ hdpos))
  · rintro k ⟨B₀, hMB0, hdvd0⟩
    refine ⟨mulA A B₀ (succA A k), ?_, fun d hdpos hdle => ?_⟩
    · have hle : leA A B₀ (mulA A B₀ (succA A k)) := by
        rw [pa_mul_comm hPA]; exact pa_le_mul_of_ne_zero hPA (pa_succ_ne_zero hPA k)
      exact pa_lt_of_lt_of_le hPA hMB0 hle
    · rcases (pa_le_succ_iff_le_or_eq hPA).mp hdle with hdk | rfl
      · exact pa_dvd_mul_left hPA d B₀ (succA A k) (hdvd0 d hdpos hdk)
      · exact ⟨B₀, pa_mul_comm hPA (succA A k) B₀⟩

private theorem pa_coprime_mul_left {u v w : A}
    (hu : u ≠ zeroA A) (hw : w ≠ zeroA A)
    (h1 : coprimeA A u w) (h2 : coprimeA A v w) :
    coprimeA A (mulA A u v) w := by
  intro d hduv hdw
  rcases pa_bezout hPA hu hw h1 with ⟨s, t, hst⟩
  -- `s * (u * v) = (t * v) * w + v`
  have hmul : addA A (mulA A (mulA A t v) w) v = mulA A s (mulA A u v) := by
    calc addA A (mulA A (mulA A t v) w) v
        = addA A (mulA A (mulA A t w) v) (mulA A (ofNatA A 1) v) := by
            rw [pa_mul_assoc hPA t v w, pa_mul_comm hPA v w, ← pa_mul_assoc hPA t w v,
              pa_ofNat_succ, pa_ofNat_zero, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]
      _ = mulA A (addA A (mulA A t w) (ofNatA A 1)) v := (pa_add_mul hPA _ _ _).symm
      _ = mulA A (mulA A s u) v := by rw [← hst]
      _ = mulA A s (mulA A u v) := pa_mul_assoc hPA s u v
  have hd_left : dvdA A d (mulA A (mulA A t v) w) := pa_dvd_mul_right hPA d _ w hdw
  have hd_right : dvdA A d (mulA A s (mulA A u v)) := pa_dvd_mul_right hPA d s _ hduv
  have hdv : dvdA A d v := pa_dvd_add_cancel hPA hd_left (hmul.symm ▸ hd_right)
  exact h2 d hdv hdw

private theorem pa_crt_step {M m a_old y : A}
    (hM : M ≠ zeroA A) (hm : m ≠ zeroA A) (hym : ltA A y m) (hcop : coprimeA A M m) :
    ∃ a_new : A, modA A a_new M = modA A a_old M ∧ modA A a_new m = y := by
  rcases pa_bezout hPA hM hm hcop with ⟨u₁, v₁, huv1⟩
  have hcop' : coprimeA A m M := fun d hdm hdM => hcop d hdM hdm
  rcases pa_bezout hPA hm hM hcop' with ⟨u₂, v₂, huv2⟩
  let a_new := addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M))
  refine ⟨a_new, ?_, ?_⟩
  · -- mod M
    have heqM : a_new = addA A a_old (mulA A (addA A (mulA A a_old v₂) (mulA A y u₁)) M) := by
      calc a_new
          = addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M)) := rfl
        _ = addA A (mulA A a_old (addA A (mulA A v₂ M) (ofNatA A 1))) (mulA A y (mulA A u₁ M)) := by
              rw [huv2]
        _ = addA A (addA A (mulA A a_old (mulA A v₂ M)) a_old) (mulA A (mulA A y u₁) M) := by
              rw [pa_mul_add hPA, pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA, pa_mul_zero hPA,
                pa_zero_add hPA, pa_mul_assoc hPA y u₁ M]
        _ = addA A a_old (addA A (mulA A (mulA A a_old v₂) M) (mulA A (mulA A y u₁) M)) := by
              rw [pa_add_comm hPA (mulA A a_old (mulA A v₂ M)) a_old, pa_add_assoc hPA,
                pa_mul_assoc hPA a_old v₂ M]
        _ = addA A a_old (mulA A (addA A (mulA A a_old v₂) (mulA A y u₁)) M) := by
              rw [← pa_add_mul hPA]
    rw [heqM, pa_mod_add_mul_right hPA]
  · -- mod m
    have heqm : a_new = addA A y (mulA A (addA A (mulA A a_old u₂) (mulA A y v₁)) m) := by
      calc a_new
          = addA A (mulA A a_old (mulA A u₂ m)) (mulA A y (mulA A u₁ M)) := rfl
        _ = addA A (mulA A (mulA A a_old u₂) m) (mulA A y (addA A (mulA A v₁ m) (ofNatA A 1))) := by
              rw [pa_mul_assoc hPA a_old u₂ m, huv1]
        _ = addA A (mulA A (mulA A a_old u₂) m) (addA A (mulA A (mulA A y v₁) m) y) := by
              rw [pa_mul_add hPA, pa_ofNat_succ, pa_ofNat_zero, pa_mul_succ hPA, pa_mul_zero hPA,
                pa_zero_add hPA, pa_mul_assoc hPA y v₁ m]
        _ = addA A y (addA A (mulA A (mulA A a_old u₂) m) (mulA A (mulA A y v₁) m)) := by
              rw [pa_add_comm hPA (mulA A (mulA A y v₁) m) y, ← pa_add_assoc hPA,
                pa_add_comm hPA _ y, pa_add_assoc hPA]
        _ = addA A y (mulA A (addA A (mulA A a_old u₂) (mulA A y v₁)) m) := by
              rw [← pa_add_mul hPA]
    rw [heqm, pa_mod_add_mul_right hPA, pa_mod_eq_of_lt hPA hym]

/-- Gödel's `β`-sequence extension lemma inside any `A ⊨ PA`. -/
theorem pa_beta_extend (a b n x : A) :
    ∃ a' b' : A,
      (∀ i : A, ltA A i n → betaA A a' b' i = betaA A a b i) ∧
      betaA A a' b' n = x := by
  classical
  rcases pa_dvd_lcm_le hPA n (addA A a x) with ⟨b', hlt_b', hdvd_b'⟩
  let m : A → A := fun i => succA A (mulA A (succA A i) b')
  let target : A → A := fun i => if ltA A i n then betaA A a b i else x
  have hm_ne : ∀ i : A, m i ≠ zeroA A := fun i => pa_succ_ne_zero hPA _
  have htarget_lt : ∀ i : A, leA A i n → ltA A (target i) (m i) := by
    intro i _
    have hb_le_m : leA A b' (m i) := by
      have h1 : leA A b' (mulA A (succA A i) b') :=
        pa_le_mul_of_ne_zero hPA (pa_succ_ne_zero hPA i)
      exact pa_le_trans hPA h1 ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA,
        pa_add_zero hPA]⟩
    have hle_ax : leA A (target i) (addA A a x) := by
      dsimp only [target]
      split_ifs
      · exact pa_le_trans hPA (pa_mod_le hPA _ _) ⟨x, rfl⟩
      · exact ⟨a, pa_add_comm hPA x a⟩
    exact pa_lt_of_lt_of_le hPA (pa_lt_of_lt_of_le hPA
      (by
        rcases hle_ax with ⟨w, hw⟩
        -- `target i ≤ a + x < b'`
        rcases hlt_b' with ⟨u, hu⟩
        refine ⟨addA A w u, ?_⟩
        rw [← hu, ← hw, pa_add_assoc hPA, ← pa_add_succ hPA])
      hb_le_m) (pa_le_refl hPA _)
  have hpair_coprime : ∀ i j : A, ltA A i j → leA A j n → coprimeA A (m i) (m j) := by
    intro i j hij hjn d hdi hdj
    rcases hij with ⟨k', hk'⟩
    let k := succA A k'
    have hk_pos : ltA A (zeroA A) k := ⟨k', pa_zero_add hPA _⟩
    have hk_le_n : leA A k n :=
      pa_le_trans hPA ⟨i, by rw [pa_add_comm hPA, hk']⟩ hjn
    have hkb : dvdA A k b' := hdvd_b' k hk_pos hk_le_n
    have hmj_eq : m j = addA A (m i) (mulA A k b') := by
      dsimp only [m, k]
      calc succA A (mulA A (succA A j) b')
          = succA A (mulA A (addA A (succA A i) (succA A k')) b') := by
              rw [← hk', pa_succ_add hPA]
        _ = succA A (addA A (mulA A (succA A i) b') (mulA A (succA A k') b')) := by
              rw [pa_add_mul hPA]
        _ = addA A (succA A (mulA A (succA A i) b')) (mulA A (succA A k') b') := by
              rw [pa_succ_add hPA]
    have hdkb : dvdA A d (mulA A k b') :=
      pa_dvd_add_cancel hPA hdi (hmj_eq ▸ hdj)
    -- `1 + (i+1)*b' = d*q` ⇒ `k + k*(i+1)*b' = k*d*q`, and `d ∣ k*b'`, so `d ∣ k ∣ b'`, hence `d ∣
    -- 1`.
    have hdi' := hdi
    rcases hdi' with ⟨q, hq⟩
    have hmulk : addA A (mulA A (succA A i) (mulA A k b')) k = mulA A d (mulA A q k) := by
      have h1 := congrArg (fun z => mulA A z k) hq
      dsimp only [m] at h1
      rw [pa_mul_assoc hPA d q k, pa_succ_mul hPA,
        pa_mul_assoc hPA (succA A i) b' k, pa_mul_comm hPA b' k] at h1
      exact h1.symm
    have hdk : dvdA A d k :=
      pa_dvd_add_cancel hPA (pa_dvd_mul_right hPA d (succA A i) (mulA A k b') hdkb)
        ⟨mulA A q k, hmulk.symm⟩
    have hdb' : dvdA A d b' := pa_dvd_trans hPA hdk hkb
    have hd1 : dvdA A d (ofNatA A 1) := by
      have hm_eq : m i = addA A (mulA A (succA A i) b') (ofNatA A 1) := by
        dsimp only [m]; rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]
      exact pa_dvd_add_cancel hPA (pa_dvd_mul_right hPA d (succA A i) b' hdb') (hm_eq ▸ hdi)
    exact (pa_dvd_one_iff hPA).mp hd1
  -- CRT induction on `k ≤ succ n`
  let P_crt : A → Prop := fun k =>
    leA A k (succA A n) → ∃ M a_k : A, M ≠ zeroA A ∧
      (∀ i : A, ltA A i k → dvdA A (m i) M ∧
        (ltA A i n → betaA A a_k b' i = betaA A a b i) ∧ (i = n → betaA A a_k b' i = x)) ∧
      (∀ j : A, leA A k j → leA A j n → coprimeA A M (m j))
  have hP_crt : Definable1 A P_crt := by
    have h_m : DefinableFun1 A m :=
      DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b'))
    have h_beta_ab : DefinableFun1 A (fun i => betaA A a b i) := pa_definableFun1_beta_left hPA a b
    -- Helper: given `(k, M, a_k)` packed as `w = cPair k (cPair M a_k)`
    let fk : A → A := cFstA A
    let fM : A → A := fun w => cFstA A (cSndA A w)
    let fak : A → A := fun w => cSndA A (cSndA A w)
    have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
    have hfM : DefinableFun1 A fM :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfak : DefinableFun1 A fak :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have h_cond1 : Definable1 A (fun w =>
        ∀ i : A, ltA A i (fk w) → dvdA A (m i) (fM w) ∧
          (ltA A i n → betaA A (fak w) b' i = betaA A a b i) ∧
          (i = n → betaA A (fak w) b' i = x)) := by
      refine Definable1.all ?_
      have h_lt_k : Definable2 A (fun w i => ltA A i (fk w)) :=
        Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)
      have h_m_i : DefinableFun2 A (fun _ i => m i) := DefinableFun2.comp_right h_m
      have h_dvd : Definable2 A (fun w i => dvdA A (m i) (fM w)) :=
        Definable2.app2 pa_definable2_dvd h_m_i (DefinableFun2.comp_left hfM)
      have h_beta_ak : DefinableFun2 A (fun w i => betaA A (fak w) b' i) :=
        DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfak) h_m_i
      have h_lt_n : Definable2 A (fun _ i => ltA A i n) :=
        Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.const n)
      have h_eq_ab : Definable2 A (fun w i => betaA A (fak w) b' i = betaA A a b i) :=
        Definable2.eq_fun2 h_beta_ak (DefinableFun2.comp_right h_beta_ab)
      have h_eq_n : Definable2 A (fun _ i => i = n) :=
        Definable2.eq_fun2 DefinableFun2.snd (DefinableFun2.const n)
      have h_eq_x : Definable2 A (fun w i => betaA A (fak w) b' i = x) :=
        Definable2.eq_fun2 h_beta_ak (DefinableFun2.const x)
      exact h_lt_k.imp (h_dvd.and ((h_lt_n.imp h_eq_ab).and (h_eq_n.imp h_eq_x)))
    have h_cond2 : Definable1 A (fun w =>
        ∀ j : A, leA A (fk w) j → leA A j n → coprimeA A (fM w) (m j)) := by
      refine Definable1.all ?_
      refine Definable2.of_pair hPA ?_
      -- Single variable `u = cPair w j`: `w = cFst u`, `j = cSnd u`
      have h_le1 : Definable1 A (fun u => leA A (fk (cFstA A u)) (cSndA A u)) :=
        Definable1.comp2 Definable2.le (hfk.comp (pa_definableFun1_cFst hPA))
          (pa_definableFun1_cSnd hPA)
      have h_le2 : Definable1 A (fun u => leA A (cSndA A u) n) :=
        Definable1.comp2 Definable2.le (pa_definableFun1_cSnd hPA) (DefinableFun1.const n)
      have h_cop : Definable1 A (fun u =>
          ∀ d : A, dvdA A d (fM (cFstA A u)) → dvdA A d (m (cSndA A u)) → d = ofNatA A 1) := by
        refine Definable1.all ?_
        have h_dvd1 : Definable2 A (fun u d => dvdA A d (fM (cFstA A u))) :=
          Definable2.app2 pa_definable2_dvd DefinableFun2.snd
            (DefinableFun2.comp_left (hfM.comp (pa_definableFun1_cFst hPA)))
        have h_dvd2 : Definable2 A (fun u d => dvdA A d (m (cSndA A u))) :=
          Definable2.app2 pa_definable2_dvd DefinableFun2.snd
            (DefinableFun2.comp_left (h_m.comp (pa_definableFun1_cSnd hPA)))
        have h_d1 : Definable2 A (fun _ d => d = ofNatA A 1) :=
          Definable2.eq_fun2 DefinableFun2.snd (DefinableFun2.const (ofNatA A 1))
        exact h_dvd1.imp (h_dvd2.imp h_d1)
      exact h_le1.imp (h_le2.imp h_cop)
    have h_body : Definable1 A (fun w =>
        fM w ≠ zeroA A ∧
        (∀ i : A, ltA A i (fk w) → dvdA A (m i) (fM w) ∧
          (ltA A i n → betaA A (fak w) b' i = betaA A a b i) ∧
          (i = n → betaA A (fak w) b' i = x)) ∧
        (∀ j : A, leA A (fk w) j → leA A j n → coprimeA A (fM w) (m j))) :=
      ((Definable1.eq_const_right hfM).not).and (h_cond1.and h_cond2)
    have h_ex : Definable1 A (fun k => ∃ M a_k : A,
        M ≠ zeroA A ∧
        (∀ i : A, ltA A i k → dvdA A (m i) M ∧
          (ltA A i n → betaA A a_k b' i = betaA A a b i) ∧
          (i = n → betaA A a_k b' i = x)) ∧
        (∀ j : A, leA A k j → leA A j n → coprimeA A M (m j))) :=
      Definable1.ex_pair hPA h_body
    exact (Definable1.comp2 Definable2.le DefinableFun1.id
      (DefinableFun1.const (succA A n))).imp h_ex
  have hcrt : P_crt (succA A n) := by
    refine pa_induction hPA hP_crt ?_ ?_ (succA A n)
    · intro _
      refine ⟨ofNatA A 1, zeroA A, pa_succ_ne_zero hPA _, ?_, ?_⟩
      · intro i hi; exact False.elim (pa_not_lt_zero hPA i hi)
      · intro j _ _ d hd1 _; exact (pa_dvd_one_iff hPA).mp hd1
    · intro k ih hk_le
      have hk_le_pred : leA A k (succA A n) :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA,
          pa_add_zero hPA]⟩ hk_le
      have hk_le_n : leA A k n := by
        rcases hk_le with ⟨e, he⟩
        refine ⟨e, ?_⟩
        rw [pa_succ_add hPA] at he
        exact pa_succ_inj hPA he
      rcases ih hk_le_pred with ⟨M, a_k, hM_ne, h_old, h_cop⟩
      have hcop_k : coprimeA A M (m k) := h_cop k (pa_le_refl hPA k) hk_le_n
      rcases pa_crt_step hPA hM_ne (hm_ne k) (htarget_lt k hk_le_n) hcop_k with ⟨a_new, hmodM,
        hmodm⟩
      refine ⟨mulA A M (m k), a_new, ?_, ?_, ?_⟩
      · intro h0
        rcases (pa_mul_eq_zero_iff hPA).mp h0 with h1 | h2
        · exact hM_ne h1
        · exact hm_ne k h2
      · intro i hi_lt
        rw [pa_lt_succ_iff_le hPA] at hi_lt
        by_cases hik : i = k
        · subst hik
          refine ⟨⟨M, pa_mul_comm hPA (m i) M⟩, ?_, ?_⟩
          · intro hin
            have htar : target i = betaA A a b i := ite_eq_left hin
            change modA A a_new (m i) = betaA A a b i
            rw [hmodm, htar]
          · intro hin
            have hnot : ¬ ltA A i n := by rw [hin]; exact pa_lt_irrefl hPA n
            have htar : target i = x := ite_eq_right hnot
            change modA A a_new (m i) = x
            rw [hmodm, htar]
        · have hi_strict : ltA A i k := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_lt, hik⟩
          rcases h_old i hi_strict with ⟨hdvd_old, h1, h2⟩
          rcases hdvd_old with ⟨q, hq⟩
          have hmod_old : modA A a_new (m i) = modA A a_k (m i) := by
            have ha1 := pa_div_add_mod hPA a_new M hM_ne
            have ha2 := pa_div_add_mod hPA a_k M hM_ne
            rw [← hmodM] at ha2
            have hMq : M = mulA A q (m i) := hq.symm.trans (pa_mul_comm hPA (m i) q)
            have ha_eq : modA A a_new (m i) = modA A (modA A a_new M) (m i) := by
              have hdiv1 :
                a_new = addA A (modA A a_new M) (mulA A (mulA A (divA A a_new M) q) (m i)) := by
                have hm1 : mulA A (divA A a_new M) M = mulA A (mulA A (divA A a_new M) q) (m i) :=
                  by
                  rw [hMq, ← pa_mul_assoc hPA]
                calc a_new = addA A (mulA A M (divA A a_new M)) (modA A a_new M) := ha1
                  _ = addA A (modA A a_new M) (mulA A (divA A a_new M) M) := by
                        rw [pa_add_comm hPA, pa_mul_comm hPA M]
                  _ = addA A (modA A a_new M) (mulA A (mulA A (divA A a_new M) q) (m i)) := by
                        rw [hm1]
              conv_lhs => rw [hdiv1]
              exact pa_mod_add_mul_right hPA _ _ _
            have ha_eq2 : modA A a_k (m i) = modA A (modA A a_new M) (m i) := by
              have hdiv2 : a_k = addA A (modA A a_new M) (mulA A (mulA A (divA A a_k M) q) (m i)) :=
                by
                have hm2 : mulA A (divA A a_k M) M = mulA A (mulA A (divA A a_k M) q) (m i) := by
                  rw [hMq, ← pa_mul_assoc hPA]
                calc a_k = addA A (mulA A M (divA A a_k M)) (modA A a_new M) := ha2
                  _ = addA A (modA A a_new M) (mulA A (divA A a_k M) M) := by
                        rw [pa_add_comm hPA, pa_mul_comm hPA M]
                  _ = addA A (modA A a_new M) (mulA A (mulA A (divA A a_k M) q) (m i)) := by
                        rw [hm2]
              conv_lhs => rw [hdiv2]
              exact pa_mod_add_mul_right hPA _ _ _
            exact ha_eq.trans ha_eq2.symm
          refine ⟨pa_dvd_mul_left hPA (m i) M (m k) ⟨q, hq⟩, ?_, ?_⟩
          · intro hin
            change modA A a_new (m i) = betaA A a b i
            rw [hmod_old]; exact h1 hin
          · intro hin
            change modA A a_new (m i) = x
            rw [hmod_old]; exact h2 hin
      · intro j hj_ge hj_le
        rcases hj_ge with ⟨d, hd⟩
        have hk_lt_j : ltA A k j := ⟨d, by rw [← hd, pa_succ_add hPA, pa_add_succ hPA]⟩
        have hk_le_j : leA A k j := ⟨succA A d, by rw [← hd, pa_succ_add hPA, pa_add_succ hPA]⟩
        exact pa_coprime_mul_left hPA hM_ne (hm_ne j) (h_cop j hk_le_j hj_le)
          (hpair_coprime k j hk_lt_j hj_le)
  rcases hcrt (pa_le_refl hPA _) with ⟨_, a', _, h_all, _⟩
  refine ⟨a', b', fun i hi => ?_, ?_⟩
  · have hi' : ltA A i (succA A n) := pa_lt_of_lt_of_le hPA hi
      ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]⟩
    exact (h_all i hi').2.1 hi
  · have hn' : ltA A n (succA A n) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
    exact (h_all n hn').2.2 rfl

private theorem pa_definable2_pow2Spec : Definable2 A (pow2Spec A) := by
  let fn : A → A := fun u => cFstA A (cFstA A u)
  let fp : A → A := fun u => cSndA A (cFstA A u)
  let fa : A → A := fun u => cFstA A (cSndA A u)
  let fb : A → A := fun u => cSndA A (cSndA A u)
  have hfn : DefinableFun1 A fn := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cFst hPA)
  have hfp : DefinableFun1 A fp := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cFst hPA)
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  let betaFn : (A → A) → (A → A) → (A → A) → A → A :=
    fun ga gb gi x => betaA A (ga x) (gb x) (gi x)
  have h_beta1 : ∀ {ga gb gi : A → A},
      DefinableFun1 A ga → DefinableFun1 A gb → DefinableFun1 A gi →
      DefinableFun1 A (betaFn ga gb gi) := fun hga hgb hgi =>
    DefinableFun1.app2 (pa_definableFun2_mod hPA) hga
      (DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.comp DefinableFun1.succ hgi) hgb))
  have h_c1 : Definable1 A (fun u => betaA A (fa u) (fb u) (zeroA A) = ofNatA A 1) :=
    Definable1.eq_const_right (h_beta1 hfa hfb (DefinableFun1.const (zeroA A)))
  have h_c3 : Definable1 A (fun u => betaA A (fa u) (fb u) (fn u) = fp u) :=
    Definable1.eq_funs (h_beta1 hfa hfb hfn) hfp
  have h_c2 : Definable1 A (fun u =>
      ∀ i : A, ltA A i (fn u) →
        betaA A (fa u) (fb u) (succA A i) = mulA A (ofNatA A 2) (betaA A (fa u) (fb u) i)) := by
    refine Definable1.all ?_
    have h_lt : Definable2 A (fun u i => ltA A i (fn u)) :=
      Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfn)
    have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
    have h_bSi_eq : (fun u i => betaA A (fa u) (fb u) (succA A i)) =
        (fun u i => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A (succA A i)) (fb u)))) := by
      funext u i; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    have h_bSi : DefinableFun2 A (fun u i => betaA A (fa u) (fb u) (succA A i)) := by
      rw [h_bSi_eq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul
            (DefinableFun2.comp_right (DefinableFun1.succ.comp DefinableFun1.succ))
            (DefinableFun2.comp_left hfb)))
    have h_bi : DefinableFun2 A (fun u i => betaA A (fa u) (fb u) i) := by
      have h_bi_eq : (fun u i => betaA A (fa u) (fb u) i) =
          (fun u i => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A i) (fb u)))) := by
        funext u i; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [h_bi_eq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul
            (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have h_eq : Definable2 A (fun u i =>
        betaA A (fa u) (fb u) (succA A i) = mulA A (ofNatA A 2) (betaA A (fa u) (fb u) i)) :=
      Definable2.eq_fun2 h_bSi
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2)) h_bi)
    exact h_lt.imp h_eq
  have h_u : Definable1 A (fun u =>
      betaA A (cFstA A (cSndA A u)) (cSndA A (cSndA A u)) (zeroA A) = ofNatA A 1 ∧
      (∀ i : A, ltA A i (cFstA A (cFstA A u)) →
        betaA A (cFstA A (cSndA A u)) (cSndA A (cSndA A u)) (succA A i) =
          mulA A (ofNatA A 2) (betaA A (cFstA A (cSndA A u)) (cSndA A (cSndA A u)) i)) ∧
      betaA A (cFstA A (cSndA A u)) (cSndA A (cSndA A u)) (cFstA A (cFstA A u)) =
        cSndA A (cFstA A u)) :=
    h_c1.and (h_c2.and h_c3)
  refine Definable2.of_pair hPA ?_
  refine Definable1.equiv (fun np => ?_)
    (Definable1.ex (Definable2.of_pair hPA
      (R := fun np z => betaA A (cFstA A z) (cSndA A z) (zeroA A) = ofNatA A 1 ∧
        (∀ i : A, ltA A i (cFstA A np) →
          betaA A (cFstA A z) (cSndA A z) (succA A i) =
            mulA A (ofNatA A 2) (betaA A (cFstA A z) (cSndA A z) i)) ∧
        betaA A (cFstA A z) (cSndA A z) (cFstA A np) = cSndA A np) h_u))
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨cPairA A a b, ?_⟩
    have hup := pa_cUnpair_cPair hPA a b
    have ha : cFstA A (cPairA A a b) = a := (Prod.ext_iff.mp hup).1
    have hb : cSndA A (cPairA A a b) = b := (Prod.ext_iff.mp hup).2
    rw [ha, hb]; exact ⟨h1, h2, h3⟩
  · rintro ⟨z, h1, h2, h3⟩
    exact ⟨cFstA A z, cSndA A z, h1, h2, h3⟩

theorem pa_pow2_exists (n : A) : ∃ p : A, pow2Spec A n p := by
  have hP : Definable1 A (fun k => ∃ p : A, pow2Spec A k p) :=
    Definable1.ex (pa_definable2_pow2Spec hPA)
  refine pa_induction hPA hP ?_ ?_ n
  · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (ofNatA A 1) with ⟨a, b, _, h0⟩
    exact ⟨ofNatA A 1, a, b, h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
  · rintro k ⟨p, a, b, h0, hstep, hk⟩
    let p' := mulA A (ofNatA A 2) p
    rcases pa_beta_extend hPA a b (succA A k) p' with ⟨a', b', hagree, hs⟩
    refine ⟨p', a', b', ?_, ?_, hs⟩
    · rw [hagree (zeroA A) ⟨k, pa_zero_add hPA _⟩, h0]
    · intro i hi
      rw [pa_lt_succ_iff_le hPA] at hi
      by_cases hik : i = k
      · subst hik
        have hi_lt : ltA A i (succA A i) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
        rw [hs, hagree i hi_lt, hk]
      · have hilt : ltA A i k := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi, hik⟩
        have hi1 : ltA A i (succA A k) := pa_lt_of_lt_of_le hPA hilt
          ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]⟩
        have hsi : ltA A (succA A i) (succA A k) := by
          rcases hilt with ⟨d, hd⟩
          exact ⟨d, by rw [← hd, pa_succ_add hPA, pa_add_succ hPA]⟩
        rw [hagree (succA A i) hsi, hagree i hi1, hstep i hilt]

theorem pa_pow2_uniq {n p₁ p₂ : A} (h1 : pow2Spec A n p₁) (h2 : pow2Spec A n p₂) : p₁ = p₂ := by
  rcases h1 with ⟨a₁, b₁, h10, h1s, h1n⟩
  rcases h2 with ⟨a₂, b₂, h20, h2s, h2n⟩
  have hagree : ∀ k : A, leA A k n → betaA A a₁ b₁ k = betaA A a₂ b₂ k := by
    refine pa_induction hPA ?_ ?_ ?_
    · have hmod := pa_definableFun2_mod hPA
      have h_b1 : DefinableFun1 A (betaA A a₁ b₁) := pa_definableFun1_beta_left hPA a₁ b₁
      have h_b2 : DefinableFun1 A (betaA A a₂ b₂) := pa_definableFun1_beta_left hPA a₂ b₂
      exact (Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const n)).imp
        (Definable1.eq_funs h_b1 h_b2)
    · intro _; exact h10.trans h20.symm
    · intro k ih hk_le
      have hk_lt : ltA A k n := by
        rcases hk_le with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
      have hk_le' : leA A k n :=
        pa_le_trans hPA ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA,
          pa_add_zero hPA]⟩ hk_le
      rw [h1s k hk_lt, h2s k hk_lt, ih hk_le']
  rw [← h1n, ← h2n]
  exact hagree n (pa_le_refl hPA n)

theorem pa_pow2Spec_pow2 (n : A) : pow2Spec A n (pow2A A n) := by
  have hex := pa_pow2_exists hPA n
  simpa only [pow2A, dite_eq_left hex] using Classical.choose_spec hex

theorem pa_pow2_of_spec {n p : A} (h : pow2Spec A n p) : pow2A A n = p :=
  pa_pow2_uniq hPA (pa_pow2Spec_pow2 hPA n) h

theorem pa_pow2_zero : pow2A A (zeroA A) = ofNatA A 1 := by
  rcases pa_pow2Spec_pow2 hPA (zeroA A) with ⟨a, b, h0, _, hz⟩
  rw [← hz, h0]

theorem pa_pow2_succ (n : A) : pow2A A (succA A n) = mulA A (ofNatA A 2) (pow2A A n) := by
  rcases pa_pow2Spec_pow2 hPA (succA A n) with ⟨a, b, h0, hs, hsn⟩
  have hn_lt : ltA A n (succA A n) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
  have hspec_n : pow2Spec A n (betaA A a b n) :=
    ⟨a, b, h0, fun i hi => hs i (pa_lt_of_lt_of_le hPA hi
      ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]⟩), rfl⟩
  rw [← hsn, hs n hn_lt, pa_pow2_of_spec hPA hspec_n]

theorem pa_definableFun1_pow2 : DefinableFun1 A (pow2A A) := by
  rcases pa_definable2_pow2Spec hPA with ⟨k, ps, φ, hφ⟩
  refine ⟨k, ps, φ, fun n p => ?_⟩
  rw [← hφ n p]
  exact ⟨fun hp => hp ▸ pa_pow2Spec_pow2 hPA n, fun hs => pa_pow2_of_spec hPA hs⟩

theorem pa_pow2_pos (n : A) : ltA A (zeroA A) (pow2A A n) := by
  refine pa_induction hPA (P := fun n => ltA A (zeroA A) (pow2A A n)) ?_ ?_ ?_ n
  · exact Definable1.comp2 Definable2.lt (DefinableFun1.const (zeroA A)) (pa_definableFun1_pow2 hPA)
  · rw [pa_pow2_zero hPA]; exact ⟨zeroA A, by rw [pa_zero_add hPA]; rfl⟩
  · intro k hk
    rw [pa_pow2_succ hPA]
    rcases hk with ⟨w, hw⟩
    refine ⟨addA A w (succA A w), ?_⟩
    have h2 : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    rw [← hw, pa_zero_add hPA, h2, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA,
      pa_zero_add hPA,
      pa_zero_add hPA, pa_succ_add hPA, pa_add_succ hPA]

end BetaPow2PA

theorem pow2A_nat (n : ℕ) : pow2A ℕ n = 2 ^ n := by
  induction n with
  | zero =>
    have hz := pa_pow2_zero nat_models_PA
    simp only [zeroA_nat, ofNatA_nat] at hz
    exact hz
  | succ n ih =>
    have hs := pa_pow2_succ nat_models_PA n
    simp only [succA_nat, mulA_nat, ofNatA_nat, ih] at hs
    rw [hs, pow_succ']

end DivPairBetaPow2

/-! ## 5. `Σ₁` Turing-Machine Halting (`sigma1Halts`) and Register-Machine Arithmetization -/

section TMArith

/-- Encode a list of booleans (`Zipper.left` or `Zipper.right`) in little-endian binary. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

@[simp] theorem bitsToNat_nil : bitsToNat [] = 0 := rfl
@[simp] theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

theorem bitsToNat_div_two (bs : List Bool) : bitsToNat bs / 2 = bitsToNat bs.tail := by
  cases bs with
  | nil => simp
  | cons b bs =>
    cases b
    · simp [bitsToNat]
    · simp [bitsToNat]; omega

theorem bitsToNat_mod_two (bs : List Bool) :
    bitsToNat bs % 2 = if bs.headD false then 1 else 0 := by
  cases bs with
  | nil => simp
  | cons b bs =>
    (cases b <;> simp [bitsToNat])

/-- Encode an optional TM state as a natural number (`none ↦ 0`, `some q ↦ q + 1`). -/
def stateToNat {N : ℕ} : Option (Fin N) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Encode a `ZConfig N` into a single `ℕ` via nested Cantor pairing `(q, (L, (c, R)))`. -/
noncomputable def zConfigToNat {N : ℕ} (zc : ZConfig N) : ℕ :=
  cPairA ℕ (stateToNat zc.state)
    (cPairA ℕ (bitsToNat zc.tape.left)
      (cPairA ℕ (if zc.tape.cur then 1 else 0) (bitsToNat zc.tape.right)))

/-- Initial configuration code `cPair 1 (cPair 0 (cPair 0 0))` in any `L_arith`-structure. -/
noncomputable def initZConfigA (A : Type) [L_arith.Structure A] : A :=
  cPairA A (ofNatA A 1) (cPairA A (zeroA A) (cPairA A (zeroA A) (zeroA A)))

/-- Single-step relation on packed TM configuration codes `(q, (L, (c, R)))` inside `A`. -/
def ArithStepA {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z z' : A) : Prop :=
  let q := cFstA A z
  let rest := cSndA A z
  let L := cFstA A rest
  let cr := cSndA A rest
  let c := cFstA A cr
  let R := cSndA A cr
  (q = zeroA A ∧ z' = z) ∨
  (∃ (qi : Fin N) (b : Bool),
    q = ofNatA A (qi.val + 1) ∧
    c = ofNatA A (if b then 1 else 0) ∧
    let tr := M.trans qi b
    let q' := ofNatA A (stateToNat tr.next)
    let w := ofNatA A (if tr.write then 1 else 0)
    match tr.dir with
    | .L =>
      z' = cPairA A q'
        (cPairA A (divA A L (ofNatA A 2))
          (cPairA A (modA A L (ofNatA A 2)) (addA A w (mulA A (ofNatA A 2) R))))
    | .R =>
      z' = cPairA A q'
        (cPairA A (addA A w (mulA A (ofNatA A 2) L))
          (cPairA A (modA A R (ofNatA A 2)) (divA A R (ofNatA A 2)))))

/-- `k`-step reachability from `z₀` to `zₖ` via a Gödel `β`-sequence in `A`. -/
def ArithReachesA {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N)
    (k a b z₀ zₖ : A) : Prop :=
  betaA A a b (zeroA A) = z₀ ∧
  (∀ i : A, ltA A i k → ArithStepA A M (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = zₖ

/-- Witness `(k, a, b)` for a `Σ₁` halting history of `M` in `A`. -/
def IsHaltingHistoryA {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N)
    (k a b : A) : Prop :=
  ∃ zₖ : A, ArithReachesA A M k a b (initZConfigA A) zₖ ∧ cFstA A zₖ = zeroA A

section TMArithSound

theorem zConfigToNat_init {N : ℕ} [NeZero N] :
    zConfigToNat (ZConfig.init (N := N)) = initZConfigA ℕ := by
  simp [zConfigToNat, ZConfig.init, Zipper.blank, stateToNat, initZConfigA, ofNatA_nat, zeroA_nat]

theorem arithStepA_nat_zstep {N : ℕ} (M : TM N) (zc : ZConfig N) :
    ArithStepA ℕ M (zConfigToNat zc) (zConfigToNat (M.zstep zc)) := by
  unfold ArithStepA zConfigToNat
  have hfst := pa_cUnpair_cPair nat_models_PA
  simp only [cFstA, cSndA]
  have hf1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).1 = x := fun x y => by rw [hfst]
  have hs1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).2 = y := fun x y => by rw [hfst]
  rw [hf1, hs1, hf1, hs1, hf1, hs1]
  cases hst : zc.state with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    simp [TM.zstep, hst, stateToNat]
  | some q =>
    right
    refine ⟨q, zc.tape.cur, by simp [stateToNat, ofNatA_nat], (ofNatA_nat _).symm, ?_⟩
    simp only [TM.zstep, hst, Zipper.step, Zipper.write, Zipper.move]
    cases hd : (M.trans q zc.tape.cur).dir with
    | L =>
      simp only [Zipper.moveLeft, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
        bitsToNat_div_two, bitsToNat_mod_two, bitsToNat_cons]
      rfl
    | R =>
      simp only [Zipper.moveRight, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
        bitsToNat_div_two, bitsToNat_mod_two, bitsToNat_cons]
      rfl

private theorem zsteps_succ_right' {N : ℕ} (M : TM N) (k : ℕ) (zc : ZConfig N) :
    M.zsteps (k + 1) zc = M.zstep (M.zsteps k zc) := by
  induction k generalizing zc with
  | zero => rfl
  | succ k ih => exact ih (M.zstep zc)

theorem arithStepA_nat_unique {N : ℕ} (M : TM N) (zc : ZConfig N) {z' : ℕ}
    (h : ArithStepA ℕ M (zConfigToNat zc) z') : z' = zConfigToNat (M.zstep zc) := by
  have h1 := h
  unfold ArithStepA zConfigToNat at h1
  have hfst := pa_cUnpair_cPair nat_models_PA
  have hf1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).1 = x := fun x y => by rw [hfst]
  have hs1 : ∀ x y : ℕ, (cUnpairA ℕ (cPairA ℕ x y)).2 = y := fun x y => by rw [hfst]
  simp only [cFstA, cSndA] at h1
  rw [hf1, hs1, hf1, hs1, hf1, hs1] at h1
  rcases h1 with ⟨hq0, hz'⟩ | ⟨qi, b, hqi, hb, hstep⟩
  · have hnone : zc.state = none := by
      cases hst : zc.state with
      | none => rfl
      | some q => simp [hst, stateToNat, zeroA_nat] at hq0
    rw [hz', TM.zstep, hnone]; dsimp only [zConfigToNat]; rw [hnone]
  · cases hst : zc.state with
    | none => simp [hst, stateToNat, ofNatA_nat] at hqi
    | some q =>
      have hq_eq : q = qi := by
        simp only [hst, stateToNat, ofNatA_nat, Nat.add_right_cancel_iff] at hqi
        exact Fin.ext hqi
      have hb_eq : zc.tape.cur = b := by
        cases hcur : zc.tape.cur <;> cases b <;> simp [hcur, ofNatA_nat] at hb ⊢
      subst hq_eq; subst hb_eq
      simp only [TM.zstep, hst, Zipper.step, Zipper.write, Zipper.move, zConfigToNat]
      cases hd : (M.trans q zc.tape.cur).dir with
      | L =>
        rw [hd] at hstep; rw [hstep]
        simp [Zipper.moveLeft, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
          bitsToNat_div_two, bitsToNat_mod_two, bitsToNat_cons]
      | R =>
        rw [hd] at hstep; rw [hstep]
        simp [Zipper.moveRight, stateToNat, ofNatA_nat, divA_nat, modA_nat, addA_nat, mulA_nat,
          bitsToNat_div_two, bitsToNat_mod_two, bitsToNat_cons]

theorem nat_halts_iff_exists_history {N : ℕ} [NeZero N] (M : TM N) :
    M.Halts ↔ ∃ k a b : ℕ, IsHaltingHistoryA ℕ M k a b := by
  rw [TM.halts_iff_zsteps]
  constructor
  · rintro ⟨k, hk⟩
    have hseq : ∀ m : ℕ, ∃ a b : ℕ,
        ∀ i : ℕ, i ≤ m → betaA ℕ a b i = zConfigToNat (M.zsteps i ZConfig.init) := by
      intro m
      induction m with
      | zero =>
        rcases pa_beta_extend nat_models_PA 0 0 0 (zConfigToNat (M.zsteps 0 ZConfig.init)) with ⟨a,
          b, _, h0⟩
        refine ⟨a, b, fun i hi => ?_⟩
        have : i = 0 := Nat.le_zero.mp hi
        subst this; exact h0
      | succ m ih =>
        rcases ih with ⟨a, b, hab⟩
        rcases pa_beta_extend nat_models_PA a b (m + 1)
            (zConfigToNat (M.zsteps (m + 1) ZConfig.init)) with ⟨a', b', hagree, hs⟩
        refine ⟨a', b', fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hilt
        · exact hs
        · have hle : i ≤ m := Nat.lt_succ_iff.mp hilt
          rw [hagree i ((ltA_nat i (m + 1)).mpr hilt), hab i hle]
    rcases hseq k with ⟨a, b, hab⟩
    refine ⟨k, a, b, zConfigToNat (M.zsteps k ZConfig.init), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [zeroA_nat, hab 0 (Nat.zero_le k), ← zConfigToNat_init (N := N)]; rfl
    · intro i hi
      have hilt : i < k := (ltA_nat i k).mp hi
      rw [succA_nat, hab i (Nat.le_of_lt hilt), hab (i + 1) hilt, zsteps_succ_right']
      exact arithStepA_nat_zstep M (M.zsteps i ZConfig.init)
    · exact hab k (Nat.le_refl k)
    · have hnone : (M.zsteps k ZConfig.init).state = none := hk
      simp only [zConfigToNat, cFstA, hnone, stateToNat, zeroA_nat]
      exact (Prod.ext_iff.mp (pa_cUnpair_cPair nat_models_PA 0 _)).1
  · rintro ⟨k, a, b, zₖ, ⟨h0, hsteps, hk⟩, hhalted⟩
    have hmatch : ∀ i : ℕ, i ≤ k → betaA ℕ a b i = zConfigToNat (M.zsteps i ZConfig.init) := by
      intro i hi
      induction i with
      | zero =>
        rw [← zeroA_nat, h0, ← zConfigToNat_init (N := N)]; rfl
      | succ i ih =>
        have hilt : i < k := hi
        have hstep := hsteps i ((ltA_nat i k).mpr hilt)
        rw [ih (Nat.le_of_lt hilt)] at hstep
        have heq := arithStepA_nat_unique M (M.zsteps i ZConfig.init) hstep
        simpa [succA_nat, zsteps_succ_right'] using heq
    have hzk : zₖ = zConfigToNat (M.zsteps k ZConfig.init) :=
      hk.symm.trans (hmatch k (Nat.le_refl k))
    rw [hzk] at hhalted
    simp only [zConfigToNat, cFstA, zeroA_nat] at hhalted
    rw [(Prod.ext_iff.mp (pa_cUnpair_cPair nat_models_PA _ _)).1] at hhalted
    refine ⟨k, ?_⟩
    cases hst : (M.zsteps k ZConfig.init).state with
    | none => exact hst
    | some q => simp [hst, stateToNat] at hhalted

end TMArithSound

section Sigma1SentenceSyntax

/-- Weaken free-variable indices of an `L_arith`-term from `Fin m` to `Fin n` (`m ≤ n`). -/
def liftT {m n : ℕ} (h : m ≤ n) (t : L_arith.Term (Empty ⊕ Fin m)) :
    L_arith.Term (Empty ⊕ Fin n) :=
  t.relabel (Sum.map id (Fin.castLE h))

theorem realize_liftT_succ {A : Type} [L_arith.Structure A] {n : ℕ}
    (t : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) (a : A) :
    Term.realize (Sum.elim v (Fin.snoc xs a)) (liftT (Nat.le_succ n) t) =
      Term.realize (Sum.elim v xs) t := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  funext s
  rcases s with e | i
  · exact Empty.elim e
  · exact snoc_lt xs a i.val i.isLt

theorem realize_liftT_add {A : Type} [L_arith.Structure A] {n k : ℕ}
    (t : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A)
    (ys : Fin (n + k) → A) (hys : ∀ i : Fin n, ys ⟨i.val, by omega⟩ = xs i) :
    Term.realize (Sum.elim v ys) (liftT (Nat.le_add_right n k) t) =
      Term.realize (Sum.elim v xs) t := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  funext s
  rcases s with e | i
  · exact Empty.elim e
  · exact hys i

/-- Syntactic `<` formula `t₁ < t₂` (`∃ d, t₁ + S d = t₂`). -/
def fLt {n : ℕ} (t₁ t₂ : L_arith.Term (Empty ⊕ Fin n)) : L_arith.BoundedFormula Empty n :=
  BoundedFormula.ex
    (eqFA (tAdd (liftT (Nat.le_succ n) t₁) (tSucc (bvarA ⟨n, Nat.lt_succ_self n⟩)))
      (liftT (Nat.le_succ n) t₂))

theorem realize_fLt {A : Type} [L_arith.Structure A] {n : ℕ}
    (t₁ t₂ : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fLt t₁ t₂) v xs ↔
      ltA A (Term.realize (Sum.elim v xs) t₁) (Term.realize (Sum.elim v xs) t₂) := by
  simp only [fLt, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_tAdd, realize_tSucc, realize_liftT_succ, Term.realize_var, Sum.elim_inr,
    snoc_eq _ _ _ rfl]
  rfl

/-- Syntactic Cantor-pairing graph `cPair x y = z`. -/
def fCPair {n : ℕ} (x y z : L_arith.Term (Empty ⊕ Fin n)) : L_arith.BoundedFormula Empty n :=
  let x' := liftT (Nat.le_add_right n 2) x
  let y' := liftT (Nat.le_add_right n 2) y
  let z' := liftT (Nat.le_add_right n 2) z
  let s : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n, by omega⟩
  let tr : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n + 1, by omega⟩
  BoundedFormula.ex (BoundedFormula.ex (
    eqFA s (tAdd x' y') ⊓
    eqFA (tMul (numTerm 2) tr) (tMul s (tSucc s)) ⊓
    eqFA z' (tAdd tr x')))

theorem realize_fCPair {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n : ℕ}
    (x y z : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fCPair x y z) v xs ↔
      cPairA A (Term.realize (Sum.elim v xs) x) (Term.realize (Sum.elim v xs) y) =
        Term.realize (Sum.elim v xs) z := by
  simp only [fCPair, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tSucc, realize_numTerm,
    Term.realize_var, Sum.elim_inr]
  have hsnoc : ∀ (s tr : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc xs s) tr)) (liftT (Nat.le_add_right n 2) t) =
        Term.realize (Sum.elim v xs) t := fun s tr t =>
    realize_liftT_add (k := 2) t v xs (Fin.snoc (Fin.snoc xs s) tr)
      (fun i => by
        have hi := i.isLt
        rw [snoc_lt (n := n + 1) _ _ i.val (by omega), snoc_lt (n := n) _ _ i.val hi])
  have hs0 : ∀ s tr : A, (Fin.snoc (Fin.snoc xs s) tr : Fin (n + 2) → A) ⟨n, by omega⟩ = s :=
    fun s tr => by rw [snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hs1 : ∀ s tr : A, (Fin.snoc (Fin.snoc xs s) tr : Fin (n + 2) → A) ⟨n + 1, by omega⟩ = tr :=
    fun s tr => by rw [snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  simp only [hsnoc, hs0, hs1]
  constructor
  · rintro ⟨s, tr, ⟨hs, htr⟩, hz⟩
    have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
    have htr_eq : tr = triA A s := by
      have hd := congrArg (fun w => divA A w (ofNatA A 2)) htr
      rw [pa_div_mul_cancel_left hPA h2ne] at hd
      exact hd
    rw [hz, htr_eq, hs]; rfl
  · intro hc
    let vx := Term.realize (Sum.elim v xs) x
    let vy := Term.realize (Sum.elim v xs) y
    refine ⟨addA A vx vy, triA A (addA A vx vy), ⟨rfl, pa_mul_two_tri hPA _⟩, hc.symm⟩

/-- Syntactic Gödel-`β` graph `betaA a b i = y`. -/
def fBeta {n : ℕ} (a b i y : L_arith.Term (Empty ⊕ Fin n)) : L_arith.BoundedFormula Empty n :=
  let a' := liftT (Nat.le_add_right n 2) a
  let b' := liftT (Nat.le_add_right n 2) b
  let i' := liftT (Nat.le_add_right n 2) i
  let y' := liftT (Nat.le_add_right n 2) y
  let m' := tSucc (tMul (tSucc i') b')
  let q : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n, by omega⟩
  let d : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n + 1, by omega⟩
  BoundedFormula.ex (BoundedFormula.ex (
    eqFA a' (tAdd (tMul m' q) y') ⊓ eqFA (tAdd y' (tSucc d)) m'))

theorem realize_fBeta {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n : ℕ}
    (a b i y : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fBeta a b i y) v xs ↔
      betaA A (Term.realize (Sum.elim v xs) a) (Term.realize (Sum.elim v xs) b)
        (Term.realize (Sum.elim v xs) i) = Term.realize (Sum.elim v xs) y := by
  simp only [fBeta, eqFA, bvarA, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tSucc,
    Term.realize_var, Sum.elim_inr]
  have hsnoc : ∀ (q d : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc xs q) d)) (liftT (Nat.le_add_right n 2) t) =
        Term.realize (Sum.elim v xs) t := fun q d t =>
    realize_liftT_add (k := 2) t v xs (Fin.snoc (Fin.snoc xs q) d)
      (fun j => by
        have hj := j.isLt
        rw [snoc_lt (n := n + 1) _ _ j.val (by omega), snoc_lt (n := n) _ _ j.val hj])
  have hs0 : ∀ q d : A, (Fin.snoc (Fin.snoc xs q) d : Fin (n + 2) → A) ⟨n, by omega⟩ = q :=
    fun q d => by rw [snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hs1 : ∀ q d : A, (Fin.snoc (Fin.snoc xs q) d : Fin (n + 2) → A) ⟨n + 1, by omega⟩ = d :=
    fun q d => by rw [snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  simp only [hsnoc, hs0, hs1]
  let va := Term.realize (Sum.elim v xs) a
  let vb := Term.realize (Sum.elim v xs) b
  let vi := Term.realize (Sum.elim v xs) i
  let vy := Term.realize (Sum.elim v xs) y
  let m := succA A (mulA A (succA A vi) vb)
  have hm : m ≠ zeroA A := pa_succ_ne_zero hPA _
  constructor
  · rintro ⟨q, d, haq, hd⟩
    exact (pa_div_eq_of_eq_mul_add hPA hm haq ⟨d, hd⟩).2
  · intro hbeta
    refine ⟨divA A va m, ?_⟩
    have hlt : ltA A (modA A va m) m := pa_mod_lt hPA va m hm
    rw [show modA A va m = betaA A va vb vi from rfl, hbeta] at hlt
    rcases hlt with ⟨d, hd⟩
    exact ⟨d, by rw [← hbeta]; exact pa_div_add_mod hPA va m hm, hd⟩

/-- Syntactic disjunction over a finite list of `L_arith` formulas. -/
def fDisj {n : ℕ} : List (L_arith.BoundedFormula Empty n) → L_arith.BoundedFormula Empty n
  | [] => ⊥
  | φ :: φs => φ ⊔ fDisj φs

theorem realize_fDisj {A : Type} [L_arith.Structure A] {n : ℕ}
    (l : List (L_arith.BoundedFormula Empty n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fDisj l) v xs ↔ ∃ φ ∈ l, BoundedFormula.Realize φ v xs := by
  induction l with
  | nil => simp [fDisj]
  | cons φ φs ih => simp [fDisj, ih]

/-- Syntactic configuration unpacking `z = cPair q (cPair L (cPair c R))`. -/
def fUnpack {n : ℕ} (z q L c R : L_arith.Term (Empty ⊕ Fin n)) :
    L_arith.BoundedFormula Empty n :=
  let z' := liftT (Nat.le_add_right n 2) z
  let q' := liftT (Nat.le_add_right n 2) q
  let L' := liftT (Nat.le_add_right n 2) L
  let c' := liftT (Nat.le_add_right n 2) c
  let R' := liftT (Nat.le_add_right n 2) R
  let rest : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n, by omega⟩
  let cr : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n + 1, by omega⟩
  BoundedFormula.ex (BoundedFormula.ex (
    fCPair q' rest z' ⊓ fCPair L' cr rest ⊓ fCPair c' R' cr))

theorem realize_fUnpack {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {n : ℕ}
    (z q L c R : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fUnpack z q L c R) v xs ↔
      let vz := Term.realize (Sum.elim v xs) z
      let vq := Term.realize (Sum.elim v xs) q
      let vL := Term.realize (Sum.elim v xs) L
      let vc := Term.realize (Sum.elim v xs) c
      let vR := Term.realize (Sum.elim v xs) R
      cFstA A vz = vq ∧
      cFstA A (cSndA A vz) = vL ∧
      cFstA A (cSndA A (cSndA A vz)) = vc ∧
      cSndA A (cSndA A (cSndA A vz)) = vR := by
  simp only [fUnpack, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fCPair hPA]
  have hsnoc : ∀ (rest cr : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc xs rest) cr)) (liftT (Nat.le_add_right n 2) t) =
        Term.realize (Sum.elim v xs) t := fun rest cr t =>
    realize_liftT_add (k := 2) t v xs (Fin.snoc (Fin.snoc xs rest) cr)
      (fun j => by
        have hj := j.isLt
        rw [snoc_lt (n := n + 1) _ _ j.val (by omega), snoc_lt (n := n) _ _ j.val hj])
  have hs0 : ∀ rest cr : A, (Fin.snoc (Fin.snoc xs rest) cr : Fin (n + 2) →
    A) ⟨n, by omega⟩ = rest :=
    fun rest cr => by rw [snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hs1 : ∀ rest cr : A, (Fin.snoc (Fin.snoc xs rest) cr : Fin (n + 2) →
    A) ⟨n + 1, by omega⟩ = cr :=
    fun rest cr => by rw [snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  let vz := Term.realize (Sum.elim v xs) z
  let vq := Term.realize (Sum.elim v xs) q
  let vL := Term.realize (Sum.elim v xs) L
  let vc := Term.realize (Sum.elim v xs) c
  let vR := Term.realize (Sum.elim v xs) R
  constructor
  · rintro ⟨rest, cr, ⟨h1, h2⟩, h3⟩
    simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs0, hs1] at h1 h2 h3
    have hup1 := congrArg (cUnpairA A) h1
    rw [pa_cUnpair_cPair hPA] at hup1
    have hfq : cFstA A vz = vq := (Prod.ext_iff.mp hup1).1.symm
    have hsr : cSndA A vz = rest := (Prod.ext_iff.mp hup1).2.symm
    have hup2 := congrArg (cUnpairA A) h2
    rw [pa_cUnpair_cPair hPA, ← hsr] at hup2
    have hfL : cFstA A (cSndA A vz) = vL := (Prod.ext_iff.mp hup2).1.symm
    have hscr : cSndA A (cSndA A vz) = cr := (Prod.ext_iff.mp hup2).2.symm
    have hup3 := congrArg (cUnpairA A) h3
    rw [pa_cUnpair_cPair hPA, ← hscr] at hup3
    exact ⟨hfq, hfL, (Prod.ext_iff.mp hup3).1.symm, (Prod.ext_iff.mp hup3).2.symm⟩
  · rintro ⟨hq, hL, hc, hR⟩
    refine ⟨cSndA A vz, cSndA A (cSndA A vz), ⟨?_, ?_⟩, ?_⟩
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs0]
      rw [← hq]; exact pa_cPair_cUnpair hPA vz
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs0, hs1]
      rw [← hL]; exact pa_cPair_cUnpair hPA (cSndA A vz)
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hs1]
      rw [← hc, ← hR]; exact pa_cPair_cUnpair hPA (cSndA A (cSndA A vz))

/-- Syntactic single-step TM transition formula `ArithStepA A M z z'`. -/
def fStep {N : ℕ} (M : TM N) {n : ℕ} (z z' : L_arith.Term (Empty ⊕ Fin n)) :
    L_arith.BoundedFormula Empty n :=
  -- Quantify `q, L, c, R, q', L', c', R'` (8 variables: n .. n+7)
  let z8 := liftT (Nat.le_add_right n 8) z
  let z'8 := liftT (Nat.le_add_right n 8) z'
  let q : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n, by omega⟩
  let L : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 1, by omega⟩
  let c : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 2, by omega⟩
  let R : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 3, by omega⟩
  let q' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 4, by omega⟩
  let L' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 5, by omega⟩
  let c' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 6, by omega⟩
  let R' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 7, by omega⟩
  let branches : List (L_arith.BoundedFormula Empty (n + 8)) :=
    (List.finRange N).flatMap fun qi =>
      [false, true].map fun b =>
        let tr := M.trans qi b
        let bNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if b then 1 else 0)
        let q'Num : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (stateToNat tr.next)
        let wNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if tr.write then 1 else 0)
        let dirF : L_arith.BoundedFormula Empty (n + 8) :=
          match tr.dir with
          | .L =>
            eqFA L (tAdd (tMul (numTerm 2) L') c') ⊓
            (eqFA c' tZero ⊔ eqFA c' (numTerm 1)) ⊓
            eqFA R' (tAdd wNum (tMul (numTerm 2) R))
          | .R =>
            eqFA L' (tAdd wNum (tMul (numTerm 2) L)) ⊓
            eqFA R (tAdd (tMul (numTerm 2) R') c') ⊓
            (eqFA c' tZero ⊔ eqFA c' (numTerm 1))
        eqFA q (numTerm (qi.val + 1)) ⊓ eqFA c bNum ⊓ eqFA q' q'Num ⊓ dirF
  let body : L_arith.BoundedFormula Empty (n + 8) :=
    fUnpack z8 q L c R ⊓ fUnpack z'8 q' L' c' R' ⊓
    ((eqFA q tZero ⊓ eqFA z'8 z8) ⊔ fDisj branches)
  BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
    (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex body)))))))

private theorem pa_divMod_two_iff {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) (x q r : A) :
    (q = divA A x (ofNatA A 2) ∧ r = modA A x (ofNatA A 2)) ↔
      (x = addA A (mulA A (ofNatA A 2) q) r ∧ (r = zeroA A ∨ r = ofNatA A 1)) := by
  have h2ne : ofNatA A 2 ≠ zeroA A := pa_succ_ne_zero hPA _
  have hr_lt2 : (r = zeroA A ∨ r = ofNatA A 1) ↔ ltA A r (ofNatA A 2) := by
    constructor
    · rintro (rfl | rfl)
      · exact ⟨ofNatA A 1, by rw [pa_zero_add hPA]; rfl⟩
      · exact ⟨zeroA A, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_zero hPA]; rfl⟩
    · intro hlt
      rcases pa_lt_ofNat_cases hPA hlt with ⟨k, hk, rfl⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · left; rfl
      · right; rfl
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨pa_div_add_mod hPA x (ofNatA A 2) h2ne, hr_lt2.mpr (pa_mod_lt hPA x (ofNatA A 2) h2ne)⟩
  · rintro ⟨heq, hr⟩
    have hs := pa_div_eq_of_eq_mul_add hPA h2ne heq (hr_lt2.mp hr)
    exact ⟨hs.1.symm, hs.2.symm⟩

theorem realize_fStep {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {N : ℕ}
    (M : TM N) {n : ℕ} (z z' : L_arith.Term (Empty ⊕ Fin n)) (v : Empty → A) (xs : Fin n → A) :
    BoundedFormula.Realize (fStep M z z') v xs ↔
      ArithStepA A M (Term.realize (Sum.elim v xs) z) (Term.realize (Sum.elim v xs) z') := by
  simp only [fStep, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, realize_fUnpack hPA, realize_fDisj,
    BoundedFormula.realize_bdEqual]
  let vz := Term.realize (Sum.elim v xs) z
  let vz' := Term.realize (Sum.elim v xs) z'
  have hsnoc : ∀ (q L c R q' L' c' R' : A) (t : L_arith.Term (Empty ⊕ Fin n)),
      Term.realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R) q') L') c') R'))
        (liftT (Nat.le_add_right n 8) t) = Term.realize (Sum.elim v xs) t :=
    fun q L c R q' L' c' R' t =>
      realize_liftT_add (k := 8) t v xs
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc xs q) L) c) R) q') L') c') R')
        (fun j => by
          have hj := j.isLt
          rw [snoc_lt (n := n + 7) _ _ j.val (by omega), snoc_lt (n := n + 6) _ _ j.val (by omega),
            snoc_lt (n := n + 5) _ _ j.val (by omega), snoc_lt (n := n + 4) _ _ j.val (by omega),
            snoc_lt (n := n + 3) _ _ j.val (by omega), snoc_lt (n := n + 2) _ _ j.val (by omega),
            snoc_lt (n := n + 1) _ _ j.val (by omega), snoc_lt (n := n) _ _ j.val hj])
  have hv0 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n, by omega⟩ = q := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ n (by omega), snoc_lt (n := n + 6) _ _ n (by omega),
      snoc_lt (n := n + 5) _ _ n (by omega), snoc_lt (n := n + 4) _ _ n (by omega),
      snoc_lt (n := n + 3) _ _ n (by omega), snoc_lt (n := n + 2) _ _ n (by omega),
      snoc_lt (n := n + 1) _ _ n (by omega), snoc_eq (n := n) _ _ n rfl]
  have hv1 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 1, by omega⟩ = L := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 1) (by omega), snoc_lt (n := n + 6) _ _ (n + 1) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 1) (by omega), snoc_lt (n := n + 4) _ _ (n + 1) (by omega),
      snoc_lt (n := n + 3) _ _ (n + 1) (by omega), snoc_lt (n := n + 2) _ _ (n + 1) (by omega),
      snoc_eq (n := n + 1) _ _ (n + 1) rfl]
  have hv2 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 2, by omega⟩ = c := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 2) (by omega), snoc_lt (n := n + 6) _ _ (n + 2) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 2) (by omega), snoc_lt (n := n + 4) _ _ (n + 2) (by omega),
      snoc_lt (n := n + 3) _ _ (n + 2) (by omega), snoc_eq (n := n + 2) _ _ (n + 2) rfl]
  have hv3 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 3, by omega⟩ = R := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 3) (by omega), snoc_lt (n := n + 6) _ _ (n + 3) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 3) (by omega), snoc_lt (n := n + 4) _ _ (n + 3) (by omega),
      snoc_eq (n := n + 3) _ _ (n + 3) rfl]
  have hv4 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 4, by omega⟩ = q' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 4) (by omega), snoc_lt (n := n + 6) _ _ (n + 4) (by omega),
      snoc_lt (n := n + 5) _ _ (n + 4) (by omega), snoc_eq (n := n + 4) _ _ (n + 4) rfl]
  have hv5 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 5, by omega⟩ = L' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 5) (by omega), snoc_lt (n := n + 6) _ _ (n + 5) (by omega),
      snoc_eq (n := n + 5) _ _ (n + 5) rfl]
  have hv6 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 6, by omega⟩ = c' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_lt (n := n + 7) _ _ (n + 6) (by omega), snoc_eq (n := n + 6) _ _ (n + 6) rfl]
  have hv7 : ∀ (q L c R q' L' c' R' : A),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs q) L) c) R)
        q') L') c') R' :
        Fin (n + 8) → A) ⟨n + 7, by omega⟩ = R' := fun _ _ _ _ _ _ _ _ => by
    rw [snoc_eq (n := n + 7) _ _ (n + 7) rfl]
  constructor
  · rintro ⟨q, L, c, R, q', L', c', R', ⟨hu1, hu2⟩, hbr⟩
    simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, realize_tZero] at hu1 hu2 hbr
    rcases hu1 with ⟨rfl, rfl, rfl, rfl⟩
    rcases hu2 with ⟨hq', hL', hc', hR'⟩
    rcases hbr with ⟨hq0, hzz'⟩ | ⟨φ, hmem, hφ⟩
    · left; exact ⟨hq0, hzz'⟩
    · right
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨qi, ⟨b, _, rfl⟩⟩
      refine ⟨qi, b, ?_⟩
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        Term.realize_var, Sum.elim_inr, hv0, hv2, hv4, realize_numTerm] at hφ
      rcases hφ with ⟨⟨⟨hqi, hb⟩, hq'eq⟩, hdir⟩
      refine ⟨hqi, hb, ?_⟩
      cases hd : (M.trans qi b).dir with
      | L =>
        simp only [hd, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
          Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm] at hdir
        rcases hdir with ⟨⟨hL_eq, hc'_bits⟩, hR'_eq⟩
        have hdm := (pa_divMod_two_iff hPA _ L' c').mpr ⟨hL_eq, hc'_bits⟩
        dsimp only; rw [hd]
        calc Term.realize (Sum.elim v xs) z' = cPairA A q' (cPairA A L' (cPairA A c' R')) := by
              rw [← hq', ← hL', ← hc', ← hR']
              simp only [pa_cPair_cUnpair hPA]
          _ = cPairA A (ofNatA A (stateToNat (M.trans qi b).next))
                (cPairA A (divA A (cFstA A (cSndA A vz)) (ofNatA A 2))
                  (cPairA A (modA A (cFstA A (cSndA A vz)) (ofNatA A 2))
                    (addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                      (mulA A (ofNatA A 2) (cSndA A (cSndA A (cSndA A vz))))))) := by
              rw [hq'eq, hdm.1, hdm.2, hR'_eq]
      | R =>
        simp only [hd, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
          Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm] at hdir
        rcases hdir with ⟨⟨hL'_eq, hR_eq⟩, hc'_bits⟩
        have hdm := (pa_divMod_two_iff hPA _ R' c').mpr ⟨hR_eq, hc'_bits⟩
        dsimp only; rw [hd]
        calc Term.realize (Sum.elim v xs) z' = cPairA A q' (cPairA A L' (cPairA A c' R')) := by
              rw [← hq', ← hL', ← hc', ← hR']
              simp only [pa_cPair_cUnpair hPA]
          _ = cPairA A (ofNatA A (stateToNat (M.trans qi b).next))
                (cPairA A (addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                    (mulA A (ofNatA A 2) (cFstA A (cSndA A vz))))
                  (cPairA A (modA A (cSndA A (cSndA A (cSndA A vz))) (ofNatA A 2))
                    (divA A (cSndA A (cSndA A (cSndA A vz))) (ofNatA A 2)))) := by
              rw [hq'eq, hL'_eq, hdm.2, hdm.1]
  · intro hstep
    let q := cFstA A vz
    let L := cFstA A (cSndA A vz)
    let c := cFstA A (cSndA A (cSndA A vz))
    let R := cSndA A (cSndA A (cSndA A vz))
    let q' := cFstA A vz'
    let L' := cFstA A (cSndA A vz')
    let c' := cFstA A (cSndA A (cSndA A vz'))
    let R' := cSndA A (cSndA A (cSndA A vz'))
    refine ⟨q, L, c, R, q', L', c', R', ?_, ?_⟩
    · simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hv0, hv1, hv2, hv3, hv4, hv5, hv6,
        hv7]
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    · rcases hstep with ⟨hq0, hzz'⟩ | ⟨qi, b, hqi, hb, hdir⟩
      · left; simp only [hsnoc, bvarA, Term.realize_var, Sum.elim_inr, hv0, realize_tZero]
        exact ⟨hq0, hzz'⟩
      · right
        let tr := M.trans qi b
        let bNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if b then 1 else 0)
        let q'Num : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (stateToNat tr.next)
        let wNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if tr.write then 1 else 0)
        let dirF : L_arith.BoundedFormula Empty (n + 8) :=
          match tr.dir with
          | .L =>
            eqFA (bvarA ⟨n + 1, by omega⟩) (tAdd (tMul (numTerm 2) (bvarA ⟨n +
              5, by omega⟩)) (bvarA ⟨n + 6, by omega⟩)) ⊓
            (eqFA (bvarA ⟨n + 6, by omega⟩) tZero ⊔ eqFA (bvarA ⟨n + 6, by omega⟩) (numTerm 1)) ⊓
            eqFA (bvarA ⟨n + 7, by omega⟩) (tAdd wNum (tMul (numTerm 2) (bvarA ⟨n + 3, by omega⟩)))
          | .R =>
            eqFA (bvarA ⟨n + 5, by omega⟩) (tAdd wNum (tMul (numTerm 2) (bvarA ⟨n +
              1, by omega⟩))) ⊓
            eqFA (bvarA ⟨n + 3, by omega⟩) (tAdd (tMul (numTerm 2) (bvarA ⟨n +
              7, by omega⟩)) (bvarA ⟨n + 6, by omega⟩)) ⊓
            (eqFA (bvarA ⟨n + 6, by omega⟩) tZero ⊔ eqFA (bvarA ⟨n + 6, by omega⟩) (numTerm 1))
        refine ⟨eqFA (bvarA ⟨n, by omega⟩) (numTerm (qi.val + 1)) ⊓
          eqFA (bvarA ⟨n + 2, by omega⟩) bNum ⊓ eqFA (bvarA ⟨n + 4, by omega⟩) q'Num ⊓ dirF, ?_, ?_⟩
        · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨qi, b, by cases b <;> simp, rfl⟩
        · dsimp only [bNum, q'Num, dirF]
          simp only [bvarA, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
            Term.realize_var, Sum.elim_inr, hv0, hv2, hv4, realize_numTerm]
          dsimp only at hdir
          cases hd : (M.trans qi b).dir with
          | L =>
            rw [hd] at hdir
            have hup := congrArg (cUnpairA A) hdir
            rw [pa_cUnpair_cPair hPA] at hup
            have hq'_eq : q' = ofNatA A (stateToNat (M.trans qi b).next) :=
              (Prod.ext_iff.mp hup).1
            have hrest' := congrArg (cUnpairA A) (Prod.ext_iff.mp hup).2
            rw [pa_cUnpair_cPair hPA] at hrest'
            have hL'_eq : L' = divA A L (ofNatA A 2) := (Prod.ext_iff.mp hrest').1
            have hcr' := congrArg (cUnpairA A) (Prod.ext_iff.mp hrest').2
            rw [pa_cUnpair_cPair hPA] at hcr'
            have hc'_eq : c' = modA A L (ofNatA A 2) := (Prod.ext_iff.mp hcr').1
            have hR'_eq : R' = addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                (mulA A (ofNatA A 2) R) := (Prod.ext_iff.mp hcr').2
            have hdm := (pa_divMod_two_iff hPA L L' c').mp ⟨hL'_eq, hc'_eq⟩
            refine ⟨⟨⟨hqi, hb⟩, hq'_eq⟩, ?_⟩
            dsimp only [tr, wNum]
            simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup,
              BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
              Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm,
              hdm.1, hdm.2, hR'_eq, and_self]
          | R =>
            rw [hd] at hdir
            have hup := congrArg (cUnpairA A) hdir
            rw [pa_cUnpair_cPair hPA] at hup
            have hq'_eq : q' = ofNatA A (stateToNat (M.trans qi b).next) :=
              (Prod.ext_iff.mp hup).1
            have hrest' := congrArg (cUnpairA A) (Prod.ext_iff.mp hup).2
            rw [pa_cUnpair_cPair hPA] at hrest'
            have hL'_eq : L' = addA A (ofNatA A (if (M.trans qi b).write then 1 else 0))
                (mulA A (ofNatA A 2) L) := (Prod.ext_iff.mp hrest').1
            have hcr' := congrArg (cUnpairA A) (Prod.ext_iff.mp hrest').2
            rw [pa_cUnpair_cPair hPA] at hcr'
            have hc'_eq : c' = modA A R (ofNatA A 2) := (Prod.ext_iff.mp hcr').1
            have hR'_eq : R' = divA A R (ofNatA A 2) := (Prod.ext_iff.mp hcr').2
            have hdm := (pa_divMod_two_iff hPA R R' c').mp ⟨hR'_eq, hc'_eq⟩
            refine ⟨⟨⟨hqi, hb⟩, hq'_eq⟩, ?_⟩
            dsimp only [tr, wNum]
            simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup,
              BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tZero,
              Term.realize_var, Sum.elim_inr, hv1, hv3, hv5, hv6, hv7, realize_numTerm,
              hdm.1, hdm.2, hL'_eq, and_self]

/-- Closed `Σ₁` sentence in `L_arith` expressing that `M` has a `β`-coded halting history. -/
def sigma1Halts {N : ℕ} [NeZero N] (M : TM N) : L_arith.Sentence :=
  -- Bound vars: k (0), a (1), b (2)
  let k : L_arith.Term (Empty ⊕ Fin 3) := bvarA 0
  let a : L_arith.Term (Empty ⊕ Fin 3) := bvarA 1
  let b : L_arith.Term (Empty ⊕ Fin 3) := bvarA 2
  -- Init: `∃ z₀ q L c R, fBeta a b 0 z₀ ∧ fUnpack z₀ q L c R ∧ q = 1 ∧ L = 0 ∧ c = 0 ∧ R = 0`
  let fInit : L_arith.BoundedFormula Empty 3 :=
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
      (let z0 := bvarA 3; let q := bvarA 4; let L := bvarA 5; let c := bvarA 6; let R := bvarA 7
       fBeta (liftT (by omega) a) (liftT (by omega) b) tZero z0 ⊓
       fUnpack z0 q L c R ⊓
       eqFA q (numTerm 1) ⊓ eqFA L tZero ⊓ eqFA c tZero ⊓ eqFA R tZero)))))
  -- Step: `∀ i, i < k → ∃ z₁ z₂, fBeta a b i z₁ ∧ fBeta a b (S i) z₂ ∧ fStep M z₁ z₂`
  let fAllSteps : L_arith.BoundedFormula Empty 3 :=
    BoundedFormula.all
      (let i : L_arith.Term (Empty ⊕ Fin 4) := bvarA 3
       let k' := liftT (Nat.le_succ 3) k
       let a' := liftT (Nat.le_succ 3) a
       let b' := liftT (Nat.le_succ 3) b
       fLt i k' ⟹
         BoundedFormula.ex (BoundedFormula.ex
           (let z1 : L_arith.Term (Empty ⊕ Fin 6) := bvarA 4
            let z2 : L_arith.Term (Empty ⊕ Fin 6) := bvarA 5
            fBeta (liftT (by omega) a') (liftT (by omega) b') (liftT (by omega) i) z1 ⊓
            fBeta (liftT (by omega) a') (liftT (by omega) b') (tSucc (liftT (by omega) i)) z2 ⊓
            fStep M z1 z2)))
  -- Halt: `∃ zₖ q L c R, fBeta a b k zₖ ∧ fUnpack zₖ q L c R ∧ q = 0`
  let fHalt : L_arith.BoundedFormula Empty 3 :=
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
      (let zk := bvarA 3; let q := bvarA 4; let L := bvarA 5; let c := bvarA 6; let R := bvarA 7
       fBeta (liftT (by omega) a) (liftT (by omega) b) (liftT (by omega) k) zk ⊓
       fUnpack zk q L c R ⊓
       eqFA q tZero)))))
  BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (fInit ⊓ fAllSteps ⊓ fHalt)))

theorem realize_sigma1Halts {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {N : ℕ} [NeZero N] (M : TM N) :
    (A ⊨ sigma1Halts M) ↔ ∃ k a b : A, IsHaltingHistoryA A M k a b := by
  simp only [Sentence.Realize, Formula.Realize, sigma1Halts,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fLt,
    realize_fBeta hPA, realize_fUnpack hPA, realize_fStep hPA, BoundedFormula.realize_bdEqual]
  have hsnoc38 : ∀ (xs : Fin 3 → A) (z q L c R : A) (t : L_arith.Term (Empty ⊕ Fin 3)),
      Term.realize (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L)
        c) R))
        (liftT (by omega) t) = Term.realize (Sum.elim default xs) t := fun xs z q L c R t =>
    realize_liftT_add (k := 5) t default xs
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R)
      (fun i => by
        have hi := i.isLt
        rw [snoc_lt (n := 7) _ _ i.val (by omega), snoc_lt (n := 6) _ _ i.val (by omega),
          snoc_lt (n := 5) _ _ i.val (by omega), snoc_lt (n := 4) _ _ i.val (by omega),
          snoc_lt (n := 3) _ _ i.val hi])
  have hsnoc34 : ∀ (xs : Fin 3 → A) (i : A) (t : L_arith.Term (Empty ⊕ Fin 3)),
      Term.realize (Sum.elim default (Fin.snoc xs i)) (liftT (Nat.le_succ 3) t) =
        Term.realize (Sum.elim default xs) t := fun xs i t => realize_liftT_succ t default xs i
  have hsnoc46 : ∀ (xs : Fin 4 → A) (z1 z2 : A) (t : L_arith.Term (Empty ⊕ Fin 4)),
      Term.realize (Sum.elim default (Fin.snoc (Fin.snoc xs z1) z2)) (liftT (by omega) t) =
        Term.realize (Sum.elim default xs) t := fun xs z1 z2 t =>
    realize_liftT_add (k := 2) t default xs (Fin.snoc (Fin.snoc xs z1) z2)
      (fun i => by
        have hi := i.isLt
        rw [snoc_lt (n := 5) _ _ i.val (by omega), snoc_lt (n := 4) _ _ i.val hi])
  have h3_0 : ∀ k a b : A, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b : Fin 3 →
    A) 0 = k := fun _ _ _ => by dsimp [Fin.snoc]
  have h3_1 : ∀ k a b : A, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b : Fin 3 →
    A) 1 = a := fun _ _ _ => by dsimp [Fin.snoc]
  have h3_2 : ∀ k a b : A, (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b : Fin 3 →
    A) 2 = b := fun _ _ _ => by dsimp [Fin.snoc]
  have h4_3 : ∀ k a b i : A,
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → A) k) a) b) i : Fin 4 → A) 3 = i :=
    fun _ _ _ _ => by dsimp [Fin.snoc]
  have h6_4 : ∀ (xs : Fin 4 → A) (z1 z2 : A), (Fin.snoc (Fin.snoc xs z1) z2 : Fin 6 → A) 4 = z1 :=
    fun _ _ _ => by dsimp [Fin.snoc]
  have h6_5 : ∀ (xs : Fin 4 → A) (z1 z2 : A), (Fin.snoc (Fin.snoc xs z1) z2 : Fin 6 → A) 5 = z2 :=
    fun _ _ _ => by dsimp [Fin.snoc]
  have h8_3 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 3 = z :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_4 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 4 = q :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_5 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 5 = L :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_6 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 6 = c :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  have h8_7 : ∀ (xs : Fin 3 → A) (z q L c R : A),
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs z) q) L) c) R : Fin 8 → A) 7 = R :=
    fun _ _ _ _ _ _ => by dsimp [Fin.snoc]
  constructor
  · rintro ⟨k, a, b, ⟨hinit, hsteps⟩, hhalt⟩
    rcases hinit with ⟨z0, q0, L0, c0, R0, ⟨⟨⟨⟨⟨hb0, hu0⟩, hq0⟩, hL0⟩, hc0⟩, hR0⟩⟩
    rcases hhalt with ⟨zk, qk, Lk, ck, Rk, ⟨⟨hbk, huk⟩, hqk⟩⟩
    simp only [bvarA, hsnoc38, Term.realize_var, realize_tZero, realize_numTerm, Sum.elim_inr,
      h3_0, h3_1, h3_2, h8_3, h8_4, h8_5, h8_6, h8_7] at hb0 hu0 hq0 hL0 hc0 hR0 hbk huk hqk
    have hinit_eq : betaA A a b (zeroA A) = initZConfigA A := by
      have hz0' : z0 = initZConfigA A := by
        have h1 : z0 = cPairA A q0 (cPairA A L0 (cPairA A c0 R0)) := by
          rcases hu0 with ⟨rfl, rfl, rfl, rfl⟩
          simp only [pa_cPair_cUnpair hPA]
        rw [h1, hq0, hL0, hc0, hR0]; rfl
      exact hb0.trans hz0'
    refine ⟨k, a, b, zk, ⟨hinit_eq, ?_, hbk⟩, ?_⟩
    · intro i hi
      have hi' : ltA A i k := by
        simpa only [bvarA, hsnoc34, Term.realize_var, Sum.elim_inr, h3_0, h4_3] using hi
      rcases hsteps i
        (by simpa only [bvarA, hsnoc34, Term.realize_var, Sum.elim_inr, h3_0, h4_3] using hi') with
        ⟨z1, z2, ⟨hb1, hb2⟩, hs12⟩
      simp only [bvarA, hsnoc46, hsnoc34, Term.realize_var, realize_tSucc, Sum.elim_inr,
        h3_1, h3_2, h4_3, h6_4, h6_5] at hb1 hb2 hs12
      rw [hb1, hb2]; exact hs12
    · exact huk.1.trans hqk
  · rintro ⟨k, a, b, zk, ⟨hinit, hsteps, hbk⟩, hhalted⟩
    refine ⟨k, a, b, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨initZConfigA A, ofNatA A 1, zeroA A, zeroA A, zeroA A, ?_⟩
      have hup_init :
          cFstA A (initZConfigA A) = ofNatA A 1 ∧
          cFstA A (cSndA A (initZConfigA A)) = zeroA A ∧
          cFstA A (cSndA A (cSndA A (initZConfigA A))) = zeroA A ∧
          cSndA A (cSndA A (cSndA A (initZConfigA A))) = zeroA A := by
        have h1 :=
          pa_cUnpair_cPair hPA (ofNatA A 1) (cPairA A (zeroA A) (cPairA A (zeroA A) (zeroA A)))
        have h2 := pa_cUnpair_cPair hPA (zeroA A) (cPairA A (zeroA A) (zeroA A))
        have h3 := pa_cUnpair_cPair hPA (zeroA A) (zeroA A)
        simp only [initZConfigA, cFstA, cSndA, h1, h2, h3, and_self]
      simp only [bvarA, hsnoc38, Term.realize_var, realize_tZero, realize_numTerm, Sum.elim_inr,
        h3_1, h3_2, h8_3, h8_4, h8_5, h8_6, h8_7]
      exact ⟨⟨⟨⟨⟨hinit, hup_init⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
    · intro i hi
      have hi' : ltA A i k := by
        simpa only [bvarA, hsnoc34, Term.realize_var, Sum.elim_inr, h3_0, h4_3] using hi
      refine ⟨betaA A a b i, betaA A a b (succA A i), ⟨?_, ?_⟩, ?_⟩
      · simp only [bvarA, hsnoc46, hsnoc34, Term.realize_var, Sum.elim_inr, h3_1, h3_2, h4_3, h6_4]
      · simp only [bvarA, hsnoc46, hsnoc34, Term.realize_var, realize_tSucc, Sum.elim_inr,
          h3_1, h3_2, h4_3, h6_5]
      · simp only [bvarA, Term.realize_var, Sum.elim_inr, h6_4, h6_5]
        exact hsteps i hi'
    · refine ⟨zk, zeroA A, cFstA A (cSndA A zk), cFstA A (cSndA A (cSndA A zk)),
        cSndA A (cSndA A (cSndA A zk)), ?_⟩
      simp only [bvarA, hsnoc38, Term.realize_var, realize_tZero, Sum.elim_inr,
        h3_0, h3_1, h3_2, h8_3, h8_4, h8_5, h8_6, h8_7]
      exact ⟨⟨hbk, ⟨hhalted, trivial, trivial, trivial⟩⟩, trivial⟩

theorem nat_models_sigma1Halts_iff {N : ℕ} [NeZero N] (M : TM N) :
    (ℕ ⊨ sigma1Halts M) ↔ M.Halts :=
  (realize_sigma1Halts nat_models_PA M).trans (nat_halts_iff_exists_history M).symm

end Sigma1SentenceSyntax

end TMArith

/-! ### 5B. Register-Machine (`RMProg` / `recordLogicalProg`) Arithmetization over `A ⊨ PA` -/

section RMArith

/-- Register-machine state whose register contents live in an arbitrary `L_arith`-structure `A`. -/
structure ArithRMState (A : Type) (R P : ℕ) where
  pc : Fin P
  regs : Fin R → A

/-- Lift a concrete `ℕ`-valued `RMState R P` into `ArithRMState A R P`. -/
def ArithRMState.ofNat (A : Type) [L_arith.Structure A] {R P : ℕ}
    (s : RMState R P) : ArithRMState A R P where
  pc := s.pc
  regs := fun r => ofNatA A (s.regs r)

/-- Pack a finite tuple `Fin n → A` into a single element of `A` using right-nested `cPairA`. -/
noncomputable def packFinA (A : Type) [L_arith.Structure A] : {n : ℕ} → (Fin n → A) → A
  | 0, _ => zeroA A
  | _ + 1, f => cPairA A (f 0) (packFinA A (fun i => f i.succ))

/-- Unpack a finite tuple `Fin n → A` from a single element of `A` using `cFstA`/`cSndA`. -/
noncomputable def unpackFinA (A : Type) [L_arith.Structure A] : (n : ℕ) → A → Fin n → A
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.cons (cFstA A z) (unpackFinA A n (cSndA A z))

theorem pa_unpackFin_packFin {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :
    ∀ {n : ℕ} (f : Fin n → A), unpackFinA A n (packFinA A f) = f := by
  intro n f
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpackFinA, packFinA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [unpackFinA, packFinA, Fin.cons_succ, cSndA]
      rw [(Prod.ext_iff.mp (pa_cUnpair_cPair hPA (f 0) (packFinA A fun k => f k.succ))).2]
      exact congrFun (ih (fun k => f k.succ)) j

/-- Encode an `ArithRMState A R P` into a single element of `A` via `cPairA pc (packFinA regs)`. -/
noncomputable def encodeRMStateA (A : Type) [L_arith.Structure A] {R P : ℕ}
    (s : ArithRMState A R P) : A :=
  cPairA A (ofNatA A s.pc.val) (packFinA A s.regs)

theorem pa_encodeRMState_inj {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    {s₁ s₂ : ArithRMState A R P} (h : encodeRMStateA A s₁ = encodeRMStateA A s₂) : s₁ = s₂ := by
  have h1 := pa_cPair_inj hPA h
  have hpc : s₁.pc = s₂.pc := Fin.ext (pa_ofNat_inj hPA h1.1)
  have hregs : s₁.regs = s₂.regs := by
    have hu := congrArg (unpackFinA A R) h1.2
    simpa only [pa_unpackFin_packFin hPA] using hu
  cases s₁; cases s₂; cases hpc; subst hregs; rfl

/-- Single register-machine step relation in `A` (stuttering on `.halt`). -/
def ArithRMStep (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (s s' : ArithRMState A R P) : Prop :=
  match prog s.pc with
  | .halt => s' = s
  | .jmp tgt => s' = { pc := tgt, regs := s.regs }
  | .inc k nxt =>
    s' = { pc := nxt, regs := fun r => if r = k then succA A (s.regs k) else s.regs r }
  | .decNZ k zNxt nzNxt =>
    (s.regs k = zeroA A ∧ s' = { pc := zNxt, regs := s.regs }) ∨
    (∃ r' : A, s.regs k = succA A r' ∧
      s' = { pc := nzNxt, regs := fun r => if r = k then r' else s.regs r })

/-- Single register-machine step on `encodeRMStateA` codes inside `A`. -/
def ArithRMStepCode (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (z z' : A) : Prop :=
  ∃ s s' : ArithRMState A R P,
    z = encodeRMStateA A s ∧ z' = encodeRMStateA A s' ∧ ArithRMStep A prog s s'

/-- `k`-step `β`-sequence reachability for `prog` from `s₀` to `sₖ` inside `A`. -/
def ArithRMReaches (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (k a b : A) (s₀ sₖ : ArithRMState A R P) : Prop :=
  betaA A a b (zeroA A) = encodeRMStateA A s₀ ∧
  (∀ i : A, ltA A i k → ArithRMStepCode A prog (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = encodeRMStateA A sₖ

/-- `prog` reaches a `.halt` instruction from `s₀` along a `β`-coded trajectory of length `k` in
`A`. -/
def ArithRMHalts (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (s₀ : ArithRMState A R P) : Prop :=
  ∃ (k a b : A) (sₖ : ArithRMState A R P),
    ArithRMReaches A prog k a b s₀ sₖ ∧ prog sₖ.pc = .halt

/-- Initial canonical `ArithRMState` of `recordLogicalProg` inside `A`. -/
def arithRecordCanonicalState (A : Type) [L_arith.Structure A] :
    ArithRMState A recordNumRegs recordProgLen :=
  ArithRMState.ofNat A recordCanonicalState

theorem arithRMStep_single_step {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    (prog : RMProg R P) {s₀ s₁ : ArithRMState A R P} (h : ArithRMStep A prog s₀ s₁) :
    ∃ a b : A, ArithRMReaches A prog (ofNatA A 1) a b s₀ s₁ := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (encodeRMStateA A s₀) with ⟨a₀, b₀, _, h0⟩
  rcases pa_beta_extend hPA a₀ b₀ (ofNatA A 1) (encodeRMStateA A s₁) with ⟨a, b, hagree, h1⟩
  refine ⟨a, b, ?_, ?_, h1⟩
  · have hlt : ltA A (zeroA A) (ofNatA A 1) :=
      ⟨zeroA A, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_zero_add hPA]⟩
    rw [hagree (zeroA A) hlt, h0]
  · intro i hi
    rcases pa_lt_ofNat_cases hPA hi with ⟨k, hk, rfl⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [pa_ofNat_zero, hagree (zeroA A) ⟨zeroA A, by rw [pa_ofNat_succ, pa_ofNat_zero,
      pa_zero_add hPA]⟩,
      h0, show succA A (zeroA A) = ofNatA A 1 from rfl, h1]
    exact ⟨s₀, s₁, rfl, rfl, h⟩

theorem arithRMReaches_trans {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    (prog : RMProg R P) {k₁ a₁ b₁ k₂ a₂ b₂ : A} {s₀ s₁ s₂ : ArithRMState A R P}
    (h1 : ArithRMReaches A prog k₁ a₁ b₁ s₀ s₁)
    (h2 : ArithRMReaches A prog k₂ a₂ b₂ s₁ s₂) :
    ∃ a b : A, ArithRMReaches A prog (addA A k₁ k₂) a b s₀ s₂ := by
  have hP : Definable1 A (fun m => ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j)) := by
    have h_b1 : DefinableFun1 A (betaA A a₁ b₁) := pa_definableFun1_beta_left hPA a₁ b₁
    have h_b2 : DefinableFun1 A (betaA A a₂ b₂) := pa_definableFun1_beta_left hPA a₂ b₂
    have h_mod2 : DefinableFun2 A (modA A) := pa_definableFun2_mod hPA
    -- Pack `(m, a, b)` as `u = cPair m (cPair a b)`
    let fm : A → A := cFstA A
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hfm : DefinableFun1 A fm := pa_definableFun1_cFst hPA
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u_i : DefinableFun2 A (fun u i => betaA A (fa u) (fb u) i) := by
      have heq : (fun u i => betaA A (fa u) (fb u) i) =
          (fun u i => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A i) (fb u)))) := by
        funext u i; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    have hbeta_u_kj : DefinableFun2 A (fun u j => betaA A (fa u) (fb u) (addA A k₁ j)) := by
      have heq : (fun u j => betaA A (fa u) (fb u) (addA A k₁ j)) =
          (fun u j => modA A (fa u) (addA A (ofNatA A 1)
            (mulA A (addA A (ofNatA A 1) (addA A k₁ j)) (fb u)))) := by
        funext u j; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul
            (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
              (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const k₁) DefinableFun2.snd))
            (DefinableFun2.comp_left hfb)))
    have hc1 : Definable1 A (fun u => ∀ i : A,
      leA A i k₁ → betaA A (fa u) (fb u) i = betaA A a₁ b₁ i) :=
      Definable1.all
        ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.const k₁)).imp
          (Definable2.eq_fun2 hbeta_u_i (DefinableFun2.comp_right h_b1)))
    have hc2 : Definable1 A (fun u => ∀ j : A,
      leA A j (fm u) → betaA A (fa u) (fb u) (addA A k₁ j) = betaA A a₂ b₂ j) :=
      Definable1.all
        ((Definable2.app2 Definable2.le DefinableFun2.snd (DefinableFun2.comp_left hfm)).imp
          (Definable2.eq_fun2 hbeta_u_kj (DefinableFun2.comp_right h_b2)))
    exact Definable1.ex_pair hPA
      (R := fun m a b =>
        (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
        (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j))
      (hc1.and hc2)
  have hex : ∀ m : A, ∃ a b : A,
      (∀ i : A, leA A i k₁ → betaA A a b i = betaA A a₁ b₁ i) ∧
      (∀ j : A, leA A j m → betaA A a b (addA A k₁ j) = betaA A a₂ b₂ j) := by
    refine pa_induction hPA hP ?_ ?_
    · refine ⟨a₁, b₁, fun _ _ => rfl, fun j hj => ?_⟩
      have hj0 : j = zeroA A := pa_le_antisymm hPA hj (pa_zero_le hPA j)
      rw [hj0, pa_add_zero hPA, h1.2.2, h2.1]
    · rintro m ⟨a, b, ha1, ha2⟩
      rcases pa_beta_extend hPA a b (addA A k₁ (succA A m)) (betaA A a₂ b₂ (succA A m)) with
        ⟨a', b', hagree, hs⟩
      refine ⟨a', b', fun i hi => ?_, fun j hj => ?_⟩
      · have hilt : ltA A i (addA A k₁ (succA A m)) := by
          rcases hi with ⟨d, hd⟩
          refine ⟨addA A d m, ?_⟩
          rw [← pa_add_succ hPA, ← pa_add_assoc hPA, hd, pa_add_succ hPA]
        rw [hagree i hilt, ha1 i hi]
      · rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with hjm | rfl
        · have hjlt : ltA A (addA A k₁ j) (addA A k₁ (succA A m)) := by
            rcases hjm with ⟨d, hd⟩
            refine ⟨d, ?_⟩
            rw [← hd, pa_add_succ hPA, pa_add_assoc hPA, pa_add_succ hPA]
          rw [hagree _ hjlt, ha2 j hjm]
        · exact hs
  rcases hex k₂ with ⟨a, b, ha1, ha2⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [ha1 (zeroA A) (pa_zero_le hPA k₁), h1.1]
  · intro i hi
    rcases pa_le_total hPA k₁ i with hk1_le_i | hi_le_k1
    · rcases hk1_le_i with ⟨j, rfl⟩
      have hj_lt_k2 : ltA A j k₂ := by
        rcases hi with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [pa_add_assoc hPA] at hd
        exact pa_add_left_cancel hPA hd
      have hj_le_k2 : leA A j k₂ := ((pa_lt_iff_le_and_ne hPA).mp hj_lt_k2).1
      have hsj_le_k2 : leA A (succA A j) k₂ := by
        rcases hj_lt_k2 with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
      rw [ha2 j hj_le_k2, ← pa_add_succ hPA k₁ j, ha2 (succA A j) hsj_le_k2]
      exact h2.2.1 j hj_lt_k2
    · by_cases hik : i = k₁
      · subst hik
        have hk2_pos : ltA A (zeroA A) k₂ := by
          rcases hi with ⟨d, hd⟩
          refine ⟨d, ?_⟩
          rw [pa_zero_add hPA]
          exact pa_add_left_cancel hPA hd
        have h1_le_k2 : leA A (ofNatA A 1) k₂ := by
          rcases hk2_pos with ⟨d₀, hd₀⟩
          refine ⟨d₀, ?_⟩
          rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, ← pa_add_succ hPA, ← hd₀,
            pa_zero_add hPA]
        have hzero_le : leA A (zeroA A) k₂ := pa_zero_le hPA k₂
        have hleft : betaA A a b i = betaA A a₂ b₂ (zeroA A) := by
          conv_lhs => rw [← pa_add_zero hPA i]
          exact ha2 (zeroA A) hzero_le
        have hright : betaA A a b (succA A i) = betaA A a₂ b₂ (succA A (zeroA A)) := by
          conv_lhs => rw [← pa_add_zero hPA i, ← pa_add_succ hPA i (zeroA A)]
          exact ha2 (succA A (zeroA A)) h1_le_k2
        rw [hleft, hright]
        exact h2.2.1 (zeroA A) hk2_pos
      · have hi_lt : ltA A i k₁ := (pa_lt_iff_le_and_ne hPA).mpr ⟨hi_le_k1, hik⟩
        have hsi_le : leA A (succA A i) k₁ := by
          rcases hi_lt with ⟨d, hd⟩
          exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
        rw [ha1 i hi_le_k1, ha1 (succA A i) hsi_le]
        exact h1.2.1 i hi_lt
  · rw [ha2 k₂ (pa_le_refl hPA k₂), h2.2.2]

end RMArith

end ZfcIndependentTm.Sigma1
