/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Propositions

/-!
# Constructive Zero-Axiom (`[]`) Hilbert Combinators for O'Rear's `ZFProvable`

Derives full classical propositional logic (`zfId`, `zfK`, `zfS`, `zfSwap`, `zfB`, `zfDne`,
`zfPeirce`, `zfContr`, `zfContra1`, `zfContra2`, `zfAnd*`), the list-context deduction theorem
(`zfProvL`), and core Tarski $S_2$ quantifier/equality combinators (`zfRM`, `zfEqRefl`,
`zfEqSymm`, `zfEqTrans`, `zfB6a_eq`, `zfB6a_mem`, `zfB6c_contra`) directly from
`ConjectureMachines.ZFProvable` (`Challenge.lean` / `Cryptids.Propositions`) with zero axioms
(`[]`, zero `Classical.choice`, zero `propext`, zero `Quot.sound`).
-/

@[expose] public section

namespace ConjectureMachines.Semantics.Zf173

open ConjectureMachines

/-! ## 1. Propositional Completeness from `{b1, b2, b3, mp}` (Łukasiewicz 1929) -/

/-- Implication composition: `⊢ (a → b) → (b → c) → (a → c)` (`b1`). -/
theorem zfComp {a b c : Nat} (hab : ZFProvable (zfImp a b)) (hbc : ZFProvable (zfImp b c)) :
    ZFProvable (zfImp a c) :=
  ZFProvable.mp hbc (ZFProvable.mp hab (ZFProvable.b1 a b c))

private theorem zfL2 (a b c : Nat) :
    ZFProvable (zfImp (zfImp (zfImp (zfNot a) b) c) (zfImp a c)) :=
  ZFProvable.mp (ZFProvable.b3 a b) (ZFProvable.b1 a (zfImp (zfNot a) b) c)

private theorem zfL3 (c a b d : Nat) :
    ZFProvable (zfImp (zfImp (zfImp (zfImp a b) (zfImp c b)) d) (zfImp (zfImp c a) d)) :=
  ZFProvable.mp (ZFProvable.b1 c a b)
    (ZFProvable.b1 (zfImp c a) (zfImp (zfImp a b) (zfImp c b)) d)

private theorem zfL4 (a b c : Nat) :
    ZFProvable (zfImp (zfImp a (zfNot b)) (zfImp b (zfImp a c))) :=
  ZFProvable.mp (zfL2 b c (zfImp a c)) (zfL3 a (zfNot b) c (zfImp b (zfImp a c)))

private theorem zfL5 (a b c : Nat) :
    ZFProvable (zfImp a (zfImp b (zfImp (zfNot a) c))) :=
  ZFProvable.mp (zfL4 (zfNot a) b c) (zfL2 a (zfNot b) (zfImp b (zfImp (zfNot a) c)))

private theorem zfL6 (b a c d : Nat) :
    ZFProvable (zfImp (zfImp (zfImp a (zfImp (zfNot b) c)) d) (zfImp b d)) :=
  ZFProvable.mp (zfL5 b a c) (ZFProvable.b1 b (zfImp a (zfImp (zfNot b) c)) d)

private theorem zfL7 (a b c d : Nat) :
    ZFProvable (zfImp (zfImp a (zfImp b c)) (zfImp (zfImp d b) (zfImp a (zfImp d c)))) :=
  ZFProvable.mp (zfL3 d b c (zfImp a (zfImp d c)))
    (zfL3 a (zfImp b c) (zfImp d c) (zfImp (zfImp d b) (zfImp a (zfImp d c))))

private theorem zfL9 (a b : Nat) :
    ZFProvable (zfImp (zfImp a b) (zfImp (zfImp (zfNot a) a) b)) :=
  ZFProvable.mp (ZFProvable.b2 a) (ZFProvable.b1 (zfImp (zfNot a) a) a b)

private theorem zfL10 (d b c : Nat) :
    ZFProvable (zfImp (zfImp d (zfImp (zfNot b) b)) (zfImp (zfImp b c) (zfImp d c))) :=
  ZFProvable.mp (zfL9 b c) (zfL7 (zfImp b c) (zfImp (zfNot b) b) c d)

private theorem zfL11 (a b c : Nat) :
    ZFProvable (zfImp a (zfImp (zfImp a b) (zfImp c b))) :=
  ZFProvable.mp (zfL10 c a b) (zfL6 a c a (zfImp (zfImp a b) (zfImp c b)))

private theorem zfL12 (a b c d : Nat) :
    ZFProvable (zfImp (zfImp (zfImp (zfImp a b) (zfImp c b)) d) (zfImp a d)) :=
  ZFProvable.mp (zfL11 a b c) (ZFProvable.b1 a (zfImp (zfImp a b) (zfImp c b)) d)

private theorem zfL13 (a b c : Nat) :
    ZFProvable (zfImp (zfImp (zfImp (zfImp (zfNot a) a) b) c) (zfImp (zfImp a b) c)) :=
  ZFProvable.mp (zfL9 a b) (ZFProvable.b1 (zfImp a b) (zfImp (zfImp (zfNot a) a) b) c)

/-- Identity: `⊢ a → a`. -/
theorem zfId (a : Nat) : ZFProvable (zfImp a a) :=
  ZFProvable.mp (ZFProvable.b2 a) (zfL2 a a a)

private theorem zfL15 (a b : Nat) : ZFProvable (zfImp (zfNot (zfImp a a)) b) :=
  ZFProvable.mp (zfId a) (ZFProvable.b3 (zfImp a a) b)

private theorem zfL16 (a b c : Nat) : ZFProvable (zfImp a (zfImp (zfNot (zfImp b b)) c)) :=
  ZFProvable.mp (zfL15 b (zfNot a)) (zfL4 (zfNot (zfImp b b)) a c)

private theorem zfL17 (d a b c : Nat) :
    ZFProvable (zfImp (zfImp (zfImp (zfNot (zfImp a a)) b) c) (zfImp d c)) :=
  ZFProvable.mp (zfL16 d a b) (ZFProvable.b1 d (zfImp (zfNot (zfImp a a)) b) c)

private theorem zfL18 (a b c : Nat) :
    ZFProvable (zfImp (zfImp (zfImp a a) b) (zfImp c b)) :=
  ZFProvable.mp (zfL17 c a (zfImp a a) b) (zfL13 (zfImp a a) b (zfImp c b))

private theorem zfL19 (c y z : Nat) :
    ZFProvable (zfImp (zfImp y z) (zfImp (zfImp (zfImp c c) y) z)) :=
  ZFProvable.mp (zfL18 c y (zfNot y)) (zfL10 (zfImp (zfImp c c) y) y z)

private theorem zfL20 (a b : Nat) : ZFProvable (zfImp (zfImp (zfImp a a) b) b) :=
  ZFProvable.mp (zfId b) (zfL19 a b b)

/-- Weakening (`K`): `⊢ a → (b → a)`. -/
theorem zfK (a b : Nat) : ZFProvable (zfImp a (zfImp b a)) :=
  ZFProvable.mp (zfL20 a (zfImp b a)) (zfL12 a a b (zfImp b a))

/-- Assertion (`C*`): `⊢ a → ((a → b) → b)`. -/
theorem zfCstar (a b : Nat) : ZFProvable (zfImp a (zfImp (zfImp a b) b)) :=
  zfComp (zfL11 a b (zfNot b))
    (zfComp (zfL10 (zfImp a b) b b) (zfL20 b (zfImp (zfImp a b) b)))

/-- Permutation (`SWAP`): `⊢ (a → (b → c)) → (b → (a → c))`. -/
theorem zfSwap (a b c : Nat) : ZFProvable (zfImp (zfImp a (zfImp b c)) (zfImp b (zfImp a c))) :=
  zfComp (ZFProvable.b1 a (zfImp b c) c)
    (ZFProvable.mp (zfCstar b c) (ZFProvable.b1 b (zfImp (zfImp b c) c) (zfImp a c)))

/-- Prefixing (`B`): `⊢ (b → c) → ((a → b) → (a → c))`. -/
theorem zfB (a b c : Nat) : ZFProvable (zfImp (zfImp b c) (zfImp (zfImp a b) (zfImp a c))) :=
  ZFProvable.mp (ZFProvable.b1 a b c) (zfSwap (zfImp a b) (zfImp b c) (zfImp a c))

/-- Double negation elimination (`DNE`): `⊢ ¬¬a → a`. -/
theorem zfDne (a : Nat) : ZFProvable (zfImp (zfNot (zfNot a)) a) :=
  zfComp (ZFProvable.mp (ZFProvable.b3 (zfNot a) a) (zfSwap (zfNot a) (zfNot (zfNot a)) a))
    (ZFProvable.b2 a)

/-- Ex falso from negation: `⊢ ¬a → (a → b)`. -/
theorem zfEfqNeg (a b : Nat) : ZFProvable (zfImp (zfNot a) (zfImp a b)) :=
  ZFProvable.mp (ZFProvable.b3 a b) (zfSwap a (zfNot a) b)

/-- Peirce's law: `⊢ ((a → b) → a) → a`. -/
theorem zfPeirce (a b : Nat) : ZFProvable (zfImp (zfImp (zfImp a b) a) a) :=
  zfComp (ZFProvable.mp (zfEfqNeg a b) (ZFProvable.b1 (zfNot a) (zfImp a b) a))
    (ZFProvable.b2 a)

/-- Contraction: `⊢ (a → (a → b)) → (a → b)`. -/
theorem zfContr (a b : Nat) : ZFProvable (zfImp (zfImp a (zfImp a b)) (zfImp a b)) :=
  zfComp (ZFProvable.mp (zfPeirce a b) (ZFProvable.b1 (zfImp (zfImp a b) a) a (zfImp a b)))
    (zfPeirce (zfImp a b) a)

/-- Distribution (`S`): `⊢ (a → (b → c)) → ((a → b) → (a → c))`. -/
theorem zfS (a b c : Nat) :
    ZFProvable (zfImp (zfImp a (zfImp b c)) (zfImp (zfImp a b) (zfImp a c))) :=
  zfComp
    (ZFProvable.mp (zfB a b c) (zfB a (zfImp b c) (zfImp (zfImp a b) (zfImp a c))))
    (zfComp (zfSwap a (zfImp a b) (zfImp a c))
      (ZFProvable.mp (zfContr a c) (zfB (zfImp a b) (zfImp a (zfImp a c)) (zfImp a c))))

/-- Double negation introduction: `⊢ a → ¬¬a`. -/
theorem zfNni (a : Nat) : ZFProvable (zfImp a (zfNot (zfNot a))) :=
  zfComp
    (zfComp (ZFProvable.b3 a (zfNot (zfNot a)))
      (ZFProvable.mp (zfDne (zfNot a))
        (ZFProvable.b1 (zfNot (zfNot (zfNot a))) (zfNot a) (zfNot (zfNot a)))))
    (ZFProvable.b2 (zfNot (zfNot a)))

/-- Contraposition (`(a → b) → (¬b → ¬a)`). -/
theorem zfContra1 (a b : Nat) : ZFProvable (zfImp (zfImp a b) (zfImp (zfNot b) (zfNot a))) :=
  zfComp
    (ZFProvable.mp (ZFProvable.b3 b (zfNot a)) (zfB a b (zfImp (zfNot b) (zfNot a))))
    (zfComp (zfSwap a (zfNot b) (zfNot a))
      (ZFProvable.mp
        (zfComp (ZFProvable.mp (zfDne a) (ZFProvable.b1 (zfNot (zfNot a)) a (zfNot a)))
          (ZFProvable.b2 (zfNot a)))
        (zfB (zfNot b) (zfImp a (zfNot a)) (zfNot a))))

/-- Reverse contraposition (`(¬b → ¬a) → (a → b)`). -/
theorem zfContra2 (a b : Nat) : ZFProvable (zfImp (zfImp (zfNot b) (zfNot a)) (zfImp a b)) :=
  zfComp (zfContra1 (zfNot b) (zfNot a))
    (zfComp (ZFProvable.mp (zfNni a) (ZFProvable.b1 a (zfNot (zfNot a)) (zfNot (zfNot b))))
      (ZFProvable.mp (zfDne b) (zfB a (zfNot (zfNot b)) b)))

/-! ## 2. Canonical Falsum `zfBot := ¬(v₀ = v₀)` and `zfAnd` Combinators -/

/-- Canonical falsum in `ZFProvable`: `¬(v₀ = v₀)`. -/
def zfBot : Nat := zfNot (zfEq 0 0)

/-- Ex falso from `zfBot`: `⊢ zfBot → φ`. -/
theorem zfEfqBot (φ : Nat) : ZFProvable (zfImp zfBot φ) :=
  ZFProvable.mp ZFProvable.moot (ZFProvable.b3 (zfEq 0 0) φ)

/-- `⊢ (φ → zfBot) → ¬φ`. -/
theorem zfImpBotToNot (φ : Nat) : ZFProvable (zfImp (zfImp φ zfBot) (zfNot φ)) :=
  zfComp (zfContra1 φ zfBot)
    (ZFProvable.mp (ZFProvable.mp ZFProvable.moot (zfNni (zfEq 0 0)))
      (zfCstar (zfNot zfBot) (zfNot φ)))

/-- `⊢ ¬φ → (φ → zfBot)`. -/
theorem zfNotToImpBot (φ : Nat) : ZFProvable (zfImp (zfNot φ) (zfImp φ zfBot)) :=
  zfEfqNeg φ zfBot

/-- `⊢ ((φ → zfBot) → zfBot) → φ`. -/
theorem zfDneBot (φ : Nat) : ZFProvable (zfImp (zfImp (zfImp φ zfBot) zfBot) φ) :=
  zfComp
    (zfComp (ZFProvable.mp (zfNotToImpBot φ) (ZFProvable.b1 (zfNot φ) (zfImp φ zfBot) zfBot))
      (zfImpBotToNot (zfNot φ)))
    (zfDne φ)

/-- Conjunction left elimination: `⊢ (a ∧ b) → a`. -/
theorem zfAndEL (a b : Nat) : ZFProvable (zfImp (zfAnd a b) a) :=
  zfComp (zfContra1 (zfNot a) (zfImp a (zfNot b)) |> fun h => ZFProvable.mp
    (zfEfqNeg a (zfNot b)) h)
    (zfDne a)

/-- Conjunction right elimination: `⊢ (a ∧ b) → b`. -/
theorem zfAndER (a b : Nat) : ZFProvable (zfImp (zfAnd a b) b) :=
  zfComp (ZFProvable.mp (zfK (zfNot b) a) (zfContra1 (zfNot b) (zfImp a (zfNot b))))
    (zfDne b)

/-! ## 3. List-Context Deduction Engine (`zfProvL`) -/

/-- Nested implication `a₁ → (a₂ → ... → φ)`. -/
def zfImpList : List Nat → Nat → Nat
  | [], φ => φ
  | a :: L, φ => zfImp a (zfImpList L φ)

/-- Context-based provability in `ZFProvable`. -/
abbrev zfProvL (L : List Nat) (φ : Nat) : Prop := ZFProvable (zfImpList L φ)

theorem zfProvL_of_proof {L : List Nat} {φ : Nat} (h : ZFProvable φ) : zfProvL L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact ZFProvable.mp ih (zfK _ a)

theorem zfProvL_head (a : Nat) (L : List Nat) : zfProvL (a :: L) a := by
  induction L with
  | nil => exact zfId a
  | cons b L ih => exact ZFProvable.mp (ZFProvable.mp ih (zfK _ b)) (zfSwap b a (zfImpList L a))

theorem zfProvL_tail {a : Nat} {L : List Nat} {φ : Nat} (h : zfProvL L φ) : zfProvL (a :: L) φ :=
  ZFProvable.mp h (zfK _ a)

theorem zfProvL_mem {L : List Nat} {φ : Nat} (h : φ ∈ L) : zfProvL L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact zfProvL_head φ L
    | tail _ hm => exact zfProvL_tail (ih hm)

private theorem zfImpList_mp (L : List Nat) (a b : Nat) :
    ZFProvable (zfImp (zfImpList L (zfImp a b)) (zfImp (zfImpList L a) (zfImpList L b))) := by
  induction L with
  | nil => exact zfId (zfImp a b)
  | cons y L ih =>
    exact zfComp (ZFProvable.mp ih (zfB y _ _)) (zfS y (zfImpList L a) (zfImpList L b))

theorem zfProvL_mp {L : List Nat} {a b : Nat} (h1 : zfProvL L (zfImp a b)) (h2 : zfProvL L a) :
    zfProvL L b :=
  ZFProvable.mp h2 (ZFProvable.mp h1 (zfImpList_mp L a b))

private theorem zfImpList_push_in (a : Nat) (L : List Nat) (b : Nat) :
    ZFProvable (zfImp (zfImp a (zfImpList L b)) (zfImpList L (zfImp a b))) := by
  induction L with
  | nil => exact zfId (zfImp a b)
  | cons x L ih => exact zfComp (zfSwap a x (zfImpList L b)) (ZFProvable.mp ih (zfB x _ _))

theorem zfProvL_imp_intro {L : List Nat} {a b : Nat} (h : zfProvL (a :: L) b) :
    zfProvL L (zfImp a b) :=
  ZFProvable.mp h (zfImpList_push_in a L b)

theorem zfProvL_imp_elim {L : List Nat} {a b : Nat} (h : zfProvL L (zfImp a b)) :
    zfProvL (a :: L) b :=
  zfProvL_mp (zfProvL_tail h) (zfProvL_head a L)

theorem zfProvL_mono {L₁ L₂ : List Nat} {φ : Nat} (hsub : ∀ x, x ∈ L₁ → x ∈ L₂)
    (h : zfProvL L₁ φ) : zfProvL L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact zfProvL_of_proof h
  | cons a L₁ ih =>
    have h1 : zfProvL L₂ (zfImp a φ) :=
      ih (fun x hx => hsub x (List.Mem.tail _ hx)) (zfProvL_imp_intro h)
    exact zfProvL_mp h1 (zfProvL_mem (hsub a (List.Mem.head _)))

theorem zfProvL_gen_list (x : Nat) {L : List Nat} {φ : Nat} (h : zfProvL L φ) :
    zfProvL (L.map (zfAll x)) (zfAll x φ) := by
  induction L generalizing φ with
  | nil => exact ZFProvable.gen x h
  | cons a L ih =>
    have h1 := ih (zfProvL_imp_intro h)
    exact zfProvL_imp_elim (zfProvL_mp (zfProvL_of_proof (ZFProvable.b4 x a φ)) h1)

/-! ## 4. Quantifier & Equality Hilbert Combinators -/

/-- Quantifier monotonicity: `(φ → ψ) ⊢ (∀x φ → ∀x ψ)`. -/
theorem zfRM (x : Nat) {φ ψ : Nat} (h : ZFProvable (zfImp φ ψ)) :
    ZFProvable (zfImp (zfAll x φ) (zfAll x ψ)) :=
  ZFProvable.mp (ZFProvable.gen x h) (ZFProvable.b4 x φ ψ)

/-- `B6a` for atomic equality: `x ≠ z → z ≠ y → ⊢ (x = y) → ∀z (x = y)`. -/
theorem zfB6a_eq {x y z : Nat} (hxz : x ≠ z) (hzy : z ≠ y) :
    ZFProvable (zfImp (zfEq x y) (zfAll z (zfEq x y))) :=
  ZFProvable.mp (ZFProvable.b6a x y z hxz hzy) (zfAndEL _ _)

/-- `B6a` for atomic membership: `x ≠ z → z ≠ y → ⊢ (x ∈ y) → ∀z (x ∈ y)`. -/
theorem zfB6a_mem {x y z : Nat} (hxz : x ≠ z) (hzy : z ≠ y) :
    ZFProvable (zfImp (zfMem x y) (zfAll z (zfMem x y))) :=
  ZFProvable.mp (ZFProvable.b6a x y z hxz hzy) (zfAndER _ _)

/-- Contrapositive of `B6c`: `⊢ ¬φ → ∀x ¬∀x φ`. -/
theorem zfB6c_contra (x φ : Nat) :
    ZFProvable (zfImp (zfNot φ) (zfAll x (zfNot (zfAll x φ)))) :=
  zfComp (ZFProvable.mp (ZFProvable.b6c x φ) (zfContra1 (zfEx x (zfAll x φ)) φ))
    (zfDne (zfAll x (zfNot (zfAll x φ))))

/-- Vacuous quantification for negated formulas: `(φ → ∀x φ) ⊢ (¬φ → ∀x ¬φ)`. -/
theorem zfVacQuant_neg {x φ : Nat} (h : ZFProvable (zfImp φ (zfAll x φ))) :
    ZFProvable (zfImp (zfNot φ) (zfAll x (zfNot φ))) :=
  zfComp (zfB6c_contra x φ)
    (zfRM x (ZFProvable.mp h (zfContra1 φ (zfAll x φ))))

/-- Reflexivity of equality for EVERY variable `x : Nat`: `⊢ x = x`. -/
theorem zfEqRefl (x : Nat) : ZFProvable (zfEq x x) := by
  let z := x + 1
  have hxz : x ≠ z := by omega
  have hzx : z ≠ x := by omega
  have h1 : ZFProvable (zfImp (zfEq z x) (zfEq x x)) :=
    ZFProvable.mp (ZFProvable.b8a z x x) (zfContr (zfEq z x) (zfEq x x))
  have h2 : ZFProvable (zfImp (zfAll z (zfNot (zfEq x x))) (zfAll z (zfNot (zfEq z x)))) :=
    zfRM z (ZFProvable.mp h1 (zfContra1 (zfEq z x) (zfEq x x)))
  have h3 : ZFProvable (zfImp (zfNot (zfEq x x)) (zfAll z (zfNot (zfEq z x)))) :=
    zfComp (zfVacQuant_neg (zfB6a_eq hxz hzx)) h2
  have h4 : ZFProvable (zfImp (zfNot (zfAll z (zfNot (zfEq z x)))) (zfEq x x)) :=
    zfComp (ZFProvable.mp h3 (zfContra1 (zfNot (zfEq x x)) (zfAll z (zfNot (zfEq z x)))))
      (zfDne (zfEq x x))
  exact ZFProvable.mp (ZFProvable.b7 z x) h4

/-- Symmetry of equality: `⊢ (x = y) → (y = x)`. -/
theorem zfEqSymm (x y : Nat) : ZFProvable (zfImp (zfEq x y) (zfEq y x)) :=
  ZFProvable.mp (zfEqRefl x) (ZFProvable.mp
    (ZFProvable.b8a x y x) (zfSwap (zfEq x y) (zfEq x x) (zfEq y x)))

/-- Transitivity of equality: `⊢ (x = y) → (y = z) → (x = z)`. -/
theorem zfEqTrans (x y z : Nat) : ZFProvable (zfImp (zfEq x y) (zfImp (zfEq y z) (zfEq x z))) :=
  zfComp (zfEqSymm x y) (ZFProvable.b8a y x z)

end ConjectureMachines.Semantics.Zf173
