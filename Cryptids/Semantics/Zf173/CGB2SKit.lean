/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2SetOps

/-!
# Interface for `ZF → CGB2` (`Cryptids.Semantics.Zf173.CGB2SKit`)

* `Fam1` / `Fam2`: formula families (free variables `⊆ args ∪ [0, K)`, Leibniz-congruent
  at variables `≥ K`) used as schema parameters.
* `SOpsKit`: the `∈_S`-level set existence principles provable in `ND CGB2Ax` (proved in
  `CGB2SOps.lean`).
* Aczel bisimulation predicates `foPairIn`, `foIsBisimV`, `foIsBisim`, `foBisim`, `foMemQ`
  (properties proved in `CGB2Bisim*.lean`).

Contains definitions and `Prop` statements only (no proofs or axioms).
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 1. Schema parameter families -/

/-- Unary formula family: free vars `⊆ {a} ∪ [0, K)`, Leibniz-congruent at variables `≥ K`. -/
structure Fam1 (θ : Nat → FOFormula) (K : Nat) : Prop where
  free : ∀ a v, K ≤ v → v ≠ a → (θ a).hasFree v = false
  congr : ∀ a₁ a₂, K ≤ a₁ → K ≤ a₂ → ND CGB2Ax [] (.imp (.eq a₁ a₂) (.iff (θ a₁) (θ a₂)))

/-- Binary formula family: free vars `⊆ {a, b} ∪ [0, K)`, Leibniz-congruent at variables `≥ K`. -/
structure Fam2 (θ : Nat → Nat → FOFormula) (K : Nat) : Prop where
  free : ∀ a b v, K ≤ v → v ≠ a → v ≠ b → (θ a b).hasFree v = false
  congr : ∀ a₁ a₂ b₁ b₂, K ≤ a₁ → K ≤ a₂ → K ≤ b₁ → K ≤ b₂ →
    ND CGB2Ax [] (.imp (.eq a₁ a₂) (.imp (.eq b₁ b₂) (.iff (θ a₁ b₁) (θ a₂ b₂))))

/-! ## 2. `∈_S`-level set existence principles -/

/-- The `∈_S` (`foMemS`) set-existence principles of `C_NEQ + G_B2` (all in `ND CGB2Ax`). -/
structure SOpsKit : Prop where
  /-- `S`-singleton `{x}_S`. -/
  sing : ∀ (Γ : List FOFormula) (s x z : Nat), s ≠ x → z ≠ s → z ≠ x →
    ND CGB2Ax Γ (.ex s (.all z (.iff (foMemS z s) (.eq z x))))
  /-- `S`-pair `{x, y}_S`. -/
  pair : ∀ (Γ : List FOFormula) (p x y z : Nat), p ≠ x → p ≠ y → z ≠ p → z ≠ x → z ≠ y →
    ND CGB2Ax Γ (.ex p (.all z (.iff (foMemS z p) (.or (.eq z x) (.eq z y)))))
  /-- Wrap: `M`-members of `X` as `S`-members of `W`. -/
  wrap : ∀ (Γ : List FOFormula) (W X z : Nat), W ≠ X → z ≠ W → z ≠ X →
    ND CGB2Ax Γ (.ex W (.all z (.iff (foMemS z W) (.mem z X))))
  /-- `M`-union superset. -/
  unionSup : ∀ (Γ : List FOFormula) (U X y z : Nat), U ≠ X → y ≠ U → y ≠ X → z ≠ U → z ≠ X → z ≠ y →
    ND CGB2Ax Γ (.ex U (.all y (.all z (.imp (.mem y X) (.imp (.mem z y) (.mem z U))))))
  /-- `S`-union. -/
  union : ∀ (Γ : List FOFormula) (U X y z : Nat), U ≠ X → y ≠ U → y ≠ X → z ≠ U → z ≠ X → z ≠ y →
    ND CGB2Ax Γ (.ex U (.all z (.iff (foMemS z U) (.ex y (.and (foMemS y X) (foMemS z y))))))
  /-- `S`-separation, with the output's `M`-members bounded by `A ∪ {A}`. -/
  sep : ∀ (Γ : List FOFormula) (ψ : Nat → FOFormula) (K B A z u : Nat), Fam1 ψ K →
    K ≤ B → K ≤ z → K ≤ u → B ≠ z → B ≠ u → z ≠ u → A ≠ B → A ≠ z → A ≠ u →
    ND CGB2Ax Γ (.ex B (.and (.all u (.imp (.mem u B) (.or (.mem u A) (.eq u A))))
      (.all z (.iff (foMemS z B) (.and (foMemS z A) (ψ z))))))
  /-- `S`-collection (strong form: the image is exactly covered). -/
  coll : ∀ (Γ : List FOFormula) (θ : Nat → Nat → FOFormula) (K B A u y : Nat), Fam2 θ K →
    K ≤ B → K ≤ u → K ≤ y → B ≠ u → B ≠ y → u ≠ y → A ≠ B → A ≠ u → A ≠ y →
    ND CGB2Ax Γ (.imp (.all u (.imp (foMemS u A) (.ex y (θ u y))))
      (.ex B (.and (.all u (.imp (foMemS u A) (.ex y (.and (foMemS y B) (θ u y)))))
        (.all y (.imp (foMemS y B) (.ex u (.and (foMemS u A) (θ u y))))))))
  /-- `M`-set containing `x` and closed under `∈_S`-members of its `M`-members. -/
  tc : ∀ (Γ : List FOFormula) (T x y z : Nat), T ≠ x → y ≠ T → y ≠ x → z ≠ T → z ≠ x → z ≠ y →
    ND CGB2Ax Γ (.ex T (.and (.mem x T)
      (.all y (.all z (.imp (.mem y T) (.imp (foMemS z y) (.mem z T)))))))
  /-- `S`-infinity: contains `x` and is closed under `S`-singletons. -/
  inf : ∀ (Γ : List FOFormula) (I x u s z : Nat), I ≠ x → u ≠ I → u ≠ x → s ≠ I → s ≠ x → s ≠ u →
    z ≠ I → z ≠ x → z ≠ u → z ≠ s →
    ND CGB2Ax Γ (.ex I (.and (foMemS x I) (.all u (.imp (foMemS u I)
      (.ex s (.and (foMemS s I) (.all z (.iff (foMemS z s) (.eq z u)))))))))

/-! ## 3. Aczel bisimulation predicates -/

/-- `(a, b) ∈_S r` via Kuratowski pairs: `∃ q, foKPairM q a b ∧ q ∈_S r`. -/
def foPairIn (r a b : Nat) : FOFormula :=
  let q := max r (max a b) + 1
  .ex q (.and (foKPairM q a b) (foMemS q r))

/-- `r` is a bisimulation, with explicit binder names `a b u v`. -/
def foIsBisimV (r a b u v : Nat) : FOFormula :=
  .all a (.all b (.imp (foPairIn r a b)
    (.and (.all u (.imp (foMemS u a) (.ex v (.and (foMemS v b) (foPairIn r u v)))))
          (.all v (.imp (foMemS v b) (.ex u (.and (foMemS u a) (foPairIn r u v))))))))

/-- `r` is a bisimulation (canonical binders). -/
def foIsBisim (r : Nat) : FOFormula := foIsBisimV r (r + 1) (r + 2) (r + 3) (r + 4)

/-- `x ≈ y`: some bisimulation relates `x` and `y`. -/
def foBisim (x y : Nat) : FOFormula :=
  let r := max x y + 1
  .ex r (.and (foIsBisim r) (foPairIn r x y))

/-- Quotient membership `x ∈_Q y := ∃ u, u ∈_S y ∧ x ≈ u`. -/
def foMemQ (x y : Nat) : FOFormula :=
  let u := max x y + 1
  .ex u (.and (foMemS u y) (foBisim x u))

/-! ## 4. Bisimulation facts (proved in `CGB2Bisim.lean` from `SOpsKit`) -/

/-- The properties of `foBisim` / `foMemQ` needed to validate ZF (all in `ND CGB2Ax`). -/
structure BisimKit : Prop where
  hasFree_bisim : ∀ v x y, (foBisim x y).hasFree v = (natEq v x || natEq v y)
  hasFree_memQ : ∀ v x y, (foMemQ x y).hasFree v = (natEq v x || natEq v y)
  /-- Leibniz congruence. -/
  bisim_congr : ∀ (Γ : List FOFormula) (x₁ x₂ y₁ y₂ : Nat),
    ND CGB2Ax Γ (.eq x₁ x₂) → ND CGB2Ax Γ (.eq y₁ y₂) →
    ND CGB2Ax Γ (.iff (foBisim x₁ y₁) (foBisim x₂ y₂))
  memQ_congr : ∀ (Γ : List FOFormula) (x₁ x₂ y₁ y₂ : Nat),
    ND CGB2Ax Γ (.eq x₁ x₂) → ND CGB2Ax Γ (.eq y₁ y₂) →
    ND CGB2Ax Γ (.iff (foMemQ x₁ y₁) (foMemQ x₂ y₂))
  memQ_intro : ∀ (Γ : List FOFormula) (x y u : Nat),
    ND CGB2Ax Γ (foMemS u y) → ND CGB2Ax Γ (foBisim x u) → ND CGB2Ax Γ (foMemQ x y)
  memQ_elim : ∀ (Γ : List FOFormula) (x y u : Nat) (θ : FOFormula),
    (∀ χ ∈ Γ, χ.hasFree u = false) → θ.hasFree u = false → u ≠ x → u ≠ y →
    ND CGB2Ax Γ (foMemQ x y) → ND CGB2Ax ((.and (foMemS u y) (foBisim x u)) :: Γ) θ → ND CGB2Ax Γ θ
  refl : ∀ (Γ : List FOFormula) (x : Nat), ND CGB2Ax Γ (foBisim x x)
  symm : ∀ (Γ : List FOFormula) (x y : Nat), ND CGB2Ax Γ (foBisim x y) → ND CGB2Ax Γ (foBisim y x)
  trans : ∀ (Γ : List FOFormula) (x y z : Nat),
    ND CGB2Ax Γ (foBisim x y) → ND CGB2Ax Γ (foBisim y z) → ND CGB2Ax Γ (foBisim x z)
  /-- Forth: `x ≈ y`, `u ∈_S x` give `v ∈_S y` with `u ≈ v`. -/
  fwd : ∀ (Γ : List FOFormula) (x y u v : Nat), v ≠ x → v ≠ y → v ≠ u →
    ND CGB2Ax Γ (foBisim x y) → ND CGB2Ax Γ (foMemS u x) →
    ND CGB2Ax Γ (.ex v (.and (foMemS v y) (foBisim u v)))
  /-- Back: `x ≈ y`, `v ∈_S y` give `u ∈_S x` with `u ≈ v`. -/
  bwd : ∀ (Γ : List FOFormula) (x y u v : Nat), u ≠ x → u ≠ y → u ≠ v →
    ND CGB2Ax Γ (foBisim x y) → ND CGB2Ax Γ (foMemS v y) →
    ND CGB2Ax Γ (.ex u (.and (foMemS u x) (foBisim u v)))
  /-- Unfolding: forth-and-back on members implies `x ≈ y`. -/
  unfold : ∀ (Γ : List FOFormula) (x y u v : Nat), x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
    ND CGB2Ax Γ (.all u (.imp (foMemS u x) (.ex v (.and (foMemS v y) (foBisim u v))))) →
    ND CGB2Ax Γ (.all v (.imp (foMemS v y) (.ex u (.and (foMemS u x) (foBisim u v))))) →
    ND CGB2Ax Γ (foBisim x y)

end ConjectureMachines.Zf173.Logic
