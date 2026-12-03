/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Cryptids.Zf173.Core.MachineDef
public import Cryptids.Zf173.Core.Bootloader
public import Cryptids.Zf173.Core.VMCorrectness
public import Cryptids.Zf173.Core.ArithInterface

/-!
# Nonstandard-Model Arithmetic Bootloader and Contextual DAG VM Simulation (`ArithVM`)

Lifts the concrete bootloader (`Bootloader.lean`) and parametric `LeftShiftArithHW` simulation
(`ZfThirdParty` / `VMCorrectness.lean`) into any model `A ⊨ PA` (including nonstandard models and
`ω^M` inside
any `M ⊨ ZF`):

1. **`ArithReach` Algebra**: Existential `β`-coded reachability `ArithReach A M z₀ z₁`,
   proved definable (`Definable2 A (ArithReach A M)`), reflexive, step-closed, and transitive.
2. **Bootloader Lift (`recordMachine_boot_arithA`)**: Reuses the standard kernel-verified
   `recordMachine_boot` directly in any `A ⊨ PA` with zero additional `decide` proofs.
3. **Symbolic Contextual DAG VM Window & Register-File Lift (`arith_haltsFrom_of_rmHalts`)**:
   - Standard `ℕ`-induction lifts `twRun` / `twRun1` / `twRunHalt` across `recordSites_valid`
     (`2,626/2,626` sites) symbolically over arbitrary `pow2A A` tails.
   - Only the single-block `1^m` scans (`scanRight`, `scanLeft`, `bubbleZeroRight`) and RM-history
     lifting use internal `pa_induction` over `A`.
   - Proves `recordMachine_sigma1Halts_of_rmHalts :
       ArithRMHalts A recordLogicalProg recordCanonicalStateA → A ⊨ sigma1Halts recordMachine`.
-/

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open FirstOrder FirstOrder.Language
open ZfcIndependentTm
open ZfcIndependentTm.Bootloader
open ZfcIndependentTm.VMCorrectness

/-! ## 1. `PA` Arithmetic Lemmas and `ArithReach` Algebra -/

section ReachAlgebra

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in private theorem ofNat_zero_eq : ofNatA A 0 = zeroA A := rfl
omit hPA in private theorem ofNat_one_eq : ofNatA A 1 = succA A (zeroA A) := rfl
omit hPA in private theorem ofNat_two_eq : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl

theorem pa_two_ne_zero : ofNatA A 2 ≠ zeroA A :=
  pa_succ_ne_zero hPA _

theorem pa_one_mul (x : A) : mulA A (ofNatA A 1) x = x := by
  rw [ofNat_one_eq, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]

theorem pa_mul_one (x : A) : mulA A x (ofNatA A 1) = x := by
  rw [pa_mul_comm hPA, pa_one_mul hPA]

theorem pa_two_mul (x : A) : mulA A (ofNatA A 2) x = addA A x x := by
  rw [ofNat_two_eq, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]

theorem pa_pow2_add (x y : A) :
    pow2A A (addA A x y) = mulA A (pow2A A x) (pow2A A y) := by
  have hdef : Definable1 A (fun m => pow2A A (addA A x m) = mulA A (pow2A A x) (pow2A A m)) :=
    Definable1.eq_funs
      ((pa_definableFun1_pow2 hPA).comp (DefinableFun1.add_left x))
      (DefinableFun1.app2 DefinableFun2.mul
        (DefinableFun1.const (pow2A A x)) (pa_definableFun1_pow2 hPA))
  refine pa_induction hPA hdef ?_ ?_ y
  · rw [pa_add_zero hPA, pa_pow2_zero hPA, pa_mul_one hPA]
  · intro m ihm
    calc pow2A A (addA A x (succA A m))
        = mulA A (ofNatA A 2) (mulA A (pow2A A x) (pow2A A m)) := by
          rw [pa_add_succ hPA, pa_pow2_succ hPA, ihm]
      _ = mulA A (mulA A (ofNatA A 2) (pow2A A x)) (pow2A A m) := by
          rw [← pa_mul_assoc hPA]
      _ = mulA A (mulA A (pow2A A x) (ofNatA A 2)) (pow2A A m) := by
          rw [pa_mul_comm hPA (ofNatA A 2) (pow2A A x)]
      _ = mulA A (pow2A A x) (pow2A A (succA A m)) := by
          rw [pa_mul_assoc hPA, pa_pow2_succ hPA]

theorem pa_pow2_ofNat (k : ℕ) : pow2A A (ofNatA A k) = ofNatA A (2 ^ k) := by
  induction k with
  | zero => simp [ofNat_zero_eq, pa_pow2_zero hPA]
  | succ k ih =>
    change pow2A A (succA A (ofNatA A k)) = ofNatA A (2 ^ (k + 1))
    rw [pa_pow2_succ hPA, ih, pa_ofNat_mul hPA, pow_succ']

theorem pa_sub_one_add {p : A} (hp : ltA A (zeroA A) p) :
    addA A (subA A p (ofNatA A 1)) (ofNatA A 1) = p := by
  rcases hp with ⟨w, hw⟩
  rw [pa_zero_add hPA] at hw
  have hw1 : addA A (ofNatA A 1) w = p := by
    rw [ofNat_one_eq, pa_succ_add hPA, pa_zero_add hPA, hw]
  rw [pa_sub_eq_of_add_eq hPA hw1, pa_add_comm hPA, hw1]

theorem pa_sub_one_add' {p : A} (hp : ltA A (zeroA A) p) :
    addA A (ofNatA A 1) (subA A p (ofNatA A 1)) = p := by
  rw [pa_add_comm hPA, pa_sub_one_add hPA hp]

theorem pa_ofNat_div (m n : ℕ) :
    divA A (ofNatA A m) (ofNatA A n) = ofNatA A (m / n) := by
  by_cases hn : n = 0
  · subst hn; simp [ofNat_zero_eq, pa_div_zero hPA]
  · have hne : ofNatA A n ≠ zeroA A := fun h =>
      hn (pa_ofNat_inj hPA (h.trans (ofNat_zero_eq (A := A)).symm))
    have hdm : ofNatA A m = addA A (mulA A (ofNatA A n) (ofNatA A (m / n))) (ofNatA A (m % n)) := by
      rw [pa_ofNat_mul hPA, pa_ofNat_add hPA, Nat.div_add_mod]
    have hlt : ltA A (ofNatA A (m % n)) (ofNatA A n) :=
      (pa_ofNat_lt_iff hPA).mpr (Nat.mod_lt m (Nat.pos_of_ne_zero hn))
    exact (pa_div_eq_of_eq_mul_add hPA hne hdm hlt).1

theorem pa_ofNat_mod (m n : ℕ) :
    modA A (ofNatA A m) (ofNatA A n) = ofNatA A (m % n) := by
  by_cases hn : n = 0
  · subst hn; simp [ofNat_zero_eq, pa_mod_zero hPA]
  · have hne : ofNatA A n ≠ zeroA A := fun h =>
      hn (pa_ofNat_inj hPA (h.trans (ofNat_zero_eq (A := A)).symm))
    have hdm : ofNatA A m = addA A (mulA A (ofNatA A n) (ofNatA A (m / n))) (ofNatA A (m % n)) := by
      rw [pa_ofNat_mul hPA, pa_ofNat_add hPA, Nat.div_add_mod]
    have hlt : ltA A (ofNatA A (m % n)) (ofNatA A n) :=
      (pa_ofNat_lt_iff hPA).mpr (Nat.mod_lt m (Nat.pos_of_ne_zero hn))
    exact (pa_div_eq_of_eq_mul_add hPA hne hdm hlt).2

theorem pa_div_two_mul_add (b : Bool) (x : A) :
    divA A (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x)) (ofNatA A 2) = x := by
  have heq : addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x) =
      addA A (mulA A (ofNatA A 2) x) (ofNatA A (if b then 1 else 0)) :=
    pa_add_comm hPA _ _
  have hlt : ltA A (ofNatA A (if b then 1 else 0)) (ofNatA A 2) :=
    (pa_ofNat_lt_iff hPA).mpr (by cases b <;> decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).1

theorem pa_mod_two_mul_add (b : Bool) (x : A) :
    modA A (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x)) (ofNatA A 2) =
      ofNatA A (if b then 1 else 0) := by
  have heq : addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) x) =
      addA A (mulA A (ofNatA A 2) x) (ofNatA A (if b then 1 else 0)) :=
    pa_add_comm hPA _ _
  have hlt : ltA A (ofNatA A (if b then 1 else 0)) (ofNatA A 2) :=
    (pa_ofNat_lt_iff hPA).mpr (by cases b <;> decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).2

theorem pa_ofNat_tri (n : ℕ) : triA A (ofNatA A n) = ofNatA A (triA ℕ n) := by
  have h2t : mulA A (ofNatA A 2) (triA A (ofNatA A n)) =
      mulA A (ofNatA A 2) (ofNatA A (triA ℕ n)) := by
    rw [pa_mul_two_tri hPA, ← pa_ofNat_succ, pa_ofNat_mul hPA, pa_ofNat_mul hPA]
    have hnat : 2 * triA ℕ n = n * (n + 1) := by
      have h := pa_mul_two_tri nat_models_PA n
      simpa [mulA_nat, succA_nat, ofNatA_nat] using h
    rw [← hnat]
  have hd1 := pa_div_mul_cancel_left hPA (q := triA A (ofNatA A n)) (pa_two_ne_zero hPA)
  have hd2 := pa_div_mul_cancel_left hPA (q := ofNatA A (triA ℕ n)) (pa_two_ne_zero hPA)
  rw [← hd1, h2t, hd2]

theorem pa_ofNat_cPair (x y : ℕ) :
    cPairA A (ofNatA A x) (ofNatA A y) = ofNatA A (cPairA ℕ x y) := by
  unfold cPairA
  rw [pa_ofNat_add hPA, pa_ofNat_tri hPA, pa_ofNat_add hPA]
  simp [addA_nat]

theorem pa_ofNat_cFst (z : ℕ) :
    cFstA A (ofNatA A z) = ofNatA A (cFstA ℕ z) := by
  have hnat : z = cPairA ℕ (cFstA ℕ z) (cSndA ℕ z) := (pa_cPair_cUnpair nat_models_PA z).symm
  conv_lhs => rw [hnat, ← pa_ofNat_cPair hPA]
  simp only [cFstA, pa_cUnpair_cPair hPA]

theorem pa_ofNat_cSnd (z : ℕ) :
    cSndA A (ofNatA A z) = ofNatA A (cSndA ℕ z) := by
  have hnat : z = cPairA ℕ (cFstA ℕ z) (cSndA ℕ z) := (pa_cPair_cUnpair nat_models_PA z).symm
  conv_lhs => rw [hnat, ← pa_ofNat_cPair hPA]
  simp only [cSndA, pa_cUnpair_cPair hPA]

omit hPA in
/-- Existential `β`-coded finite-history reachability in `A` from `z₀` to `z₁`. -/
def ArithReach {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ z₁ : A) : Prop :=
  ∃ k a b : A, ArithReachesA A M k a b z₀ z₁

/-- First-order `L_arith`-definability of `ArithReach A M`. -/
theorem pa_definable2_arithReach {N : ℕ} (M : TM N) :
    Definable2 A (ArithReach A M) := by
  -- Variables 0, 1 = z₀, z₁; quantified 2 = k, 3 = a, 4 = b
  let z₀ : L_arith.Term (Empty ⊕ Fin 5) := bvarA 0
  let z₁ : L_arith.Term (Empty ⊕ Fin 5) := bvarA 1
  let k : L_arith.Term (Empty ⊕ Fin 5) := bvarA 2
  let a : L_arith.Term (Empty ⊕ Fin 5) := bvarA 3
  let b : L_arith.Term (Empty ⊕ Fin 5) := bvarA 4
  let fInit : L_arith.BoundedFormula Empty 5 := fBeta a b tZero z₀
  let fEnd : L_arith.BoundedFormula Empty 5 := fBeta a b k z₁
  let fSteps : L_arith.BoundedFormula Empty 5 :=
    BoundedFormula.all
      (let i : L_arith.Term (Empty ⊕ Fin 6) := bvarA 5
       fLt i (liftT (Nat.le_succ 5) k) ⟹
         BoundedFormula.ex (BoundedFormula.ex
           (let u1 : L_arith.Term (Empty ⊕ Fin 8) := bvarA 6
            let u2 : L_arith.Term (Empty ⊕ Fin 8) := bvarA 7
            fBeta (liftT (by omega) a) (liftT (by omega) b) (liftT (by omega) i) u1 ⊓
            fBeta (liftT (by omega) a) (liftT (by omega) b) (tSucc (liftT (by omega) i)) u2 ⊓
            fStep M u1 u2)))
  refine ⟨0, Fin.elim0,
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (fInit ⊓ fSteps ⊓ fEnd))),
    fun x y => ?_⟩
  dsimp only [fInit, fEnd, fSteps]
  simp only [ArithReach, ArithReachesA, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_fLt,
    realize_fBeta hPA, realize_fStep hPA]
  constructor
  · rintro ⟨kv, av, bv, h0, hs, he⟩
    refine ⟨kv, av, bv, ⟨?_, ?_⟩, ?_⟩
    · simpa [z₀, a, b, bvarA, Term.realize_var, realize_tZero, Sum.elim_inr, Fin.snoc] using h0
    · intro i hi
      refine ⟨betaA A av bv i, betaA A av bv (succA A i), ⟨?_, ?_⟩, ?_⟩
      · simp [a, b, bvarA, liftT, Term.realize_var, Fin.snoc]
      · simp [a, b, bvarA, liftT, Term.realize_var, realize_tSucc, Fin.snoc]
      · simpa [bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using
          hs i
            (by simpa [k, bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using hi)
    · simpa [z₁, k, a, b, bvarA, Term.realize_var, Sum.elim_inr, Fin.snoc] using he
  · rintro ⟨kv, av, bv, ⟨h0, hs⟩, he⟩
    refine ⟨kv, av, bv, ?_, ?_, ?_⟩
    · simpa [z₀, a, b, bvarA, Term.realize_var, realize_tZero, Sum.elim_inr, Fin.snoc] using h0
    · intro i hi
      rcases hs i
        (by simpa [k, bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using hi) with
        ⟨u1, u2, ⟨hb1, hb2⟩, hst⟩
      have hb1' : betaA A av bv i = u1 := by
        simpa [a, b, bvarA, liftT, Term.realize_relabel, Term.realize_var, Fin.snoc] using hb1
      have hb2' : betaA A av bv (succA A i) = u2 := by
        simpa [a, b, bvarA, liftT, Term.realize_relabel, Term.realize_var, realize_tSucc,
          Fin.snoc] using hb2
      rw [hb1', hb2']
      simpa [bvarA, liftT, Term.realize_var, Fin.snoc] using hst
    · simpa [z₁, k, a, b, bvarA, Term.realize_var, Sum.elim_inr, Fin.snoc] using he

theorem arithReach_refl {N : ℕ} (M : TM N) (z : A) : ArithReach A M z z := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) z with ⟨a, b, _, h0⟩
  refine ⟨zeroA A, a, b, h0, fun i hi => absurd hi (pa_not_lt_zero hPA i), h0⟩

theorem arithReach_step {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReach A M z₀ z₁) (hs : ArithStepA A M z₁ z₂) :
    ArithReach A M z₀ z₂ := by
  rcases h1 with ⟨k, a, b, h0, hsteps, hk⟩
  rcases pa_beta_extend hPA a b (succA A k) z₂ with ⟨a', b', hagree, hsk⟩
  have h0_lt : ltA A (zeroA A) (succA A k) :=
    (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA k)
  refine ⟨succA A k, a', b', (hagree (zeroA A) h0_lt).trans h0, fun i hi => ?_, hsk⟩
  have hle : leA A i k := (pa_lt_succ_iff_le hPA).mp hi
  rcases (show ltA A i k ∨ i = k by
      rcases pa_lt_trichotomy hPA i k with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · have hgle := (pa_lt_iff_le_and_ne hPA).mp hgt
        exact absurd (pa_le_antisymm hPA hle hgle.1).symm hgle.2) with hlt | heq
  · have hsi_lt : ltA A (succA A i) (succA A k) :=
      (pa_lt_succ_iff_le hPA).mpr (by
        rcases hlt with ⟨w, hw⟩
        exact ⟨w, by rw [pa_succ_add hPA, ← pa_add_succ hPA, hw]⟩)
    rw [hagree i hi, hagree (succA A i) hsi_lt]
    exact hsteps i hlt
  · rcases heq with rfl
    rw [hagree i hi, hsk, hk]
    exact hs

theorem arithReach_single {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hs : ArithStepA A M z₀ z₁) : ArithReach A M z₀ z₁ :=
  arithReach_step hPA (arithReach_refl hPA M z₀) hs

theorem arithReach_trans {N : ℕ} {M : TM N} {z₀ z₁ z₂ : A}
    (h1 : ArithReach A M z₀ z₁) (h2 : ArithReach A M z₁ z₂) :
    ArithReach A M z₀ z₂ := by
  rcases h2 with ⟨k₂, a₂, b₂, h2_0, h2_steps, h2_k⟩
  have hdef : Definable1 A (fun m =>
      leA A m k₂ → ArithReach A M z₀ (betaA A a₂ b₂ m)) := by
    have hbeta_eq : (fun m => betaA A a₂ b₂ m) =
        fun m => modA A a₂ (addA A (ofNatA A 1) (mulA A (succA A m) b₂)) := by
      funext m
      simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    have hbeta : DefinableFun1 A (fun m => betaA A a₂ b₂ m) := by
      rw [hbeta_eq]
      exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a₂)
        (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
          (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b₂)))
    exact (Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const k₂)).imp
      (Definable1.comp2 (pa_definable2_arithReach hPA M) (DefinableFun1.const z₀) hbeta)
  have hall : ∀ m : A, leA A m k₂ → ArithReach A M z₀ (betaA A a₂ b₂ m) := by
    refine pa_induction hPA hdef ?_ ?_
    · intro _; rwa [h2_0]
    · intro m ihm hsm
      have hm_lt : ltA A m k₂ := by
        rcases hsm with ⟨d, hd⟩
        exact ⟨d, by rw [← hd, pa_succ_add hPA, ← pa_add_succ hPA]⟩
      have hm_le : leA A m k₂ := (pa_lt_iff_le_and_ne hPA).mp hm_lt |>.1
      exact arithReach_step hPA (ihm hm_le) (h2_steps m hm_lt)
  rw [← h2_k]
  exact hall k₂ (pa_le_refl hPA k₂)

omit hPA in
/-- Internal halting from configuration `z₀` in `A`: reaches some `zₖ` with state code `0`. -/
def ArithHaltsFrom {N : ℕ} (A : Type) [L_arith.Structure A] (M : TM N) (z₀ : A) : Prop :=
  ∃ zₖ : A, ArithReach A M z₀ zₖ ∧ cFstA A zₖ = zeroA A

theorem arithHaltsFrom_of_reach {N : ℕ} {M : TM N} {z₀ z₁ : A}
    (hr : ArithReach A M z₀ z₁) (hh : ArithHaltsFrom A M z₁) :
    ArithHaltsFrom A M z₀ := by
  rcases hh with ⟨zₖ, h1, hq⟩
  exact ⟨zₖ, arithReach_trans hPA hr h1, hq⟩

theorem arithHaltsFrom_of_halted {N : ℕ} {M : TM N} {z : A}
    (hq : cFstA A z = zeroA A) : ArithHaltsFrom A M z :=
  ⟨z, arithReach_refl hPA M z, hq⟩

end ReachAlgebra

/-! ## 2. Bootloader Lift (`recordMachine_boot_arithA`) -/

section BitHelpers

theorem bitsToNat_trimFalse (xs : List Bool) : bitsToNat (trimFalse xs) = bitsToNat xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold trimFalse
    split
    · next h =>
      have hbs : bitsToNat bs = 0 := by rw [← ih, h]; rfl
      cases b <;> simp [bitsToNat_cons, hbs]
    · next rest h =>
      simp [bitsToNat_cons, ← ih]

theorem bitsToNat_append (xs ys : List Bool) :
    bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat_cons, List.length_cons, pow_succ, ih,
      Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    rw [Nat.mul_left_comm 2 (2 ^ bs.length) (bitsToNat ys)]

theorem bitsToNat_replicate_true (m : ℕ) :
    bitsToNat (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, bitsToNat_cons, ih, pow_succ]
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    simp only [ite_true]
    omega

end BitHelpers

namespace ArithBoot

theorem zConfigToNat_trim {N : ℕ} (zc : ZConfig N) :
    zConfigToNat zc.trim = zConfigToNat zc := by
  dsimp only [zConfigToNat, ZConfig.trim, Zipper.trim]
  rw [bitsToNat_trimFalse, bitsToNat_trimFalse]

theorem zConfigToNat_of_toConfig_eq {N : ℕ} {z₁ z₂ : ZConfig N}
    (h : z₁.toConfig = z₂.toConfig) : zConfigToNat z₁ = zConfigToNat z₂ := by
  rw [← zConfigToNat_trim z₁, ← zConfigToNat_trim z₂, (ZConfig.toConfig_eq_iff z₁ z₂).mp h]

section BootInModel

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem arithStepA_ofNat {N : ℕ} (M : TM N) {n₁ n₂ : ℕ}
    (hs : ArithStepA ℕ M n₁ n₂) :
    ArithStepA A M (ofNatA A n₁) (ofNatA A n₂) := by
  unfold ArithStepA at hs ⊢
  simp only [pa_ofNat_cFst hPA, pa_ofNat_cSnd hPA]
  rcases hs with ⟨hq0, hn⟩ | ⟨qi, b, hqi, hb, htr⟩
  · left
    refine ⟨?_, by rw [hn]⟩
    simpa [zeroA_nat, ofNat_zero_eq] using congrArg (ofNatA A) hq0
  · right
    refine ⟨qi, b, ?_, ?_, ?_⟩
    · simpa [ofNatA_nat] using congrArg (ofNatA A) hqi
    · simpa [ofNatA_nat] using congrArg (ofNatA A) hb
    · cases hd : (M.trans qi b).dir <;>
        · simp only [hd] at htr ⊢
          rw [htr]
          simp only [← pa_ofNat_cPair hPA, ← pa_ofNat_div hPA, ← pa_ofNat_mod hPA,
            ← pa_ofNat_mul hPA, ← pa_ofNat_add hPA, ← pa_ofNat_cFst hPA, ← pa_ofNat_cSnd hPA,
            divA_nat, modA_nat, mulA_nat, addA_nat, ofNatA_nat]

theorem zstep_arithStepA {N : ℕ} (M : TM N) (zc : ZConfig N) :
    ArithStepA A M (ofNatA A (zConfigToNat zc)) (ofNatA A (zConfigToNat (M.zstep zc))) :=
  arithStepA_ofNat hPA M (arithStepA_nat_zstep M zc)

theorem zsteps_arithReachA {N : ℕ} (M : TM N) (k : ℕ) (zc : ZConfig N) :
    ArithReach A M (ofNatA A (zConfigToNat zc)) (ofNatA A (zConfigToNat (M.zsteps k zc))) := by
  induction k generalizing zc with
  | zero => exact arithReach_refl hPA M _
  | succ k ih =>
    rw [TM.zsteps_succ]
    exact arithReach_trans hPA (arithReach_single hPA (zstep_arithStepA hPA M zc)) (ih (M.zstep zc))

theorem reaches_arithReachA {N : ℕ} {M : TM N} {z₁ z₂ : ZConfig N}
    (h : M.Reaches z₁.toConfig z₂.toConfig) :
    ArithReach A M (ofNatA A (zConfigToNat z₁)) (ofNatA A (zConfigToNat z₂)) := by
  rcases h with ⟨k, hk⟩
  rw [← TM.zsteps_toConfig] at hk
  rw [← zConfigToNat_of_toConfig_eq hk]
  exact zsteps_arithReachA hPA M k z₁

/-- **Concrete `Bootloader` Lift**: in ANY model `A ⊨ PA`, `recordMachine` reaches the coded
booted configuration `recordBootedZConfig` from `initZConfigA A`. -/
theorem recordMachine_boot_arithA :
    ArithReach A recordMachine (initZConfigA A) (ofNatA A (zConfigToNat recordBootedZConfig)) := by
  have hinit : initZConfigA A = ofNatA A (zConfigToNat (ZConfig.init (N := recordNumStates))) := by
    rw [zConfigToNat_init]
    simp only [initZConfigA, ← pa_ofNat_cPair hPA]
    rfl
  rw [hinit]
  exact reaches_arithReachA hPA (by rw [ZConfig.init_toConfig]; exact recordMachine_boot)

end BootInModel

end ArithBoot

/-! ## 3. Symbolic Contextual DAG VM Window & Register-File Lift in `A ⊨ PA` -/

section ArithTreeDAG

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- Encode a concrete list of booleans `xs` concatenated with an arbitrary tail `tail : A`. -/
noncomputable def listCodeA (A : Type) [L_arith.Structure A] (xs : List Bool) (tail : A) : A :=
  addA A (ofNatA A (bitsToNat xs)) (mulA A (pow2A A (ofNatA A xs.length)) tail)

theorem listCodeA_nil (tail : A) : listCodeA A [] tail = tail := by
  simp [listCodeA, ofNat_zero_eq, pa_pow2_zero hPA, pa_one_mul hPA, pa_zero_add hPA]

theorem listCodeA_cons (b : Bool) (bs : List Bool) (tail : A) :
    listCodeA A (b :: bs) tail =
      addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) (listCodeA A bs tail)) := by
  unfold listCodeA
  simp only [bitsToNat_cons, List.length_cons]
  have hp : pow2A A (ofNatA A (bs.length + 1)) =
    mulA A (ofNatA A 2) (pow2A A (ofNatA A bs.length)) := by
    change pow2A A (succA A (ofNatA A bs.length)) = _
    exact pa_pow2_succ hPA (ofNatA A bs.length)
  rw [← pa_ofNat_add hPA, ← pa_ofNat_mul hPA, hp, pa_mul_add hPA, pa_mul_assoc hPA,
    pa_add_assoc hPA]

theorem listCodeA_append (xs ys : List Bool) (tail : A) :
    listCodeA A (xs ++ ys) tail = listCodeA A xs (listCodeA A ys tail) := by
  induction xs generalizing ys tail with
  | nil => simp [listCodeA_nil hPA]
  | cons b bs ih => simp [listCodeA_cons hPA, ih]

theorem listCodeA_ofNat (xs : List Bool) (n : ℕ) :
    listCodeA A xs (ofNatA A n) = ofNatA A (bitsToNat xs + 2 ^ xs.length * n) := by
  unfold listCodeA
  rw [pa_pow2_ofNat hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

omit hPA in
/-- Configuration code at `(q, L, c, R)` where `wl`, `c :: rs` sit inside the window with
arbitrary exterior tails `Lext`, `Rext : A`. -/
noncomputable def winCfgA {N : ℕ} (A : Type) [L_arith.Structure A] (q : Fin N)
    (wl : List Bool) (c : Bool) (rs : List Bool) (Lext Rext : A) : A :=
  cPairA A (ofNatA A (q.val + 1))
    (cPairA A (listCodeA A wl Lext)
      (cPairA A (ofNatA A (if c then 1 else 0)) (listCodeA A rs Rext)))

omit hPA in
/-- Configuration code parameterized by full left and right tape numbers `(L, rTotal)` in `A`. -/
noncomputable def cfgRC {N : ℕ} (A : Type) [L_arith.Structure A] (q : Fin N) (L rTotal : A) : A :=
  cPairA A (ofNatA A (q.val + 1))
    (cPairA A L
      (cPairA A (modA A rTotal (ofNatA A 2)) (divA A rTotal (ofNatA A 2))))

theorem winCfgA_eq_cfgRC {N : ℕ} (q : Fin N) (wl : List Bool) (c : Bool) (rs : List Bool)
    (Lext Rext : A) :
    winCfgA A q wl c rs Lext Rext =
      cfgRC A q (listCodeA A wl Lext) (listCodeA A (c :: rs) Rext) := by
  unfold winCfgA cfgRC
  rw [listCodeA_cons hPA, pa_mod_two_mul_add hPA, pa_div_two_mul_add hPA]

theorem twStep_arithSound_go {N : ℕ} (M : TM N) (Lext Rext : A)
    {q : Fin N} {wl : List Bool} {c : Bool} {rs : List Bool}
    {q' : Fin N} {wl' : List Bool} {c' : Bool} {rs' : List Bool}
    (hstep : twStep M q wl (c :: rs) = some (some q', wl', c' :: rs')) :
    ArithStepA A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  unfold twStep at hstep
  dsimp only at hstep
  unfold ArithStepA winCfgA
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
  right
  refine ⟨q, c, rfl, rfl, ?_⟩
  cases htr : M.trans q c with
  | mk w d nxt =>
    rw [htr] at hstep
    cases d with
    | R =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨hnxt, hwl', hwr'⟩
      subst hnxt; subst hwl'; subst hwr'
      simp only [stateToNat, listCodeA_cons hPA, pa_div_two_mul_add hPA, pa_mod_two_mul_add hPA]
    | L =>
      cases wl with
      | nil => simp at hstep
      | cons a ls =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨hnxt, hwl', hwr'⟩
        subst hnxt; subst hwl'; cases hwr'
        dsimp only
        simp only [stateToNat, listCodeA_cons hPA, pa_div_two_mul_add hPA, pa_mod_two_mul_add hPA]

theorem twStep_arithSound_halt {N : ℕ} (M : TM N) (Lext Rext : A)
    {q : Fin N} {wl : List Bool} {c : Bool} {rs wr' : List Bool} {wl' : List Bool}
    (hstep : twStep M q wl (c :: rs) = some (none, wl', wr')) :
    ∃ z', ArithStepA A M (winCfgA A q wl c rs Lext Rext) z' ∧ cFstA A z' = zeroA A := by
  unfold twStep at hstep
  dsimp only at hstep
  cases htr : M.trans q c with
  | mk w d nxt =>
    rw [htr] at hstep
    have hnxt : nxt = none := by
      cases d with
      | R => simp only [Option.some.injEq, Prod.mk.injEq] at hstep; exact hstep.1
      | L =>
        cases wl with
        | nil => simp at hstep
        | cons _ _ => simp only [Option.some.injEq, Prod.mk.injEq] at hstep; exact hstep.1
    subst hnxt
    cases d with
    | R =>
      refine ⟨cPairA A (zeroA A) (cPairA A (addA A (ofNatA A (if w then 1 else 0))
          (mulA A (ofNatA A 2) (listCodeA A wl Lext)))
        (cPairA A (modA A (listCodeA A rs Rext) (ofNatA A 2))
          (divA A (listCodeA A rs Rext) (ofNatA A 2)))), ?_, ?_⟩
      · unfold ArithStepA winCfgA
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
        right
        exact ⟨q, c, rfl, rfl, by simp [htr, stateToNat, ofNat_zero_eq]⟩
      · simp [cFstA, pa_cUnpair_cPair hPA]
    | L =>
      refine ⟨cPairA A (zeroA A) (cPairA A (divA A (listCodeA A wl Lext) (ofNatA A 2))
        (cPairA A (modA A (listCodeA A wl Lext) (ofNatA A 2))
          (addA A (ofNatA A (if w then 1 else 0)) (mulA A (ofNatA A 2) (listCodeA A rs Rext))))),
            ?_, ?_⟩
      · unfold ArithStepA winCfgA
        simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
        right
        exact ⟨q, c, rfl, rfl, by simp [htr, stateToNat, ofNat_zero_eq]⟩
      · simp [cFstA, pa_cUnpair_cPair hPA]

theorem twRun_arithSound {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReach A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  induction f generalizing q wl c rs with
  | zero => simp [twRun] at hrun
  | succ f ih =>
    unfold twRun at hrun
    split at hrun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, hwr⟩
      injection hwr with hc hrs
      subst hc; subst hrs
      exact arithReach_refl hPA M _
    · cases hst : twStep M q wl (c :: rs) with
      | none => simp [hst] at hrun
      | some res =>
        rcases res with ⟨optQ, wl1, wr1⟩
        cases optQ with
        | none => simp [hst] at hrun
        | some q1 =>
          simp only [hst] at hrun
          cases wr1 with
          | nil =>
            cases f with
            | zero => simp [twRun] at hrun
            | succ f' =>
              unfold twRun at hrun
              split at hrun
              · simp at hrun
              · simp [twStep] at hrun
          | cons c1 rs1 =>
            exact arithReach_trans hPA
              (arithReach_single hPA (twStep_arithSound_go hPA M Lext Rext hst))
              (ih hrun)

theorem twRun1_arithSound {N : ℕ} (M : TM N) (Lext Rext : A)
    (stop : Fin N → List Bool → Bool) (f : ℕ)
    {q q' : Fin N} {wl wl' : List Bool} {c c' : Bool} {rs rs' : List Bool}
    (hrun : twRun1 M stop f q wl (c :: rs) = some (q', wl', c' :: rs')) :
    ArithReach A M (winCfgA A q wl c rs Lext Rext) (winCfgA A q' wl' c' rs' Lext Rext) := by
  unfold twRun1 at hrun
  cases hst : twStep M q wl (c :: rs) with
  | none => simp [hst] at hrun
  | some res =>
    rcases res with ⟨optQ, wl1, wr1⟩
    cases optQ with
    | none => simp [hst] at hrun
    | some q1 =>
      simp only [hst] at hrun
      cases wr1 with
      | nil =>
        cases f with
        | zero => simp [twRun] at hrun
        | succ f' =>
          unfold twRun at hrun
          split at hrun
          · simp at hrun
          · simp [twStep] at hrun
      | cons c1 rs1 =>
        exact arithReach_trans hPA
          (arithReach_single hPA (twStep_arithSound_go hPA M Lext Rext hst))
          (twRun_arithSound hPA M Lext Rext stop f hrun)

theorem twRunHalt_arithSound {N : ℕ} (M : TM N) (Lext Rext : A)
    (f : ℕ) {q : Fin N} {wl : List Bool} {c : Bool} {rs : List Bool}
    (hh : twRunHalt M f q wl (c :: rs) = true) :
    ArithHaltsFrom A M (winCfgA A q wl c rs Lext Rext) := by
  induction f generalizing q wl c rs with
  | zero => simp [twRunHalt] at hh
  | succ f ih =>
    unfold twRunHalt at hh
    cases hst : twStep M q wl (c :: rs) with
    | none => simp [hst] at hh
    | some res =>
      rcases res with ⟨optQ, wl1, wr1⟩
      cases optQ with
      | none =>
        rcases twStep_arithSound_halt hPA M Lext Rext hst with ⟨z', hstep, hq⟩
        exact ⟨z', arithReach_single hPA hstep, hq⟩
      | some q1 =>
        simp only [hst] at hh
        cases wr1 with
        | nil =>
          cases f with
          | zero => simp [twRunHalt] at hh
          | succ _ => simp [twRunHalt, twStep] at hh
        | cons c1 rs1 =>
          exact arithHaltsFrom_of_reach hPA
            (arithReach_single hPA (twStep_arithSound_go hPA M Lext Rext hst))
            (ih hh)

/-! ### 3.1 Unary-Block Codes (`onesCodeA`, `fileCodeA`, `revFileCodeA`) and Single-Block Inductions
-/

omit hPA in
/-- Code for `List.replicate m true ++ tail` inside `A`: `(2^m - 1) + 2^m * tail`. -/
noncomputable def onesCodeA (A : Type) [L_arith.Structure A] (m tail : A) : A :=
  addA A (subA A (pow2A A m) (ofNatA A 1)) (mulA A (pow2A A m) tail)

omit hPA in
/-- Left-going unary register file code (`v :: vs ↦ 1^{v+1} 0 ...`). -/
noncomputable def fileCodeA (A : Type) [L_arith.Structure A] : List A → A → A
  | [], tail => tail
  | v :: vs, tail => onesCodeA A (succA A v) (mulA A (ofNatA A 2) (fileCodeA A vs tail))

omit hPA in
/-- Reversed register file code (`(fileN pre []).reverse ++ tail`, nearest-to-head first). -/
noncomputable def revFileCodeA (A : Type) [L_arith.Structure A] : List A → A → A
  | [], tail => tail
  | v :: vs, tail => revFileCodeA A vs (mulA A (ofNatA A 2) (onesCodeA A (succA A v) tail))

theorem pa_definableFun2_onesCode :
    DefinableFun2 A (fun m tail => onesCodeA A m tail) := by
  unfold onesCodeA
  have hsub : DefinableFun2 A (fun m _ => subA A (pow2A A m) (ofNatA A 1)) :=
    DefinableFun2.app2 (pa_definableFun2_sub hPA)
      (DefinableFun2.comp_left (pa_definableFun1_pow2 hPA)) (DefinableFun2.const (ofNatA A 1))
  have hmul : DefinableFun2 A (fun m tail => mulA A (pow2A A m) tail) :=
    DefinableFun2.app2 DefinableFun2.mul
      (DefinableFun2.comp_left (pa_definableFun1_pow2 hPA)) DefinableFun2.snd
  exact DefinableFun2.app2 DefinableFun2.add hsub hmul

theorem onesCodeA_zero (tail : A) : onesCodeA A (zeroA A) tail = tail := by
  unfold onesCodeA
  have hz : addA A (ofNatA A 1) (zeroA A) = ofNatA A 1 := pa_add_zero hPA _
  rw [pa_pow2_zero hPA, pa_sub_eq_of_add_eq hPA hz, pa_one_mul hPA, pa_zero_add hPA]

theorem onesCodeA_succ_left (m tail : A) :
    onesCodeA A (succA A m) tail =
      addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A m tail)) := by
  unfold onesCodeA
  have hp : pow2A A (succA A m) = mulA A (ofNatA A 2) (pow2A A m) := pa_pow2_succ hPA m
  have heq :
    addA A (ofNatA A 1) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (subA A (pow2A A m)
    (ofNatA A 1)))) =
      mulA A (ofNatA A 2) (pow2A A m) := by
    calc addA A (ofNatA A 1) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (subA A (pow2A A m)
      (ofNatA A 1))))
        = addA A (addA A (ofNatA A 1) (ofNatA A 1)) (mulA A (ofNatA A 2) (subA A (pow2A A m)
          (ofNatA A 1))) := by
          rw [pa_add_assoc hPA]
      _ = addA A (mulA A (ofNatA A 2) (ofNatA A 1)) (mulA A (ofNatA A 2) (subA A (pow2A A m)
        (ofNatA A 1))) := by
          rw [(pa_two_mul hPA (ofNatA A 1)).symm]
      _ = mulA A (ofNatA A 2) (addA A (ofNatA A 1) (subA A (pow2A A m) (ofNatA A 1))) := by
          rw [← pa_mul_add hPA]
      _ = mulA A (ofNatA A 2) (pow2A A m) := by
          rw [pa_sub_one_add' hPA (pa_pow2_pos hPA m)]
  have hsub := pa_sub_eq_of_add_eq hPA heq
  rw [hp, hsub, pa_mul_add hPA, pa_mul_assoc hPA, pa_add_assoc hPA]

theorem onesCodeA_succ_right (m tail : A) :
    onesCodeA A (succA A m) tail =
      onesCodeA A m (addA A (ofNatA A 1) (mulA A (ofNatA A 2) tail)) := by
  unfold onesCodeA
  have hp : pow2A A (succA A m) = mulA A (ofNatA A 2) (pow2A A m) := pa_pow2_succ hPA m
  have heq : addA A (ofNatA A 1) (addA A (subA A (pow2A A m) (ofNatA A 1)) (pow2A A m)) =
      mulA A (ofNatA A 2) (pow2A A m) := by
    calc addA A (ofNatA A 1) (addA A (subA A (pow2A A m) (ofNatA A 1)) (pow2A A m))
        = addA A (addA A (ofNatA A 1) (subA A (pow2A A m) (ofNatA A 1))) (pow2A A m) := by
          rw [pa_add_assoc hPA]
      _ = addA A (pow2A A m) (pow2A A m) := by rw [pa_sub_one_add' hPA (pa_pow2_pos hPA m)]
      _ = mulA A (ofNatA A 2) (pow2A A m) := (pa_two_mul hPA _).symm
  have hsub := pa_sub_eq_of_add_eq hPA heq
  rw [hp, hsub, pa_mul_add hPA, pa_mul_one hPA, pa_mul_assoc hPA, pa_add_assoc hPA,
    ← pa_mul_assoc hPA, pa_mul_comm hPA (ofNatA A 2) (pow2A A m), pa_mul_assoc hPA]

theorem onesCodeA_ofNat (k : ℕ) (tail : A) :
    onesCodeA A (ofNatA A k) tail = listCodeA A (List.replicate k true) tail := by
  induction k with
  | zero => rw [ofNat_zero_eq, onesCodeA_zero hPA, List.replicate_zero, listCodeA_nil hPA]
  | succ k ih =>
    change onesCodeA A (succA A (ofNatA A k)) tail = _
    rw [onesCodeA_succ_left hPA, ih, List.replicate_succ, listCodeA_cons hPA]
    rfl

omit hPA in
theorem fileCodeA_append (xs ys : List A) (tail : A) :
    fileCodeA A (xs ++ ys) tail = fileCodeA A xs (fileCodeA A ys tail) := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [fileCodeA, ih]

theorem fileCodeA_ofNat (vs : List ℕ) (X : List Bool) :
    fileCodeA A (vs.map (ofNatA A)) (ofNatA A (bitsToNat X)) =
      ofNatA A (bitsToNat (fileN vs X)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, fileCodeA, ih, fileN_cons]
    change onesCodeA A (ofNatA A (v +
      1)) (mulA A (ofNatA A 2) (ofNatA A (bitsToNat (fileN vs X)))) = _
    rw [pa_ofNat_mul hPA, onesCodeA_ofNat hPA,
      show (2 * bitsToNat (fileN vs X)) = bitsToNat (false :: fileN vs X) from by
        simp [bitsToNat_cons],
      listCodeA_ofNat hPA, ← bitsToNat_append]

/-- Direct step helper on `cfgRC` when right bit is `addA (ofNatA bbit) (2 * R')`. -/
theorem arithStepA_cfgRC_R {N : ℕ} {M : TM N} {q q' : Fin N} {b w : Bool} {L R : A}
    (htr : M.trans q b = Transition.go w .R q') :
    ArithStepA A M
      (cfgRC A q L (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) R)))
      (cfgRC A q' (addA A (ofNatA A (if w then 1 else 0)) (mulA A (ofNatA A 2) L)) R) := by
  unfold ArithStepA cfgRC
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_mod_two_mul_add hPA, pa_div_two_mul_add hPA]
  right
  exact ⟨q, b, rfl, rfl, by simp [htr, stateToNat]⟩

/-- Direct step helper on `cfgRC` when both `L` and `R` expose their least significant bit. -/
theorem arithStepA_cfgRC_L {N : ℕ} {M : TM N} {q q' : Fin N} {b c w : Bool} {L' R : A}
    (htr : M.trans q c = Transition.go w .L q') :
    ArithStepA A M
      (cfgRC A q (addA A (ofNatA A (if b then 1 else 0)) (mulA A (ofNatA A 2) L'))
        (addA A (ofNatA A (if c then 1 else 0)) (mulA A (ofNatA A 2) R)))
      (cfgRC A q' L'
        (addA A (ofNatA A (if b then 1 else 0))
          (mulA A (ofNatA A 2) (addA A (ofNatA A (if w then 1 else
            0)) (mulA A (ofNatA A 2) R))))) := by
  unfold ArithStepA cfgRC
  simp only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_mod_two_mul_add hPA, pa_div_two_mul_add hPA]
  right
  refine ⟨q, c, rfl, rfl, ?_⟩
  simp only [htr, stateToNat]

/-- `DefinableFun2 A (fun x y => cfgRC A q (f x y) (g x y))` helper for `pa_induction`. -/
theorem pa_definableFun2_cfgRC {N : ℕ} (q : Fin N) {f g : A → A → A}
    (hf : DefinableFun2 A f) (hg : DefinableFun2 A g) :
    DefinableFun2 A (fun x y => cfgRC A q (f x y) (g x y)) := by
  unfold cfgRC
  exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
    (DefinableFun2.const (ofNatA A (q.val + 1)))
    (DefinableFun2.app2 (pa_definableFun2_cPair hPA) hf
      (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.app2 (pa_definableFun2_mod hPA) hg (DefinableFun2.const (ofNatA A 2)))
        (DefinableFun2.app2 (pa_definableFun2_div hPA) hg (DefinableFun2.const (ofNatA A 2)))))

/-- **1. Rightward `1^m` scan in `A`** (`M.trans q true = go true .R q`). -/
theorem arith_scanRight_ones {N : ℕ} (M : TM N) (q : Fin N)
    (hrow : M.trans q true = Transition.go true .R q) (m : A) :
    ∀ L R : A,
      ArithReach A M (cfgRC A q L (onesCodeA A m R)) (cfgRC A q (onesCodeA A m L) R) := by
  intro L R
  have hdef : Definable1 A (fun k => ∀ L₀ : A,
      ArithReach A M (cfgRC A q L₀ (onesCodeA A k R)) (cfgRC A q (onesCodeA A k L₀) R)) := by
    refine Definable1.all (Definable2.app2 (pa_definable2_arithReach hPA M) ?_ ?_)
    · exact pa_definableFun2_cfgRC hPA q DefinableFun2.snd
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
          DefinableFun2.fst (DefinableFun2.const R))
    · exact pa_definableFun2_cfgRC hPA q (pa_definableFun2_onesCode hPA)
        (DefinableFun2.const R)
  have hfor : ∀ L₀ : A,
      ArithReach A M (cfgRC A q L₀ (onesCodeA A m R)) (cfgRC A q (onesCodeA A m L₀) R) := by
    refine pa_induction hPA hdef ?_ ?_ m
    · intro L₀; simp only [onesCodeA_zero hPA]; exact arithReach_refl hPA M _
    · intro k ih L₀
      rw [onesCodeA_succ_left hPA, onesCodeA_succ_right hPA]
      have hstep : ArithStepA A M
          (cfgRC A q L₀ (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A k R))))
          (cfgRC A q (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀)) (onesCodeA A k R)) := by
        simpa using arithStepA_cfgRC_R hPA (L := L₀) (R := onesCodeA A k R) hrow
      exact arithReach_trans hPA (arithReach_single hPA hstep)
        (ih (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀)))
  exact hfor L

/-- **2. Leftward `1^m` scan in `A`** (`M.trans q true = go true .L q`). -/
theorem arith_scanLeft_ones {N : ℕ} (M : TM N) (q : Fin N)
    (hrow : M.trans q true = Transition.go true .L q) (m : A) :
    ∀ L R : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A m L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R)))
        (cfgRC A q L (onesCodeA A m (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R)))) := by
  intro L R
  have hdef : Definable1 A (fun k => ∀ R₀ : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A k L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
        (cfgRC A q L (onesCodeA A k (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀))))) := by
    refine Definable1.all (Definable2.app2 (pa_definable2_arithReach hPA M) ?_ ?_)
    · exact pa_definableFun2_cfgRC hPA q
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
          DefinableFun2.fst (DefinableFun2.const L))
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const
            (ofNatA A 2)) DefinableFun2.snd))
    · exact pa_definableFun2_cfgRC hPA q (DefinableFun2.const L)
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA) DefinableFun2.fst
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
            (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const
              (ofNatA A 2)) DefinableFun2.snd)))
  have hfor : ∀ R₀ : A,
      ArithReach A M
        (cfgRC A q (onesCodeA A m L) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
        (cfgRC A q L (onesCodeA A m (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))) := by
    refine pa_induction hPA hdef ?_ ?_ m
    · intro R₀; simp only [onesCodeA_zero hPA]; exact arithReach_refl hPA M _
    · intro k ih R₀
      rw [onesCodeA_succ_left hPA, onesCodeA_succ_right hPA]
      have hstep : ArithStepA A M
          (cfgRC A q (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A k L)))
            (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
          (cfgRC A q (onesCodeA A k L)
            (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
              (mulA A (ofNatA A 2) R₀))))) := by
        simpa using arithStepA_cfgRC_L hPA (b := true) (c := true) (w := true) hrow
      exact arithReach_trans hPA (arithReach_single hPA hstep)
        (ih (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R₀)))
  exact hfor R

/-- **3. Universal 4-state `bubbleZeroRight` across `1^m` in `A`** (shared by `INC` and `DEC > 0`).
-/
theorem arith_bubbleZeroRight_ones {N : ℕ} (M : TM N)
    (retS gateArith copy1 delTest : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .R gateArith)
    (hretS1 : M.trans retS true = Transition.go true .L retS)
    (hgate1 : M.trans gateArith true = Transition.go true .L copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .R delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .R retS)
    (m : A) :
    ∀ L_rest R_rest : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L_rest) (onesCodeA A m R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A m L_rest)) R_rest) := by
  intro L_rest R_rest
  have hdef : Definable1 A (fun k => ∀ L₀ : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L₀) (onesCodeA A k R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A k L₀)) R_rest)) := by
    refine Definable1.all (Definable2.app2 (pa_definable2_arithReach hPA M) ?_ ?_)
    · exact pa_definableFun2_cfgRC hPA retS
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2)) DefinableFun2.snd)
        (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
          DefinableFun2.fst (DefinableFun2.const R_rest))
    · exact pa_definableFun2_cfgRC hPA retS
        (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.const (ofNatA A 2))
          (pa_definableFun2_onesCode hPA))
        (DefinableFun2.const R_rest)
  have hfor : ∀ L₀ : A,
      ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L₀) (onesCodeA A m R_rest))
        (cfgRC A retS (mulA A (ofNatA A 2) (onesCodeA A m L₀)) R_rest) := by
    refine pa_induction hPA hdef ?_ ?_ m
    · intro L₀; simp only [onesCodeA_zero hPA]; exact arithReach_refl hPA M _
    · intro k ih L₀
      rw [onesCodeA_succ_left hPA, onesCodeA_succ_right hPA]
      set X := onesCodeA A k R_rest
      have hL0 : mulA A (ofNatA A 2) L₀ = addA A (ofNatA A 0) (mulA A (ofNatA A 2) L₀) :=
        (pa_zero_add hPA _).symm
      have hs1 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := L₀) (R := X) hretS1
      have hs2 := arithStepA_cfgRC_R hPA (L := L₀)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) X)) hretS0
      have hs3 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := L₀) (R := X) hgate1
      have hs4 := arithStepA_cfgRC_R hPA (L := L₀)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) X)) hcopy1_0
      have hs5 := arithStepA_cfgRC_R hPA (L := addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀))
        (R := X) hdelT1
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4 hs5
      rw [← hL0] at hs1 hs2 hs3
      have h5 : ArithReach A M
          (cfgRC A retS (mulA A (ofNatA A 2) L₀) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) X)))
          (cfgRC A retS (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀))) X) :=
            by
        have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
        have h13 := arithReach_trans hPA h12 (arithReach_single hPA hs3)
        have h14 := arithReach_trans hPA h13 (arithReach_single hPA hs4)
        simpa [ofNat_zero_eq,
          pa_zero_add hPA] using arithReach_trans hPA h14 (arithReach_single hPA hs5)
      exact arithReach_trans hPA h5 (ih (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L₀)))
  exact hfor L_rest

/-- Helper: `mulA 2 (mulA 2 x) = mulA 4 x` and `addA 0 (mulA 2 x) = mulA 2 x`. -/
private theorem pa_two_mul_two (x : A) :
    mulA A (ofNatA A 2) (mulA A (ofNatA A 2) x) = mulA A (ofNatA A 4) x := by
  rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]

/-- **Chain scan across `pre : List A` in `A`**: `chain (pre.length + 1) → chain 0`. -/
theorem arith_chainScan {N : ℕ} (M : TM N) (chain : ℕ → Fin N) (maxJ : ℕ)
    (h0 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) false = Transition.go false .L (chain (j - 1)))
    (h1 : ∀ j, 1 ≤ j → j ≤ maxJ → M.trans (chain j) true = Transition.go true .L (chain j))
    (pre : List A) (hbound : pre.length + 1 ≤ maxJ) (nextCur : Bool) (L_tail R : A) :
    ArithReach A M
      (cfgRC A (chain (pre.length + 1))
        (fileCodeA A pre (addA A (ofNatA A (if nextCur then 1 else
          0)) (mulA A (ofNatA A 2) L_tail)))
        (mulA A (ofNatA A 2) R))
      (cfgRC A (chain 0) L_tail
        (addA A (ofNatA A (if nextCur then 1 else 0))
          (mulA A (ofNatA A 2) (revFileCodeA A pre (mulA A (ofNatA A 2) R))))) := by
  induction pre generalizing L_tail R with
  | nil =>
    have htr := h0 1 (by omega) (by omega)
    have hL :
      fileCodeA A [] (addA A (ofNatA A (if nextCur then 1 else 0)) (mulA A (ofNatA A 2) L_tail)) =
        addA A (ofNatA A (if nextCur then 1 else 0)) (mulA A (ofNatA A 2) L_tail) := rfl
    have hR : mulA A (ofNatA A 2) R = addA A (ofNatA A 0) (mulA A (ofNatA A 2) R) :=
      (pa_zero_add hPA _).symm
    rw [hL, hR]
    simpa [revFileCodeA, ofNat_zero_eq, pa_zero_add hPA] using
      arithReach_single hPA (arithStepA_cfgRC_L hPA (b := nextCur) (c := false) (w := false) htr)
  | cons v vs ih =>
    have htr0 := h0 (vs.length + 2) (by omega) (by simp only [List.length_cons] at hbound; omega)
    have htr1 := h1 (vs.length + 1) (by omega) (by simp only [List.length_cons] at hbound; omega)
    set L_in :=
      fileCodeA A vs (addA A (ofNatA A (if nextCur then 1 else 0)) (mulA A (ofNatA A 2) L_tail))
    have hfile :
      fileCodeA A (v :: vs) (addA A (ofNatA A (if nextCur then 1 else
      0)) (mulA A (ofNatA A 2) L_tail)) =
        addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) L_in))) := by
      simp [fileCodeA, onesCodeA_succ_left hPA, L_in]
    have hs1 : ArithStepA A M
        (cfgRC A (chain (vs.length + 2))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) L_in))))
          (addA A (ofNatA A 0) (mulA A (ofNatA A 2) R)))
        (cfgRC A (chain (vs.length + 1))
          (onesCodeA A v (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R)))) := by
      simpa [ofNat_zero_eq, pa_zero_add hPA] using
        arithStepA_cfgRC_L hPA (b := true) (c := false) (w := false) htr0
    have hs2 := arith_scanLeft_ones hPA M (chain (vs.length + 1)) htr1 v
      (mulA A (ofNatA A 2) L_in) (mulA A (ofNatA A 2) R)
    have hs3 : ArithStepA A M
        (cfgRC A (chain (vs.length + 1))
          (addA A (ofNatA A 0) (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) R)))))
        (cfgRC A (chain (vs.length + 1)) L_in
          (mulA A (ofNatA A 2) (onesCodeA A (succA A v) (mulA A (ofNatA A 2) R)))) := by
      have hs3' := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := L_in) (R := onesCodeA A v (mulA A (ofNatA A 2) R)) htr1
      simpa [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq, pa_zero_add hPA,
        onesCodeA_succ_left hPA] using hs3'
    have hs2' : ArithReach A M
        (cfgRC A (chain (vs.length + 1))
          (onesCodeA A v (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R))))
        (cfgRC A (chain (vs.length + 1))
          (addA A (ofNatA A 0) (mulA A (ofNatA A 2) L_in))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A v (mulA A (ofNatA A 2) R))))) := by
      rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA] at hs2
      simpa [ofNat_zero_eq, pa_zero_add hPA] using hs2
    have h4 := ih (by simp only [List.length_cons] at hbound; omega) L_tail
      (onesCodeA A (succA A v) (mulA A (ofNatA A 2) R))
    simp only [List.length_cons, revFileCodeA]
    have hR0 : mulA A (ofNatA A 2) R = addA A (ofNatA A 0) (mulA A (ofNatA A 2) R) :=
      (pa_zero_add hPA _).symm
    conv_lhs => rw [hfile, hR0]
    exact arithReach_trans hPA (arithReach_single hPA hs1)
      (arithReach_trans hPA hs2' (arithReach_trans hPA (arithReach_single hPA hs3) h4))

/-- **Universal `bubbleZeroRight` across `revFileCodeA pre`** (shared by `INC` and `DEC > 0`). -/
theorem arith_bubbleZeroRight_revFile {N : ℕ} (M : TM N)
    (retS gateArith copy1 delTest : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .R gateArith)
    (hretS1 : M.trans retS true = Transition.go true .L retS)
    (hgate1 : M.trans gateArith true = Transition.go true .L copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .R delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .R retS)
    (pre : List A) (L_rest R_rest : A) :
    ArithReach A M
      (cfgRC A retS (mulA A (ofNatA A 2) L_rest) (revFileCodeA A pre R_rest))
      (cfgRC A retS (mulA A (ofNatA A 2) (fileCodeA A pre L_rest)) R_rest) := by
  induction pre generalizing L_rest R_rest with
  | nil => exact arithReach_refl hPA M _
  | cons v vs ih =>
    simp only [revFileCodeA, fileCodeA]
    have h1 := ih L_rest (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest))
    -- Cross `0 :: 1` (4 steps) on `L = 2 * fileCodeA vs L_rest`, `R = 2 * (1 + 2 * onesCodeA v
    -- R_rest)`
    set Lmid := fileCodeA A vs L_rest
    set Rmid := onesCodeA A v R_rest
    have hsep : ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) Lmid)
          (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest)))
        (cfgRC A retS (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Lmid)))
          Rmid) := by
      rw [onesCodeA_succ_left hPA]
      have hR0 : mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) =
          addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
            (mulA A (ofNatA A 2) Rmid))) :=
        (pa_zero_add hPA _).symm
      have hs1 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hretS0
      have hs2 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := mulA A (ofNatA A 2) Lmid) (R := Rmid) hgate1
      have hs3 := arithStepA_cfgRC_R hPA
        (L := mulA A (ofNatA A 2) Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hcopy1_0
      have hs4 := arithStepA_cfgRC_R hPA
        (L := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) Lmid)))
        (R := Rmid) hdelT1
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4
      rw [← hR0] at hs1
      have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
      have h13 := arithReach_trans hPA h12 (arithReach_single hPA hs3)
      simpa [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA] using
        arithReach_trans hPA h13 (arithReach_single hPA hs4)
    have hones := arith_bubbleZeroRight_ones hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 v
      (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Lmid)) R_rest
    have hfile_eq : onesCodeA A v (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Lmid)) =
        onesCodeA A (succA A v) (mulA A (ofNatA A 2) Lmid) := by
      rw [onesCodeA_succ_right hPA, pa_two_mul_two hPA]
    rw [hfile_eq] at hones
    exact arithReach_trans hPA h1 (arithReach_trans hPA hsep hones)

/-- Inductive safe right-tape segment (`00`-free and ending in `1` when nonempty) mirroring
`SafeRight` inside an arbitrary arithmetic model `A ⊨ PA`. -/
inductive SafeSegA (A : Type) : Type
  | nil : SafeSegA A
  | ones : A → SafeSegA A → SafeSegA A
  | zeroOne : SafeSegA A → SafeSegA A
  | revFile : List A → SafeSegA A → SafeSegA A

namespace SafeSegA

omit hPA in
/-- Right-to-left (left-tape) encoding `xs.reverse ++ tail`. -/
noncomputable def fwdCode (A : Type) [L_arith.Structure A] : SafeSegA A → A → A
  | .nil, tail => tail
  | .ones m s, tail => fwdCode A s (onesCodeA A m tail)
  | .zeroOne s, tail =>
    fwdCode A s (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) tail)))
  | .revFile vs s, tail => fwdCode A s (fileCodeA A vs tail)

omit hPA in
/-- Left-to-right (right-tape) encoding `xs ++ tail`. -/
noncomputable def revCode (A : Type) [L_arith.Structure A] : SafeSegA A → A → A
  | .nil, tail => tail
  | .ones m s, tail => onesCodeA A m (revCode A s tail)
  | .zeroOne s, tail =>
    mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (revCode A s tail)))
  | .revFile vs s, tail => revFileCodeA A vs (revCode A s tail)

end SafeSegA

/-- **Universal `bubbleZeroRight` across any `SafeSegA A`**. -/
theorem arith_bubbleZeroRight_safeSeg {N : ℕ} (M : TM N)
    (retS gateArith copy1 delTest : Fin N)
    (hretS0 : M.trans retS false = Transition.go false .R gateArith)
    (hretS1 : M.trans retS true = Transition.go true .L retS)
    (hgate1 : M.trans gateArith true = Transition.go true .L copy1)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .R delTest)
    (hdelT1 : M.trans delTest true = Transition.go false .R retS)
    (seg : SafeSegA A) (L_rest R_rest : A) :
    ArithReach A M
      (cfgRC A retS (mulA A (ofNatA A 2) L_rest) (seg.revCode A R_rest))
      (cfgRC A retS (mulA A (ofNatA A 2) (seg.fwdCode A L_rest)) R_rest) := by
  induction seg generalizing L_rest R_rest with
  | nil => exact arithReach_refl hPA M _
  | ones m s ih =>
    simp only [SafeSegA.revCode, SafeSegA.fwdCode]
    have h1 := arith_bubbleZeroRight_ones hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 m L_rest (s.revCode A R_rest)
    exact arithReach_trans hPA h1 (ih (onesCodeA A m L_rest) R_rest)
  | zeroOne s ih =>
    simp only [SafeSegA.revCode, SafeSegA.fwdCode]
    have hR0 :
      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest))) =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
          (s.revCode A R_rest)))) :=
      (pa_zero_add hPA _).symm
    have hs1 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) L_rest)
      (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest))) hretS0
    have hs2 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
      (L' := mulA A (ofNatA A 2) L_rest) (R := s.revCode A R_rest) hgate1
    have hs3 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) L_rest)
      (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest))) hcopy1_0
    have hs4 := arithStepA_cfgRC_R hPA
      (L := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) L_rest)))
      (R := s.revCode A R_rest) hdelT1
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hs4
    rw [← hR0] at hs1
    have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
    have h13 := arithReach_trans hPA h12 (arithReach_single hPA hs3)
    have h4 : ArithReach A M
        (cfgRC A retS (mulA A (ofNatA A 2) L_rest)
          (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (s.revCode A R_rest)))))
        (cfgRC A retS (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
          (mulA A (ofNatA A 2) L_rest))))
          (s.revCode A R_rest)) := by
      simpa [ofNat_zero_eq,
        pa_zero_add hPA] using arithReach_trans hPA h13 (arithReach_single hPA hs4)
    exact arithReach_trans hPA h4 (ih _ R_rest)
  | revFile vs s ih =>
    simp only [SafeSegA.revCode, SafeSegA.fwdCode]
    have h1 := arith_bubbleZeroRight_revFile hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 vs L_rest (s.revCode A R_rest)
    exact arithReach_trans hPA h1 (ih (fileCodeA A vs L_rest) R_rest)

/-- **Zero-branch rightward scan in `retZ` across `revFileCodeA pre` (`retZ → retZ`)**. -/
theorem arith_decZeroScan_revFile {N : ℕ} (M : TM N)
    (retZ delBegin delTest : Fin N)
    (hretZ0 : M.trans retZ false = Transition.go false .R delBegin)
    (hretZ1 : M.trans retZ true = Transition.go true .R retZ)
    (hdelB1 : M.trans delBegin true = Transition.go true .L delTest)
    (hdelT0 : M.trans delTest false = Transition.go false .R retZ)
    (pre : List A) (L_rest R_rest : A) :
    ArithReach A M
      (cfgRC A retZ L_rest (revFileCodeA A pre R_rest))
      (cfgRC A retZ (fileCodeA A pre L_rest) R_rest) := by
  induction pre generalizing L_rest R_rest with
  | nil => exact arithReach_refl hPA M _
  | cons v vs ih =>
    simp only [revFileCodeA, fileCodeA]
    have h1 := ih L_rest (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest))
    set Lmid := fileCodeA A vs L_rest
    set Rmid := onesCodeA A v R_rest
    -- Cross `0 :: 1` (3 steps): `retZ(0->R,delBegin)` -> `delBegin(1->L,delTest)` ->
    -- `delTest(0->R,retZ)`
    have hsep : ArithReach A M
        (cfgRC A retZ Lmid (mulA A (ofNatA A 2) (onesCodeA A (succA A v) R_rest)))
        (cfgRC A retZ (addA A (ofNatA A 0) (mulA A (ofNatA A 2) Lmid)) (onesCodeA A
          (succA A v) R_rest)) := by
      rw [onesCodeA_succ_left hPA]
      have hR0 : mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) =
          addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
            (mulA A (ofNatA A 2) Rmid))) :=
        (pa_zero_add hPA _).symm
      have hs1 := arithStepA_cfgRC_R hPA (L := Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hretZ0
      have hs2 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
        (L' := Lmid) (R := Rmid) hdelB1
      have hs3 := arithStepA_cfgRC_R hPA (L := Lmid)
        (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rmid)) hdelT0
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3
      rw [← hR0] at hs1
      have h12 := arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
      exact arithReach_trans hPA h12 (arithReach_single hPA hs3)
    -- Scan right across `v + 1` ones in `retZ`
    have hscan := arith_scanRight_ones hPA M retZ hretZ1 (succA A v)
      (addA A (ofNatA A 0) (mulA A (ofNatA A 2) Lmid)) R_rest
    rw [ofNat_zero_eq, pa_zero_add hPA] at hsep hscan
    exact arithReach_trans hPA h1 (arithReach_trans hPA hsep hscan)

/-- **Zero-branch rightward return (`retZ`, `delBegin`, `delTest`) across `1 :: revFileCodeA pre`**
to `readZero`. -/
theorem arith_decZeroReturn {N : ℕ} (M : TM N)
    (retZ delBegin delTest readZero : Fin N)
    (hretZ0 : M.trans retZ false = Transition.go false .R delBegin)
    (hretZ1 : M.trans retZ true = Transition.go true .R retZ)
    (hdelB0 : M.trans delBegin false = Transition.go false .R readZero)
    (hdelB1 : M.trans delBegin true = Transition.go true .L delTest)
    (hdelT0 : M.trans delTest false = Transition.go false .R retZ)
    (pre : List A) (L_rest R_tail : A) :
    ArithReach A M
      (cfgRC A retZ L_rest (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (revFileCodeA A pre
        (mulA A (ofNatA A 4) R_tail)))))
      (cfgRC A readZero (mulA A (ofNatA A 4) (fileCodeA A pre (addA A (ofNatA A 1)
        (mulA A (ofNatA A 2) L_rest)))) R_tail) := by
  have hs0 := arithStepA_cfgRC_R hPA (L := L_rest)
    (R := revFileCodeA A pre (mulA A (ofNatA A 4) R_tail)) hretZ1
  have hscan := arith_decZeroScan_revFile hPA M retZ delBegin delTest
    hretZ0 hretZ1 hdelB1 hdelT0 pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L_rest)) (mulA A
      (ofNatA A 4) R_tail)
  set Lend := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) L_rest))
  have hs1 := arithStepA_cfgRC_R hPA (L := Lend) (R := mulA A (ofNatA A 2) R_tail) hretZ0
  have hs2 := arithStepA_cfgRC_R hPA (L := mulA A (ofNatA A 2) Lend) (R := R_tail) hdelB0
  have hs1' : ArithReach A M
      (cfgRC A retZ Lend (mulA A (ofNatA A 4) R_tail))
      (cfgRC A delBegin (mulA A (ofNatA A 2) Lend) (mulA A (ofNatA A 2) R_tail)) := by
    have h4 : mulA A (ofNatA A 4) R_tail =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R_tail)) := by
      rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
    have h2 : mulA A (ofNatA A 2) Lend =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) Lend) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    rw [h4, h2]
    exact arithReach_single hPA (by simpa using hs1)
  have hs2' : ArithReach A M
      (cfgRC A delBegin (mulA A (ofNatA A 2) Lend) (mulA A (ofNatA A 2) R_tail))
      (cfgRC A readZero (mulA A (ofNatA A 4) Lend) R_tail) := by
    have h2 : mulA A (ofNatA A 2) R_tail =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) R_tail) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    have h4 : mulA A (ofNatA A 4) Lend =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) Lend)) := by
      rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
    rw [h2, h4]
    exact arithReach_single hPA (by simpa using hs2)
  exact arithReach_trans hPA (arithReach_single hPA (by simpa using hs0))
    (arithReach_trans hPA hscan (arithReach_trans hPA hs1' hs2'))

private theorem pa_div_zero_two : divA A (zeroA A) (ofNatA A 2) = zeroA A := by
  have heq : zeroA A = addA A (mulA A (ofNatA A 2) (zeroA A)) (zeroA A) := by
    rw [pa_mul_zero hPA, pa_zero_add hPA]
  have hlt : ltA A (zeroA A) (ofNatA A 2) := by
    rw [← ofNat_zero_eq]; exact (pa_ofNat_lt_iff hPA).mpr (by decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).1

private theorem pa_mod_zero_two : modA A (zeroA A) (ofNatA A 2) = zeroA A := by
  have heq : zeroA A = addA A (mulA A (ofNatA A 2) (zeroA A)) (zeroA A) := by
    rw [pa_mul_zero hPA, pa_zero_add hPA]
  have hlt : ltA A (zeroA A) (ofNatA A 2) := by
    rw [← ofNat_zero_eq]; exact (pa_ofNat_lt_iff hPA).mpr (by decide)
  exact (pa_div_eq_of_eq_mul_add hPA (pa_two_ne_zero hPA) heq hlt).2

private theorem pa_mod_two_cases (x : A) :
    ∃ b : Bool, modA A x (ofNatA A 2) = ofNatA A (if b then 1 else 0) := by
  have hlt : ltA A (modA A x (ofNatA A 2)) (ofNatA A 2) :=
    pa_mod_lt hPA x (ofNatA A 2) (pa_two_ne_zero hPA)
  rcases pa_lt_ofNat_cases hPA hlt with ⟨k, hk, heq⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨false, heq⟩
  · exact ⟨true, heq⟩

private theorem pa_divMod_two_eq (x : A) :
    x = addA A (modA A x (ofNatA A 2)) (mulA A (ofNatA A 2) (divA A x (ofNatA A 2))) := by
  rw [pa_add_comm hPA]
  exact pa_div_add_mod hPA x (ofNatA A 2) (pa_two_ne_zero hPA)

/-- **Leftward Copy-Shift + Return Bubble (`copy0`, `copy1`, `delTest`, `retS`, `gateArith`)**
used by `INC` inside any `A ⊨ PA`. Shifts `post` left 1 cell and bubbles back to `readSuccess`. -/
theorem arith_copyShiftAndReturn {N : ℕ} (M : TM N)
    (copy0 copy1 delTest retS gateArith readSuccess : Fin N)
    (hcopy0_0 : M.trans copy0 false = Transition.go true .L copy1)
    (hcopy0_1 : M.trans copy0 true = Transition.go true .L copy0)
    (hcopy1_0 : M.trans copy1 false = Transition.go true .R delTest)
    (hcopy1_1 : M.trans copy1 true = Transition.go false .L copy0)
    (hdelT1 : M.trans delTest true = Transition.go false .R retS)
    (hretS0 : M.trans retS false = Transition.go false .R gateArith)
    (hretS1 : M.trans retS true = Transition.go true .L retS)
    (hgate0 : M.trans gateArith false = Transition.go true .R readSuccess)
    (hgate1 : M.trans gateArith true = Transition.go true .L copy1)
    (post : List A) (seg : SafeSegA A) (R_tail : A) :
    ArithReach A M
      (cfgRC A copy1 (divA A (fileCodeA A post (zeroA A)) (ofNatA A 2))
        (addA A (modA A (fileCodeA A post (zeroA A)) (ofNatA A 2))
          (mulA A (ofNatA A 2)
            (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (seg.revCode A
              (mulA A (ofNatA A 4) R_tail)))))))
      (cfgRC A readSuccess
        (addA A (ofNatA A 1)
          (mulA A (ofNatA A 8)
            (seg.fwdCode A (addA A (ofNatA A 1) (mulA A (ofNatA A 4) (fileCodeA A post
              (zeroA A)))))))
        R_tail) := by
  induction post generalizing seg with
  | nil =>
    simp only [fileCodeA]
    rw [pa_div_zero_two hPA, pa_mod_zero_two hPA, pa_mul_zero hPA, pa_add_zero hPA, ← ofNat_zero_eq]
    set R1 := addA A (ofNatA A 1) (mulA A (ofNatA A 2) (seg.revCode A (mulA A (ofNatA A 4) R_tail)))
    have hs1 : ArithStepA A M
        (cfgRC A copy1 (zeroA A) (addA A (ofNatA A 0) (mulA A (ofNatA A 2) R1)))
        (cfgRC A delTest (ofNatA A 1) R1) := by
      simpa [ofNat_zero_eq, pa_mul_zero hPA, pa_add_zero hPA] using
        arithStepA_cfgRC_R hPA (b := false) (w := true) (L := zeroA A) (R := R1) hcopy1_0
    have hs2 : ArithStepA A M
        (cfgRC A delTest (ofNatA A 1) R1)
        (cfgRC A retS (mulA A (ofNatA A 2) (ofNatA A 1)) (seg.revCode A
          (mulA A (ofNatA A 4) R_tail))) := by
      simpa [R1, ofNat_zero_eq, pa_zero_add hPA] using
        arithStepA_cfgRC_R hPA (b := true) (w := false) (L := ofNatA A 1)
          (R := seg.revCode A (mulA A (ofNatA A 4) R_tail)) hdelT1
    have hbub := arith_bubbleZeroRight_safeSeg hPA M retS gateArith copy1 delTest
      hretS0 hretS1 hgate1 hcopy1_0 hdelT1 seg (ofNatA A 1) (mulA A (ofNatA A 4) R_tail)
    set Lbub := seg.fwdCode A (ofNatA A 1)
    have hs3 : ArithStepA A M
        (cfgRC A retS (mulA A (ofNatA A 2) Lbub) (mulA A (ofNatA A 4) R_tail))
        (cfgRC A gateArith (mulA A (ofNatA A 4) Lbub) (mulA A (ofNatA A 2) R_tail)) := by
      have h4R : mulA A (ofNatA A 4) R_tail =
          addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R_tail)) := by
        rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
      have hs3' := arithStepA_cfgRC_R hPA (b := false) (w := false)
        (L := mulA A (ofNatA A 2) Lbub) (R := mulA A (ofNatA A 2) R_tail) hretS0
      rw [h4R]; simpa [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA] using hs3'
    have hs4 : ArithStepA A M
        (cfgRC A gateArith (mulA A (ofNatA A 4) Lbub) (mulA A (ofNatA A 2) R_tail))
        (cfgRC A readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) Lbub)) R_tail) := by
      have h2R : mulA A (ofNatA A 2) R_tail = addA A (ofNatA A 0) (mulA A (ofNatA A 2) R_tail) := by
        rw [ofNat_zero_eq, pa_zero_add hPA]
      have h8L : mulA A (ofNatA A 2) (mulA A (ofNatA A 4) Lbub) = mulA A (ofNatA A 8) Lbub := by
        rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
      have hs4' := arithStepA_cfgRC_R hPA (b := false) (w := true)
        (L := mulA A (ofNatA A 4) Lbub) (R := R_tail) hgate0
      rw [h2R]; simpa [h8L] using hs4'
    exact arithReach_trans hPA (arithReach_single hPA hs1)
      (arithReach_trans hPA (arithReach_single hPA hs2)
        (arithReach_trans hPA hbub (arithReach_trans hPA (arithReach_single hPA hs3)
          (arithReach_single hPA hs4))))
  | cons p post' ih =>
    set F' := fileCodeA A post' (zeroA A)
    have hF : fileCodeA A (p :: post') (zeroA A) =
        addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A p (mulA A (ofNatA A 2) F'))) := by
      simp only [fileCodeA, onesCodeA_succ_left hPA, F']
    have hdiv : divA A (fileCodeA A (p :: post') (zeroA A)) (ofNatA A 2) =
        onesCodeA A p (mulA A (ofNatA A 2) F') := by
      rw [hF]; simpa using pa_div_two_mul_add hPA true (onesCodeA A p (mulA A (ofNatA A 2) F'))
    have hmod : modA A (fileCodeA A (p :: post') (zeroA A)) (ofNatA A 2) = ofNatA A 1 := by
      rw [hF]; simpa using pa_mod_two_mul_add hPA true (onesCodeA A p (mulA A (ofNatA A 2) F'))
    rw [hdiv, hmod]
    set R_cur :=
      addA A (ofNatA A 1) (mulA A (ofNatA A 2) (seg.revCode A (mulA A (ofNatA A 4) R_tail)))
    have hscan_copy0 : ArithReach A M
        (cfgRC A copy1 (onesCodeA A p (mulA A (ofNatA A 2) F'))
          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R_cur)))
        (cfgRC A copy0 F' (mulA A (ofNatA A 2) (onesCodeA A p (mulA A (ofNatA A 2) R_cur)))) := by
      rcases pa_cases hPA p with rfl | ⟨p', rfl⟩
      · rw [onesCodeA_zero hPA]
        have hs1 := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := false)
          (L' := F') (R := R_cur) hcopy1_1
        rw [onesCodeA_zero hPA]
        simpa [ofNat_zero_eq, pa_zero_add hPA] using arithReach_single hPA hs1
      · rw [onesCodeA_succ_left hPA]
        have hs1 := arithStepA_cfgRC_L hPA (b := true) (c := true) (w := false)
          (L' := onesCodeA A p' (mulA A (ofNatA A 2) F')) (R := R_cur) hcopy1_1
        have hsc := arith_scanLeft_ones hPA M copy0 hcopy0_1 p'
          (mulA A (ofNatA A 2) F') (mulA A (ofNatA A 2) R_cur)
        rw [← onesCodeA_succ_right hPA] at hsc
        have hs2 : ArithStepA A M
            (cfgRC A copy0 (mulA A (ofNatA A 2) F')
              (onesCodeA A (succA A p') (mulA A (ofNatA A 2) R_cur)))
            (cfgRC A copy0 F' (mulA A (ofNatA A 2) (onesCodeA A (succA A p')
              (mulA A (ofNatA A 2) R_cur)))) := by
          rw [onesCodeA_succ_left hPA]
          have hs2' := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
            (L' := F') (R := onesCodeA A p' (mulA A (ofNatA A 2) R_cur)) hcopy0_1
          simpa [ofNat_zero_eq, pa_zero_add hPA, onesCodeA_succ_left hPA] using hs2'
        have hs1' : ArithReach A M
            (cfgRC A copy1 (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A p'
              (mulA A (ofNatA A 2) F'))))
              (addA A (ofNatA A 1) (mulA A (ofNatA A 2) R_cur)))
            (cfgRC A copy0 (onesCodeA A p' (mulA A (ofNatA A 2) F'))
              (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) R_cur)))) := by
          simpa [ofNat_zero_eq, pa_zero_add hPA] using arithReach_single hPA hs1
        exact arithReach_trans hPA hs1' (arithReach_trans hPA hsc (arithReach_single hPA hs2))
    have hcopy0_to_copy1 : ArithReach A M
        (cfgRC A copy0 F' (mulA A (ofNatA A 2) (onesCodeA A p (mulA A (ofNatA A 2) R_cur))))
        (cfgRC A copy1 (divA A F' (ofNatA A 2))
          (addA A (modA A F' (ofNatA A 2))
            (mulA A (ofNatA A 2)
              (addA A (ofNatA A 1)
                (mulA A (ofNatA A 2) ((SafeSegA.ones p (.zeroOne seg)).revCode A
                  (mulA A (ofNatA A 4) R_tail))))))) := by
      rcases pa_mod_two_cases hPA F' with ⟨bF', hbF'⟩
      have hF'eq :
        F' =
        addA A (ofNatA A (if bF' then 1 else 0)) (mulA A (ofNatA A 2) (divA A F' (ofNatA A 2))) :=
        by
        conv_lhs => rw [pa_divMod_two_eq hPA F', hbF']
      have hs3 := arithStepA_cfgRC_L hPA (b := bF') (c := false) (w := true)
        (L' := divA A F' (ofNatA A 2))
        (R := onesCodeA A p (mulA A (ofNatA A 2) R_cur)) hcopy0_0
      simp only [Bool.false_eq_true, ↓reduceIte, ofNat_zero_eq, pa_zero_add hPA] at hs3
      rw [← hF'eq] at hs3
      simpa only [hbF', SafeSegA.revCode, R_cur] using
        arithReach_single hPA hs3
    have hih := ih (SafeSegA.ones p (.zeroOne seg))
    have hseg_eq :
        (SafeSegA.ones p (.zeroOne seg)).fwdCode A (addA A (ofNatA A 1) (mulA A (ofNatA A 4) F')) =
          seg.fwdCode A
            (addA A (ofNatA A 1)
              (mulA A (ofNatA A 4)
                (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A p (mulA A
                  (ofNatA A 2) F')))))) := by
      simp only [SafeSegA.fwdCode]
      rw [← pa_two_mul_two hPA F', ← onesCodeA_succ_right hPA, pa_two_mul_two hPA,
        onesCodeA_succ_left hPA]
    rw [hseg_eq, ← hF] at hih
    exact arithReach_trans hPA hscan_copy0 (arithReach_trans hPA hcopy0_to_copy1 hih)

end ArithTreeDAG

/-! ## 4. Register-Machine & `LeftShiftArithHW` Simulation in `A ⊨ PA` -/

section ArithRM

section ListHelpers

private def regPrefixA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) : List A :=
  (List.finRange k.val).map fun i => regs ⟨i.val, by omega⟩

private def regSuffixA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) : List A :=
  (List.finRange (R - 1 - k.val)).map fun i => regs ⟨k.val + 1 + i.val, by omega⟩

private def updateRegA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) (v : A) : Fin R → A :=
  fun r => if r = k then v else regs r

private theorem regPrefixA_length {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    (regPrefixA regs k).length = k.val := by
  simp [regPrefixA]

private theorem ofFn_splitA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) :
    List.ofFn regs = regPrefixA regs k ++ [regs k] ++ regSuffixA regs k := by
  apply List.ext_getElem
  · simp [regPrefixA, regSuffixA]; omega
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.append_assoc]
    rcases lt_trichotomy i k.val with hlt | rfl | hgt
    · have hlen : i < (regPrefixA regs k).length := by simpa [regPrefixA] using hlt
      rw [List.getElem_append_left hlen]
      simp [regPrefixA]
    · have hlen1 : (regPrefixA regs k).length ≤ k.val := by simp [regPrefixA]
      rw [List.getElem_append_right hlen1]
      have hlen2 : k.val - (regPrefixA regs k).length < ([regs k] ++ regSuffixA regs k).length := by
        simp [regPrefixA, regSuffixA]
      rw [List.getElem_append_left (by simp [regPrefixA])]
      simp [regPrefixA]
    · have hlen1 : (regPrefixA regs k).length ≤ i := by simp [regPrefixA]; omega
      rw [List.getElem_append_right hlen1]
      have hlen2 : ([regs k]).length ≤ i - (regPrefixA regs k).length := by
        simp [regPrefixA]; omega
      rw [List.getElem_append_right hlen2]
      simp only [regPrefixA, regSuffixA, List.getElem_map, List.getElem_finRange,
        List.length_map, List.length_finRange, List.length_singleton, Fin.val_cast]
      congr 1; apply Fin.ext; dsimp only; omega

private theorem ofFn_updateRegA {A : Type} {R : ℕ} (regs : Fin R → A) (k : Fin R) (v : A) :
    List.ofFn (updateRegA regs k v) = regPrefixA regs k ++ [v] ++ regSuffixA regs k := by
  apply List.ext_getElem
  · simp [regPrefixA, regSuffixA]; omega
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, updateRegA, List.append_assoc]
    rcases lt_trichotomy i k.val with hlt | rfl | hgt
    · have hlen : i < (regPrefixA regs k).length := by simpa [regPrefixA] using hlt
      rw [List.getElem_append_left hlen]
      have hne : (⟨i, hi1⟩ : Fin R) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [regPrefixA, hne]
    · have hlen1 : (regPrefixA regs k).length ≤ k.val := by simp [regPrefixA]
      rw [List.getElem_append_right hlen1]
      rw [List.getElem_append_left (by simp [regPrefixA])]
      simp [regPrefixA]
    · have hlen1 : (regPrefixA regs k).length ≤ i := by simp [regPrefixA]; omega
      rw [List.getElem_append_right hlen1]
      have hlen2 : ([v]).length ≤ i - (regPrefixA regs k).length := by
        simp [regPrefixA]; omega
      rw [List.getElem_append_right hlen2]
      have hne : (⟨i, hi1⟩ : Fin R) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [regPrefixA, regSuffixA, hne, ↓reduceIte, List.getElem_map, List.getElem_finRange,
        List.length_map, List.length_finRange, List.length_singleton, Fin.val_cast]
      congr 1; apply Fin.ext; dsimp only; omega

private theorem ofFn_eq_map_finRange {A : Type} {R : ℕ} (f : Fin R → A) :
    List.ofFn f = (List.finRange R).map f := by
  apply List.ext_getElem <;> simp

end ListHelpers

section RMDefinability

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
private theorem definable2_exists_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∃ a ∈ xs, R a x y) := by
  induction xs with
  | nil =>
    refine Definable2.equiv (fun _ _ => ?_) (Definable2.const False)
    simp
  | cons a as ih =>
    have ha := hR a (by simp)
    have has := ih (fun b hb => hR b (by simp [hb]))
    refine Definable2.equiv (fun x y => ?_) (ha.or has)
    simp

omit hPA in
private theorem definable2_forall_mem {α : Type*} (xs : List α) {R : α → A → A → Prop}
    (hR : ∀ a ∈ xs, Definable2 A (R a)) :
    Definable2 A (fun x y => ∀ a ∈ xs, R a x y) := by
  induction xs with
  | nil =>
    refine Definable2.equiv (fun _ _ => ?_) (Definable2.const True)
    simp
  | cons a as ih =>
    have ha := hR a (by simp)
    have has := ih (fun b hb => hR b (by simp [hb]))
    refine Definable2.equiv (fun x y => ?_) (ha.and has)
    simp

omit hPA in
private theorem definable1_exists_mem {α : Type*} (xs : List α) {P : α → A → Prop}
    (hP : ∀ a ∈ xs, Definable1 A (P a)) :
    Definable1 A (fun x => ∃ a ∈ xs, P a x) := by
  induction xs with
  | nil =>
    refine Definable1.equiv (fun _ => ?_) (Definable1.const False)
    simp
  | cons a as ih =>
    have ha := hP a (by simp)
    have has := ih (fun b hb => hP b (by simp [hb]))
    refine Definable1.equiv (fun x => ?_) (ha.or has)
    simp

omit hPA in
private noncomputable def iterSnd (A : Type) [L_arith.Structure A] : ℕ → A → A
  | 0, z => z
  | n + 1, z => iterSnd A n (cSndA A z)

private theorem pa_definableFun1_iterSnd (n : ℕ) :
    DefinableFun1 A (iterSnd A n) := by
  induction n with
  | zero => exact DefinableFun1.id
  | succ n ih => exact ih.comp (pa_definableFun1_cSnd hPA)

private theorem pa_definableFun1_unpackFin {n : ℕ} (i : Fin n) :
    DefinableFun1 A (fun z => unpackFinA A n z i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [unpackFinA] using pa_definableFun1_cFst hPA
    · simpa [unpackFinA] using (ih j).comp (pa_definableFun1_cSnd hPA)

private theorem pa_packFin_unpackFin_iff :
    ∀ {n : ℕ} (z : A), z = packFinA A (unpackFinA A n z) ↔ iterSnd A n z = zeroA A
  | 0, z => by simp [packFinA, iterSnd]
  | n + 1, z => by
    simp only [packFinA, unpackFinA, Fin.cons_zero, Fin.cons_succ, iterSnd]
    constructor
    · intro h
      have hpair := congrArg (cSndA A) h
      have h2 : cSndA A z = packFinA A (unpackFinA A n (cSndA A z)) := by
        calc cSndA A z
            = cSndA A (cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z)))) := hpair
          _ = packFinA A (unpackFinA A n (cSndA A z)) :=
              (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
      exact (pa_packFin_unpackFin_iff (cSndA A z)).mp h2
    · intro h
      have hsnd := (pa_packFin_unpackFin_iff (cSndA A z)).mpr h
      calc z
          = cPairA A (cFstA A z) (cSndA A z) := (pa_cPair_cUnpair hPA z).symm
        _ = cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z))) := by rw [← hsnd]

private theorem pa_exists_encodeRMState_iff {R P : ℕ} (u : A) :
    (∃ s : ArithRMState A R P, u = encodeRMStateA A s) ↔
      (∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) ∧
      iterSnd A R (cSndA A u) = zeroA A := by
  constructor
  · rintro ⟨s, rfl⟩
    have hup := pa_cUnpair_cPair hPA (ofNatA A s.pc.val) (packFinA A s.regs)
    have hfst : cFstA A (encodeRMStateA A s) = ofNatA A s.pc.val := (Prod.ext_iff.mp hup).1
    have hsnd : cSndA A (encodeRMStateA A s) = packFinA A s.regs := (Prod.ext_iff.mp hup).2
    refine ⟨⟨s.pc, List.mem_finRange _, hfst⟩, ?_⟩
    rw [hsnd, ← pa_packFin_unpackFin_iff hPA, pa_unpackFin_packFin hPA]
  · rintro ⟨⟨pc, _, hfst⟩, hsnd⟩
    refine ⟨⟨pc, unpackFinA A R (cSndA A u)⟩, ?_⟩
    have hpack : cSndA A u = packFinA A (unpackFinA A R (cSndA A u)) :=
      (pa_packFin_unpackFin_iff hPA (cSndA A u)).mpr hsnd
    unfold encodeRMStateA
    rw [← hfst, ← hpack, pa_cPair_cUnpair hPA]

private theorem pa_definable1_exists_encodeRMState (R P : ℕ) :
    Definable1 A (fun u => ∃ s : ArithRMState A R P, u = encodeRMStateA A s) := by
  refine Definable1.equiv (fun u => pa_exists_encodeRMState_iff hPA u) ?_
  have hpc : Definable1 A (fun u => ∃ pc ∈ List.finRange P, cFstA A u = ofNatA A pc.val) :=
    definable1_exists_mem (List.finRange P) (fun pc _ =>
      Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  have hsnd : Definable1 A (fun u => iterSnd A R (cSndA A u) = zeroA A) :=
    Definable1.eq_const_right ((pa_definableFun1_iterSnd hPA R).comp (pa_definableFun1_cSnd hPA))
  exact hpc.and hsnd

private theorem pa_definable2_arithRMStepCode {R P : ℕ} (prog : RMProg R P) :
    Definable2 A (ArithRMStepCode A prog) := by
  let r1 : Fin R → A → A := fun i u => unpackFinA A R (cSndA A u) i
  have hr1 : ∀ i : Fin R, DefinableFun1 A (r1 i) := fun i =>
    (pa_definableFun1_unpackFin hPA i).comp (pa_definableFun1_cSnd hPA)
  have heq : ∀ u₁ u₂ : A, ArithRMStepCode A prog u₁ u₂ ↔
      iterSnd A R (cSndA A u₁) = zeroA A ∧
      iterSnd A R (cSndA A u₂) = zeroA A ∧
      (∃ pc ∈ List.finRange P,
        cFstA A u₁ = ofNatA A pc.val ∧
        match prog pc with
        | .halt => u₂ = u₁
        | .jmp tgt =>
          cFstA A u₂ = ofNatA A tgt.val ∧ ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁
        | .inc k nxt =>
          cFstA A u₂ = ofNatA A nxt.val ∧
          r1 k u₂ = succA A (r1 k u₁) ∧
          ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁
        | .decNZ k zNxt nzNxt =>
          (r1 k u₁ = zeroA A ∧ cFstA A u₂ = ofNatA A zNxt.val ∧
            ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) ∨
          (r1 k u₁ = succA A (r1 k u₂) ∧ cFstA A u₂ = ofNatA A nzNxt.val ∧
            ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁)) := by
    intro u₁ u₂
    constructor
    · rintro ⟨s₁, s₂, rfl, rfl, hstep⟩
      have h1 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₁)).mp ⟨s₁, rfl⟩
      have h2 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s₂)).mp ⟨s₂, rfl⟩
      have hr1_s1 : ∀ i, r1 i (encodeRMStateA A s₁) = s₁.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hr1_s2 : ∀ i, r1 i (encodeRMStateA A s₂) = s₂.regs i := fun i => by
        simp [r1, encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      have hpc1 : cFstA A (encodeRMStateA A s₁) = ofNatA A s₁.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      have hpc2 : cFstA A (encodeRMStateA A s₂) = ofNatA A s₂.pc.val := by
        simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]
      refine ⟨h1.2, h2.2, s₁.pc, List.mem_finRange _, hpc1, ?_⟩
      unfold ArithRMStep at hstep
      cases hpi : prog s₁.pc with
      | halt => simp only [hpi] at hstep; subst hstep; rfl
      | jmp tgt =>
        simp only [hpi] at hstep; subst hstep
        exact ⟨hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
      | inc k nxt =>
        simp only [hpi] at hstep; subst hstep
        refine ⟨hpc2, ?_, fun i _ hne => ?_⟩
        · rw [hr1_s1, hr1_s2]; simp
        · rw [hr1_s1, hr1_s2]; simp [hne]
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hstep
        rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
        · left; refine ⟨by rw [hr1_s1, hz], hpc2, fun i _ => by rw [hr1_s1, hr1_s2]⟩
        · right
          refine ⟨by rw [hr1_s1, hr1_s2, hsucc]; simp, hpc2, fun i _ hne => ?_⟩
          rw [hr1_s1, hr1_s2]; simp [hne]
    · rintro ⟨hs1, hs2, pc, _, hpc1, hbr⟩
      have hpack1 : cSndA A u₁ = packFinA A (r1 · u₁) := (pa_packFin_unpackFin_iff hPA _).mpr hs1
      have hpack2 : cSndA A u₂ = packFinA A (r1 · u₂) := (pa_packFin_unpackFin_iff hPA _).mpr hs2
      let s₁ : ArithRMState A R P := ⟨pc, fun i => r1 i u₁⟩
      have hu1 : u₁ = encodeRMStateA A s₁ := by
        unfold encodeRMStateA; rw [← hpc1, ← hpack1, pa_cPair_cUnpair hPA]
      cases hpi : prog pc with
      | halt =>
        simp only [hpi] at hbr
        subst hbr
        exact ⟨s₁, s₁, hu1, hu1, by dsimp only [ArithRMStep, s₁]; rw [hpi]⟩
      | jmp tgt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hregs⟩
        let s₂ : ArithRMState A R P := ⟨tgt, fun i => r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = (fun i => r1 i u₁) :=
            funext fun i => hregs i (List.mem_finRange i)
          dsimp only [encodeRMStateA, s₂]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | inc k nxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hpc2, hk, hother⟩
        let s₂ : ArithRMState A R P := ⟨nxt, fun i => if i = k then succA A (r1 k u₁) else r1 i u₁⟩
        have hu2 : u₂ = encodeRMStateA A s₂ := by
          have hrf : (fun i => r1 i u₂) = s₂.regs := by
            funext i
            by_cases hi : i = k
            · subst hi; simp [s₂, hk]
            · simp [s₂, hi, hother i (List.mem_finRange i) hi]
          dsimp only [encodeRMStateA]
          rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
        exact ⟨s₁, s₂, hu1, hu2, by dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]⟩
      | decNZ k zNxt nzNxt =>
        simp only [hpi] at hbr
        rcases hbr with ⟨hz, hpc2, hregs⟩ | ⟨hsucc, hpc2, hother⟩
        · let s₂ : ArithRMState A R P := ⟨zNxt, fun i => r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := funext fun i => hregs i (List.mem_finRange i)
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inl ⟨hz, rfl⟩
        · let s₂ : ArithRMState A R P := ⟨nzNxt, fun i => if i = k then r1 k u₂ else r1 i u₁⟩
          have hu2 : u₂ = encodeRMStateA A s₂ := by
            have hrf : (fun i => r1 i u₂) = s₂.regs := by
              funext i
              by_cases hi : i = k
              · subst hi; simp [s₂]
              · simp [s₂, hi, hother i (List.mem_finRange i) hi]
            dsimp only [encodeRMStateA]
            rw [← hpc2, ← hrf, ← hpack2, pa_cPair_cUnpair hPA]
          refine ⟨s₁, s₂, hu1, hu2, ?_⟩
          dsimp only [ArithRMStep, s₁, s₂]; rw [hpi]; exact Or.inr ⟨r1 k u₂, hsucc, rfl⟩
  refine Definable2.equiv (fun u₁ u₂ => heq u₁ u₂) ?_
  have hs1 : Definable2 A (fun u₁ _ => iterSnd A R (cSndA A u₁) = zeroA A) :=
    Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSnd hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  have hs2 : Definable2 A (fun _ u₂ => iterSnd A R (cSndA A u₂) = zeroA A) :=
    Definable2.of_right (Definable1.eq_const_right ((pa_definableFun1_iterSnd hPA R).comp
      (pa_definableFun1_cSnd hPA)))
  refine hs1.and (hs2.and ?_)
  refine definable2_exists_mem (List.finRange P) (fun pc _ => ?_)
  have hpc1 : Definable2 A (fun u₁ _ => cFstA A u₁ = ofNatA A pc.val) :=
    Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
  refine hpc1.and ?_
  have heqRegs : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, r1 i u₂ = r1 i u₁) :=
    definable2_forall_mem (List.finRange R) (fun i _ =>
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i)))
  cases hpi : prog pc with
  | halt => exact Definable2.eq_fun2 DefinableFun2.snd DefinableFun2.fst
  | jmp tgt =>
    have hpc2 : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A tgt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    exact hpc2.and heqRegs
  | inc k nxt =>
    have hpc2 : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A nxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hk : Definable2 A (fun u₁ u₂ => r1 k u₂ = succA A (r1 k u₁)) :=
      Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 k))
        (DefinableFun2.comp_left (DefinableFun1.succ.comp (hr1 k)))
    have hother : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) :=
      definable2_forall_mem (List.finRange R) (fun i _ =>
        (Definable2.const (i ≠ k)).imp
          (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
    exact hpc2.and (hk.and hother)
  | decNZ k zNxt nzNxt =>
    have hz : Definable2 A (fun u₁ _ => r1 k u₁ = zeroA A) :=
      Definable2.of_left (Definable1.eq_const_right (hr1 k))
    have hpcZ : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A zNxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hsucc : Definable2 A (fun u₁ u₂ => r1 k u₁ = succA A (r1 k u₂)) :=
      Definable2.eq_fun2 (DefinableFun2.comp_left (hr1 k))
        (DefinableFun2.comp_right (DefinableFun1.succ.comp (hr1 k)))
    have hpcNZ : Definable2 A (fun _ u₂ => cFstA A u₂ = ofNatA A nzNxt.val) :=
      Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    have hother : Definable2 A (fun u₁ u₂ => ∀ i ∈ List.finRange R, i ≠ k → r1 i u₂ = r1 i u₁) :=
      definable2_forall_mem (List.finRange R) (fun i _ =>
        (Definable2.const (i ≠ k)).imp
          (Definable2.eq_fun2 (DefinableFun2.comp_right (hr1 i)) (DefinableFun2.comp_left (hr1 i))))
    exact (hz.and (hpcZ.and heqRegs)).or (hsucc.and (hpcNZ.and hother))

omit hPA in
private def ArithRMHaltsCode (A : Type) [L_arith.Structure A] {R P : ℕ}
    (prog : RMProg R P) (u : A) : Prop :=
  ∃ s : ArithRMState A R P, u = encodeRMStateA A s ∧ ArithRMHalts A prog s

private theorem pa_definable1_arithRMHaltsCode {R P : ℕ} (prog : RMProg R P) :
    Definable1 A (ArithRMHaltsCode A prog) := by
  let fk : A → A := cFstA A
  let fa : A → A := fun w => cFstA A (cSndA A w)
  let fb : A → A := fun w => cSndA A (cSndA A w)
  have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
  have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  let betaF : A → A → A := fun w i => betaA A (fa w) (fb w) i
  have hbeta_eq : betaF = fun w i =>
    modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A i) (fb w))) := by
    funext w i
    simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  have hbetaF : DefinableFun2 A betaF := by
    rw [hbeta_eq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.comp_right DefinableFun1.succ)
          (DefinableFun2.comp_left hfb)))
  have hbetaS : DefinableFun2 A (fun w i => betaF w (succA A i)) := by
    have heq : (fun w i => betaF w (succA A i)) =
        fun w i => modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A (succA A i)) (fb w))) := by
      funext w i
      simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
      (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
        (DefinableFun2.app2 DefinableFun2.mul
          (DefinableFun2.comp_right (DefinableFun1.succ.comp DefinableFun1.succ))
          (DefinableFun2.comp_left hfb)))
  let haltPCs : List (Fin P) := (List.finRange P).filter fun pc =>
    match prog pc with | .halt => true | _ => false
  have hchar : ∀ u : A, ArithRMHaltsCode A prog u ↔
      (∃ s₀ : ArithRMState A R P, u = encodeRMStateA A s₀) ∧
      ∃ w : A,
        betaF w (zeroA A) = u ∧
        (∀ i : A, ltA A i (fk w) → ArithRMStepCode A prog (betaF w i) (betaF w (succA A i))) ∧
        iterSnd A R (cSndA A (betaF w (fk w))) = zeroA A ∧
        (∃ pc ∈ haltPCs, cFstA A (betaF w (fk w)) = ofNatA A pc.val) := by
    intro u
    constructor
    · rintro ⟨s₀, rfl, k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hpc⟩
      refine ⟨⟨s₀, rfl⟩, cPairA A k (cPairA A a b), ?_, ?_, ?_, ?_⟩
      · have hup1 := pa_cUnpair_cPair hPA k (cPairA A a b)
        have hup2 := pa_cUnpair_cPair hPA a b
        have ha : fa (cPairA A k (cPairA A a b)) = a := by
          simp [fa, cSndA, cFstA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).1]
        have hb : fb (cPairA A k (cPairA A a b)) = b := by
          simp [fb, cSndA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).2]
        simpa [betaF, ha, hb] using h0
      · have hup1 := pa_cUnpair_cPair hPA k (cPairA A a b)
        have hup2 := pa_cUnpair_cPair hPA a b
        have hkk : fk (cPairA A k (cPairA A a b)) = k := by
          simp [fk, cFstA, (Prod.ext_iff.mp hup1).1]
        have ha : fa (cPairA A k (cPairA A a b)) = a := by
          simp [fa, cSndA, cFstA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).1]
        have hb : fb (cPairA A k (cPairA A a b)) = b := by
          simp [fb, cSndA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).2]
        simpa [betaF, hkk, ha, hb] using hsteps
      · have hup1 := pa_cUnpair_cPair hPA k (cPairA A a b)
        have hup2 := pa_cUnpair_cPair hPA a b
        have hkk : fk (cPairA A k (cPairA A a b)) = k := by
          simp [fk, cFstA, (Prod.ext_iff.mp hup1).1]
        have ha : fa (cPairA A k (cPairA A a b)) = a := by
          simp [fa, cSndA, cFstA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).1]
        have hb : fb (cPairA A k (cPairA A a b)) = b := by
          simp [fb, cSndA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).2]
        have hbw : betaF (cPairA A k (cPairA A a b)) k = encodeRMStateA A sₖ := by
          simpa [betaF, ha, hb] using hk
        rw [hkk, hbw]
        exact ((pa_exists_encodeRMState_iff hPA (encodeRMStateA A sₖ)).mp ⟨sₖ, rfl⟩).2
      · have hup1 := pa_cUnpair_cPair hPA k (cPairA A a b)
        have hup2 := pa_cUnpair_cPair hPA a b
        have hkk : fk (cPairA A k (cPairA A a b)) = k := by
          simp [fk, cFstA, (Prod.ext_iff.mp hup1).1]
        have ha : fa (cPairA A k (cPairA A a b)) = a := by
          simp [fa, cSndA, cFstA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).1]
        have hb : fb (cPairA A k (cPairA A a b)) = b := by
          simp [fb, cSndA, (Prod.ext_iff.mp hup1).2, (Prod.ext_iff.mp hup2).2]
        have hbw : betaF (cPairA A k (cPairA A a b)) k = encodeRMStateA A sₖ := by
          simpa [betaF, ha, hb] using hk
        rw [hkk, hbw]
        refine ⟨sₖ.pc, ?_, by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA]⟩
        simp [haltPCs, hpc]
    · rintro ⟨⟨s₀, rfl⟩, w, h0, hsteps, hsnd, pc, hmem, hfst⟩
      have hpc : prog pc = .halt := by
        simp only [haltPCs, List.mem_filter, List.mem_finRange, true_and] at hmem
        cases hp : prog pc <;> simp [hp] at hmem; rfl
      have hsₖ_ex : ∃ sₖ : ArithRMState A R P, betaF w (fk w) = encodeRMStateA A sₖ ∧ sₖ.pc = pc :=
        by
        have hs' : (∃ sₖ : ArithRMState A R P, betaF w (fk w) = encodeRMStateA A sₖ) :=
          (pa_exists_encodeRMState_iff hPA _).mpr ⟨⟨pc, List.mem_finRange _, hfst⟩, hsnd⟩
        rcases hs' with ⟨sₖ, hsₖ⟩
        have hpc_eq : sₖ.pc = pc := by
          have heq := congrArg (cFstA A) hsₖ
          rw [hfst] at heq
          simp only [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA] at heq
          exact Fin.ext (pa_ofNat_inj hPA heq.symm)
        exact ⟨sₖ, hsₖ, hpc_eq⟩
      rcases hsₖ_ex with ⟨sₖ, hsₖ, hpc_eq⟩
      refine ⟨s₀, rfl, fk w, fa w, fb w, sₖ, ⟨h0, hsteps, hsₖ⟩, ?_⟩
      rwa [hpc_eq]
  refine Definable1.equiv (fun u => hchar u) ?_
  have h1 := pa_definable1_exists_encodeRMState hPA R P
  have hbeta0 : DefinableFun1 A (fun w => betaF w (zeroA A)) := by
    have heq : (fun w => betaF w (zeroA A)) =
        fun w => modA A (fa w) (addA A (ofNatA A 1) (mulA A (ofNatA A 1) (fb w))) := by
      funext w
      simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun1.app2 (pa_definableFun2_mod hPA) hfa
      (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
        (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 1)) hfb))
  have hbetak : DefinableFun1 A (fun w => betaF w (fk w)) := by
    have heq : (fun w => betaF w (fk w)) =
        fun w => modA A (fa w) (addA A (ofNatA A 1) (mulA A (succA A (fk w)) (fb w))) := by
      funext w
      simp [betaF, betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    rw [heq]
    exact DefinableFun1.app2 (pa_definableFun2_mod hPA) hfa
      (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
        (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp hfk) hfb))
  have hR0 : Definable2 A (fun u w => betaF w (zeroA A) = u) :=
    Definable2.eq_fun2 (DefinableFun2.comp_right hbeta0) DefinableFun2.fst
  have hRsteps : Definable2 A (fun _ w =>
      ∀ i : A, ltA A i (fk w) → ArithRMStepCode A prog (betaF w i) (betaF w (succA A i))) := by
    refine Definable2.of_right (Definable1.all ?_)
    have hlt : Definable2 A (fun w i => ltA A i (fk w)) :=
      Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)
    have hst : Definable2 A (fun w i => ArithRMStepCode A prog (betaF w i) (betaF w (succA A i))) :=
      Definable2.app2 (pa_definable2_arithRMStepCode hPA prog) hbetaF hbetaS
    exact hlt.imp hst
  have hRsnd : Definable2 A (fun _ w => iterSnd A R (cSndA A (betaF w (fk w))) = zeroA A) :=
    Definable2.of_right (Definable1.eq_const_right
      (((pa_definableFun1_iterSnd hPA R).comp (pa_definableFun1_cSnd hPA)).comp hbetak))
  have hRhlt : Definable2 A (fun _ w => ∃ pc ∈ haltPCs,
    cFstA A (betaF w (fk w)) = ofNatA A pc.val) :=
    Definable2.of_right (definable1_exists_mem haltPCs (fun pc _ =>
      Definable1.eq_const_right ((pa_definableFun1_cFst hPA).comp hbetak)))
  exact h1.and (Definable1.ex (hR0.and (hRsteps.and (hRsnd.and hRhlt))))

end RMDefinability

section RMTransfer

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem arithRMHalts_refl {R P : ℕ} (prog : RMProg R P)
    (s : ArithRMState A R P) (hp : prog s.pc = .halt) :
    ArithRMHalts A prog s := by
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (encodeRMStateA A s) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, s, ⟨h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩, hp⟩

private theorem arithRMHalts_of_step {R P : ℕ} (prog : RMProg R P)
    {s₀ s₁ : ArithRMState A R P} (hs : ArithRMStep A prog s₀ s₁) (hh : ArithRMHalts A prog s₁) :
    ArithRMHalts A prog s₀ := by
  rcases arithRMStep_single_step hPA prog hs with ⟨a₁, b₁, hr1⟩
  rcases hh with ⟨k₂, a₂, b₂, sₖ, hr2, hp⟩
  rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
  exact ⟨addA A (ofNatA A 1) k₂, a, b, sₖ, hr, hp⟩

omit hPA in
theorem arithRMHalts_congr_prog {R P : ℕ} (prog₁ prog₂ : RMProg R P)
    (heq : ∀ pc : Fin P, prog₁ pc = prog₂ pc) (s : ArithRMState A R P) :
    ArithRMHalts A prog₁ s ↔ ArithRMHalts A prog₂ s := by
  have hfun : prog₁ = prog₂ := funext heq
  subst hfun
  exact Iff.rfl

theorem arithRMHalts_perm_iff {R P : ℕ} (p inv : Fin R → Fin R)
    (hinv1 : (List.finRange R).all (fun r => inv (p r) == r) = true)
    (hinv2 : (List.finRange R).all (fun r => p (inv r) == r) = true)
    (prog : RMProg R P) (s : ArithRMState A R P) :
    ArithRMHalts A (fun pc => mapRMInstr p (prog pc)) ⟨s.pc, fun r => s.regs (inv r)⟩ ↔
      ArithRMHalts A prog s := by
  have hp1 : ∀ r, inv (p r) = r := by
    intro r; rw [List.all_eq_true] at hinv1; simpa using hinv1 r (List.mem_finRange r)
  have hp2 : ∀ r, p (inv r) = r := by
    intro r; rw [List.all_eq_true] at hinv2; simpa using hinv2 r (List.mem_finRange r)
  let permS : (Fin R → Fin R) → ArithRMState A R P → ArithRMState A R P :=
    fun fn st => ⟨st.pc, fun r => st.regs (fn r)⟩
  have hstep_fwd : ∀ (fn1 fn2 : Fin R → Fin R) (pr1 pr2 : RMProg R P),
      (∀ r, fn1 (fn2 r) = r) → (∀ r, fn2 (fn1 r) = r) →
      (∀ pc, pr1 pc = mapRMInstr fn2 (pr2 pc)) →
      ∀ s₁ s₂, ArithRMStep A pr2 s₁ s₂ → ArithRMStep A pr1 (permS fn1 s₁) (permS fn1 s₂) := by
    intro fn1 fn2 pr1 pr2 h12 h21 hpr s₁ s₂ hs
    unfold ArithRMStep at hs ⊢
    rw [hpr s₁.pc]
    cases hpi : pr2 s₁.pc with
    | halt =>
      simp only [hpi, mapRMInstr] at hs ⊢; subst hs; rfl
    | jmp tgt =>
      simp only [hpi, mapRMInstr] at hs ⊢; subst hs; rfl
    | inc k nxt =>
      simp only [hpi, mapRMInstr] at hs ⊢; subst hs
      dsimp only [permS]; congr 1; funext r
      by_cases hr : r = fn2 k
      · subst hr; simp [h12]
      · have hne : fn1 r ≠ k := fun h => hr ((h21 r).symm.trans (congrArg fn2 h))
        simp [hr, hne]
    | decNZ k zNxt nzNxt =>
      simp only [hpi, mapRMInstr] at hs ⊢
      rcases hs with ⟨hz, rfl⟩ | ⟨r', hsucc, rfl⟩
      · left; dsimp only [permS]; exact ⟨by simpa [h12] using hz, rfl⟩
      · right; dsimp only [permS]; refine ⟨r', by simpa [h12] using hsucc, ?_⟩
        congr 1; funext r
        by_cases hr : r = fn2 k
        · subst hr; simp [h12]
        · have hne : fn1 r ≠ k := fun h => hr ((h21 r).symm.trans (congrArg fn2 h))
          simp [hr, hne]
  have hdir : ∀ (fn1 fn2 : Fin R → Fin R) (pr1 pr2 : RMProg R P),
      (∀ r, fn1 (fn2 r) = r) → (∀ r, fn2 (fn1 r) = r) →
      (∀ pc, pr1 pc = mapRMInstr fn2 (pr2 pc)) →
      ∀ st, ArithRMHalts A pr2 st → ArithRMHalts A pr1 (permS fn1 st) := by
    intro fn1 fn2 pr1 pr2 h12 h21 hpr st ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
    let PermRel : A → A → Prop := fun u u' =>
      iterSnd A R (cSndA A u) = zeroA A ∧
      iterSnd A R (cSndA A u') = zeroA A ∧
      cFstA A u' = cFstA A u ∧
      ∀ r ∈ List.finRange R, unpackFinA A R (cSndA A u') r = unpackFinA A R (cSndA A u) (fn1 r)
    have hPermRel_def : Definable2 A PermRel := by
      have h1 : Definable2 A (fun u _ => iterSnd A R (cSndA A u) = zeroA A) :=
        Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSnd hPA R).comp
          (pa_definableFun1_cSnd hPA)))
      have h2 : Definable2 A (fun _ u' => iterSnd A R (cSndA A u') = zeroA A) :=
        Definable2.of_right (Definable1.eq_const_right ((pa_definableFun1_iterSnd hPA R).comp
          (pa_definableFun1_cSnd hPA)))
      have h3 : Definable2 A (fun u u' => cFstA A u' = cFstA A u) :=
        Definable2.eq_fun2 (DefinableFun2.comp_right (pa_definableFun1_cFst hPA))
          (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
      have h4 : Definable2 A (fun u u' =>
          ∀ r ∈ List.finRange R,
            unpackFinA A R (cSndA A u') r = unpackFinA A R (cSndA A u) (fn1 r)) :=
        definable2_forall_mem (List.finRange R) (fun r _ =>
          Definable2.eq_fun2
            (DefinableFun2.comp_right ((pa_definableFun1_unpackFin hPA r).comp
              (pa_definableFun1_cSnd hPA)))
            (DefinableFun2.comp_left ((pa_definableFun1_unpackFin hPA (fn1 r)).comp
              (pa_definableFun1_cSnd hPA))))
      exact h1.and (h2.and (h3.and h4))
    have hPermRel_spec : ∀ st₁ : ArithRMState A R P,
        PermRel (encodeRMStateA A st₁) (encodeRMStateA A (permS fn1 st₁)) := fun st₁ => by
      have hs1 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A st₁)).mp ⟨st₁, rfl⟩
      have hs2 := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A (permS fn1 st₁))).mp
        ⟨permS fn1 st₁, rfl⟩
      refine ⟨hs1.2, hs2.2, by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA, permS],
        fun r _ => ?_⟩
      simp [encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA, permS]
    have hPermRel_uniq : ∀ (st₁ : ArithRMState A R P) (u' : A),
        PermRel (encodeRMStateA A st₁) u' → u' = encodeRMStateA A (permS fn1 st₁) := by
      rintro st₁ u' ⟨_, hs2, hpc, hregs⟩
      have hpack : cSndA A u' = packFinA A (unpackFinA A R (cSndA A u')) :=
        (pa_packFin_unpackFin_iff hPA _).mpr hs2
      have hrf : unpackFinA A R (cSndA A u') = (permS fn1 st₁).regs := by
        funext r
        have hr := hregs r (List.mem_finRange r)
        simpa [encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA,
          permS] using hr
      have hpc' : cFstA A u' = ofNatA A (permS fn1 st₁).pc.val := by
        simpa [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA, permS] using hpc
      calc u' = cPairA A (cFstA A u') (cSndA A u') := (pa_cPair_cUnpair hPA u').symm
        _ = cPairA A (ofNatA A (permS fn1 st₁).pc.val) (packFinA A (permS fn1 st₁).regs) := by
          rw [hpc', hpack, hrf]
    let P_perm : A → Prop := fun d =>
      ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cFstA A (cSndA A w) →
        PermRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w)) →
        ArithRMHaltsCode A pr1 (cSndA A (cSndA A w))
    have hP_def : Definable1 A P_perm := by
      refine Definable1.all ?_
      have fi : DefinableFun1 A (cFstA A) := pa_definableFun1_cFst hPA
      have fu : DefinableFun1 A (fun w => cFstA A (cSndA A w)) :=
        (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
      have fu' : DefinableFun1 A (fun w => cSndA A (cSndA A w)) :=
        (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
      have hbeta_eq : (fun w => betaA A a b (cFstA A w)) =
          fun w => modA A a (addA A (ofNatA A 1) (mulA A (succA A (cFstA A w)) b)) := by
        funext w; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) := by
        rw [hbeta_eq]
        exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
          (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
            (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp fi)
              (DefinableFun1.const b)))
      have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
        Definable2.eq_fun2
          (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
          (DefinableFun2.const k)
      have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cFstA A (cSndA A w)) :=
        Definable2.of_right (Definable1.eq_funs hbeta1 fu)
      have h3 : Definable2 A (fun _ w => PermRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w))) :=
        Definable2.of_right (Definable1.comp2 hPermRel_def fu fu')
      have h4 : Definable2 A (fun _ w => ArithRMHaltsCode A pr1 (cSndA A (cSndA A w))) :=
        Definable2.of_right (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA pr1) fu')
      exact h1.imp (h2.imp (h3.imp h4))
    have hall : ∀ d : A, P_perm d := by
      refine pa_induction hPA hP_def ?_ ?_
      · intro w hi hbw hpr_rel
        have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hi
        rw [hik, hk] at hbw
        have hu' : cSndA A (cSndA A w) = encodeRMStateA A (permS fn1 sₖ) :=
          hPermRel_uniq sₖ _ (hbw ▸ hpr_rel)
        rw [hu']
        refine ⟨permS fn1 sₖ, rfl, arithRMHalts_refl hPA pr1 _ ?_⟩
        rw [hpr sₖ.pc, hhalt]; rfl
      · intro d ih w hid hbw hpr_rel
        have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [pa_add_succ hPA] using hid⟩
        rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
        have hs1_eq : cFstA A (cSndA A w) = encodeRMStateA A s₁ := hbw.symm.trans h1
        have hu' : cSndA A (cSndA A w) = encodeRMStateA A (permS fn1 s₁) :=
          hPermRel_uniq s₁ _ (hs1_eq ▸ hpr_rel)
        let w' := cPairA A (succA A (cFstA A w))
          (cPairA A (encodeRMStateA A s₂) (encodeRMStateA A (permS fn1 s₂)))
        have hw'1 : cFstA A w' = succA A (cFstA A w) := by simp [w', cFstA, pa_cUnpair_cPair hPA]
        have hw'2 : cFstA A (cSndA A w') = encodeRMStateA A s₂ := by
          simp [w', cFstA, cSndA, pa_cUnpair_cPair hPA]
        have hw'3 : cSndA A (cSndA A w') = encodeRMStateA A (permS fn1 s₂) := by
          simp [w', cSndA, pa_cUnpair_cPair hPA]
        have hid' : addA A (cFstA A w') d = k := by
          rw [hw'1, pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
        have hh2 : ArithRMHaltsCode A pr1 (encodeRMStateA A (permS fn1 s₂)) := by
          simpa [hw'3] using ih w' hid' (by rw [hw'1, h2, hw'2])
            (by rw [hw'2, hw'3]; exact hPermRel_spec s₂)
        rcases hh2 with ⟨s₂', hs2'eq, hh2'⟩
        have hs2_inj := pa_encodeRMState_inj hPA hs2'eq
        subst hs2_inj
        rw [hu']
        exact ⟨permS fn1 s₁, rfl, arithRMHalts_of_step hPA pr1
          (hstep_fwd fn1 fn2 pr1 pr2 h12 h21 hpr s₁ s₂ hst12) hh2'⟩
    let w0 := cPairA A (zeroA A) (cPairA A (encodeRMStateA A st) (encodeRMStateA A (permS fn1 st)))
    have hh0 : ArithRMHaltsCode A pr1 (encodeRMStateA A (permS fn1 st)) := by
      simpa [w0, cFstA, cSndA, pa_cUnpair_cPair hPA] using
        hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
          (by simp [w0, cFstA, cSndA, pa_cUnpair_cPair hPA, h0])
          (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact hPermRel_spec st)
    rcases hh0 with ⟨s0', hs0eq, hh0'⟩
    rw [pa_encodeRMState_inj hPA hs0eq]
    exact hh0'
  constructor
  · intro hh
    have hmap : ∀ pc : Fin P, prog pc = mapRMInstr inv ((fun pc => mapRMInstr p (prog pc)) pc) := by
      intro pc
      dsimp only
      cases prog pc <;> simp [mapRMInstr, hp1]
    have hback := hdir p inv prog (fun pc => mapRMInstr p (prog pc)) hp2 hp1 hmap
      ⟨s.pc, fun r => s.regs (inv r)⟩ hh
    have hst_eq : permS p ⟨s.pc, fun r => s.regs (inv r)⟩ = s := by
      simp only [permS, hp1]
    rwa [hst_eq] at hback
  · exact hdir inv p (fun pc => mapRMInstr p (prog pc)) prog hp1 hp2 (fun _ => rfl) s

theorem arithRMHalts_bypass_fwd {R P : ℕ} (prog prog' : RMProg R P)
    (hb : ∀ pc : Fin P, isBypassStep prog prog' pc = true) (s₀ : ArithRMState A R P)
    (hh : ArithRMHalts A prog s₀) :
    ArithRMHalts A prog' s₀ := by
  have hb' : ∀ pc : Fin P, prog' pc = prog pc ∨
      ∃ i : Fin P, prog pc = .jmp i ∧ prog' pc = prog i ∧ (∀ tgt, prog i ≠ .jmp tgt) := by
    intro pc
    have hpc := hb pc
    unfold isBypassStep at hpc
    simp only [Bool.or_eq_true, beq_iff_eq] at hpc
    rcases hpc with hEq | hJmp
    · exact Or.inl hEq
    · right
      cases hp : prog pc with
      | jmp i =>
        simp only [hp] at hJmp
        cases hi : prog i with
        | jmp tgt => simp [hi] at hJmp
        | inc _ _ =>
          simp only [hi, beq_iff_eq] at hJmp; exact ⟨i, rfl, hJmp.trans hi.symm,
            fun _ h => by rw [hi] at h; cases h⟩
        | decNZ _ _ _ =>
          simp only [hi, beq_iff_eq] at hJmp; exact ⟨i, rfl, hJmp.trans hi.symm,
            fun _ h => by rw [hi] at h; cases h⟩
        | halt =>
          simp only [hi, beq_iff_eq] at hJmp; exact ⟨i, rfl, hJmp.trans hi.symm,
            fun _ h => by rw [hi] at h; cases h⟩
      | inc _ _ => simp [hp] at hJmp
      | decNZ _ _ _ => simp [hp] at hJmp
      | halt => simp [hp] at hJmp
  rcases hh with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let P_bp : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cSndA A w →
      ArithRMHaltsCode A prog' (cSndA A w)
  have hP_def : Definable1 A P_bp := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := pa_definableFun1_cSnd hPA
    have hbeta_eq : (fun w => betaA A a b (cFstA A w)) =
        fun w => modA A a (addA A (ofNatA A 1) (mulA A (succA A (cFstA A w)) b)) := by
      funext w; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) := by
      rw [hbeta_eq]
      exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
        (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
          (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp fi)
            (DefinableFun1.const b)))
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cSndA A w) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => ArithRMHaltsCode A prog' (cSndA A w)) :=
      Definable2.of_right (Definable1.comp_fun (pa_definable1_arithRMHaltsCode hPA prog') fu)
    exact h1.imp (h2.imp h3)
  have hall : ∀ d : A, P_bp d := by
    refine pa_strong_induction hPA hP_def ?_
    intro d ih w hid hbw
    rcases pa_cases hPA d with rfl | ⟨d', rfl⟩
    · have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hid
      rw [hik, hk] at hbw
      rw [← hbw]
      refine ⟨sₖ, rfl, arithRMHalts_refl hPA prog' sₖ ?_⟩
      rcases hb' sₖ.pc with hEq | ⟨_, hpi, _, _⟩
      · exact hEq.trans hhalt
      · rw [hpi] at hhalt; cases hhalt
    · have hilt : ltA A (cFstA A w) k := ⟨d', by simpa [pa_add_succ hPA] using hid⟩
      rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
      have hu_eq : cSndA A w = encodeRMStateA A s₁ := hbw.symm.trans h1
      rw [hu_eq]
      rcases hb' s₁.pc with hEq | ⟨j, hjmp, hbp, hnj⟩
      · cases hpi : prog s₁.pc with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_refl hPA prog' s₁ (hEq.trans hpi)⟩
        | _ =>
          have hst' : ArithRMStep A prog' s₁ s₂ := by
            unfold ArithRMStep at hst12 ⊢
            rwa [hEq]
          let w' := cPairA A (succA A (cFstA A w)) (encodeRMStateA A s₂)
          have hd'_lt : ltA A d' (succA A d') := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
          have hid' : addA A (cFstA A w') d' = k := by
            simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← pa_add_succ hPA]
            exact hid
          have hbw' : betaA A a b (cFstA A w') = cSndA A w' := by
            simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
          rcases ih d' hd'_lt w' hid' hbw' with ⟨s₂', hs2eq, hh2⟩
          simp only [w', cSndA, pa_cUnpair_cPair hPA] at hs2eq
          rw [← pa_encodeRMState_inj hPA hs2eq] at hh2
          exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog' hst' hh2⟩
      · have hs2_eq : s₂ = ⟨j, s₁.regs⟩ := by
          unfold ArithRMStep at hst12
          rw [hjmp] at hst12
          exact hst12
        cases hpj : prog j with
        | halt =>
          exact ⟨s₁, rfl, arithRMHalts_refl hPA prog' s₁ (hbp.trans hpj)⟩
        | jmp tgt => exact absurd hpj (hnj tgt)
        | _ =>
          have hd'_ne : d' ≠ zeroA A := by
            intro hd0
            rw [hd0] at hid
            have hsk_i : succA A (cFstA A w) = k := by
              simpa [pa_add_succ hPA, pa_add_zero hPA] using hid
            rw [hsk_i, hk] at h2
            have hs2_k := pa_encodeRMState_inj hPA h2
            rw [hs2_k, hs2_eq] at hhalt
            rw [hhalt] at hpj; cases hpj
          rcases pa_cases hPA d' with rfl | ⟨d'', rfl⟩
          · exact absurd rfl hd'_ne
          · have hi1_lt : ltA A (succA A (cFstA A w)) k := by
              refine ⟨d'', ?_⟩
              simpa [pa_succ_add hPA, pa_add_succ hPA] using hid
            rcases hsteps (succA A (cFstA A w)) hi1_lt with ⟨s₂', s₃, h2', h3', hst23⟩
            have hs2'_eq : s₂' = s₂ := pa_encodeRMState_inj hPA (h2'.symm.trans h2)
            subst hs2'_eq
            have hst13 : ArithRMStep A prog' s₁ s₃ := by
              unfold ArithRMStep at hst23 ⊢
              rw [hbp]
              rw [hs2_eq] at hst23
              dsimp only at hst23
              rw [hpj] at hst23 ⊢
              exact hst23
            let w'' := cPairA A (succA A (succA A (cFstA A w))) (encodeRMStateA A s₃)
            have hd''_lt : ltA A d'' (succA A (succA A d'')) :=
              ⟨ofNatA A 1, by rw [pa_ofNat_succ, pa_ofNat_zero, pa_add_succ hPA, pa_add_succ hPA,
                pa_add_zero hPA]⟩
            have hid'' : addA A (cFstA A w'') d'' = k := by
              simp only [w'', cFstA, pa_cUnpair_cPair hPA]
              rw [pa_succ_add hPA, pa_succ_add hPA, ← pa_add_succ hPA, ← pa_add_succ hPA]
              exact hid
            have hbw'' : betaA A a b (cFstA A w'') = cSndA A w'' := by
              simp only [w'', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h3'
            rcases ih d'' hd''_lt w'' hid'' hbw'' with ⟨s₃', hs3eq, hh3⟩
            simp only [w'', cSndA, pa_cUnpair_cPair hPA] at hs3eq
            rw [← pa_encodeRMState_inj hPA hs3eq] at hh3
            exact ⟨s₁, rfl, arithRMHalts_of_step hPA prog' hst13 hh3⟩
  let w0 := cPairA A (zeroA A) (encodeRMStateA A s₀)
  rcases hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h0) with ⟨s0', hs0eq, hh0⟩
  simp only [w0, cSndA, pa_cUnpair_cPair hPA] at hs0eq
  rw [pa_encodeRMState_inj hPA hs0eq]
  exact hh0

omit hPA in
private theorem rmStep_arithRMStep {R P : ℕ} (prog : RMProg R P) {s₁ s₂ : RMState R P}
    (h : rmStep prog s₁ = some s₂) :
    ArithRMStep A prog (ArithRMState.ofNat A s₁) (ArithRMState.ofNat A s₂) := by
  unfold rmStep at h
  unfold ArithRMStep ArithRMState.ofNat
  dsimp only
  cases hpi : prog s₁.pc with
  | halt => simp [hpi] at h
  | jmp tgt => simp only [hpi, Option.some.injEq] at h; subst h; rfl
  | inc k nxt =>
    simp only [hpi, Option.some.injEq] at h; subst h
    congr 1; funext r
    by_cases hr : r = k
    · subst hr; simp [updateReg, pa_ofNat_succ]
    · simp [updateReg, hr]
  | decNZ k zNxt nzNxt =>
    simp only [hpi] at h
    cases hk : s₁.regs k with
    | zero =>
      simp only [hk, Option.some.injEq] at h; subst h
      left; exact ⟨by simp [hk, ofNat_zero_eq], rfl⟩
    | succ r' =>
      simp only [hk, Option.some.injEq] at h; subst h
      right; refine ⟨ofNatA A r', by simp [hk, pa_ofNat_succ], ?_⟩
      congr 1; funext r
      by_cases hr : r = k
      · subst hr; simp [updateReg]
      · simp [updateReg, hr]

private theorem rmSteps_arithRMReaches {R P : ℕ} (prog : RMProg R P) :
    ∀ {k : ℕ} {s₁ s₂ : RMState R P},
      rmSteps prog k s₁ = some s₂ →
      ∃ a b : A, ArithRMReaches A prog (ofNatA A k) a b
        (ArithRMState.ofNat A s₁) (ArithRMState.ofNat A s₂)
  | 0, s₁, s₂, h => by
    simp only [rmSteps, Option.some.injEq] at h; subst h
    rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
        (encodeRMStateA A (ArithRMState.ofNat A s₁)) with ⟨a, b, _, h0⟩
    exact ⟨a, b, h0, fun i hi => False.elim (pa_not_lt_zero hPA i hi), h0⟩
  | k + 1, s₁, s₂, h => by
    unfold rmSteps at h
    cases hs : rmStep prog s₁ with
    | none => simp [hs] at h
    | some sm =>
      simp only [hs] at h
      rcases arithRMStep_single_step hPA prog (rmStep_arithRMStep prog hs) with ⟨a₁, b₁, hr1⟩
      rcases rmSteps_arithRMReaches prog h with ⟨a₂, b₂, hr2⟩
      rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
      exact ⟨a, b, by simpa [Nat.add_comm 1 k, pa_ofNat_add hPA] using hr⟩

theorem arithRMHalts_of_rmStepsEq {R P : ℕ} {prog : RMProg R P} {k : ℕ} {s₁ s₂ : RMState R P}
    (h : ((rmSteps prog k s₁).map (rmStateEq · s₂)).getD false = true)
    (hh : ArithRMHalts A prog (ArithRMState.ofNat A s₂)) :
    ArithRMHalts A prog (ArithRMState.ofNat A s₁) := by
  cases hrs : rmSteps prog k s₁ with
  | none => simp [hrs] at h
  | some sm =>
    simp only [hrs, Option.map_some, Option.getD_some] at h
    rw [eq_of_rmStateEq h] at hrs
    rcases rmSteps_arithRMReaches hPA prog hrs with ⟨a₁, b₁, hr1⟩
    rcases hh with ⟨k₂, a₂, b₂, sₖ, hr2, hp⟩
    rcases arithRMReaches_trans hPA prog hr1 hr2 with ⟨a, b, hr⟩
    exact ⟨addA A (ofNatA A k) k₂, a, b, sₖ, hr, hp⟩

end RMTransfer

end ArithRM

section ArithSim

open LeftShiftArithHW

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- Canonical arithmetic encoding of a `LeftShiftArithHW` frame in `A ⊨ PA`. -/
noncomputable def frameCodeA (A : Type) [L_arith.Structure A] {N R P : ℕ}
    (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (s : ArithRMState A R P) (n : A) : A :=
  winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc)) (!((sitePath s.pc).headD false))
    (hw.homeGuard ++ ρ)
    (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
    (zeroA A)

theorem frameCodeA_ofNat {N R P : ℕ} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (base : ℤ) (ρ : List Bool)
    (s : RMState R P) (n : ℕ) :
    ofNatA A (zConfigToNat (hw.frameZConfig sitePath base ρ s.pc s.regs n)) =
      frameCodeA A hw sitePath ρ (ArithRMState.ofNat A s) (ofNatA A n) := by
  unfold frameZConfig frameCodeA winCfgA zConfigToNat ArithRMState.ofNat
  dsimp only
  simp only [stateToNat, ← pa_ofNat_cPair hPA]
  congr 2
  · rw [← ofNat_zero_eq (A := A), ← bitsToNat_nil,
      show (List.ofFn fun r => ofNatA A (s.regs r)) = (List.ofFn s.regs).map (ofNatA A) from
        (List.map_ofFn).symm,
      fileCodeA_ofNat hPA, pa_ofNat_mul hPA,
      show 4 * bitsToNat (fileN (List.ofFn s.regs) []) =
        bitsToNat ([false, false] ++ fileN (List.ofFn s.regs) []) from by
        rw [bitsToNat_append]; simp [bitsToNat_cons],
      onesCodeA_ofNat hPA, listCodeA_ofNat hPA, ← bitsToNat_append,
      listCodeA_ofNat hPA, ← bitsToNat_append]
    simp only [List.append_assoc]
  · congr 1
    rw [← ofNat_zero_eq (A := A), listCodeA_ofNat hPA, Nat.mul_zero, Nat.add_zero]

private theorem arith_frame_to_gate {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool) {pc : Fin P}
    {qG : Fin N} {cRest : Bool} {rsRest : List Bool}
    (hch1 : M.trans qG true = Transition.go true .L qG)
    (hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath pc)) (treeWinR hw.homeGuard (sitePath pc)) =
      some (qG, [], true :: cRest :: rsRest))
    (regs : Fin R → A) (n : A) :
    ArithReach A M
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++
          ρ) (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs) (zeroA A))))
        (zeroA A))
      (cfgRC A qG (mulA A (ofNatA A 2) (fileCodeA A (List.ofFn regs) (zeroA A)))
        (mulA A (ofNatA A 2) (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ
          (zeroA A)))))) := by
  set F := fileCodeA A (List.ofFn regs) (zeroA A)
  set Lbody := onesCodeA A n (mulA A (ofNatA A 4) F)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have htw := twRun1_arithSound hPA M Lbody Rrho atGate f hrunG
  have htw_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
      hw.homeGuard Lbody Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++ ρ) Lbody (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  have htw_rhs : winCfgA A qG [] true (cRest :: rsRest) Lbody Rrho =
      cfgRC A qG Lbody (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rwin)) := by
    rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]
    rfl
  rw [htw_eq, htw_rhs] at htw
  have hscan := arith_scanLeft_ones hPA M qG hch1 n (mulA A (ofNatA A 4) F) Rwin
  have h4F :
    mulA A (ofNatA A 4) F = addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) F)) := by
    rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
  have hs_last : ArithStepA A M
      (cfgRC A qG (mulA A (ofNatA A 4) F) (onesCodeA A n (addA A (ofNatA A 1)
        (mulA A (ofNatA A 2) Rwin))))
      (cfgRC A qG (mulA A (ofNatA A 2) F)
        (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))) := by
    rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA, h4F]
    have hst := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
      (L' := mulA A (ofNatA A 2) F) (R := onesCodeA A n Rwin) hch1
    simpa [ofNat_zero_eq, pa_zero_add hPA, onesCodeA_succ_left hPA] using hst
  exact arithReach_trans hPA htw (arithReach_trans hPA hscan (arithReach_single hPA hs_last))

private theorem arith_winReturn_readSuccess {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (hreadS1 : M.trans hw.readSuccess true = Transition.go true .R hw.readSuccess)
    {cRest : Bool} {rsRest : List Bool} {tgt : Fin P}
    (hrunR : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) =
      some (hw.root, treeWinL hw.winWidth (sitePath tgt), treeWinR hw.homeGuard (sitePath tgt)))
    (regs' : Fin R → A) (n : A) :
    ArithReach A M
      (cfgRC A hw.readSuccess
        (addA A (ofNatA A 1) (mulA A (ofNatA A 8) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))))
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A (succA A n) (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (zeroA A)) := by
  set F' := fileCodeA A (List.ofFn regs') (zeroA A)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have hD := arith_scanRight_ones hPA M hw.readSuccess hreadS1 (succA A n)
    (addA A (ofNatA A 1) (mulA A (ofNatA A 8) F')) Rwin
  have hL_eq : onesCodeA A (succA A n) (addA A (ofNatA A 1) (mulA A (ofNatA A 8) F')) =
      listCodeA A [true] (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) := by
    have h8 : mulA A (ofNatA A 8) F' = mulA A (ofNatA A 2) (mulA A (ofNatA A 4) F') := by
      rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
    rw [h8, onesCodeA_succ_left hPA, ← onesCodeA_succ_right hPA, listCodeA_cons hPA,
      listCodeA_nil hPA]
    simp
  rw [hL_eq] at hD
  have hE := twRun_arithSound hPA M
    (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) Rrho hw.atRoot f hrunR
  rw [winCfgA_eq_cfgRC hPA] at hE
  have hE_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
      hw.homeGuard (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ) (onesCodeA A (succA A n) (mulA A (ofNatA A 4) F')) (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  rw [hE_eq] at hE
  exact arithReach_trans hPA hD hE

private theorem arith_winReturn_readZero {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool)
    (hreadZ1 : M.trans hw.readZero true = Transition.go true .R hw.readZero)
    {cRest : Bool} {rsRest : List Bool} {tgt : Fin P}
    (hrunR : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) =
      some (hw.root, treeWinL hw.winWidth (sitePath tgt), treeWinR hw.homeGuard (sitePath tgt)))
    (regs' : Fin R → A) (n : A) :
    ArithReach A M
      (cfgRC A hw.readZero
        (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A)))
        (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A)))))
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs') (zeroA A))))
        (zeroA A)) := by
  set F' := fileCodeA A (List.ofFn regs') (zeroA A)
  set Rrho := listCodeA A ρ (zeroA A)
  set Rwin := listCodeA A (cRest :: rsRest) Rrho
  have hD := arith_scanRight_ones hPA M hw.readZero hreadZ1 (succA A n)
    (mulA A (ofNatA A 4) F') Rwin
  have hL_eq : onesCodeA A (succA A n) (mulA A (ofNatA A 4) F') =
      listCodeA A [true] (onesCodeA A n (mulA A (ofNatA A 4) F')) := by
    rw [onesCodeA_succ_left hPA, listCodeA_cons hPA, listCodeA_nil hPA]
    rfl
  rw [hL_eq] at hD
  have hE := twRun_arithSound hPA M
    (onesCodeA A n (mulA A (ofNatA A 4) F')) Rrho hw.atRoot f hrunR
  rw [winCfgA_eq_cfgRC hPA] at hE
  have hE_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
      hw.homeGuard (onesCodeA A n (mulA A (ofNatA A 4) F')) Rrho =
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath tgt)) (!((sitePath tgt).headD false))
        (hw.homeGuard ++ ρ) (onesCodeA A n (mulA A (ofNatA A 4) F')) (zeroA A) := by
    unfold winCfgA; rw [listCodeA_append hPA]
  rw [hE_eq] at hE
  exact arithReach_trans hPA hD hE

omit hPA in
private theorem twRun1_atRoot_q {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have hstop_at : ∀ f0 q0 wl0 wr0, twRun M hw.atRoot f0 q0 wl0 wr0 = some (qOut, wl', wr') →
      hw.atRoot qOut wl' = true := by
    intro f0
    induction f0 with
    | zero => intro _ _ _ h; simp [twRun] at h
    | succ f0 ih =>
      intro q0 wl0 wr0 h
      unfold twRun at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact hs
      · cases hst0 : twStep M q0 wl0 wr0 with
        | none => simp [hst0] at h
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at h
          | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
  unfold twRun1 at hrun
  cases hst0 : twStep M q wl wr with
  | none => simp [hst0] at hrun
  | some res0 =>
    rcases res0 with ⟨oq, w1, r1⟩
    cases oq with
    | none => simp [hst0] at hrun
    | some q1 =>
      simp only [hst0] at hrun
      have hat := hstop_at f q1 w1 r1 hrun
      simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
      exact hat.1

omit hPA in
private theorem twRun_atRoot_q {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun M hw.atRoot f q wl wr = some (qOut, wl', wr')) :
    qOut = hw.root := by
  have haux : ∀ f0 q1 wl1 wr1, twRun M hw.atRoot f0 q1 wl1 wr1 = some (qOut, wl', wr') →
      hw.atRoot qOut wl' = true := by
    intro f0
    induction f0 with
    | zero => intro _ _ _ h; simp [twRun] at h
    | succ f0 ih =>
      intro q1 wl1 wr1 h
      unfold twRun at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact hs
      · cases hst0 : twStep M q1 wl1 wr1 with
        | none => simp [hst0] at h
        | some res0 =>
          rcases res0 with ⟨oq, w2, r2⟩
          cases oq with
          | none => simp [hst0] at h
          | some q2 => simp only [hst0] at h; exact ih q2 w2 r2 h
  have hat := haux f q wl wr hrun
  simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
  exact hat.1

omit hPA in
private theorem twRun1_atGate_wl {N : ℕ} (M : TM N) (f : ℕ)
    {q qOut : Fin N} {wl wr wl' wr' : List Bool}
    (hrun : twRun1 M atGate f q wl wr = some (qOut, wl', wr')) :
    wl' = [] := by
  have hstop_at : ∀ f0 q0 wl0 wr0, twRun M atGate f0 q0 wl0 wr0 = some (qOut, wl', wr') →
      atGate qOut wl' = true := by
    intro f0
    induction f0 with
    | zero => intro _ _ _ h; simp [twRun] at h
    | succ f0 ih =>
      intro q0 wl0 wr0 h
      unfold twRun at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩; exact hs
      · cases hst0 : twStep M q0 wl0 wr0 with
        | none => simp [hst0] at h
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at h
          | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
  unfold twRun1 at hrun
  cases hst0 : twStep M q wl wr with
  | none => simp [hst0] at hrun
  | some res0 =>
    rcases res0 with ⟨oq, w1, r1⟩
    cases oq with
    | none => simp [hst0] at hrun
    | some q1 =>
      simp only [hst0] at hrun
      have hat := hstop_at f q1 w1 r1 hrun
      simpa [atGate, List.isEmpty_iff] using hat

private theorem arith_chain_entry {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (sitePath : Fin P → List Bool) (ρ : List Bool) (pc : Fin P)
    (chain : ℕ → Fin N) (chain0 : Fin N) (hch0 : chain 0 = chain0)
    (hstep0 : ∀ j,
      1 ≤ j → j ≤ R + 1 → M.trans (chain j) false = Transition.go false .L (chain (j - 1)))
    (hstep1 : ∀ j, 1 ≤ j → j ≤ R + 1 → M.trans (chain j) true = Transition.go true .L (chain j))
    (kReg : Fin R) {cRest : Bool} {rsRest : List Bool}
    (hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath pc)) (treeWinR hw.homeGuard (sitePath pc)) =
      some (chain (kReg.val + 2), [], true :: cRest :: rsRest))
    (regs : Fin R → A) (n : A) :
    ArithReach A M
      (winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++
          ρ) (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn regs) (zeroA A))))
        (zeroA A))
      (cfgRC A chain0
        (onesCodeA A (regs kReg) (mulA A (ofNatA A 2) (fileCodeA A (regSuffixA regs kReg)
          (zeroA A))))
        (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
          (revFileCodeA A (regPrefixA regs kReg)
            (mulA A (ofNatA A 4) (onesCodeA A (succA A n) (listCodeA A (cRest :: rsRest)
              (listCodeA A ρ (zeroA A))))))))) := by
  let pre := regPrefixA regs kReg
  let post := regSuffixA regs kReg
  let v := regs kReg
  have hpre_len : pre.length = kReg.val := regPrefixA_length regs kReg
  have hsplit := ofFn_splitA regs kReg
  have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
  have htop1 := hstep1 (kReg.val + 2) (by omega) hk_bound
  have htop0 := hstep0 (kReg.val + 2) (by omega) hk_bound
  have hA_B1 := arith_frame_to_gate hPA M hw f sitePath ρ htop1 hrunG regs n
  set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
  set Fpost := fileCodeA A post (zeroA A)
  set Ltail := onesCodeA A v (mulA A (ofNatA A 2) Fpost)
  have hfile_split : fileCodeA A (List.ofFn regs) (zeroA A) =
      fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)) := by
    rw [hsplit, fileCodeA_append, fileCodeA_append, fileCodeA, fileCodeA, onesCodeA_succ_left hPA]
  have hB2 : ArithStepA A M
      (cfgRC A (chain (kReg.val + 2)) (mulA A (ofNatA A 2) (fileCodeA A (List.ofFn regs) (zeroA A)))
        (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))
      (cfgRC A (chain (pre.length + 1))
        (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)))
        (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)))) := by
    rw [hfile_split]
    have hL0 :
      mulA A (ofNatA A 2) (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail))) =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2)
          (fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)))) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin) =
        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin)) :=
      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
    rw [hL0, hR0]
    have hst := arithStepA_cfgRC_L hPA (b := false) (c := false) (w := false)
      (L' := fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Ltail)))
      (R := onesCodeA A (succA A n) Rwin) htop0
    have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
    rw [hsub] at hst
    simpa [ofNat_zero_eq, pa_zero_add hPA] using hst
  have hB3 := arith_chainScan hPA M chain (R + 1) hstep0 hstep1 pre (by omega) true Ltail
    (mulA A (ofNatA A 2) (onesCodeA A (succA A n) Rwin))
  rw [pa_two_mul_two hPA] at hB2
  rw [hch0, pa_two_mul_two hPA] at hB3
  rw [show (if true = true then 1 else 0) = 1 from rfl] at hB3
  exact arithReach_trans hPA hA_B1 (arithReach_trans hPA (arithReach_single hPA hB2) hB3)

/-- **Halting soundness for `.halt` sites inside any `A ⊨ PA`**. -/
theorem arith_rmHalt_sound {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s : ArithRMState A R P} (hlive : live s.pc = true) (hhalt : prog s.pc = .halt) (n : A) :
    ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s n) := by
  have hls := hsites s.pc
  simp only [checkLiveSite, hlive, ↓reduceIte, Bool.and_eq_true, checkTreeSite, hhalt] at hls
  have hh := twRunHalt_arithSound hPA M
    (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
    (listCodeA A ρ (zeroA A)) f hls.2
  have hh_eq :
    winCfgA A hw.root (treeWinL hw.winWidth (sitePath s.pc)) (!((sitePath s.pc).headD false))
      hw.homeGuard (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
      (listCodeA A ρ (zeroA A)) = frameCodeA A hw sitePath ρ s n := by
    unfold frameCodeA winCfgA; rw [listCodeA_append hPA]
  rwa [hh_eq] at hh

/-- **Single-step simulation of `ArithRMStep` inside any `A ⊨ PA`** (uniform across `ℕ` and
nonstandard models `A`). -/
theorem arith_rmStep_sound {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    {s s' : ArithRMState A R P} (hlive : live s.pc = true)
    (hn_halt : prog s.pc ≠ .halt) (hstep : ArithRMStep A prog s s') (n : A) :
    ∃ n' : A, live s'.pc = true ∧
      ArithReach A M (frameCodeA A hw sitePath ρ s n) (frameCodeA A hw sitePath ρ s' n') := by
  have hparts : hw.checkChains M = true ∧ hw.checkCore M = true := by
    unfold checkArithHW at hhw; simpa [Bool.and_eq_true] using hhw
  rcases hparts with ⟨hCh, hCo⟩
  have hCh' :
      hw.chainI 0 = hw.copy0 ∧ hw.chainD 0 = hw.delBegin ∧
      (∀ j, 1 ≤ j → j ≤ R + 1 →
        M.trans (hw.chainI j) false = Transition.go false .L (hw.chainI (j - 1)) ∧
        M.trans (hw.chainI j) true = Transition.go true .L (hw.chainI j) ∧
        M.trans (hw.chainD j) false = Transition.go false .L (hw.chainD (j - 1)) ∧
        M.trans (hw.chainD j) true = Transition.go true .L (hw.chainD j)) := by
    unfold checkChains at hCh
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hCh
    refine ⟨hCh.1.1, hCh.1.2, fun j hj1 hj2 => ?_⟩
    have h := hCh.2 (j - 1) (by omega)
    have hj : j - 1 + 1 = j := by omega
    rw [hj] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  rcases hCh' with ⟨hchI0, hchD0, hchStep⟩
  unfold checkCore at hCo
  simp only [Bool.and_eq_true, beq_iff_eq] at hCo
  rcases hCo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcopy0_0, hcopy0_1⟩, hcopy1_0⟩, hcopy1_1⟩,
    hdelB0⟩, hdelB1⟩, hdelT0⟩, hdelT1⟩, hgate0⟩, hgate1⟩,
    hretS0⟩, hretS1⟩, hretZ0⟩, hretZ1⟩, hreadS1⟩, hreadZ1⟩
  have hls := hsites s.pc
  simp only [checkLiveSite, liveSuccsOk, hlive, ↓reduceIte, Bool.and_eq_true] at hls
  rcases hls with ⟨hsucc, hsc⟩
  unfold checkTreeSite at hsc
  unfold ArithRMStep at hstep
  cases hprog : prog s.pc with
  | halt => exact absurd hprog hn_halt
  | jmp tgt =>
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath s.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      have hqOut := twRun1_atRoot_q M hw f hrun
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      subst hqOut; subst hwl'; subst hwr'
      have htw := twRun1_arithSound hPA M
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn s.regs) (zeroA A))))
        (listCodeA A ρ (zeroA A)) hw.atRoot f hrun
      refine ⟨n, hsucc, ?_⟩
      simpa only [frameCodeA, winCfgA, listCodeA_append hPA] using htw
  | inc kReg nxt =>
    simp only [hprog] at hstep hsc hsucc
    subst hstep
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨hqG, hback⟩
      subst hqG
      have hwlG := twRun1_atGate_wl M f hrunG
      subst hwlG
      unfold backTo at hback
      cases wrG with
      | nil => simp at hback
      | cons bG rest =>
        cases bG with
        | false => simp at hback
        | true =>
          dsimp only at hback
          rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hback
          cases hrest_eq : rest with
          | nil =>
            cases f with
            | zero => simp [twRun] at hback
            | succ f' =>
              rw [hrest_eq] at hback
              unfold twRun at hback
              by_cases hat : hw.atRoot hw.readSuccess [true] = true
              · simp [hat, frameIs, treeWinR] at hback
              · simp [hat, twStep] at hback
          | cons cRest rsRest =>
            rw [hrest_eq] at hrunG hback
            cases hrunR : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
            | none => simp [hrunR] at hback
            | some resR =>
              rcases resR with ⟨qR, wlR, wrR⟩
              have hqR := twRun_atRoot_q M hw f hrunR
              simp only [hrunR, frameIs, Bool.and_eq_true, beq_iff_eq] at hback
              rcases hback with ⟨hwlR, hwrR⟩
              subst hqR; subst hwlR; subst hwrR
              let pre := regPrefixA s.regs kReg
              let post := regSuffixA s.regs kReg
              let v := s.regs kReg
              have hcentry := arith_chain_entry hPA M hw f sitePath ρ s.pc hw.chainI hw.copy0
                hchI0 (fun j h1 h2 => (hchStep j h1 h2).1) (fun j h1 h2 => (hchStep j h1 h2).2.1)
                kReg hrunG s.regs n
              set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
              set Fpost := fileCodeA A post (zeroA A)
              set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
              have hC1 : ArithReach A M
                  (cfgRC A hw.copy0 (onesCodeA A v (mulA A (ofNatA A 2) Fpost))
                    (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                  (cfgRC A hw.copy1 (divA A Fpost (ofNatA A 2))
                    (addA A (modA A Fpost (ofNatA A 2))
                      (mulA A (ofNatA A 2)
                        (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2)
                            ((SafeSegA.ones (succA A v) (.revFile pre .nil)).revCode A
                              (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin)))))))) := by
                have hscan := arith_scanLeft_ones hPA M hw.copy0 hcopy0_1 v
                  (mulA A (ofNatA A 2) Fpost) Rpre
                have hs_extra : ArithStepA A M
                    (cfgRC A hw.copy0 (mulA A (ofNatA A 2) Fpost)
                      (onesCodeA A v (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))))
                    (cfgRC A hw.copy0 Fpost
                      (mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre))) := by
                  rw [← onesCodeA_succ_right hPA, onesCodeA_succ_left hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  rw [hF0]
                  have hst := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                    (L' := Fpost) (R := onesCodeA A v Rpre) hcopy0_1
                  simpa [ofNat_zero_eq, pa_zero_add hPA, onesCodeA_succ_left hPA] using hst
                rcases pa_mod_two_cases hPA Fpost with ⟨bF, hbF⟩
                have hFeq : Fpost = addA A (ofNatA A (if bF then 1 else 0))
                    (mulA A (ofNatA A 2) (divA A Fpost (ofNatA A 2))) := by
                  conv_lhs => rw [pa_divMod_two_eq hPA Fpost, hbF]
                have hs_sep : ArithStepA A M
                    (cfgRC A hw.copy0 Fpost (mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre)))
                    (cfgRC A hw.copy1 (divA A Fpost (ofNatA A 2))
                      (addA A (modA A Fpost (ofNatA A 2))
                        (mulA A (ofNatA A 2)
                          (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (onesCodeA A
                            (succA A v) Rpre)))))) := by
                  have hR0 : mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre) =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (onesCodeA A (succA A v) Rpre)) :=
                    (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hst := arithStepA_cfgRC_L hPA (b := bF) (c := false) (w := true)
                    (L' := divA A Fpost (ofNatA A 2)) (R := onesCodeA A (succA A v) Rpre) hcopy0_0
                  simp only [Bool.false_eq_true, ↓reduceIte] at hst
                  rw [← hFeq, ← hR0] at hst
                  simpa [← hbF] using hst
                simpa only [SafeSegA.revCode, Rpre] using
                  arithReach_trans hPA hscan (arithReach_trans hPA (arithReach_single hPA hs_extra)
                    (arithReach_single hPA hs_sep))
              have hC2 := arith_copyShiftAndReturn hPA M hw.copy0 hw.copy1 hw.delTest hw.retS
                hw.gateArith hw.readSuccess hcopy0_0 hcopy0_1 hcopy1_0 hcopy1_1 hdelT1 hretS0
                hretS1 hgate0 hgate1 post (.ones (succA A v) (.revFile pre .nil))
                (onesCodeA A (succA A n) Rwin)
              have hfwd_eq :
                  (SafeSegA.ones (succA A v) (.revFile pre .nil)).fwdCode A
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Fpost)) =
                    fileCodeA A (List.ofFn (fun r => if r =
                      kReg then succA A v else s.regs r)) (zeroA A) := by
                have hupd := ofFn_updateRegA s.regs kReg (succA A v)
                change (SafeSegA.ones (succA A v) (.revFile pre .nil)).fwdCode A
                    (addA A (ofNatA A 1) (mulA A (ofNatA A 4) Fpost)) =
                  fileCodeA A (List.ofFn (updateRegA s.regs kReg (succA A v))) (zeroA A)
                rw [hupd, fileCodeA_append, fileCodeA_append, fileCodeA, fileCodeA]
                simp only [SafeSegA.fwdCode]
                rw [← pa_two_mul_two hPA Fpost, ← onesCodeA_succ_right hPA]
              rw [hfwd_eq] at hC2
              have hDE := arith_winReturn_readSuccess hPA M hw f sitePath ρ hreadS1 hrunR
                (fun r => if r = kReg then succA A v else s.regs r) n
              refine ⟨succA A n, hsucc, ?_⟩
              exact arithReach_trans hPA hcentry (arithReach_trans hPA hC1
                (arithReach_trans hPA hC2 hDE))
  | decNZ kReg zNxt nzNxt =>
    simp only [hprog] at hstep hsc hsucc
    simp only [Bool.and_eq_true] at hsucc
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath s.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath s.pc)) (treeWinR hw.homeGuard (sitePath s.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨⟨hqG, hbackZ⟩, hbackNZ⟩
      subst hqG
      have hwlG := twRun1_atGate_wl M f hrunG
      subst hwlG
      unfold backTo at hbackZ hbackNZ
      cases wrG with
      | nil => simp at hbackZ
      | cons bG rest =>
        cases bG with
        | false => simp at hbackZ
        | true =>
          dsimp only at hbackZ hbackNZ
          rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
          rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hbackNZ
          cases hrest_eq : rest with
          | nil =>
            cases f with
            | zero => simp [twRun] at hbackZ
            | succ f' =>
              rw [hrest_eq] at hbackZ
              unfold twRun at hbackZ
              by_cases hat : hw.atRoot hw.readZero [true] = true
              · simp [hat, frameIs, treeWinR] at hbackZ
              · simp [hat, twStep] at hbackZ
          | cons cRest rsRest =>
            rw [hrest_eq] at hrunG hbackZ hbackNZ
            let pre := regPrefixA s.regs kReg
            let post := regSuffixA s.regs kReg
            have hcentry := arith_chain_entry hPA M hw f sitePath ρ s.pc hw.chainD hw.delBegin
              hchD0 (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
                (hchStep j h1 h2).2.2.2)
              kReg hrunG s.regs n
            set Rwin := listCodeA A (cRest :: rsRest) (listCodeA A ρ (zeroA A))
            set Fpost := fileCodeA A post (zeroA A)
            set Rpre := revFileCodeA A pre (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
            rcases hstep with ⟨hz, rfl⟩ | ⟨r', hsucc_r, rfl⟩
            · -- Zero branch (`regs kReg = 0`): jump to `zNxt`
              cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
              | none => simp [hrunZ] at hbackZ
              | some resZ =>
                rcases resZ with ⟨qZ, wlZ, wrZ⟩
                have hqZ := twRun_atRoot_q M hw f hrunZ
                simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                rcases hbackZ with ⟨hwlZ, hwrZ⟩
                subst hqZ; subst hwlZ; subst hwrZ
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                  rw [hz, onesCodeA_zero hPA]
                  have hF0 :
                    mulA A (ofNatA A 2) Fpost = addA A (ofNatA A 0) (mulA A (ofNatA A 2) Fpost) :=
                    (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                  have hs1 : ArithStepA A M
                      (cfgRC A hw.delBegin (mulA A (ofNatA A 2) Fpost)
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Fpost
                        (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))) :=
                          by
                    rw [hF0]
                    have hst := arithStepA_cfgRC_L hPA (b := false) (c := true) (w := true)
                      (L' := Fpost) (R := Rpre) hdelB1
                    simpa [ofNat_zero_eq, pa_zero_add hPA] using hst
                  have hs2 : ArithStepA A M
                      (cfgRC A hw.delTest Fpost
                        (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))))
                      (cfgRC A hw.retZ (mulA A (ofNatA A 2) Fpost)
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre))) := by
                    have hR0 :
                      mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) =
                        addA A (ofNatA A 0) (mulA A (ofNatA A 2) (addA A (ofNatA A 1)
                          (mulA A (ofNatA A 2) Rpre))) :=
                      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    rw [hR0]
                    have hst := arithStepA_cfgRC_R hPA (b := false) (w := false)
                      (L := Fpost) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT0
                    simpa [ofNat_zero_eq, pa_zero_add hPA] using hst
                  exact arithReach_trans hPA (arithReach_single hPA hs1) (arithReach_single hPA hs2)
                have hC2 := arith_decZeroReturn hPA M hw.retZ hw.delBegin hw.delTest hw.readZero
                  hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 pre (mulA A (ofNatA A 2) Fpost)
                  (onesCodeA A (succA A n) Rwin)
                have hfile_eq :
                  fileCodeA A pre (addA A (ofNatA A 1) (mulA A (ofNatA A 2)
                  (mulA A (ofNatA A 2) Fpost))) =
                    fileCodeA A (List.ofFn s.regs) (zeroA A) := by
                  rw [ofFn_splitA s.regs kReg, fileCodeA_append, fileCodeA_append, fileCodeA,
                    fileCodeA,
                    hz, onesCodeA_succ_left hPA, onesCodeA_zero hPA]
                rw [hfile_eq] at hC2
                have hDE := arith_winReturn_readZero hPA M hw f sitePath ρ hreadZ1 hrunZ s.regs n
                exact ⟨n, hsucc.1,
                  arithReach_trans hPA hcentry (arithReach_trans hPA hC1
                  (arithReach_trans hPA hC2 hDE))⟩
            · -- Nonzero branch (`regs kReg = succA r'`): decrement and jump to `nzNxt`
              cases hrunNZ : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
              | none => simp [hrunNZ] at hbackNZ
              | some resNZ =>
                rcases resNZ with ⟨qNZ, wlNZ, wrNZ⟩
                have hqNZ := twRun_atRoot_q M hw f hrunNZ
                simp only [hrunNZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackNZ
                rcases hbackNZ with ⟨hwlNZ, hwrNZ⟩
                subst hqNZ; subst hwlNZ; subst hwrNZ
                set Lrem := onesCodeA A r' (mulA A (ofNatA A 2) Fpost)
                have hC1 : ArithReach A M
                    (cfgRC A hw.delBegin (onesCodeA A (s.regs kReg) (mulA A (ofNatA A 2) Fpost))
                      (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                    (cfgRC A hw.retS (mulA A (ofNatA A 2) Lrem)
                      ((SafeSegA.ones (ofNatA A 1) (.revFile pre .nil)).revCode A
                        (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin)))) := by
                  rw [hsucc_r, onesCodeA_succ_left hPA]
                  have hs1 := arithStepA_cfgRC_L hPA (b := true) (c := true) (w := true)
                    (L' := Lrem) (R := Rpre) hdelB1
                  have hs2 := arithStepA_cfgRC_R hPA (b := true) (w := false)
                    (L := Lrem) (R := addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)) hdelT1
                  have hs1' : ArithReach A M
                      (cfgRC A hw.delBegin (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Lrem))
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) Rpre)))
                      (cfgRC A hw.delTest Lrem
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A
                          (ofNatA A 2) Rpre))))) :=
                    arithReach_single hPA hs1
                  have hs2' : ArithReach A M
                      (cfgRC A hw.delTest Lrem
                        (addA A (ofNatA A 1) (mulA A (ofNatA A 2) (addA A (ofNatA A 1) (mulA A
                          (ofNatA A 2) Rpre)))))
                      (cfgRC A hw.retS (mulA A (ofNatA A 2) Lrem)
                        (onesCodeA A (ofNatA A 1) Rpre)) := by
                    simpa [ofNat_zero_eq, pa_zero_add hPA, ofNat_one_eq, onesCodeA_succ_left hPA,
                      onesCodeA_zero hPA] using
                      arithReach_single hPA hs2
                  simpa only [SafeSegA.revCode, Rpre] using arithReach_trans hPA hs1' hs2'
                have hbub :=
                  arith_bubbleZeroRight_safeSeg hPA M hw.retS hw.gateArith hw.copy1 hw.delTest
                  hretS0 hretS1 hgate1 hcopy1_0 hdelT1 (.ones (ofNatA A 1) (.revFile pre .nil))
                  Lrem (mulA A (ofNatA A 4) (onesCodeA A (succA A n) Rwin))
                set L_upd :=
                  fileCodeA A (List.ofFn (fun r => if r = kReg then r' else s.regs r)) (zeroA A)
                have hfwd_eq :
                    (SafeSegA.ones (ofNatA A 1) (.revFile pre .nil)).fwdCode A Lrem = L_upd := by
                  have hupd := ofFn_updateRegA s.regs kReg r'
                  change (SafeSegA.ones (ofNatA A 1) (.revFile pre .nil)).fwdCode A Lrem =
                    fileCodeA A (List.ofFn (updateRegA s.regs kReg r')) (zeroA A)
                  rw [hupd, fileCodeA_append, fileCodeA_append, fileCodeA, fileCodeA]
                  simp only [SafeSegA.fwdCode, ofNat_one_eq]
                  rw [onesCodeA_succ_left hPA, onesCodeA_zero hPA, ← onesCodeA_succ_left hPA]
                rw [hfwd_eq] at hbub
                have hC_exit : ArithReach A M
                    (cfgRC A hw.retS (mulA A (ofNatA A 2) L_upd) (mulA A (ofNatA A 4) (onesCodeA A
                      (succA A n) Rwin)))
                    (cfgRC A hw.readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) L_upd))
                      (onesCodeA A (succA A n) Rwin)) := by
                  set RT := onesCodeA A (succA A n) Rwin
                  have h4R : mulA A (ofNatA A 4) RT =
                      addA A (ofNatA A 0) (mulA A (ofNatA A 2) (mulA A (ofNatA A 2) RT)) := by
                    rw [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA]
                  have hs3 : ArithStepA A M
                      (cfgRC A hw.retS (mulA A (ofNatA A 2) L_upd) (mulA A (ofNatA A 4) RT))
                      (cfgRC A hw.gateArith (mulA A (ofNatA A 4) L_upd) (mulA A (ofNatA A 2) RT)) :=
                        by
                    rw [h4R]
                    have hst := arithStepA_cfgRC_R hPA (b := false) (w := false)
                      (L := mulA A (ofNatA A 2) L_upd) (R := mulA A (ofNatA A 2) RT) hretS0
                    simpa [ofNat_zero_eq, pa_zero_add hPA, pa_two_mul_two hPA] using hst
                  have hs4 : ArithStepA A M
                      (cfgRC A hw.gateArith (mulA A (ofNatA A 4) L_upd) (mulA A (ofNatA A 2) RT))
                      (cfgRC A hw.readSuccess (addA A (ofNatA A 1) (mulA A (ofNatA A 8) L_upd))
                        RT) := by
                    have h2R :
                      mulA A (ofNatA A 2) RT = addA A (ofNatA A 0) (mulA A (ofNatA A 2) RT) :=
                      (by rw [ofNat_zero_eq, pa_zero_add hPA] : addA A (ofNatA A 0) _ = _).symm
                    have h8L : mulA A (ofNatA A 2) (mulA A (ofNatA A 4) L_upd) =
                      mulA A (ofNatA A 8) L_upd := by
                      rw [← pa_mul_assoc hPA, pa_ofNat_mul hPA]
                    rw [h2R]
                    have hst := arithStepA_cfgRC_R hPA (b := false) (w := true)
                      (L := mulA A (ofNatA A 4) L_upd) (R := RT) hgate0
                    simpa [h8L] using hst
                  exact arithReach_trans hPA (arithReach_single hPA hs3) (arithReach_single hPA hs4)
                have hDE := arith_winReturn_readSuccess hPA M hw f sitePath ρ hreadS1 hrunNZ
                  (fun r => if r = kReg then r' else s.regs r) n
                refine ⟨succA A n, hsucc.2, ?_⟩
                exact arithReach_trans hPA hcentry
                  (arithReach_trans hPA hC1 (arithReach_trans hPA hbub
                    (arithReach_trans hPA hC_exit hDE)))

private theorem pa_definableFun1_fileCode_map {R : ℕ} (fs : List (Fin R))
    (g : Fin R → A → A) (hg : ∀ r : Fin R, DefinableFun1 A (g r)) :
    DefinableFun1 A (fun u => fileCodeA A (fs.map (fun r => g r u)) (zeroA A)) := by
  induction fs with
  | nil => simp only [List.map_nil, fileCodeA]; exact DefinableFun1.const (zeroA A)
  | cons r rs ih =>
    simp only [List.map_cons, fileCodeA]
    exact DefinableFun1.app2 (pa_definableFun2_onesCode hPA)
      (DefinableFun1.succ.comp (hg r))
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const (ofNatA A 2)) ih)

/-- Full contextual DAG VM halting lift in `A ⊨ PA`:
if `prog` has a `β`-coded halting trajectory inside `A` starting from a live state `s₀`, then the
TM `M` reaches a halting configuration (`cFstA = 0`) from `frameCodeA A hw sitePath ρ s₀ n₀`. -/
theorem arith_haltsFrom_of_rmHalts {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : ℕ) (prog : RMProg R P) (sitePath : Fin P → List Bool) (live : Fin P → Bool)
    (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (hsites : ∀ pc : Fin P, hw.checkLiveSite M f prog sitePath live pc = true)
    (s₀ : ArithRMState A R P) (hstart : live s₀.pc = true) (n₀ : A)
    (hrm : ArithRMHalts A prog s₀) :
    ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₀ n₀) := by
  rcases hrm with ⟨k, a, b, sₖ, ⟨h0, hsteps, hk⟩, hhalt⟩
  let FrameRel : A → A → Prop := fun u z =>
    ∃ (s : ArithRMState A R P) (n : A),
      live s.pc = true ∧ u = encodeRMStateA A s ∧ z = frameCodeA A hw sitePath ρ s n
  have hFrameRel_def : Definable2 A FrameRel := by
    let gReg : Fin R → A → A := fun r u => unpackFinA A R (cSndA A u) r
    have hgReg : ∀ r : Fin R, DefinableFun1 A (gReg r) := fun r =>
      (pa_definableFun1_unpackFin hPA r).comp (pa_definableFun1_cSnd hPA)
    have hfile :
      DefinableFun1 A (fun u => fileCodeA A ((List.finRange R).map (fun r => gReg r u))
      (zeroA A)) :=
      pa_definableFun1_fileCode_map hPA (List.finRange R) gReg hgReg
    let winTerm : Fin P → A → A → A := fun pc u n =>
      winCfgA A hw.root (treeWinL hw.winWidth (sitePath pc)) (!((sitePath pc).headD false))
        (hw.homeGuard ++ ρ)
        (onesCodeA A n (mulA A (ofNatA A 4) (fileCodeA A ((List.finRange R).map (fun r => gReg r u))
          (zeroA A))))
        (zeroA A)
    have hwinTerm : ∀ pc : Fin P, DefinableFun2 A (winTerm pc) := by
      intro pc
      dsimp only [winTerm]
      unfold winCfgA
      exact DefinableFun2.app2 (pa_definableFun2_cPair hPA)
        (DefinableFun2.const (ofNatA A (hw.root.val + 1)))
        (DefinableFun2.app2 (pa_definableFun2_cPair hPA)
          (DefinableFun2.app2 DefinableFun2.add
            (DefinableFun2.const (ofNatA A (bitsToNat (treeWinL hw.winWidth (sitePath pc)))))
            (DefinableFun2.app2 DefinableFun2.mul
              (DefinableFun2.const (pow2A A (ofNatA A (treeWinL hw.winWidth (sitePath pc)).length)))
              (DefinableFun2.app2 (pa_definableFun2_onesCode hPA)
                DefinableFun2.snd
                (DefinableFun2.app2 DefinableFun2.mul
                  (DefinableFun2.const (ofNatA A 4))
                  (DefinableFun2.comp_left hfile)))))
          (DefinableFun2.const (cPairA A (ofNatA A (if !((sitePath pc).headD false) then 1 else 0))
            (listCodeA A (hw.homeGuard ++ ρ) (zeroA A)))))
    let livePCs : List (Fin P) := (List.finRange P).filter live
    have hchar : ∀ u z : A, FrameRel u z ↔
        iterSnd A R (cSndA A u) = zeroA A ∧
        ∃ pc ∈ livePCs, cFstA A u = ofNatA A pc.val ∧ ∃ n : A, z = winTerm pc u n := by
      intro u z
      constructor
      · rintro ⟨s, n, hlive, rfl, rfl⟩
        have hs := (pa_exists_encodeRMState_iff hPA (encodeRMStateA A s)).mp ⟨s, rfl⟩
        refine ⟨hs.2, s.pc, by simp [livePCs, hlive],
          by simp [encodeRMStateA, cFstA, pa_cUnpair_cPair hPA], n, ?_⟩
        simp only [winTerm, frameCodeA, winCfgA, listCodeA, ofFn_eq_map_finRange, gReg,
          encodeRMStateA, cSndA, pa_cUnpair_cPair hPA, pa_unpackFin_packFin hPA]
      · rintro ⟨hsnd, pc, hmem, hpc, n, rfl⟩
        have hlive : live pc = true := by
          simp only [livePCs, List.mem_filter, List.mem_finRange, true_and] at hmem; exact hmem
        have hpack : cSndA A u = packFinA A (unpackFinA A R (cSndA A u)) :=
          (pa_packFin_unpackFin_iff hPA _).mpr hsnd
        let s : ArithRMState A R P := ⟨pc, fun r => unpackFinA A R (cSndA A u) r⟩
        refine ⟨s, n, hlive, ?_, ?_⟩
        · unfold encodeRMStateA; rw [← hpc, ← hpack, pa_cPair_cUnpair hPA]
        · simp only [winTerm, frameCodeA, winCfgA, listCodeA, ofFn_eq_map_finRange, gReg, s]
    refine Definable2.equiv (fun u z => hchar u z) ?_
    have hsnd : Definable2 A (fun u _ => iterSnd A R (cSndA A u) = zeroA A) :=
      Definable2.of_left (Definable1.eq_const_right ((pa_definableFun1_iterSnd hPA R).comp
        (pa_definableFun1_cSnd hPA)))
    refine hsnd.and (definable2_exists_mem livePCs (fun pc _ => ?_))
    have hpc : Definable2 A (fun u _ => cFstA A u = ofNatA A pc.val) :=
      Definable2.of_left (Definable1.eq_const_right (pa_definableFun1_cFst hPA))
    refine hpc.and (Definable2.of_pair hPA ?_)
    refine Definable1.ex ?_
    exact Definable2.eq_fun2
      (DefinableFun2.comp_left (pa_definableFun1_cSnd hPA))
      (DefinableFun2.app2 (g := winTerm pc) (hwinTerm pc)
        (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))
        DefinableFun2.snd)
  have hHaltsFrom_def : Definable1 A (ArithHaltsFrom A M) :=
    Definable1.ex ((pa_definable2_arithReach hPA M).and
      (Definable2.of_right (Definable1.eq_const_right (pa_definableFun1_cFst hPA))))
  let P_sim : A → Prop := fun d =>
    ∀ w : A, addA A (cFstA A w) d = k → betaA A a b (cFstA A w) = cFstA A (cSndA A w) →
      FrameRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w)) →
      ArithHaltsFrom A M (cSndA A (cSndA A w))
  have hP_def : Definable1 A P_sim := by
    refine Definable1.all ?_
    have fi := pa_definableFun1_cFst hPA
    have fu := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have fz := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_eq : (fun w => betaA A a b (cFstA A w)) =
        fun w => modA A a (addA A (ofNatA A 1) (mulA A (succA A (cFstA A w)) b)) := by
      funext w; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
    have hbeta1 : DefinableFun1 A (fun w => betaA A a b (cFstA A w)) := by
      rw [hbeta_eq]
      exact DefinableFun1.app2 (pa_definableFun2_mod hPA) (DefinableFun1.const a)
        (DefinableFun1.app2 DefinableFun2.add (DefinableFun1.const (ofNatA A 1))
          (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.succ.comp fi)
            (DefinableFun1.const b)))
    have h1 : Definable2 A (fun d w => addA A (cFstA A w) d = k) :=
      Definable2.eq_fun2
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.comp_right fi) DefinableFun2.fst)
        (DefinableFun2.const k)
    have h2 : Definable2 A (fun _ w => betaA A a b (cFstA A w) = cFstA A (cSndA A w)) :=
      Definable2.of_right (Definable1.eq_funs hbeta1 fu)
    have h3 : Definable2 A (fun _ w => FrameRel (cFstA A (cSndA A w)) (cSndA A (cSndA A w))) :=
      Definable2.of_right (Definable1.comp2 hFrameRel_def fu fz)
    have h4 : Definable2 A (fun _ w => ArithHaltsFrom A M (cSndA A (cSndA A w))) :=
      Definable2.of_right (Definable1.comp_fun hHaltsFrom_def fz)
    exact h1.imp (h2.imp (h3.imp h4))
  have hall : ∀ d : A, P_sim d := by
    refine pa_induction hPA hP_def ?_ ?_
    · rintro w hi hbw ⟨s, n, hlive, hu_eq, hz_eq⟩
      have hik : cFstA A w = k := by simpa [pa_add_zero hPA] using hi
      rw [hik, hk] at hbw
      have hsk_eq := pa_encodeRMState_inj hPA (hbw.trans hu_eq).symm
      subst hsk_eq
      rw [hz_eq]
      exact arith_rmHalt_sound hPA M hw f prog sitePath live ρ hsites hlive hhalt n
    · rintro d ih w hid hbw ⟨s, n, hlive, hu_eq, hz_eq⟩
      by_cases hhp : prog s.pc = .halt
      · rw [hz_eq]; exact arith_rmHalt_sound hPA M hw f prog sitePath live ρ hsites hlive hhp n
      · have hilt : ltA A (cFstA A w) k := ⟨d, by simpa [pa_add_succ hPA] using hid⟩
        rcases hsteps (cFstA A w) hilt with ⟨s₁, s₂, h1, h2, hst12⟩
        have hs1_eq : s₁ = s := pa_encodeRMState_inj hPA (h1.symm.trans (hbw.trans hu_eq))
        subst hs1_eq
        rcases arith_rmStep_sound hPA M hw f prog sitePath live ρ hhw hsites hlive hhp hst12 n with
          ⟨n', hlive', hreach⟩
        let w' := cPairA A (succA A (cFstA A w))
          (cPairA A (encodeRMStateA A s₂) (frameCodeA A hw sitePath ρ s₂ n'))
        have hid' : addA A (cFstA A w') d = k := by
          simp only [w', cFstA, pa_cUnpair_cPair hPA, pa_succ_add hPA, ← pa_add_succ hPA]; exact hid
        have hbw' : betaA A a b (cFstA A w') = cFstA A (cSndA A w') := by
          simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]; exact h2
        have hfr' : FrameRel (cFstA A (cSndA A w')) (cSndA A (cSndA A w')) := by
          simp only [w', cFstA, cSndA, pa_cUnpair_cPair hPA]
          exact ⟨s₂, n', hlive', rfl, rfl⟩
        have hhf' : ArithHaltsFrom A M (frameCodeA A hw sitePath ρ s₂ n') := by
          simpa [w', cSndA, pa_cUnpair_cPair hPA] using ih w' hid' hbw' hfr'
        rw [hz_eq]
        exact arithHaltsFrom_of_reach hPA hreach hhf'
  let w0 := cPairA A (zeroA A) (cPairA A (encodeRMStateA A s₀) (frameCodeA A hw sitePath ρ s₀ n₀))
  simpa [w0, cSndA, pa_cUnpair_cPair hPA] using
    hall k w0 (by simp [w0, cFstA, pa_cUnpair_cPair hPA, pa_zero_add hPA])
      (by simp [w0, cFstA, cSndA, pa_cUnpair_cPair hPA, h0])
      (by simp only [w0, cFstA, cSndA, pa_cUnpair_cPair hPA]; exact ⟨s₀, n₀, hstart, rfl, rfl⟩)

end ArithSim

/-! ## 5. Top-Level Record TM `Σ₁` Lifting Theorem -/

section RecordSigma1

-- Uses chunked `recordBoot_lift_segments` from `ZfcIndependentTm.VMCorrectness`.

private theorem recordBoot_phys_eq :
    rmStateEq recordBootPhysState
        ⟨recordBootLogicalState.pc, fun r => recordBootLogicalState.regs (recordInvPhysReg r)⟩ =
      true := by
  decide +kernel

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem arithHaltsFrom_init_iff_sigma1Halts {N : ℕ} [NeZero N] (M : TM N) :
    ArithHaltsFrom A M (initZConfigA A) → (A ⊨ sigma1Halts M) := by
  rintro ⟨zₖ, ⟨k, a, b, h0, hsteps, hk⟩, hq⟩
  exact (realize_sigma1Halts hPA M).mpr ⟨k, a, b, zₖ, ⟨h0, hsteps, hk⟩, hq⟩

/-- **History-Witness Arithmetic VM Lifting Theorem**:
from `ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A)`, produces an explicit
`IsHaltingHistoryA A recordMachine k a b` inside any `A ⊨ PA`. -/
theorem recordMachine_haltingHistory_of_rmHalts
    (hrm : ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A)) :
    ∃ k a b : A, IsHaltingHistoryA A recordMachine k a b := by
  have hboot_log : ArithRMHalts A recordLogicalProg (ArithRMState.ofNat A recordBootLogicalState) :=
    recordBoot_lift_segments
      (Q := fun st => ArithRMHalts A recordLogicalProg (ArithRMState.ofNat A st))
      (fun h hh => arithRMHalts_of_rmStepsEq hPA h hh) hrm
  have hphys_perm :
      ArithRMHalts A (fun pc => mapRMInstr recordPhysReg (recordLogicalProg pc))
        ⟨(ArithRMState.ofNat A recordBootLogicalState).pc,
          fun r => (ArithRMState.ofNat A recordBootLogicalState).regs (recordInvPhysReg r)⟩ :=
    (arithRMHalts_perm_iff hPA recordPhysReg recordInvPhysReg
      recordPerm_inv1 recordPerm_inv2 recordLogicalProg _).mpr hboot_log
  have hboot_phys : ArithRMHalts A recordProg (ArithRMState.ofNat A recordBootPhysState) := by
    have hst_eq : (⟨(ArithRMState.ofNat A recordBootLogicalState).pc,
        fun r => (ArithRMState.ofNat A recordBootLogicalState).regs (recordInvPhysReg r)⟩ :
        ArithRMState A recordNumRegs recordProgLen) =
        ArithRMState.ofNat A recordBootPhysState := by
      have hnat := eq_of_rmStateEq recordBoot_phys_eq
      cases hnat
      rfl
    rw [hst_eq] at hphys_perm
    exact (arithRMHalts_congr_prog recordProg
      (fun pc => mapRMInstr recordPhysReg (recordLogicalProg pc)) recordPermProg_eq _).mpr
        hphys_perm
  have hinline : ArithRMHalts A recordInlineProg (ArithRMState.ofNat A recordBootPhysState) :=
    arithRMHalts_bypass_fwd hPA recordProg recordInlineProg recordBypass_valid _ hboot_phys
  have hsim : ArithHaltsFrom A recordMachine
      (frameCodeA A recordHW recordSitePath recordInitRho
        (ArithRMState.ofNat A recordBootPhysState) (ofNatA A recordInitPad)) :=
    arith_haltsFrom_of_rmHalts hPA recordMachine recordHW recordWindowFuel
      recordInlineProg recordSitePath recordLive recordInitRho
      recordHW_valid recordSites_valid _ recordInitState_live (ofNatA A recordInitPad) hinline
  have hframe_eq :
      ofNatA A (zConfigToNat recordBootedZConfig) =
        frameCodeA A recordHW recordSitePath recordInitRho
          (ArithRMState.ofNat A recordBootPhysState) (ofNatA A recordInitPad) := by
    rw [← frameCodeA_ofNat hPA recordHW recordSitePath recordBase recordInitRho
      recordBootPhysState recordInitPad]
    exact congrArg (ofNatA A) (ArithBoot.zConfigToNat_of_toConfig_eq recordBoot_frame)
  rw [← hframe_eq] at hsim
  rcases arithHaltsFrom_of_reach hPA (ArithBoot.recordMachine_boot_arithA hPA) hsim with
    ⟨zₖ, ⟨k, a, b, h0, hsteps, hk⟩, hq⟩
  exact ⟨k, a, b, zₖ, ⟨h0, hsteps, hk⟩, hq⟩

/-- **Main Arithmetic VM Lifting Theorem (`Σ₁` completeness inside any `A ⊨ PA`)**:
if `recordLogicalProg` has a `β`-coded halting trajectory inside `A ⊨ PA` from
`arithRecordCanonicalState A`, then `A ⊨ sigma1Halts recordMachine`. -/
theorem recordMachine_sigma1Halts_of_rmHalts
    (hrm : ArithRMHalts A recordLogicalProg (arithRecordCanonicalState A)) :
    A ⊨ sigma1Halts recordMachine :=
  (realize_sigma1Halts hPA recordMachine).mpr (recordMachine_haltingHistory_of_rmHalts hPA hrm)

end RecordSigma1

end ZfcIndependentTm.Sigma1
